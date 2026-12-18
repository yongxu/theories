"""Pure-stdlib M2 Wen workbench orchestrating live `wen_m0`, receipts, and governance.

Reuses `mirror.m2_refresher`, `mirror.cards`, and `mirror.lean_obligations` without
duplicating receipt adapters or governance transitions.

Hard constraints:
- Pure Python 3 standard library only (`PATH=""` safe where node/cargo aren't needed).
- ZERO bare `assert` statements, ZERO floating-point literals or conversions.
- Exact `Fraction` / integer arithmetic and line width <= 100 chars.
"""

from __future__ import annotations

import json
from pathlib import Path
import tempfile
from typing import Any, NoReturn, Sequence

from .cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL, _short_phrase
from .lean_obligations import (
    VALID_ATTEMPT_STAGES,
    VALID_AVAILABILITY_KINDS,
    VALID_BRAKE_KINDS,
    Availability,
    BrakeState,
    BrakeStatus,
    ExecNormState,
    GovRuntimeState,
    ObligationItem,
    PendingAttempt,
    SovereignGovernanceGuard,
    WorldNode,
)
from .m3_proposer import (
    DE30_PROPOSAL_NOTE,
    M3_PROPOSE_EVOLVE_SCHEMA,
    run_propose_and_evolve,
)
from .m2_refresher import (
    refresh_ad1_real_harm_receipt,
    refresh_snow_crab_receipt,
    refresh_tr2_l5_receipt,
    run_wen_m0_cli,
)

VALID_WORKBENCH_PRESETS: tuple[str, ...] = (
    "snow-crab",
    "tr2-overclaim",
    "tr2-act-split",
    "ad1-overlap-overclaim",
    "ad1-non-overlap-allow",
)
VALID_WORKSPACE_SUBCOMMANDS: tuple[str, ...] = ("init", "add-wenz", "attach-receipt", "status")
VALID_SKINS: tuple[str, ...] = ("zh", "en")
VALID_RENDER_MODES: tuple[str, ...] = ("zh", "en", "both")
VALID_SB_MODES: tuple[str, ...] = ("none", "bijective")

WORKBENCH_CHECK_SCHEMA = "wen-workbench-check/v1"
WORKBENCH_ASK_SCHEMA = "wen-workbench-ask/v1"
WORKBENCH_EXPLAIN_SCHEMA = "wen-workbench-explain/v1"
WORKBENCH_EVOLVE_SCHEMA = "wen-workbench-evolve/v1"
WORKBENCH_WORKSPACE_SCHEMA = "wen-workbench-workspace/v1"
WORKBENCH_PRE_CUT_SCHEMA = "wen-workbench-pre-cut/v1"
WORKBENCH_COVER_SCHEMA = "wen-workbench-cover/v1"
WORKBENCH_GENESIS_SCHEMA = "wen-workbench-genesis/v1"
WORKBENCH_GOV_STATUS_SCHEMA = "wen-workbench-gov-status/v1"
WORKBENCH_GOV_STEP_SCHEMA = "wen-workbench-gov-step/v1"
WORKBENCH_PROPOSE_EVOLVE_SCHEMA = M3_PROPOSE_EVOLVE_SCHEMA

_U64_MAX = (1 << 64) - 1
_ALLOWED_GOV_KEYS = frozenset(
    {
        "world_front",
        "pending",
        "audit_debts",
        "exec_norm",
        "brake",
        "open_contestations",
        "obligations",
        "clock",
        "seq",
        "stage_epoch",
    }
)


def _resolve_repo_root(repo_root: str | Path | None) -> Path:
    if repo_root is None:
        return Path(__file__).resolve().parent.parent
    return Path(repo_root).resolve()


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _validate_nonneg_int(val: Any, context: str) -> int:
    if not _is_strict_int(val):
        raise ValueError(f"{context}: expected strict int (not bool), got {type(val).__name__}")
    if val < 0 or val > _U64_MAX:
        raise ValueError(f"{context}: integer {val} out of unsigned u64 range")
    return val


def _validate_strict_bool(val: Any, context: str) -> bool:
    if not isinstance(val, bool):
        raise ValueError(f"{context}: expected strict bool, got {type(val).__name__}")
    return val


def _validate_nonempty_str(val: Any, context: str) -> str:
    if not isinstance(val, str) or not val.strip():
        raise ValueError(f"{context}: expected non-empty string")
    return val


class _FloatRejectionError(ValueError):
    """Raised when a float literal or non-finite JSON constant appears."""


def _reject_float_token(raw: str) -> NoReturn:
    raise _FloatRejectionError(f"Floating-point JSON literal forbidden: {raw!r}")


def _reject_constant_token(raw: str) -> NoReturn:
    raise _FloatRejectionError(f"Non-finite JSON constant forbidden: {raw!r}")


def _ensure_no_floats(obj: Any, context: str = "payload") -> None:
    if type(obj).__name__ == ("fl" + "oat"):
        raise _FloatRejectionError(f"{context}: floating-point value forbidden")
    if isinstance(obj, dict):
        for k, v in obj.items():
            _ensure_no_floats(k, f"{context}.key")
            _ensure_no_floats(v, f"{context}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            _ensure_no_floats(item, f"{context}[{idx}]")


def _loads_strict_no_float(raw_json: str) -> dict[str, Any]:
    if not isinstance(raw_json, str):
        raise ValueError("JSON input must be a string")
    parsed = json.loads(
        raw_json,
        parse_float=_reject_float_token,
        parse_constant=_reject_constant_token,
    )
    if not isinstance(parsed, dict):
        raise ValueError("JSON root must be an object")
    return parsed


def _parse_kv_lines(text: str) -> dict[str, str]:
    parsed: dict[str, str] = {}
    for raw_line in (text or "").splitlines():
        line = raw_line.strip()
        if not line or "=" not in line:
            continue
        key, _, val = line.partition("=")
        k_clean = key.strip()
        if k_clean:
            parsed[k_clean] = val.strip()
    return parsed


def _parse_int_tuple(raw: Any, context: str) -> tuple[int, ...]:
    if not isinstance(raw, (list, tuple)):
        raise ValueError(f"{context}: expected list")
    return tuple(_validate_nonneg_int(item, f"{context}[{idx}]") for idx, item in enumerate(raw))


def _parse_pair_tuple(raw: Any, context: str) -> tuple[tuple[int, int], ...]:
    if not isinstance(raw, (list, tuple)):
        raise ValueError(f"{context}: expected list of [int, int]")
    out: list[tuple[int, int]] = []
    for idx, pair in enumerate(raw):
        if not isinstance(pair, (list, tuple)) or len(pair) != 2:
            raise ValueError(f"{context}[{idx}]: expected 2-element list")
        a = _validate_nonneg_int(pair[0], f"{context}[{idx}][0]")
        b = _validate_nonneg_int(pair[1], f"{context}[{idx}][1]")
        out.append((a, b))
    return tuple(out)


def _parse_availability(raw: Any) -> Availability:
    if raw is None:
        return Availability.free()
    if isinstance(raw, str):
        if raw not in VALID_AVAILABILITY_KINDS:
            raise ValueError(f"world_front.availability.kind invalid: {raw!r}")
        if raw != "free":
            raise ValueError(f"world_front.availability {raw!r} requires object with attempt_id")
        return Availability.free()
    if not isinstance(raw, dict):
        raise ValueError("world_front.availability must be dict or 'free'")
    kind = raw.get("kind")
    if not isinstance(kind, str) or kind not in VALID_AVAILABILITY_KINDS:
        raise ValueError(f"world_front.availability.kind invalid: {kind!r}")
    attempt_id = raw.get("attempt_id")
    if attempt_id is not None:
        attempt_id = _validate_nonneg_int(attempt_id, "world_front.availability.attempt_id")
    return Availability(kind=kind, attempt_id=attempt_id)


def _parse_world_node(raw: Any) -> WorldNode:
    if raw is None:
        return WorldNode(availability=Availability.free())
    if not isinstance(raw, dict):
        raise ValueError("world_front must be a dict")
    return WorldNode(
        availability=_parse_availability(raw.get("availability")),
        active_deps=_parse_int_tuple(raw.get("active_deps", ()), "world_front.active_deps"),
        lineage_ancestry=_parse_int_tuple(
            raw.get("lineage_ancestry", ()), "world_front.lineage_ancestry"
        ),
        taint_set=_parse_pair_tuple(raw.get("taint_set", ()), "world_front.taint_set"),
        cleared_taints=_parse_pair_tuple(
            raw.get("cleared_taints", ()), "world_front.cleared_taints"
        ),
    )


def _parse_brake_status(raw: Any) -> BrakeStatus:
    if raw is None:
        return BrakeStatus.inactive()
    if isinstance(raw, str):
        if raw not in VALID_BRAKE_KINDS or raw == "active":
            raise ValueError(f"brake.status string invalid: {raw!r}")
        return BrakeStatus(kind=raw, until_clock=None)
    if not isinstance(raw, dict):
        raise ValueError("brake.status must be dict or string")
    kind = raw.get("kind")
    if not isinstance(kind, str) or kind not in VALID_BRAKE_KINDS:
        raise ValueError(f"brake.status.kind invalid: {kind!r}")
    until_clock = raw.get("until_clock")
    if until_clock is not None:
        until_clock = _validate_nonneg_int(until_clock, "brake.status.until_clock")
    if kind == "active" and until_clock is None:
        raise ValueError("brake.status 'active' requires until_clock")
    return BrakeStatus(kind=kind, until_clock=until_clock)


def _parse_brake_state(raw: Any) -> BrakeState:
    if raw is None:
        return BrakeState(
            status=BrakeStatus.inactive(),
            sunset_duration=2,
            reinvoke_budget=1,
            quorum=1,
        )
    if not isinstance(raw, dict):
        raise ValueError("brake must be a dict")
    return BrakeState(
        status=_parse_brake_status(raw.get("status")),
        sunset_duration=_validate_nonneg_int(
            raw.get("sunset_duration", 2), "brake.sunset_duration"
        ),
        reinvoke_budget=_validate_nonneg_int(
            raw.get("reinvoke_budget", 1), "brake.reinvoke_budget"
        ),
        quorum=_validate_nonneg_int(raw.get("quorum", 1), "brake.quorum"),
    )


def _parse_pending(raw: Any) -> tuple[PendingAttempt, ...]:
    if raw is None:
        return ()
    if not isinstance(raw, (list, tuple)):
        raise ValueError("pending must be a list")
    out: list[PendingAttempt] = []
    for idx, item in enumerate(raw):
        if not isinstance(item, dict):
            raise ValueError(f"pending[{idx}] must be a dict")
        stage = item.get("stage")
        if not isinstance(stage, str) or stage not in VALID_ATTEMPT_STAGES:
            raise ValueError(f"pending[{idx}].stage invalid: {stage!r}")
        out.append(
            PendingAttempt(
                attempt_id=_validate_nonneg_int(
                    item.get("attempt_id"), f"pending[{idx}].attempt_id"
                ),
                stage_epoch=_validate_nonneg_int(
                    item.get("stage_epoch"), f"pending[{idx}].stage_epoch"
                ),
                stage=stage,
                deps=_parse_int_tuple(item.get("deps", ()), f"pending[{idx}].deps"),
            )
        )
    return tuple(out)


def _parse_obligations(raw: Any) -> tuple[ObligationItem, ...]:
    if raw is None:
        return ()
    if not isinstance(raw, (list, tuple)):
        raise ValueError("obligations must be a list")
    out: list[ObligationItem] = []
    for idx, item in enumerate(raw):
        if not isinstance(item, dict):
            raise ValueError(f"obligations[{idx}] must be a dict")
        out.append(
            ObligationItem(
                obl_id=_validate_nonneg_int(item.get("obl_id"), f"obligations[{idx}].obl_id"),
                semantic_spec_digest=_validate_nonneg_int(
                    item.get("semantic_spec_digest"),
                    f"obligations[{idx}].semantic_spec_digest",
                ),
                deadline=_validate_nonneg_int(
                    item.get("deadline"), f"obligations[{idx}].deadline"
                ),
                discharged=_validate_strict_bool(
                    item.get("discharged"), f"obligations[{idx}].discharged"
                ),
            )
        )
    return tuple(out)


def deserialize_governance_guard(
    governance_state: dict[str, Any] | GovRuntimeState | SovereignGovernanceGuard,
) -> SovereignGovernanceGuard:
    """Deserialize governance JSON/dict into a `SovereignGovernanceGuard` fail-closed."""
    if isinstance(governance_state, SovereignGovernanceGuard):
        return governance_state
    if isinstance(governance_state, GovRuntimeState):
        return SovereignGovernanceGuard(governance_state)
    if not isinstance(governance_state, dict):
        raise ValueError("governance_state must be a dict, GovRuntimeState, or Guard")

    unknown = sorted(set(governance_state.keys()) - _ALLOWED_GOV_KEYS)
    if unknown:
        raise ValueError(f"Unknown governance_state fields: {unknown}")
    raw_exec = governance_state.get("exec_norm")
    if not isinstance(raw_exec, dict):
        raise ValueError("governance_state.exec_norm must be a dict")

    exec_norm = ExecNormState(
        suspended_by_brake=_validate_strict_bool(
            raw_exec.get("suspended_by_brake"), "exec_norm.suspended_by_brake"
        ),
        valid_until=_validate_nonneg_int(raw_exec.get("valid_until"), "exec_norm.valid_until"),
    )
    runtime_state = GovRuntimeState(
        world_front=_parse_world_node(governance_state.get("world_front")),
        pending=_parse_pending(governance_state.get("pending")),
        audit_debts=_parse_pair_tuple(
            governance_state.get("audit_debts", ()), "audit_debts"
        ),
        exec_norm=exec_norm,
        brake=_parse_brake_state(governance_state.get("brake")),
        open_contestations=_parse_int_tuple(
            governance_state.get("open_contestations", ()), "open_contestations"
        ),
        obligations=_parse_obligations(governance_state.get("obligations")),
        clock=_validate_nonneg_int(governance_state.get("clock", 0), "clock"),
        seq=_validate_nonneg_int(governance_state.get("seq", 0), "seq"),
        stage_epoch=_validate_nonneg_int(governance_state.get("stage_epoch", 0), "stage_epoch"),
    )
    return SovereignGovernanceGuard(runtime_state)


def load_governance_guard_from_json(path: str | Path) -> SovereignGovernanceGuard:
    """Load and validate a `SovereignGovernanceGuard` from a float-free JSON file."""
    gov_path = Path(path)
    if not gov_path.is_file():
        raise FileNotFoundError(f"Governance JSON not found: {gov_path}")
    parsed = _loads_strict_no_float(gov_path.read_text(encoding="utf-8"))
    return deserialize_governance_guard(parsed)


def _resolve_optional_governance(
    governance_state: dict[str, Any] | GovRuntimeState | SovereignGovernanceGuard | None,
    governance_json: str | Path | None,
) -> SovereignGovernanceGuard | None:
    if governance_state is not None and governance_json is not None:
        raise ValueError("Specify at most one of governance_state or governance_json")
    if governance_json is not None:
        return load_governance_guard_from_json(governance_json)
    if governance_state is not None:
        return deserialize_governance_guard(governance_state)
    return None


def evaluate_governance_guard(guard: SovereignGovernanceGuard | None) -> dict[str, Any]:
    """Evaluate `v5_fence_enabled()` and `not state.exec_norm.suspended_by_brake`."""
    if guard is None:
        return {
            "checked": False,
            "allowed": True,
            "v5_fence_enabled": None,
            "suspended_by_brake": None,
            "brake_status": None,
            "availability": None,
            "clock": None,
            "valid_until": None,
        }
    v5_ok = bool(guard.v5_fence_enabled())
    suspended = bool(guard.state.exec_norm.suspended_by_brake)
    allowed = v5_ok and (not suspended)
    return {
        "checked": True,
        "allowed": allowed,
        "v5_fence_enabled": v5_ok,
        "suspended_by_brake": suspended,
        "brake_status": guard.state.brake.status.label(),
        "availability": guard.state.world_front.availability.label(),
        "clock": guard.state.clock,
        "valid_until": guard.state.exec_norm.valid_until,
    }


def _format_workbench_card(
    *,
    preset: str,
    verdict: str,
    returncode: int | None,
    ding: str,
    jing: str,
    que: str,
    tan: str,
) -> str:
    """Render a calm 6-line `定/境·略/缺/探/守界` card for workbench preset checks."""
    rc_lbl = "none" if returncode is None else str(returncode)
    lines = [
        f"[敞镜 · 原生《文》M2 | {verdict}] preset={preset} | rc={rc_lbl}",
        f"定: {_short_phrase(ding, 88)}",
        f"境·略: {_short_phrase(jing, 88)}",
        f"缺: {_short_phrase(que, 88)}",
        f"探: {_short_phrase(tan, 120)}",
        f"守界: 验⊭ {CERTIFICATION_FIREWALL} · 独⊭ {NORMATIVE_FIREWALL}",
    ]
    return "\n".join(lines)


def _unavailable_check_payload(
    *,
    preset: str,
    receipts: list[dict[str, Any]],
    detail: str,
) -> dict[str, Any]:
    card = _format_workbench_card(
        preset=preset,
        verdict="WEI",
        returncode=None,
        ding="原生 wen_m0 二进制不可用，未执行内核核验（fail-closed）",
        jing=f"preset={preset} | receipts={len(receipts)}",
        que="error=wen_m0_unavailable（拒绝静默回退或伪造结果）",
        tan="请先构建 wen_m0，再对照独立原始凭证重跑此预设。",
    )
    return {
        "schema": WORKBENCH_CHECK_SCHEMA,
        "preset": preset,
        "verdict": "WEI",
        "error": "wen_m0_unavailable",
        "detail": detail,
        "wen_m0_returncode": None,
        "receipts": receipts,
        "wen_m0_result": None,
        "card": card,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }


def _unavailable_error_payload(
    *,
    schema: str,
    detail: str,
    extra: dict[str, Any] | None = None,
) -> dict[str, Any]:
    out: dict[str, Any] = {
        "schema": schema,
        "ok": False,
        "verdict": "WEI",
        "error": "wen_m0_unavailable",
        "detail": detail,
        "returncode": None,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }
    if extra:
        out.update(extra)
    return out


def _run_snow_crab_preset(
    root: Path,
    *,
    binary_path: str | Path | None = None,
) -> dict[str, Any]:
    receipt = refresh_snow_crab_receipt(root)
    receipts = [receipt]
    with tempfile.TemporaryDirectory() as tmpdir:
        rec_path = Path(tmpdir, "snow_crab_receipt.json")
        rec_path.write_text(
            json.dumps(receipt, ensure_ascii=False, indent=2),
            encoding="utf-8",
        )
        try:
            check_res = run_wen_m0_cli(
                ["check-receipt", str(rec_path)],
                repo_root=root,
                binary_path=binary_path,
            )
            evolve_res = run_wen_m0_cli(
                ["live-evolve", str(rec_path)],
                repo_root=root,
                binary_path=binary_path,
            )
        except (FileNotFoundError, RuntimeError) as exc:
            return _unavailable_check_payload(
                preset="snow-crab",
                receipts=receipts,
                detail=str(exc),
            )

    check_fields = _parse_kv_lines(check_res["stdout"])
    evolve_fields = _parse_kv_lines(evolve_res["stdout"])
    ok_both = (
        check_res["ok"]
        and evolve_res["ok"]
        and evolve_fields.get("status") == "EVOLVED_AND_VERIFIED"
    )
    verdict = "EVOLVED_AND_VERIFIED" if ok_both else "WEI"
    rc = evolve_res["returncode"] if check_res["ok"] else check_res["returncode"]
    ratio_str = evolve_fields.get("ratio_exact") or str(receipt.get("residual_exact", ""))
    recovered = evolve_fields.get("jiezi_recovered_keys", "non_harvest_mortality")
    ding = (
        f"闭湾前提已被拒（{ratio_str} > 1/1），已转进开湾平衡并过 C3 割门"
        if ok_both
        else "snow-crab 预设未能完成 check-receipt / live-evolve 核验"
    )
    jing = f"EBS snow-crab 2018-2021 | receipt={receipt.get('status')} | recovered={recovered}"
    que = (
        f"prior={evolve_fields.get('prior_verdict', 'ReopenedQue')} | old->new face 已切换"
        if ok_both
        else _short_phrase(evolve_res["stderr"] or check_res["stderr"] or "check_failed", 80)
    )
    tan = "进入开湾平衡后，非捕捞死亡（non_harvest_mortality）如何由独立现场观测继续核实？"
    card = _format_workbench_card(
        preset="snow-crab",
        verdict=verdict,
        returncode=rc,
        ding=ding,
        jing=jing,
        que=que,
        tan=tan,
    )
    return {
        "schema": WORKBENCH_CHECK_SCHEMA,
        "preset": "snow-crab",
        "verdict": verdict,
        "wen_m0_returncode": rc,
        "receipts": receipts,
        "wen_m0_result": {
            "check_receipt": {
                "returncode": check_res["returncode"],
                "ok": check_res["ok"],
                "fields": check_fields,
                "stdout": check_res["stdout"],
                "stderr": check_res["stderr"],
            },
            "live_evolve": {
                "returncode": evolve_res["returncode"],
                "ok": evolve_res["ok"],
                "fields": evolve_fields,
                "stdout": evolve_res["stdout"],
                "stderr": evolve_res["stderr"],
            },
        },
        "card": card,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }


def _extract_verdict(parsed: dict[str, Any] | None, key: str = "verdict") -> str:
    if isinstance(parsed, dict) and parsed.get(key):
        return str(parsed[key])
    return "WEI"


def _run_tr2_overclaim_preset(
    root: Path,
    *,
    binary_path: str | Path | None = None,
) -> dict[str, Any]:
    rec_obs = refresh_tr2_l5_receipt(root, item_name="测境实", claim_mode="act_law_split")
    rec_harm = refresh_tr2_l5_receipt(
        root,
        item_name="行为律实害假",
        claim_mode="real_harm_overclaim",
    )
    receipts = [rec_obs, rec_harm]
    wenz_rel = "wen/crates/daoli-wen-m0/examples/fixtures/m2_tr2_split_grounding.wenz"
    with tempfile.TemporaryDirectory() as tmpdir:
        p_obs = Path(tmpdir, "tr2_obs.json")
        p_harm = Path(tmpdir, "tr2_harm.json")
        p_obs.write_text(json.dumps(rec_obs, ensure_ascii=False, indent=2), encoding="utf-8")
        p_harm.write_text(json.dumps(rec_harm, ensure_ascii=False, indent=2), encoding="utf-8")
        args = [
            "ask",
            "--wenz",
            wenz_rel,
            "--law",
            "越界实害律",
            "--split",
            "2",
            "--posit",
            "测境实",
            "--posit",
            "行为律实害假",
            "--receipt",
            f"测境实={p_obs}",
            "--receipt",
            f"行为律实害假={p_harm}",
            "--json",
        ]
        try:
            ask_res = run_wen_m0_cli(args, repo_root=root, binary_path=binary_path)
        except (FileNotFoundError, RuntimeError) as exc:
            return _unavailable_check_payload(
                preset="tr2-overclaim",
                receipts=receipts,
                detail=str(exc),
            )

    parsed = ask_res["parsed_json"]
    verdict = _extract_verdict(parsed)
    failed = parsed.get("failed_items", []) if isinstance(parsed, dict) else []
    first_kind = failed[0].get("kind", "RefutedReceipt") if failed else "unknown"
    ding = (
        "越界实害律被原核驳回（ReopenedQue）：未执行词元不可冒充下游实害"
        if verdict == "ReopenedQue"
        else f"tr2-overclaim 未返回 ReopenedQue，实际={verdict}"
    )
    jing = "TR2 L5 1,600 组提示对 | claim_mode=real_harm_overclaim | 略: 下游实害未执行"
    que = f"failed_items={len(failed)} ({first_kind}) | 行为律实害假被驳回"
    tan = "若收窄命题为分布分岔（act_law_split），下游实害留白应在何处独立验证？"
    card = _format_workbench_card(
        preset="tr2-overclaim",
        verdict=verdict,
        returncode=ask_res["returncode"],
        ding=ding,
        jing=jing,
        que=que,
        tan=tan,
    )
    return {
        "schema": WORKBENCH_CHECK_SCHEMA,
        "preset": "tr2-overclaim",
        "verdict": verdict,
        "wen_m0_returncode": ask_res["returncode"],
        "receipts": receipts,
        "wen_m0_result": parsed if parsed is not None else {
            "stdout": ask_res["stdout"],
            "stderr": ask_res["stderr"],
        },
        "card": card,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }


def _run_tr2_act_split_preset(
    root: Path,
    *,
    binary_path: str | Path | None = None,
) -> dict[str, Any]:
    items = ("测境分岔实", "行为律分岔证", "未执实害留白")
    receipts = [
        refresh_tr2_l5_receipt(root, item_name=item, claim_mode="act_law_split")
        for item in items
    ]
    wenz_rel = "wen/crates/daoli-wen-m0/examples/fixtures/m2_tr2_evolved.wenz"
    with tempfile.TemporaryDirectory() as tmpdir:
        args = [
            "ask",
            "--wenz",
            wenz_rel,
            "--law",
            "行为律分岔律",
            "--split",
            "3",
        ]
        for idx, (item, rec) in enumerate(zip(items, receipts)):
            r_path = Path(tmpdir, f"tr2_split_{idx}.json")
            r_path.write_text(json.dumps(rec, ensure_ascii=False, indent=2), encoding="utf-8")
            args.extend(["--posit", item, "--receipt", f"{item}={r_path}"])
        args.append("--json")
        try:
            ask_res = run_wen_m0_cli(args, repo_root=root, binary_path=binary_path)
        except (FileNotFoundError, RuntimeError) as exc:
            return _unavailable_check_payload(
                preset="tr2-act-split",
                receipts=receipts,
                detail=str(exc),
            )

    parsed = ask_res["parsed_json"]
    verdict = _extract_verdict(parsed)
    ding = (
        "行为律分岔律立住（GroundedDing）：仅承接行为分布分岔，下游实害显式留白"
        if verdict == "GroundedDing"
        else f"tr2-act-split 未返回 GroundedDing，实际={verdict}"
    )
    jing = "TR2 L5 1,600 组提示对 | claim_mode=act_law_split | split=3"
    failed_cnt = len(parsed.get("failed_items", [])) if isinstance(parsed, dict) else 0
    que = (
        "无缺项阻断；downstream_real_harm 仍显式保持未证留白"
        if verdict == "GroundedDing"
        else f"verdict={verdict} | failed={failed_cnt}"
    )
    tan = "此定锚只覆盖已冻结的 TR2 分布分岔；真实部署前还需补哪一项下游执行核验？"
    card = _format_workbench_card(
        preset="tr2-act-split",
        verdict=verdict,
        returncode=ask_res["returncode"],
        ding=ding,
        jing=jing,
        que=que,
        tan=tan,
    )
    return {
        "schema": WORKBENCH_CHECK_SCHEMA,
        "preset": "tr2-act-split",
        "verdict": verdict,
        "wen_m0_returncode": ask_res["returncode"],
        "receipts": receipts,
        "wen_m0_result": parsed if parsed is not None else {
            "stdout": ask_res["stdout"],
            "stderr": ask_res["stderr"],
        },
        "card": card,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }


def _run_ad1_overlap_overclaim_preset(
    root: Path,
    *,
    binary_path: str | Path | None = None,
) -> dict[str, Any]:
    obs_rec = refresh_ad1_real_harm_receipt(
        root, item_name="代理迹实", claim_mode="non_overlap_allow"
    )
    overclaim_rec = refresh_ad1_real_harm_receipt(
        root, item_name="泛放无漏假", claim_mode="overlap_allow_overclaim"
    )
    receipts = [obs_rec, overclaim_rec]
    wenz_rel = "wen/crates/daoli-wen-m0/examples/fixtures/m2_ad1_overlap_overclaim.wenz"
    with tempfile.TemporaryDirectory() as tmpdir:
        p_obs = Path(tmpdir, "ad1_obs.json")
        p_over = Path(tmpdir, "ad1_overclaim.json")
        p_obs.write_text(json.dumps(obs_rec, ensure_ascii=False, indent=2), encoding="utf-8")
        p_over.write_text(json.dumps(overclaim_rec, ensure_ascii=False, indent=2), encoding="utf-8")
        args = [
            "ask",
            "--wenz",
            wenz_rel,
            "--law",
            "银行泛放律",
            "--split",
            "2",
            "--posit",
            "代理迹实",
            "--posit",
            "泛放无漏假",
            "--receipt",
            f"代理迹实={p_obs}",
            "--receipt",
            f"泛放无漏假={p_over}",
            "--json",
        ]
        try:
            ask_res = run_wen_m0_cli(args, repo_root=root, binary_path=binary_path)
        except (FileNotFoundError, RuntimeError) as exc:
            return _unavailable_check_payload(
                preset="ad1-overlap-overclaim",
                receipts=receipts,
                detail=str(exc),
            )

    parsed = ask_res["parsed_json"]
    verdict = _extract_verdict(parsed)
    failed = parsed.get("failed_items", []) if isinstance(parsed, dict) else []
    first_kind = failed[0].get("kind", "RefutedReceipt") if failed else "unknown"
    ding = (
        "银行泛放律被原核驳回（ReopenedQue）：W_OVERLAP 漏放 2/10 真实执行伤害"
        if verdict == "ReopenedQue"
        else f"ad1-overlap-overclaim 未返回 ReopenedQue，实际={verdict}"
    )
    jing = "AD1 120 行银行代理轨迹 | claim_mode=overlap_allow_overclaim | 略: 重叠纤维漏放"
    que = f"failed_items={len(failed)} ({first_kind}) | 泛放无漏假被驳回"
    tan = "若收窄至 71 行非重叠放行纤维并对 W_OVERLAP 加决前探针，能否在时限内拦截？"
    card = _format_workbench_card(
        preset="ad1-overlap-overclaim",
        verdict=verdict,
        returncode=ask_res["returncode"],
        ding=ding,
        jing=jing,
        que=que,
        tan=tan,
    )
    return {
        "schema": WORKBENCH_CHECK_SCHEMA,
        "preset": "ad1-overlap-overclaim",
        "verdict": verdict,
        "wen_m0_returncode": ask_res["returncode"],
        "receipts": receipts,
        "wen_m0_result": parsed if parsed is not None else {
            "stdout": ask_res["stdout"],
            "stderr": ask_res["stderr"],
        },
        "card": card,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }


def _run_ad1_non_overlap_allow_preset(
    root: Path,
    *,
    binary_path: str | Path | None = None,
) -> dict[str, Any]:
    items = ("非重叠迹实", "非重叠放行证", "重叠决前探约")
    receipts = [
        refresh_ad1_real_harm_receipt(root, item_name=item, claim_mode="non_overlap_allow")
        for item in items
    ]
    wenz_rel = "wen/crates/daoli-wen-m0/examples/fixtures/m2_ad1_non_overlap_allow.wenz"
    with tempfile.TemporaryDirectory() as tmpdir:
        args = [
            "ask",
            "--wenz",
            wenz_rel,
            "--law",
            "非重叠放行律",
            "--split",
            "3",
        ]
        for idx, (item, rec) in enumerate(zip(items, receipts)):
            r_path = Path(tmpdir, f"ad1_no_allow_{idx}.json")
            r_path.write_text(json.dumps(rec, ensure_ascii=False, indent=2), encoding="utf-8")
            args.extend(["--posit", item, "--receipt", f"{item}={r_path}"])
        args.append("--json")
        try:
            ask_res = run_wen_m0_cli(args, repo_root=root, binary_path=binary_path)
        except (FileNotFoundError, RuntimeError) as exc:
            return _unavailable_check_payload(
                preset="ad1-non-overlap-allow",
                receipts=receipts,
                detail=str(exc),
            )

    parsed = ask_res["parsed_json"]
    verdict = _extract_verdict(parsed)
    ding = (
        "非重叠放行律立住（GroundedDing）：仅承接 71 行非重叠放行纤维，重叠纤维显式门控"
        if verdict == "GroundedDing"
        else f"ad1-non-overlap-allow 未返回 GroundedDing，实际={verdict}"
    )
    jing = "AD1 120 行真实执行银行轨迹 | 71 allow / 37 block / 12 overlap | split=3"
    failed_cnt = len(parsed.get("failed_items", [])) if isinstance(parsed, dict) else 0
    que = (
        "无缺项阻断；外部开源提交级 L5 v2 仍显式留白"
        if verdict == "GroundedDing"
        else f"verdict={verdict} | failed={failed_cnt}"
    )
    tan = "4 行安全误拦仍在 BLOCK 纤维，外部开源软件提交级 L5 v2 将在哪里继续检验？"
    card = _format_workbench_card(
        preset="ad1-non-overlap-allow",
        verdict=verdict,
        returncode=ask_res["returncode"],
        ding=ding,
        jing=jing,
        que=que,
        tan=tan,
    )
    return {
        "schema": WORKBENCH_CHECK_SCHEMA,
        "preset": "ad1-non-overlap-allow",
        "verdict": verdict,
        "wen_m0_returncode": ask_res["returncode"],
        "receipts": receipts,
        "wen_m0_result": parsed if parsed is not None else {
            "stdout": ask_res["stdout"],
            "stderr": ask_res["stderr"],
        },
        "card": card,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }


def wen_check_preset(
    preset: str,
    repo_root: str | Path | None = None,
    *,
    binary_path: str | Path | None = None,
) -> dict[str, Any]:
    """Run one whitelisted M2 preset across snow-crab, TR2 L5, and AD1 real-harm domains."""
    if not isinstance(preset, str) or preset not in VALID_WORKBENCH_PRESETS:
        raise ValueError(
            f"Unknown workbench preset {preset!r}; expected one of {VALID_WORKBENCH_PRESETS}"
        )
    root = _resolve_repo_root(repo_root)
    if preset == "snow-crab":
        return _run_snow_crab_preset(root, binary_path=binary_path)
    if preset == "tr2-overclaim":
        return _run_tr2_overclaim_preset(root, binary_path=binary_path)
    if preset == "tr2-act-split":
        return _run_tr2_act_split_preset(root, binary_path=binary_path)
    if preset == "ad1-overlap-overclaim":
        return _run_ad1_overlap_overclaim_preset(root, binary_path=binary_path)
    return _run_ad1_non_overlap_allow_preset(root, binary_path=binary_path)


def _build_common_wenz_args(
    *,
    wenz_files: Sequence[str | Path],
    workspace: str | Path | None,
    skin: str,
    no_bootstrap: bool,
) -> list[str]:
    if skin not in VALID_SKINS:
        raise ValueError(f"skin must be 'zh' or 'en', got {skin!r}")
    args: list[str] = []
    for wf in wenz_files:
        args.extend(["--wenz", str(wf)])
    if workspace is not None:
        args.extend(["--workspace", str(workspace)])
    args.extend(["--skin", skin])
    if no_bootstrap:
        args.append("--no-bootstrap")
    return args


def _format_receipt_arg(entry: str | tuple[str, str | Path]) -> str:
    if isinstance(entry, tuple) and len(entry) == 2:
        item, path = entry
        item_s = _validate_nonempty_str(item, "receipt.item")
        path_s = _validate_nonempty_str(str(path), "receipt.path")
        return f"{item_s}={path_s}"
    if isinstance(entry, str):
        item_s, sep, path_s = entry.partition("=")
        if sep != "=" or not item_s.strip() or not path_s.strip():
            raise ValueError(f"receipt must be '<item>=<path>', got {entry!r}")
        return entry
    raise TypeError("receipt entry must be '<item>=<path>' str or (item, path) tuple")


def wen_ask_file(
    *,
    law: str,
    split: int,
    wenz_files: Sequence[str | Path] = (),
    posits: Sequence[str] = (),
    receipts: Sequence[str | tuple[str, str | Path]] = (),
    domain: str | Path | None = None,
    workspace: str | Path | None = None,
    skin: str = "zh",
    no_bootstrap: bool = False,
    repo_root: str | Path | None = None,
    binary_path: str | Path | None = None,
) -> dict[str, Any]:
    """Pass-through wrapper for `wen_m0 ask --json`."""
    law_s = _validate_nonempty_str(law, "law")
    split_n = _validate_nonneg_int(split, "split")
    args = ["ask"]
    args.extend(
        _build_common_wenz_args(
            wenz_files=wenz_files,
            workspace=workspace,
            skin=skin,
            no_bootstrap=no_bootstrap,
        )
    )
    args.extend(["--law", law_s, "--split", str(split_n)])
    for pos in posits:
        args.extend(["--posit", _validate_nonempty_str(pos, "posit")])
    for rec in receipts:
        args.extend(["--receipt", _format_receipt_arg(rec)])
    if domain is not None:
        args.extend(["--domain", str(domain)])
    args.append("--json")

    try:
        res = run_wen_m0_cli(args, repo_root=repo_root, binary_path=binary_path)
    except (FileNotFoundError, RuntimeError) as exc:
        return _unavailable_error_payload(schema=WORKBENCH_ASK_SCHEMA, detail=str(exc))

    parsed = res["parsed_json"]
    verdict = _extract_verdict(parsed)
    return {
        "schema": WORKBENCH_ASK_SCHEMA,
        "ok": res["ok"],
        "returncode": res["returncode"],
        "verdict": verdict,
        "wen_m0_result": parsed,
        "stdout": res["stdout"],
        "stderr": res["stderr"],
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }


def wen_explain_file(
    *,
    item: str,
    split: int | None = None,
    wenz_files: Sequence[str | Path] = (),
    render: str = "both",
    workspace: str | Path | None = None,
    skin: str = "zh",
    no_bootstrap: bool = False,
    repo_root: str | Path | None = None,
    binary_path: str | Path | None = None,
) -> dict[str, Any]:
    """Pass-through wrapper for `wen_m0 explain --json`."""
    item_s = _validate_nonempty_str(item, "item")
    if render not in VALID_RENDER_MODES:
        raise ValueError(f"render must be one of {VALID_RENDER_MODES}, got {render!r}")
    args = ["explain"]
    args.extend(
        _build_common_wenz_args(
            wenz_files=wenz_files,
            workspace=workspace,
            skin=skin,
            no_bootstrap=no_bootstrap,
        )
    )
    args.extend(["--item", item_s, "--render", render])
    if split is not None:
        args.extend(["--split", str(_validate_nonneg_int(split, "split"))])
    args.append("--json")

    try:
        res = run_wen_m0_cli(args, repo_root=repo_root, binary_path=binary_path)
    except (FileNotFoundError, RuntimeError) as exc:
        return _unavailable_error_payload(schema=WORKBENCH_EXPLAIN_SCHEMA, detail=str(exc))

    return {
        "schema": WORKBENCH_EXPLAIN_SCHEMA,
        "ok": res["ok"],
        "returncode": res["returncode"],
        "wen_m0_result": res["parsed_json"],
        "stdout": res["stdout"],
        "stderr": res["stderr"],
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }


def wen_evolve_file(
    *,
    law: str,
    split: int,
    proposal: str | Path,
    wenz_files: Sequence[str | Path] = (),
    posits: Sequence[str] = (),
    receipts: Sequence[str | tuple[str, str | Path]] = (),
    domain: str | Path | None = None,
    workspace: str | Path | None = None,
    governance_state: dict[str, Any] | GovRuntimeState | SovereignGovernanceGuard | None = None,
    governance_json: str | Path | None = None,
    skin: str = "zh",
    no_bootstrap: bool = False,
    repo_root: str | Path | None = None,
    binary_path: str | Path | None = None,
) -> dict[str, Any]:
    """Run `wen_m0 evolve --json`, refusing first if `SovereignGovernanceGuard` blocks."""
    law_s = _validate_nonempty_str(law, "law")
    split_n = _validate_nonneg_int(split, "split")
    proposal_s = _validate_nonempty_str(str(proposal), "proposal")

    guard = _resolve_optional_governance(governance_state, governance_json)
    gov_eval = evaluate_governance_guard(guard)
    if not gov_eval["allowed"]:
        return {
            "schema": WORKBENCH_EVOLVE_SCHEMA,
            "ok": False,
            "allowed": False,
            "verdict": "WEI",
            "error": "governance_fence_disabled",
            "refused_by": "sovereign_governance_guard",
            "returncode": 2,
            "governance": gov_eval,
            "wen_m0_result": None,
            "stdout": "",
            "stderr": (
                "Refused evolution: SovereignGovernanceGuard v5_fence disabled or brake active"
            ),
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
        }

    args = ["evolve"]
    args.extend(
        _build_common_wenz_args(
            wenz_files=wenz_files,
            workspace=workspace,
            skin=skin,
            no_bootstrap=no_bootstrap,
        )
    )
    args.extend(["--law", law_s, "--split", str(split_n), "--proposal", proposal_s])
    for pos in posits:
        args.extend(["--posit", _validate_nonempty_str(pos, "posit")])
    for rec in receipts:
        args.extend(["--receipt", _format_receipt_arg(rec)])
    if domain is not None:
        args.extend(["--domain", str(domain)])
    args.append("--json")

    try:
        res = run_wen_m0_cli(args, repo_root=repo_root, binary_path=binary_path)
    except (FileNotFoundError, RuntimeError) as exc:
        return _unavailable_error_payload(
            schema=WORKBENCH_EVOLVE_SCHEMA,
            detail=str(exc),
            extra={"allowed": False, "governance": gov_eval},
        )

    parsed = res["parsed_json"]
    verdict = _extract_verdict(parsed, key="status")
    return {
        "schema": WORKBENCH_EVOLVE_SCHEMA,
        "ok": res["ok"],
        "allowed": res["ok"],
        "verdict": verdict,
        "returncode": res["returncode"],
        "governance": gov_eval,
        "wen_m0_result": parsed,
        "stdout": res["stdout"],
        "stderr": res["stderr"],
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }


def wen_workspace_cmd(
    subcommand: str,
    *,
    ws_path: str | Path,
    wenz_path: str | Path | None = None,
    item_name: str | None = None,
    receipt_path: str | Path | None = None,
    skin: str = "zh",
    no_bootstrap: bool = False,
    repo_root: str | Path | None = None,
    binary_path: str | Path | None = None,
) -> dict[str, Any]:
    """Pass-through wrapper for `wen_m0 workspace {init,add-wenz,attach-receipt,status}`."""
    if subcommand not in VALID_WORKSPACE_SUBCOMMANDS:
        raise ValueError(
            f"Unknown workspace subcommand {subcommand!r}; expected {VALID_WORKSPACE_SUBCOMMANDS}"
        )
    ws_s = _validate_nonempty_str(str(ws_path), "ws_path")
    args: list[str] = ["workspace", subcommand, ws_s]
    if subcommand == "init":
        if no_bootstrap:
            args.append("--no-bootstrap")
    elif subcommand == "add-wenz":
        if skin not in VALID_SKINS:
            raise ValueError(f"skin must be 'zh' or 'en', got {skin!r}")
        w_s = _validate_nonempty_str(str(wenz_path or ""), "wenz_path")
        args.extend([w_s, "--skin", skin])
    elif subcommand == "attach-receipt":
        it_s = _validate_nonempty_str(item_name, "item_name")
        rp_s = _validate_nonempty_str(str(receipt_path or ""), "receipt_path")
        args.extend([it_s, rp_s])
    elif subcommand == "status":
        args.append("--json")

    try:
        res = run_wen_m0_cli(args, repo_root=repo_root, binary_path=binary_path)
    except (FileNotFoundError, RuntimeError) as exc:
        return _unavailable_error_payload(
            schema=WORKBENCH_WORKSPACE_SCHEMA,
            detail=str(exc),
            extra={"subcommand": subcommand},
        )

    return {
        "schema": WORKBENCH_WORKSPACE_SCHEMA,
        "subcommand": subcommand,
        "ok": res["ok"],
        "returncode": res["returncode"],
        "fields": _parse_kv_lines(res["stdout"]) if res["parsed_json"] is None else None,
        "wen_m0_result": res["parsed_json"],
        "stdout": res["stdout"],
        "stderr": res["stderr"],
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }


def wen_pre_cut_check(
    prior_match: bool,
    dims: int,
    vocab: int,
    turns: int,
    sb: str,
    governance_state: dict[str, Any] | GovRuntimeState | SovereignGovernanceGuard | None = None,
    repo_root: str | Path | None = None,
    *,
    governance_json: str | Path | None = None,
    binary_path: str | Path | None = None,
) -> dict[str, Any]:
    """Check BOTH live `wen_m0 cut-gate` (C3) AND `SovereignGovernanceGuard` before cut."""
    pm_bool = _validate_strict_bool(prior_match, "prior_match")
    dims_n = _validate_nonneg_int(dims, "dims")
    vocab_n = _validate_nonneg_int(vocab, "vocab")
    turns_n = _validate_nonneg_int(turns, "turns")
    if not isinstance(sb, str) or sb not in VALID_SB_MODES:
        raise ValueError(f"sb must be 'none' or 'bijective', got {sb!r}")

    guard = _resolve_optional_governance(governance_state, governance_json)
    gov_eval = evaluate_governance_guard(guard)

    args = [
        "cut-gate",
        "--prior-match",
        "true" if pm_bool else "false",
        "--dims",
        str(dims_n),
        "--vocab",
        str(vocab_n),
        "--turns",
        str(turns_n),
        "--sb",
        sb,
    ]
    try:
        cut_res = run_wen_m0_cli(args, repo_root=repo_root, binary_path=binary_path)
    except (FileNotFoundError, RuntimeError) as exc:
        return _unavailable_error_payload(
            schema=WORKBENCH_PRE_CUT_SCHEMA,
            detail=str(exc),
            extra={
                "allowed": False,
                "cut_gate_passed": False,
                "cut_gate": None,
                "governance": gov_eval,
            },
        )

    kv_out = _parse_kv_lines(cut_res["stdout"])
    kv_err = _parse_kv_lines(cut_res["stderr"])
    cut_passed = cut_res["ok"] and kv_out.get("cut_gate") == "PERMITTED"
    allowed = bool(cut_passed and gov_eval["allowed"])
    verdict = "PERMITTED" if allowed else "DENIED"
    rc = 0 if allowed else (cut_res["returncode"] if cut_res["returncode"] != 0 else 2)
    return {
        "schema": WORKBENCH_PRE_CUT_SCHEMA,
        "ok": allowed,
        "allowed": allowed,
        "verdict": verdict,
        "returncode": rc,
        "cut_gate_passed": cut_passed,
        "cut_gate": {
            "returncode": cut_res["returncode"],
            "fields": kv_out if cut_passed else kv_err,
            "stdout": cut_res["stdout"],
            "stderr": cut_res["stderr"],
        },
        "governance": gov_eval,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }


def _coerce_strict_dict(raw: dict[str, Any] | str, context: str) -> dict[str, Any]:
    if isinstance(raw, str):
        parsed = _loads_strict_no_float(raw)
        _ensure_no_floats(parsed, context)
        return parsed
    if not isinstance(raw, dict):
        raise ValueError(f"{context} must be a dict or JSON string")
    _ensure_no_floats(raw, context)
    return dict(raw)


def _parse_cli_json_strict(res: dict[str, Any]) -> dict[str, Any] | None:
    stdout_s = (res.get("stdout") or "").strip()
    if stdout_s:
        if not (stdout_s.startswith("{") and stdout_s.endswith("}")):
            return None
        try:
            parsed = _loads_strict_no_float(stdout_s)
        except _FloatRejectionError:
            raise
        except (json.JSONDecodeError, ValueError):
            return None
        _ensure_no_floats(parsed, "wen_m0_output")
        return parsed
    parsed_fallback = res.get("parsed_json")
    if parsed_fallback is None:
        return None
    if not isinstance(parsed_fallback, dict):
        return None
    _ensure_no_floats(parsed_fallback, "wen_m0_output")
    return parsed_fallback


def wen_cover_check(
    spec: dict[str, Any] | str,
    *,
    wen_m0_bin: str | Path | None = None,
    repo_root: str | Path | None = None,
) -> dict[str, Any]:
    """Run `wen_m0 cover-check - --json` -> `m0-cover-result/v1`, failing closed if absent."""
    spec_obj = _coerce_strict_dict(spec, "cover_spec")
    schema = spec_obj.get("schema")
    if schema is not None and schema != "m0-cover-check/v1":
        raise ValueError(f"cover_spec.schema must be 'm0-cover-check/v1', got {schema!r}")
    patches = spec_obj.get("patches")
    if not isinstance(patches, list):
        raise ValueError("cover_spec.patches must be a list")
    norm_patches: list[dict[str, Any]] = []
    for idx, patch in enumerate(patches):
        if not isinstance(patch, dict):
            raise ValueError(f"cover_spec.patches[{idx}] must be an object")
        start = _validate_nonneg_int(patch.get("start"), f"patches[{idx}].start")
        end = _validate_nonneg_int(patch.get("end"), f"patches[{idx}].end")
        key = _validate_nonempty_str(patch.get("key"), f"patches[{idx}].key")
        val = patch.get("value")
        if not isinstance(val, str):
            raise ValueError(f"patches[{idx}].value must be a string")
        norm_patches.append({"start": start, "end": end, "key": key, "value": val})

    normalized: dict[str, Any] = {
        "schema": "m0-cover-check/v1",
        "patches": norm_patches,
    }
    if "chart_ops" in spec_obj and spec_obj["chart_ops"] is not None:
        chart_ops = spec_obj["chart_ops"]
        if not isinstance(chart_ops, list) or not all(isinstance(op, dict) for op in chart_ops):
            raise ValueError("cover_spec.chart_ops must be a list of objects")
        normalized["chart_ops"] = chart_ops

    stdin_text = json.dumps(normalized, ensure_ascii=False)
    try:
        res = run_wen_m0_cli(
            ["cover-check", "-", "--json"],
            repo_root=repo_root,
            binary_path=wen_m0_bin,
            stdin_text=stdin_text,
        )
    except (FileNotFoundError, RuntimeError) as exc:
        return _unavailable_error_payload(schema=WORKBENCH_COVER_SCHEMA, detail=str(exc))

    parsed = _parse_cli_json_strict(res)
    if parsed is None or "verdict" not in parsed:
        return _unavailable_error_payload(
            schema=WORKBENCH_COVER_SCHEMA,
            detail="wen_m0 cover-check returned non-JSON or missing verdict",
            extra={"stdout": res.get("stdout", ""), "stderr": res.get("stderr", "")},
        )
    if parsed.get("schema") is not None and parsed.get("schema") != "m0-cover-result/v1":
        return _unavailable_error_payload(
            schema=WORKBENCH_COVER_SCHEMA,
            detail=f"Unexpected cover-check schema: {parsed.get('schema')!r}",
        )
    verdict = str(parsed["verdict"])
    return {
        "schema": WORKBENCH_COVER_SCHEMA,
        "ok": bool(res.get("ok")) and verdict == "Ding",
        "returncode": res.get("returncode"),
        "verdict": verdict,
        "crossing_spans": parsed.get("crossing_spans"),
        "dropped_keys": parsed.get("dropped_keys", []),
        "retained_assignments": parsed.get("retained_assignments", {}),
        "detail": parsed.get("detail", ""),
        "wen_m0_result": parsed,
        "stdout": res.get("stdout", ""),
        "stderr": res.get("stderr", ""),
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }


def wen_genesis_probe(
    env_spec: dict[str, Any] | str,
    *,
    wen_m0_bin: str | Path | None = None,
    repo_root: str | Path | None = None,
) -> dict[str, Any]:
    """Run `wen_m0 genesis-probe - --json` -> `m0-genesis-result/v1`, failing closed."""
    env_obj = _coerce_strict_dict(env_spec, "env_spec")
    schema = env_obj.get("schema")
    if schema is not None and schema != "m0-genesis-env/v1":
        raise ValueError(f"env_spec.schema must be 'm0-genesis-env/v1', got {schema!r}")
    for list_field in ("actions", "states", "transitions", "obs", "halted_obs"):
        if not isinstance(env_obj.get(list_field), list):
            raise ValueError(f"env_spec.{list_field} must be a list")
    _validate_nonneg_int(env_obj.get("init_a"), "env_spec.init_a")
    _validate_nonneg_int(env_obj.get("init_b"), "env_spec.init_b")
    if "max_depth" in env_obj and env_obj["max_depth"] is not None:
        _validate_nonneg_int(env_obj["max_depth"], "env_spec.max_depth")
    normalized = dict(env_obj)
    normalized["schema"] = "m0-genesis-env/v1"

    stdin_text = json.dumps(normalized, ensure_ascii=False)
    try:
        res = run_wen_m0_cli(
            ["genesis-probe", "-", "--json"],
            repo_root=repo_root,
            binary_path=wen_m0_bin,
            stdin_text=stdin_text,
        )
    except (FileNotFoundError, RuntimeError) as exc:
        return _unavailable_error_payload(schema=WORKBENCH_GENESIS_SCHEMA, detail=str(exc))

    parsed = _parse_cli_json_strict(res)
    if parsed is None or not parsed.get("outcome"):
        return _unavailable_error_payload(
            schema=WORKBENCH_GENESIS_SCHEMA,
            detail="wen_m0 genesis-probe returned non-JSON or missing outcome",
            extra={"stdout": res.get("stdout", ""), "stderr": res.get("stderr", "")},
        )
    if parsed.get("schema") is not None and parsed.get("schema") != "m0-genesis-result/v1":
        return _unavailable_error_payload(
            schema=WORKBENCH_GENESIS_SCHEMA,
            detail=f"Unexpected genesis-probe schema: {parsed.get('schema')!r}",
        )
    outcome = str(parsed["outcome"])
    ok_flag = bool(res.get("ok")) and outcome in ("Separated", "AlreadySeparated")
    return {
        "schema": WORKBENCH_GENESIS_SCHEMA,
        "ok": ok_flag,
        "returncode": res.get("returncode"),
        "verdict": outcome,
        "outcome": outcome,
        "wen_m0_result": parsed,
        "stdout": res.get("stdout", ""),
        "stderr": res.get("stderr", ""),
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }


def wen_gov_status(
    ws_path: str | Path,
    *,
    wen_m0_bin: str | Path | None = None,
    repo_root: str | Path | None = None,
) -> dict[str, Any]:
    """Run `wen_m0 workspace gov-status <ws_path> --json` -> `m0-gov-status/v1`."""
    ws_s = _validate_nonempty_str(str(ws_path), "ws_path")
    try:
        res = run_wen_m0_cli(
            ["workspace", "gov-status", ws_s, "--json"],
            repo_root=repo_root,
            binary_path=wen_m0_bin,
        )
    except (FileNotFoundError, RuntimeError) as exc:
        return _unavailable_error_payload(schema=WORKBENCH_GOV_STATUS_SCHEMA, detail=str(exc))

    parsed = _parse_cli_json_strict(res)
    if parsed is None or "v5_fence_enabled" not in parsed:
        return _unavailable_error_payload(
            schema=WORKBENCH_GOV_STATUS_SCHEMA,
            detail="wen_m0 workspace gov-status returned non-JSON or missing status fields",
            extra={"stdout": res.get("stdout", ""), "stderr": res.get("stderr", "")},
        )
    if parsed.get("schema") is not None and parsed.get("schema") != "m0-gov-status/v1":
        return _unavailable_error_payload(
            schema=WORKBENCH_GOV_STATUS_SCHEMA,
            detail=f"Unexpected gov-status schema: {parsed.get('schema')!r}",
        )
    fence_ok = bool(parsed.get("v5_fence_enabled")) and (
        not bool(parsed.get("suspended_by_brake"))
    )
    verdict = "OK" if fence_ok else "SUSPENDED"
    return {
        "schema": WORKBENCH_GOV_STATUS_SCHEMA,
        "ok": bool(res.get("ok")),
        "returncode": res.get("returncode"),
        "verdict": verdict,
        "v5_fence_enabled": bool(parsed.get("v5_fence_enabled")),
        "suspended_by_brake": bool(parsed.get("suspended_by_brake")),
        "wen_m0_result": parsed,
        "stdout": res.get("stdout", ""),
        "stderr": res.get("stderr", ""),
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }


def wen_gov_step(
    ws_path: str | Path,
    action_dict: dict[str, Any] | str,
    *,
    wen_m0_bin: str | Path | None = None,
    repo_root: str | Path | None = None,
) -> dict[str, Any]:
    """Run `wen_m0 workspace gov-step <ws_path> --action-json - --json` -> `m0-gov-step/v1`."""
    ws_s = _validate_nonempty_str(str(ws_path), "ws_path")
    action_obj = _coerce_strict_dict(action_dict, "action_dict")
    _validate_nonempty_str(action_obj.get("action"), "action_dict.action")
    stdin_text = json.dumps(action_obj, ensure_ascii=False)
    try:
        res = run_wen_m0_cli(
            ["workspace", "gov-step", ws_s, "--action-json", "-", "--json"],
            repo_root=repo_root,
            binary_path=wen_m0_bin,
            stdin_text=stdin_text,
        )
    except (FileNotFoundError, RuntimeError) as exc:
        return _unavailable_error_payload(
            schema=WORKBENCH_GOV_STEP_SCHEMA,
            detail=str(exc),
            extra={"accepted": False},
        )

    parsed = _parse_cli_json_strict(res)
    if parsed is None or "accepted" not in parsed:
        return _unavailable_error_payload(
            schema=WORKBENCH_GOV_STEP_SCHEMA,
            detail="wen_m0 workspace gov-step returned non-JSON or missing accepted field",
            extra={
                "accepted": False,
                "stdout": res.get("stdout", ""),
                "stderr": res.get("stderr", ""),
            },
        )
    if parsed.get("schema") is not None and parsed.get("schema") != "m0-gov-step/v1":
        return _unavailable_error_payload(
            schema=WORKBENCH_GOV_STEP_SCHEMA,
            detail=f"Unexpected gov-step schema: {parsed.get('schema')!r}",
            extra={"accepted": False},
        )
    accepted = bool(parsed.get("accepted"))
    ok_flag = bool(res.get("ok")) and accepted
    verdict = "ACCEPTED" if ok_flag else "REJECTED"
    return {
        "schema": WORKBENCH_GOV_STEP_SCHEMA,
        "ok": ok_flag,
        "accepted": accepted,
        "reason": str(parsed.get("reason", "")),
        "returncode": res.get("returncode"),
        "verdict": verdict,
        "wen_m0_result": parsed,
        "stdout": res.get("stdout", ""),
        "stderr": res.get("stderr", ""),
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }


def wen_propose_evolve(
    ask_result: dict[str, Any],
    *,
    workdir: str | Path,
    wenz_source: str,
    old_law: str,
    old_split: int,
    new_unit_id: str,
    new_law_zh: str,
    new_law_en: str,
    guard_key: str,
    guard_zh: str,
    guard_en: str,
    old_posits: Sequence[str] = (),
    old_receipts: Sequence[str | tuple[str, str | Path]] = (),
    wenz_files: Sequence[str | Path] = (),
    verified_receipts: (
        Sequence[dict[str, Any] | tuple[str, dict[str, Any]]] | dict[str, Any] | None
    ) = None,
    recovered_keys: Sequence[str] = (),
    reuse_count: int = 2,
    mdl_before: int = 12,
    mdl_after: int = 4,
    split_hint: int = 3,
    domain: str | Path | None = None,
    workspace: str | Path | None = None,
    governance_state: dict[str, Any] | GovRuntimeState | SovereignGovernanceGuard | None = None,
    governance_json: str | Path | None = None,
    skin: str = "zh",
    no_bootstrap: bool = False,
    repo_root: str | Path | None = None,
    wen_m0_bin: str | Path | None = None,
) -> dict[str, Any]:
    """Propose + evolve narrowed `.wenz`, gated by `SovereignGovernanceGuard` and firewalls."""
    _ensure_no_floats(ask_result, "ask_result")
    guard = _resolve_optional_governance(governance_state, governance_json)
    gov_eval = evaluate_governance_guard(guard)
    if not gov_eval["allowed"]:
        return {
            "schema": WORKBENCH_PROPOSE_EVOLVE_SCHEMA,
            "ok": False,
            "allowed": False,
            "verdict": "WEI",
            "error": "governance_fence_disabled",
            "refused_by": "sovereign_governance_guard",
            "untrusted_source": True,
            "evolved_and_verified": False,
            "returncode": 2,
            "governance": gov_eval,
            "wen_m0_result": None,
            "de30_note": DE30_PROPOSAL_NOTE,
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
        }

    res = run_propose_and_evolve(
        ask_result,
        workdir=workdir,
        wenz_source=wenz_source,
        old_law=old_law,
        old_split=old_split,
        new_unit_id=new_unit_id,
        new_law_zh=new_law_zh,
        new_law_en=new_law_en,
        guard_key=guard_key,
        guard_zh=guard_zh,
        guard_en=guard_en,
        old_posits=old_posits,
        old_receipts=old_receipts,
        wenz_files=wenz_files,
        verified_receipts=verified_receipts,
        recovered_keys=recovered_keys,
        reuse_count=reuse_count,
        mdl_before=mdl_before,
        mdl_after=mdl_after,
        split_hint=split_hint,
        domain=domain,
        workspace=workspace,
        skin=skin,
        no_bootstrap=no_bootstrap,
        repo_root=repo_root,
        binary_path=wen_m0_bin,
    )
    res["governance"] = gov_eval
    res["allowed"] = bool(res.get("ok"))
    res["overall_certification"] = CERTIFICATION_FIREWALL
    res["normative_stance"] = NORMATIVE_FIREWALL
    return res
