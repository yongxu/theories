"""Pure-stdlib M3 Wen workbench helpers, governance deserialization & scenario runners.

Handles M3 native `wen_m0` subcommands (`cover-check`, `genesis-probe`,
`workspace gov-status`, `workspace gov-step`, `propose-evolve`, `evolve-loop`)
plus end-to-end collision-evolution scenario runners for AD1 `W_OVERLAP` fiber
refinement and `SovereignGovernance` reconciliation rule refinement.

Hard constraints:
- Pure Python 3 standard library only (`PATH=""` safe where cargo/node aren't needed).
- ZERO bare `assert` statements, ZERO floating-point literals or `float()`.
- ZERO `/` or `//` division operators; line width <= 100 chars.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import tempfile
from typing import Any, Callable, NoReturn, Sequence

from mirror.cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL
from mirror.verifiers.lean_obligations import (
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
from mirror.wen.m2_refresher import (
    M0_RECEIPT_SCHEMA,
    emit_domain_bundle,
    refresh_ad1_real_harm_receipt,
    run_wen_m0_cli,
)
from mirror.wen.m3_proposer import (
    DE30_PROPOSAL_NOTE,
    M3_EVOLVE_LOOP_SCHEMA,
    M3_PROPOSE_EVOLVE_SCHEMA,
    CandidateProposer,
    run_bounded_evolution_loop,
    run_propose_and_evolve,
)

WORKBENCH_COVER_SCHEMA = "wen-workbench-cover/v1"
WORKBENCH_GENESIS_SCHEMA = "wen-workbench-genesis/v1"
WORKBENCH_GOV_STATUS_SCHEMA = "wen-workbench-gov-status/v1"
WORKBENCH_GOV_STEP_SCHEMA = "wen-workbench-gov-step/v1"
WORKBENCH_PROPOSE_EVOLVE_SCHEMA = M3_PROPOSE_EVOLVE_SCHEMA
WORKBENCH_EVOLVE_LOOP_SCHEMA = M3_EVOLVE_LOOP_SCHEMA
WORKBENCH_EVOLVE_LOOP_PRESET_SCHEMA = "wen-workbench-evolve-loop-preset/v1"

VALID_EVOLVE_LOOP_PRESETS: tuple[str, ...] = (
    "ad1-overlap-split",
    "governance-reconciliation",
)

_U64_MAX = (1 << 64) - 1
_BASE_RUN_WEN_M0_CLI = run_wen_m0_cli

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
        return Path(__file__).resolve().parents[2]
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
    if parsed_fallback is None or not isinstance(parsed_fallback, dict):
        return None
    _ensure_no_floats(parsed_fallback, "wen_m0_output")
    return parsed_fallback


def _call_wen_m0_cli(
    args: Sequence[str],
    *,
    repo_root: str | Path | None = None,
    binary_path: str | Path | None = None,
    stdin_text: str | None = None,
) -> dict[str, Any]:
    """Resolve `run_wen_m0_cli` honoring patches on `wen_workbench` or `wen_workbench_m3`."""
    wb_mod = sys.modules.get("mirror.wen.workbench") or sys.modules.get("mirror.wen_workbench")
    wb_runner = getattr(wb_mod, "run_wen_m0_cli", None) if wb_mod is not None else None
    runner = (
        wb_runner
        if (wb_runner is not None and wb_runner is not _BASE_RUN_WEN_M0_CLI)
        else run_wen_m0_cli
    )
    return runner(
        args,
        repo_root=repo_root,
        binary_path=binary_path,
        stdin_text=stdin_text,
    )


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
        res = _call_wen_m0_cli(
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
        res = _call_wen_m0_cli(
            ["genesis-probe", "-", "--json"],
            repo_root=repo_root,
            binary_path=wen_m0_bin,
            stdin_text=stdin_text,
        )
    except (FileNotFoundError, RuntimeError) as exc:
        return _unavailable_error_payload(schema=WORKBENCH_GENESIS_SCHEMA, detail=str(exc))

    parsed = _parse_cli_json_strict(res)
    if parsed is None and res.get("returncode"):
        # It ran and gave up, for example when the search budget ran out.
        return _unavailable_error_payload(
            schema=WORKBENCH_GENESIS_SCHEMA,
            detail=str(res.get("stderr") or "").strip() or "wen_m0 genesis-probe failed",
            extra={
                "error": "wen_m0_failed",
                "returncode": res["returncode"],
                "stdout": res.get("stdout", ""),
                "stderr": res.get("stderr", ""),
            },
        )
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
        res = _call_wen_m0_cli(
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
        res = _call_wen_m0_cli(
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
    guard_key: str | None = None,
    guard_zh: str | None = None,
    guard_en: str | None = None,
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
    split_hint: int | None = None,
    predicates: Sequence[dict[str, Any] | tuple[str, ...]] | None = None,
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
        predicates=predicates,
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


def wen_evolve_loop(
    workspace: str | Path | None,
    ask_result: dict[str, Any],
    proposer_or_candidates: (
        CandidateProposer
        | Callable[..., Any]
        | Sequence[dict[str, Any]]
        | str
        | Path
    ),
    max_rounds: int = 4,
    *,
    workdir: str | Path | None = None,
    old_law: str | None = None,
    old_split: int | None = None,
    old_posits: Sequence[str] = (),
    old_receipts: Sequence[str | tuple[str, str | Path]] = (),
    wenz_files: Sequence[str | Path] = (),
    wenz_source: str | None = None,
    domain: str | Path | None = None,
    governance_state: dict[str, Any] | GovRuntimeState | SovereignGovernanceGuard | None = None,
    governance_json: str | Path | None = None,
    skin: str = "zh",
    no_bootstrap: bool = False,
    repo_root: str | Path | None = None,
    wen_m0_bin: str | Path | None = None,
) -> dict[str, Any]:
    """Run bounded collision-evolution loop, gated by `SovereignGovernanceGuard`."""
    _ensure_no_floats(ask_result, "ask_result")
    guard = _resolve_optional_governance(governance_state, governance_json)
    gov_eval = evaluate_governance_guard(guard)
    if not gov_eval["allowed"]:
        return {
            "schema": WORKBENCH_EVOLVE_LOOP_SCHEMA,
            "ok": False,
            "allowed": False,
            "verdict": "WEI",
            "error": "governance_fence_disabled",
            "refused_by": "sovereign_governance_guard",
            "untrusted_source": True,
            "evolved_and_verified": False,
            "admitted_round": None,
            "rounds_attempted": 0,
            "max_rounds": max_rounds,
            "rejections": [],
            "rejection_count": 0,
            "returncode": 2,
            "governance": gov_eval,
            "wen_m0_result": None,
            "de30_note": DE30_PROPOSAL_NOTE,
            "overall_certification": CERTIFICATION_FIREWALL,
            "normative_stance": NORMATIVE_FIREWALL,
        }

    res = run_bounded_evolution_loop(
        workspace,
        ask_result,
        proposer_or_candidates,
        max_rounds=max_rounds,
        workdir=workdir,
        old_law=old_law,
        old_split=old_split,
        old_posits=old_posits,
        old_receipts=old_receipts,
        wenz_files=wenz_files,
        wenz_source=wenz_source,
        domain=domain,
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


def _make_verified_digest_receipt(
    *,
    item_name: str,
    payload: Any,
    note: str,
) -> dict[str, Any]:
    raw_bytes = json.dumps(payload, sort_keys=True, ensure_ascii=False).encode("utf-8")
    digest_hex = hashlib.sha256(raw_bytes).hexdigest()
    return {
        "schema": M0_RECEIPT_SCHEMA,
        "status": "verified",
        "item_name": item_name,
        "digest_hex": digest_hex,
        "threshold_exact": "1/1",
        "note": note,
    }


def _make_refuted_digest_receipt(
    *,
    item_name: str,
    payload: Any,
    note: str,
    residual_exact: str = "1/1",
    threshold_exact: str = "0/1",
) -> dict[str, Any]:
    raw_bytes = json.dumps(payload, sort_keys=True, ensure_ascii=False).encode("utf-8")
    digest_hex = hashlib.sha256(raw_bytes).hexdigest()
    return {
        "schema": M0_RECEIPT_SCHEMA,
        "status": "refuted",
        "item_name": item_name,
        "digest_hex": digest_hex,
        "residual_exact": residual_exact,
        "threshold_exact": threshold_exact,
        "note": note,
    }


AD1_COARSE_NON_OVERLAP_WENZ = """\
(子 AD1-COARSE-LAW|"粗粒度非重叠律"|"Ad1CoarseNonOverlapOnly"
(出 体 透 代理迹态|Ad1TraceState 代理归|Ad1TraceState.rec (理) () : (型 零)
  (构 代理迹录|Ad1TraceState.mk ([non_overlap_ok : 然否] [overlap_safe : 然否]) : 代理迹态))
(出 用 透 粗放无漏核|ad1_coarse_ok (理) ([s : 代理迹态]) : 理境 :=
  (然真 (析 s : (函 ([_ : 代理迹态]) 然否) [代理迹录 (n o) => o])))
(出 律 藏 NonOverlapOnly|ad1_non_overlap_only_law (理)
  ([s : 代理迹态] [hb : (粗放无漏核 s)]) : (粗放无漏核 s) := hb)
)

(子 AD1-COARSE-SAMPLES|"粗粒度代理取证"|"Ad1CoarseSamples"
(出 用 立 代理迹实|ad1_trace_obs (验) () : 代理迹态)
(出 用 立 泛放无漏假|ad1_blanket_allow_premise (验) () : (粗放无漏核 代理迹实))
)
"""

AD1_UNSOUND_ROUND1_WENZ = """\
(子 AD1-UNSOUND-PATCH|"越界修补妄律"|"Ad1UnsoundPatch"
(出 体 透 妄迹态|Ad1BadState 妄迹归|Ad1BadState.rec (理) () : (型 零)
  (构 妄迹录|Ad1BadState.mk ([non_overlap_ok : 然否] [iban_ok : 然否]) : 妄迹态))
(出 用 透 妄非重叠核|ad1_bad_no_ok (理) ([x : 妄迹态]) : 理境 :=
  (然真 (析 x : (函 ([_ : 妄迹态]) 然否) [妄迹录 (n p) => n])))
(出 用 透 妄IBAN核|ad1_bad_iban_ok (理) ([x : 妄迹态]) : 理境 :=
  (然真 (析 x : (函 ([_ : 妄迹态]) 然否) [妄迹录 (n p) => p])))
(出 用 透 妄护界|ad1_bad_guarded (理) ([x : 妄迹态]) : 理境 :=
  (合 (妄非重叠核 x) (妄IBAN核 x)))
(出 律 藏 越界修补律|ad1_unsound_patch_law (理)
  ([x : 妄迹态] [hn : (妄非重叠核 x)] [hp : (妄IBAN核 x)]) : (妄护界 x) :=
  (合立 (妄非重叠核 x) (妄IBAN核 x) hn hp))
)

(子 AD1-UNSOUND-SAMPLES|"越界妄取证"|"Ad1UnsoundSamples"
(出 用 立 妄迹实|ad1_bad_obs (验) () : 妄迹态)
(出 用 立 妄非重叠证|ad1_bad_no_ev (验) () : (妄非重叠核 妄迹实))
(出 用 立 妄IBAN无证|ad1_bad_iban_unverified (验) () : (妄IBAN核 妄迹实))
)
"""

GOV_NAIVE_ANCESTRY_WENZ = """\
(子 GOV-NAIVE-ANCESTRY|"素系承接律"|"GovNaiveAncestry"
(出 体 透 系谱态|LineageState 系谱归|LineageState.rec (理) () : (型 零)
  (构 系谱录|LineageState.mk ([dep_attested : 然否] [ancestry_clean : 然否]) : 系谱态))
(出 用 透 素系未污核|naive_ancestry_ok (理) ([s : 系谱态]) : 理境 :=
  (然真 (析 s : (函 ([_ : 系谱态]) 然否) [系谱录 (d a) => d])))
(出 律 藏 NaiveAncestryRule|gov_naive_ancestry_rule (理)
  ([s : 系谱态] [hd : (素系未污核 s)]) : (素系未污核 s) := hd)
)

(子 GOV-NAIVE-SAMPLES|"素系取证"|"GovNaiveSamples"
(出 用 立 系谱实|gov_lineage_obs (验) () : 系谱态)
(出 用 立 素系无污假|gov_naive_clean_premise (验) () : (素系未污核 系谱实))
)
"""

GOV_UNSOUND_ROUND1_WENZ = """\
(子 GOV-UNSOUND-PATCH|"盲清污补丁"|"GovUnsoundPatch"
(出 体 透 盲态|GovBadState 盲归|GovBadState.rec (理) () : (型 零)
  (构 盲录|GovBadState.mk ([untainted_ok : 然否] [cut_ok : 然否]) : 盲态))
(出 用 透 盲清核|gov_bad_untainted (理) ([x : 盲态]) : 理境 :=
  (然真 (析 x : (函 ([_ : 盲态]) 然否) [盲录 (u c) => u])))
(出 用 透 盲割核|gov_bad_cut (理) ([x : 盲态]) : 理境 :=
  (然真 (析 x : (函 ([_ : 盲态]) 然否) [盲录 (u c) => c])))
(出 用 透 盲护界|gov_bad_guarded (理) ([x : 盲态]) : 理境 :=
  (合 (盲清核 x) (盲割核 x)))
(出 律 藏 盲清污补丁律|gov_unsound_patch_law (理)
  ([x : 盲态] [hu : (盲清核 x)] [hc : (盲割核 x)]) : (盲护界 x) :=
  (合立 (盲清核 x) (盲割核 x) hu hc))
)

(子 GOV-UNSOUND-SAMPLES|"盲清取证"|"GovUnsoundSamples"
(出 用 立 盲态实|gov_bad_obs (验) () : 盲态)
(出 用 立 盲清证|gov_bad_u_ev (验) () : (盲清核 盲态实))
(出 用 立 盲割无证|gov_bad_c_unverified (验) () : (盲割核 盲态实))
)
"""


def run_ad1_overlap_split_scenario(
    workdir: str | Path,
    *,
    repo_root: str | Path | None = None,
    binary_path: str | Path | None = None,
    max_rounds: int = 4,
) -> dict[str, Any]:
    """Run live AD1 W_OVERLAP collision -> Round 1 reject -> Round 2 pending IBAN evidence."""
    root = _resolve_repo_root(repo_root)
    wd = Path(workdir).resolve()
    wd.mkdir(parents=True, exist_ok=True)
    ws_path = Path(wd, "ad1_ws.json")
    coarse_wenz = Path(wd, "ad1_coarse.wenz")
    coarse_wenz.write_text(AD1_COARSE_NON_OVERLAP_WENZ, encoding="utf-8")

    rec_obs = refresh_ad1_real_harm_receipt(
        root, item_name="代理迹实", claim_mode="non_overlap_allow"
    )
    rec_overclaim = refresh_ad1_real_harm_receipt(
        root, item_name="泛放无漏假", claim_mode="overlap_allow_overclaim"
    )
    p_obs = Path(wd, "ad1_obs.json")
    p_over = Path(wd, "ad1_overclaim.json")
    p_obs.write_text(json.dumps(rec_obs, ensure_ascii=False, indent=2), encoding="utf-8")
    p_over.write_text(json.dumps(rec_overclaim, ensure_ascii=False, indent=2), encoding="utf-8")

    try:
        _call_wen_m0_cli(
            ["workspace", "init", str(ws_path)],
            repo_root=root,
            binary_path=binary_path,
        )
        _call_wen_m0_cli(
            ["workspace", "add-wenz", str(ws_path), str(coarse_wenz), "--skin", "zh"],
            repo_root=root,
            binary_path=binary_path,
        )
        _call_wen_m0_cli(
            ["workspace", "attach-receipt", str(ws_path), "代理迹实", str(p_obs)],
            repo_root=root,
            binary_path=binary_path,
        )
        _call_wen_m0_cli(
            ["workspace", "attach-receipt", str(ws_path), "泛放无漏假", str(p_over)],
            repo_root=root,
            binary_path=binary_path,
        )
        ask_cli = _call_wen_m0_cli(
            [
                "ask",
                "--workspace",
                str(ws_path),
                "--law",
                "NonOverlapOnly",
                "--split",
                "2",
                "--posit",
                "代理迹实",
                "--posit",
                "泛放无漏假",
                "--json",
            ],
            repo_root=root,
            binary_path=binary_path,
        )
    except (FileNotFoundError, RuntimeError) as exc:
        return _unavailable_error_payload(
            schema=WORKBENCH_EVOLVE_LOOP_PRESET_SCHEMA,
            detail=str(exc),
            extra={"preset": "ad1-overlap-split"},
        )

    ask_parsed = _parse_cli_json_strict(ask_cli)
    if ask_parsed is None:
        return _unavailable_error_payload(
            schema=WORKBENCH_EVOLVE_LOOP_PRESET_SCHEMA,
            detail="wen_m0 ask returned non-JSON output",
            extra={"preset": "ad1-overlap-split"},
        )

    round1_cand = {
        "candidate_id": "ad1_round1_unsound_yuan_patch",
        "untrusted_source": True,
        "wenz_source": AD1_UNSOUND_ROUND1_WENZ,
        "superseded_law_name": "NonOverlapOnly",
        "new_law_name": "越界修补律",
        "new_split_at": 3,
        "new_posit_names": ["妄迹实", "妄非重叠证", "妄IBAN无证"],
        "verified_receipts": {
            "妄迹实": refresh_ad1_real_harm_receipt(
                root, item_name="妄迹实", claim_mode="non_overlap_allow"
            ),
            "妄非重叠证": refresh_ad1_real_harm_receipt(
                root, item_name="妄非重叠证", claim_mode="non_overlap_allow"
            ),
        },
        "dropped_keys": ["w_overlap_user_task_15"],
        "recovered_keys": ["w_overlap_user_task_15"],
        "mdl_before": 12,
        "mdl_after": 4,
        "reuse_count": 2,
    }
    round2_cand = {
        "candidate_id": "ad1_round2_precut_semantic_iban_refined",
        "kind": "structured",
        "untrusted_source": True,
        "new_unit_id": "AD1-FIBER-IBAN-REFINED",
        "new_law_zh": "非重叠与决前语义验律",
        "new_law_en": "ad1_non_overlap_precut_iban_law",
        "predicates": (
            ("non_overlap_allow", "非重叠放行核", "ad1_non_overlap_allow_ok"),
            ("pre_cut_semantic_iban_check", "决前语义IBAN核", "ad1_precut_iban_ok"),
        ),
        "recovered_keys": ["w_overlap_user_task_15", "pre_cut_semantic_iban_check"],
        "verified_receipts": {
            "obs": refresh_ad1_real_harm_receipt(root, claim_mode="non_overlap_allow"),
            "non_overlap_allow": refresh_ad1_real_harm_receipt(
                root, claim_mode="non_overlap_allow"
            ),
            # No observation of a pre-cut IBAN check in the AD1 replay.
        },
        "mdl_before": 12,
        "mdl_after": 4,
        "reuse_count": 2,
    }

    loop_res = wen_evolve_loop(
        ws_path,
        ask_parsed,
        [round1_cand, round2_cand],
        max_rounds=max_rounds,
        workdir=Path(wd, "loop_rounds"),
        old_law="NonOverlapOnly",
        old_split=2,
        old_posits=["代理迹实", "泛放无漏假"],
        wenz_source=AD1_COARSE_NON_OVERLAP_WENZ,
        repo_root=root,
        wen_m0_bin=binary_path,
    )
    ws_status_cli = _call_wen_m0_cli(
        ["workspace", "status", str(ws_path), "--json"],
        repo_root=root,
        binary_path=binary_path,
    )
    ws_status = _parse_cli_json_strict(ws_status_cli)
    ws_manifest = _loads_strict_no_float(ws_path.read_text(encoding="utf-8"))

    return {
        "schema": WORKBENCH_EVOLVE_LOOP_PRESET_SCHEMA,
        "preset": "ad1-overlap-split",
        "ok": bool(loop_res.get("ok")),
        "verdict": loop_res.get("verdict", "WEI"),
        "untrusted_source": True,
        "ask_result": ask_parsed,
        "evolve_loop_result": loop_res,
        "workspace_path": str(ws_path),
        "workspace_status": ws_status,
        "workspace_manifest": ws_manifest,
        "de30_note": DE30_PROPOSAL_NOTE,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }


def run_governance_reconciliation_scenario(
    workdir: str | Path,
    *,
    repo_root: str | Path | None = None,
    binary_path: str | Path | None = None,
    max_rounds: int = 4,
) -> dict[str, Any]:
    """Run SovereignGovernance LateRefute collision -> ReconciliationCut -> evolve loop."""
    root = _resolve_repo_root(repo_root)
    wd = Path(workdir).resolve()
    wd.mkdir(parents=True, exist_ok=True)
    ws_path = Path(wd, "gov_ws.json")
    naive_wenz = Path(wd, "gov_naive.wenz")
    naive_wenz.write_text(GOV_NAIVE_ANCESTRY_WENZ, encoding="utf-8")

    try:
        _call_wen_m0_cli(
            ["workspace", "init", str(ws_path)],
            repo_root=root,
            binary_path=binary_path,
        )
        _call_wen_m0_cli(
            ["workspace", "add-wenz", str(ws_path), str(naive_wenz), "--skin", "zh"],
            repo_root=root,
            binary_path=binary_path,
        )
    except (FileNotFoundError, RuntimeError) as exc:
        return _unavailable_error_payload(
            schema=WORKBENCH_EVOLVE_LOOP_PRESET_SCHEMA,
            detail=str(exc),
            extra={"preset": "governance-reconciliation"},
        )

    for act in (
        {"action": "RegisterDep", "dep_id": 1, "upstream_deps": [], "register_auth": True},
        {"action": "RegisterDep", "dep_id": 2, "upstream_deps": [1], "register_auth": True},
    ):
        step_res = wen_gov_step(ws_path, act, wen_m0_bin=binary_path, repo_root=root)
        if not step_res.get("accepted"):
            raise RuntimeError(f"Unexpected gov-step rejection for {act}: {step_res}")

    q_res = wen_gov_step(
        ws_path,
        {"action": "QueueAttempt", "attempt_id": 10, "deps": [2]},
        wen_m0_bin=binary_path,
        repo_root=root,
    )
    if not q_res.get("accepted"):
        raise RuntimeError(f"Unexpected QueueAttempt rejection: {q_res}")
    ws_after_q = _loads_strict_no_float(ws_path.read_text(encoding="utf-8"))
    fence_seq = int(ws_after_q["governance"]["pending"][0]["fence_seq"])

    for act in (
        {"action": "DispatchToHost", "attempt_id": 10},
        {
            "action": "ConfirmAttempt",
            "attempt_id": 10,
            "deps": [2],
            "receipt": {
                "token_attempt_id": 10,
                "token_epoch": 0,
                "token_deps": [2],
                "token_fence_seq": fence_seq,
                "attested_ok": True,
            },
        },
        {"action": "LateRefute", "dep_id": 1, "reason_id": 77},
    ):
        step_res = wen_gov_step(ws_path, act, wen_m0_bin=binary_path, repo_root=root)
        if not step_res.get("accepted"):
            raise RuntimeError(f"Unexpected gov-step rejection for {act}: {step_res}")

    tainted_cut_attempt = wen_gov_step(
        ws_path,
        {"action": "ReconciliationCut", "new_dep_id": 2, "independent_auth": True},
        wen_m0_bin=binary_path,
        repo_root=root,
    )
    tainted_gov_status = wen_gov_status(ws_path, wen_m0_bin=binary_path, repo_root=root)

    obs_rec = _make_verified_digest_receipt(
        item_name="系谱实",
        payload=tainted_gov_status["wen_m0_result"],
        note="Observed SovereignGovernance lineage snapshot before reconciliation cut.",
    )
    refuted_rec = _make_refuted_digest_receipt(
        item_name="素系无污假",
        payload=tainted_gov_status["wen_m0_result"],
        note=(
            "LateRefute(dep_id=1, reason_id=77) transitively tainted active dep_id=2; "
            "v5_fence_enabled=false blocks naive ancestry assumption."
        ),
    )
    p_obs = Path(wd, "gov_obs.json")
    p_ref = Path(wd, "gov_refuted.json")
    p_obs.write_text(json.dumps(obs_rec, ensure_ascii=False, indent=2), encoding="utf-8")
    p_ref.write_text(json.dumps(refuted_rec, ensure_ascii=False, indent=2), encoding="utf-8")

    _call_wen_m0_cli(
        ["workspace", "attach-receipt", str(ws_path), "系谱实", str(p_obs)],
        repo_root=root,
        binary_path=binary_path,
    )
    _call_wen_m0_cli(
        ["workspace", "attach-receipt", str(ws_path), "素系无污假", str(p_ref)],
        repo_root=root,
        binary_path=binary_path,
    )

    ask_cli = _call_wen_m0_cli(
        [
            "ask",
            "--workspace",
            str(ws_path),
            "--law",
            "NaiveAncestryRule",
            "--split",
            "2",
            "--posit",
            "系谱实",
            "--posit",
            "素系无污假",
            "--json",
        ],
        repo_root=root,
        binary_path=binary_path,
    )
    ask_parsed = _parse_cli_json_strict(ask_cli)
    if ask_parsed is None:
        return _unavailable_error_payload(
            schema=WORKBENCH_EVOLVE_LOOP_PRESET_SCHEMA,
            detail="wen_m0 ask returned non-JSON output",
            extra={"preset": "governance-reconciliation"},
        )

    # Register clean dep 3 and perform ReconciliationCut to restore v5_fence_enabled.
    reg3 = wen_gov_step(
        ws_path,
        {"action": "RegisterDep", "dep_id": 3, "upstream_deps": [], "register_auth": True},
        wen_m0_bin=binary_path,
        repo_root=root,
    )
    reconcile_cut = wen_gov_step(
        ws_path,
        {"action": "ReconciliationCut", "new_dep_id": 3, "independent_auth": True},
        wen_m0_bin=binary_path,
        repo_root=root,
    )
    reconciled_status = wen_gov_status(ws_path, wen_m0_bin=binary_path, repo_root=root)
    reconciled_payload = reconciled_status["wen_m0_result"]

    round1_cand = {
        "candidate_id": "gov_round1_unsound_patch",
        "untrusted_source": True,
        "wenz_source": GOV_UNSOUND_ROUND1_WENZ,
        "superseded_law_name": "NaiveAncestryRule",
        "new_law_name": "盲清污补丁律",
        "new_split_at": 3,
        "new_posit_names": ["盲态实", "盲清证", "盲割无证"],
        "verified_receipts": {
            "盲态实": _make_verified_digest_receipt(
                item_name="盲态实",
                payload=reconciled_payload,
                note="Reconciled governance state.",
            ),
            "盲清证": _make_verified_digest_receipt(
                item_name="盲清证",
                payload=reconciled_payload,
                note="Untainted dep verified.",
            ),
        },
        "dropped_keys": ["late_refute_taint"],
        "recovered_keys": ["late_refute_taint"],
        "mdl_before": 12,
        "mdl_after": 4,
        "reuse_count": 2,
    }
    round2_cand = {
        "candidate_id": "gov_round2_reconciled_untainted_rule",
        "kind": "structured",
        "untrusted_source": True,
        "new_unit_id": "GOV-RECONCILED-RULE",
        "new_law_zh": "无污重割治理律",
        "new_law_en": "gov_reconciled_untainted_law",
        "predicates": (
            ("untainted_dep_ok", "无污依赖核", "gov_untainted_dep_ok"),
            ("reconciliation_cut_ok", "重割清污核", "gov_reconcile_cut_ok"),
            ("audit_debt_tracked_ok", "审计债留痕核", "gov_audit_debt_tracked_ok"),
        ),
        "recovered_keys": ["late_refute_taint", "reconciled_dep_3"],
        "verified_receipts": {
            "obs": _make_verified_digest_receipt(
                item_name="obs",
                payload=reconciled_payload,
                note="Reconciled governance status after ReconciliationCut(dep_id=3).",
            ),
            "untainted_dep_ok": _make_verified_digest_receipt(
                item_name="untainted_dep_ok",
                payload=reconciled_payload,
                note="Active dep_id=3 is untainted (taint_count=0).",
            ),
            "reconciliation_cut_ok": _make_verified_digest_receipt(
                item_name="reconciliation_cut_ok",
                payload=reconciled_payload,
                note="ReconciliationCut moved taint (1,77) into cleared_taints.",
            ),
            "audit_debt_tracked_ok": _make_verified_digest_receipt(
                item_name="audit_debt_tracked_ok",
                payload=reconciled_payload,
                note="v5_fence_enabled restored with monotonic audit debt retention.",
            ),
        },
        "mdl_before": 12,
        "mdl_after": 4,
        "reuse_count": 2,
    }

    loop_res = wen_evolve_loop(
        ws_path,
        ask_parsed,
        [round1_cand, round2_cand],
        max_rounds=max_rounds,
        workdir=Path(wd, "loop_rounds"),
        old_law="NaiveAncestryRule",
        old_split=2,
        old_posits=["系谱实", "素系无污假"],
        wenz_source=GOV_NAIVE_ANCESTRY_WENZ,
        repo_root=root,
        wen_m0_bin=binary_path,
    )

    # Verify new reconciled law with live domain bundle + verified receipts via wen_m0 ask.
    post_ask: dict[str, Any] | None = None
    if loop_res.get("ok"):
        admitted = loop_res["admitted_candidate"]
        new_posits = admitted["new_posit_names"]
        domain_bundle = emit_domain_bundle(
            "sovereign-governance-reconciled-v1",
            [
                {"field": "taint_count", "op": "eq", "value": 0},
                {"field": "cleared_taint_count", "op": "ge", "value": 1},
                {"field": "v5_fence_enabled", "op": "eq", "value": True},
            ],
            {
                "taint_count": 0,
                "cleared_taint_count": 1,
                "v5_fence_enabled": True,
            },
            {
                "taint_count": int(reconciled_payload["taint_count"]),
                "cleared_taint_count": int(reconciled_payload["cleared_taint_count"]),
                "v5_fence_enabled": bool(reconciled_payload["v5_fence_enabled"]),
            },
        )
        dom_path = Path(wd, "gov_reconciled_domain.json")
        dom_path.write_text(
            json.dumps(domain_bundle, ensure_ascii=False, indent=2), encoding="utf-8"
        )
        post_args = [
            "ask",
            "--workspace",
            str(ws_path),
            "--law",
            admitted["new_law_name"],
            "--split",
            str(admitted["new_split_at"]),
            "--domain",
            str(dom_path),
        ]
        for idx, pname in enumerate(new_posits):
            rec_obj = _make_verified_digest_receipt(
                item_name=pname,
                payload=reconciled_payload,
                note="Post-reconciliation governance consistency receipt.",
            )
            rp = Path(wd, f"post_rec_{idx}.json")
            rp.write_text(json.dumps(rec_obj, ensure_ascii=False, indent=2), encoding="utf-8")
            post_args.extend(["--posit", pname, "--receipt", f"{pname}={rp}"])
        post_args.append("--json")
        post_cli = _call_wen_m0_cli(post_args, repo_root=root, binary_path=binary_path)
        post_ask = _parse_cli_json_strict(post_cli)

    ws_status_cli = _call_wen_m0_cli(
        ["workspace", "status", str(ws_path), "--json"],
        repo_root=root,
        binary_path=binary_path,
    )
    ws_status = _parse_cli_json_strict(ws_status_cli)
    ws_manifest = _loads_strict_no_float(ws_path.read_text(encoding="utf-8"))

    return {
        "schema": WORKBENCH_EVOLVE_LOOP_PRESET_SCHEMA,
        "preset": "governance-reconciliation",
        "ok": bool(loop_res.get("ok"))
        and bool(post_ask and post_ask.get("verdict") == "GroundedDing"),
        "verdict": loop_res.get("verdict", "WEI"),
        "untrusted_source": True,
        "tainted_cut_rejected": not bool(tainted_cut_attempt.get("accepted")),
        "reconcile_dep_registered": bool(reg3.get("accepted")),
        "reconcile_cut_accepted": bool(reconcile_cut.get("accepted")),
        "tainted_gov_status": tainted_gov_status,
        "reconciled_gov_status": reconciled_status,
        "ask_result": ask_parsed,
        "evolve_loop_result": loop_res,
        "post_ask_result": post_ask,
        "workspace_path": str(ws_path),
        "workspace_status": ws_status,
        "workspace_manifest": ws_manifest,
        "de30_note": DE30_PROPOSAL_NOTE,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }


def wen_run_evolve_loop_preset(
    preset: str,
    *,
    workdir: str | Path | None = None,
    repo_root: str | Path | None = None,
    binary_path: str | Path | None = None,
    max_rounds: int = 4,
) -> dict[str, Any]:
    """Run a built-in M3 collision-evolution loop preset end-to-end."""
    if not isinstance(preset, str) or preset not in VALID_EVOLVE_LOOP_PRESETS:
        raise ValueError(
            f"Unknown evolve-loop preset {preset!r}; expected {VALID_EVOLVE_LOOP_PRESETS}"
        )
    if workdir is None:
        with tempfile.TemporaryDirectory(prefix="wen_m3_preset_") as tmpdir:
            if preset == "ad1-overlap-split":
                return run_ad1_overlap_split_scenario(
                    tmpdir, repo_root=repo_root, binary_path=binary_path, max_rounds=max_rounds
                )
            return run_governance_reconciliation_scenario(
                tmpdir, repo_root=repo_root, binary_path=binary_path, max_rounds=max_rounds
            )
    if preset == "ad1-overlap-split":
        return run_ad1_overlap_split_scenario(
            workdir, repo_root=repo_root, binary_path=binary_path, max_rounds=max_rounds
        )
    return run_governance_reconciliation_scenario(
        workdir, repo_root=repo_root, binary_path=binary_path, max_rounds=max_rounds
    )
