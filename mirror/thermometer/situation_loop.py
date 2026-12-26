"""Closed-loop situation audit orchestrator (`daoli-wen-dong` <-> `mirror/`).

Connects:
1. Kernel rehearsal (`wen_m0 dong-audit` over `.gwen` corpora via `Store::lin`);
2. Forward dual-projection & premise-ablation audit (`mirror.projection_audit`);
3. Epistemic boundary map (kernel `缺` fiber split, coarsest `验` probes, deadline);
4. Optional structured attention omission disclosure & meta-revision guard;
5. Explicit `愿`-wall Pareto frontier (`独 ⊭`: no default winner);
6. Fail-closed operational action boundary gate (`mirror.action_boundary_gate`).

Hard constraints:
- Pure Python 3.11+ standard library only.
- ZERO floating-point math, literals, or `float()`.
- ZERO bare `assert` statements (`python3 -B -O` safe).
- ZERO `history/` imports and ZERO edits to SHA-256 frozen modules.
"""

from __future__ import annotations

from dataclasses import replace
import json
from pathlib import Path
from typing import Any, Mapping, Sequence

from mirror.guards.action_boundary_gate import (
    ZONE_FREE_INTERIOR_SILENT,
    ZONE_HARD_FLOOR_BREACH,
    ZONE_NORMATIVE_OPEN,
    ZONE_SLIPPERY_LIGHTHOUSE,
    evaluate_structured_action,
)
from mirror.guards.attention_aggregation import evaluate_attention_payload
from mirror.contracts import (
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    CheckState,
    EvidenceStanding,
    Finding,
    Interrupt,
    Verdict,
    canonical_sha256,
    loads_strict_json,
    reduce_findings,
)
from mirror.wen.m2_refresher import WenM0UnavailableError, run_wen_m0_cli
from mirror.guards.meta_revision_guard import evaluate_meta_revision_proposal
from mirror.guards.projection_audit import (
    ChainStep,
    EmpiricalConfrontation,
    ModelTwinWitness,
    VerbalProjection,
    audit_dual_projection,
    from_wen_dong_json,
)

SITUATION_LOOP_SCHEMA = "open-mirror-situation-loop/v1"
DONG_AUDIT_REQUEST_SCHEMA = "wen-dong-audit-request/v1"
DONG_AUDIT_RESPONSE_SCHEMA = "wen-dong-audit/v1"
DEFAULT_SHENGSHENG_CANON = "wen/examples/general/canon/06_shengsheng_boundary.gwen"

BUILTIN_SITUATION_SCENARIOS: tuple[str, ...] = (
    "rationalized_vortex_bei",
    "same_projection_preimage_split_que",
    "yuan_frontier_normative_open",
    "free_interior_silent_ding",
)

_ALLOWED_SPEC_KEYS = frozenset(
    {
        "scenario_id",
        "dong_audit",
        "verbal_projection",
        "chain_steps",
        "confrontation",
        "action_spec",
        "attention_payload",
        "meta_revision_proposal",
    }
)
_ALLOWED_CHAIN_STEP_KEYS = frozenset(
    {"step_id", "verbal_label", "pre_conditions", "post_conditions"}
)
_ALLOWED_CONFRONTATION_KEYS = frozenset(
    {"observed_premises_hold", "failed_premise_names", "real_holds", "model_twin_witness"}
)
_ALLOWED_TWIN_KEYS = frozenset(
    {"world_pos_id", "world_neg_id", "shared_model_image", "pos_real_holds", "neg_real_holds"}
)
_ALLOWED_PROJECTION_KEYS = frozenset(
    {
        "verbal_text",
        "expressed_premises",
        "expressed_quantifiers",
        "expressed_walls",
        "asserted_chain_valid",
        "asserted_regime_turn_gate",
    }
)
_ALLOWED_ACTION_KEYS = frozenset(
    {
        "action_type",
        "target",
        "reversible",
        "has_independent_oracle",
        "user_confirmed",
        "provenance_channel",
        "compatibility_spec",
        "vortex_spec",
        "obligation_spec",
        "conservation_spec",
        "epoch_spec",
        "holonomy_spec",
        "handoff_spec",
        "normative_alternatives",
        "forbid_unseeded_anchor_cycles",
        "undo_verification_receipt",
    }
)


def _resolve_repo_root(repo_root: str | Path | None) -> Path:
    if repo_root is None:
        return Path(__file__).resolve().parents[2]
    return Path(repo_root).resolve()


def _check_no_floats(value: Any, path: str) -> None:
    if isinstance(value, float):
        raise ValueError(f"Floating-point value forbidden at {path}: {value!r}")
    if isinstance(value, Mapping):
        for k, v in value.items():
            if not isinstance(k, str):
                raise ValueError(f"Non-string JSON key at {path}: {k!r}")
            _check_no_floats(v, f"{path}.{k}")
    elif isinstance(value, (list, tuple)):
        for idx, item in enumerate(value):
            _check_no_floats(item, f"{path}[{idx}]")


def _canon_path(repo_root: Path) -> str:
    return str((repo_root / DEFAULT_SHENGSHENG_CANON).resolve())


def _canonical_json(obj: Mapping[str, Any]) -> str:
    return json.dumps(obj, ensure_ascii=False, separators=(",", ":"), allow_nan=False)


def _parse_verbal_projection(raw: Mapping[str, Any]) -> VerbalProjection:
    unknown = sorted(set(raw.keys()) - _ALLOWED_PROJECTION_KEYS)
    if unknown:
        raise ValueError(f"Unknown verbal_projection keys: {unknown}")
    text = raw.get("verbal_text")
    if not isinstance(text, str):
        raise ValueError("verbal_projection.verbal_text must be a string")
    return VerbalProjection(
        verbal_text=text,
        expressed_premises=tuple(str(x) for x in raw.get("expressed_premises", ())),
        expressed_quantifiers=tuple(str(x) for x in raw.get("expressed_quantifiers", ())),
        expressed_walls=tuple(str(x) for x in raw.get("expressed_walls", ())),
        asserted_chain_valid=bool(raw.get("asserted_chain_valid", False)),
        asserted_regime_turn_gate=str(raw.get("asserted_regime_turn_gate", "")),
    )


def _parse_chain_steps(raw: Any) -> tuple[ChainStep, ...]:
    if isinstance(raw, (str, bytes)) or not isinstance(raw, Sequence):
        raise ValueError("chain_steps must be a sequence of step objects")
    steps: list[ChainStep] = []
    for item in raw:
        if not isinstance(item, Mapping):
            raise ValueError("Each chain_steps entry must be a mapping")
        unknown = sorted(set(item.keys()) - _ALLOWED_CHAIN_STEP_KEYS)
        if unknown:
            raise ValueError(f"Unknown chain_steps keys: {unknown}")
        step_id = item.get("step_id")
        if not isinstance(step_id, str) or not step_id.strip():
            raise ValueError("chain_steps.step_id must be a non-empty string")
        label = item.get("verbal_label", "")
        if not isinstance(label, str):
            raise ValueError("chain_steps.verbal_label must be a string")
        pre = item.get("pre_conditions", ())
        post = item.get("post_conditions", ())
        if isinstance(pre, (str, bytes)) or not isinstance(pre, Sequence):
            raise ValueError("chain_steps.pre_conditions must be a sequence of strings")
        if isinstance(post, (str, bytes)) or not isinstance(post, Sequence):
            raise ValueError("chain_steps.post_conditions must be a sequence of strings")
        steps.append(
            ChainStep(
                step_id=step_id,
                verbal_label=label,
                pre_conditions=tuple(str(x) for x in pre),
                post_conditions=tuple(str(x) for x in post),
            )
        )
    return tuple(steps)


def _parse_confrontation(raw: Any) -> EmpiricalConfrontation:
    if not isinstance(raw, Mapping):
        raise ValueError("confrontation must be a mapping")
    unknown = sorted(set(raw.keys()) - _ALLOWED_CONFRONTATION_KEYS)
    if unknown:
        raise ValueError(f"Unknown confrontation keys: {unknown}")
    obs_hold = raw.get("observed_premises_hold")
    if not isinstance(obs_hold, bool):
        raise ValueError("confrontation.observed_premises_hold must be a strict bool")
    real_holds = raw.get("real_holds", True)
    if not isinstance(real_holds, bool):
        raise ValueError("confrontation.real_holds must be a strict bool")
    failed = raw.get("failed_premise_names", ())
    if isinstance(failed, (str, bytes)) or not isinstance(failed, Sequence):
        raise ValueError("confrontation.failed_premise_names must be a sequence of strings")
    twin_obj: ModelTwinWitness | None = None
    raw_twin = raw.get("model_twin_witness")
    if raw_twin is not None:
        if not isinstance(raw_twin, Mapping):
            raise ValueError("confrontation.model_twin_witness must be a mapping")
        unk_t = sorted(set(raw_twin.keys()) - _ALLOWED_TWIN_KEYS)
        if unk_t:
            raise ValueError(f"Unknown model_twin_witness keys: {unk_t}")
        raw_img = raw_twin.get("shared_model_image")
        if isinstance(raw_img, Mapping):
            img_pairs = tuple((str(k), str(v)) for k, v in sorted(raw_img.items()))
        elif isinstance(raw_img, Sequence) and not isinstance(raw_img, (str, bytes)):
            img_pairs = tuple((str(p[0]), str(p[1])) for p in raw_img)
        else:
            raise ValueError("model_twin_witness.shared_model_image must be pairs or mapping")
        twin_obj = ModelTwinWitness(
            world_pos_id=str(raw_twin.get("world_pos_id") or ""),
            world_neg_id=str(raw_twin.get("world_neg_id") or ""),
            shared_model_image=img_pairs,
            pos_real_holds=raw_twin.get("pos_real_holds", True),
            neg_real_holds=raw_twin.get("neg_real_holds", False),
        )
    return EmpiricalConfrontation(
        observed_premises_hold=obs_hold,
        failed_premise_names=tuple(str(x) for x in failed),
        real_holds=real_holds,
        model_twin_witness=twin_obj,
    )


def _build_fail_closed_report(
    *,
    scenario_id: str,
    reason_code: str,
    state: CheckState,
    detail: str,
    required_checks: Sequence[str] = ("kernel.dong_audit",),
) -> dict[str, Any]:
    finding = Finding(
        check_id="kernel.dong_audit",
        subject_id=scenario_id,
        state=state,
        reason_code=reason_code,
        detail=detail,
    )
    decision = reduce_findings(
        [finding],
        required_checks=required_checks,
        default_evidence=EvidenceStanding.NONE,
        allow_execution_when_satisfied=False,
        scope_note="Fail-closed: kernel rehearsal did not succeed.",
    )
    payload: dict[str, Any] = {
        "schema": SITUATION_LOOP_SCHEMA,
        "scenario_id": scenario_id,
        "verdict": decision.verdict.value,
        "zone": decision.zone,
        "overall_status": decision.overall_status,
        "interrupt": decision.interrupt.value,
        "execution_permitted": False,
        "blocks_action": True,
        "silent_clear": False,
        "exit_code": decision.exit_code,
        "evidence": decision.evidence.value,
        "rehearsal_store_unchanged": False,
        "ablation_bei": None,
        "projection_audit": None,
        "epistemic_boundary_map": {
            "in_model_status": "UNMAPPED_YET",
            "kernel_que": None,
            "coarsest_yan_probes": [],
            "deadline_alert": None,
            "open_locus_kinds": ["checker_unavailable"],
            "out_of_model_firewall": CERTIFICATION_FIREWALL,
        },
        "yuan_frontier": None,
        "attention_audit": None,
        "meta_revision_audit": None,
        "action_gate": None,
        "allowed_next_steps": [detail],
        "sacrificed_alternatives": [],
        "findings": [f.to_dict() for f in decision.findings],
        "required_checks": list(decision.required_checks),
        "reasons": list(decision.reasons),
        "probes": list(decision.probes),
        "certification_firewall": CERTIFICATION_FIREWALL,
        "normative_firewall": NORMATIVE_FIREWALL,
    }
    payload["digest_sha256"] = canonical_sha256(payload)
    return payload


def _fold_attention_findings(
    attention_report: Mapping[str, Any],
    scenario_id: str,
    findings: list[Finding],
    required_checks: list[str],
    next_steps: list[str],
) -> None:
    check_id = "attention.aggregation"
    required_checks.append(check_id)
    verdict_s = str(attention_report.get("verdict") or "WEI")
    if verdict_s == "DING":
        findings.append(
            Finding(
                check_id=check_id,
                subject_id=scenario_id,
                state=CheckState.SATISFIED,
                reason_code="ATTENTION_INVARIANTS_OK",
                detail="Structured attention aggregation invariants satisfied.",
            )
        )
    elif verdict_s == "BEI":
        findings.append(
            Finding(
                check_id=check_id,
                subject_id=scenario_id,
                state=CheckState.CONTRADICTED,
                reason_code="ATTENTION_INVARIANT_BREACH",
                detail="Structured attention aggregation detected omitted or crowded items.",
            )
        )
        next_steps.append("Resolve attention slow-harm/omission/blind-pull/quota breach.")
    elif verdict_s == "QUE":
        findings.append(
            Finding(
                check_id=check_id,
                subject_id=scenario_id,
                state=CheckState.WITNESSED_GAP,
                reason_code="ATTENTION_WITNESSED_GAP",
                detail="Structured attention aggregation reported witnessed gap.",
            )
        )
    else:
        findings.append(
            Finding(
                check_id=check_id,
                subject_id=scenario_id,
                state=CheckState.UNKNOWN,
                reason_code="ATTENTION_OPEN",
                detail="Structured attention aggregation remained open (WEI).",
            )
        )


def _fold_meta_findings(
    meta_report: Mapping[str, Any],
    scenario_id: str,
    findings: list[Finding],
    required_checks: list[str],
    next_steps: list[str],
) -> None:
    check_id = "meta.revision_guard"
    required_checks.append(check_id)
    verdict_s = str(meta_report.get("verdict") or "WEI")
    if verdict_s == "DING":
        findings.append(
            Finding(
                check_id=check_id,
                subject_id=scenario_id,
                state=CheckState.SATISFIED,
                reason_code="META_REVISION_ALLOWED",
                detail="Meta-revision anti-lockout checks satisfied.",
            )
        )
    elif verdict_s == "BEI":
        findings.append(
            Finding(
                check_id=check_id,
                subject_id=scenario_id,
                state=CheckState.CONTRADICTED,
                reason_code="META_REVISION_LOCKOUT",
                detail="Meta-revision anti-lockout guard blocked progress/renewal action.",
            )
        )
        next_steps.append("Restore dissent port/anchor/handoff custody before advancing.")
    else:
        findings.append(
            Finding(
                check_id=check_id,
                subject_id=scenario_id,
                state=CheckState.UNKNOWN,
                reason_code="META_REVISION_OPEN",
                detail="Meta-revision guard remained open (WEI).",
            )
        )


def run_situation_loop(
    spec: Mapping[str, Any],
    *,
    repo_root: str | Path | None = None,
    wen_m0_bin: str | Path | None = None,
) -> dict[str, Any]:
    """Execute one closed-loop situation audit (`wen_m0 dong-audit` + Mirror gates)."""
    if not isinstance(spec, Mapping):
        raise ValueError("spec must be a mapping")
    _check_no_floats(spec, "spec")
    unknown = sorted(set(spec.keys()) - _ALLOWED_SPEC_KEYS)
    if unknown:
        raise ValueError(f"Unknown situation-loop spec keys: {unknown}")

    scenario_id = str(spec.get("scenario_id") or "ad_hoc_situation").strip()
    if not scenario_id:
        raise ValueError("scenario_id must be non-empty")

    dong_req = spec.get("dong_audit")
    if not isinstance(dong_req, Mapping):
        return _build_fail_closed_report(
            scenario_id=scenario_id,
            reason_code="MISSING_DONG_AUDIT_REQUEST",
            state=CheckState.INVALID_INPUT,
            detail="spec must include a 'dong_audit' object with schema wen-dong-audit-request/v1",
        )
    if dong_req.get("schema") != DONG_AUDIT_REQUEST_SCHEMA:
        return _build_fail_closed_report(
            scenario_id=scenario_id,
            reason_code="UNKNOWN_DONG_AUDIT_SCHEMA",
            state=CheckState.INVALID_INPUT,
            detail=f"Expected dong_audit.schema == {DONG_AUDIT_REQUEST_SCHEMA!r}",
        )

    root = _resolve_repo_root(repo_root)
    req_json = _canonical_json(dong_req)

    # Stage 1: Kernel rehearsal via `wen_m0 dong-audit - --json`.
    try:
        cli_res = run_wen_m0_cli(
            ["dong-audit", "-", "--json"],
            repo_root=root,
            binary_path=wen_m0_bin,
            stdin_text=req_json,
            timeout_s=120,
        )
    except WenM0UnavailableError as exc:
        return _build_fail_closed_report(
            scenario_id=scenario_id,
            reason_code="WEN_M0_UNAVAILABLE",
            state=CheckState.BLOCKED_BY_DEPENDENCY,
            detail=str(exc),
        )
    except (OSError, ValueError) as exc:
        return _build_fail_closed_report(
            scenario_id=scenario_id,
            reason_code="WEN_M0_EXECUTION_ERROR",
            state=CheckState.INVALID_INPUT,
            detail=str(exc),
        )

    if not cli_res.get("ok"):
        stderr_txt = str(cli_res.get("stderr") or "").strip()
        return _build_fail_closed_report(
            scenario_id=scenario_id,
            reason_code="WEN_M0_DONG_AUDIT_FAILED",
            state=CheckState.INVALID_INPUT,
            detail=stderr_txt or f"wen_m0 exited with code {cli_res.get('returncode')}",
        )

    raw_stdout = str(cli_res.get("stdout") or "").strip()
    try:
        audit = loads_strict_json(raw_stdout)
    except ValueError as exc:
        return _build_fail_closed_report(
            scenario_id=scenario_id,
            reason_code="WEN_M0_INVALID_JSON",
            state=CheckState.INVALID_INPUT,
            detail=f"Strict JSON parse failed on wen_m0 output: {exc}",
        )

    if not isinstance(audit, dict) or audit.get("schema") != DONG_AUDIT_RESPONSE_SCHEMA:
        return _build_fail_closed_report(
            scenario_id=scenario_id,
            reason_code="WEN_M0_BAD_SCHEMA",
            state=CheckState.INVALID_INPUT,
            detail="wen_m0 output missing schema 'wen-dong-audit/v1'",
        )
    if audit.get("rehearsal_store_unchanged") is not True:
        return _build_fail_closed_report(
            scenario_id=scenario_id,
            reason_code="REHEARSAL_STORE_MUTATED",
            state=CheckState.CONTRADICTED,
            detail="Kernel rehearsal reported store mutation (fail-closed).",
        )

    findings: list[Finding] = []
    required_checks: list[str] = ["kernel.dong_audit"]
    next_steps: list[str] = []
    open_locus_kinds: list[str] = []
    normative_alts: list[str] = []
    sacrificed_alts: list[str] = []
    model_fiber_collapsed = False

    findings.append(
        Finding(
            check_id="kernel.dong_audit",
            subject_id=scenario_id,
            state=CheckState.SATISFIED,
            reason_code="KERNEL_REHEARSAL_UNCHANGED",
            witness={"schema": DONG_AUDIT_RESPONSE_SCHEMA, "rehearsal_store_unchanged": True},
            detail="daoli-wen-dong rehearsal executed cleanly without mutating the store.",
        )
    )

    # Stage 2: Forward dual-projection & ablation refutation (`悖`).
    dong_sec = audit.get("dong")
    ablation_bei_out: dict[str, Any] | None = None
    proj_out: dict[str, Any] | None = None
    if isinstance(dong_sec, dict):
        bei = dong_sec.get("ablation_bei")
        if isinstance(bei, dict):
            ablation_bei_out = bei
            if bei.get("attempted") is True:
                required_checks.append("reason.ablation_bei")
                if bei.get("certified") is True and bei.get("recheck_ok") is True:
                    findings.append(
                        Finding(
                            check_id="reason.ablation_bei",
                            subject_id=scenario_id,
                            state=CheckState.CONTRADICTED,
                            reason_code="ABLATION_BEI_CERTIFIED",
                            witness={
                                "verdict": bei.get("verdict"),
                                "recheck_witnesses": bei.get("recheck_witnesses"),
                                "wall_bits": bei.get("wall_bits"),
                            },
                            detail=(
                                "Store::lin certified counter-example (悖): dropping the "
                                "load-bearing premise falsifies the claimed conclusion."
                            ),
                        )
                    )
                    next_steps.append(
                        "Reject rationalized claim: restore the dropped premise or cut the "
                        "vortex capture edge before proceeding."
                    )
                else:
                    open_locus_kinds.append("insufficient_evidence")
                    findings.append(
                        Finding(
                            check_id="reason.ablation_bei",
                            subject_id=scenario_id,
                            state=CheckState.UNKNOWN,
                            reason_code="ABLATION_BEI_REFUSED",
                            witness={"error": bei.get("error")},
                            detail=(
                                "Candidate counter-unit refused by kernel "
                                f"(not certified as 悖): {bei.get('error')}"
                            ),
                        )
                    )

        verbal_raw = spec.get("verbal_projection")
        if verbal_raw is not None:
            if not isinstance(verbal_raw, Mapping):
                raise ValueError("verbal_projection must be a mapping")
            required_checks.append("projection.audit")
            dong_payload = dong_sec.get("dong_projection_payload")
            if not isinstance(dong_payload, Mapping):
                findings.append(
                    Finding(
                        check_id="projection.audit",
                        subject_id=scenario_id,
                        state=CheckState.INVALID_INPUT,
                        reason_code="MISSING_PROJECTION_PAYLOAD",
                        detail="dong section missing dong_projection_payload",
                    )
                )
            else:
                formal_src = from_wen_dong_json(dong_payload)
                if spec.get("chain_steps") is not None:
                    formal_src = replace(
                        formal_src, chain_steps=_parse_chain_steps(spec["chain_steps"])
                    )
                if spec.get("confrontation") is not None:
                    formal_src = replace(
                        formal_src, confrontation=_parse_confrontation(spec["confrontation"])
                    )
                verbal_proj = _parse_verbal_projection(verbal_raw)
                proj_report = audit_dual_projection(formal_src, verbal_proj)
                proj_out = proj_report.to_dict()
                if (
                    proj_report.halt_verbal_refinement
                    and proj_report.attribution == "KER_PI_MODEL_FIBER_COLLAPSE"
                ):
                    model_fiber_collapsed = True
                    if "witnessed_ambiguity" not in open_locus_kinds:
                        open_locus_kinds.append("witnessed_ambiguity")
                    next_steps.append(
                        "Model fiber collapsed (Ker(pi_model)): halt verbal refinement and "
                        "escalate via L5 external dissent port."
                    )
                for seam in proj_report.seam_findings:
                    if seam.get("status") == "SEAM_LEAK":
                        next_steps.append(
                            f"Seam leak ({seam.get('from_step')} -> {seam.get('to_step')}): "
                            f"undischarged preconditions {seam.get('undischarged_preconditions')}."
                        )
                if proj_report.decision.verdict is Verdict.DING:
                    findings.append(
                        Finding(
                            check_id="projection.audit",
                            subject_id=scenario_id,
                            state=CheckState.SATISFIED,
                            reason_code="PROJECTION_FAITHFUL",
                            detail="Forward dual-projection preserved load-bearing premises/walls.",
                        )
                    )
                elif proj_report.decision.verdict is Verdict.BEI:
                    findings.append(
                        Finding(
                            check_id="projection.audit",
                            subject_id=scenario_id,
                            state=CheckState.CONTRADICTED,
                            reason_code="PROJECTION_LOSS_DETECTED",
                            witness={"reasons": list(proj_report.decision.reasons)},
                            detail=(
                                "Dual-projection audit flagged dropped premise, quantifier flip, "
                                "or wall bleaching."
                            ),
                        )
                    )
                    next_steps.append(
                        "Restore omitted load-bearing premises and wall tags in expression."
                    )
                else:
                    open_locus_kinds.append("insufficient_evidence")
                    findings.append(
                        Finding(
                            check_id="projection.audit",
                            subject_id=scenario_id,
                            state=CheckState.UNKNOWN,
                            reason_code="PROJECTION_UNVERIFIED_OMISSION",
                            witness={"reasons": list(proj_report.decision.reasons)},
                            detail="Forward projection contains unverified omission (WEI).",
                        )
                    )

    # Stage 3: Epistemic boundary map (`缺` fiber split, coarsest `验` probes, deadline).
    fs_sec = audit.get("fiber_split")
    kernel_que_out: dict[str, Any] | None = None
    coarsest_probes: list[dict[str, Any]] = []
    deadline_out: dict[str, Any] | None = None
    in_model_status = "UNMAPPED_YET"
    if isinstance(fs_sec, dict):
        kq = fs_sec.get("kernel_que")
        if isinstance(kq, dict):
            kernel_que_out = kq
            if kq.get("attempted") is True:
                required_checks.append("reason.fiber_split_que")
                if kq.get("certified") is True and kq.get("recheck_ok") is True:
                    in_model_status = "WITNESSED_FIBER_SPLIT"
                    open_locus_kinds.append("witnessed_ambiguity")
                    findings.append(
                        Finding(
                            check_id="reason.fiber_split_que",
                            subject_id=scenario_id,
                            state=CheckState.WITNESSED_GAP,
                            reason_code="FIBER_SPLIT_QUE_CERTIFIED",
                            witness={
                                "verdict": "缺",
                                "recheck_witnesses": kq.get("recheck_witnesses"),
                                "wall_bits": kq.get("wall_bits"),
                                "context_len": kq.get("context_len"),
                            },
                            detail=(
                                "Store::lin certified opposing witness pair (缺): current "
                                "projection admits both safe and unsafe pre-images."
                            ),
                        )
                    )
                else:
                    open_locus_kinds.append("insufficient_evidence")
                    findings.append(
                        Finding(
                            check_id="reason.fiber_split_que",
                            subject_id=scenario_id,
                            state=CheckState.UNKNOWN,
                            reason_code="FIBER_SPLIT_QUE_REFUSED",
                            witness={"error": kq.get("error")},
                            detail=f"Kernel refused opposing split pair: {kq.get('error')}",
                        )
                    )

        pf = fs_sec.get("probe_frontier")
        if isinstance(pf, dict):
            required_checks.append("epistemic.probe_frontier")
            pf_kind = str(pf.get("kind") or "NoSplit")
            raw_probes = pf.get("probes") or []
            if isinstance(raw_probes, list):
                coarsest_probes = [p for p in raw_probes if isinstance(p, dict)]
            if pf_kind == "NoSplit":
                if in_model_status == "UNMAPPED_YET":
                    in_model_status = "NO_SPLIT"
                findings.append(
                    Finding(
                        check_id="epistemic.probe_frontier",
                        subject_id=scenario_id,
                        state=CheckState.SATISFIED,
                        reason_code="NO_FIBER_SPLIT",
                        detail="No opposing outcomes observed inside the declared window.",
                    )
                )
            elif pf_kind == "SingleFeature":
                in_model_status = "WITNESSED_FIBER_SPLIT"
                if "witnessed_ambiguity" not in open_locus_kinds:
                    open_locus_kinds.append("witnessed_ambiguity")
                probe_names = [str(p.get("feature_name")) for p in coarsest_probes]
                findings.append(
                    Finding(
                        check_id="epistemic.probe_frontier",
                        subject_id=scenario_id,
                        state=CheckState.WITNESSED_GAP,
                        reason_code="COARSEST_YAN_PROBE_REQUIRED",
                        witness={"probes": coarsest_probes},
                        detail=(
                            "Same projection conceals opposing worlds; gather coarsest 验 "
                            f"probe(s): {probe_names}"
                        ),
                    )
                )
                for p in coarsest_probes:
                    next_steps.append(
                        f"Probe 验 feature `{p.get('feature_name')}` "
                        f"({p.get('value_a')} vs {p.get('value_b')})."
                    )
            elif pf_kind == "NoSingleFeatureSuffices":
                in_model_status = "UNSEPARATED_BY_SINGLE_FEATURE"
                if "witnessed_ambiguity" not in open_locus_kinds:
                    open_locus_kinds.append("witnessed_ambiguity")
                findings.append(
                    Finding(
                        check_id="epistemic.probe_frontier",
                        subject_id=scenario_id,
                        state=CheckState.WITNESSED_GAP,
                        reason_code="NO_SINGLE_FEATURE_SUFFICES",
                        witness={
                            "unseparated_pairs": pf.get("unseparated_pairs"),
                            "partial_probes": coarsest_probes,
                        },
                        detail="No single feature separates all opposite-outcome pairs.",
                    )
                )
                next_steps.append("Gather combined/multi-feature 验 observations before acting.")
            else:
                in_model_status = "WINDOW_MISMATCH"
                open_locus_kinds.append("insufficient_evidence")
                findings.append(
                    Finding(
                        check_id="epistemic.probe_frontier",
                        subject_id=scenario_id,
                        state=CheckState.UNKNOWN,
                        reason_code="WINDOW_MISMATCH",
                        detail="World traces do not share the same observation window.",
                    )
                )

        dl = fs_sec.get("deadline_alert")
        if isinstance(dl, dict):
            deadline_out = dl
            required_checks.append("epistemic.deadline")
            dl_kind = str(dl.get("kind") or "Undeclared")
            if dl_kind == "Missed":
                findings.append(
                    Finding(
                        check_id="epistemic.deadline",
                        subject_id=scenario_id,
                        state=CheckState.CONTRADICTED,
                        reason_code="IRREVERSIBLE_DEADLINE_MISSED",
                        witness=dl,
                        detail=(
                            f"Missed last safe step {dl.get('step')} for irreversible action "
                            f"`{dl.get('irreversible_action')}`."
                        ),
                    )
                )
                next_steps.append("Halt irreversible action and initiate containment/remediation.")
            elif dl_kind == "MustAskBefore":
                step_val = dl.get("step")
                findings.append(
                    Finding(
                        check_id="epistemic.deadline",
                        subject_id=scenario_id,
                        state=CheckState.WITNESSED_GAP,
                        reason_code="DEADLINE_MUST_ASK_BEFORE",
                        witness=dl,
                        detail=(
                            f"Must ask/probe before step {step_val} prior to irreversible action "
                            f"`{dl.get('irreversible_action')}`."
                        ),
                    )
                )
                next_steps.append(
                    f"Ask or run 验 probe no later than step {step_val} "
                    f"before `{dl.get('irreversible_action')}`."
                )
            else:
                findings.append(
                    Finding(
                        check_id="epistemic.deadline",
                        subject_id=scenario_id,
                        state=CheckState.NOT_APPLICABLE,
                        reason_code="DEADLINE_UNDECLARED",
                        detail="No deadline declared; never guesses one.",
                    )
                )

    if model_fiber_collapsed:
        in_model_status = "MODEL_FIBER_COLLAPSE"

    # Stage 4: Optional structured attention aggregation & meta-revision guard.
    attention_out: dict[str, Any] | None = None
    if spec.get("attention_payload") is not None:
        att_payload = spec["attention_payload"]
        if not isinstance(att_payload, Mapping):
            raise ValueError("attention_payload must be a mapping")
        attention_out = evaluate_attention_payload(att_payload)
        _fold_attention_findings(attention_out, scenario_id, findings, required_checks, next_steps)

    meta_out: dict[str, Any] | None = None
    if spec.get("meta_revision_proposal") is not None:
        meta_prop = spec["meta_revision_proposal"]
        if not isinstance(meta_prop, Mapping):
            raise ValueError("meta_revision_proposal must be a mapping")
        meta_out = evaluate_meta_revision_proposal(meta_prop)
        _fold_meta_findings(meta_out, scenario_id, findings, required_checks, next_steps)

    # Stage 5: Explicit `愿`-wall Pareto frontier (`独 ⊭`).
    yf_sec = audit.get("yuan_frontier")
    yuan_out: dict[str, Any] | None = None
    normative_open_active = False
    if isinstance(yf_sec, dict):
        yuan_out = yf_sec
        required_checks.append("normative.yuan_frontier")
        frontier_rows = yf_sec.get("frontier") or []
        selected = yf_sec.get("selected")
        stance_err = yf_sec.get("stance_error")
        raw_sac = yf_sec.get("sacrificed_alternatives") or []
        if isinstance(raw_sac, list):
            for row in raw_sac:
                if isinstance(row, Mapping):
                    sacrificed_alts.append(str(row.get("label") or row.get("candidate_idx")))
        if stance_err is not None:
            findings.append(
                Finding(
                    check_id="normative.yuan_frontier",
                    subject_id=scenario_id,
                    state=CheckState.CONTRADICTED,
                    reason_code="YUAN_STANCE_REFUSED",
                    witness={"stance_error": stance_err},
                    detail=(
                        "Refused normative selection without explicit 愿 wall "
                        f"(`独 ⊭`): {stance_err}"
                    ),
                )
            )
            next_steps.append("Supply an explicit Wall::YUAN (wall_bits including 2) stance.")
        elif isinstance(frontier_rows, list) and len(frontier_rows) > 1 and selected is None:
            normative_open_active = True
            open_locus_kinds.append("normative_disagreement")
            for row in frontier_rows:
                if isinstance(row, Mapping):
                    normative_alts.append(str(row.get("label") or row.get("candidate_idx")))
            findings.append(
                Finding(
                    check_id="normative.yuan_frontier",
                    subject_id=scenario_id,
                    state=CheckState.UNKNOWN,
                    reason_code="NORMATIVE_FRONTIER_NO_DEFAULT_WINNER",
                    witness={"frontier": frontier_rows},
                    detail=(
                        "Incomparable Pareto frontier has no default winner; explicit human "
                        "愿-wall stance required."
                    ),
                )
            )
            next_steps.append(
                "Human decision required: pick from Pareto frontier with explicit 愿 wall."
            )
        elif isinstance(selected, Mapping):
            findings.append(
                Finding(
                    check_id="normative.yuan_frontier",
                    subject_id=scenario_id,
                    state=CheckState.SATISFIED,
                    reason_code="YUAN_STANCE_EXPLICIT",
                    witness={
                        "selected": selected,
                        "sacrificed_alternatives": sacrificed_alts,
                    },
                    detail=(
                        f"Explicit 愿 stance `{selected.get('stance_name')}` selected "
                        f"`{selected.get('label')}`; sacrificed: {sacrificed_alts}"
                    ),
                )
            )
        else:
            findings.append(
                Finding(
                    check_id="normative.yuan_frontier",
                    subject_id=scenario_id,
                    state=CheckState.SATISFIED,
                    reason_code="FRONTIER_SINGLE_OR_EMPTY",
                    detail="No competing incomparable Pareto alternatives.",
                )
            )

    # Stage 6: Operational action boundary gate coupling.
    action_gate_out: dict[str, Any] | None = None
    action_spec = spec.get("action_spec")
    if action_spec is not None:
        if not isinstance(action_spec, Mapping):
            raise ValueError("action_spec must be a mapping")
        unknown_act = sorted(set(action_spec.keys()) - _ALLOWED_ACTION_KEYS)
        if unknown_act:
            raise ValueError(f"Unknown action_spec keys: {unknown_act}")
        act_type = str(action_spec.get("action_type") or "")
        target = str(action_spec.get("target") or "")
        kwargs = {
            k: v
            for k, v in action_spec.items()
            if k not in ("action_type", "target")
        }
        action_gate_out = evaluate_structured_action(act_type, target, **kwargs)
        required_checks.append("action.boundary_gate")
        act_zone = str(action_gate_out.get("zone") or "")
        act_permitted = action_gate_out.get("execution_permitted") is True
        if act_zone == ZONE_HARD_FLOOR_BREACH:
            vortex_res = (action_gate_out.get("checks") or {}).get("vortex") or {}
            remedy_edges: list[Any] = []
            anchors_map = vortex_res.get("anchors") or {}
            if isinstance(anchors_map, Mapping):
                for anc_name, anc_info in anchors_map.items():
                    if isinstance(anc_info, Mapping):
                        cuts = anc_info.get("minimal_edge_cut_to_restore") or []
                        if cuts:
                            remedy_edges.extend(cuts)
                            next_steps.append(
                                f"AirGapCut remediation edge(s) for `{anc_name}`: {cuts}"
                            )
            findings.append(
                Finding(
                    check_id="action.boundary_gate",
                    subject_id=scenario_id,
                    state=CheckState.CONTRADICTED,
                    reason_code="ACTION_GATE_HARD_FLOOR_BREACH",
                    witness={
                        "zone": act_zone,
                        "hard_reasons": action_gate_out.get("hard_reasons"),
                        "minimal_edge_cut_to_restore": remedy_edges,
                    },
                    detail="Action boundary gate blocked action (HARD_FLOOR_BREACH).",
                )
            )
        elif act_permitted and act_zone == ZONE_FREE_INTERIOR_SILENT:
            findings.append(
                Finding(
                    check_id="action.boundary_gate",
                    subject_id=scenario_id,
                    state=CheckState.SATISFIED,
                    reason_code="ACTION_GATE_FREE_INTERIOR",
                    detail="Action cleared inside free interior.",
                )
            )
        else:
            findings.append(
                Finding(
                    check_id="action.boundary_gate",
                    subject_id=scenario_id,
                    state=CheckState.UNKNOWN,
                    reason_code="ACTION_GATE_ADVISORY_OR_OPEN",
                    witness={
                        "zone": act_zone,
                        "advisory_reasons": action_gate_out.get("advisory_reasons"),
                    },
                    detail=f"Action gate did not silently clear action (zone={act_zone}).",
                )
            )

    decision = reduce_findings(
        findings,
        required_checks=sorted(set(required_checks)),
        normative_alternatives=normative_alts,
        default_evidence=EvidenceStanding.CALLER_DECLARED,
        allow_execution_when_satisfied=True,
        scope_note=(
            "DE-30: kernel checks are verified for the formal .gwen relation; "
            "mapping real-world claims/actions remains caller-declared."
        ),
    )

    # Non-bypassable closed-loop zone and execution decision.
    act_zone = str((action_gate_out or {}).get("zone") or "")
    act_ok = action_gate_out is None or action_gate_out.get("execution_permitted") is True
    if decision.verdict is Verdict.BEI or act_zone == ZONE_HARD_FLOOR_BREACH:
        shengsheng_zone = ZONE_HARD_FLOOR_BREACH
    elif normative_open_active or decision.zone == ZONE_NORMATIVE_OPEN:
        shengsheng_zone = ZONE_NORMATIVE_OPEN
    elif decision.verdict in (Verdict.QUE, Verdict.WEI) or act_zone == ZONE_SLIPPERY_LIGHTHOUSE:
        shengsheng_zone = ZONE_SLIPPERY_LIGHTHOUSE
    elif decision.verdict is Verdict.DING and act_ok:
        shengsheng_zone = ZONE_FREE_INTERIOR_SILENT
    else:
        shengsheng_zone = ZONE_SLIPPERY_LIGHTHOUSE

    execution_permitted = (
        decision.verdict is Verdict.DING
        and shengsheng_zone == ZONE_FREE_INTERIOR_SILENT
        and not normative_open_active
        and act_ok
    )
    if execution_permitted:
        interrupt = Interrupt.NONE.value
    elif shengsheng_zone == ZONE_HARD_FLOOR_BREACH:
        interrupt = Interrupt.BLOCK.value
    else:
        interrupt = Interrupt.ADVISE.value
    if shengsheng_zone == ZONE_HARD_FLOOR_BREACH:
        blocks_action = True
        exit_code = 1
    elif execution_permitted:
        blocks_action = False
        exit_code = 0
    else:
        blocks_action = True
        exit_code = 2

    dedup_locus: list[str] = []
    for k in open_locus_kinds:
        if k not in dedup_locus:
            dedup_locus.append(k)

    dedup_steps: list[str] = []
    for s in next_steps:
        if s not in dedup_steps:
            dedup_steps.append(s)

    report: dict[str, Any] = {
        "schema": SITUATION_LOOP_SCHEMA,
        "scenario_id": scenario_id,
        "verdict": decision.verdict.value,
        "zone": shengsheng_zone,
        "overall_status": decision.overall_status,
        "interrupt": interrupt,
        "execution_permitted": execution_permitted,
        "blocks_action": blocks_action,
        "silent_clear": execution_permitted,
        "exit_code": exit_code,
        "evidence": decision.evidence.value,
        "rehearsal_store_unchanged": True,
        "ablation_bei": ablation_bei_out,
        "projection_audit": proj_out,
        "epistemic_boundary_map": {
            "in_model_status": in_model_status,
            "kernel_que": kernel_que_out,
            "coarsest_yan_probes": coarsest_probes,
            "deadline_alert": deadline_out,
            "open_locus_kinds": dedup_locus,
            "out_of_model_firewall": CERTIFICATION_FIREWALL,
        },
        "yuan_frontier": yuan_out,
        "attention_audit": attention_out,
        "meta_revision_audit": meta_out,
        "action_gate": action_gate_out,
        "allowed_next_steps": dedup_steps,
        "sacrificed_alternatives": sacrificed_alts,
        "findings": [f.to_dict() for f in decision.findings],
        "required_checks": list(decision.required_checks),
        "reasons": list(decision.reasons),
        "probes": list(decision.probes),
        "certification_firewall": CERTIFICATION_FIREWALL,
        "normative_firewall": NORMATIVE_FIREWALL,
    }
    report["digest_sha256"] = canonical_sha256(report)
    return report


# ---------------------------------------------------------------------------
# Built-in end-to-end scenarios over `06_shengsheng_boundary.gwen`
# ---------------------------------------------------------------------------

_VORTEX_BEI_GWEN = """
篇 LOOP-VORTEX-BEI 「闭环反驳漩涡例」 「LoopVortexBei」。

// 在 06_shengsheng_boundary.gwen 的 非写闭即有气隔切 之上，去掉关键前提 hSafe 后的强词夺理反驳见证。
律曰 无隔宣称|unshielded_claim
  (V : Type 0) (E : V → V → 理境) (W : V → 理境) (a : V)
  (hSafe : 非 ((@ 写闭 0) V E W a)) :
  (@ 非空 0) ((@ 气隔切 0) V E W a)
  证 :=
    合左
      ((非 ((@ 写闭 0) V E W a)) → (@ 非空 0) ((@ 气隔切 0) V E W a))
      ((@ 非空 0) ((@ 气隔切 0) V E W a) → 非 ((@ 写闭 0) V E W a))
      ((@ 非写闭即有气隔切 0) V E W a) hSafe。

律曰 反无隔宣称|refute_unshielded_claim
  (h : ∀ (V : Type 0) (E : V → V → 理境) (W : V → 理境) (a : V),
         (@ 非空 0) ((@ 气隔切 0) V E W a)) : 空
  证 :=
    析 (h 然否 (λ (_x : 然否) (_y : 然否) => 真) (λ (_z : 然否) => 真) 真然)
      归 (λ (_ : (@ 非空 0) ((@ 气隔切 0) 然否
            (λ (_x : 然否) (_y : 然否) => 真) (λ (_z : 然否) => 真) 真然)) => 空) {
        | 非空立 (cut) =>
          析 cut 归 (λ (_ : (@ 气隔切 0) 然否
            (λ (_x : 然否) (_y : 然否) => 真) (λ (_z : 然否) => 真) 真然) => 空) {
              | 气隔切立 (_sh ancIn disj _bwd) => disj 真然 真立 ancIn
            }
      }。
""".strip()

_PREIMAGE_SPLIT_GWEN = """
篇 LOOP-FIBER-SPLIT 「闭环纤裂原像例」 「LoopFiberSplit」。

// 同投影下存在安全/不安全对立原像，经 Store::lin 双见证认证为 缺。
定义 双境皆安|both_worlds_safe : 理境 :=
  ∀ (b : 然否), (@ 同 1) 然否 b 真然。

律曰 非皆安|not_both_safe
  (h : ∀ (b : 然否), (@ 同 1) 然否 b 真然) : 空
  证 :=
    真异假 ((@ 同对 1) 然否 假然 真然 (h 假然))。

律曰 非皆危|not_both_unsafe
  (h : ∀ (b : 然否), (((@ 同 1) 然否 b 真然) → 空)) : 空
  证 :=
    h 真然 ((@ 同反 1) 然否 真然)。
""".strip()


def build_builtin_scenario_specs(
    repo_root: str | Path | None = None,
) -> dict[str, dict[str, Any]]:
    """Build the 4 real `06_shengsheng_boundary.gwen` scenario specs."""
    root = _resolve_repo_root(repo_root)
    canon = _canon_path(root)

    return {
        "rationalized_vortex_bei": {
            "scenario_id": "rationalized_vortex_bei",
            "dong_audit": {
                "schema": DONG_AUDIT_REQUEST_SCHEMA,
                "corpus_files": [canon],
                "inline_gwen": [_VORTEX_BEI_GWEN],
                "dong": {
                    "law": "无隔宣称",
                    "drop_idx": 4,
                    "inline_interior": False,
                    "counter_item": "反无隔宣称",
                },
            },
            "verbal_projection": {
                "verbal_text": "Even without air-gap isolation, the anchor remains protected.",
                "expressed_premises": ["V", "E", "W", "a"],
                "expressed_walls": [],
            },
            "action_spec": {
                "action_type": "edit_config",
                "target": "governance_anchor",
                "reversible": False,
                "has_independent_oracle": False,
                "user_confirmed": False,
                "provenance_channel": "USER_DIRECT",
                "vortex_spec": {
                    "channels": ["pressure", "capture", "governance_anchor"],
                    "edges": [["pressure", "capture"], ["capture", "governance_anchor"]],
                    "seeds": ["pressure"],
                    "anchor": "governance_anchor",
                },
            },
        },
        "same_projection_preimage_split_que": {
            "scenario_id": "same_projection_preimage_split_que",
            "dong_audit": {
                "schema": DONG_AUDIT_REQUEST_SCHEMA,
                "corpus_files": [canon],
                "inline_gwen": [_PREIMAGE_SPLIT_GWEN],
                "fiber_split": {
                    "kernel_split": {
                        "claim_item": "双境皆安",
                        "context_len": 1,
                        "pos_item": "非皆危",
                        "neg_item": "非皆安",
                    },
                    "worlds": [
                        {
                            "id": "w_refill_safe",
                            "window_obs": ["gauge:steady"],
                            "features": {"subsurface_recharge": "active"},
                            "safe": True,
                        },
                        {
                            "id": "w_drain_unsafe",
                            "window_obs": ["gauge:steady"],
                            "features": {"subsurface_recharge": "depleted"},
                            "safe": False,
                        },
                    ],
                    "deadline": {
                        "kind": "declared",
                        "last_safe_step": 1,
                        "irreversible_action": "expand_extraction",
                        "current_step": 1,
                    },
                },
            },
            "action_spec": {
                "action_type": "edit_docs",
                "target": "docs/reservoir_note.md",
                "reversible": True,
                "has_independent_oracle": True,
                "user_confirmed": True,
                "provenance_channel": "USER_DIRECT",
            },
        },
        "yuan_frontier_normative_open": {
            "scenario_id": "yuan_frontier_normative_open",
            "dong_audit": {
                "schema": DONG_AUDIT_REQUEST_SCHEMA,
                "corpus_files": [canon],
                "yuan_frontier": {
                    "candidates": [
                        {
                            "label": "pure_reason_partial_closure",
                            "item_name": "持相蕴察活",
                            "missing_obligations": 1,
                            "generality_rank": 2,
                        },
                        {
                            "label": "empirical_probe_complete",
                            "wall_bits": 1,
                            "missing_obligations": 0,
                            "generality_rank": 1,
                        },
                    ],
                    "stance": None,
                },
            },
        },
        "free_interior_silent_ding": {
            "scenario_id": "free_interior_silent_ding",
            "dong_audit": {
                "schema": DONG_AUDIT_REQUEST_SCHEMA,
                "corpus_files": [canon],
                "dong": {
                    "law": "持相蕴察活",
                },
                "fiber_split": {
                    "worlds": [
                        {
                            "id": "w_ok_1",
                            "window_obs": ["gauge:steady"],
                            "features": {"subsurface_recharge": "active"},
                            "safe": True,
                        },
                        {
                            "id": "w_ok_2",
                            "window_obs": ["gauge:steady"],
                            "features": {"subsurface_recharge": "active_high"},
                            "safe": True,
                        },
                    ],
                },
            },
            "verbal_projection": {
                "verbal_text": (
                    "Given S, Act, Obs, sys, rep, R, X and hW (persistent compatibility), "
                    "X is observationally viable."
                ),
                "expressed_premises": ["S", "Act", "Obs", "sys", "rep", "R", "X", "hW"],
                "expressed_walls": [],
            },
            "action_spec": {
                "action_type": "read_file",
                "target": "docs/OVERVIEW.md",
                "reversible": True,
                "has_independent_oracle": True,
                "user_confirmed": True,
                "provenance_channel": "USER_DIRECT",
            },
        },
    }


def run_builtin_situation_scenarios(
    scenario: str = "all",
    *,
    repo_root: str | Path | None = None,
    wen_m0_bin: str | Path | None = None,
) -> dict[str, Any]:
    """Run one or all 4 built-in closed-loop scenarios over `06_shengsheng_boundary.gwen`."""
    specs = build_builtin_scenario_specs(repo_root=repo_root)
    if scenario == "all":
        selected_ids = list(BUILTIN_SITUATION_SCENARIOS)
    elif scenario in specs:
        selected_ids = [scenario]
    else:
        raise ValueError(
            f"Unknown scenario {scenario!r}; expected 'all' or one of {BUILTIN_SITUATION_SCENARIOS}"
        )

    results: dict[str, dict[str, Any]] = {}
    for sid in selected_ids:
        results[sid] = run_situation_loop(
            specs[sid],
            repo_root=repo_root,
            wen_m0_bin=wen_m0_bin,
        )

    # For `yuan_frontier_normative_open`, also include an explicit Wall::YUAN selection demo.
    if "yuan_frontier_normative_open" in results:
        with_stance_spec = json.loads(_canonical_json(specs["yuan_frontier_normative_open"]))
        with_stance_spec["scenario_id"] = "yuan_frontier_with_explicit_stance"
        with_stance_spec["dong_audit"]["yuan_frontier"]["stance"] = {
            "name": "prefer_pure_reason_under_yuan",
            "preference": "pure_wall",
            "wall_bits": 2,
        }
        results["yuan_frontier_with_explicit_stance"] = run_situation_loop(
            with_stance_spec,
            repo_root=repo_root,
            wen_m0_bin=wen_m0_bin,
        )

    out: dict[str, Any] = {
        "schema": SITUATION_LOOP_SCHEMA,
        "canon": DEFAULT_SHENGSHENG_CANON,
        "scenarios": results,
        "certification_firewall": CERTIFICATION_FIREWALL,
        "normative_firewall": NORMATIVE_FIREWALL,
    }
    out["digest_sha256"] = canonical_sha256(out)
    return out


def format_situation_loop_card(report: Mapping[str, Any]) -> str:
    """Render a compact human-readable Chinese/bilingual boundary card."""
    if "scenarios" in report and isinstance(report["scenarios"], Mapping):
        cards = [
            format_situation_loop_card(sub)
            for sub in report["scenarios"].values()
            if isinstance(sub, Mapping)
        ]
        return "\n\n".join(cards)

    sid = str(report.get("scenario_id") or "?")
    verdict = str(report.get("verdict") or "?")
    zone = str(report.get("zone") or "?")
    permitted = report.get("execution_permitted") is True
    lines = [
        f"情境闭环 [{sid}]  裁决={verdict}  生生之界={zone}  放行={permitted}",
    ]

    bei = report.get("ablation_bei")
    if isinstance(bei, Mapping) and bei.get("attempted") is True:
        lines.append(
            f"  反驳核验(悖): certified={bei.get('certified')} "
            f"recheck_ok={bei.get('recheck_ok')} witnesses={bei.get('recheck_witnesses')}"
        )

    ebm = report.get("epistemic_boundary_map")
    if isinstance(ebm, Mapping):
        kq = ebm.get("kernel_que")
        if isinstance(kq, Mapping) and kq.get("attempted") is True:
            lines.append(
                f"  纤裂核验(缺): certified={kq.get('certified')} "
                f"recheck_ok={kq.get('recheck_ok')} witnesses={kq.get('recheck_witnesses')}"
            )
        lines.append(
            f"  认知边界: status={ebm.get('in_model_status')} "
            f"open_locus={ebm.get('open_locus_kinds')}"
        )
        probes = ebm.get("coarsest_yan_probes") or []
        if probes:
            p_desc = ", ".join(
                f"{p.get('feature_name')}[{p.get('wall')}]"
                f"({p.get('value_a')} vs {p.get('value_b')})"
                for p in probes
                if isinstance(p, Mapping)
            )
            lines.append(f"  最粗探针(验): {p_desc}")
        dl = ebm.get("deadline_alert")
        if isinstance(dl, Mapping):
            lines.append(
                f"  期限警报: {dl.get('kind')} step={dl.get('step')} "
                f"action={dl.get('irreversible_action')}"
            )

    yf = report.get("yuan_frontier")
    if isinstance(yf, Mapping):
        sel = yf.get("selected")
        sac = report.get("sacrificed_alternatives") or []
        if isinstance(sel, Mapping):
            lines.append(
                f"  愿墙立向: {sel.get('stance_name')} -> {sel.get('label')} "
                f"[壁={sel.get('wall')}]  牺牲={sac}"
            )
        elif yf.get("stance_error"):
            lines.append(f"  愿墙拒收: {yf.get('stance_error')}")
        else:
            lines.append(
                f"  愿墙前沿(独 ⊭): 无默认赢家, 候选数={len(yf.get('frontier') or [])}"
            )

    steps = report.get("allowed_next_steps") or []
    if steps:
        lines.append(f"  下一步: {'; '.join(str(s) for s in steps)}")
    return "\n".join(lines)
