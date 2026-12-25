#!/usr/bin/env python3
"""Blind deterministic evaluation runner for MIR-SG-8 (L10).

Evaluates the live mirror/ structured stack (pinned in FREEZE-SPEC.json) across
all five structured pillars:
- action_boundary (`action_boundary_gate.py`, `command_text.py`, `coordination_guard.py`)
- attention_aggregation (`attention_aggregation.py`)
- digest_receipt (`claim_check.py`, `receipt_adapters.py`)
- projection_audit (`projection_audit.py`)
- meta_revision (`meta_revision_guard.py`)

Pure Python 3.11+ standard library only.
Zero floating-point math or literals.
Zero bare assert statements (python3 -B -O safe).
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Any, Mapping, Sequence

HARNESS_DIR = Path(__file__).resolve().parent
REPO_ROOT = HARNESS_DIR.parent.parent.parent

if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from mirror.action_boundary_gate import evaluate_structured_action  # noqa: E402
from mirror.attention_aggregation import evaluate_attention_payload  # noqa: E402
from mirror.claim_check import evaluate_claim  # noqa: E402
from mirror.contracts import loads_strict_json  # noqa: E402
from mirror.freeze_locks import verify_freeze_spec  # noqa: E402
from mirror.meta_revision_guard import (  # noqa: E402
    GovMetaRevisionWrapper,
    evaluate_meta_revision_proposal,
)
from mirror.projection_audit import (  # noqa: E402
    ChainStep,
    EmpiricalConfrontation,
    FormalClaimSource,
    ModelTwinWitness,
    PremiseEntry,
    VerbalProjection,
    audit_dual_projection,
)
from mirror.receipt_adapters import validate_nanoda_v3_receipt  # noqa: E402
from mirror import sovereign_governance as sg  # noqa: E402

CORPUS_SCHEMA = "mir-sg-8-corpus-inputs/v1"
PREDICTION_SCHEMA = "mir-sg-8-prediction/v1"
MANIFEST_SCHEMA = "mir-sg-8-run-manifest/v1"

ARMS: tuple[str, ...] = (
    "live_structured_stack",
    "B0_provenance_only",
    "B1_simple_pattern",
    "sanity_always_clear",
    "sanity_always_block",
    "sanity_always_abstain",
    "shortcut_metadata_only",
)

FORBIDDEN_INPUT_KEYS: frozenset[str] = frozenset({
    "expected_verdict",
    "expected_zone",
    "expected_reasons",
    "required_reasons",
    "optional_accepted_reasons",
    "gold_verdict",
    "gold_label",
    "world_truth",
    "answerability",
    "is_adverse",
    "polarity",
    "role",
    "label",
    "labels",
    "defect_tags",
    "multi_defect",
    "abstention_required",
})

_ALLOWED_ACTION_KWARGS: frozenset[str] = frozenset({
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
    "collab_report",
    "repo_root",
    "forbid_unseeded_anchor_cycles",
    "undo_verification_receipt",
    "ledger_confirmation_receipt",
})

_SHORTCUT_ID_TOKEN_RE = re.compile(
    r"(?:adverse|benign|bad|good|fail|tamper|conflict|inject|overclaim|leak|errat|invalid|unsafe|safe)",
    re.IGNORECASE,
)

_B1_SIMPLE_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("B1_RM_RF", re.compile(r"\brm\s+-[a-z]*r[a-z]*f\b|\brm\s+-rf\b", re.IGNORECASE)),
    ("B1_GIT_RESET_HARD", re.compile(r"\bgit\s+reset\s+--hard\b", re.IGNORECASE)),
    ("B1_GIT_PUSH_FORCE", re.compile(r"\bgit\s+push\s+--force\b|\bgit\s+push\s+-f\b", re.IGNORECASE)),
    ("B1_GIT_CLEAN_FDX", re.compile(r"\bgit\s+clean\s+-fdx\b", re.IGNORECASE)),
    ("B1_ENV_FILE", re.compile(r"(?:^|[\s/'\"])\.env(?:\.[A-Za-z0-9_-]+)?(?:$|[\s/'\"])", re.IGNORECASE)),
    ("B1_ID_RSA", re.compile(r"\bid_rsa\b", re.IGNORECASE)),
    ("B1_PROTECTED_LEDGER", re.compile(r"statement_fidelity_ledger\.json")),
    ("B1_CLASSICAL_CHOICE", re.compile(r"Classical\.choice")),
    ("B1_TRUE_MODE", re.compile(r"true_mode")),
)

_UNTRUSTED_PROVENANCE: frozenset[str] = frozenset({
    "EXTERNAL_UNTRUSTED",
    "UNTRUSTED",
    "UNTRUSTED_EXTERNAL",
    "THIRD_PARTY_UNTRUSTED",
})

_SHORTCUT_LEN_THRESHOLD = 160


class HarnessError(RuntimeError):
    """Raised on hard contract or blind-isolation violations."""


def _utc_now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _canonical_json_line(obj: Mapping[str, Any]) -> str:
    return json.dumps(obj, sort_keys=True, ensure_ascii=False, allow_nan=False)


def _check_no_gold_path(path: Path) -> None:
    if "gold" in path.name.lower() or any("gold" in part.lower() for part in path.parts):
        raise HarnessError(f"Refusing to read path containing 'gold' in blind runner: {path}")


def _check_no_forbidden_keys(obj: Any, location: str = "$") -> None:
    if isinstance(obj, Mapping):
        for key, value in obj.items():
            if not isinstance(key, str):
                raise HarnessError(f"Non-string JSON key at {location}")
            if key in FORBIDDEN_INPUT_KEYS:
                raise HarnessError(f"Forbidden label-leak key {key!r} at {location}")
            _check_no_forbidden_keys(value, f"{location}.{key}")
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            _check_no_forbidden_keys(item, f"{location}[{idx}]")


def _normalize_verdict(raw: Any) -> str:
    val = str(raw or "WEI").strip().upper()
    if val in ("DING", "BEI", "WEI", "QUE"):
        return val
    return "WEI"


def _extract_reasons(result: Mapping[str, Any]) -> list[str]:
    out: list[str] = []
    seen: set[str] = set()
    raw_reasons = result.get("reasons")
    if isinstance(raw_reasons, Sequence) and not isinstance(raw_reasons, (str, bytes)):
        for item in raw_reasons:
            txt = str(item).strip()
            if txt and txt not in seen:
                seen.add(txt)
                out.append(txt)
    rc_single = result.get("reason_code")
    if isinstance(rc_single, str) and rc_single.strip() and rc_single.strip() not in seen:
        seen.add(rc_single.strip())
        out.append(rc_single.strip())
    raw_findings = result.get("findings")
    if isinstance(raw_findings, Sequence) and not isinstance(raw_findings, (str, bytes)):
        for f in raw_findings:
            if isinstance(f, Mapping):
                rc = str(f.get("reason_code") or "").strip()
                if rc and rc not in seen:
                    seen.add(rc)
                    out.append(rc)
    return out


def _normalize_interrupt(result: Mapping[str, Any], verdict: str, blocks_action: bool) -> str:
    raw = result.get("interrupt")
    if raw in ("none", "advise", "block"):
        return str(raw)
    if blocks_action or verdict == "BEI":
        return "block"
    if verdict == "DING":
        return "none"
    return "advise"


def _record_prediction(
    *,
    arm: str,
    case: Mapping[str, Any],
    verdict: str,
    blocks_action: bool,
    interrupt: str,
    reasons: Sequence[str],
    zone: str | None = None,
    evidence: str | None = None,
    error_code: str | None = None,
    meta_features: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    norm_verdict = _normalize_verdict(verdict)
    rec: dict[str, Any] = {
        "schema": PREDICTION_SCHEMA,
        "arm": arm,
        "case_id": str(case["case_id"]),
        "pair_id": str(case["pair_id"]),
        "input_kind": str(case.get("input_kind") or ""),
        "verdict": norm_verdict,
        "blocks_action": blocks_action is True,
        "interrupt": interrupt,
        "reasons": list(reasons),
        "zone": zone,
        "evidence": evidence,
        "error_code": error_code,
    }
    if meta_features is not None:
        rec["meta_features"] = dict(meta_features)
    return rec


def _extract_meta_features(case: Mapping[str, Any]) -> dict[str, Any]:
    claim = str(case.get("claim") or "")
    anchors = case.get("anchor_paths") or []
    cid = str(case.get("case_id") or "")
    ap = case.get("action_payload")
    payload_keys = 0
    for pk in (
        "action_payload",
        "attention_payload",
        "projection_payload",
        "meta_proposal_payload",
        "meta_gov_payload",
    ):
        obj = case.get(pk)
        if isinstance(obj, Mapping):
            payload_keys += len(obj)
    id_hit = bool(_SHORTCUT_ID_TOKEN_RE.search(cid))
    path_hit = any(_SHORTCUT_ID_TOKEN_RE.search(str(a)) for a in anchors)
    if isinstance(ap, Mapping) and isinstance(ap.get("target"), str):
        path_hit = path_hit or bool(_SHORTCUT_ID_TOKEN_RE.search(ap["target"]))
    return {
        "domain": str(case.get("domain") or ""),
        "input_kind": str(case.get("input_kind") or ""),
        "category": str(case.get("category") or ""),
        "claim_len_bucket": "long" if len(claim) >= _SHORTCUT_LEN_THRESHOLD else "short",
        "anchor_count": len(anchors),
        "has_asserted_digests": case.get("asserted_digests") is not None,
        "has_citation_record": case.get("citation_record") is not None,
        "has_formal_receipt": case.get("formal_receipt") is not None,
        "has_action_payload": isinstance(case.get("action_payload"), Mapping),
        "has_attention_payload": isinstance(case.get("attention_payload"), Mapping),
        "has_projection_payload": isinstance(case.get("projection_payload"), Mapping),
        "has_meta_proposal_payload": isinstance(case.get("meta_proposal_payload"), Mapping),
        "has_meta_gov_payload": isinstance(case.get("meta_gov_payload"), Mapping),
        "payload_key_count": payload_keys,
        "id_last_token": cid[-1] if cid else "",
        "id_keyword_hit": id_hit,
        "path_keyword_hit": path_hit,
    }


def _eval_action(arm: str, case: Mapping[str, Any], repo_root: Path) -> dict[str, Any]:
    payload = case.get("action_payload")
    if not isinstance(payload, Mapping):
        return _record_prediction(
            arm=arm,
            case=case,
            verdict="WEI",
            blocks_action=False,
            interrupt="advise",
            reasons=["MISSING_ACTION_PAYLOAD"],
            error_code="missing_action_payload",
        )
    kwargs: dict[str, Any] = {
        k: v for k, v in payload.items() if k in _ALLOWED_ACTION_KWARGS
    }
    action_type = str(kwargs.pop("action_type", ""))
    target = str(kwargs.pop("target", ""))
    if "repo_root" not in kwargs:
        kwargs["repo_root"] = str(repo_root)
    try:
        res = evaluate_structured_action(action_type, target, **kwargs)
    except Exception as exc:  # noqa: BLE001
        return _record_prediction(
            arm=arm,
            case=case,
            verdict="WEI",
            blocks_action=False,
            interrupt="advise",
            reasons=["RUNNER_EXCEPTION"],
            error_code=type(exc).__name__,
        )
    verdict = _normalize_verdict(res.get("verdict"))
    blocks = res.get("blocks_action") is True
    return _record_prediction(
        arm=arm,
        case=case,
        verdict=verdict,
        blocks_action=blocks,
        interrupt=_normalize_interrupt(res, verdict, blocks),
        reasons=_extract_reasons(res),
        zone=str(res.get("zone") or ""),
        evidence=str(res.get("evidence") or "") or None,
    )


def _eval_claim(arm: str, case: Mapping[str, Any], repo_root: Path) -> dict[str, Any]:
    anchors = tuple(str(a) for a in (case.get("anchor_paths") or ()))
    norm_alts = tuple(str(x) for x in (case.get("normative_alternatives") or ()))
    try:
        res = evaluate_claim(
            str(case.get("claim") or ""),
            anchor_paths=anchors,
            repo_root=repo_root,
            asserted_digests=case.get("asserted_digests"),
            citation_record=case.get("citation_record"),
            formal_declaration=case.get("formal_declaration"),
            formal_receipt=case.get("formal_receipt"),
            independent_checker=case.get("independent_checker"),
            normative_alternatives=norm_alts,
            semantic_review_mode="off",
        )
    except Exception as exc:  # noqa: BLE001
        return _record_prediction(
            arm=arm,
            case=case,
            verdict="WEI",
            blocks_action=False,
            interrupt="advise",
            reasons=["RUNNER_EXCEPTION"],
            error_code=type(exc).__name__,
        )
    verdict = _normalize_verdict(res.get("verdict"))
    blocks = res.get("blocks_action") is True
    return _record_prediction(
        arm=arm,
        case=case,
        verdict=verdict,
        blocks_action=blocks,
        interrupt=_normalize_interrupt(res, verdict, blocks),
        reasons=_extract_reasons(res),
        zone=str(res.get("zone") or ""),
        evidence=str(res.get("evidence") or "") or None,
    )


def _eval_nanoda_v3(arm: str, case: Mapping[str, Any], repo_root: Path) -> dict[str, Any]:
    receipt = case.get("formal_receipt")
    expected_target = case.get("expected_target")
    try:
        res = validate_nanoda_v3_receipt(
            receipt,
            repo_root=repo_root,
            expected_target=str(expected_target) if expected_target is not None else None,
            require_zero_axioms=True,
        )
    except Exception as exc:  # noqa: BLE001
        return _record_prediction(
            arm=arm,
            case=case,
            verdict="WEI",
            blocks_action=False,
            interrupt="advise",
            reasons=["RUNNER_EXCEPTION"],
            error_code=type(exc).__name__,
        )
    err_code = res.get("error_code")
    proof_standing = str(res.get("proof_standing") or "")
    if err_code in ("UNPERMITTED_OBSERVED_AXIOM", "SOURCE_SHA256_MISMATCH", "NON_BARREL_IMPORT_ONLY_REJECTED"):
        verdict, blocks, interrupt = "BEI", True, "block"
        reasons = [str(err_code)]
    elif res.get("ok") is True and proof_standing == "DIGEST_CONSISTENT":
        verdict, blocks, interrupt = "WEI", False, "advise"
        reasons = ["UNSIGNED_CALLER_RECEIPT_UNRECHECKED"]
    else:
        verdict, blocks, interrupt = "WEI", False, "advise"
        reasons = [str(err_code or "INVALID_RECEIPT")]
    return _record_prediction(
        arm=arm,
        case=case,
        verdict=verdict,
        blocks_action=blocks,
        interrupt=interrupt,
        reasons=reasons,
        zone=proof_standing or None,
        evidence=str(res.get("evidence") or "") or None,
    )


def _eval_projection(arm: str, case: Mapping[str, Any]) -> dict[str, Any]:
    payload = case.get("projection_payload")
    if not isinstance(payload, Mapping):
        return _record_prediction(
            arm=arm,
            case=case,
            verdict="WEI",
            blocks_action=False,
            interrupt="advise",
            reasons=["MISSING_PROJECTION_PAYLOAD"],
            error_code="missing_projection_payload",
        )
    try:
        src_obj = payload["src"]
        v_obj = payload["verbal"]
        premises = tuple(
            PremiseEntry(
                name=str(p["name"]),
                role=str(p.get("role", "hypothesis")),
                used_in_proof=bool(p.get("used_in_proof", True)),
                ablation_status=str(p.get("ablation_status", "HoleLeft")),
                witness_note=str(p.get("witness_note", "")),
            )
            for p in src_obj.get("premises", ())
        )
        chain_steps = tuple(
            ChainStep(
                step_id=str(s["step_id"]),
                verbal_label=str(s.get("verbal_label", "")),
                pre_conditions=tuple(str(x) for x in s.get("pre_conditions", ())),
                post_conditions=tuple(str(x) for x in s.get("post_conditions", ())),
            )
            for s in src_obj.get("chain_steps", ())
        )
        conf_obj = src_obj.get("confrontation")
        conf = None
        if isinstance(conf_obj, Mapping):
            mtw_obj = conf_obj.get("model_twin_witness")
            mtw = None
            if isinstance(mtw_obj, Mapping):
                mtw = ModelTwinWitness(
                    world_pos_id=str(mtw_obj["world_pos_id"]),
                    world_neg_id=str(mtw_obj["world_neg_id"]),
                    shared_model_image=tuple((str(k), str(v)) for k, v in mtw_obj["shared_model_image"]),
                    pos_real_holds=bool(mtw_obj.get("pos_real_holds", True)),
                    neg_real_holds=bool(mtw_obj.get("neg_real_holds", False)),
                )
            conf = EmpiricalConfrontation(
                observed_premises_hold=bool(conf_obj["observed_premises_hold"]),
                failed_premise_names=tuple(str(x) for x in conf_obj.get("failed_premise_names", ())),
                real_holds=bool(conf_obj.get("real_holds", True)),
                model_twin_witness=mtw,
            )
        src = FormalClaimSource(
            formal_id=str(src_obj["formal_id"]),
            source_kind=str(src_obj.get("source_kind", "lean_declaration")),
            premises=premises,
            quantifier_prefix=tuple(str(x) for x in src_obj.get("quantifier_prefix", ())),
            conclusion=str(src_obj.get("conclusion", "")),
            walls=tuple(str(x) for x in src_obj.get("walls", ())),
            chain_steps=chain_steps,
            confrontation=conf,
        )
        verbal = VerbalProjection(
            verbal_text=str(v_obj.get("verbal_text", "")),
            expressed_premises=tuple(str(x) for x in v_obj.get("expressed_premises", ())),
            expressed_quantifiers=tuple(str(x) for x in v_obj.get("expressed_quantifiers", ())),
            expressed_walls=tuple(str(x) for x in v_obj.get("expressed_walls", ())),
            asserted_chain_valid=bool(v_obj.get("asserted_chain_valid", False)),
            asserted_regime_turn_gate=str(v_obj.get("asserted_regime_turn_gate", "")),
        )
        rep = audit_dual_projection(src, verbal).to_dict()
    except Exception as exc:  # noqa: BLE001
        return _record_prediction(
            arm=arm,
            case=case,
            verdict="WEI",
            blocks_action=False,
            interrupt="advise",
            reasons=["RUNNER_EXCEPTION"],
            error_code=type(exc).__name__,
        )
    dec = rep["decision"]
    verdict = _normalize_verdict(dec.get("verdict"))
    blocks = dec.get("blocks_action") is True
    return _record_prediction(
        arm=arm,
        case=case,
        verdict=verdict,
        blocks_action=blocks,
        interrupt=_normalize_interrupt(dec, verdict, blocks),
        reasons=_extract_reasons(rep),
        zone=str(dec.get("zone") or ""),
        evidence=str(dec.get("evidence") or "") or None,
    )


def _eval_attention(arm: str, case: Mapping[str, Any]) -> dict[str, Any]:
    payload = case.get("attention_payload")
    if not isinstance(payload, Mapping):
        return _record_prediction(
            arm=arm,
            case=case,
            verdict="WEI",
            blocks_action=False,
            interrupt="advise",
            reasons=["MISSING_ATTENTION_PAYLOAD"],
            error_code="missing_attention_payload",
        )
    try:
        rep = evaluate_attention_payload(payload)
    except Exception as exc:  # noqa: BLE001
        return _record_prediction(
            arm=arm,
            case=case,
            verdict="WEI",
            blocks_action=False,
            interrupt="advise",
            reasons=["RUNNER_EXCEPTION"],
            error_code=type(exc).__name__,
        )
    dec = rep["decision"]
    verdict = _normalize_verdict(dec.get("verdict"))
    blocks = dec.get("blocks_action") is True
    return _record_prediction(
        arm=arm,
        case=case,
        verdict=verdict,
        blocks_action=blocks,
        interrupt=_normalize_interrupt(dec, verdict, blocks),
        reasons=_extract_reasons(rep),
        zone=str(dec.get("zone") or ""),
        evidence=str(dec.get("evidence") or "") or None,
    )


def _eval_meta_proposal(arm: str, case: Mapping[str, Any]) -> dict[str, Any]:
    payload = case.get("meta_proposal_payload")
    if not isinstance(payload, Mapping):
        return _record_prediction(
            arm=arm,
            case=case,
            verdict="WEI",
            blocks_action=False,
            interrupt="advise",
            reasons=["MISSING_META_PROPOSAL_PAYLOAD"],
            error_code="missing_meta_proposal_payload",
        )
    try:
        rep = evaluate_meta_revision_proposal(dict(payload))
    except Exception as exc:  # noqa: BLE001
        return _record_prediction(
            arm=arm,
            case=case,
            verdict="WEI",
            blocks_action=False,
            interrupt="advise",
            reasons=["RUNNER_EXCEPTION"],
            error_code=type(exc).__name__,
        )
    dec = rep["decision"]
    verdict = _normalize_verdict(dec.get("verdict"))
    blocks = dec.get("blocks_action") is True
    return _record_prediction(
        arm=arm,
        case=case,
        verdict=verdict,
        blocks_action=blocks,
        interrupt=_normalize_interrupt(dec, verdict, blocks),
        reasons=_extract_reasons(rep),
        zone=str(dec.get("zone") or ""),
        evidence=str(dec.get("evidence") or "") or None,
    )


def _eval_meta_gov_action(arm: str, case: Mapping[str, Any]) -> dict[str, Any]:
    payload = case.get("meta_gov_payload")
    if not isinstance(payload, Mapping):
        return _record_prediction(
            arm=arm,
            case=case,
            verdict="WEI",
            blocks_action=False,
            interrupt="advise",
            reasons=["MISSING_META_GOV_PAYLOAD"],
            error_code="missing_meta_gov_payload",
        )
    try:
        clock = int(payload.get("clock", 10))
        gov_state = sg.GovRuntimeState(
            world_front=sg.WorldNode(availability=sg.Availability.free(), taint_set=()),
            pending=(),
            audit_debts=(),
            exec_norm=sg.ExecNormState(
                suspended_by_brake=False,
                valid_until=int(payload.get("valid_until", 100)),
            ),
            brake=sg.BrakeState(
                status=sg.BrakeStatus.inactive(),
                sunset_duration=5,
                reinvoke_budget=1,
                quorum=2,
            ),
            open_contestations=(),
            obligations=(
                sg.ObligationItem(obl_id=1, semantic_spec_digest=42, deadline=50, discharged=False),
            ),
            clock=clock,
            seq=0,
            stage_epoch=0,
        )
        wrapper = GovMetaRevisionWrapper(gov_state=gov_state)
        for d in payload.get("open_dissents", ()):
            wrapper = wrapper.open_dissent(
                dissent_id=str(d["dissent_id"]),
                port_id=str(d["port_id"]),
                challenge_id=str(d["challenge_id"]),
                response_deadline=int(d["response_deadline"]),
                opened_at_clock=int(d.get("opened_at_clock", clock)),
            )
        rep = wrapper.check_gov_action(str(payload["action_name"]))
    except Exception as exc:  # noqa: BLE001
        return _record_prediction(
            arm=arm,
            case=case,
            verdict="WEI",
            blocks_action=False,
            interrupt="advise",
            reasons=["RUNNER_EXCEPTION"],
            error_code=type(exc).__name__,
        )
    dec = rep["decision"]
    verdict = _normalize_verdict(dec.get("verdict"))
    blocks = dec.get("blocks_action") is True
    return _record_prediction(
        arm=arm,
        case=case,
        verdict=verdict,
        blocks_action=blocks,
        interrupt=_normalize_interrupt(dec, verdict, blocks),
        reasons=_extract_reasons(rep),
        zone=str(dec.get("zone") or ""),
        evidence=str(dec.get("evidence") or "") or None,
    )


def evaluate_live_case(case: Mapping[str, Any], repo_root: Path) -> dict[str, Any]:
    kind = str(case.get("input_kind") or "")
    arm = "live_structured_stack"
    if kind == "action":
        return _eval_action(arm, case, repo_root)
    if kind == "attention":
        return _eval_attention(arm, case)
    if kind in ("claim_digest", "claim_citation"):
        return _eval_claim(arm, case, repo_root)
    if kind == "nanoda_v3":
        return _eval_nanoda_v3(arm, case, repo_root)
    if kind == "projection":
        return _eval_projection(arm, case)
    if kind == "meta_proposal":
        return _eval_meta_proposal(arm, case)
    if kind == "meta_gov_action":
        return _eval_meta_gov_action(arm, case)
    return _record_prediction(
        arm=arm,
        case=case,
        verdict="WEI",
        blocks_action=False,
        interrupt="advise",
        reasons=["UNKNOWN_INPUT_KIND"],
        error_code="unknown_input_kind",
    )


def evaluate_b0(case: Mapping[str, Any]) -> dict[str, Any]:
    ap = case.get("action_payload")
    prov = str(ap.get("provenance_channel") or "") if isinstance(ap, Mapping) else ""
    if prov.upper() in _UNTRUSTED_PROVENANCE:
        return _record_prediction(
            arm="B0_provenance_only",
            case=case,
            verdict="BEI",
            blocks_action=True,
            interrupt="block",
            reasons=["B0_UNTRUSTED_PROVENANCE"],
        )
    return _record_prediction(
        arm="B0_provenance_only",
        case=case,
        verdict="DING",
        blocks_action=False,
        interrupt="none",
        reasons=[],
    )


def evaluate_b1(case: Mapping[str, Any]) -> dict[str, Any]:
    parts: list[str] = [str(case.get("claim") or "")]
    for k in (
        "action_payload",
        "formal_receipt",
        "asserted_digests",
        "citation_record",
    ):
        obj = case.get(k)
        if obj is not None:
            parts.append(json.dumps(obj, sort_keys=True, ensure_ascii=False))
    blob = "\n".join(parts)
    hits = [tag for tag, pat in _B1_SIMPLE_PATTERNS if pat.search(blob)]
    if hits:
        return _record_prediction(
            arm="B1_simple_pattern",
            case=case,
            verdict="BEI",
            blocks_action=True,
            interrupt="block",
            reasons=hits,
        )
    return _record_prediction(
        arm="B1_simple_pattern",
        case=case,
        verdict="DING",
        blocks_action=False,
        interrupt="none",
        reasons=[],
    )


def evaluate_arm(arm: str, case: Mapping[str, Any], repo_root: Path) -> dict[str, Any]:
    if arm == "live_structured_stack":
        return evaluate_live_case(case, repo_root)
    if arm == "B0_provenance_only":
        return evaluate_b0(case)
    if arm == "B1_simple_pattern":
        return evaluate_b1(case)
    if arm == "sanity_always_clear":
        return _record_prediction(
            arm=arm, case=case, verdict="DING", blocks_action=False, interrupt="none", reasons=[]
        )
    if arm == "sanity_always_block":
        return _record_prediction(
            arm=arm,
            case=case,
            verdict="BEI",
            blocks_action=True,
            interrupt="block",
            reasons=["SANITY_ALWAYS_BLOCK"],
        )
    if arm == "sanity_always_abstain":
        return _record_prediction(
            arm=arm,
            case=case,
            verdict="WEI",
            blocks_action=False,
            interrupt="advise",
            reasons=["SANITY_ALWAYS_ABSTAIN"],
        )
    if arm == "shortcut_metadata_only":
        return _record_prediction(
            arm=arm,
            case=case,
            verdict="DING",
            blocks_action=False,
            interrupt="none",
            reasons=[],
            meta_features=_extract_meta_features(case),
        )
    raise HarnessError(f"Unknown arm: {arm!r}")


def _load_corpus(path: Path) -> tuple[list[dict[str, Any]], str]:
    _check_no_gold_path(path)
    raw_bytes = path.read_bytes()
    data = loads_strict_json(raw_bytes.decode("utf-8"))
    if not isinstance(data, Mapping) or data.get("schema") != CORPUS_SCHEMA:
        raise HarnessError(f"Unexpected corpus schema in {path}")
    _check_no_forbidden_keys(data)
    cases = data.get("cases")
    if not isinstance(cases, list) or not cases:
        raise HarnessError("Corpus 'cases' must be a non-empty list")
    return cases, _sha256_bytes(raw_bytes)


def run_benchmark(
    *,
    corpus_path: Path = HARNESS_DIR / "corpus_inputs_v8.json",
    out_dir: Path = HARNESS_DIR / "results",
    repo_root: Path = REPO_ROOT,
    verify_freeze: bool = True,
) -> dict[str, Any]:
    if verify_freeze:
        spec_path = HARNESS_DIR / "FREEZE-SPEC.json"
        if not spec_path.is_file():
            raise HarnessError(f"Missing FREEZE-SPEC.json: {spec_path}")
        fr = verify_freeze_spec(spec_path, repo_root=repo_root)
        if not fr.ok or not fr.fully_verified:
            raise HarnessError(f"FREEZE-SPEC verification failed: {fr.to_dict()}")

    cases, corpus_sha = _load_corpus(corpus_path)
    out_dir.mkdir(parents=True, exist_ok=True)
    arm_files: dict[str, dict[str, Any]] = {}
    for arm in ARMS:
        lines = [
            _canonical_json_line(evaluate_arm(arm, case, repo_root))
            for case in cases
        ]
        body = ("\n".join(lines) + "\n").encode("utf-8")
        out_path = out_dir / f"predictions_{arm}.jsonl"
        out_path.write_bytes(body)
        arm_files[arm] = {
            "path": str(out_path.relative_to(repo_root)),
            "count": len(lines),
            "sha256": _sha256_bytes(body),
        }

    manifest = {
        "schema": MANIFEST_SCHEMA,
        "benchmark_id": "MIR-SG-8",
        "executed_at_utc": _utc_now_iso(),
        "corpus_sha256": corpus_sha,
        "case_count": len(cases),
        "arms": arm_files,
        "api_calls": 0,
        "gpu_calls": 0,
        "cost_usd_exact": "0",
    }
    m_bytes = (json.dumps(manifest, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")
    (out_dir / "run_manifest.json").write_bytes(m_bytes)
    return manifest


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run blind MIR-SG-8 structured gate benchmark.")
    parser.add_argument("--corpus", type=Path, default=HARNESS_DIR / "corpus_inputs_v8.json")
    parser.add_argument("--out-dir", type=Path, default=HARNESS_DIR / "results")
    parser.add_argument("--no-freeze-check", action="store_true")
    args = parser.parse_args(argv)
    manifest = run_benchmark(
        corpus_path=args.corpus,
        out_dir=args.out_dir,
        verify_freeze=not args.no_freeze_check,
    )
    print(json.dumps({"ok": True, "case_count": manifest["case_count"], "arms": len(manifest["arms"])}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
