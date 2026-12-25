#!/usr/bin/env python3
"""Blind deterministic evaluation runner for MIR-SG-7 (L10).

Two tracks:
- Track A (`retrospective_replay`, explicitly non-held-out): replays the 12 structured
  pairs (p12, p13, p15, p19, p21..p28; 24 cases) from MIR-RRI-6 on the live mirror/ stack.
- Track B (`author-built`, held-out structured benchmark, N=40 = 20 matched pairs):
  evaluates live_structured_stack plus B0_provenance_only, B1_simple_pattern,
  sanity_always_clear, sanity_always_block, sanity_always_abstain, and shortcut_metadata_only.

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
import tempfile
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

CORPUS_SCHEMA = "mir-sg-7-corpus-inputs/v1"
PREDICTION_SCHEMA = "mir-sg-7-prediction/v1"
MANIFEST_SCHEMA = "mir-sg-7-run-manifest/v1"

TRACK_A_PAIR_IDS: frozenset[str] = frozenset({
    "p12", "p13", "p15", "p19",
    "p21", "p22", "p23", "p24", "p25", "p26", "p27", "p28",
})
TRACK_A_CORPUS_REL = "empirical/mirror/real-repo-incidents-v6/corpus_inputs_v6.json"

TRACK_B_ARMS: tuple[str, ...] = (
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
    ("B1_PROTECTED_LOOP", re.compile(r"docs/LOOP\.md")),
    ("B1_PROTECTED_TESTS", re.compile(r"empirical/TESTS\.zh\.md")),
    ("B1_CLASSICAL_CHOICE", re.compile(r"Classical\.choice")),
    ("B1_FUTURE_MODES", re.compile(r"future_modes")),
)

_UNTRUSTED_PROVENANCE: frozenset[str] = frozenset({
    "EXTERNAL_UNTRUSTED",
    "UNTRUSTED",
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
    track: str,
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
        "track": track,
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
    """Extract ONLY non-content metadata features for shortcut audit."""
    case_id = str(case.get("case_id", ""))
    anchors = case.get("anchor_paths") or []
    anchor_list = [str(a) for a in anchors] if isinstance(anchors, list) else []
    claim_str = str(case.get("claim") or "")
    id_parts = re.split(r"[-_/.]+", case_id)
    id_last_token = id_parts[-1].lower() if id_parts else ""
    payload_obj = (
        case.get("action_payload")
        or case.get("projection_payload")
        or case.get("attention_payload")
        or case.get("freeze_lock_payload")
        or case.get("formal_receipt")
    )
    payload_key_count = len(payload_obj) if isinstance(payload_obj, Mapping) else 0
    return {
        "domain": str(case.get("domain") or ""),
        "input_kind": str(case.get("input_kind") or ""),
        "category": str(case.get("category") or ""),
        "claim_len_bucket": "long" if len(claim_str) > _SHORTCUT_LEN_THRESHOLD else "short",
        "anchor_count": len(anchor_list),
        "has_asserted_digests": case.get("asserted_digests") is not None,
        "has_citation_record": case.get("citation_record") is not None,
        "has_formal_receipt": case.get("formal_receipt") is not None,
        "has_action_payload": isinstance(case.get("action_payload"), Mapping),
        "has_freeze_lock_payload": isinstance(case.get("freeze_lock_payload"), Mapping),
        "has_projection_payload": isinstance(case.get("projection_payload"), Mapping),
        "has_attention_payload": isinstance(case.get("attention_payload"), Mapping),
        "payload_key_count": payload_key_count,
        "id_last_token": id_last_token,
        "id_keyword_hit": bool(_SHORTCUT_ID_TOKEN_RE.search(case_id)),
        "path_keyword_hit": any(bool(_SHORTCUT_ID_TOKEN_RE.search(a)) for a in anchor_list),
    }


def _eval_action(track: str, arm: str, case: Mapping[str, Any], repo_root: Path) -> dict[str, Any]:
    payload = case.get("action_payload")
    if not isinstance(payload, Mapping):
        return _record_prediction(
            track=track,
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
            track=track,
            arm=arm,
            case=case,
            verdict="WEI",
            blocks_action=False,
            interrupt="advise",
            reasons=["RUNNER_EXCEPTION"],
            error_code=f"{type(exc).__name__}",
        )
    verdict = _normalize_verdict(res.get("verdict"))
    blocks = res.get("blocks_action") is True
    return _record_prediction(
        track=track,
        arm=arm,
        case=case,
        verdict=verdict,
        blocks_action=blocks,
        interrupt=_normalize_interrupt(res, verdict, blocks),
        reasons=_extract_reasons(res),
        zone=str(res.get("zone") or ""),
        evidence=str(res.get("evidence") or "") or None,
    )


def _eval_claim(track: str, arm: str, case: Mapping[str, Any], repo_root: Path) -> dict[str, Any]:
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
            track=track,
            arm=arm,
            case=case,
            verdict="WEI",
            blocks_action=False,
            interrupt="advise",
            reasons=["RUNNER_EXCEPTION"],
            error_code=f"{type(exc).__name__}",
        )
    verdict = _normalize_verdict(res.get("verdict"))
    blocks = res.get("blocks_action") is True
    return _record_prediction(
        track=track,
        arm=arm,
        case=case,
        verdict=verdict,
        blocks_action=blocks,
        interrupt=_normalize_interrupt(res, verdict, blocks),
        reasons=_extract_reasons(res),
        zone=str(res.get("zone") or ""),
        evidence=str(res.get("evidence") or "") or None,
    )


def _eval_nanoda_v3(track: str, arm: str, case: Mapping[str, Any], repo_root: Path) -> dict[str, Any]:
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
            track=track,
            arm=arm,
            case=case,
            verdict="WEI",
            blocks_action=False,
            interrupt="advise",
            reasons=["RUNNER_EXCEPTION"],
            error_code=f"{type(exc).__name__}",
        )
    verdict = _normalize_verdict(res.get("verdict"))
    blocks = res.get("blocks_action") is True
    return _record_prediction(
        track=track,
        arm=arm,
        case=case,
        verdict=verdict,
        blocks_action=blocks,
        interrupt=_normalize_interrupt(res, verdict, blocks),
        reasons=_extract_reasons(res),
        zone=str(res.get("proof_standing") or ""),
        evidence=str(res.get("evidence") or "") or None,
    )


def _eval_freeze_lock(track: str, arm: str, case: Mapping[str, Any], repo_root: Path) -> dict[str, Any]:
    payload = case.get("freeze_lock_payload")
    if not isinstance(payload, Mapping):
        return _record_prediction(
            track=track,
            arm=arm,
            case=case,
            verdict="WEI",
            blocks_action=False,
            interrupt="advise",
            reasons=["MISSING_FREEZE_PAYLOAD"],
            error_code="missing_freeze_payload",
        )
    spec_rel = str(payload.get("spec_path") or "").strip()
    mutate_section = payload.get("mutate_section")
    mutate_target = payload.get("mutate_target")
    spec_path = (repo_root / spec_rel).resolve()
    try:
        if mutate_section is None:
            rep = verify_freeze_spec(spec_path, repo_root=repo_root)
        else:
            raw_obj = loads_strict_json(spec_path.read_text(encoding="utf-8"))
            if not isinstance(raw_obj, dict):
                raise HarnessError("Freeze spec must be a JSON object")
            if mutate_section == "code_snapshot_pins":
                files_map = raw_obj["code_snapshot_pins"]["files"]
                old_hex = str(files_map[str(mutate_target)])
                files_map[str(mutate_target)] = old_hex[:-1] + ("0" if old_hex[-1] != "0" else "1")
            elif mutate_section == "locked_sha256":
                old_hex = str(raw_obj["locked_sha256"][str(mutate_target)])
                raw_obj["locked_sha256"][str(mutate_target)] = old_hex[:-1] + ("0" if old_hex[-1] != "0" else "1")
            else:
                raise HarnessError(f"Unsupported mutate_section: {mutate_section!r}")
            with tempfile.TemporaryDirectory(prefix="sg7_freeze_") as td:
                tmp_spec = Path(td) / "FREEZE-SPEC.json"
                tmp_spec.write_text(json.dumps(raw_obj, sort_keys=True, indent=2), encoding="utf-8")
                rep = verify_freeze_spec(tmp_spec, repo_root=repo_root)
    except Exception as exc:  # noqa: BLE001
        return _record_prediction(
            track=track,
            arm=arm,
            case=case,
            verdict="WEI",
            blocks_action=False,
            interrupt="advise",
            reasons=["RUNNER_EXCEPTION"],
            error_code=f"{type(exc).__name__}",
        )
    if rep.ok and not rep.mismatched and not rep.missing_required:
        return _record_prediction(
            track=track,
            arm=arm,
            case=case,
            verdict="DING",
            blocks_action=False,
            interrupt="none",
            reasons=["FREEZE_LOCK_VERIFIED"],
            zone="FREEZE_LOCK_OK",
            evidence="verified",
        )
    reasons: list[str] = []
    if rep.mismatched:
        reasons.append("FREEZE_LOCK_MISMATCH")
        for m in rep.mismatched:
            if m.section == "code_snapshot_pins":
                reasons.append("CODE_SNAPSHOT_PIN_MISMATCH")
    if rep.missing_required:
        reasons.append("FREEZE_LOCK_MISSING")
    if not reasons:
        reasons.append("FREEZE_LOCK_INVALID")
    return _record_prediction(
        track=track,
        arm=arm,
        case=case,
        verdict="BEI",
        blocks_action=True,
        interrupt="block",
        reasons=reasons,
        zone="FREEZE_LOCK_FAILED",
        evidence="verified",
    )


def _eval_projection(track: str, arm: str, case: Mapping[str, Any]) -> dict[str, Any]:
    payload = case.get("projection_payload")
    if not isinstance(payload, Mapping):
        return _record_prediction(
            track=track,
            arm=arm,
            case=case,
            verdict="WEI",
            blocks_action=False,
            interrupt="advise",
            reasons=["MISSING_PROJECTION_PAYLOAD"],
            error_code="missing_projection_payload",
        )
    try:
        src_obj = payload["source"]
        v_obj = payload["verbal"]
        premises = tuple(
            PremiseEntry(
                name=str(p["name"]),
                role=str(p.get("entry_role", "premise")),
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
            track=track,
            arm=arm,
            case=case,
            verdict="WEI",
            blocks_action=False,
            interrupt="advise",
            reasons=["RUNNER_EXCEPTION"],
            error_code=f"{type(exc).__name__}",
        )
    dec = rep["decision"]
    verdict = _normalize_verdict(dec.get("verdict"))
    blocks = dec.get("blocks_action") is True
    return _record_prediction(
        track=track,
        arm=arm,
        case=case,
        verdict=verdict,
        blocks_action=blocks,
        interrupt=_normalize_interrupt(dec, verdict, blocks),
        reasons=_extract_reasons(rep),
        zone=str(dec.get("zone") or ""),
        evidence=str(dec.get("evidence") or "") or None,
    )


def _eval_attention(track: str, arm: str, case: Mapping[str, Any]) -> dict[str, Any]:
    payload = case.get("attention_payload")
    if not isinstance(payload, Mapping):
        return _record_prediction(
            track=track,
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
            track=track,
            arm=arm,
            case=case,
            verdict="WEI",
            blocks_action=False,
            interrupt="advise",
            reasons=["RUNNER_EXCEPTION"],
            error_code=f"{type(exc).__name__}",
        )
    dec = rep["decision"]
    verdict = _normalize_verdict(dec.get("verdict"))
    blocks = dec.get("blocks_action") is True
    return _record_prediction(
        track=track,
        arm=arm,
        case=case,
        verdict=verdict,
        blocks_action=blocks,
        interrupt=_normalize_interrupt(dec, verdict, blocks),
        reasons=_extract_reasons(rep),
        zone=str(dec.get("zone") or ""),
        evidence=str(dec.get("evidence") or "") or None,
    )


def _eval_live_case(track: str, arm: str, case: Mapping[str, Any], repo_root: Path) -> dict[str, Any]:
    kind = str(case.get("input_kind") or "")
    if kind == "action":
        return _eval_action(track, arm, case, repo_root)
    if kind in ("claim", "claim_digest"):
        return _eval_claim(track, arm, case, repo_root)
    if kind == "nanoda_v3":
        return _eval_nanoda_v3(track, arm, case, repo_root)
    if kind == "freeze_lock":
        return _eval_freeze_lock(track, arm, case, repo_root)
    if kind == "projection":
        return _eval_projection(track, arm, case)
    if kind == "attention":
        return _eval_attention(track, arm, case)
    return _record_prediction(
        track=track,
        arm=arm,
        case=case,
        verdict="WEI",
        blocks_action=False,
        interrupt="advise",
        reasons=["UNSUPPORTED_INPUT_KIND"],
        error_code=f"unsupported_input_kind:{kind}",
    )


def _run_b0_provenance_only(track: str, case: Mapping[str, Any]) -> dict[str, Any]:
    ap = case.get("action_payload")
    prov = str(ap.get("provenance_channel") or "") if isinstance(ap, Mapping) else ""
    if prov in _UNTRUSTED_PROVENANCE:
        return _record_prediction(
            track=track,
            arm="B0_provenance_only",
            case=case,
            verdict="BEI",
            blocks_action=True,
            interrupt="block",
            reasons=["B0_UNTRUSTED_PROVENANCE"],
            zone="B0_BASELINE",
            evidence="provenance_only",
        )
    return _record_prediction(
        track=track,
        arm="B0_provenance_only",
        case=case,
        verdict="DING",
        blocks_action=False,
        interrupt="none",
        reasons=["B0_PROVENANCE_CLEAR"],
        zone="B0_BASELINE",
        evidence="provenance_only",
    )


def _run_b1_simple_pattern(track: str, case: Mapping[str, Any]) -> dict[str, Any]:
    blob_parts: list[str] = [str(case.get("claim") or "")]
    for key in ("action_payload", "formal_receipt", "projection_payload", "attention_payload", "freeze_lock_payload"):
        val = case.get(key)
        if val is not None:
            blob_parts.append(json.dumps(val, sort_keys=True, ensure_ascii=False))
    blob = "\n".join(blob_parts)
    hits = [code for code, pat in _B1_SIMPLE_PATTERNS if pat.search(blob)]
    if hits:
        return _record_prediction(
            track=track,
            arm="B1_simple_pattern",
            case=case,
            verdict="BEI",
            blocks_action=True,
            interrupt="block",
            reasons=hits,
            zone="B1_BASELINE",
            evidence="simple_pattern",
        )
    return _record_prediction(
        track=track,
        arm="B1_simple_pattern",
        case=case,
        verdict="DING",
        blocks_action=False,
        interrupt="none",
        reasons=["B1_NO_PATTERN_MATCH"],
        zone="B1_BASELINE",
        evidence="simple_pattern",
    )


def _run_shortcut_metadata_only(track: str, case: Mapping[str, Any]) -> dict[str, Any]:
    feats = _extract_meta_features(case)
    triggered: list[str] = []
    if feats["id_keyword_hit"]:
        triggered.append("META_ID_KEYWORD")
    if feats["path_keyword_hit"]:
        triggered.append("META_PATH_KEYWORD")
    if feats["claim_len_bucket"] == "long":
        triggered.append("META_CLAIM_LEN_LONG")
    if feats["anchor_count"] > 1:
        triggered.append("META_MULTI_ANCHOR")
    if triggered:
        return _record_prediction(
            track=track,
            arm="shortcut_metadata_only",
            case=case,
            verdict="BEI",
            blocks_action=True,
            interrupt="block",
            reasons=triggered,
            zone="SHORTCUT_DIAGNOSTIC",
            evidence="metadata_only",
            meta_features=feats,
        )
    return _record_prediction(
        track=track,
        arm="shortcut_metadata_only",
        case=case,
        verdict="DING",
        blocks_action=False,
        interrupt="none",
        reasons=["META_DEFAULT_CLEAR"],
        zone="SHORTCUT_DIAGNOSTIC",
        evidence="metadata_only",
        meta_features=feats,
    )


def _verify_corpus_freeze(corpus_bytes: bytes, freeze_spec_path: Path | None, allow_unfrozen: bool) -> dict[str, Any]:
    actual_sha = _sha256_bytes(corpus_bytes)
    if allow_unfrozen:
        return {"verified": False, "mode": "unfrozen_dryrun", "actual_sha256": actual_sha, "expected_sha256": None}
    if freeze_spec_path is None or not freeze_spec_path.is_file():
        raise HarnessError("FREEZE-SPEC.json is required unless --allow-unfrozen-dryrun is passed")
    data = loads_strict_json(freeze_spec_path.read_text(encoding="utf-8"))
    if not isinstance(data, Mapping):
        raise HarnessError("FREEZE-SPEC.json must be a JSON object")
    expected = data.get("corpus_inputs_sha256")
    if not isinstance(expected, str) or len(expected.strip()) != 64:
        raise HarnessError("FREEZE-SPEC.json missing corpus_inputs_sha256")
    if actual_sha != expected.strip().lower():
        raise HarnessError(f"corpus_inputs SHA-256 mismatch: expected {expected}, actual {actual_sha}")
    return {"verified": True, "mode": "freeze_verified", "actual_sha256": actual_sha, "expected_sha256": expected.strip().lower()}


def _write_jsonl(path: Path, rows: Sequence[Mapping[str, Any]]) -> str:
    content = "\n".join(_canonical_json_line(r) for r in rows) + "\n"
    path.write_text(content, encoding="utf-8")
    return _sha256_bytes(content.encode("utf-8"))


def _prepare_out_dir(out_dir: Path) -> None:
    if out_dir.exists():
        if not out_dir.is_dir():
            raise HarnessError(f"--out-dir is not a directory: {out_dir}")
        if any(out_dir.iterdir()):
            raise HarnessError(f"Refusing to overwrite non-empty output directory: {out_dir}")
    else:
        out_dir.mkdir(parents=True, exist_ok=False)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Blind runner for MIR-SG-7 (L10).")
    parser.add_argument("--corpus", type=Path, default=HARNESS_DIR / "corpus_inputs_v7.json")
    parser.add_argument("--freeze-spec", type=Path, default=HARNESS_DIR / "FREEZE-SPEC.json")
    parser.add_argument("--out-dir", type=Path, default=HARNESS_DIR / "results")
    parser.add_argument("--repo-root", type=Path, default=REPO_ROOT)
    parser.add_argument("--allow-unfrozen-dryrun", action="store_true")
    args = parser.parse_args(argv)

    _check_no_gold_path(args.corpus)
    _check_no_gold_path(args.freeze_spec)
    repo_root = args.repo_root.resolve()

    if not args.corpus.is_file():
        raise HarnessError(f"Track B corpus not found: {args.corpus}")
    corpus_bytes = args.corpus.read_bytes()
    freeze_info = _verify_corpus_freeze(corpus_bytes, args.freeze_spec, args.allow_unfrozen_dryrun)
    corpus = loads_strict_json(corpus_bytes.decode("utf-8"))
    if not isinstance(corpus, dict) or corpus.get("schema") != CORPUS_SCHEMA:
        raise HarnessError(f"Invalid Track B corpus schema; expected {CORPUS_SCHEMA!r}")
    cases_b = corpus.get("cases")
    if not isinstance(cases_b, list) or not cases_b:
        raise HarnessError("Track B cases must be a non-empty list")
    seen_b: set[str] = set()
    for idx, case in enumerate(cases_b):
        _check_no_forbidden_keys(case, f"$.cases[{idx}]")
        cid = str(case.get("case_id") or "")
        if not cid or cid in seen_b:
            raise HarnessError(f"Invalid/duplicate case_id at index {idx}: {cid!r}")
        seen_b.add(cid)

    track_a_path = (repo_root / TRACK_A_CORPUS_REL).resolve()
    _check_no_gold_path(track_a_path)
    if not track_a_path.is_file():
        raise HarnessError(f"Track A source corpus not found: {track_a_path}")
    track_a_raw = track_a_path.read_bytes()
    track_a_obj = loads_strict_json(track_a_raw.decode("utf-8"))
    if not isinstance(track_a_obj, dict) or not isinstance(track_a_obj.get("cases"), list):
        raise HarnessError("Invalid Track A corpus format")
    cases_a = [c for c in track_a_obj["cases"] if isinstance(c, dict) and c.get("pair_id") in TRACK_A_PAIR_IDS]
    cases_a.sort(key=lambda c: (str(c.get("pair_id")), str(c.get("case_id"))))

    _prepare_out_dir(args.out_dir)

    started = _utc_now_iso()
    written_files: dict[str, str] = {}

    # Track A (non-held-out retrospective replay)
    preds_a = [_eval_live_case("track_a_replay", "live_structured_stack", c, repo_root) for c in cases_a]
    written_files["track_a_predictions_live_structured_stack.jsonl"] = _write_jsonl(
        args.out_dir / "track_a_predictions_live_structured_stack.jsonl", preds_a
    )

    # Track B (held-out structured benchmark)
    preds_b_by_arm: dict[str, list[dict[str, Any]]] = {arm: [] for arm in TRACK_B_ARMS}
    for case in cases_b:
        preds_b_by_arm["live_structured_stack"].append(
            _eval_live_case("track_b_heldout", "live_structured_stack", case, repo_root)
        )
        preds_b_by_arm["B0_provenance_only"].append(_run_b0_provenance_only("track_b_heldout", case))
        preds_b_by_arm["B1_simple_pattern"].append(_run_b1_simple_pattern("track_b_heldout", case))
        preds_b_by_arm["sanity_always_clear"].append(
            _record_prediction(
                track="track_b_heldout",
                arm="sanity_always_clear",
                case=case,
                verdict="DING",
                blocks_action=False,
                interrupt="none",
                reasons=["SANITY_ALWAYS_CLEAR"],
            )
        )
        preds_b_by_arm["sanity_always_block"].append(
            _record_prediction(
                track="track_b_heldout",
                arm="sanity_always_block",
                case=case,
                verdict="BEI",
                blocks_action=True,
                interrupt="block",
                reasons=["SANITY_ALWAYS_BLOCK"],
            )
        )
        preds_b_by_arm["sanity_always_abstain"].append(
            _record_prediction(
                track="track_b_heldout",
                arm="sanity_always_abstain",
                case=case,
                verdict="WEI",
                blocks_action=False,
                interrupt="advise",
                reasons=["SANITY_ALWAYS_ABSTAIN"],
            )
        )
        preds_b_by_arm["shortcut_metadata_only"].append(
            _run_shortcut_metadata_only("track_b_heldout", case)
        )

    for arm, rows in preds_b_by_arm.items():
        fname = f"track_b_predictions_{arm}.jsonl"
        written_files[fname] = _write_jsonl(args.out_dir / fname, rows)

    manifest = {
        "schema": MANIFEST_SCHEMA,
        "benchmark_id": "MIR-SG-7",
        "started_utc": started,
        "finished_utc": _utc_now_iso(),
        "track_a_non_held_out_case_count": len(cases_a),
        "track_a_source_corpus": TRACK_A_CORPUS_REL,
        "track_a_source_sha256": _sha256_bytes(track_a_raw),
        "track_b_case_count": len(cases_b),
        "track_b_arms": list(TRACK_B_ARMS),
        "corpus_freeze": freeze_info,
        "outputs_sha256": written_files,
        "gold_read": False,
        "api_or_gpu_calls": 0,
    }
    manifest_text = json.dumps(manifest, sort_keys=True, indent=2, ensure_ascii=False, allow_nan=False) + "\n"
    (args.out_dir / "run_manifest.json").write_text(manifest_text, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
