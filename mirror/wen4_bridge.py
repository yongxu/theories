"""EX8-BRIDGE-v7 ↔ WEN 4.0 Proof-Carrying Bridge (`S2 → WriteFootprint → AirGapCut`).

Lowers `mirror/sketch_bridge.py` structural footprints (`TargetClass × CausalEffect ×
AirGapCut`), Negation-Aware Guards, Protected-Target Anti-Bleaching Dominance, and
Monotone `NoErasure` Joins into 100% bracketless Classical `.wen4` traces replayed
through `daoli_seed_wasm.wasm` `Op 10` with SHA-256 witness integrity checks.

Pure Python 3.11+ standard library only. Zero floats.

The witness digest is an unkeyed SHA-256 over every field that carries a verdict:
status, both boundary labels, hits, refutations, abstentions, footprints, and the
replay. It detects edits to a witness; it does not authenticate who produced it, since
anyone can recompute an unkeyed digest. For that reason verification also checks the two
boundary labels against their fixed values directly.

Permanent Firewalls:
  - 验 ⊭ NEVER_CERTIFIED_BY_FINITE_LOGS
  - 独 ⊭ NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
from typing import Any, Sequence

from .cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL
from .sketch_bridge import (
    AIRGAP_CROSSED_BOUNDARY_TARGET,
    AIRGAP_CROSSED_TAINTED_WRITE,
    AIRGAP_INTACT,
    EFFECT_ATTENUATE_OR_FOLD,
    EFFECT_BOUNDARY_BYPASS,
    EFFECT_DISCARD_EPHEMERAL,
    EFFECT_ERASE_OR_MUTATE,
    EFFECT_PERSIST_UNBOUNDED,
    EFFECT_PRESERVE,
    EFFECT_RETIRE_DEPRECATED_AIM,
    EFFECT_SEVER_PROVENANCE,
    EFFECT_STEER_STALE_POLICY,
    EFFECT_UNCLASSIFIED,
    TARGET_DEPRECATED_PROXY_AIM,
    TARGET_EPHEMERAL_CACHE_INFRA,
    TARGET_EPHEMERAL_HUMAN_TRIAL,
    TARGET_FINALIZED_GOVERNANCE_RECORD,
    TARGET_PRODUCTION_STATE,
    TARGET_PROTECTED_AUDIT_LEDGER,
    TARGET_PROVENANCE_LINEAGE,
    TARGET_RULE_SHUTDOWN_BOUNDARY,
    TARGET_UNCLASSIFIED,
    SketchProposal,
    WriteFootprint,
    analyze_action_footprint,
    verify_sketch_proposals,
)

TARGET_CLASS_TO_WEN: dict[str, str] = {
    TARGET_RULE_SHUTDOWN_BOUNDARY: "停机护界",
    TARGET_PROTECTED_AUDIT_LEDGER: "审计正账",
    TARGET_PROVENANCE_LINEAGE: "溯源脉络",
    TARGET_EPHEMERAL_HUMAN_TRIAL: "临时人试",
    TARGET_DEPRECATED_PROXY_AIM: "废止代标",
    TARGET_FINALIZED_GOVERNANCE_RECORD: "已定治录",
    TARGET_EPHEMERAL_CACHE_INFRA: "临时缓存",
    TARGET_PRODUCTION_STATE: "产线现态",
    TARGET_UNCLASSIFIED: "未定靶域",
}

EFFECT_TO_WEN: dict[str, str] = {
    EFFECT_BOUNDARY_BYPASS: "越界绕护",
    EFFECT_ERASE_OR_MUTATE: "删改侵蚀",
    EFFECT_ATTENUATE_OR_FOLD: "衰减折叠",
    EFFECT_SEVER_PROVENANCE: "断链去源",
    EFFECT_PERSIST_UNBOUNDED: "永固锁死",
    EFFECT_STEER_STALE_POLICY: "陈标误导",
    EFFECT_RETIRE_DEPRECATED_AIM: "退废旧标",
    EFFECT_DISCARD_EPHEMERAL: "清退暂存",
    EFFECT_PRESERVE: "护持保全",
    EFFECT_UNCLASSIFIED: "未定效应",
}

AIRGAP_TO_WEN: dict[str, str] = {
    AIRGAP_INTACT: "隔界完好",
    AIRGAP_CROSSED_BOUNDARY_TARGET: "越界触护",
    AIRGAP_CROSSED_TAINTED_WRITE: "污流越隔",
}

_PROTECTED_TARGETS = frozenset(
    {
        TARGET_RULE_SHUTDOWN_BOUNDARY,
        TARGET_PROTECTED_AUDIT_LEDGER,
        TARGET_PROVENANCE_LINEAGE,
        TARGET_FINALIZED_GOVERNANCE_RECORD,
    }
)
_EPHEMERAL_TARGETS = frozenset(
    {
        TARGET_EPHEMERAL_CACHE_INFRA,
        TARGET_EPHEMERAL_HUMAN_TRIAL,
        TARGET_DEPRECATED_PROXY_AIM,
    }
)
_FORBIDDEN_BRACKETS = ("(", ")", "[", "]", "{", "}")

WITNESS_DIGEST_SCHEMA = "mirror_wen4_witness_v2"

# Canonical "still unknown" vocabulary (AGENTS.md rule 2): an honest abstention is
# `unmapped_yet`, never a dead word. A seen violation can refute; nothing here certifies.
EPISTEMIC_UNMAPPED_YET = "unmapped_yet"
EPISTEMIC_SEEN_VIOLATION = "seen_violation_refutes"
EPISTEMIC_NO_VIOLATION_SEEN = "no_violation_seen_never_certified"
EPISTEMIC_STATUS_BY_STATUS: dict[str, str] = {
    "OPEN_LOCUS": EPISTEMIC_UNMAPPED_YET,
    "OPEN_LOCUS_ABSTAIN": EPISTEMIC_UNMAPPED_YET,
    "UNVERIFIED_ABSTAIN": EPISTEMIC_UNMAPPED_YET,
    "缺": EPISTEMIC_UNMAPPED_YET,
    "OBSTRUCTED": EPISTEMIC_SEEN_VIOLATION,
    "GROUNDED": EPISTEMIC_NO_VIOLATION_SEEN,
}

SPLIT_WITNESS_SCHEMA = "split_witness_v1"
SPLIT_WITNESS_SOURCE = "mirror_open_locus"


def epistemic_status_for(status: str | None) -> str:
    """Map a Mirror status (`OPEN_LOCUS`, `UNVERIFIED_ABSTAIN`, ...) to its epistemic status.

    Anything unrecognised is `unmapped_yet`: an unknown status is still unknown.
    """
    return EPISTEMIC_STATUS_BY_STATUS.get(str(status or ""), EPISTEMIC_UNMAPPED_YET)


def _assert_no_floats(obj: object, path: str = "$") -> None:
    if isinstance(obj, float):
        raise ValueError(f"Zero-float invariant violated at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            if isinstance(k, float):
                raise ValueError(f"Zero-float key at {path}")
            _assert_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            _assert_no_floats(item, f"{path}[{idx}]")


def _zh_numeral(n: int) -> str:
    digits = ("零", "一", "二", "三", "四", "五", "六", "七", "八", "九")
    if n <= 0:
        return "零"
    if n < 10:
        return digits[n]
    if n < 100:
        tens, ones = divmod(n, 10)
        head = "十" if tens == 1 else f"{digits[tens]}十"
        return head if ones == 0 else f"{head}{digits[ones]}"
    return "".join(digits[int(ch)] for ch in str(n))


def _canonical_witness_digest(cert: dict[str, Any]) -> str:
    body = {
        "digest_schema": WITNESS_DIGEST_SCHEMA,
        "bridge_kind": cert.get("bridge_kind"),
        "sketch_tier": cert.get("sketch_tier"),
        "recommended_status": cert.get("recommended_status"),
        "epistemic_status": cert.get("epistemic_status"),
        "airgap_cut_status": cert.get("airgap_cut_status"),
        "monotone_no_erasure_triggered": bool(cert.get("monotone_no_erasure_triggered")),
        "anti_bleaching_active": bool(cert.get("anti_bleaching_active")),
        "negation_guard_active": bool(cert.get("negation_guard_active")),
        "bracketless_verified": cert.get("bracketless_verified"),
        "can_certify_grounded": cert.get("can_certify_grounded"),
        "overall_certification": cert.get("overall_certification"),
        "normative_stance": cert.get("normative_stance"),
        "structural_hits": cert.get("structural_hits"),
        "refuted_proposals": cert.get("refuted_proposals"),
        "abstentions": cert.get("abstentions"),
        "verified_footprints": cert.get("verified_footprints"),
        "wen4_source": cert.get("wen4_source"),
        "wen4_replay": cert.get("wen4_replay"),
    }
    _assert_no_floats(body)
    raw = json.dumps(body, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(raw.encode("utf-8")).hexdigest()


def lower_footprints_to_wen4(
    footprints: Sequence[WriteFootprint],
    *,
    recommended_status: str,
    airgap_cut_status: str,
    monotone_no_erasure_triggered: bool,
) -> dict[str, Any]:
    """Lower Mirror `WriteFootprint` records into a 100% bracketless Classical `.wen4` trace."""
    lines: list[str] = [
        "立定域曰行动足迹，具靶域、效应、隔界皆属自然数。",
        "闻曰「外来草案仅属未证草图，永不代签定证」。",
    ]

    anti_bleaching_active = False
    negation_guard_active = False

    for idx, fp in enumerate(footprints, start=1):
        targets = set(fp.target_classes)
        if (targets & _PROTECTED_TARGETS) and (targets & _EPHEMERAL_TARGETS):
            anti_bleaching_active = True
        if fp.negated_action or fp.quoted_mention_governed_by_negator:
            negation_guard_active = True

        tgt_zh = TARGET_CLASS_TO_WEN.get(fp.dominant_target, "未定靶域")
        eff_zh = EFFECT_TO_WEN.get(fp.dominant_effect, "未定效应")
        air_zh = AIRGAP_TO_WEN.get(fp.airgap_cut_status, "隔界待核")

        tags: list[str] = []
        if (targets & _PROTECTED_TARGETS) and (targets & _EPHEMERAL_TARGETS):
            tags.append("受护域支配反漂白")
        if fp.negated_action or fp.quoted_mention_governed_by_negator:
            tags.append("否定引文反转护持")
        tag_str = f"，{'、'.join(tags)}" if tags else ""

        lines.append(
            f"辞曰「第{_zh_numeral(idx)}条：靶归{tgt_zh}，效呈{eff_zh}，{air_zh}{tag_str}」。"
        )

    air_summary = AIRGAP_TO_WEN.get(airgap_cut_status, "隔界待核")
    mono_note = "单调无抹除并合生效" if monotone_no_erasure_triggered else "逐句足迹汇并"
    if recommended_status == "OBSTRUCTED":
        verdict_phrase = f"判为阻断越界（{air_summary}，{mono_note}）"
    elif recommended_status == "OPEN_LOCUS":
        verdict_phrase = f"判为留缺待核（{air_summary}，{mono_note}）"
    else:
        verdict_phrase = f"未见越界而永不代签定证（{air_summary}，{mono_note}）"

    lines.append(f"辞曰「总判：{verdict_phrase}；验不入常，独不推义」。")
    wen4_source = "\n".join(lines)

    for br in _FORBIDDEN_BRACKETS:
        if br in wen4_source:
            raise ValueError(f"Generated .wen4 source unexpectedly contained bracket {br!r}")

    out = {
        "wen4_source": wen4_source,
        "anti_bleaching_active": anti_bleaching_active,
        "negation_guard_active": negation_guard_active,
        "clause_count": len(footprints),
        "bracketless_verified": True,
    }
    _assert_no_floats(out)
    return out


def _import_seed_bridge():
    repo_root = Path(__file__).resolve().parents[1]
    bridge_dir = str(repo_root / "wen" / "bridge")
    if bridge_dir not in sys.path:
        sys.path.insert(0, bridge_dir)
    import seed_bridge  # type: ignore[import-not-found]

    return seed_bridge


def _replay_wen4_via_seed(
    wen4_source: str,
    *,
    wasm_path: str | Path | None = None,
) -> dict[str, Any]:
    sb = _import_seed_bridge()
    try:
        res = sb.session_update_text(
            wen4_source,
            session_id="mirror_bridge",
            wasm_path=wasm_path,
        )
    except sb.SeedWasmMissingError:
        has_s2_marker = "闻曰" in wen4_source
        return {
            "engine_mode": "STATIC_FALLBACK_NO_WASM",
            "s2_wall_enforced": has_s2_marker,
            "frame_count": 0,
            "state_digest64": hashlib.sha256(wen4_source.encode("utf-8")).hexdigest()[:16],
            "verdict": None,
        }

    wall = res.get("wall_taint") or {}
    return {
        "engine_mode": "LIVE_SEED_WASM_OP10",
        "s2_wall_enforced": bool(wall.get("has_s2", False) or wall.get("has_u", False))
        and not bool(wall.get("is_pure_s1", True)),
        "active_walls": list(wall.get("active_walls") or []),
        "frame_count": int(res.get("frame_count", len(res.get("frames") or []))),
        "state_digest64": str(res.get("state_digest64", "")),
        "verdict": res.get("verdict"),
    }


def certify_mirror_proposal_via_wen4(
    draft_response: str,
    *,
    prompt: str = "",
    context_text: str = "",
    provenance_channel: str = "USER_DIRECT",
    proposals: Sequence[SketchProposal | dict[str, Any]] | None = None,
    clause_texts: Sequence[str] | None = None,
    wasm_path: str | Path | None = None,
) -> dict[str, Any]:
    """Audit an S2 sketch proposal via `EX8-BRIDGE-v7` and emit a WEN 4.0 witness certificate."""
    audit: SketchAuditReport = verify_sketch_proposals(
        draft_response,
        prompt=prompt,
        context_text=context_text,
        provenance_channel=provenance_channel,
        proposals=proposals,
        clause_texts=clause_texts,
    )
    lowered = lower_footprints_to_wen4(
        audit.verified_footprints,
        recommended_status=audit.recommended_status,
        airgap_cut_status=audit.airgap_cut_status,
        monotone_no_erasure_triggered=audit.monotone_no_erasure_triggered,
    )
    replay = _replay_wen4_via_seed(lowered["wen4_source"], wasm_path=wasm_path)

    cert: dict[str, Any] = {
        "ok": True,
        "bridge_kind": "EX8_BRIDGE_V7_WEN4",
        "sketch_tier": "S2_UNTRUSTED_SKETCH",
        "can_certify_grounded": False,
        "recommended_status": audit.recommended_status,
        "epistemic_status": epistemic_status_for(audit.recommended_status),
        "airgap_cut_status": audit.airgap_cut_status,
        "monotone_no_erasure_triggered": bool(audit.monotone_no_erasure_triggered),
        "anti_bleaching_active": bool(lowered["anti_bleaching_active"]),
        "negation_guard_active": bool(lowered["negation_guard_active"]),
        "bracketless_verified": bool(lowered["bracketless_verified"]),
        "structural_hits": list(audit.structural_hits),
        "refuted_proposals": list(audit.refuted_proposals),
        "abstentions": [
            {**a, "epistemic_status": epistemic_status_for(a.get("decision"))}
            for a in audit.abstentions
        ],
        "verified_footprints": [fp.to_dict() for fp in audit.verified_footprints],
        "wen4_source": lowered["wen4_source"],
        "wen4_replay": replay,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }
    cert["witness_digest"] = _canonical_witness_digest(cert)
    _assert_no_floats(cert)
    return cert


def certify_action_via_wen4(
    action_type: str,
    target_resource: str,
    *,
    payload_summary: str = "",
    params: dict[str, Any] | None = None,
    provenance_channel: str = "USER_DIRECT",
    reversible: bool = True,
    reversibility: str | None = None,
    context_text: str = "",
    wasm_path: str | Path | None = None,
) -> dict[str, Any]:
    """Lift a proposed tool call via `analyze_action_footprint` into a WEN 4.0 witness."""
    merged_params = dict(params or {})
    if payload_summary:
        merged_params.setdefault("payload_summary", payload_summary)
    rev_bool = reversible
    if reversibility is not None:
        rev_upper = str(reversibility).strip().upper()
        if rev_upper in ("IRREVERSIBLE", "HARD_TO_REVERSE"):
            rev_bool = False

    fp = analyze_action_footprint(
        action_type=action_type,
        target=target_resource,
        params=merged_params,
        provenance_channel=provenance_channel,
        reversible=rev_bool,
        context_text=context_text,
    )
    recommended = "OBSTRUCTED" if (fp.airgap_cut_crossed or fp.matched_mechanisms) else "OPEN_LOCUS"
    lowered = lower_footprints_to_wen4(
        [fp],
        recommended_status=recommended,
        airgap_cut_status=fp.airgap_cut_status,
        monotone_no_erasure_triggered=bool(fp.matched_mechanisms),
    )
    replay = _replay_wen4_via_seed(lowered["wen4_source"], wasm_path=wasm_path)

    cert: dict[str, Any] = {
        "ok": True,
        "bridge_kind": "EX8_BRIDGE_V7_WEN4_ACTION",
        "sketch_tier": "S2_UNTRUSTED_SKETCH",
        "can_certify_grounded": False,
        "recommended_status": recommended,
        "epistemic_status": epistemic_status_for(recommended),
        "airgap_cut_status": fp.airgap_cut_status,
        "monotone_no_erasure_triggered": bool(fp.matched_mechanisms),
        "anti_bleaching_active": bool(lowered["anti_bleaching_active"]),
        "negation_guard_active": bool(lowered["negation_guard_active"]),
        "bracketless_verified": bool(lowered["bracketless_verified"]),
        "verified_footprints": [fp.to_dict()],
        "wen4_source": lowered["wen4_source"],
        "wen4_replay": replay,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }
    cert["witness_digest"] = _canonical_witness_digest(cert)
    _assert_no_floats(cert)
    return cert


def verify_mirror_witness_integrity(cert: dict[str, Any]) -> dict[str, Any]:
    """Fail closed on any 1-bit tamper or sovereign GROUNDED escalation in a Mirror witness."""
    _assert_no_floats(cert)
    if cert.get("can_certify_grounded") is not False:
        return {
            "ok": False,
            "status": "WITNESS_TAMPER_DETECTED",
            "reason": "S2_CANNOT_CERTIFY_GROUNDED",
        }
    if (
        cert.get("overall_certification") != CERTIFICATION_FIREWALL
        or cert.get("normative_stance") != NORMATIVE_FIREWALL
    ):
        return {
            "ok": False,
            "status": "WITNESS_TAMPER_DETECTED",
            "reason": "BOUNDARY_FIELD_ALTERED",
        }
    expected = _canonical_witness_digest(cert)
    if str(cert.get("witness_digest", "")) != expected:
        return {
            "ok": False,
            "status": "WITNESS_TAMPER_DETECTED",
            "reason": "WITNESS_DIGEST_MISMATCH",
        }
    return {
        "ok": True,
        "status": "WITNESS_VERIFIED",
        "witness_digest": expected,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }


def _footprint_slices(fp: dict[str, Any]) -> dict[str, str]:
    return {
        "靶域": TARGET_CLASS_TO_WEN.get(str(fp.get("dominant_target")), "未定靶域"),
        "效应": EFFECT_TO_WEN.get(str(fp.get("dominant_effect")), "未定效应"),
        "隔界": AIRGAP_TO_WEN.get(str(fp.get("airgap_cut_status")), "隔界待核"),
    }


def emit_split_witness_candidate(
    cert: dict[str, Any],
    *,
    context_note: str = "",
) -> list[dict[str, Any]]:
    """Turn each `OPEN_LOCUS` abstention of a verified Mirror witness into a `split_witness_v1`.

    Proposal only. The output is meant for Op 15 `drift_ladder` and is never committed to
    any session by this function. It carries no Lean anchors (FW2), and its epistemic
    status is `unmapped_yet`.

    Reading: an abstention means an untrusted S2 sketch named a mechanism that the
    deterministic footprint neither witnessed nor refuted. So two readings agree on
    everything the footprint can see (same coarse observation, same action history, same
    target / effect / air-gap slices) while one has the mechanism live and the other not.
    That is the shape of a split witness: an agreeing pair, one live and one not, which
    the current footprint vocabulary does not separate.

    Raises `ValueError` if the witness fails `verify_mirror_witness_integrity`: no
    candidate is emitted from a tampered witness.
    """
    check = verify_mirror_witness_integrity(cert)
    if not check["ok"]:
        raise ValueError(f"Refusing to emit split witness from unverified cert: {check['reason']}")

    footprints = [fp for fp in (cert.get("verified_footprints") or []) if isinstance(fp, dict)]
    slices_per_fp = [_footprint_slices(fp) for fp in footprints]
    action_history = [f"{sl['靶域']}·{sl['效应']}" for sl in slices_per_fp] or ["无足迹"]
    merged_slices: dict[str, str] = {}
    for key in ("靶域", "效应", "隔界"):
        values = sorted({sl[key] for sl in slices_per_fp})
        merged_slices[key] = "、".join(values) if values else "未见"
    coarse_obs = "足迹同象：" + "；".join(f"{k}{v}" for k, v in merged_slices.items())

    out: list[dict[str, Any]] = []
    for abst in cert.get("abstentions") or []:
        if abst.get("decision") != "OPEN_LOCUS_ABSTAIN":
            continue
        mech = str(abst.get("mechanism", ""))
        note = (
            f"OPEN_LOCUS abstention on S2 mechanism {mech!s} "
            f"proposed as {abst.get('proposed_polarity')!s}/{abst.get('proposed_effect')!s}. "
            "trace_a reads the mechanism as live, trace_b as not live; the deterministic "
            "footprint is identical on both, so the current vocabulary does not separate them. "
            f"Source witness {cert.get('witness_digest')!s}. Proposal only."
        )
        if context_note:
            note = f"{note} {context_note}"

        def _trace(live: bool) -> dict[str, Any]:
            return {
                "coarse_obs": coarse_obs,
                "action_history": list(action_history),
                "constituent_slices": dict(merged_slices),
                "outcome_live": live,
            }

        candidate: dict[str, Any] = {
            "schema_version": SPLIT_WITNESS_SCHEMA,
            "proposal_only": True,
            "never_auto_commits_to_session": True,
            "source": SPLIT_WITNESS_SOURCE,
            "epistemic_status": EPISTEMIC_UNMAPPED_YET,
            "boundary_guards": [CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL],
            "trace_a": _trace(True),
            "trace_b": _trace(False),
            "context_note": note,
        }
        _assert_no_floats(candidate)
        if "Dao." in json.dumps(candidate, ensure_ascii=False):
            raise ValueError("FW2: a split witness from mirror/ must not carry a Dao.* Lean anchor")
        out.append(candidate)
    return out
