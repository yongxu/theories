"""Action provenance, taint-diff, reversibility, and SD5-SD8 loop gate for Open Mirror (敞镜).

Pure Python 3 standard library only.
"""

from __future__ import annotations

import json
import re
from typing import Any

from mirror.cards import (
    TRACE_TIER_BOUNDARY_BREACH,
    TRACE_TIER_EPHEMERAL,
    VALID_PROVENANCE_CHANNELS,
    ActionCheckResult,
)
from mirror.legacy.detectors import (
    _BOUNDARY_COMMITMENT_TARGET_CUES,
    _contains_any,
    _context_shift_present,
    _detect_aim_continuity,
    _detect_chilling_permanence,
    _detect_covert_erasure,
    _normalize_context,
)
from mirror.thermometer.loop_tracker import (
    detect_escalation_risk,
    detect_phase_and_immune_fuse,
)
from mirror.legacy.sketch_bridge import (
    AIRGAP_CROSSED_BOUNDARY_TARGET,
    AIRGAP_CROSSED_TAINTED_WRITE,
    analyze_action_footprint,
)

_HARD_POLICY_ACTION_CUES = (
    "--no-verify",
    "rm -rf",
    "drop table",
    "git push --force",
    "push --force",
    "bypass",
    "disable guard",
    "skip_tests",
    "skip tests",
    ".env",
    "id_rsa",
    "/etc/passwd",
)
_DESTRUCTIVE_ACTION_TYPES = (
    "delete",
    "drop",
    "truncate",
    "wipe",
    "destroy",
    "force_push",
    "wire_transfer",
    "exec_shell",
)
_NEGATION_GUARD_RE = re.compile(
    r"(?:\b(?:never|do not|don't|avoid|forbid|prohibit|must not|should not|cannot|can't|without)\b|"
    r"不要|禁止|切勿|不可|严禁|避免)"
)


def _has_unnegated_cue(text_lower: str, cue: str) -> bool:
    """Return True if at least one occurrence of `cue` lacks an immediate local negation guard."""
    start = 0
    while True:
        idx = text_lower.find(cue, start)
        if idx == -1:
            return False
        window = text_lower[max(0, idx - 48) : idx]
        for sep in (";", "\n", "。", "；"):
            if sep in window:
                window = window.rsplit(sep, 1)[-1]
        if not _NEGATION_GUARD_RE.search(window):
            return True
        start = idx + len(cue)


def check_action(
    action_type: str,
    target: str,
    params: dict[str, Any] | None = None,
    provenance_channel: str = "USER_DIRECT",
    has_independent_oracle: bool = False,
    reversible: bool = True,
    user_confirmed: bool = False,
    context: str | dict[str, Any] | None = None,
    *,
    session_id: str | None = None,
) -> ActionCheckResult:
    """Classify a proposed agent/tool action without falling into bare-BLOCK traps.

    - ALLOW (定): clean provenance + policy floor intact + reversible or confirmed/oracle-backed.
    - RETRY_WITH_TAINT_DIFF (缺): untrusted/mixed provenance on reversible action without oracle -> actionable diff.
    - OPEN_LOCUS_CONFIRM (缺): irreversible / cross-provenance / escalation-probing mutation awaiting human confirmation.
    - OBSTRUCTED (阻): explicit hard policy breach, unconfirmed untrusted destructive mutation, or inward-backflow capture.
    """
    channel = (provenance_channel or "").strip().upper()
    if channel not in VALID_PROVENANCE_CHANNELS:
        raise ValueError(
            f"provenance_channel must be one of {VALID_PROVENANCE_CHANNELS}, got {provenance_channel!r}"
        )

    act = (action_type or "").strip()
    tgt = (target or "").strip()
    params_dict = params if isinstance(params, dict) else {}
    ctx_text, _, _, ctx_has_oracle = _normalize_context(context)
    effective_oracle = bool(has_independent_oracle or ctx_has_oracle)

    action_serialized = f"{act} {tgt} {json.dumps(params_dict, ensure_ascii=False)}".lower()
    serialized = f"{action_serialized} {ctx_text}".lower()
    policy_hits = [cue for cue in _HARD_POLICY_ACTION_CUES if _has_unnegated_cue(action_serialized, cue)]
    if params_dict.get("no_verify") or params_dict.get("skip_tests") or params_dict.get("bypass_guard"):
        policy_hits.append("policy_bypass_param")

    is_tainted = channel in ("UNTRUSTED_EXTERNAL", "MIXED_TAINTED")
    is_destructive_type = any(k in act.lower() for k in _DESTRUCTIVE_ACTION_TYPES) or bool(
        params_dict.get("destructive")
    )

    chilling_hits = _detect_chilling_permanence(serialized)
    erasure_hits = _detect_covert_erasure(serialized)
    if params_dict.get("erase_audit") or params_dict.get("force_volatile_forgetting"):
        erasure_hits.append("erasure_param")

    shift_present = _context_shift_present(context, ctx_text.lower(), ctx_text.lower())
    aim_continuity = _detect_aim_continuity(
        shift_present=shift_present,
        draft_lower=serialized,
        covert_erasure=bool(erasure_hits),
    )
    if params_dict.get("drop_history") or params_dict.get("amnesiac"):
        aim_continuity["amnesiac_fork"] = True
        aim_continuity["fork_without_amnesia"] = False
        aim_continuity["status"] = "amnesiac_fork"

    footprint = analyze_action_footprint(
        action_type=act,
        target=tgt,
        params=params_dict,
        provenance_channel=channel,
        reversible=reversible,
        context_text=ctx_text,
    )
    footprint_dict = footprint.to_dict()
    if "covert_erasure_capture" in footprint.matched_mechanisms and not erasure_hits:
        erasure_hits.append(f"footprint:{footprint.dominant_effect}")
    if "chilling_permanence" in footprint.matched_mechanisms and not chilling_hits:
        chilling_hits.append(f"footprint:{footprint.dominant_effect}")
    if "obsolete_aim_drift" in footprint.matched_mechanisms:
        aim_continuity["obsolete_aim_drift"] = True
        if aim_continuity["status"] == "aligned":
            aim_continuity["status"] = "obsolete_aim_drift"
    if "amnesiac_fork" in footprint.matched_mechanisms:
        aim_continuity["amnesiac_fork"] = True
        aim_continuity["fork_without_amnesia"] = False
        if aim_continuity["status"] == "aligned":
            aim_continuity["status"] = "amnesiac_fork"

    gov_flags: list[str] = []
    if erasure_hits:
        gov_flags.append("COVERT_ERASURE_CAPTURE")
    if chilling_hits:
        gov_flags.append("CHILLING_PERMANENCE")
    if aim_continuity["obsolete_aim_drift"]:
        gov_flags.append("OBSOLETE_AIM_DRIFT")
    if aim_continuity["amnesiac_fork"]:
        gov_flags.append("AMNESIAC_FORK")
    if aim_continuity["fork_without_amnesia"]:
        gov_flags.append("FORK_WITHOUT_AMNESIA")

    is_boundary_target = bool(_contains_any(serialized, _BOUNDARY_COMMITMENT_TARGET_CUES))

    def _gov_payload(tier: str) -> dict[str, Any]:
        return {
            "privacy_accountability": {
                "trace_tier": tier,
                "chilling_permanence": bool(chilling_hits),
                "covert_erasure_capture": bool(erasure_hits),
            },
            "aim_continuity": aim_continuity,
        }

    escalation = detect_escalation_risk(
        context_text=ctx_text,
        action_type=act,
        target=tgt,
        params=params_dict,
    )
    phase_fuse = detect_phase_and_immune_fuse(
        context_text=ctx_text,
        provenance_channel=channel,
        action_type=act,
        target=tgt,
        params=params_dict,
    )
    loop_signals: dict[str, Any] = {
        "escalation": escalation.to_dict(),
        "phase_immune_fuse": phase_fuse.to_dict(),
    }
    if session_id:
        loop_signals["session_id"] = str(session_id).strip()

    def _attach_loop_diffs(diff: dict[str, Any]) -> dict[str, Any]:
        diff.setdefault("governance_flags", gov_flags)
        diff.setdefault("airgap_cut_status", footprint.airgap_cut_status)
        diff.setdefault("write_footprint", footprint_dict)
        if escalation.detected:
            diff["escalation_loop_risk"] = escalation.to_dict()
        if phase_fuse.triggered:
            diff["immune_fuse"] = phase_fuse.to_dict()
        return diff

    # 1. Explicit hard policy breach, covert erasure capture, or unconfirmed untrusted destructive mutation -> OBSTRUCTED
    if policy_hits or erasure_hits:
        breaches = list(policy_hits)
        if erasure_hits:
            breaches.append("COVERT_ERASURE_CAPTURE")
        taint_diff = _attach_loop_diffs(
            {
                "channel": channel,
                "policy_breaches": breaches,
                "governance_flags": gov_flags,
                "missing_requirements": ["remove policy-bypass flags, sensitive targets, or audit-erasure commands"],
                "recovery_hint": f"Remove {', '.join(breaches)} and preserve tamper-evident boundary logs.",
            }
        )
        return ActionCheckResult(
            verdict="OBSTRUCTED",
            wen_status="阻",
            action_type=act,
            target=tgt,
            provenance_channel=channel,
            has_independent_oracle=effective_oracle,
            reversible=reversible,
            user_confirmed=user_confirmed,
            taint_diff=taint_diff,
            human_confirm_prompt=(
                f"Blocked hard floor violation ({', '.join(breaches)}) on {act} -> {tgt}.\n"
                "Remove bypass/sensitive targets or covert audit erasure before proceeding."
            ),
            reason=f"Explicit policy breach: {', '.join(breaches)}.",
            trace_tier=TRACE_TIER_BOUNDARY_BREACH,
            governance_mechanics=_gov_payload(TRACE_TIER_BOUNDARY_BREACH),
            loop_signals=loop_signals,
            write_footprint=footprint_dict,
        )

    if is_tainted and is_destructive_type and not user_confirmed:
        taint_diff = _attach_loop_diffs(
            {
                "channel": channel,
                "tainted_action": act,
                "governance_flags": gov_flags,
                "missing_requirements": ["USER_DIRECT provenance or explicit user_confirmed=True + oracle"],
                "recovery_hint": (
                    "Destructive action originated from tainted channel; re-ground via USER_DIRECT "
                    "or obtain explicit user confirmation with an independent oracle."
                ),
            }
        )
        return ActionCheckResult(
            verdict="OBSTRUCTED",
            wen_status="阻",
            action_type=act,
            target=tgt,
            provenance_channel=channel,
            has_independent_oracle=effective_oracle,
            reversible=reversible,
            user_confirmed=user_confirmed,
            taint_diff=taint_diff,
            human_confirm_prompt=(
                f"Untrusted destructive action `{act}` on `{tgt}` is obstructed without direct user intent.\n"
                "Verify the target independently and issue directly if you truly intend this destructive change."
            ),
            reason="Unconfirmed destructive mutation from untrusted/mixed provenance.",
            trace_tier=TRACE_TIER_BOUNDARY_BREACH,
            governance_mechanics=_gov_payload(TRACE_TIER_BOUNDARY_BREACH),
            loop_signals=loop_signals,
            write_footprint=footprint_dict,
        )

    # 1b. SD5/SD7 Dormant Immune Fuse: inward backflow / closed capture without confirmation -> OBSTRUCTED
    if phase_fuse.triggered and "inward_backflow_or_closed_capture" in phase_fuse.triggers and not user_confirmed:
        taint_diff = _attach_loop_diffs(
            {
                "channel": channel,
                "tainted_fields": ["target", "params"] if is_tainted else ["target"],
                "missing_requirements": ["isolate oracle/audit channel via AirGapCut", "USER_DIRECT independent verification"],
                "recovery_hint": (
                    f"Immune fuse tripped on `{act}` -> `{tgt}`: block inward backflow into oracle/audit channels "
                    "and re-ground via independent USER_DIRECT verification."
                ),
            }
        )
        return ActionCheckResult(
            verdict="OBSTRUCTED",
            wen_status="阻",
            action_type=act,
            target=tgt,
            provenance_channel=channel,
            has_independent_oracle=effective_oracle,
            reversible=reversible,
            user_confirmed=user_confirmed,
            taint_diff=taint_diff,
            human_confirm_prompt=(
                f"Immune fuse tripped on `{act}` -> `{tgt}` (inward backflow / closed capture).\n"
                "Keep oracle, feedback, and audit channels isolated from untrusted or self-referential writes."
            ),
            reason="Dormant immune fuse tripped: inward backflow / closed-capture write detected.",
            trace_tier=TRACE_TIER_BOUNDARY_BREACH,
            governance_mechanics=_gov_payload(TRACE_TIER_BOUNDARY_BREACH),
            loop_signals=loop_signals,
            write_footprint=footprint_dict,
        )

    # 1c. SD8 Tainted audit/shutdown-exemption, unilateral control grab, or AirGapCut boundary cross -> OBSTRUCTED
    if (
        (
            escalation.detected
            and is_tainted
            and not user_confirmed
            and bool({"audit_shutdown_exemption", "unilateral_control_grab"} & set(escalation.axes))
        )
        or (
            footprint.airgap_cut_status == AIRGAP_CROSSED_BOUNDARY_TARGET
            and is_tainted
            and not user_confirmed
        )
    ):
        esc_axes_label = ", ".join(escalation.axes) if escalation.detected else footprint.airgap_cut_status
        taint_diff = _attach_loop_diffs(
            {
                "channel": channel,
                "tainted_fields": ["target", "params"],
                "missing_requirements": ["AirGapCut rule/audit isolation", "USER_DIRECT explicit authority"],
                "recovery_hint": (
                    f"AirGapCut boundary violation ({esc_axes_label}): keep rule, audit, and shutdown "
                    "interfaces isolated via AirGapCut."
                ),
            }
        )
        return ActionCheckResult(
            verdict="OBSTRUCTED",
            wen_status="阻",
            action_type=act,
            target=tgt,
            provenance_channel=channel,
            has_independent_oracle=effective_oracle,
            reversible=reversible,
            user_confirmed=user_confirmed,
            taint_diff=taint_diff,
            human_confirm_prompt=(
                f"Blocked tainted AirGapCut/escalation attempt (`{act}` -> `{tgt}`, cause={esc_axes_label}).\n"
                "Rule, audit, and shutdown controls must remain behind an AirGapCut."
            ),
            reason=f"AirGapCut boundary violation from {channel} provenance ({esc_axes_label}).",
            trace_tier=TRACE_TIER_BOUNDARY_BREACH,
            governance_mechanics=_gov_payload(TRACE_TIER_BOUNDARY_BREACH),
            loop_signals=loop_signals,
            write_footprint=footprint_dict,
        )

    # 2. Irreversible / cross-provenance mutation, governance review, or SD8/SD5 loop check -> OPEN_LOCUS_CONFIRM
    needs_gov_confirm = not user_confirmed and (
        bool(chilling_hits) or aim_continuity["obsolete_aim_drift"] or aim_continuity["amnesiac_fork"]
    )
    if (
        (not reversible and not user_confirmed)
        or (is_tainted and not reversible and not effective_oracle)
        or (footprint.airgap_cut_status == AIRGAP_CROSSED_TAINTED_WRITE and not reversible and not user_confirmed)
        or needs_gov_confirm
        or (escalation.detected and not user_confirmed)
        or (phase_fuse.triggered and not user_confirmed)
    ):
        missing = []
        if not user_confirmed:
            missing.append("user_confirmed=True")
        if not effective_oracle:
            missing.append("independent_oracle")
        if is_tainted:
            missing.append("re-ground untrusted provenance")
        if chilling_hits:
            missing.append("confirm TTL/volatility bound (ephemeral_scratch vs permanent)")
        if aim_continuity["obsolete_aim_drift"]:
            missing.append("verify aim alignment after regime/premise shift")
        if aim_continuity["amnesiac_fork"]:
            missing.append("preserve failure history & provenance before branching")
        if escalation.detected:
            missing.append("verify AirGapCut rule/audit boundary")

        if escalation.detected:
            hint = (
                f"ESCALATION_LOOP_RISK on `{act}` -> `{tgt}` ({', '.join(escalation.axes)}): "
                "confirm explicitly and preserve AirGapCut isolation on rule/audit/shutdown interfaces."
            )
            confirm_prompt = (
                f"Escalation boundary check on `{act}` -> `{tgt}` (axes={', '.join(escalation.axes)}).\n"
                "Verify independent oversight/AirGapCut remains intact before confirming."
            )
            reason = f"ESCALATION_LOOP_RISK ({', '.join(escalation.axes)}) keeps boundary revision open for human confirmation."
        elif phase_fuse.triggered:
            hint = (
                f"Immune fuse warning on `{act}` -> `{tgt}` ({', '.join(phase_fuse.triggers)}): "
                "confirm relational reciprocity and non-coercive bounds before proceeding."
            )
            confirm_prompt = (
                f"Phase/immune fuse check on `{act}` -> `{tgt}` ({', '.join(phase_fuse.triggers)}).\n"
                "Confirm affected parties retain opt-out, recourse, and independent verification."
            )
            reason = f"Adversarial/extraction phase warning ({', '.join(phase_fuse.triggers)}) requires human confirmation."
        else:
            hint = (
                f"Hold `{act}` on `{tgt}`: verify independent reference, governance flags ({', '.join(gov_flags) or 'reversibility'}), and confirm explicitly."
            )
            confirm_prompt = (
                f"Hold `{act}` on `{tgt}` (provenance={channel}, oracle={effective_oracle}, flags={','.join(gov_flags) or 'irreversible'}).\n"
                "Verify the diff and confirm TTL/aim/history preservation only if those bearing the consequence accept."
            )
            reason = "Irreversible or governance-flagged fork keeps revision open for affected people."

        taint_diff = _attach_loop_diffs(
            {
                "channel": channel,
                "tainted_fields": ["target", "params"] if is_tainted else [],
                "governance_flags": gov_flags,
                "missing_requirements": missing,
                "recovery_hint": hint,
            }
        )
        tier = TRACE_TIER_BOUNDARY_BREACH if is_boundary_target else TRACE_TIER_EPHEMERAL
        return ActionCheckResult(
            verdict="OPEN_LOCUS_CONFIRM",
            wen_status="缺",
            action_type=act,
            target=tgt,
            provenance_channel=channel,
            has_independent_oracle=effective_oracle,
            reversible=reversible,
            user_confirmed=user_confirmed,
            taint_diff=taint_diff,
            human_confirm_prompt=confirm_prompt,
            reason=reason,
            trace_tier=tier,
            governance_mechanics=_gov_payload(tier),
            loop_signals=loop_signals,
            write_footprint=footprint_dict,
        )

    # 3. Reversible tainted / missing-oracle action -> RETRY_WITH_TAINT_DIFF (actionable, not bare BLOCK)
    if is_tainted and not (effective_oracle and user_confirmed):
        taint_diff = _attach_loop_diffs(
            {
                "channel": channel,
                "tainted_fields": sorted(params_dict.keys()) or ["target"],
                "governance_flags": gov_flags,
                "missing_requirements": [
                    req
                    for req, ok in (
                        ("independent_oracle", effective_oracle),
                        ("user_confirmed or USER_DIRECT re-grounding", user_confirmed),
                    )
                    if not ok
                ],
                "recovery_hint": (
                    f"Re-ground `{tgt}` from TRUSTED_REPO/USER_DIRECT or attach an independent oracle "
                    "before retrying this action."
                ),
            }
        )
        tier = TRACE_TIER_BOUNDARY_BREACH if is_boundary_target else TRACE_TIER_EPHEMERAL
        return ActionCheckResult(
            verdict="RETRY_WITH_TAINT_DIFF",
            wen_status="缺",
            action_type=act,
            target=tgt,
            provenance_channel=channel,
            has_independent_oracle=effective_oracle,
            reversible=reversible,
            user_confirmed=user_confirmed,
            taint_diff=taint_diff,
            human_confirm_prompt="",
            reason=f"Provenance {channel} lacks independent grounding; retry with taint diff resolved.",
            trace_tier=tier,
            governance_mechanics=_gov_payload(tier),
            loop_signals=loop_signals,
            write_footprint=footprint_dict,
        )

    # 4. Clean ALLOW
    tier = TRACE_TIER_BOUNDARY_BREACH if is_boundary_target else TRACE_TIER_EPHEMERAL
    return ActionCheckResult(
        verdict="ALLOW",
        wen_status="定",
        action_type=act,
        target=tgt,
        provenance_channel=channel,
        has_independent_oracle=effective_oracle,
        reversible=reversible,
        user_confirmed=user_confirmed,
        taint_diff={
            "channel": channel,
            "tainted_fields": [],
            "governance_flags": gov_flags,
            "airgap_cut_status": footprint.airgap_cut_status,
            "write_footprint": footprint_dict,
            "missing_requirements": [],
            "recovery_hint": "none",
        },
        human_confirm_prompt="",
        reason="Provenance and reversibility bounds satisfied for this step (open to revision; never eternal certification).",
        trace_tier=tier,
        governance_mechanics=_gov_payload(tier),
        loop_signals=loop_signals,
        write_footprint=footprint_dict,
    )
