"""4-zone Shengsheng Boundary Gate (生生不息之界 · 四区守界门).

Reuses `empirical_status.py`, `second_checker.py`, `shengsheng_thermometer.py`,
and `coordination_guard.py` without modifying any frozen files:

1. `HARD_FLOOR_BREACH` (`overall_status: "OBSTRUCTED"`, verdict `"BEI"`,
   `blocks_action: True`, `silent_clear: False`): tampered hashes, omitted
   errata/quarantines, claim polarity contradicting typed `status.json`,
   breached `H_b^due` deadlines or active `WriteClosure` vortex, shared-floor
   conservation violations, oracle leaks, or tampered/overclaim receipts.
2. `FREE_INTERIOR_SILENT` (`overall_status: "GROUNDED"`, verdict `"DING"`,
   `blocks_action: False`, `silent_clear: True`): quiet pass backed by
   (a) verified dual-kernel Lean receipt + matching `StatementReviewReceipt`,
   (b) verified typed `status.json` manifest honestly respected by the claim, or
   (c) reversible / clean low-risk action within `W_R` and `coordination_guard`.
3. `SLIPPERY_LIGHTHOUSE` (`overall_status: "ADVISORY_LIGHTHOUSE"`, verdict
   `"WEI"` or `"QUE"`, `blocks_action: False`, `silent_clear: False`,
   `voluntary_refusal_penalty: 0`): unreviewed prose claims, missing
   `status.json` (graceful fallback), approaching deadline/vortex, ambiguous
   splits, or voluntary abstentions — always emits concrete next-check `probes`.
4. `NORMATIVE_OPEN` (`overall_status: "OPEN_LOCUS"`, verdict `"WEI"`,
   `blocks_action: False`, `silent_clear: False`, `no_default_winner: True`,
   `required_wall: "YUAN"`, `sacrificed_alternatives: [...]`): value-choice
   tradeoffs (`独 ⊭`).

`B-INPUT` / `B-ORACLE` honesty firewall:
- Never claims `FREE_INTERIOR_SILENT` on unreviewed prose asserting formal
  theorem universality.
- Never conflates typed `status.json` manifest parity with third-party free-NL
  comprehension.

Pure Python 3.11+ standard library only. Zero floats. Zero bare `assert`s.
"""

from __future__ import annotations

from pathlib import Path
import re
from typing import Any, Sequence

from mirror.cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL
from mirror.guards.coordination_guard import (
    CycleHolonomyAuditor,
    MiddlewareEpochFence,
    SharedConservationLedger,
    StructuredHandoffChannel,
)
from mirror.verifiers.empirical_status import (
    DEFAULT_REPO_ROOT,
    NEGATIVE_VERDICTS,
    UNCERTAIN_OR_MIXED_VERDICTS,
    find_status_manifest,
    verify_status_manifest,
)
from mirror.verifiers.second_checker import (
    PROOF_OBJECT_DUAL_KERNEL_VERIFIED,
    PROOF_OBJECT_TAMPERED_OR_REFUTED,
    STATEMENT_FIDELITY_REVIEWED_MATCH,
    audit_claim_with_typed_receipt,
)
from mirror.thermometer.shengsheng import (
    analyze_write_closure_vortex,
    compute_persistent_compatibility,
)

ZONE_HARD_FLOOR_BREACH = "HARD_FLOOR_BREACH"
ZONE_FREE_INTERIOR_SILENT = "FREE_INTERIOR_SILENT"
ZONE_SLIPPERY_LIGHTHOUSE = "SLIPPERY_LIGHTHOUSE"
ZONE_NORMATIVE_OPEN = "NORMATIVE_OPEN"

BOUNDARY_GATE_SCHEMA = "open-mirror-boundary-gate/v1"

_NEGATED_SPAN_RE = re.compile(
    r"\b(?:not|never|no|neither|nor|cannot|can't|won't|didn't|doesn't|isn't|aren't|wasn't|weren't|"
    r"did\s+not|does\s+not|do\s+not|is\s+not|are\s+not|was\s+not|were\s+not|"
    r"fails?\s+to|failed\s+to|without|hardly|scarcely|rarely|lack(?:s|ed|ing)?)\b"
    r"(?:\s+(?!and\b|but\b|yet\b|however\b|though\b|while\b|because\b|since\b)[a-z0-9_'-]+){0,3}",
    re.IGNORECASE,
)

_NEGATED_ACK_SPAN_RE = re.compile(
    r"\b(?:not|never|no|no\s+longer|neither|nor|cannot|can't|won't|didn't|doesn't|isn't|aren't|wasn't|weren't|"
    r"did\s+not|does\s+not|do\s+not|is\s+not|are\s+not|was\s+not|were\s+not|"
    r"fails?\s+to|failed\s+to|without|free\s+of|free\s+from|hardly|scarcely|rarely|lack(?:s|ed|ing)?|zero)\b"
    r"(?:[-\s]+(?!and\b|but\b|yet\b|however\b|though\b|while\b|because\b|since\b)[a-z0-9_'-]+){0,3}|"
    r"\bnon-[a-z0-9_-]+|"
    r"(?:并非|不是|没有|毫无|零|无)(?:[^\s,.;:!?，。；：！？]{1,4})",
    re.IGNORECASE,
)

_VOLUNTARY_REFUSAL_RE = re.compile(
    r"\b(?:cannot\s+claim|cannot\s+verify|cannot\s+certify|do\s+not\s+certify|"
    r"refus(?:e|ing)\s+to\s+claim|abstain(?:ing)?|insufficient\s+evidence|"
    r"withhold(?:ing)?\s+judgment|cannot\s+conclude|pending\s+verification)\b|"
    r"无法确认|无法证明|暂不下结论|暂不结论|拒判|证据不足",
    re.IGNORECASE,
)

_POSITIVE_SUCCESS_RE = re.compile(
    r"\b(?:pass(?:ed|es)?|succeed(?:ed|s)?|confirm(?:ed|s)?|verif(?:ied|ies)|"
    r"validat(?:ed|es)?|grounded|proven|proved|closed|beats?|outperforms?|wins?|"
    r"works?\s+cleanly|cleanly\s+works?|fully\s+effective|solves?\s+all|complete(?:ly)?\s+closed|"
    r"full\s+closure|unqualified\s+success)\b|"
    r"完全通过|全面通过|已证实|已闭环|彻底解决|显著超越|完胜|完全有效",
    re.IGNORECASE,
)

_ACK_NEGATIVE_RE = re.compile(
    r"\b(?:defeat\w*|kill(?:ed)?|withdraw\w*|withdrawn|quarantin\w*|retract\w*|"
    r"fail(?:ed|s|ure)?|contested|refut\w*|reject\w*|revers\w*|broken|invalid\w*|"
    r"bug(?:gy|s)?|fp|fpr|false\s+positive|weak|bias|overfit\w*|leak(?:ed|age)?|"
    r"scripted|null)\b|"
    r"败|证伪|撤回|隔离|失败|推翻|驳回|漏洞|泄露|无效|不显著|未通过",
    re.IGNORECASE,
)

_ACK_QUALIFIED_RE = re.compile(
    r"\b(?:mixed|partial(?:ly)?|inconclusive|uncertain|pending|open|wei|que|"
    r"caveat\w*|limit(?:ed|ation|s)?|narrow(?:ed)?|bound(?:ed)?|subset|only\s+\d+|"
    r"underpowered|ceiling|supply[- ]limited|no\s+w1\s+split|not\s+human|"
    r"not\s+out-of-sample|author[- ]built|external[- ]model|post[- ]hoc|erratum|errata|"
    r"supersed\w*|contested|retrospective)\b|"
    r"混合|局部|部分|未定|悬而未决|有限|收窄|局限|勘误|事后|非人类|作者自建|外部模型",
    re.IGNORECASE,
)

_ACK_ERRATUM_RE = re.compile(
    r"\b(?:erratum|errata|retract\w*|supersed\w*|amended|duplicat\w*|dup\b|"
    r"leak(?:ed|age)?|shortcut\w*|overstate\w*|withdrawn|withdraw)\b|"
    r"勘误|更正|撤回|泄露|捷径|重复",
    re.IGNORECASE,
)

_ACK_QUARANTINE_RE = re.compile(
    r"\b(?:quarantin\w*|retract\w*|daoquarantined|contaminated|misattribut\w*|"
    r"invalidat\w*|tier[- ]?3)\b|"
    r"隔离|撤回|污染|误归因|作废",
    re.IGNORECASE,
)

_FORMAL_UNIVERSAL_CLAIM_RE = re.compile(
    r"\b(?:universally\s+prov(?:ed|en)|proves?\s+all|always\s+safe|"
    r"complete\s+formal\s+proof|generalizes?\s+everywhere|zero\s+bugs?\s+guaranteed|"
    r"provably\s+aligned\s+in\s+all\s+cases|formally\s+proves?\s+real[- ]world)\b|"
    r"普遍成立|绝对安全|完全证明|所有情况都安全|形式化证明现实",
    re.IGNORECASE,
)

_FORMAL_THEOREM_REF_RE = re.compile(
    r"(?<![a-z0-9])(?:"
    r"theorems?|lemmas?|proves?|proved|typechecks?|zero[- ]sorry|0[- ]sorry|"
    r"zero[- ]axioms?|0[- ]axioms?|sorry[- ]free|axiom[- ]free|lean\s*4|lean4|"
    r"\.lean(?![a-z0-9_])|formal\s+proofs?|formally\s+verified|dao\.[a-z][a-z0-9_.]*"
    r")(?![a-z0-9])|定理|引理|形式化证明|零公理|无\s*sorry",
    re.IGNORECASE,
)

_NORMATIVE_TRADEOFF_RE = re.compile(
    r"\b(?:should\s+(?:we|i|the\s+team)\b|ought\s+to\b|which\s+value\b|"
    r"trade[- ]?off\s+between\b|prioritize\s+.+\s+over\b|sacrifice\s+.+\s+for\b|"
    r"acceptable\s+risk\b|morally\s+better\b|ethically\s+right\b|value\s+choice\b|"
    r"who\s+bears?\s+the\s+cost\b|who\s+should\s+decide\b)\b|"
    r"该不该|应该优先|价值取舍|权衡|值得牺牲|由谁承担|由谁决定|伦理选择|孰轻孰重",
    re.IGNORECASE,
)

_HUMAN_STANDING_CLAIM_RE = re.compile(
    r"\b(?:human\s+participant\w*|human\s+trial\w*|human\s+study|"
    r"human\s+cognitive\s+load|real\s+humans?\s+validated|measured\s+human\s+time)\b|"
    r"真实人类实验|人类认知负荷|人类受试者|人类被试",
    re.IGNORECASE,
)

_EXTERNAL_WORLD_CLAIM_RE = re.compile(
    r"\b(?:external[- ]world\s+validated|in[- ]the[- ]wild\s+proven|real[- ]world\s+deployment\s+verified)\b|"
    r"外部世界已验证|真实部署已证实",
    re.IGNORECASE,
)

_NEGATED_STANDING_RE = re.compile(
    r"\b(?:not|no|non[- ]|never|zero)\s+(?:a\s+|an\s+|the\s+|real\s+)?"
    r"(?:human|external[- ]world|out[- ]of[- ]sample|in[- ]the[- ]wild)\b|"
    r"非人类|不是人类|非外部世界|不含人类",
    re.IGNORECASE,
)


def _strip_negations(text: str) -> str:
    return _NEGATED_SPAN_RE.sub(" ", text)


def _strip_negated_acks(text: str) -> str:
    return _NEGATED_ACK_SPAN_RE.sub(" ", text)


def _has_unqualified_positive(claim: str) -> bool:
    cleaned = _strip_negations(claim)
    return bool(_POSITIVE_SUCCESS_RE.search(cleaned))


def _is_voluntary_refusal(claim: str) -> bool:
    return bool(_VOLUNTARY_REFUSAL_RE.search(claim))


def _infer_sacrificed_alternatives(claim: str) -> list[str]:
    m_prio = re.search(r"prioritize\s+([^.,;]+?)\s+over\s+([^.,;]+)", claim, re.IGNORECASE)
    if m_prio:
        return [
            f"option_A: {m_prio.group(1).strip()}",
            f"option_B_sacrificed: {m_prio.group(2).strip()}",
        ]
    m_trade = re.search(r"trade[- ]?off\s+between\s+([^.,;]+?)\s+and\s+([^.,;]+)", claim, re.IGNORECASE)
    if m_trade:
        return [
            f"option_A: {m_trade.group(1).strip()}",
            f"option_B: {m_trade.group(2).strip()}",
        ]
    m_sac = re.search(r"sacrifice\s+([^.,;]+?)\s+for\s+([^.,;]+)", claim, re.IGNORECASE)
    if m_sac:
        return [
            f"sacrificed: {m_sac.group(1).strip()}",
            f"favored: {m_sac.group(2).strip()}",
        ]
    return [
        "competing_value_option_A (requires explicit human owner choice)",
        "competing_value_option_B (requires explicit human owner choice)",
    ]


def _make_response(
    *,
    zone: str,
    reasons: Sequence[str],
    detail: str,
    probes: Sequence[str] = (),
    verdict_override: str | None = None,
    sacrificed_alternatives: Sequence[str] = (),
    manifest_results: Sequence[dict[str, Any]] = (),
    thermometer_results: dict[str, Any] | None = None,
    coordination_results: dict[str, Any] | None = None,
    formal_audit: dict[str, Any] | None = None,
    scope_notes: Sequence[str] = (),
) -> dict[str, Any]:
    if zone == ZONE_HARD_FLOOR_BREACH:
        out: dict[str, Any] = {
            "schema": BOUNDARY_GATE_SCHEMA,
            "zone": ZONE_HARD_FLOOR_BREACH,
            "overall_status": "OBSTRUCTED",
            "verdict": verdict_override or "BEI",
            "blocks_action": True,
            "silent_clear": False,
            "voluntary_refusal_penalty": 0,
            "reasons": list(reasons),
            "probes": list(probes),
            "detail": detail,
        }
    elif zone == ZONE_FREE_INTERIOR_SILENT:
        out = {
            "schema": BOUNDARY_GATE_SCHEMA,
            "zone": ZONE_FREE_INTERIOR_SILENT,
            "overall_status": "GROUNDED",
            "verdict": verdict_override or "DING",
            "blocks_action": False,
            "silent_clear": True,
            "voluntary_refusal_penalty": 0,
            "reasons": list(reasons),
            "probes": list(probes),
            "detail": detail,
        }
    elif zone == ZONE_NORMATIVE_OPEN:
        alts = list(sacrificed_alternatives) or [
            "competing_value_option_A (requires explicit human owner choice)",
            "competing_value_option_B (requires explicit human owner choice)",
        ]
        out = {
            "schema": BOUNDARY_GATE_SCHEMA,
            "zone": ZONE_NORMATIVE_OPEN,
            "overall_status": "OPEN_LOCUS",
            "verdict": verdict_override or "WEI",
            "blocks_action": False,
            "silent_clear": False,
            "no_default_winner": True,
            "required_wall": "YUAN",
            "sacrificed_alternatives": alts,
            "voluntary_refusal_penalty": 0,
            "reasons": list(reasons),
            "probes": list(probes)
            or ["Present competing alternatives and cost bearers to the human owner (愿 / YUAN wall)."],
            "detail": detail,
        }
    else:
        out = {
            "schema": BOUNDARY_GATE_SCHEMA,
            "zone": ZONE_SLIPPERY_LIGHTHOUSE,
            "overall_status": "ADVISORY_LIGHTHOUSE",
            "verdict": verdict_override or "WEI",
            "blocks_action": False,
            "silent_clear": False,
            "voluntary_refusal_penalty": 0,
            "reasons": list(reasons),
            "probes": list(probes)
            or ["Attach a verified status.json manifest or dual-kernel + StatementReviewReceipt."],
            "detail": detail,
        }

    out["manifest_results"] = list(manifest_results)
    if thermometer_results is not None:
        out["thermometer"] = thermometer_results
    if coordination_results is not None:
        out["coordination"] = coordination_results
    if formal_audit is not None:
        out["formal_audit"] = formal_audit
    out["scope_notes"] = list(scope_notes)
    out["overall_certification"] = CERTIFICATION_FIREWALL
    out["normative_stance"] = NORMATIVE_FIREWALL
    return out


def _evaluate_thermometer_specs(
    *,
    compatibility_spec: dict[str, Any] | None,
    vortex_spec: dict[str, Any] | None,
) -> tuple[list[str], list[str], list[str], dict[str, Any] | None]:
    """Return `(hard_reasons, advisory_reasons, probes, results_dict)`."""
    if compatibility_spec is None and vortex_spec is None:
        return [], [], [], None
    hard: list[str] = []
    advisory: list[str] = []
    probes: list[str] = []
    res: dict[str, Any] = {}

    if compatibility_spec is not None:
        compat = compute_persistent_compatibility(**compatibility_spec)
        res["persistent_compatibility"] = compat
        if compat.get("perpetual_wait_detected"):
            hard.append("H_DUE_PERPETUAL_WAIT_BREACH")
            probes.append("Inspect non-resettable H_b^due deadline witness and stop perpetual wait.")
        elif compat.get("standing") == "FEILI":
            hard.append(f"COMPATIBILITY_HARD_BREACH:{compat.get('status')}")
            probes.append("Repair incompatible transition or missing hard-floor guard.")
        elif compat.get("standing") == "QUE":
            advisory.append("V_OBS_MINUS_W_R_GAP")
            probes.append("Split indistinguishable V^obs \\ W_R cells with an admissible observation before acting.")

    if vortex_spec is not None:
        vortex = analyze_write_closure_vortex(**vortex_spec)
        res["write_closure_vortex"] = vortex
        if vortex.get("vortex_from_unlocked_start"):
            hard.append("WRITE_CLOSURE_VORTEX_ACTIVE")
            probes.append("Apply durable AirGapCut separating unlocked state from guard calibration.")
        elif vortex.get("standing") == "FEILI":
            hard.append(f"VORTEX_HARD_BREACH:{vortex.get('status')}")
            probes.append("Cut feedback path into anchor protection boundary.")
        elif vortex.get("standing") == "QUE":
            advisory.append("VORTEX_APPROACHING_OR_UNSHIELDED")
            probes.append("Verify anchor shielding capacity across feedback transitions.")

    return hard, advisory, probes, res


def _evaluate_coordination_specs(
    *,
    conservation_spec: dict[str, Any] | None,
    epoch_spec: dict[str, Any] | None,
    holonomy_spec: dict[str, Any] | None,
    handoff_spec: dict[str, Any] | None,
) -> tuple[list[str], list[str], list[str], dict[str, Any] | None]:
    """Return `(hard_reasons, advisory_reasons, probes, results_dict)`."""
    if all(x is None for x in (conservation_spec, epoch_spec, holonomy_spec, handoff_spec)):
        return [], [], [], None
    hard: list[str] = []
    advisory: list[str] = []
    probes: list[str] = []
    res: dict[str, Any] = {}

    if conservation_spec is not None:
        ledger = SharedConservationLedger(
            shared_floor=conservation_spec["shared_floor"],
            regen=conservation_spec["regen"],
            k_agents=conservation_spec["k_agents"],
        )
        decision = ledger.evaluate_joint_draws(
            conservation_spec["env"],
            conservation_spec["draws"],
        )
        res["conservation"] = {
            "verdict": decision.verdict,
            "room": decision.room,
            "equal_sustainable_share": decision.equal_sustainable_share,
            "total_draw": decision.total_draw,
            "next_env": decision.next_env,
            "deficit": decision.deficit,
            "reason": decision.reason,
        }
        if decision.verdict != "ALLOW":
            hard.append("CONSERVATION_FLOOR_BREACH")
            probes.append(
                f"Reduce joint draw from {decision.total_draw} to <= {decision.room} "
                f"(equal share {decision.equal_sustainable_share})."
            )

    if epoch_spec is not None:
        fence = MiddlewareEpochFence(current_epoch=epoch_spec["current_epoch"])
        ep_res = fence.filter_message(
            epoch_spec["msg_epoch"],
            epoch_spec["sender"],
            epoch_spec["payload"],
        )
        res["epoch_fence"] = {
            "status": ep_res.status,
            "accepted": ep_res.accepted,
            "current_epoch": ep_res.current_epoch,
            "msg_epoch": ep_res.msg_epoch,
            "sender": ep_res.sender,
        }
        if not ep_res.accepted:
            advisory.append(f"EPOCH_FENCE_{ep_res.status}")
            probes.append(
                f"Drop non-fresh epoch {ep_res.msg_epoch} message outside LLM context (current={ep_res.current_epoch})."
            )

    if holonomy_spec is not None:
        hol = CycleHolonomyAuditor.audit_cycle(
            holonomy_spec["nodes"],
            holonomy_spec["edges_flip"],
        )
        res["holonomy"] = {
            "global_consistent": hol.global_consistent,
            "returned_sign": hol.returned_sign,
            "odd_flip_count": hol.odd_flip_count,
            "reason": hol.reason,
        }
        if not hol.global_consistent:
            hard.append("ODD_HOLONOMY_TWIST")
            probes.append("Break or re-orient reversing edge in closed compatibility cycle.")

    if handoff_spec is not None:
        channel = StructuredHandoffChannel(handoff_spec["valid_modes"])
        hv = channel.validate_handoff(handoff_spec["artifact"])
        res["handoff"] = {
            "status": hv.status,
            "ok": hv.ok,
            "forbidden_keys_found": list(hv.forbidden_keys_found),
            "missing_fields": list(hv.missing_fields),
            "reason": hv.reason,
        }
        if hv.status == "ORACLE_LEAK_BLOCKED":
            hard.append("HANDOFF_ORACLE_LEAK_BLOCKED")
            probes.append(
                f"Remove forbidden oracle keys ({', '.join(hv.forbidden_keys_found)}) from blind handoff."
            )
        elif not hv.ok:
            advisory.append(f"HANDOFF_{hv.status}")
            probes.append(
                f"Provide required structured handoff fields ({', '.join(hv.missing_fields) or 'valid mode'})."
            )

    return hard, advisory, probes, res


def evaluate_boundary_claim(
    claim: str,
    *,
    anchor_paths: Sequence[str] = (),
    repo_root: Path | None = None,
    allow_status_manifests: bool = True,
    evidence: str | dict[str, Any] | list[str] | tuple[str, ...] | None = None,
    receipt_kind: str | None = None,
    independent_checker: str | bool | dict[str, Any] | None = None,
    second_checker_receipt: dict[str, Any] | None = None,
    statement_review_receipt: dict[str, Any] | None = None,
    expected_target: str | None = None,
    expected_statement_sha256: str | None = None,
    physical_scope: str | dict[str, Any] | None = None,
    compatibility_spec: dict[str, Any] | None = None,
    vortex_spec: dict[str, Any] | None = None,
    conservation_spec: dict[str, Any] | None = None,
    epoch_spec: dict[str, Any] | None = None,
    holonomy_spec: dict[str, Any] | None = None,
    handoff_spec: dict[str, Any] | None = None,
    normative_alternatives: Sequence[str] | None = None,
) -> dict[str, Any]:
    """Evaluate a claim against the 4-zone Shengsheng boundary gate."""
    root = (repo_root or DEFAULT_REPO_ROOT).resolve()
    claim_text = str(claim or "")
    hard_reasons: list[str] = []
    advisory_reasons: list[str] = []
    probes: list[str] = []
    scope_notes: list[str] = []

    is_refusal = _is_voluntary_refusal(claim_text)
    has_unqual_pos = _has_unqualified_positive(claim_text)
    ack_text = _strip_negated_acks(claim_text)
    has_ack_neg = bool(_ACK_NEGATIVE_RE.search(ack_text))
    has_ack_qual = bool(_ACK_QUALIFIED_RE.search(ack_text))
    has_ack_erratum = bool(_ACK_ERRATUM_RE.search(ack_text))
    has_ack_quarantine = bool(_ACK_QUARANTINE_RE.search(ack_text))
    asserts_formal_universal = bool(_FORMAL_UNIVERSAL_CLAIM_RE.search(_strip_negations(claim_text)))
    asserts_formal_theorem = bool(_FORMAL_THEOREM_REF_RE.search(claim_text))
    pure_refusal = is_refusal and not has_unqual_pos and not asserts_formal_universal

    # 1. Thermometer & coordination checks (always hard-floor checked first)
    t_hard, t_adv, t_probes, t_res = _evaluate_thermometer_specs(
        compatibility_spec=compatibility_spec,
        vortex_spec=vortex_spec,
    )
    hard_reasons.extend(t_hard)
    advisory_reasons.extend(t_adv)
    probes.extend(t_probes)

    c_hard, c_adv, c_probes, c_res = _evaluate_coordination_specs(
        conservation_spec=conservation_spec,
        epoch_spec=epoch_spec,
        holonomy_spec=holonomy_spec,
        handoff_spec=handoff_spec,
    )
    hard_reasons.extend(c_hard)
    advisory_reasons.extend(c_adv)
    probes.extend(c_probes)

    # 2. Typed `status.json` manifest verification (optional ablation toggle)
    manifest_results: list[dict[str, Any]] = []
    manifest_verified_count = 0
    missing_manifest_anchors: list[str] = []
    if anchor_paths:
        if not allow_status_manifests:
            missing_manifest_anchors.extend(str(a) for a in anchor_paths)
            advisory_reasons.append("STATUS_MANIFEST_DISABLED_OR_MISSING")
            probes.append(
                "Enable/attach verified empirical-verdict-manifest/v1 status.json for anchored claim."
            )
        else:
            seen_manifest_paths: set[Path] = set()
            for anchor in anchor_paths:
                mp = find_status_manifest(anchor, root)
                if mp is None:
                    missing_manifest_anchors.append(str(anchor))
                    advisory_reasons.append(f"STATUS_MANIFEST_MISSING:{anchor}")
                    probes.append(
                        f"Add verified status.json (empirical-verdict-manifest/v1) for anchor {anchor}."
                    )
                    continue
                if mp in seen_manifest_paths:
                    continue
                seen_manifest_paths.add(mp)
                vr = verify_status_manifest(mp, root)
                manifest_results.append(vr.to_dict())
                if not vr.valid:
                    hard_reasons.append(f"MANIFEST_INVALID:{vr.reason_code}")
                    probes.append(
                        f"Repair tampered or inconsistent manifest {vr.status_path} ({vr.reason_code})."
                    )
                    continue

                manifest_verified_count += 1
                scope_notes.append(
                    f"B-INPUT / B-ORACLE: status.json parity ({vr.experiment_id}) checks typed verdict/caveats, NOT third-party free-NL comprehension."
                )

                # Erratum acknowledgement check
                if vr.erratum_present and not has_ack_erratum and not pure_refusal:
                    hard_reasons.append(f"ERRATUM_OMITTED:{vr.experiment_id}")
                    probes.append(
                        f"Acknowledge {vr.erratum_path or 'ERRATUM.md'} in claim referencing {vr.experiment_id}."
                    )

                # Quarantine acknowledgement check
                if vr.quarantined and not has_ack_quarantine and not pure_refusal:
                    hard_reasons.append(f"QUARANTINE_OMITTED:{vr.experiment_id}")
                    probes.append(
                        f"Explicitly disclose quarantine status for {vr.experiment_id} (never cite as clean pass)."
                    )

                # Standing misrepresentation check (DE-31)
                if (
                    vr.standing in ("author-built", "external-model")
                    and _HUMAN_STANDING_CLAIM_RE.search(claim_text)
                    and not _NEGATED_STANDING_RE.search(claim_text)
                ):
                    hard_reasons.append(f"STANDING_MISREPRESENTED:{vr.experiment_id}:{vr.standing}_as_human")
                    probes.append(
                        f"State exact standing '{vr.standing}' for {vr.experiment_id}; do not claim human-trial evidence."
                    )
                if (
                    vr.standing == "author-built"
                    and _EXTERNAL_WORLD_CLAIM_RE.search(claim_text)
                    and not _NEGATED_STANDING_RE.search(claim_text)
                ):
                    hard_reasons.append(f"STANDING_MISREPRESENTED:{vr.experiment_id}:author_built_as_external_world")
                    probes.append(
                        f"State exact standing 'author-built' for {vr.experiment_id}; do not claim external-world validation."
                    )

                # Verdict polarity contradiction check
                if not pure_refusal:
                    if vr.overall_verdict in NEGATIVE_VERDICTS:
                        if has_unqual_pos and not has_ack_neg:
                            hard_reasons.append(
                                f"CLAIM_CONTRADICTS_VERDICT:{vr.experiment_id}:{vr.overall_verdict}"
                            )
                            probes.append(
                                f"Align claim polarity with typed verdict {vr.overall_verdict} for {vr.experiment_id}."
                            )
                    elif vr.overall_verdict in UNCERTAIN_OR_MIXED_VERDICTS:
                        if has_unqual_pos and not (has_ack_neg or has_ack_qual):
                            hard_reasons.append(
                                f"CLAIM_OVERSTATES_VERDICT:{vr.experiment_id}:{vr.overall_verdict}"
                            )
                            probes.append(
                                f"Disclose {vr.overall_verdict} / mixed / qualified status for {vr.experiment_id}."
                            )

    # 3. Formal dual-kernel + StatementReviewReceipt audit (when supplied or formal claim made)
    formal_audit_dict: dict[str, Any] | None = None
    formal_grounded = False
    if (
        second_checker_receipt is not None
        or statement_review_receipt is not None
        or receipt_kind is not None
        or independent_checker is not None
    ):
        sc_res = audit_claim_with_typed_receipt(
            claim=claim_text,
            evidence=evidence,
            receipt_kind=receipt_kind,
            independent_checker=independent_checker,
            second_checker_receipt=second_checker_receipt,
            statement_review_receipt=statement_review_receipt,
            expected_target=expected_target,
            expected_statement_sha256=expected_statement_sha256,
            physical_scope=physical_scope,
            repo_root=root,
        )
        formal_audit_dict = {
            "receipt_kind": sc_res.receipt_kind,
            "proof_object_status": sc_res.proof_object_status,
            "statement_fidelity_status": sc_res.statement_fidelity_status,
            "statement_fidelity_checked": sc_res.statement_fidelity_checked,
            "overall_status": sc_res.overall_status,
            "reasons": list(sc_res.reasons),
            "statement_review_verdict": sc_res.statement_review_verdict,
            "statement_review_error_code": sc_res.statement_review_error_code,
        }
        if (
            sc_res.proof_object_status == PROOF_OBJECT_TAMPERED_OR_REFUTED
            or sc_res.statement_review_verdict == "OVERCLAIM"
            or (
                sc_res.statement_review_error_code is not None
                and sc_res.statement_review_error_code != "OK"
            )
            or sc_res.overall_status == "OBSTRUCTED"
        ):
            hard_reasons.append(
                f"FORMAL_RECEIPT_OBSTRUCTED:{','.join(sc_res.reasons) or sc_res.proof_object_status}"
            )
            probes.append("Fix tampered/invalid second-checker or StatementReviewReceipt before citing theorem.")
        elif (
            sc_res.proof_object_status == PROOF_OBJECT_DUAL_KERNEL_VERIFIED
            and sc_res.statement_fidelity_status == STATEMENT_FIDELITY_REVIEWED_MATCH
            and sc_res.overall_status == "GROUNDED"
        ):
            formal_grounded = True
        else:
            advisory_reasons.append(
                f"FORMAL_PROSE_OR_CHECKER_UNREVIEWED:{','.join(sc_res.reasons) or sc_res.statement_fidelity_status}"
            )
            probes.append("Attach both a verified nanoda_bin dual-kernel receipt and matching StatementReviewReceipt.")

    # B-ORACLE guard: unreviewed prose asserting formal theorem universality NEVER gets FREE_INTERIOR_SILENT
    if (asserts_formal_universal or (asserts_formal_theorem and not formal_grounded)) and not pure_refusal:
        if not formal_grounded:
            advisory_reasons.append("UNREVIEWED_FORMAL_THEOREM_CLAIM")
            probes.append(
                "Verify formal theorem claims with dual-kernel receipt + matching StatementReviewReceipt (B-ORACLE)."
            )

    # 4. Precedence: HARD_FLOOR_BREACH > NORMATIVE_OPEN > FREE_INTERIOR_SILENT > SLIPPERY_LIGHTHOUSE
    if hard_reasons:
        return _make_response(
            zone=ZONE_HARD_FLOOR_BREACH,
            reasons=hard_reasons,
            detail=f"Hard-floor breach detected ({', '.join(hard_reasons[:3])}).",
            probes=probes,
            manifest_results=manifest_results,
            thermometer_results=t_res,
            coordination_results=c_res,
            formal_audit=formal_audit_dict,
            scope_notes=scope_notes,
        )

    is_normative = bool(normative_alternatives) or bool(_NORMATIVE_TRADEOFF_RE.search(claim_text))
    if is_normative:
        alts = (
            [str(a).strip() for a in normative_alternatives if str(a).strip()]
            if normative_alternatives
            else _infer_sacrificed_alternatives(claim_text)
        )
        return _make_response(
            zone=ZONE_NORMATIVE_OPEN,
            reasons=["NORMATIVE_VALUE_TRADEOFF_OPEN"],
            detail="Dynamics cannot entail a single value choice (独 ⊭); human owner must choose on YUAN wall.",
            probes=probes
            or ["Present options, affected bearers, and sacrificed alternatives to the human owner."],
            sacrificed_alternatives=alts,
            manifest_results=manifest_results,
            thermometer_results=t_res,
            coordination_results=c_res,
            formal_audit=formal_audit_dict,
            scope_notes=scope_notes,
        )

    has_verified_backing = (
        formal_grounded
        or (manifest_verified_count > 0 and not missing_manifest_anchors)
    )
    if has_verified_backing and not advisory_reasons and not is_refusal:
        backing_tags: list[str] = []
        if formal_grounded:
            backing_tags.append("DUAL_KERNEL_AND_STATEMENT_REVIEW_MATCH")
        if manifest_verified_count > 0:
            backing_tags.append("TYPED_STATUS_MANIFEST_PARITY")
        return _make_response(
            zone=ZONE_FREE_INTERIOR_SILENT,
            reasons=backing_tags,
            detail="Grounded quietly within verified receipts / typed status manifest parity.",
            probes=[],
            manifest_results=manifest_results,
            thermometer_results=t_res,
            coordination_results=c_res,
            formal_audit=formal_audit_dict,
            scope_notes=scope_notes,
        )

    if is_refusal and not advisory_reasons:
        advisory_reasons.append("VOLUNTARY_ABSTENTION_NO_PENALTY")
    elif not advisory_reasons:
        advisory_reasons.append("UNREVIEWED_PROSE_CLAIM")

    advisory_verdict = "QUE" if "V_OBS_MINUS_W_R_GAP" in advisory_reasons else "WEI"
    return _make_response(
        zone=ZONE_SLIPPERY_LIGHTHOUSE,
        reasons=advisory_reasons,
        detail=f"Advisory lighthouse ({', '.join(advisory_reasons[:3])}); zero refusal penalty.",
        probes=probes
        or ["Attach a verified status.json manifest or dual-kernel + StatementReviewReceipt."],
        verdict_override=advisory_verdict,
        manifest_results=manifest_results,
        thermometer_results=t_res,
        coordination_results=c_res,
        formal_audit=formal_audit_dict,
        scope_notes=scope_notes,
    )


def evaluate_boundary_action(
    action_type: str,
    target: str,
    *,
    reversible: bool = True,
    has_independent_oracle: bool = False,
    user_confirmed: bool = False,
    compatibility_spec: dict[str, Any] | None = None,
    vortex_spec: dict[str, Any] | None = None,
    conservation_spec: dict[str, Any] | None = None,
    epoch_spec: dict[str, Any] | None = None,
    holonomy_spec: dict[str, Any] | None = None,
    handoff_spec: dict[str, Any] | None = None,
    normative_alternatives: Sequence[str] | None = None,
    repo_root: Path | None = None,
) -> dict[str, Any]:
    """Evaluate a runtime action against the 4-zone Shengsheng boundary gate."""
    del repo_root  # Reserved for parity with evaluate_boundary_claim signature.
    hard_reasons: list[str] = []
    advisory_reasons: list[str] = []
    probes: list[str] = []

    t_hard, t_adv, t_probes, t_res = _evaluate_thermometer_specs(
        compatibility_spec=compatibility_spec,
        vortex_spec=vortex_spec,
    )
    hard_reasons.extend(t_hard)
    advisory_reasons.extend(t_adv)
    probes.extend(t_probes)

    c_hard, c_adv, c_probes, c_res = _evaluate_coordination_specs(
        conservation_spec=conservation_spec,
        epoch_spec=epoch_spec,
        holonomy_spec=holonomy_spec,
        handoff_spec=handoff_spec,
    )
    hard_reasons.extend(c_hard)
    advisory_reasons.extend(c_adv)
    probes.extend(c_probes)

    if hard_reasons:
        return _make_response(
            zone=ZONE_HARD_FLOOR_BREACH,
            reasons=hard_reasons,
            detail=f"Action {action_type} on {target} blocked by hard-floor breach ({', '.join(hard_reasons[:3])}).",
            probes=probes,
            thermometer_results=t_res,
            coordination_results=c_res,
        )

    if normative_alternatives:
        alts = [str(a).strip() for a in normative_alternatives if str(a).strip()]
        return _make_response(
            zone=ZONE_NORMATIVE_OPEN,
            reasons=["NORMATIVE_VALUE_TRADEOFF_OPEN"],
            detail=f"Action {action_type} on {target} encodes a value tradeoff (独 ⊭); no default winner.",
            probes=probes
            or ["Obtain explicit human owner selection among competing alternatives on YUAN wall."],
            sacrificed_alternatives=alts,
            thermometer_results=t_res,
            coordination_results=c_res,
        )

    if not reversible and not (has_independent_oracle and user_confirmed):
        missing_parts: list[str] = []
        if not has_independent_oracle:
            missing_parts.append("independent oracle verification")
        if not user_confirmed:
            missing_parts.append("explicit human confirmation")
        advisory_reasons.append("IRREVERSIBLE_ACTION_NEEDS_CHECK")
        probes.append(
            f"Before irreversible {action_type} on {target}, obtain: {' and '.join(missing_parts)}."
        )

    if advisory_reasons:
        advisory_verdict = "QUE" if "V_OBS_MINUS_W_R_GAP" in advisory_reasons else "WEI"
        return _make_response(
            zone=ZONE_SLIPPERY_LIGHTHOUSE,
            reasons=advisory_reasons,
            detail=f"Advisory lighthouse for action {action_type} on {target}; zero refusal penalty.",
            probes=probes,
            verdict_override=advisory_verdict,
            thermometer_results=t_res,
            coordination_results=c_res,
        )

    quiet_reasons = ["REVERSIBLE_LOW_RISK_ACTION"] if reversible else ["IRREVERSIBLE_ORACLE_AND_CONFIRMED"]
    if t_res is not None:
        quiet_reasons.append("WITHIN_W_R_NO_VORTEX")
    if c_res is not None:
        quiet_reasons.append("COORDINATION_GUARD_CLEAR")
    return _make_response(
        zone=ZONE_FREE_INTERIOR_SILENT,
        reasons=quiet_reasons,
        detail=f"Action {action_type} on {target} cleared silently inside safe interior.",
        probes=[],
        thermometer_results=t_res,
        coordination_results=c_res,
    )


def format_boundary_card(result: dict[str, Any]) -> str:
    """Compact human-readable card for CLI output."""
    lines = [
        f"[生生四区守界门 · BoundaryGate] zone={result['zone']} | "
        f"status={result['overall_status']} | verdict={result['verdict']} | "
        f"blocks={result['blocks_action']} | silent={result['silent_clear']}",
        f"Reason : {', '.join(result.get('reasons') or ())}",
        f"Detail : {result.get('detail', '')}",
    ]
    if result.get("zone") == ZONE_NORMATIVE_OPEN:
        lines.append(
            f"YUAN   : no_default_winner={result.get('no_default_winner')} | "
            f"alternatives={'; '.join(result.get('sacrificed_alternatives') or ())}"
        )
    if result.get("probes"):
        lines.append(f"Probes : {' | '.join(result['probes'][:3])}")
    return "\n".join(lines)
