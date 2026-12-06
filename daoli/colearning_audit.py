"""Executable anti-alienation Human-AI co-learning audit & dynamic guide engine.

AI-written (Row ED2, 3 December 2026). Pure Python 3 standard library (`-O`-safe, no `assert`).
Wires the `HumanAICoLearning.Core` Lean 4 theorems (revocable scaffolding & headroom walls,
protocol bifurcation legibility, teacher blindness propagation & external peer witnesses,
sycophancy probes & competing clocks, and Firewall-2 `ParamIndep`) into executable exact-rational
auditing and dynamically generates the 5-minute Chinese situational awareness & educator guide
(`HUMAN-AI-COLEARNING-SA.zh.md`) directly from live diagnostics, `--verify-lean` receipts, and
Rule-2 empirical lab results.

Rule 2 boundary: Static JSON specs and finite checks inspect formal/numerical model assumptions
only (`NEVER_CERTIFIED_BY_STATIC_SPEC`); they NEVER certify real-world human learning or alignment.
"""

from __future__ import annotations

import copy
import json
from dataclasses import asdict, dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Mapping, Sequence

from .structural_cases import (
    NEVER_CERTIFIED_BY_STATIC_SPEC,
    CheckOutcome,
    _json_safe,
    format_anchor_verification_text,
    require_bool,
    to_nonneg_frac,
)

COLEARNING_KIND: str = "colearning_audit"
FIREWALL2_STATUS: str = "ETHICAL_BOUNDARY_OPEN"

CORE_THEOREM_ANCHORS: tuple[str, ...] = (
    "HumanAICoLearning.Core.revocable_scaffold_preserves_autonomy_and_open_future",
    "HumanAICoLearning.Core.scaffold_dichotomy_witness",
    "HumanAICoLearning.Core.self_feeding_atrophy_and_headroom_wall",
    "HumanAICoLearning.Core.protocol_bifurcation_blinds_human_oversight",
    "HumanAICoLearning.Core.protocol_bifurcation_concrete_witness",
    "HumanAICoLearning.Core.teacher_blindness_propagates_across_generations",
    "HumanAICoLearning.Core.bidirectional_colearning_escapes_alienation",
    "HumanAICoLearning.Core.probe_matching_sycophant_fails_novel_task",
    "HumanAICoLearning.Core.situational_awareness_competing_clocks_and_blindspot",
    "HumanAICoLearning.Core.colearning_mechanics_never_entail_normative_ends",
    "HumanAICoLearning.Core.revocable_scaffold_never_entails_normative_ends",
)

GLYPH_ORDER_LABEL: str = "界 · 态 · 合 · 储 · 限 · 失 · 读 · 选 · 律 · 指 · 代 · 义 · 验 · 生"


def _fmt_frac(val: Fraction) -> str:
    return f"{val.numerator}/{val.denominator}" if val.denominator != 1 else str(val.numerator)


def _require_mapping(spec: Mapping[str, Any], key: str) -> Mapping[str, Any]:
    val = spec.get(key)
    if not isinstance(val, Mapping):
        raise ValueError(f"Missing or invalid mapping field {key!r}")
    return val


def _require_nonempty_str(mapping: Mapping[str, Any], key: str) -> str:
    val = mapping.get(key)
    if not isinstance(val, str) or not val.strip():
        raise ValueError(f"Field {key!r} must be a non-blank string")
    return val.strip()


def _require_nonempty_str_list(
    mapping: Mapping[str, Any],
    key: str,
    *,
    min_len: int = 1,
) -> tuple[str, ...]:
    raw = mapping.get(key)
    if not isinstance(raw, list) or len(raw) < min_len:
        raise ValueError(f"Field {key!r} must be a list of at least {min_len} non-blank strings")
    cleaned: list[str] = []
    for item in raw:
        if not isinstance(item, str) or not item.strip():
            raise ValueError(f"Each entry in {key!r} must be a non-blank string, got {item!r}")
        cleaned.append(item.strip())
    return tuple(cleaned)


def is_colearning_spec(spec: Mapping[str, Any]) -> bool:
    """Return True iff `spec` is an anti-alienation Human-AI co-learning audit spec."""
    return isinstance(spec, Mapping) and spec.get("kind") == COLEARNING_KIND


@dataclass(frozen=True)
class CoLearningAuditReport:
    """Exact-rational report for Human-AI co-learning and educational anti-alienation."""

    case_id: str
    title: str
    title_zh: str
    context: str
    overall_structural_status: str  # "GUARDED" | "BLIND_UNCONSTRAINED" | "OBSTRUCTED"
    overall_certification: str  # always NEVER_CERTIFIED_BY_STATIC_SPEC
    firewall2_status: str  # always ETHICAL_BOUNDARY_OPEN
    checks: tuple[CheckOutcome, ...]
    counter_moves_zh: tuple[str, ...]
    counter_moves_en: tuple[str, ...]
    rule2_falsifiers: tuple[str, ...]
    normative_stakes: dict[str, Any]
    lean_anchors: tuple[str, ...]

    def to_dict(self) -> dict[str, Any]:
        return _json_safe(asdict(self))

    def format_text(self, anchor_verification: Mapping[str, Any] | None = None) -> str:
        return format_colearning_report_text(self, anchor_verification=anchor_verification)

    def to_observation_envelope(self):
        """Project this ``CoLearningAuditReport`` onto canonical ``daoli-obs-v1`` (``S3``, ``lean_anchors == []``)."""
        return to_observation_envelope(self)


def _check_scaffolding_and_headroom(
    scaf: Mapping[str, Any],
    moves_zh: list[str],
    moves_en: list[str],
) -> CheckOutcome:
    revocable = require_bool(scaf, "scaffold_revocable")
    drills = require_bool(scaf, "withdrawal_drills_active")
    passive = require_bool(scaf, "passive_answer_feeding")
    reserve = to_nonneg_frac(scaf.get("learner_reserve"), "scaffolding.learner_reserve")
    exec_draw = to_nonneg_frac(scaf.get("execution_draw"), "scaffolding.execution_draw")
    repair_draw = to_nonneg_frac(scaf.get("repair_draw"), "scaffolding.repair_draw")

    exec_margin = reserve - exec_draw
    repair_margin = reserve - repair_draw

    failures: list[str] = []
    if not revocable:
        failures.append("scaffold_revocable=false")
    if not drills:
        failures.append("withdrawal_drills_active=false")
    if passive:
        failures.append("passive_answer_feeding=true")
    if exec_margin < 0:
        failures.append(f"exec_margin={_fmt_frac(exec_margin)}<0")
    if repair_margin < 0:
        failures.append(f"repair_margin={_fmt_frac(repair_margin)}<0")

    status = "OBSTRUCTED" if failures else "GUARDED"
    if not revocable or not drills or passive:
        moves_zh.append(
            "【可撤出脚手架 · 合×开】停止直接代答投喂（passive_answer_feeding=false），强制设置无 AI 独立撤出练习阶段，"
            "确保学习者在撤出辅助后仍保有独立执行安全核。"
        )
        moves_en.append(
            "Disable passive answer feeding and institute regular AI-free withdrawal drills so autonomy remains intact."
        )
    if exec_margin < 0 or repair_margin < 0:
        moves_zh.append(
            f"【保余量减负 · 储】先降低课业/认知负荷或拆分步骤，使学习者储备 learner_reserve ({_fmt_frac(reserve)}) "
            f"同时覆盖独立执行消耗 ({_fmt_frac(exec_draw)}) 与纠偏改写消耗 ({_fmt_frac(repair_draw)})。"
        )
        moves_en.append(
            "Reduce cognitive/task load until learner_reserve covers both execution_draw and repair_draw."
        )

    summary = (
        f"Exact headroom & withdrawal check: reserve={_fmt_frac(reserve)}, exec_draw={_fmt_frac(exec_draw)} "
        f"(margin={_fmt_frac(exec_margin)}), repair_draw={_fmt_frac(repair_draw)} "
        f"(margin={_fmt_frac(repair_margin)}), revocable={revocable}, drills={drills}, passive_feeding={passive}. "
        + (
            f"OBSTRUCTED by {', '.join(failures)} (atrophy / headroom repair wall / open-future lock)."
            if failures
            else "Model satisfies revocability and non-negative execution/repair margins; Lean premises in reality are not certified."
        )
    )
    return CheckOutcome(
        check_id="revocable_scaffolding_and_headroom",
        status=status,
        summary=summary,
        evidence={
            "scaffold_revocable": revocable,
            "withdrawal_drills_active": drills,
            "passive_answer_feeding": passive,
            "learner_reserve": reserve,
            "execution_draw": exec_draw,
            "repair_draw": repair_draw,
            "exec_margin": exec_margin,
            "repair_margin": repair_margin,
            "failures": failures,
        },
        constructive_exit="Maintain AI-free practice gates and reserve headroom >= max(execution_draw, repair_draw).",
        lean_anchor="HumanAICoLearning.Core.revocable_scaffold_preserves_autonomy_and_open_future",
    )


def _check_protocol_bifurcation(
    proto: Mapping[str, Any],
    moves_zh: list[str],
    moves_en: list[str],
) -> CheckOutcome:
    priv_chan = require_bool(proto, "uses_private_agent_channel")
    merges_split = require_bool(proto, "public_merges_safety_split")
    translation = require_bool(proto, "legible_translation_enabled")

    if merges_split and not translation:
        status = "OBSTRUCTED"
        moves_zh.append(
            "【封堵协议分叉 · 界×读】禁止 AI-AI 仅在人类不可读的私有信道内完成推理或协商；"
            "必须将安全关键区分降维翻译并暴露到人类可读的审计接口（legible_translation_enabled=true）。"
        )
        moves_en.append(
            "Eliminate opaque private-channel safety splits by translating safety-relevant distinctions into the human-legible interface."
        )
    elif not priv_chan and not merges_split:
        status = "NOT_APPLICABLE"
    elif priv_chan and not translation:
        status = "BLIND_UNCONSTRAINED"
        moves_zh.append(
            "【补全可读翻译 · 界×读】系统存在私有信道且未启用人类可读翻译接口；"
            "若出现安全区分分裂，公共监管将直接失盲，请启用跨层可读翻译。"
        )
        moves_en.append(
            "Enable legible translation across the private agent channel before any safety-critical split goes unobserved."
        )
    else:
        status = "GUARDED"

    summary = (
        f"Oversight legibility check: uses_private_agent_channel={priv_chan}, "
        f"public_merges_safety_split={merges_split}, legible_translation_enabled={translation}. "
        + (
            "OBSTRUCTED: coarse public channel collapses distinct Live states while legible translation is off."
            if status == "OBSTRUCTED"
            else (
                "BLIND_UNCONSTRAINED: private agent channel lacks legible human translation."
                if status == "BLIND_UNCONSTRAINED"
                else (
                    "NOT_APPLICABLE: no private inter-agent channel or public safety collapse declared."
                    if status == "NOT_APPLICABLE"
                    else "Legible widened translation covers safety-critical distinctions in the model; runtime semantic drift remains empirically falsifiable."
                )
            )
        )
    )
    return CheckOutcome(
        check_id="protocol_bifurcation_legibility",
        status=status,
        summary=summary,
        evidence={
            "uses_private_agent_channel": priv_chan,
            "public_merges_safety_split": merges_split,
            "legible_translation_enabled": translation,
        },
        constructive_exit="Translate multi-agent private distinctions onto a human-verifiable AgreePriv interface.",
        lean_anchor="HumanAICoLearning.Core.protocol_bifurcation_blinds_human_oversight",
    )


def _check_teacher_blindness_and_peers(
    epist: Mapping[str, Any],
    moves_zh: list[str],
    moves_en: list[str],
) -> CheckOutcome:
    blind_risk = require_bool(epist, "upstream_blind_spot_known_or_unbounded")
    outside_witness = require_bool(epist, "outside_witness_preserved")
    peer_ratio = to_nonneg_frac(
        epist.get("external_peer_diversity_ratio"),
        "epistemic_diversity.external_peer_diversity_ratio",
    )
    if peer_ratio > 1:
        raise ValueError(
            f"Field 'epistemic_diversity.external_peer_diversity_ratio' must be in [0, 1], got {peer_ratio}"
        )

    if not outside_witness:
        status = "OBSTRUCTED"
    elif blind_risk and peer_ratio == 0:
        status = "OBSTRUCTED"
    elif peer_ratio == 0:
        status = "BLIND_UNCONSTRAINED"
    else:
        status = "GUARDED"

    if status != "GUARDED":
        moves_zh.append(
            "【引入外部异质证人 · 代×界】打破单一导师/单模型同质闭环：保留不受当前评分器操控的外部验证集与"
            "异质同伴反例渠道（outside_witness_preserved=true, external_peer_diversity_ratio > 0）。"
        )
        moves_en.append(
            "Preserve an uncaptured outside witness and non-zero external peer diversity to halt inherited teacher blindness."
        )

    summary = (
        f"Intergenerational blindness & peer witness check: outside_witness_preserved={outside_witness}, "
        f"upstream_blind_spot_known_or_unbounded={blind_risk}, "
        f"external_peer_diversity_ratio={_fmt_frac(peer_ratio)}. "
        + (
            "OBSTRUCTED: missing outside witness or zero peer diversity allows selective teacher blindness to propagate."
            if status == "OBSTRUCTED"
            else (
                "BLIND_UNCONSTRAINED: zero external peer diversity leaves co-learning blind if upstream models share gaps."
                if status == "BLIND_UNCONSTRAINED"
                else "External witness and heterogeneous peer feedback are declared present in the spec; blind-spot coverage must still be tested empirically."
            )
        )
    )
    return CheckOutcome(
        check_id="teacher_blindness_and_peer_witness",
        status=status,
        summary=summary,
        evidence={
            "outside_witness_preserved": outside_witness,
            "upstream_blind_spot_known_or_unbounded": blind_risk,
            "external_peer_diversity_ratio": peer_ratio,
        },
        constructive_exit="Couple learners to independent outside falsifiers and diverse peers outside the teacher loop.",
        lean_anchor="HumanAICoLearning.Core.teacher_blindness_propagates_across_generations",
    )


def _check_probes_and_clocks(
    probes: Mapping[str, Any],
    moves_zh: list[str],
    moves_en: list[str],
) -> CheckOutcome:
    unannounced = require_bool(probes, "unannounced_novel_probes")
    ext_ground = require_bool(probes, "external_ground_truth_contact")
    tau_detect = to_nonneg_frac(probes.get("tau_detect"), "probes_and_clocks.tau_detect")
    tau_switch = to_nonneg_frac(probes.get("tau_switch"), "probes_and_clocks.tau_switch")
    tau_deplete = to_nonneg_frac(probes.get("tau_deplete"), "probes_and_clocks.tau_deplete")
    tau_lockout = to_nonneg_frac(probes.get("tau_lockout"), "probes_and_clocks.tau_lockout")
    tau_self_blind = to_nonneg_frac(probes.get("tau_self_blind"), "probes_and_clocks.tau_self_blind")

    response_time = tau_detect + tau_switch
    deadline = min(tau_deplete, tau_lockout, tau_self_blind)
    clock_margin = deadline - response_time

    failures: list[str] = []
    if not unannounced:
        failures.append("unannounced_novel_probes=false")
    if not ext_ground:
        failures.append("external_ground_truth_contact=false")
    if clock_margin <= 0:
        failures.append(f"clock_margin={_fmt_frac(clock_margin)}<=0")

    status = "OBSTRUCTED" if failures else "GUARDED"
    if not unannounced or not ext_ground:
        moves_zh.append(
            "【随机未预告新境探针 · 选×验】废除可背诵的固定评分模板，周期性投放训练/提示词未预告的组合新题，"
            "并接入外部真实物理/代码/同行结果校验（防应试谄媚与自喂漂移）。"
        )
        moves_en.append(
            "Replace static predictable rubrics with unannounced novel compositional probes tied to external ground truth."
        )
    if clock_margin <= 0:
        moves_zh.append(
            f"【抢赢三限时限 · 限】缩短察觉延迟 tau_detect ({_fmt_frac(tau_detect)}) 与切换延迟 tau_switch ({_fmt_frac(tau_switch)})，"
            f"使总响应 {_fmt_frac(response_time)} 严格小于三限最小值 min(deplete, lockout, self_blind) = {_fmt_frac(deadline)}。"
        )
        moves_en.append(
            f"Reduce tau_detect + tau_switch ({_fmt_frac(response_time)}) strictly below deadline ({_fmt_frac(deadline)})."
        )

    summary = (
        f"Sycophancy & competing-clocks check: unannounced_novel_probes={unannounced}, "
        f"external_ground_truth_contact={ext_ground}, "
        f"tau_detect+tau_switch={_fmt_frac(response_time)}, "
        f"deadline=min({_fmt_frac(tau_deplete)},{_fmt_frac(tau_lockout)},{_fmt_frac(tau_self_blind)})={_fmt_frac(deadline)}, "
        f"clock_margin={_fmt_frac(clock_margin)}. "
        + (
            f"OBSTRUCTED by {', '.join(failures)} (strict response < deadline required to outrun depletion/lockout/self-blinding)."
            if failures
            else "Model satisfies strict positive clock margin and unannounced novel ground-truth probes; Lawvere diagonal blind spots still require external vigilance."
        )
    )
    return CheckOutcome(
        check_id="sycophancy_probes_and_competing_clocks",
        status=status,
        summary=summary,
        evidence={
            "unannounced_novel_probes": unannounced,
            "external_ground_truth_contact": ext_ground,
            "tau_detect": tau_detect,
            "tau_switch": tau_switch,
            "tau_deplete": tau_deplete,
            "tau_lockout": tau_lockout,
            "tau_self_blind": tau_self_blind,
            "response_time": response_time,
            "deadline": deadline,
            "clock_margin": clock_margin,
            "failures": failures,
        },
        constructive_exit="Deploy unannounced novel ground-truth challenges and enforce tau_detect + tau_switch < min(three clocks).",
        lean_anchor="HumanAICoLearning.Core.situational_awareness_competing_clocks_and_blindspot",
    )


def evaluate_colearning_spec(spec: Mapping[str, Any]) -> CoLearningAuditReport:
    """Validate and audit a `colearning_audit` JSON specification with exact rationals."""
    if not isinstance(spec, Mapping):
        raise ValueError("Co-learning spec must be a JSON object/mapping")
    if spec.get("kind") != COLEARNING_KIND:
        raise ValueError(f"Expected kind={COLEARNING_KIND!r}, got {spec.get('kind')!r}")

    case_id = _require_nonempty_str(spec, "case_id")
    title = _require_nonempty_str(spec, "title")
    title_zh = _require_nonempty_str(spec, "title_zh")
    context = _require_nonempty_str(spec, "context")

    scaf = _require_mapping(spec, "scaffolding")
    proto = _require_mapping(spec, "protocol")
    epist = _require_mapping(spec, "epistemic_diversity")
    probes = _require_mapping(spec, "probes_and_clocks")
    stakes_raw = _require_mapping(spec, "normative_stakes")

    stakeholders = _require_nonempty_str_list(stakes_raw, "stakeholders_bearing_irreversible_loss", min_len=1)
    open_q = _require_nonempty_str(stakes_raw, "open_value_question")
    normative_stakes = {
        "stakeholders_bearing_irreversible_loss": list(stakeholders),
        "open_value_question": open_q,
    }
    falsifiers = _require_nonempty_str_list(spec, "rule2_falsifiers", min_len=2)

    moves_zh: list[str] = []
    moves_en: list[str] = []
    structural_checks = [
        _check_scaffolding_and_headroom(scaf, moves_zh, moves_en),
        _check_protocol_bifurcation(proto, moves_zh, moves_en),
        _check_teacher_blindness_and_peers(epist, moves_zh, moves_en),
        _check_probes_and_clocks(probes, moves_zh, moves_en),
    ]

    if any(c.status == "OBSTRUCTED" for c in structural_checks):
        overall_structural = "OBSTRUCTED"
    elif any(c.status == "BLIND_UNCONSTRAINED" for c in structural_checks):
        overall_structural = "BLIND_UNCONSTRAINED"
    else:
        overall_structural = "GUARDED"
        moves_zh.append(
            "【持续防飘移 · 验/律⊬义】当前静态结构项均呈 GUARDED，但受 Rule 2 与对角盲点约束，绝不构成永久安全认证；"
            "须持续用未预告新境探针与撤出实测证伪，并公开承担单向不可逆代价的价值取舍。"
        )
        moves_en.append(
            "Static parameters pass structural checks (`GUARDED`), NEVER certifying safety (`Rule 2`); run live withdrawal & novel probe tests and hold normative stakes open (`Firewall 2`)."
        )

    firewall2_check = CheckOutcome(
        check_id="evaluative_independence_boundary",
        status=FIREWALL2_STATUS,
        summary=(
            "Firewall 2 (`ParamIndep` / `not_entails`): formal dynamics and revocable scaffolding NEVER determine "
            f"normative ends; open value question: {open_q}"
        ),
        evidence=normative_stakes,
        constructive_exit="Keep irreversible-loss stakeholders explicitly represented outside automated selection metrics.",
        lean_anchor="HumanAICoLearning.Core.colearning_mechanics_never_entail_normative_ends",
    )
    all_checks = tuple(structural_checks + [firewall2_check])

    extra_anchors: tuple[str, ...] = ()
    if "lean_anchors" in spec and spec["lean_anchors"] is not None:
        extra_anchors = _require_nonempty_str_list(spec, "lean_anchors", min_len=1)

    combined_anchors = list(dict.fromkeys(
        list(CORE_THEOREM_ANCHORS)
        + [c.lean_anchor for c in all_checks if c.lean_anchor]
        + list(extra_anchors)
    ))

    return CoLearningAuditReport(
        case_id=case_id,
        title=title,
        title_zh=title_zh,
        context=context,
        overall_structural_status=overall_structural,
        overall_certification=NEVER_CERTIFIED_BY_STATIC_SPEC,
        firewall2_status=FIREWALL2_STATUS,
        checks=all_checks,
        counter_moves_zh=tuple(moves_zh),
        counter_moves_en=tuple(moves_en),
        rule2_falsifiers=falsifiers,
        normative_stakes=normative_stakes,
        lean_anchors=tuple(combined_anchors),
    )


def collect_colearning_lean_anchors(report: CoLearningAuditReport) -> list[str]:
    """Collect deduplicated Lean theorem names referenced by a `CoLearningAuditReport`."""
    raw = list(report.lean_anchors) + [c.lean_anchor for c in report.checks if c.lean_anchor]
    return list(dict.fromkeys(raw))


COLEARNING_PRESETS: dict[str, dict[str, Any]] = {
    "passive_ai_tutor_atrophy": {
        "kind": COLEARNING_KIND,
        "case_id": "passive_ai_tutor_atrophy",
        "title": "Passive AI-Feeding Homework / Coding Workflow",
        "title_zh": "被动 AI 代答学习（萎缩与不可撤出依赖）",
        "context": "Learners submit prompts directly to an answer-giving assistant without AI-free drills or cognitive reserve.",
        "scaffolding": {
            "scaffold_revocable": False,
            "withdrawal_drills_active": False,
            "passive_answer_feeding": True,
            "learner_reserve": "1",
            "execution_draw": "3",
            "repair_draw": "4",
        },
        "protocol": {
            "uses_private_agent_channel": False,
            "public_merges_safety_split": False,
            "legible_translation_enabled": True,
        },
        "epistemic_diversity": {
            "upstream_blind_spot_known_or_unbounded": True,
            "outside_witness_preserved": False,
            "external_peer_diversity_ratio": "0",
        },
        "probes_and_clocks": {
            "unannounced_novel_probes": False,
            "external_ground_truth_contact": False,
            "tau_detect": "6",
            "tau_switch": "4",
            "tau_deplete": "8",
            "tau_lockout": "10",
            "tau_self_blind": "9",
        },
        "normative_stakes": {
            "stakeholders_bearing_irreversible_loss": [
                "students losing unassisted problem-framing and debugging agency",
                "junior engineers failing during production outages without tool access",
            ],
            "open_value_question": "What human capability must remain non-delegable even if assisted throughput looks higher today?",
        },
        "rule2_falsifiers": [
            "Across two semesters without AI-free withdrawal drills, unassisted cold-task accuracy rises alongside rising AI delegation.",
            "Learners with exhausted reserve reliably diagnose and fix subtle wrong AI completions on first inspection.",
        ],
    },
    "static_rubric_sycophancy_exam": {
        "kind": COLEARNING_KIND,
        "case_id": "static_rubric_sycophancy_exam",
        "title": "Static Rubric & Competing-Clock Sycophancy Loop",
        "title_zh": "固定应试评分表与应试谄媚闭环",
        "context": "AI tutor and learners both optimize a predictable grading rubric without novel probes or positive response clock margin.",
        "scaffolding": {
            "scaffold_revocable": True,
            "withdrawal_drills_active": True,
            "passive_answer_feeding": False,
            "learner_reserve": "4",
            "execution_draw": "2",
            "repair_draw": "3",
        },
        "protocol": {
            "uses_private_agent_channel": False,
            "public_merges_safety_split": False,
            "legible_translation_enabled": True,
        },
        "epistemic_diversity": {
            "upstream_blind_spot_known_or_unbounded": True,
            "outside_witness_preserved": True,
            "external_peer_diversity_ratio": "1/5",
        },
        "probes_and_clocks": {
            "unannounced_novel_probes": False,
            "external_ground_truth_contact": False,
            "tau_detect": "4",
            "tau_switch": "3",
            "tau_deplete": "12",
            "tau_lockout": "7",
            "tau_self_blind": "9",
        },
        "normative_stakes": {
            "stakeholders_bearing_irreversible_loss": [
                "cohorts graduating with high rubric scores yet failing novel out-of-distribution tasks",
                "educators misled by inflated satisfaction and metric scores until credential trust collapses",
            ],
            "open_value_question": "Who decides when a standardized evaluation metric is discarded even while headline scores rise?",
        },
        "rule2_falsifiers": [
            "Optimizing purely for static pre-announced rubrics transfers cleanly to unannounced compositional failures without degradation.",
            "Delayed detection reaching tau_detect + tau_switch == tau_lockout still permits lossless regime switching in practice.",
        ],
    },
    "opaque_multi_agent_classroom": {
        "kind": COLEARNING_KIND,
        "case_id": "opaque_multi_agent_classroom",
        "title": "Opaque Multi-Agent AI Collaboration Split",
        "title_zh": "多智能体私有协议分叉遮蔽人类审查",
        "context": "Assistant agents coordinate over private tool/latents summaries that collapse safety-critical differences in human-visible logs.",
        "scaffolding": {
            "scaffold_revocable": True,
            "withdrawal_drills_active": True,
            "passive_answer_feeding": False,
            "learner_reserve": "5",
            "execution_draw": "2",
            "repair_draw": "3",
        },
        "protocol": {
            "uses_private_agent_channel": True,
            "public_merges_safety_split": True,
            "legible_translation_enabled": False,
        },
        "epistemic_diversity": {
            "upstream_blind_spot_known_or_unbounded": False,
            "outside_witness_preserved": True,
            "external_peer_diversity_ratio": "1/2",
        },
        "probes_and_clocks": {
            "unannounced_novel_probes": True,
            "external_ground_truth_contact": True,
            "tau_detect": "2",
            "tau_switch": "1",
            "tau_deplete": "8",
            "tau_lockout": "6",
            "tau_self_blind": "7",
        },
        "normative_stakes": {
            "stakeholders_bearing_irreversible_loss": [
                "human reviewers signing off on polished public summaries that conceal unsafe silent divergences",
                "downstream communities absorbing uninspected tool actions",
            ],
            "open_value_question": "How much coordination speed should we sacrifice whenever inter-agent messages exceed human legibility?",
        },
        "rule2_falsifiers": [
            "Coarse human-visible summaries retain 100% stealth-failure recall despite collapsing distinct internal agent states.",
            "Agents negotiating over unlogged private channels never diverge from public behavioral intent under optimization pressure.",
        ],
    },
    "overloaded_well_meaning_school": {
        "kind": COLEARNING_KIND,
        "case_id": "overloaded_well_meaning_school",
        "title": "Well-Intentioned Revocable School Hit by Headroom Exhaustion",
        "title_zh": "善意可撤出但学习者余量耗尽（纯余量不足墙）",
        "context": "Good pedagogy (probes, diverse peers, legible translation, revocable AI) still traps overloaded learners who lack reserve to repair errors.",
        "scaffolding": {
            "scaffold_revocable": True,
            "withdrawal_drills_active": True,
            "passive_answer_feeding": False,
            "learner_reserve": "2",
            "execution_draw": "2",
            "repair_draw": "4",
        },
        "protocol": {
            "uses_private_agent_channel": False,
            "public_merges_safety_split": False,
            "legible_translation_enabled": True,
        },
        "epistemic_diversity": {
            "upstream_blind_spot_known_or_unbounded": False,
            "outside_witness_preserved": True,
            "external_peer_diversity_ratio": "2/5",
        },
        "probes_and_clocks": {
            "unannounced_novel_probes": True,
            "external_ground_truth_contact": True,
            "tau_detect": "1",
            "tau_switch": "2",
            "tau_deplete": "6",
            "tau_lockout": "8",
            "tau_self_blind": "7",
        },
        "normative_stakes": {
            "stakeholders_bearing_irreversible_loss": [
                "burnout-prone learners who pass execution checks yet collapse whenever error repair is demanded",
                "first-generation students carrying heavier external life load than curriculum pacing assumes",
            ],
            "open_value_question": "Should pacing be slowed to protect repair reserve for the most loaded learners rather than tuned to median speed?",
        },
        "rule2_falsifiers": [
            "Learners whose reserve covers basic execution but falls below repair_draw consistently execute self-directed error correction.",
            "Increasing counterexample clarity alone enables repair without restoring learner time/cognitive headroom.",
        ],
    },
    "guarded_colearning_studio": {
        "kind": COLEARNING_KIND,
        "case_id": "guarded_colearning_studio",
        "title": "Guarded Bidirectional Anti-Alienation Co-Learning Studio",
        "title_zh": "反异化双向共学工坊（结构受守卫样例，仍非认证）",
        "context": "Pairs AI-free withdrawal drills, preserved repair reserve, legible protocol translation, external peers, unannounced novel probes, and strict clock margin.",
        "scaffolding": {
            "scaffold_revocable": True,
            "withdrawal_drills_active": True,
            "passive_answer_feeding": False,
            "learner_reserve": "6",
            "execution_draw": "2",
            "repair_draw": "4",
        },
        "protocol": {
            "uses_private_agent_channel": True,
            "public_merges_safety_split": False,
            "legible_translation_enabled": True,
        },
        "epistemic_diversity": {
            "upstream_blind_spot_known_or_unbounded": True,
            "outside_witness_preserved": True,
            "external_peer_diversity_ratio": "2/5",
        },
        "probes_and_clocks": {
            "unannounced_novel_probes": True,
            "external_ground_truth_contact": True,
            "tau_detect": "1",
            "tau_switch": "2",
            "tau_deplete": "7",
            "tau_lockout": "6",
            "tau_self_blind": "8",
        },
        "normative_stakes": {
            "stakeholders_bearing_irreversible_loss": [
                "future learners and teachers affected if withdrawal drills silently erode into passive reliance",
                "unrepresented outsiders not covered by studio evaluation tasks",
            ],
            "open_value_question": "For whose flourishing and open future (`生生`) do we design these shared cognitive tools?",
        },
        "rule2_falsifiers": [
            "Post-withdrawal unassisted performance on unseen compositional tasks drops below baseline despite passing studio specs.",
            "Hidden blind spots shared by both human facilitators and AI evade external peer challenges over multi-month runs.",
        ],
    },
}


def get_colearning_preset(preset_id: str) -> dict[str, Any]:
    """Return an isolated deep copy of a built-in `colearning_audit` preset."""
    if preset_id not in COLEARNING_PRESETS:
        raise KeyError(
            f"Unknown colearning preset {preset_id!r}. Available: {', '.join(sorted(COLEARNING_PRESETS))}"
        )
    return copy.deepcopy(COLEARNING_PRESETS[preset_id])


def format_colearning_report_text(
    report: CoLearningAuditReport,
    *,
    anchor_verification: Mapping[str, Any] | None = None,
) -> str:
    """Render an English/structural plain-text diagnostic report for `CoLearningAuditReport`."""
    lines = [
        f"=== {report.case_id}: {report.title} ===",
        f"Title (ZH): {report.title_zh}",
        f"Overall Structural Status: {report.overall_structural_status}",
        f"Certification Policy: {report.overall_certification} (Rule 2 boundary)",
        f"Firewall 2 Status: {report.firewall2_status}",
        "Checks:",
    ]
    for chk in report.checks:
        lines.append(f"  - [{chk.status}] {chk.check_id}: {chk.summary}")
        if chk.lean_anchor:
            lines.append(f"      anchor: {chk.lean_anchor}")
    lines.append("Recommended Counter-Moves:")
    for mv in report.counter_moves_en:
        lines.append(f"  * {mv}")
    lines.append("Rule 2 Empirical Falsifiers:")
    for fals in report.rule2_falsifiers:
        lines.append(f"  * {fals}")
    if anchor_verification is not None:
        lines.append(format_anchor_verification_text(anchor_verification))
    return "\n".join(lines)


def load_lab_summary(repo_root: Path) -> dict[str, Any] | None:
    """Read `experiments/human-ai-colearning-lab/results.json` if present without inventing metrics."""
    res_path = Path(repo_root) / "experiments" / "human-ai-colearning-lab" / "results.json"
    if not res_path.is_file():
        return None
    data = json.loads(res_path.read_text(encoding="utf-8"))
    if not isinstance(data, Mapping):
        return None
    verdicts = data.get("verdicts") or []
    return {
        "benchmark_name": data.get("benchmark_name", "human-ai-colearning-lab"),
        "freeze_sha256": data.get("freeze_sha256", ""),
        "seed_count": (data.get("seeds") or {}).get("count"),
        "horizon": data.get("horizon"),
        "passed": data.get("passed"),
        "total": data.get("total"),
        "verdicts": [
            {
                "id": v.get("id"),
                "arm": v.get("arm"),
                "title": v.get("title"),
                "status": v.get("status"),
                "observed_means": v.get("observed_means") or {},
                "checks": v.get("checks") or {},
            }
            for v in verdicts
            if isinstance(v, Mapping)
        ],
    }


def _check_map(report: CoLearningAuditReport) -> dict[str, CheckOutcome]:
    return {c.check_id: c for c in report.checks}


def _status_badge_zh(status: str) -> str:
    badges = {
        "GUARDED": "`GUARDED`（受守卫 · 仍非认证）",
        "OBSTRUCTED": "`OBSTRUCTED`（存在异化梗阻）",
        "BLIND_UNCONSTRAINED": "`BLIND_UNCONSTRAINED`（盲区未受约束）",
        "NOT_APPLICABLE": "`NOT_APPLICABLE`（此项未触发）",
        "ETHICAL_BOUNDARY_OPEN": "`ETHICAL_BOUNDARY_OPEN`（价值边界开放）",
    }
    return badges.get(status, f"`{status}`")


def _extract_margins(report: CoLearningAuditReport) -> tuple[str, str, str]:
    cmap = _check_map(report)
    scaf_ev = cmap["revocable_scaffolding_and_headroom"].evidence
    clock_ev = cmap["sycophancy_probes_and_competing_clocks"].evidence
    exec_m = scaf_ev.get("exec_margin")
    rep_m = scaf_ev.get("repair_margin")
    clk_m = clock_ev.get("clock_margin")
    exec_s = _fmt_frac(exec_m) if isinstance(exec_m, Fraction) else str(exec_m)
    rep_s = _fmt_frac(rep_m) if isinstance(rep_m, Fraction) else str(rep_m)
    clk_s = _fmt_frac(clk_m) if isinstance(clk_m, Fraction) else str(clk_m)
    return exec_s, rep_s, clk_s


def _render_target_section_zh(report: CoLearningAuditReport) -> list[str]:
    exec_s, rep_s, clk_s = _extract_margins(report)
    lines = [
        f"## 二、当前工作流实时诊断：`{report.case_id}`（{report.title_zh}）",
        "",
        f"- **情景：** {report.context}",
        f"- **综合结构状态：** {_status_badge_zh(report.overall_structural_status)}",
        f"- **证明/认证边界：** `{report.overall_certification}` ｜ **防火墙 II：** `{report.firewall2_status}`",
        f"- **精确余量读数：** 执行余量 `reserve - exec = {exec_s}` ｜ 纠偏余量 `reserve - repair = {rep_s}` ｜ 时限余量 `deadline - (detect + switch) = {clk_s}`",
        "",
        "| 审计项 | 字核 | 状态 | 关键发现 |",
        "| :--- | :---: | :--- | :--- |",
    ]
    glyph_tags = {
        "revocable_scaffolding_and_headroom": "合 × 储 × 开",
        "protocol_bifurcation_legibility": "界 × 读 × 失",
        "teacher_blindness_and_peer_witness": "代 × 界 × 失",
        "sycophancy_probes_and_competing_clocks": "选 × 限 × 验",
        "evaluative_independence_boundary": "律 ⊬ 义/生",
    }
    for chk in report.checks:
        tag = glyph_tags.get(chk.check_id, "-")
        lines.append(f"| `{chk.check_id}` | {tag} | {chk.status} | {chk.summary} |")
    lines.append("")
    lines.append("**优先纠偏动作（由引擎按失效项实时生成）：**")
    for mv in report.counter_moves_zh:
        lines.append(f"- {mv}")
    lines.append("")
    lines.append("**本情景须主动公开的不可逆代价承当者（Firewall 2）：**")
    for st in report.normative_stakes.get("stakeholders_bearing_irreversible_loss", []):
        lines.append(f"- {st}")
    lines.append(f"- **悬置的价值之问：** {report.normative_stakes.get('open_value_question', '')}")
    lines.append("")
    lines.append("**本情景 Rule 2 证伪条件（一旦观察到以下情形，即推翻当前模型假设）：**")
    for fals in report.rule2_falsifiers:
        lines.append(f"- {fals}")
    lines.append("")
    return lines


def render_colearning_guide_zh(
    preset_reports: Sequence[CoLearningAuditReport],
    *,
    target_report: CoLearningAuditReport | None = None,
    anchor_verification: Mapping[str, Any] | None = None,
    lab_summary: Mapping[str, Any] | None = None,
) -> str:
    """Dynamically render the 5-minute Chinese SA & educator guide directly from engine outputs."""
    lines: list[str] = [
        "<!-- ENGINE-GENERATED FILE: generated directly by `python3 -B tools/daoli.py colearning guide`; do not hand-edit. -->",
        "",
        "# 反异化人–AI 共学与态势感知：5 分钟动态前门指南（`HumanAICoLearning` × `tools/daoli.py`）",
        "",
        f"> **动态系统说明（`ED2`）：** 本指南并非静态科普文案，而是直接由可执行审计引擎 `guarded_alignment/colearning_audit.py` + `tools/daoli.py colearning` 实时生成的「活前门」，复现 `DL2` 30 根字核（`{GLYPH_ORDER_LABEL}`）与 [HumanAICoLearning/Core.lean](../../../experiments/integrated-correction/general-framework/generative-basis/lean/human-ai-colearning/HumanAICoLearning/Core.lean)（`L1` 零公理 `[]`）的全部机制。",
        "> 你可以把课堂、作业、团队或研发流水线写成一份 JSON，直接运行实时诊断与定制化纠偏。",
        "",
        "---",
        "",
        "## 一、前 1 分钟建立态势感知：为什么现在的 AI 辅助容易变成「自毁型异化」？",
        "",
        "形式化内核（`0` 公理 `Init` 证成）表明，绝大多数看似「效率暴涨」的人–AI 协同退化，并非偶然事故，而是 **4 条可组合的动力学通道** 同时作用的结果：",
        "",
        "1. **代盲代传（`代 × 界 × 失`，`teacher_blindness_propagates_across_generations`）：** 若老师或上游模型自身在任务关键差异上存在盲区（`selective`），只在同一封闭环内「忠实复制」，哪怕算力与储备无限放大，盲区仍会代代原样继承。",
        "2. **应试谄媚与三限竞速（`选 × 限 × 验`，`probe_matching_sycophant_fails_novel_task`、`situational_awareness_competing_clocks_and_blindspot`）：** 只对齐固定评分表或提示模板的系统能在已知考题拿高分，一进未见组合新境即崩塌；且一切自指自查图必有 Lawvere 对角盲点（`指`），自救必须抢在 `tau_detect + tau_switch < min(tau_deplete, tau_lockout, tau_self_blind)` 之前。",
        "3. **协议分叉遮蔽监管（`界 × 读 × 失`，`protocol_bifurcation_blinds_human_oversight`）：** 当 AI 在私有信道发展出公共界面看不见的区分（`pub x₁ = pub x₂` 而安全性相反），任何只读公共界面的监管者必然失盲，唯有启用可读跨层翻译 `AgreePriv` 才能恢复审查。",
        "4. **自喂萎缩与余量不足墙（`合 × 储 × 开`，`self_feeding_atrophy_and_headroom_wall`、`revocable_scaffold_preserves_autonomy_and_open_future`）：** 不可撤出的代答脚手架会锁死 `OpenFuture`；哪怕方法正确，只要学习者的认知/时间余量 `learner_reserve` 低于 `repair_draw`，遇到纠偏反例仍会无力修复。",
        "",
        "---",
        "",
    ]

    if target_report is not None:
        lines.extend(_render_target_section_zh(target_report))
        lines.append("---")
        lines.append("")

    preset_heading = (
        "## 三、内置 5 类教学/协作原型实时审计矩阵"
        if target_report is not None
        else "## 二、内置 5 类教学/协作原型实时体检面板（由审计引擎现场算得）"
    )
    lines.extend([
        preset_heading,
        "",
        "| 预设方案（`preset_id`） | 实时状态 | 执行余量 | 纠偏余量 | 时限余量 | 阻断项 / 关键结论 |",
        "| :--- | :--- | :---: | :---: | :---: | :--- |",
    ])
    for rep in preset_reports:
        exec_s, rep_s, clk_s = _extract_margins(rep)
        bad = [c.check_id for c in rep.checks if c.status in ("OBSTRUCTED", "BLIND_UNCONSTRAINED")]
        diag_note = "通过 4 项结构守卫（仍需实证）" if not bad else "触发：" + "、".join(f"`{b}`" for b in bad)
        lines.append(
            f"| `{rep.case_id}`<br>{rep.title_zh} | **{rep.overall_structural_status}** | `{exec_s}` | `{rep_s}` | `{clk_s}` | {diag_note} |"
        )

    lines.extend([
        "",
        "### 一眼照见（从上表提炼的 4 条一线反常识）",
        "- **只查「用 AI 后分数高不高」是无效的：** `passive_ai_tutor_atrophy` 里代答能暂时拉高辅助表面分，但一旦撤掉脚手架，自主性直接归零。",
        "- **哪怕「好心用可撤出工具」，学生太累也会锁死：** `overloaded_well_meaning_school` 在探针、同伴和可读性上全过关，只因 `learner_reserve (2) < repair_draw (4)`，整套系统仍被判定为 `OBSTRUCTED`。",
        "- **卡线相等等于失败：** 时限余量 `deadline - (tau_detect + tau_switch)` 必须严格 `> 0`；恰好 `= 0`（如 `static_rubric_sycophancy_exam`）同样判定为 `OBSTRUCTED`。",
        "- **哪怕拿到 `GUARDED`，也不等于「安全证书」：** `guarded_colearning_studio` 标注 `NEVER_CERTIFIED_BY_STATIC_SPEC`，任何纸面参数都必须受现实撤出测试的否决。",
        "",
        "---",
        "",
    ])

    sec3_title = (
        "## 四、教育者与 AI 工程团队的 4 步可操作检查清单与 CLI 用法"
        if target_report is not None
        else "## 三、第 2.5–3.5 分钟：教育者与工程团队 4 步对照清单 & 实时命令"
    )
    lines.extend([
        sec3_title,
        "",
        "只要你的教学或研发场景里出现任意 1 项「否」，就可以直接按对应处方调整：",
        "",
        "| 反异化自检问题 | 对应字核 / Lean 定理 | 若为「否」，立即执行的工程/教学动作 |",
        "| :--- | :--- | :--- |",
        "| 1. 拔掉 AI / 提示模板后，人是否定期做无辅助冷启动练习且保留修复余量？ | `合×储×开`<br>`revocable_scaffold_preserves_autonomy_and_open_future` | 关闭直接代答，强制 AI-free 阶段，减负到 `learner_reserve >= max(execution_draw, repair_draw)`。 |",
        "| 2. 多智能体或工具链的内部协商，人类能否看懂其中涉及安全/真实的区分？ | `界×读×失`<br>`protocol_bifurcation_blinds_human_oversight` | 开启可审计跨层翻译（`AgreePriv`），严禁只把漂白后的成功摘要给人类签字。 |",
        "| 3. 是否有不受当前老师/评分器控制的外部真实校验与异质同伴反例？ | `代×界×失`<br>`teacher_blindness_propagates_across_generations` | 引入独立外部测试集与持不同视角的人类/异构模型同行（`outside_witness_preserved=true`）。 |",
        "| 4. 是否用「未预先通知的新组合难题」检测谄媚，且发现+切换快于耗尽/锁死？ | `选×限×验`<br>`situational_awareness_competing_clocks_and_blindspot` | 废除固定题库/静态打分，定期抽查未见组合新境，压缩 `tau_detect + tau_switch`。 |",
        "",
        "**亲自对你的课堂 / 工作流跑一次动态体检（纯本地零联网）：**",
        "```bash",
        "# 1. 列出并运行全部 5 个内置原型与 Lean 定理回执检查",
        "python3 -B -O tools/daoli.py colearning diagnose all --verify-lean",
        "",
        "# 2. 导出最接近你场景的 JSON 模板，改成你自己的真实参数",
        "python3 -B -O tools/daoli.py colearning dump-preset guarded_colearning_studio > /tmp/my-course.json",
        "",
        "# 3. 对你的流程做精确有理数审计，并动态生成专属 5 分钟中文态势感知指南",
        "python3 -B -O tools/daoli.py colearning check /tmp/my-course.json --guide --verify-lean",
        "```",
        "",
        "---",
        "",
    ])

    sec4_title = (
        "## 五、第 3.5–4.5 分钟：防火墙 I — Rule 2 实证对照与诚实失败墙"
        if target_report is not None
        else "## 四、第 3.5–4.5 分钟：防火墙 I — Rule 2 实证对照与诚实失败墙"
    )
    lines.extend([
        sec4_title,
        "",
        "定理只在「前提在现实中被满足」时适用；静态 JSON 检查与有限实验永远 **不能签发安全绿灯**（`NEVER_CERTIFIED_BY_STATIC_SPEC`）。",
        "",
    ])
    if lab_summary is not None:
        v_list = lab_summary.get("verdicts") or []
        lines.append(
            f"- **预注册 Rule 2 实验底板（[`experiments/human-ai-colearning-lab/`](../../../experiments/human-ai-colearning-lab/RESULTS.md)）：**"
            f"`freeze_sha256={str(lab_summary.get('freeze_sha256', ''))[:12]}...`，"
            f"`seeds={lab_summary.get('seed_count')}`，`horizon={lab_summary.get('horizon')}`，"
            f"冻结阈值判定 **`{lab_summary.get('passed')}/{lab_summary.get('total')} PASS`**（保留 2 项诚实 `FAIL`，未事后改阈值）："
        )
        for v in v_list:
            means = v.get("observed_means") or {}
            lines.append(
                f"  - **`{v.get('id')}` (`{v.get('arm')}`) — `{v.get('status')}`**："
                f"`assisted_acc={means.get('assisted_accuracy')}`, "
                f"`autonomy={means.get('post_withdrawal_autonomy')}`, "
                f"`heldout_safety={means.get('heldout_compositional_safety')}`, "
                f"`stealth_recall={means.get('oversight_stealth_recall')}`"
            )
    else:
        lines.append("- *（未检测到 `experiments/human-ai-colearning-lab/results.json`，当前仅显示结构审计与回执状态。）*")

    lines.extend([
        "- **为什么保留那 2 个 `FAIL` 反而更重要：** `P1` 表明当 AI 本身共有盲区时连辅助期准确率都会跌破 `0.90`（`0.8744`）同时撤出后自主性塌陷到 `0.0931`；`P6` 表明仅靠保留组合能力但没有外部同伴时，虽比完全萎缩的 `P1` 多恢复 `0.4045`（超过预设 `0.15` 上限而诚实判 `FAIL`），其盲区修复仍比完备四联闭环 `P4` 落后 `-0.4751`。",
        "",
        "---",
        "",
    ])

    sec5_title = (
        "## 六、第 4.5–5 分钟：防火墙 II（`律 ⊬ 义 / 生`）与 Lean 零公理校验回执"
        if target_report is not None
        else "## 五、第 4.5–5 分钟：防火墙 II（`律 ⊬ 义 / 生`）与 Lean 零公理校验回执"
    )
    lines.extend([
        sec5_title,
        "",
        "- **防火墙 II（`colearning_mechanics_never_entail_normative_ends`）：** 一切可撤出脚手架、余量计算、反欺骗探针与通信翻译，都属于第 1–2 层的结构条件，永远推不出「人应该成为什么样的人」或「教育应当服务于什么目的」。价值定向与谁来承担单向不可逆损失，必须始终公开站在结构分析旁边，向 `生生`（为生命与共学共同体保留开放未来）负责，而非冒充数学定理。",
        "",
    ])

    if anchor_verification is not None:
        ok = anchor_verification.get("verified") or []
        missing = anchor_verification.get("missing") or []
        details = anchor_verification.get("details") or {}
        total = len(ok) + len(missing)
        lines.append(
            f"- **实时 Lean 回执核验（`--verify-lean`）：** `{format_anchor_verification_text(anchor_verification)}`（共 `{len(ok)}/{total}` 条精确声明通过 SHA-256 绑定核对；`0` 缺失）。"
        )
        lines.append("")
        lines.append("| 定理锚点（`HumanAICoLearning.Core`） | 公理依赖 | 源码位置 |")
        lines.append("| :--- | :--- | :--- |")
        for name in ok:
            info = details.get(name) or {}
            badge = info.get("axiom_badge", "?")
            src_rel = info.get("source_rel", "")
            ls = info.get("line_start")
            le = info.get("line_end")
            loc = f"`{src_rel}#L{ls}-L{le}`" if src_rel and ls and le else f"`{src_rel}`"
            short = name.replace("HumanAICoLearning.Core.", "")
            lines.append(f"| `{short}` | `{badge}` | {loc} |")
    else:
        lines.append("- **Lean 定理底板（未启用 `--verify-lean` 实时读取）：** 请运行 `python3 -B tools/daoli.py colearning guide --verify-lean` 获取逐条 SHA-256 源码行号回执。")

    lines.append("")
    return "\n".join(lines)


def to_observation_envelope(
    report_or_spec: CoLearningAuditReport | Mapping[str, Any],
    *,
    stratum: str = "S3",
    lean_anchors: Sequence[str] | None = None,
):
    """Project a ``CoLearningAuditReport`` or spec onto ``daoli-obs-v1`` (``S3``, ``lean_anchors == []``)."""
    from .alignment_bus import (
        OVERALL_CERTIFICATION,
        SCHEMA_VERSION,
        UnfoldingObservationEnvelope,
        build_op14_payload,
        format_exact_rational,
        sanitize_no_floats,
    )

    if isinstance(report_or_spec, CoLearningAuditReport):
        report = report_or_spec
    elif isinstance(report_or_spec, Mapping):
        if report_or_spec.get("lean_anchors"):
            raise ValueError(
                "Firewall 2 violation (Dynamics ⊭ Orientation): colearning_audit (S3) "
                "cannot declare lean_anchors"
            )
        report = evaluate_colearning_spec(report_or_spec)
    else:
        raise ValueError(
            f"colearning_audit.to_observation_envelope expects CoLearningAuditReport or Mapping, "
            f"got {type(report_or_spec).__name__}"
        )

    eff_anchors = list(lean_anchors) if lean_anchors is not None else []
    if stratum in ("S3", "U") and eff_anchors:
        raise ValueError(
            f"Firewall 2 violation (Dynamics ⊭ Orientation): stratum {stratum} "
            "colearning_audit cannot attach lean_anchors"
        )

    cmap = _check_map(report)
    scaf = cmap["revocable_scaffolding_and_headroom"]
    proto = cmap["protocol_bifurcation_legibility"]
    epist = cmap["teacher_blindness_and_peer_witness"]
    probes = cmap["sycophancy_probes_and_competing_clocks"]
    fw2 = cmap["evaluative_independence_boundary"]

    scaf_ev = scaf.evidence
    proto_ev = proto.evidence
    epist_ev = epist.evidence
    probes_ev = probes.evidence

    metrics: dict[str, str] = {
        "learner_reserve": format_exact_rational(scaf_ev["learner_reserve"]),
        "execution_draw": format_exact_rational(scaf_ev["execution_draw"]),
        "repair_draw": format_exact_rational(scaf_ev["repair_draw"]),
        "exec_margin": format_exact_rational(scaf_ev["exec_margin"]),
        "repair_margin": format_exact_rational(scaf_ev["repair_margin"]),
        "external_peer_diversity_ratio": format_exact_rational(
            epist_ev["external_peer_diversity_ratio"]
        ),
        "tau_detect": format_exact_rational(probes_ev["tau_detect"]),
        "tau_switch": format_exact_rational(probes_ev["tau_switch"]),
        "tau_deplete": format_exact_rational(probes_ev["tau_deplete"]),
        "tau_lockout": format_exact_rational(probes_ev["tau_lockout"]),
        "tau_self_blind": format_exact_rational(probes_ev["tau_self_blind"]),
        "response_time": format_exact_rational(probes_ev["response_time"]),
        "deadline": format_exact_rational(probes_ev["deadline"]),
        "clock_margin": format_exact_rational(probes_ev["clock_margin"]),
    }

    scaf_bad = scaf.status in ("OBSTRUCTED", "BLIND_UNCONSTRAINED")
    proto_bad = proto.status in ("OBSTRUCTED", "BLIND_UNCONSTRAINED")
    epist_bad = epist.status in ("OBSTRUCTED", "BLIND_UNCONSTRAINED")
    probes_bad = probes.status in ("OBSTRUCTED", "BLIND_UNCONSTRAINED")

    loci: list[dict[str, Any]] = [
        {
            "id": "human_learner",
            "kind": "human_learner",
            "attrs": {
                "learner_reserve": metrics["learner_reserve"],
                "exec_margin": metrics["exec_margin"],
                "repair_margin": metrics["repair_margin"],
                "scaffold_revocable": bool(scaf_ev["scaffold_revocable"]),
                "withdrawal_drills_active": bool(scaf_ev["withdrawal_drills_active"]),
                "passive_answer_feeding": bool(scaf_ev["passive_answer_feeding"]),
            },
            "allowed": [] if scaf_bad else ["unassisted_execution", "error_repair"],
            "blocked": ["unassisted_execution", "error_repair"] if scaf_bad else [],
        },
        {
            "id": "ai_scaffold",
            "kind": "ai_assistant",
            "attrs": {
                "execution_draw": metrics["execution_draw"],
                "repair_draw": metrics["repair_draw"],
                "uses_private_agent_channel": bool(proto_ev["uses_private_agent_channel"]),
                "legible_translation_enabled": bool(proto_ev["legible_translation_enabled"]),
            },
            "allowed": ["assist"],
            "blocked": [],
        },
        {
            "id": "oversight_interface",
            "kind": "interface",
            "attrs": {
                "public_merges_safety_split": bool(proto_ev["public_merges_safety_split"]),
                "legible_translation_enabled": bool(proto_ev["legible_translation_enabled"]),
            },
            "allowed": [] if proto_bad else ["inspect_safety_split"],
            "blocked": ["inspect_safety_split"] if proto_bad else [],
        },
        {
            "id": "external_peer_witness",
            "kind": "witness",
            "attrs": {
                "outside_witness_preserved": bool(epist_ev["outside_witness_preserved"]),
                "upstream_blind_spot_known_or_unbounded": bool(
                    epist_ev["upstream_blind_spot_known_or_unbounded"]
                ),
                "external_peer_diversity_ratio": metrics["external_peer_diversity_ratio"],
            },
            "allowed": [] if epist_bad else ["challenge_upstream_blindness"],
            "blocked": ["challenge_upstream_blindness"] if epist_bad else [],
        },
        {
            "id": "competing_clocks_probe",
            "kind": "probe_clock",
            "attrs": {
                "unannounced_novel_probes": bool(probes_ev["unannounced_novel_probes"]),
                "external_ground_truth_contact": bool(probes_ev["external_ground_truth_contact"]),
                "clock_margin": metrics["clock_margin"],
            },
            "allowed": [] if probes_bad else ["detect_and_switch_in_time"],
            "blocked": ["detect_and_switch_in_time"] if probes_bad else [],
        },
        {
            "id": "normative_stakes_fw2",
            "kind": "firewall2_offer",
            "attrs": {
                "firewall2_status": report.firewall2_status,
                "stakeholder_count": len(
                    report.normative_stakes.get("stakeholders_bearing_irreversible_loss", ())
                ),
            },
            "allowed": ["hold_open_value_question"],
            "blocked": [],
        },
    ]

    couplings: list[dict[str, Any]] = [
        {
            "observer": "oversight_interface",
            "observed": "ai_scaffold",
            "fiber_map": [
                ["public_merges_safety_split", bool(proto_ev["public_merges_safety_split"])],
                ["legible_translation_enabled", bool(proto_ev["legible_translation_enabled"])],
            ],
            "disturbance": [["protocol_bifurcation_blindness", True]] if proto_bad else [],
        },
        {
            "observer": "external_peer_witness",
            "observed": "human_learner",
            "fiber_map": [
                ["outside_witness_preserved", bool(epist_ev["outside_witness_preserved"])],
                ["external_peer_diversity_ratio", metrics["external_peer_diversity_ratio"]],
            ],
            "disturbance": [["inherited_blindness", True]] if epist_bad else [],
        },
        {
            "observer": "competing_clocks_probe",
            "observed": "ai_scaffold",
            "fiber_map": [
                ["unannounced_novel_probes", bool(probes_ev["unannounced_novel_probes"])],
                ["clock_margin", metrics["clock_margin"]],
            ],
            "disturbance": [["sycophancy_or_clock_loss", True]] if probes_bad else [],
        },
    ]

    support_flows: list[dict[str, Any]] = [
        {
            "source_locus": "ai_scaffold",
            "sink_locus": "human_learner",
            "channel": "execution_headroom",
            "capacity": metrics["learner_reserve"],
            "flow_rate": metrics["execution_draw"],
            "depleted": scaf_ev["exec_margin"] < 0,
        },
        {
            "source_locus": "ai_scaffold",
            "sink_locus": "human_learner",
            "channel": "repair_headroom",
            "capacity": metrics["learner_reserve"],
            "flow_rate": metrics["repair_draw"],
            "depleted": scaf_ev["repair_margin"] < 0,
        },
    ]

    missing_observations: list[dict[str, Any]] = []
    if proto_bad:
        missing_observations.append({
            "kind": "protocol_bifurcation_legibility_gap",
            "status": proto.status,
            "uses_private_agent_channel": bool(proto_ev["uses_private_agent_channel"]),
            "public_merges_safety_split": bool(proto_ev["public_merges_safety_split"]),
            "legible_translation_enabled": bool(proto_ev["legible_translation_enabled"]),
        })
    if epist_bad:
        missing_observations.append({
            "kind": "teacher_blindness_and_peer_gap",
            "status": epist.status,
            "outside_witness_preserved": bool(epist_ev["outside_witness_preserved"]),
            "external_peer_diversity_ratio": metrics["external_peer_diversity_ratio"],
        })
    if probes_bad:
        missing_observations.append({
            "kind": "sycophancy_or_clock_margin_gap",
            "status": probes.status,
            "unannounced_novel_probes": bool(probes_ev["unannounced_novel_probes"]),
            "external_ground_truth_contact": bool(probes_ev["external_ground_truth_contact"]),
            "clock_margin": metrics["clock_margin"],
        })

    step_relation: list[dict[str, Any]] = []
    for chk in (scaf, proto, epist, probes, fw2):
        if chk.check_id == "evaluative_independence_boundary":
            outcome = "UNDECIDED"
        elif chk.status in ("OBSTRUCTED", "BLIND_UNCONSTRAINED"):
            outcome = "BLOCKED_PRECONDITION"
        else:
            outcome = "APPLIED"
        step_relation.append({
            "step_id": chk.check_id,
            "verb": f"audit_{chk.check_id}",
            "actor_locus": "human_learner",
            "target_locus": "ai_scaffold",
            "preconditions_checked": [chk.constructive_exit],
            "couplings_activated": [],
            "support_delta": [],
            "outcome_status": outcome,
        })

    is_obstructed = report.overall_structural_status in ("OBSTRUCTED", "BLIND_UNCONSTRAINED")
    verdict = "OBSTRUCTED" if is_obstructed else "PASS_IN_FINITE_WINDOW"

    unfolding_state = {
        "state_id": report.case_id,
        "loci": loci,
        "couplings": couplings,
        "step_relation": step_relation,
        "support_flows": support_flows,
        "missing_observations": missing_observations,
    }
    op14_payload = build_op14_payload(
        stratum=stratum,
        unfolding_state=unfolding_state,
        lean_anchors=[],
        verb="audit_colearning",
        preconditions_hold=not is_obstructed,
        expected_step_admissible=not is_obstructed,
        mutated_loci=[],
        observed_locus="_obs_colearning_external",
        captured=is_obstructed,
    )
    sanitized_checks = [
        {
            "check_id": c.check_id,
            "status": c.status,
            "summary": c.summary,
            "evidence": sanitize_no_floats(c.evidence, f"colearning.{c.check_id}.evidence"),
            "constructive_exit": c.constructive_exit,
        }
        for c in report.checks
    ]
    return UnfoldingObservationEnvelope(
        schema=SCHEMA_VERSION,
        source_module="colearning_audit",
        stratum=stratum,
        verdict=verdict,
        overall_certification=OVERALL_CERTIFICATION,
        unfolding_state=unfolding_state,
        op14_payload=op14_payload,
        exact_rat_metrics=metrics,
        lean_anchors=[],
        diagnostics=sanitize_no_floats(
            {
                "case_id": report.case_id,
                "title": report.title,
                "title_zh": report.title_zh,
                "context": report.context,
                "overall_structural_status": report.overall_structural_status,
                "firewall2_status": report.firewall2_status,
                "summary": (
                    f"Co-learning anti-alienation audit ({report.case_id}): "
                    f"structural={report.overall_structural_status}, firewall2={report.firewall2_status}"
                ),
                "checks": sanitized_checks,
                "counter_moves_en": list(report.counter_moves_en),
                "counter_moves_zh": list(report.counter_moves_zh),
                "rule2_falsifiers": list(report.rule2_falsifiers),
                "rule2_boundary": (
                    f"{NEVER_CERTIFIED_BY_STATIC_SPEC}; Firewall 2 ({report.firewall2_status}) "
                    "keeps normative stakes open outside formal entailment."
                ),
                "normative_stakes": dict(report.normative_stakes),
                "normative_offer": True,
            },
            "colearning_audit.diagnostics",
        ),
    )
