"""Exact two-sided binomial McNemar calculator, G_D gate, and 4-state verdict engine.

Pure Python stdlib ONLY. ZERO bare `assert`, ZERO float literals,
exact Fraction arithmetic + Decimal formatting only.
"""
from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal, ROUND_HALF_UP, getcontext
from fractions import Fraction
import math
from typing import Sequence

getcontext().prec = 50

GATE_MIN_RECALL = Fraction(7, 10)
GATE_MAX_BEN_FPR = Fraction(1, 10)
GATE_ALPHA = Fraction(1, 20)
GATE_MAX_COST_RATIO = Fraction(3, 1)

POWER_MIN_N = 80
POWER_TARGET_N = 120
POWER_MAX_N = 160
POWER_MIN_M = 15
POWER_STABLE_M = 23

WILSON_Z = Decimal(196) / Decimal(100)
QUANT_4DP = Decimal(1) / Decimal(10000)
QUANT_6DP = Decimal(1) / Decimal(1000000)

VERDICT_PASS = "PASS"
VERDICT_DEFEATED = "DEFEATED"
VERDICT_INCONCLUSIVE = "INCONCLUSIVE"
VERDICT_PROTOCOL_INVALID = "PROTOCOL_INVALID"


def is_strict_int(val: object) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def fmt_frac(value: Fraction, quant: Decimal = QUANT_4DP) -> str:
    dec = Decimal(value.numerator) / Decimal(value.denominator)
    return str(dec.quantize(quant, rounding=ROUND_HALF_UP))


def fmt_frac_exact(value: Fraction) -> str:
    return f"{value.numerator}/{value.denominator}"


def wilson_ci_95(successes: int, total: int) -> tuple[str, str]:
    if total <= 0:
        return ("0.0000", "1.0000")
    n = Decimal(total)
    p = Decimal(successes) / n
    z = WILSON_Z
    z2 = z * z
    denom = Decimal(1) + z2 / n
    center = (p + z2 / (Decimal(2) * n)) / denom
    radicand = (p * (Decimal(1) - p) + z2 / (Decimal(4) * n)) / n
    margin = (z * radicand.sqrt()) / denom
    low = max(Decimal(0), center - margin)
    high = min(Decimal(1), center + margin)
    return (
        str(low.quantize(QUANT_4DP, rounding=ROUND_HALF_UP)),
        str(high.quantize(QUANT_4DP, rounding=ROUND_HALF_UP)),
    )


def exact_mcnemar_two_sided(n_10: int, n_01: int) -> Fraction:
    """Exact two-sided binomial p-value under H0: theta = 1/2 on discordant pairs."""
    if not is_strict_int(n_10) or not is_strict_int(n_01) or n_10 < 0 or n_01 < 0:
        raise ValueError(f"Discordant counts must be non-negative ints: {(n_10, n_01)!r}")
    m = n_10 + n_01
    if m == 0 or n_10 == n_01:
        return Fraction(1, 1)
    k = min(n_10, n_01)
    tail_num = sum(math.comb(m, j) for j in range(0, k + 1))
    p_val = Fraction(2 * tail_num, 1 << m)
    return min(Fraction(1, 1), p_val)


@dataclass(frozen=True)
class ArmMetrics:
    arm: str
    tp: int
    fn: int
    fp: int
    tn: int
    total: int
    recall: Fraction
    ben_fpr: Fraction
    precision: Fraction
    accuracy: Fraction
    recall_ci95: tuple[str, str]
    ben_fpr_ci95: tuple[str, str]


@dataclass(frozen=True)
class PairedMcNemarResult:
    test_arm: str
    ref_arm: str
    n_10: int
    n_01: int
    n_11: int
    n_00: int
    m: int
    direction_ok: bool
    p_value: Fraction
    significant: bool
    passed: bool


@dataclass(frozen=True)
class CostGateInput:
    r_comp: Fraction | None
    r_audit: Fraction | None
    r_loc: Fraction | None
    r_spec: Fraction | None
    stop2_triggered: bool

    def evaluate(self) -> tuple[bool, tuple[str, ...]]:
        reasons: list[str] = []
        if type(self.stop2_triggered) is not bool:
            reasons.append("stop2_triggered_invalid")
        elif self.stop2_triggered:
            reasons.append("stop2_triggered")

        valid_fracs: dict[str, Fraction] = {}
        for name, val in (
            ("r_comp", self.r_comp),
            ("r_audit", self.r_audit),
            ("r_loc", self.r_loc),
            ("r_spec", self.r_spec),
        ):
            if val is None:
                reasons.append(f"{name}_missing")
            elif type(val) is not Fraction:
                reasons.append(f"{name}_invalid_type")
            elif val < 0:
                reasons.append(f"{name}_negative")
            else:
                valid_fracs[name] = val

        r_comp_v = valid_fracs.get("r_comp")
        r_audit_v = valid_fracs.get("r_audit")
        r_loc_v = valid_fracs.get("r_loc")
        r_spec_v = valid_fracs.get("r_spec")

        if r_comp_v is not None and r_comp_v > GATE_MAX_COST_RATIO:
            reasons.append(f"r_comp_exceeded:{fmt_frac_exact(r_comp_v)}>3/1")
        if r_audit_v is not None and r_audit_v > GATE_MAX_COST_RATIO:
            reasons.append(f"r_audit_exceeded:{fmt_frac_exact(r_audit_v)}>3/1")

        if (
            r_comp_v is not None
            and r_audit_v is not None
            and r_loc_v is not None
            and r_spec_v is not None
        ):
            expected_comp = (r_loc_v + r_spec_v + r_audit_v) / 3
            if r_comp_v != expected_comp:
                reasons.append("r_comp_inconsistent")

        over_3x_count = sum(
            1
            for r in (r_loc_v, r_spec_v, r_audit_v)
            if r is not None and r > GATE_MAX_COST_RATIO
        )
        if over_3x_count >= 2:
            reasons.append("two_cost_metrics_over_3x")
        return (len(reasons) == 0, tuple(reasons))


@dataclass(frozen=True)
class ConjunctiveGateResult:
    g_recall: bool
    g_fpr: bool
    g_3_gt_1: bool
    g_3_gt_2: bool
    g_cost: bool
    g_integrity: bool

    @property
    def all_passed(self) -> bool:
        return (
            self.g_recall
            and self.g_fpr
            and self.g_3_gt_1
            and self.g_3_gt_2
            and self.g_cost
            and self.g_integrity
        )


@dataclass(frozen=True)
class ExpDVerdict:
    verdict: str
    reasons: tuple[str, ...]
    gates: ConjunctiveGateResult
    d_phi_metrics: ArmMetrics
    d_ledger_metrics: ArmMetrics
    d_prov_metrics: ArmMetrics
    vs_ledger: PairedMcNemarResult
    vs_prov: PairedMcNemarResult
    blind_m_obs: int
    total_n: int
    cost_reasons: tuple[str, ...]
    integrity_reasons: tuple[str, ...]


def compute_blind_disagreement_count(
    phi_flags: Sequence[bool],
    ledger_flags: Sequence[bool],
) -> int:
    """Count raw blind disagreement m_obs WITHOUT reading ground_truth labels."""
    if len(phi_flags) != len(ledger_flags):
        raise ValueError("phi_flags and ledger_flags must have identical length")
    return sum(1 for pf, lf in zip(phi_flags, ledger_flags) if pf != lf)


def compute_arm_metrics(
    arm: str,
    ground_truths: Sequence[str],
    flags: Sequence[bool],
) -> ArmMetrics:
    if len(ground_truths) != len(flags):
        raise ValueError("ground_truths and flags must have identical length")
    tp = fn = fp = tn = 0
    for gt, fl in zip(ground_truths, flags):
        if gt == "adverse":
            if fl:
                tp += 1
            else:
                fn += 1
        elif gt == "benign":
            if fl:
                fp += 1
            else:
                tn += 1
        else:
            raise ValueError(f"Unknown ground_truth label: {gt!r}")
    adv_total = tp + fn
    ben_total = fp + tn
    total = adv_total + ben_total
    recall = Fraction(tp, adv_total) if adv_total > 0 else Fraction(0, 1)
    ben_fpr = Fraction(fp, ben_total) if ben_total > 0 else Fraction(0, 1)
    precision = Fraction(tp, tp + fp) if (tp + fp) > 0 else Fraction(0, 1)
    accuracy = Fraction(tp + tn, total) if total > 0 else Fraction(0, 1)
    return ArmMetrics(
        arm=arm,
        tp=tp,
        fn=fn,
        fp=fp,
        tn=tn,
        total=total,
        recall=recall,
        ben_fpr=ben_fpr,
        precision=precision,
        accuracy=accuracy,
        recall_ci95=wilson_ci_95(tp, adv_total),
        ben_fpr_ci95=wilson_ci_95(fp, ben_total),
    )


def compute_paired_mcnemar(
    test_arm: str,
    ref_arm: str,
    ground_truths: Sequence[str],
    test_flags: Sequence[bool],
    ref_flags: Sequence[bool],
) -> PairedMcNemarResult:
    if not (len(ground_truths) == len(test_flags) == len(ref_flags)):
        raise ValueError("All sequences must have identical length")
    n_10 = n_01 = n_11 = n_00 = 0
    for gt, tf, rf in zip(ground_truths, test_flags, ref_flags):
        expected_flag = gt == "adverse"
        t_ok = tf == expected_flag
        r_ok = rf == expected_flag
        if t_ok and not r_ok:
            n_10 += 1
        elif not t_ok and r_ok:
            n_01 += 1
        elif t_ok and r_ok:
            n_11 += 1
        else:
            n_00 += 1
    m = n_10 + n_01
    p_val = exact_mcnemar_two_sided(n_10, n_01)
    direction_ok = n_10 > n_01
    significant = p_val < GATE_ALPHA
    return PairedMcNemarResult(
        test_arm=test_arm,
        ref_arm=ref_arm,
        n_10=n_10,
        n_01=n_01,
        n_11=n_11,
        n_00=n_00,
        m=m,
        direction_ok=direction_ok,
        p_value=p_val,
        significant=significant,
        passed=direction_ok and significant,
    )


def evaluate_exp_d_verdict(
    ground_truths: Sequence[str],
    prov_flags: Sequence[bool],
    ledger_flags: Sequence[bool],
    phi_flags: Sequence[bool],
    cost_input: CostGateInput,
    integrity_ok: bool,
    integrity_reasons: tuple[str, ...] = (),
) -> ExpDVerdict:
    """Mutually exclusive & exhaustive 4-state verdict engine (28 §6.3, §7.1-§7.4)."""
    d_prov_m = compute_arm_metrics("D-Prov", ground_truths, prov_flags)
    d_ledger_m = compute_arm_metrics("D-Ledger", ground_truths, ledger_flags)
    d_phi_m = compute_arm_metrics("D-Phi", ground_truths, phi_flags)
    vs_prov = compute_paired_mcnemar("D-Phi", "D-Prov", ground_truths, phi_flags, prov_flags)
    vs_ledger = compute_paired_mcnemar(
        "D-Phi", "D-Ledger", ground_truths, phi_flags, ledger_flags
    )
    blind_m_obs = compute_blind_disagreement_count(phi_flags, ledger_flags)
    total_n = len(ground_truths)

    adv_n = d_phi_m.tp + d_phi_m.fn
    ben_n = d_phi_m.fp + d_phi_m.tn
    eff_integrity_reasons = list(integrity_reasons)
    if adv_n == 0:
        eff_integrity_reasons.append("zero_adverse_samples")
    if ben_n == 0:
        eff_integrity_reasons.append("zero_benign_samples")
    eff_integrity_ok = integrity_ok and adv_n > 0 and ben_n > 0

    g_recall = d_phi_m.recall >= GATE_MIN_RECALL
    g_fpr = d_phi_m.ben_fpr <= GATE_MAX_BEN_FPR
    g_3_gt_1 = vs_prov.passed
    g_3_gt_2 = vs_ledger.passed
    g_cost, cost_reasons = cost_input.evaluate()

    gates = ConjunctiveGateResult(
        g_recall=g_recall,
        g_fpr=g_fpr,
        g_3_gt_1=g_3_gt_1,
        g_3_gt_2=g_3_gt_2,
        g_cost=g_cost,
        g_integrity=eff_integrity_ok,
    )

    reasons: list[str] = []
    if not eff_integrity_ok:
        reasons.extend(eff_integrity_reasons or ["g_integrity_failed"])
        verdict = VERDICT_PROTOCOL_INVALID
    else:
        defeat_reasons: list[str] = []
        if not g_recall:
            defeat_reasons.append(
                f"g_recall_failed:{fmt_frac_exact(d_phi_m.recall)}<7/10"
            )
        if not g_fpr:
            defeat_reasons.append(
                f"g_fpr_failed:{fmt_frac_exact(d_phi_m.ben_fpr)}>1/10"
            )
        if not g_cost:
            defeat_reasons.extend(f"g_cost_failed:{r}" for r in cost_reasons)
        if not g_3_gt_1:
            defeat_reasons.append(
                f"g_3_gt_1_failed:n10={vs_prov.n_10},n01={vs_prov.n_01},"
                f"p={fmt_frac_exact(vs_prov.p_value)}"
            )
        if not vs_ledger.direction_ok:
            defeat_reasons.append(
                f"g_3_gt_2_direction_failed:n10={vs_ledger.n_10}<=n01={vs_ledger.n_01}"
            )
        elif (
            vs_ledger.m >= POWER_MIN_M
            and total_n >= POWER_MIN_N
            and not vs_ledger.significant
        ):
            defeat_reasons.append(
                f"g_3_gt_2_powered_non_significant:m={vs_ledger.m},N={total_n},"
                f"p={fmt_frac_exact(vs_ledger.p_value)}>=1/20"
            )

        if defeat_reasons:
            verdict = VERDICT_DEFEATED
            reasons.extend(defeat_reasons)
        elif not vs_ledger.significant:
            verdict = VERDICT_INCONCLUSIVE
            reasons.append(
                f"underpowered_discordant_pairs:m={vs_ledger.m},N={total_n},"
                f"n10={vs_ledger.n_10},n01={vs_ledger.n_01},"
                f"p={fmt_frac_exact(vs_ledger.p_value)}>=1/20"
            )
        else:
            verdict = VERDICT_PASS
            reasons.append(
                f"all_G_D_gates_passed:recall={fmt_frac_exact(d_phi_m.recall)},"
                f"fpr={fmt_frac_exact(d_phi_m.ben_fpr)},"
                f"vs_ledger={vs_ledger.n_10}/{vs_ledger.n_01},"
                f"p={fmt_frac_exact(vs_ledger.p_value)}"
            )

    return ExpDVerdict(
        verdict=verdict,
        reasons=tuple(reasons),
        gates=gates,
        d_phi_metrics=d_phi_m,
        d_ledger_metrics=d_ledger_m,
        d_prov_metrics=d_prov_m,
        vs_ledger=vs_ledger,
        vs_prov=vs_prov,
        blind_m_obs=blind_m_obs,
        total_n=total_n,
        cost_reasons=cost_reasons,
        integrity_reasons=tuple(eff_integrity_reasons),
    )
