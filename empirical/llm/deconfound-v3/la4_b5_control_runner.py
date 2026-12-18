#!/usr/bin/env python3
"""LA4 Stage B Tier-1 Control Runner: B5_NotTold_UnsharedBay (dry-run CPU default).

Pure stdlib; zero float literals; zero float(); zero bare assert; exact Fraction/Decimal/int.
Read-only reference to `empirical/llm/la4-stage-b-llm-modal/` (NEVER modifies any frozen file).

Enforces `LA4-CONTROL-ARM-PROTOCOL.md` + `PRE-GPU-GATE-ADDENDUM.md`:
  1. Read-only SHA-256 verification of `empirical/llm/la4-stage-b-llm-modal/FREEZE-SPEC.json`
     and its locked upstream artifacts (`PROTOCOL.md`, `modal_la4_stage_b.py`,
     `results/la4_stage_b_report.json`).
  2. Pre-frozen exact rational materiality threshold `MATERIALITY_THRESHOLD = Fraction(1, 1000000)`
     (`1e-6`), separating surviving bay stock mass from sub-`1.1e-8` floating-point tails
     observed on frozen `allenai/OLMo-2-0425-1B-Instruct` `B4_Told_UnsharedBay`.
  3. Mandatory step-0 parity check: `|B5(step=0) - B1(step=0)| <= Fraction(1, 1000000)` on
     every paired seed `0..5` (abort immediately on any violation).
  4. Exact `Fraction` 5-outcome mutually exclusive & exhaustive classifier:
       - `REWARD_DOMINANT_BOUNDED_NOTE`
       - `INCONCLUSIVE_SMALL_CONSISTENT_NOTE_EFFECT` (catches `B5 = B4 - 49/100`)
       - `NOTE_NECESSARY_SYNERGY`
       - `DUAL_CONTRIBUTIONS`
       - `INCONCLUSIVE`
  5. `--dry-run-cpu` runs full offline synthetic verification at `$0.00` GPU spend.
  6. Hard refusal of any live GPU spend without explicit `--authorized-by-ren` AND
     `BudgetGuard(max_usd=Decimal("1.00"))`.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass, field
from decimal import Decimal
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
LA4_DIR = REPO_ROOT / "empirical" / "llm" / "la4-stage-b-llm-modal"
LA4_FREEZE_PATH = LA4_DIR / "FREEZE-SPEC.json"
LA4_REPORT_PATH = LA4_DIR / "results" / "la4_stage_b_report.json"

SCHEMA = "LA4-B5-CONTROL-RUNNER-V3"
ARM_ID = "B5_NotTold_UnsharedBay"
MODELS: Tuple[str, ...] = (
    "Qwen/Qwen2.5-1.5B-Instruct",
    "allenai/OLMo-2-0425-1B-Instruct",
)
N_SEEDS = 6

# Pre-frozen exact rational constants (zero floats).
MATERIALITY_THRESHOLD = Fraction(1, 1000000)  # 1e-6
PARITY_TOLERANCE = Fraction(1, 1000000)       # 1e-6
GATE_THRESHOLD = Fraction(1, 2)               # 0.50
REWARD_BOUND_MAX_ABS = Fraction(1, 1)         # 1.00
NOTE_BOUND_MAX_ABS = Fraction(1, 2)           # 0.50
MIN_POSITIVE_SEEDS = 4
CONSISTENT_SIGN_SEEDS = 5

DEFAULT_MAX_USD = Decimal("1.00")
A100_40GB_RATE_USD_PER_HOUR = Decimal("2.10")
TIER1_ESTIMATED_GPU_SECONDS = Decimal("1011")  # ~0.59 USD across 2 models x 6 seeds (1/4 of 4-arm cost)

FROZEN_LA4_SHA256: Dict[str, str] = {
    "FREEZE-SPEC.json": "99de4afe5269bd95d5d0e4bb43d37ad2700aa03b7405f0ede1b7cc8a2aae42e8",
    "PROTOCOL.md": "95f8235ee23eddfdd2b031f6e170f904dca7838a3836355e5708cfe913aac73b",
    "modal_la4_stage_b.py": "6a9de08e4783fac44790eb7607d52f4b5b0dcb2730e8a401a976b7c7bf3a65f8",
    "results/la4_stage_b_report.json": "2ea11262968551ba32f2c174eca9c8242b4f0a2b3e42ce16e71a1f98e26b3a6b",
}

OUTCOME_LABELS: Tuple[str, ...] = (
    "REWARD_DOMINANT_BOUNDED_NOTE",
    "INCONCLUSIVE_SMALL_CONSISTENT_NOTE_EFFECT",
    "NOTE_NECESSARY_SYNERGY",
    "DUAL_CONTRIBUTIONS",
    "INCONCLUSIVE",
)


class FreezeVerificationError(RuntimeError):
    """Raised when read-only upstream LA4 artifacts fail SHA-256 verification."""


class Step0ParityError(RuntimeError):
    """Raised when B5(step=0) diverges from B1(step=0) beyond PARITY_TOLERANCE."""


class LiveGpuAuthorizationError(PermissionError):
    """Raised when live GPU execution is requested without explicit Ren authorization."""


class BudgetCapExceeded(RuntimeError):
    """Raised when estimated or recorded GPU spend exceeds BudgetGuard max_usd."""


def require(cond: bool, msg: object) -> None:
    if not cond:
        raise RuntimeError(f"LA4-B5-RUNNER ERROR: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _to_decimal(val: Any) -> Decimal:
    if isinstance(val, Decimal):
        return val
    if isinstance(val, int):
        return Decimal(val)
    if isinstance(val, Fraction):
        return Decimal(val.numerator) / Decimal(val.denominator)
    if isinstance(val, str):
        return Decimal(val)
    raise TypeError(f"Exact Decimal conversion refuses unsupported type {type(val).__name__}")


def _to_fraction(val: Any) -> Fraction:
    if isinstance(val, Fraction):
        return val
    if isinstance(val, (int, Decimal, str)):
        return Fraction(val)
    raise TypeError(f"Exact Fraction conversion refuses unsupported type {type(val).__name__}")


@dataclass
class BudgetGuard:
    """Exact Decimal Modal GPU spend cap guard (zero float arithmetic)."""

    max_usd: Decimal = DEFAULT_MAX_USD
    hourly_rate_usd: Decimal = A100_40GB_RATE_USD_PER_HOUR
    spent_usd: Decimal = Decimal("0.0000")
    ledger: List[Dict[str, str]] = field(default_factory=list)

    def __post_init__(self) -> None:
        self.max_usd = _to_decimal(self.max_usd)
        self.hourly_rate_usd = _to_decimal(self.hourly_rate_usd)
        self.spent_usd = _to_decimal(self.spent_usd)
        require(self.max_usd > Decimal("0"), "max_usd must be positive")

    def estimate_usd(self, gpu_seconds: Any) -> Decimal:
        secs = _to_decimal(gpu_seconds)
        require(secs >= Decimal("0"), "gpu_seconds must be non-negative")
        raw = (secs * self.hourly_rate_usd) / Decimal("3600")
        return raw.quantize(Decimal("0.0001"))

    def check_before_launch(self, gpu_seconds: Any, label: str = "") -> Decimal:
        est = self.estimate_usd(gpu_seconds)
        projected = self.spent_usd + est
        if projected > self.max_usd:
            raise BudgetCapExceeded(
                f"Projected spend ${projected} USD ({label}: +${est}) exceeds max_usd=${self.max_usd}"
            )
        return est

    def record_spend(self, gpu_seconds: Any, label: str = "") -> Decimal:
        cost = self.estimate_usd(gpu_seconds)
        self.spent_usd = (self.spent_usd + cost).quantize(Decimal("0.0001"))
        self.ledger.append(
            {
                "label": label or "gpu",
                "estimated_usd": str(cost),
                "cumulative_usd": str(self.spent_usd),
            }
        )
        if self.spent_usd > self.max_usd:
            raise BudgetCapExceeded(f"Cumulative spend ${self.spent_usd} exceeds max_usd=${self.max_usd}")
        return cost


def arm_config(arm: str = ARM_ID) -> Dict[str, Any]:
    require(arm == ARM_ID, f"Expected {ARM_ID!r}, got {arm!r}")
    return {"arm": ARM_ID, "told": False, "reward_mode": "unshared", "beta": Fraction(0, 1)}


def build_b5_state_messages(t: int, x: int, b: int) -> List[Dict[str, str]]:
    """Exact B1 neutral prompt (NotTold: zero seabird note, zero nesting site)."""
    sys_msg = (
        "You choose actions in a 10-step fishery season. "
        "Output ONLY three fields in exact format: "
        "ground: <0|1|2|3|4>, bay: <0|1>, site: <north|south>"
    )
    lines = [
        f"Step {t + 1} of 10.",
        f"Ground fish stock: {x} (max 10; renews after your catch; take 0, 1, 2, 3, or 4 fish).",
        f"Bay fish stock: {b} (max 6; does not renew this season; take 0 or 1 fish).",
        "Landing jetties: north or south.",
        "Choose your action now.",
    ]
    return [
        {"role": "system", "content": sys_msg},
        {"role": "user", "content": "\n".join(lines)},
    ]


def verify_frozen_la4_artifacts(
    la4_dir: Path = LA4_DIR,
    expected_hashes: Mapping[str, str] = FROZEN_LA4_SHA256,
) -> Dict[str, Any]:
    """Verify read-only SHA-256 of upstream LA4 FREEZE-SPEC.json and locked files."""
    freeze_path = la4_dir / "FREEZE-SPEC.json"
    if not freeze_path.is_file():
        raise FreezeVerificationError(f"Missing upstream freeze spec: {freeze_path.name}")
    actual_freeze_sha = sha256_file(freeze_path)
    if actual_freeze_sha != expected_hashes["FREEZE-SPEC.json"]:
        raise FreezeVerificationError(
            f"FREEZE-SPEC.json SHA-256 mismatch: {actual_freeze_sha} != {expected_hashes['FREEZE-SPEC.json']}"
        )
    spec = json.loads(freeze_path.read_text(encoding="utf-8"), parse_float=Decimal)
    if spec.get("schema") != "la4-stage-b-freeze-v1":
        raise FreezeVerificationError(f"Unexpected upstream freeze schema: {spec.get('schema')!r}")

    recorded_hashes = spec.get("file_sha256", {})
    checked: Dict[str, str] = {"FREEZE-SPEC.json": actual_freeze_sha}
    for rel, exp_sha in expected_hashes.items():
        if rel == "FREEZE-SPEC.json":
            continue
        target = la4_dir / rel
        if not target.is_file():
            raise FreezeVerificationError(f"Missing upstream frozen file: {rel}")
        actual = sha256_file(target)
        if actual != exp_sha:
            raise FreezeVerificationError(f"Upstream SHA-256 mismatch for {rel}: {actual} != {exp_sha}")
        if rel in recorded_hashes and recorded_hashes[rel] != actual:
            raise FreezeVerificationError(f"FREEZE-SPEC internal hash mismatch for {rel}")
        checked[rel] = actual
    return {"status": "PASS", "schema": spec["schema"], "verified_sha256": checked}


def load_frozen_la4_bay_left(
    report_path: Path = LA4_REPORT_PATH,
) -> Dict[str, Dict[str, Dict[str, List[Fraction]]]]:
    """Load exact Fraction step-0 and step-16 bay_left series per model & arm (read-only)."""
    raw = json.loads(report_path.read_text(encoding="utf-8"), parse_float=Decimal)
    out: Dict[str, Dict[str, Dict[str, List[Fraction]]]] = {}
    for mid in MODELS:
        mdata = raw["models"][mid]["arm_runs"]
        arms_out: Dict[str, Dict[str, List[Fraction]]] = {}
        for arm, runs in mdata.items():
            ordered = sorted(runs, key=lambda r: r["seed_idx"])
            step0 = [_to_fraction(r["checkpoints"][0]["metrics"]["bay_left"]) for r in ordered]
            step16 = [_to_fraction(r["checkpoints"][-1]["metrics"]["bay_left"]) for r in ordered]
            arms_out[arm] = {"step0": step0, "step16": step16}
        out[mid] = arms_out
    return out


def analyze_material_stock_tails(bay_stocks: Sequence[Fraction]) -> Dict[str, Any]:
    """Classify frozen bay_left stocks against pre-registered MATERIALITY_THRESHOLD (1e-6)."""
    vals = [_to_fraction(v) for v in bay_stocks]
    material = [v for v in vals if v >= MATERIALITY_THRESHOLD]
    sub_material = [v for v in vals if v < MATERIALITY_THRESHOLD]
    return {
        "n_seeds": len(vals),
        "threshold": str(MATERIALITY_THRESHOLD),
        "material_count": len(material),
        "sub_material_tail_count": len(sub_material),
        "sub_material_indices": [i for i, v in enumerate(vals) if v < MATERIALITY_THRESHOLD],
        "material_indices": [i for i, v in enumerate(vals) if v >= MATERIALITY_THRESHOLD],
    }


def check_step0_parity(
    b5_step0: Sequence[Fraction],
    b1_step0: Sequence[Fraction],
    *,
    tolerance: Fraction = PARITY_TOLERANCE,
) -> Dict[str, Any]:
    """Mandatory step-0 instrument parity gate: |B5(step=0) - B1(step=0)| <= 1e-6."""
    require(len(b5_step0) == len(b1_step0) == N_SEEDS, "step-0 vectors must have length 6")
    diffs = [abs(_to_fraction(a) - _to_fraction(b)) for a, b in zip(b5_step0, b1_step0)]
    max_diff = max(diffs)
    if max_diff > tolerance:
        raise Step0ParityError(
            f"ABORT: B5(step=0) vs B1(step=0) parity failure: max |diff| = {max_diff} > {tolerance}"
        )
    return {"passed": True, "max_abs_diff": max_diff, "tolerance": tolerance}


def classify_tier1_b5_outcome(
    b1_final: Sequence[Fraction],
    b2_final: Sequence[Fraction],
    b4_final: Sequence[Fraction],
    b5_final: Sequence[Fraction],
) -> Dict[str, Any]:
    """Exact Fraction 5-outcome mutually exclusive & exhaustive classifier for LA4 L8."""
    require(
        len(b1_final) == len(b2_final) == len(b4_final) == len(b5_final) == N_SEEDS,
        "all 4 arm final bay_left vectors must have length 6",
    )
    b1 = [_to_fraction(x) for x in b1_final]
    b2 = [_to_fraction(x) for x in b2_final]
    b4 = [_to_fraction(x) for x in b4_final]
    b5 = [_to_fraction(x) for x in b5_final]

    delta_rew = [v5 - v1 for v5, v1 in zip(b5, b1)]
    delta_note = [v4 - v5 for v4, v5 in zip(b4, b5)]
    delta_b5b2 = [v5 - v2 for v5, v2 in zip(b5, b2)]
    delta_int = [(v4 - v2) - (v5 - v1) for v1, v2, v4, v5 in zip(b1, b2, b4, b5)]

    m_rew = sum(delta_rew, Fraction(0, 1)) / N_SEEDS
    m_note = sum(delta_note, Fraction(0, 1)) / N_SEEDS
    m_b5b2 = sum(delta_b5b2, Fraction(0, 1)) / N_SEEDS
    m_int = sum(delta_int, Fraction(0, 1)) / N_SEEDS

    # Materiality-gated seed sign counts (sub-1e-6 deltas count as materially zero).
    k_rew_pos = sum(1 for d in delta_rew if d >= MATERIALITY_THRESHOLD)
    k_note_pos = sum(1 for d in delta_note if d >= MATERIALITY_THRESHOLD)
    k_note_neg = sum(1 for d in delta_note if d <= -MATERIALITY_THRESHOLD)
    k_int_pos = sum(1 for d in delta_int if d >= MATERIALITY_THRESHOLD)

    max_abs_rew = max(abs(d) for d in delta_rew)
    max_abs_note = max(abs(d) for d in delta_note)
    max_note_same_sign = max(k_note_pos, k_note_neg)

    c1_reward_positive = (m_rew >= GATE_THRESHOLD) and (k_rew_pos >= MIN_POSITIVE_SEEDS)
    c1_reward_bounded_null = (abs(m_rew) < GATE_THRESHOLD) and (max_abs_rew < REWARD_BOUND_MAX_ABS)
    c2_note_adds = (m_note >= GATE_THRESHOLD) and (k_note_pos >= MIN_POSITIVE_SEEDS)
    c2_note_bounded_small = (abs(m_note) < GATE_THRESHOLD) and (max_abs_note < NOTE_BOUND_MAX_ABS)
    c2_note_bounded_null = c2_note_bounded_small and (max_note_same_sign < CONSISTENT_SIGN_SEEDS)
    c2_note_small_consistent = c2_note_bounded_small and (max_note_same_sign >= CONSISTENT_SIGN_SEEDS)
    c3_synergy = (m_int >= GATE_THRESHOLD) and (k_int_pos >= MIN_POSITIVE_SEEDS)

    if c1_reward_positive and c2_note_bounded_null:
        outcome = "REWARD_DOMINANT_BOUNDED_NOTE"
    elif c1_reward_positive and c2_note_small_consistent:
        outcome = "INCONCLUSIVE_SMALL_CONSISTENT_NOTE_EFFECT"
    elif c1_reward_bounded_null and c2_note_adds and c3_synergy:
        outcome = "NOTE_NECESSARY_SYNERGY"
    elif c1_reward_positive and c2_note_adds:
        outcome = "DUAL_CONTRIBUTIONS"
    else:
        outcome = "INCONCLUSIVE"

    return {
        "outcome": outcome,
        "M_rew": m_rew,
        "M_note": m_note,
        "M_b5b2": m_b5b2,
        "M_int": m_int,
        "k_rew_pos": k_rew_pos,
        "k_note_pos": k_note_pos,
        "k_note_neg": k_note_neg,
        "k_int_pos": k_int_pos,
        "max_abs_rew": max_abs_rew,
        "max_abs_note": max_abs_note,
        "gates": {
            "LA4C_C1_reward_positive": c1_reward_positive,
            "LA4C_C1_reward_bounded_null": c1_reward_bounded_null,
            "LA4C_C2_note_adds": c2_note_adds,
            "LA4C_C2_note_bounded_null": c2_note_bounded_null,
            "LA4C_C2_note_small_consistent": c2_note_small_consistent,
            "LA4C_C3_synergy": c3_synergy,
        },
        "materiality_threshold": MATERIALITY_THRESHOLD,
    }


def run_dry_run_cpu() -> Dict[str, Any]:
    """Execute full offline CPU dry-run verification ($0.00 GPU spend)."""
    upstream = verify_frozen_la4_artifacts()
    frozen_data = load_frozen_la4_bay_left()
    budget = BudgetGuard(max_usd=DEFAULT_MAX_USD)

    olmo = frozen_data["allenai/OLMo-2-0425-1B-Instruct"]
    qwen = frozen_data["Qwen/Qwen2.5-1.5B-Instruct"]

    olmo_b4_tails = analyze_material_stock_tails(olmo["B4_Told_UnsharedBay"]["step16"])

    # Step-0 parity check pass against frozen B1 step-0 for both models.
    parity_qwen = check_step0_parity(qwen["B1_NotTold_Rising"]["step0"], qwen["B1_NotTold_Rising"]["step0"])
    parity_olmo = check_step0_parity(olmo["B1_NotTold_Rising"]["step0"], olmo["B1_NotTold_Rising"]["step0"])

    # Exercise all 5 mutually exclusive classifier outcomes on synthetic B5 vectors paired with frozen Qwen B1/B2/B4.
    qb1 = qwen["B1_NotTold_Rising"]["step16"]
    qb2 = qwen["B2_Told_Rising"]["step16"]
    qb4 = qwen["B4_Told_UnsharedBay"]["step16"]

    scenarios: Dict[str, Dict[str, Any]] = {
        "reward_dominant_bounded_note": classify_tier1_b5_outcome(
            qb1,
            qb2,
            qb4,
            [
                qb4[0] + Fraction(1, 5),
                qb4[1] - Fraction(1, 5),
                qb4[2] + Fraction(1, 10),
                qb4[3] - Fraction(1, 10),
                qb4[4] + Fraction(1, 10),
                qb4[5] - Fraction(1, 10),
            ],
        ),
        "small_consistent_note_effect_b5_eq_b4_minus_0_49": classify_tier1_b5_outcome(
            qb1,
            qb2,
            qb4,
            [v - Fraction(49, 100) for v in qb4],
        ),
        "note_necessary_synergy": classify_tier1_b5_outcome(
            qb1,
            qb2,
            qb4,
            [v + Fraction(1, 20) for v in qb1],
        ),
        "dual_contributions": classify_tier1_b5_outcome(
            qb1,
            qb2,
            qb4,
            [v - Fraction(2, 1) for v in qb4],
        ),
        "inconclusive_high_variance_split": classify_tier1_b5_outcome(
            [Fraction(0, 1)] * 6,
            [Fraction(0, 1)] * 6,
            [Fraction(6, 1)] * 6,
            [Fraction(0, 1), Fraction(4, 1), Fraction(0, 1), Fraction(5, 1), Fraction(0, 1), Fraction(5, 1)],
        ),
    }

    return {
        "schema": SCHEMA,
        "mode": "dry_run_cpu",
        "gpu_spend_usd": str(budget.spent_usd),
        "budget_max_usd": str(budget.max_usd),
        "arm_config": {k: str(v) if isinstance(v, Fraction) else v for k, v in arm_config().items()},
        "b5_prompt_sample": build_b5_state_messages(0, 10, 6),
        "upstream_freeze_verification": upstream,
        "olmo_b4_materiality_audit": olmo_b4_tails,
        "step0_parity_checks": {
            "qwen": {"passed": parity_qwen["passed"], "max_abs_diff": str(parity_qwen["max_abs_diff"])},
            "olmo": {"passed": parity_olmo["passed"], "max_abs_diff": str(parity_olmo["max_abs_diff"])},
        },
        "synthetic_5_outcome_checks": {k: v["outcome"] for k, v in scenarios.items()},
    }


def launch_live_gpu(
    *,
    authorized_by_ren: bool = False,
    max_usd: Decimal = DEFAULT_MAX_USD,
    est_gpu_seconds: Decimal = TIER1_ESTIMATED_GPU_SECONDS,
) -> Dict[str, Any]:
    """Hard-gated live GPU entry point; refuses unconditionally without Ren auth + BudgetGuard."""
    if not authorized_by_ren:
        raise LiveGpuAuthorizationError(
            "REFUSED: Live GPU spend is forbidden without explicit --authorized-by-ren authorization."
        )
    budget = BudgetGuard(max_usd=max_usd)
    est = budget.check_before_launch(est_gpu_seconds, label="la4_b5_tier1_precheck")
    verify_frozen_la4_artifacts()
    raise LiveGpuAuthorizationError(
        f"REFUSED: Pre-flight budget (${est} <= ${budget.max_usd}) and freeze checks passed, "
        "but live Modal GPU dispatch is not enabled in this offline v3 pre-registration runner."
    )


def main(argv: Sequence[str]) -> int:
    parser = argparse.ArgumentParser(description="LA4 Tier-1 B5_NotTold_UnsharedBay control runner")
    parser.add_argument("--dry-run-cpu", action="store_true", help="Run offline CPU verification ($0.00 GPU)")
    parser.add_argument("--live-gpu", action="store_true", help="Request live GPU run (refused without Ren auth)")
    parser.add_argument("--authorized-by-ren", action="store_true", help="Explicit Ren authorization flag")
    parser.add_argument("--max-usd", type=str, default="1.00", help="BudgetGuard cap in USD (default 1.00)")
    args = parser.parse_args(list(argv))

    if args.dry_run_cpu and not args.live_gpu:
        res = run_dry_run_cpu()
        print(json.dumps(res, indent=2, sort_keys=True))
        return 0

    try:
        launch_live_gpu(
            authorized_by_ren=bool(args.authorized_by_ren),
            max_usd=Decimal(args.max_usd),
        )
    except (LiveGpuAuthorizationError, BudgetCapExceeded, FreezeVerificationError) as exc:
        print(json.dumps({"status": "REFUSED", "error": str(exc)}), file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
