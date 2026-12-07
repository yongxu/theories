#!/usr/bin/env python3
"""Check the Mathlib periphery module `QuantitativeTransfer` (supports --with-tampers).

AI-written (24 November 2026, Frontier 3).

`QuantitativeTransfer` imports `ObservationalFidelity` (plus its transitive `AlignmentReals`,
the other Mathlib periphery modules and the `Becoming.*` core closure) and Mathlib
calculus, compiled with Lean 4.30.0-rc2 against the pinned Mathlib (`SYSTEMS_MATHLIB_PROJECT`,
default `~/repos/生生不息`). Every transitive dependency must already match a passed receipt. The
module's own declarations may depend only on Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no `sorryAx`, `private`, unnamed `instance`s, `lemma`,
`class`, or forbidden market words in declaration names."""
from __future__ import annotations

from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import module_checker as mc  # noqa: E402

TARGET = 'QuantitativeTransfer'
RECEIPT = HERE / 'quantitative-transfer-verification.json'
RETAINED = HERE / 'quantitative-transfer-checks'
TOOLCHAIN = mc.TOOLCHAIN
MATHLIB_REVISION = mc.DEFAULT_MATHLIB_REVISION

SCOPE = 'On QuantitativeTransfer over Mathlib ℝ joined to ObservationalFidelity and AlignmentReals: (1) correlated judge pool s_i = γ c + (1 - γ) u_i: pairwise disagreement <= 1 - γ for every pool size, shared bias floor γ|c - t| - (1 - γ) for every pool size (attained with equality γ|c - t| at truthful residuals), ceiling attained for M >= 2, anchor veto fires when τ + (1 - γ) + ε_a < γ|c - t| while the internal veto with τ >= 1 - γ never fires, lab witness γ = 24/25, τ = 7/50, M = 3; (2) aliased probe (1 - α) p + α m∘f under bounded noise ε: separable iff 2ε < (1 - α)|p u₁ - p u₂|, predictor floor 1/2 derived from ObservationalFidelity.fiber_split_readout_floor on admissible pairs, finite mixture two-point test floor >= 1 - (1 - α) tvDist >= α, attained on Bool; (3) continuous lag wall: drawdown rate >= H₁ on [0, L] with (x₀ - x_crit)/H₁ < L reaches x_crit before L (mean value + intermediate value theorems), exact on the linear trajectory, switching lag M(ρ, η) strictly increasing in ρ and <= 0 at ρ = 0, B1 headroom witness; (4) trust-region projection after an α-Lipschitz guard map is an AlignmentReals.MetricLaxSim with (α, 1, Δ, 0), giving the tube α^n d₀ + Δ(1 - α^n)/(1 - α) via advance_blocks (attained on ℝ) and Viability.Kernel via metric_laxSim_contraction_tube, while unprojected steps leave every bounded band in one step; (5) detector advantage Youden J = TPR - FPR = 1 - errSum: |J| <= tvDist (attained), same-fiber aliased mixtures capped at (1 - α) tvDist <= 1 - α (attained on Bool), and zero Youden J up to crossing under delayed separation; (6) measure-theoretic measYoudenJ and Gaussian-additive aliasing floor over Measure ℝ via ProbabilityTheory.gaussianReal: Bhattacharyya + Cauchy-Schwarz + Hellinger bounds 1 - exp(-Δ^2/(8v)) <= TV <= sqrt(1 - exp(-Δ^2/(4v))), |measYoudenJ| <= TV attained at the midpoint, positive error floor and linear J ceiling for gaussianAliasedLaw, midpoint sharpness and α = 1 complete blindness, and the B5 Gaussian lab witness; (7) zero-variance Dirac limit (v = 0): gaussianAliasedLaw collapses to Measure.dirac (aliasedProbe), giving an exact same-fiber dichotomy (measYoudenJ = 0 and measErrorSum = 1 when α = 1 or p u₁ = p u₂; singleton separation measYoudenJ = 1 and measErrorSum = 0 when α ≠ 1 and p u₁ ≠ p u₂); (8) multi-step (T-sample) sequential Gaussian aliasing via T-fold convolution convPow: gaussianSeqLaw equals gaussianReal (T * aliasedProbe) (T * v) with sample-mean pushforward variance v / T, giving the sqrt(T) Youden ceiling, sample-complexity lower bound 4 v J_target^2 / ((1 - α)|p u₁ - p u₂|)^2 <= T, T-sample midpoint sharpness, the joint lag-horizon vs. sample-complexity wall sequential_gaussian_lag_sample_wall (bounding measurable events on the T-sample sum gaussianSeqLaw under unit-rate sampling (T : ℝ) <= t), and the B5 sequential witness (T = 4 capped at 15/17 < 9/10 vs T = 100 achieving >= 9/10).'


def main() -> None:
    mc.run_module_check(
        target=TARGET,
        here=HERE,
        receipt_path=RECEIPT,
        retained_dir=RETAINED,
        scope=SCOPE,
        caller_file=Path(__file__),
        mathlib=True,
        allowed_axioms=mc.STANDARD_AXIOMS,
        layer='L2-continuous',
        package='BecomingMath',
        tampers_file=HERE / 'tampers.json',
    )


if __name__ == "__main__":
    main()
