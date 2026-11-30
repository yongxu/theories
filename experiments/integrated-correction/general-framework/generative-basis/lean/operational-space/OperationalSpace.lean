import OperationalSpace.RealScale
import OperationalSpace.Base
import OperationalSpace.Classicality
import OperationalSpace.PureMarginalFactorization
import OperationalSpace.CommutingBroadcast
import OperationalSpace.DonskerVaradhan
import OperationalSpace.WillemsDissipative
import OperationalSpace.Models.ClassicalL2
import OperationalSpace.Models.QuantumL3
import OperationalSpace.FourQuadrants
import OperationalSpace.DPIAsDissipation
import OperationalSpace.RelativeEntropyDPI

/-!
# Core Kernel II — Operational State-Effect Space, Sister Models & Unified cross-layer conjunction (`OperationalSpace`)

Core Kernel II, 29 November 2026. Root umbrella module importing all twelve modules of
Core Kernel II (`OperationalSpace.*`) with zero upward imports into `UniversalKernel.*`: the nine
listed below, `OperationalSpace.RealScale` (the reals as one kernel ordered scale,
`OperationalSpace.realOrderedScale`, used by `Base` and `WillemsDissipative`), and two
joins between its parts: `OperationalSpace.DPIAsDissipation` (a channel acting on a pair of states
is a zero-supply dissipative system, so the base-norm data-processing inequality is Willems'
sublevel invariance) and `OperationalSpace.RelativeEntropyDPI` (relative entropy does not rise
under coarse-graining or a row-stochastic kernel, from the Donsker–Varadhan bound). The nine:

1. `OperationalSpace.Base` — Tier 0b real distinguishability, contractive tubes, Firewall 2,
   `BaseNormSpace`, convex contraction, separation counterexample, and 5-line universal base-norm DPI.
2. `OperationalSpace.Classicality` — 100% matrix-free effects, Helstrom bound, instruments,
   information-disturbance, bipartite composites, universal separable CHSH `≤ 2`, and universal
   DPI-driven no-broadcasting obstruction.
3. `OperationalSpace.PureMarginalFactorization` — elementary finite-dimensional pure-marginal
   factorization and the obstruction to broadcasting two faithful qubit mixtures.
4. `OperationalSpace.DonskerVaradhan` — single-parameter `θ ∈ (0, ∞]` risk-sensitive variational
   duality unifying `θ → 0⁺` expected loss, `θ = 1` Bayesian free energy, and `θ → +∞` `L1` `totalBurden`.
5. `OperationalSpace.WillemsDissipative` — relational/deterministic Willems dissipativity,
   arbitrary cyclic feedback networks, division-free quadratic small-gain with sharp escape
   counterexample, and discrete `Nat` reserve-headroom bridge.
6. `OperationalSpace.Models.ClassicalL2` — Model A: finite classical probability, direct `L2`
   TV-DPI from `baseDist_dpi`, and all four Tier +1 classicality properties holding.
7. `OperationalSpace.Models.QuantumL3` — Model B: finite-dimensional quantum operator algebra,
   direct `L3` trace-distance DPI from `baseDist_dpi`, all four Tier +1 breaks, and `L3 → L2`
   commutative isometric recovery.
8. `OperationalSpace.FourQuadrants` — extensible `LayerRow` schema and the conjunction of
   the four separately proved quadrant theorems (`four_quadrants_hold`).

9. `OperationalSpace.CommutingBroadcast` — simultaneous spectral decomposition and a Kraus channel
   reproducing both marginals of each commuting density matrix.

Exposes the top-level master synthesis `OperationalSpace.core_kernel_ii_master_synthesis`.

All declarations are named and non-private, use no `lemma`, `class`, `opaque`, `sorry`, `admit`,
`axiom`, `unsafe`, `native_decide`, or unnamed `instance`, contain zero disallowed market words,
and depend only on Lean's three standard axioms via Mathlib.
-/

namespace OperationalSpace

/-- **Core Kernel II Master Synthesis (`core_kernel_ii_master_synthesis`):**
Top-level umbrella theorem uniting:
1. All four quadrants of `FourQuadrants.four_quadrants_hold` (Universal `L0`–`L3`, Classical `L2`
   + Donsker–Varadhan, Quantum `L3` non-commutative breaks, and exact downward recovery + boundaries),
2. The extensible `FourQuadrants.coreKernelRow.Holds` witness,
3. Separation of both sister models (`classical_isSeparated`, `quantum_isSeparated`),
4. Sharp non-vacuity and threshold witnesses: Willems small-gain escape at `γ₁ * γ₂ = 2 > 1`
   (`Willems.small_gain_gt_one_escapes`) and orthogonal quantum state broadcasting
   (`Quantum.zBasisBroadcast_broadcasts_orthogonal_pair`). -/
theorem core_kernel_ii_master_synthesis :
    (FourQuadrants.QuadrantIUniversal ∧
      FourQuadrants.QuadrantIIClassical ∧
      FourQuadrants.QuadrantIIIQuantum ∧
      FourQuadrants.QuadrantIVRecovery) ∧
    FourQuadrants.coreKernelRow.Holds ∧
    (∀ (U : Type) [Fintype U], (Models.ClassicalL2.classicalBaseNormSpace U).IsSeparated) ∧
    (∀ (n : Type) [Fintype n] [DecidableEq n],
      (Models.QuantumL3.quantumBaseNormSpace n).IsSeparated) ∧
    (∀ {x₀ : ℝ × ℝ}, x₀ ≠ (0, 0) → ∀ R : ℝ,
      (∃ (n : Nat) (x' : ℝ × ℝ),
        Becoming.Reach (Willems.crossFeedbackProcess Willems.escapeComp₁ Willems.escapeComp₂)
          x₀ x' ∧
        x' = (Willems.escapeRun x₀).state n ∧
        R < Willems.smallGainStorage Willems.escapeComp₁ Willems.escapeComp₂ 2 1 x') ∧
      ¬ Becoming.Viability.Kernel
          (Willems.crossFeedbackProcess Willems.escapeComp₁ Willems.escapeComp₂)
          (fun x => Willems.smallGainStorage Willems.escapeComp₁ Willems.escapeComp₂ 2 1 x ≤ R)
          x₀) ∧
    (Quantum.partialTraceRightDensity
        (Quantum.zBasisBroadcastChannel.applyDensity Quantum.zeroQubit) = Quantum.zeroQubit ∧
      Quantum.partialTraceLeftDensity
        (Quantum.zBasisBroadcastChannel.applyDensity Quantum.zeroQubit) = Quantum.zeroQubit ∧
      Quantum.partialTraceRightDensity
        (Quantum.zBasisBroadcastChannel.applyDensity QuantumOperatorLayer.ket1State) =
        QuantumOperatorLayer.ket1State ∧
      Quantum.partialTraceLeftDensity
        (Quantum.zBasisBroadcastChannel.applyDensity QuantumOperatorLayer.ket1State) =
        QuantumOperatorLayer.ket1State) :=
  ⟨FourQuadrants.four_quadrants_hold,
   FourQuadrants.coreKernelRow_holds,
   fun U => Models.ClassicalL2.classical_isSeparated U,
   fun n => Models.QuantumL3.quantum_isSeparated n,
   fun hx₀ R => Willems.small_gain_gt_one_escapes hx₀ R,
   Quantum.zBasisBroadcast_broadcasts_orthogonal_pair⟩

end OperationalSpace
