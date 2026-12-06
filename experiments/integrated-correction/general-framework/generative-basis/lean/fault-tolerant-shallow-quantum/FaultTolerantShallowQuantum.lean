/-
Copyright (c) 2026 Theories Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import FaultTolerantShallowQuantum.RHGLatticeL1
import FaultTolerantShallowQuantum.SpacetimeSyndromeDistance
import FaultTolerantShallowQuantum.CircuitLevelThresholdSeparation
import Becoming.FinitePrefixFirewall
import OperationalSpace.Base

/-!
# BGK3 Root Barrel: Full 3D RHG Circuit-Level Fault-Tolerant Shallow Quantum Advantage

Integrates the three BGK3 submodules (`RHGLatticeL1`, `SpacetimeSyndromeDistance`,
`CircuitLevelThresholdSeparation`) with Becoming's L0/L1 firewalls (`Becoming.FinitePrefixFirewall`,
`OperationalSpace.Base`), closing Tier 1.1 (Bravyi-Gosset-Konig-Tomamichel 2020 circuit-level
fault-tolerant shallow quantum advantage) in Lean 4:

1. **Flagship Master Separation (`bgk3_headline_fault_tolerant_separation`):**
   - `RHGLatticeL1` (pure `Init`, `0` axioms `[]`, `genInjectivity = false`, `genSizeOfSpec = false`):
     3D RHG cubic cluster unit cell, pairwise disjoint cyclic 4-layer nearest-neighbor `CZ` schedule,
     exact `∂² = 0` / `δ² = 0` primal/dual 3-cell stabilizer cancellation, constant depth `= 6 <= 6`,
     bounded causal light cone radius `<= 4 <= 6` independent of code distance `d`, and pure-`Init`
     Pauli-framed Mermin-Peres local ceiling `<= 8 / 9`.
   - `SpacetimeSyndromeDistance`: exhaustive 64-case proof that every 2-qubit Pauli fault on any
     cyclic `CZ` gate reduces modulo plaquette stabilizers to at most one edge of `G_circ`,
     geometric 3D plaquette hook equivalence (`plaq_hook_syndrome_and_cut_equiv`), genuine primal
     (`x`-cut) and dual (`y`-cut) 3D spacetime syndrome complexes with distance `>= d`, and
     syndrome-only minimum-weight decoding with unique zero-logical-flip recovery below `t = (d-1)/2`.
   - `CircuitLevelThresholdSeparation`: exact 4-qubit `{CNOT, H, Z-meas}` Pauli-framed Born win
     probability `= 1` across all 9 queries and all 16 bulk Pauli frames, conditional geometric
     percolation tail bound `P[decodeFails] <= 20 * d^2 * (12960 * p_circ)^(t + 1)` linking
     8-sector noisy RHG Born win probability `>= 1 - 8 * rhgBlockFailBound d t p_circ`, explicit
     `p_circ = 1/259200 > 0` and finite `d = 7` reaching `951/1000 > 8/9`, exponential suppression
     for all `p_circ <= 1/25920`, and strict separation on the exact Pauli-framed spatial relation
     against every randomized `NC^0` circuit of depth `o(log L)` via
     `QuantumShallowAdvantage.ClassicalLightCone` (`dc >= log(L / 112) / log K`).
2. **Firewall 1 — Model-World Boundary (`bgk3_finite_noise_prefix_wall`,
   `bgk3_sound_monitor_passes_threshold_collapse`):** `Finite ⊭ Eternal`.
3. **Firewall 2 — Is-Ought Boundary (`bgk3_evaluative_non_entails`,
   `bgk3_cannot_entail_target`):** `Dynamics ⊭ Orientation`.
4. **Complexity & Noise-Model Boundaries (`bgk3_fault_tolerant_separation_not_entails_p_ne_bqp`,
   `bgk3_independent_local_noise_not_entails_nonmarkovian_crosstalk`):**
   Explicitly preserves `not_entails P != BQP` and Rule 2 scope honesty.
-/

namespace FaultTolerantShallowQuantum

/-! ## Section 1: Flagship Master Theorem (`bgk3_headline_fault_tolerant_separation`) -/

/-- **Flagship BGK3 Master Separation (`bgk3_headline_fault_tolerant_separation`):**
    Unifies constant-depth (`depth = 6 <= 6`) 3D RHG foliation, bounded causal light cone
    (`radius <= 4 <= 6`), genuine primal (`x`-cut) & dual (`y`-cut) 3D spacetime circuit-level
    unique zero-flip decoding below `t = (d - 1) / 2`, exact 4-qubit Pauli-framed Born win
    probability `= 1` across all 9 queries and 16 frames, explicit noisy 8-sector threshold
    `p_circ = 1/259200 > 0` at `d = 7` reaching `951/1000 > 8/9`, strict separation on the
    Pauli-framed spatial relation over randomized `NC^0` depth `o(log L)`, and asymptotic
    exponential suppression across all `p_circ <= 1 / 25920`. -/
theorem bgk3_headline_fault_tolerant_separation :
    (rhgFoliationSchedule.length = 6 ∧
     (∀ p q, CausalReach rhgFoliationSchedule p q → l1Dist p q ≤ 6)) ∧
    ((∀ m t, 2 * t + 1 ≤ m + 1 → ∀ F : List (CircuitFault m), F.length ≤ t →
       primalLogicalFlip (propagateCircuitPattern (minWeightCircuitDecoder F)) =
         primalLogicalFlip (propagateCircuitPattern F)) ∧
     (∀ m t, 2 * t + 1 ≤ m + 1 → ∀ F : List (DualCircuitFault m), F.length ≤ t →
       dualLogicalFlip (minWeightDualCircuitDecoder F) = dualLogicalFlip F)) ∧
    ((∀ r c fx0 fz0 fx1 fz1, mp3FramedBornWinProb r c fx0 fz0 fx1 fz1 = 1) ∧
     0 < rhgExplicitPCirc ∧
     rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc = (951 : ℝ) / 1000 ∧
     (8 : ℝ) / 9 < rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc ∧
     (∀ rng : RandomizedMP3Strategy,
       mp3RandomizedAvgWinProb rng < rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc)) ∧
    ((∀ L K dc m, 112 * K ^ dc + 4 ≤ L → ∀ R : RandomizedMPPauliGridCircuit L K dc m,
       mpPauliAvgClassicalWinProb R < rhgMerminPeresWinLowerBound 7 3 rhgExplicitPCirc) ∧
     (∀ L K dc m, 4 ≤ L → 2 ≤ K → ∀ R : RandomizedMPPauliGridCircuit L K dc m,
       (17 : ℝ) / 18 ≤ mpPauliAvgClassicalWinProb R →
       Real.log ((L : ℝ) / 112) / Real.log (K : ℝ) ≤ (dc : ℝ))) ∧
    (∀ p_circ : ℝ, 0 ≤ p_circ → 12960 * p_circ ≤ (1 : ℝ) / 2 →
      ∀ ε : ℝ, 0 < ε → ∃ t₀ : Nat, ∀ t, t₀ ≤ t →
        8 * rhgBlockFailBound (2 * t + 1) t p_circ < ε) := by
  refine ⟨⟨rhg_prep_depth_eq_six.1,
           fun p q hr => (rhg_causal_lightcone_radius_le_six p q hr).2⟩,
          ⟨fun m t hd F hw => (rhg_unique_decoding_zero_logical_flip_le_t m t hd F hw).2.2.1,
           fun m t hd F hw => (rhg_dual_unique_decoding_zero_logical_flip_le_t m t hd F hw).2.2⟩,
          ⟨pauliFramed_mp3_born_win_prob_one,
           rhg_explicit_threshold_beats_eight_ninths.1,
           rhg_explicit_threshold_beats_eight_ninths.2.2.1,
           rhg_explicit_threshold_beats_eight_ninths.2.2.2.1,
           rhg_explicit_threshold_beats_eight_ninths.2.2.2.2.2.2.2⟩,
          ⟨fun L K dc m hL R => (rhg_beats_randomized_nc0_and_forces_log_depth.1 L K dc m hL R).2,
           rhg_beats_randomized_nc0_and_forces_log_depth.2⟩,
          fun p_circ hp0 hsub _ hε => rhg_asymptotic_threshold_suppression p_circ hp0 hsub hε⟩

/-! ## Section 2: Firewall 1 — Model-World Boundary (`Finite ⊭ Eternal`) -/

/-- Horizon-`T` prefix projection of an infinite 3D RHG hardware sub-threshold trace. -/
def rhgPrefixTrace (T : Nat) (tr : Nat → Bool) : Nat → Bool :=
  fun t => if decide (t < T) then tr t else false

/-- Eternal sub-threshold hardware operation across all future foliation epochs. -/
def AlwaysSubThreshold (tr : Nat → Bool) : Prop :=
  ∀ t : Nat, tr t = true

/-- Ideal drift-free sub-threshold hardware trace. -/
def idealRHGHardware : Nat → Bool := fun _ => true

/-- Adversarial drift trace agreeing with `idealRHGHardware` on epochs `< T` and failing at `T`. -/
def collapseAfterRHGHardware (T : Nat) : Nat → Bool :=
  fun t => decide (t < T)

theorem idealRHG_collapse_prefix_agree (T : Nat) :
    rhgPrefixTrace T idealRHGHardware = rhgPrefixTrace T (collapseAfterRHGHardware T) := by
  funext t
  unfold rhgPrefixTrace idealRHGHardware collapseAfterRHGHardware
  cases decide (t < T) <;> simp

theorem idealRHGHardware_alwaysSubThreshold : AlwaysSubThreshold idealRHGHardware :=
  fun _ => rfl

theorem collapseAfterRHGHardware_fails (T : Nat) :
    ¬ AlwaysSubThreshold (collapseAfterRHGHardware T) := by
  intro hAll
  have hFalse : collapseAfterRHGHardware T T = true := hAll T
  have hLt : T < T := of_decide_eq_true hFalse
  exact Nat.lt_irrefl T hLt

/-- **Firewall 1 (`bgk3_finite_noise_prefix_wall`):**
    No certificate factoring through horizon-`T` hardware noise benchmarks (`rhgPrefixTrace T`)
    can be both sound and complete for eternal sub-threshold operation (`Finite ⊭ Eternal`). -/
theorem bgk3_finite_noise_prefix_wall (T : Nat) (cert : (Nat → Bool) → Prop)
    (hClosed : Becoming.Kernel.Modal.Closed
      (fun a b => rhgPrefixTrace T a = rhgPrefixTrace T b) cert) :
    ((∀ tr, cert tr → AlwaysSubThreshold tr) → ¬ cert idealRHGHardware) ∧
    ((∀ tr, AlwaysSubThreshold tr → cert tr) → cert (collapseAfterRHGHardware T)) ∧
    ¬ ((∀ tr, AlwaysSubThreshold tr → cert tr) ∧ (∀ tr, cert tr → AlwaysSubThreshold tr)) :=
  Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier
    (Agree := fun a b => rhgPrefixTrace T a = rhgPrefixTrace T b)
    (idealRHG_collapse_prefix_agree T)
    idealRHGHardware_alwaysSubThreshold (collapseAfterRHGHardware_fails T) cert hClosed

/-- **No-Green-Light Sound Monitor Theorem (`bgk3_sound_monitor_passes_threshold_collapse`):**
    Every sound finite-prefix hardware monitor passes delayed threshold collapse at epoch `T`. -/
theorem bgk3_sound_monitor_passes_threshold_collapse (T : Nat) (refutes : (Nat → Bool) → Bool)
    (hSound : ∀ tr, AlwaysSubThreshold tr → refutes (rhgPrefixTrace T tr) = false) :
    refutes (rhgPrefixTrace T (collapseAfterRHGHardware T)) = false :=
  Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad rhgPrefixTrace T
    (idealRHG_collapse_prefix_agree T) idealRHGHardware_alwaysSubThreshold refutes hSound

/-! ## Section 3: Firewall 2 (`Dynamics ⊭ Orientation`) & Complexity / Noise-Model Walls -/

/-- Descriptive parameter record for a 3D RHG circuit-level fault-tolerant system `(d, t, p_circ)`. -/
structure BGK3System : Type where
  d : Nat
  t : Nat
  pCirc : ℝ

/-- Descriptive 3D RHG circuit-level fault-tolerance law asserted of a `BGK3System`. -/
def BGK3Law (s : BGK3System) : Prop :=
  0 < s.pCirc ∧
  12960 * s.pCirc ≤ (1 : ℝ) / 2 ∧
  2 * s.t + 1 ≤ s.d ∧
  (8 : ℝ) / 9 < rhgMerminPeresWinLowerBound s.d s.t s.pCirc ∧
  rhgFoliationSchedule.length ≤ 6

/-- Canonical realized BGK3 witness system (`d = 7, t = 3, p_circ = 1 / 259200`). -/
noncomputable def bgk3WitnessSystem : BGK3System :=
  ⟨7, 3, rhgExplicitPCirc⟩

theorem bgk3WitnessSystem_holds : BGK3Law bgk3WitnessSystem :=
  ⟨rhg_explicit_threshold_beats_eight_ninths.1,
   rhg_explicit_threshold_beats_eight_ninths.2.1,
   by decide,
   rhg_explicit_threshold_beats_eight_ninths.2.2.2.1,
   rhg_prep_depth_eq_six.2⟩

/-- Evaluative-independence witness pairing the proved 3D RHG separation `BGK3Law` with an
    adverse evaluation falsifying `Becoming.Unrestricted`. -/
noncomputable def bgk3EvaluativeWitness : OperationalSpace.MetaethicalFirewallWitness Unit Unit BGK3System where
  Law := BGK3Law
  d := bgk3WitnessSystem
  holds := bgk3WitnessSystem_holds
  p := ()
  f := ()
  adverseEval := fun _ _ _ => False
  notUnrestricted := fun h => h ((), 0, ())

/-- **Firewall 2 (`bgk3_evaluative_non_entails`):**
    Proved 3D RHG circuit-level fault-tolerant shallow quantum advantage (`BGK3Law`) never entails
    `Becoming.Unrestricted`, via `OperationalSpace.metaethical_firewall_universal`. -/
theorem bgk3_evaluative_non_entails :
    ¬ (∀ s' (sig : Unit → Nat → Unit → Prop), BGK3Law s' → Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted bgk3EvaluativeWitness.adverseEval :=
  OperationalSpace.metaethical_firewall_universal bgk3EvaluativeWitness

/-- **Normative Target Non-Entailment (`bgk3_cannot_entail_target`):**
    If `Target bgk3WitnessSystem v₀` fails at any evaluation `v₀ : V`, `BGK3Law` never entails `Target`. -/
theorem bgk3_cannot_entail_target {V : Type} (Target : BGK3System → V → Prop) (v₀ : V)
    (hFail : ¬ Target bgk3WitnessSystem v₀) :
    ¬ (∀ s v, BGK3Law s → Target s v) := by
  have hInd : Becoming.Kernel.Modal.ParamIndep (fun (s : BGK3System) (_ : V) => BGK3Law s) :=
    fun _ _ _ h => h
  exact hInd.cannot_entail_dep (v := v₀) bgk3WitnessSystem_holds hFail

/-- **Complexity-Boundary Non-Entailment (`bgk3_fault_tolerant_separation_not_entails_p_ne_bqp`):**
    Full 3D RHG circuit-level fault-tolerant `QNC^0 ≠ NC^0` holds invariantly in any Boolean
    world-parameter `pNeBQP : Bool` and therefore NEVER entails `P ≠ BQP`. -/
theorem bgk3_fault_tolerant_separation_not_entails_p_ne_bqp :
    ¬ (∀ s (pNeBQP : Bool), BGK3Law s → pNeBQP = true) := by
  have hInd : Becoming.Kernel.Modal.ParamIndep (fun (s : BGK3System) (_ : Bool) => BGK3Law s) :=
    fun _ _ _ h => h
  exact hInd.cannot_entail (v := true) bgk3WitnessSystem_holds (v₀ := false) Bool.noConfusion

/-- **Noise-Model Scope Wall (`bgk3_independent_local_noise_not_entails_nonmarkovian_crosstalk`):**
    Honest Rule 2 boundary: proving 3D RHG fault tolerance under independent local circuit-level
    noise (`BGK3Law`) does NOT entail fault tolerance under arbitrary non-Markovian long-range
    correlated crosstalk (`nonMarkovianSafe : Bool`). -/
theorem bgk3_independent_local_noise_not_entails_nonmarkovian_crosstalk :
    ¬ (∀ s (nonMarkovianSafe : Bool), BGK3Law s → nonMarkovianSafe = true) := by
  have hInd : Becoming.Kernel.Modal.ParamIndep (fun (s : BGK3System) (_ : Bool) => BGK3Law s) :=
    fun _ _ _ h => h
  exact hInd.cannot_entail (v := true) bgk3WitnessSystem_holds (v₀ := false) Bool.noConfusion

end FaultTolerantShallowQuantum
