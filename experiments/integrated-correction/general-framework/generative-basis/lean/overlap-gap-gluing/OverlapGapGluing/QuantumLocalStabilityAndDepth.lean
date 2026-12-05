import Mathlib.Tactic
import QuantumOperatorLayer.BellBlindness
import CompositionalDepth.KarchmerWigderson
import OverlapGapGluing.LocalGlobalGluing
import OverlapGapGluing.OverlapGapCore

/-!
# Local quantum readouts on overlap-gapped paths, and the depth horizon
(`OverlapGapGluing.QuantumLocalStabilityAndDepth`)

**Question.** Does the overlap-gap wall of `OverlapGapCore` also hold for a quantum readout,
where the solver's output is read off single-qubit expectation values, as long as each step of
the path moves those values only inside a bounded causal cone?

**Result.**

1. `LocalQuantumReadout` records a profile of single-qubit expectations `expVal s i ∈ [-1, 1]`
   along an interpolation path, with a causal cone of at most `B` qubits per step: off a listed set
   of at most `B` positions the expectation values do not move.
   - `l1Diff_le_of_agree_outside`: two `[-1, 1]` profiles agreeing off a list differ in `ℓ₁` by at
     most `2 * length`.
   - `local_quantum_readout_l1_stable`: each step moves the profile by at most `2 * B` in `ℓ₁`.
   - `local_quantum_rounded_agree_outside`, `local_quantum_rounded_step_stable`: threshold rounding
     `roundWord f i = decide (0 ≤ f i)` agrees off the same cone, so the rounded readout is step
     stable with step bound `B` (`IsStepStable`).
   - `local_quantum_rounded_hits_overlap_gap`: on a path with overlap gap `(lo, hi)` and
     `lo + B < hi`, a rounded readout that starts at overlap `≥ hi` and ends at overlap `≤ lo`
     outputs an invalid word at some step. This is `stable_evolution_hits_overlap_gap` applied to
     the rounded readout; nothing quantum beyond the cone premise is used.
2. Anchors to the two neighbouring layers.
   - `quantum_marginal_blindness_and_nonlocality_anchor` (`QuantumOperatorLayer`): the reduced
     state of `bellPhiPlus` on the first qubit is `(1/2) • 1`, its CHSH value is `2 * √2`, and every
     finite local hidden-variable model stays strictly below that value.
   - `compositional_depth_and_lightcone_regime_summary`, `parity_width_capped_by_depth_horizon`
     (`CompositionalDepth`): a De Morgan formula computing parity on `n ≥ 1` bits has at least
     `n * n` leaves and `n * n ≤ 2 ^ depth`, so a depth horizon `d` caps the parity width at
     `n * n ≤ 2 ^ d`.

**What is not proved here.** That an actual constant-depth circuit or a local QAOA run meets the
cone premise with a given `B` is a recognition, not a theorem of this module. The 2D
constant-depth quantum separation (`5` versus `Ω(L)`) is read beside this module and not restated;
these anchors only place the depth bound and the Bell facts next to the cone wall.
-/

namespace OverlapGapGluing

open scoped BigOperators

/-! ## 1. Bounded-cone local quantum readouts -/

/-- **A local quantum readout along a path.** Single-qubit expectation values in `[-1, 1]`; at each
step of the path, off a listed set of at most `B` positions (the causal cone of the step), the
expectation values stay the same. -/
structure LocalQuantumReadout (Inst : Type) (n B T : Nat) (I : InterpolationPath Inst T) where
  expVal : Inst → Fin n → ℝ
  bounded : ∀ s : Inst, ∀ i : Fin n, |expVal s i| ≤ 1
  cone : ∀ t : Nat, t < T → ∃ affected : List (Fin n), affected.length ≤ B ∧
    ∀ i : Fin n, i ∉ affected →
      expVal (I.step (clampFin T t)) i = expVal (I.step (clampFin T (t + 1))) i

/-- The `ℓ₁` distance between two real profiles on `n` positions. -/
noncomputable def l1Diff {n : Nat} (f g : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |f i - g i|

/-- Threshold rounding of a profile of `Z` expectations to a word: bit `i` is `true` exactly when
`0 ≤ f i`. -/
noncomputable def roundWord {n : Nat} (f : Fin n → ℝ) (i : Fin n) : Bool :=
  decide (0 ≤ f i)

/-- Two `[-1, 1]` profiles that agree off a list of positions differ in `ℓ₁` by at most twice the
list's length. -/
theorem l1Diff_le_of_agree_outside {n : Nat} (f g : Fin n → ℝ) (affected : List (Fin n))
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1)
    (hout : ∀ i : Fin n, i ∉ affected → f i = g i) :
    l1Diff f g ≤ 2 * (affected.length : ℝ) := by
  have hpt : ∀ i, |f i - g i| ≤ 2 := fun i => by
    obtain ⟨hf1, hf2⟩ := abs_le.mp (hf i)
    obtain ⟨hg1, hg2⟩ := abs_le.mp (hg i)
    rw [abs_le]
    constructor <;> linarith
  have hcompl : ∑ i ∈ affected.toFinsetᶜ, |f i - g i| = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [hout i (fun hm => Finset.mem_compl.mp hi (List.mem_toFinset.mpr hm)), sub_self,
        abs_zero]
  have hin : ∑ i ∈ affected.toFinset, |f i - g i| ≤ ∑ i ∈ affected.toFinset, (2 : ℝ) :=
    Finset.sum_le_sum fun i hi => And.left (And.intro (hpt i) hi)
  have hconst : ∑ i ∈ affected.toFinset, (2 : ℝ) = (affected.toFinset.card : ℝ) * 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (affected.toFinset.card : ℝ) ≤ (affected.length : ℝ) := by
    exact_mod_cast List.toFinset_card_le affected
  have hl1 : l1Diff f g =
      ∑ i ∈ affected.toFinset, |f i - g i| + ∑ i ∈ affected.toFinsetᶜ, |f i - g i| :=
    (Finset.sum_add_sum_compl affected.toFinset (fun i => |f i - g i|)).symm
  linarith

/-- **`ℓ₁` step stability of a bounded-cone readout.** Inside the cone each expectation moves by at
most `2`, outside it does not move, so each step moves the profile by at most `2 * B` in `ℓ₁`. -/
theorem local_quantum_readout_l1_stable {Inst : Type} {n B T : Nat}
    {I : InterpolationPath Inst T} (R : LocalQuantumReadout Inst n B T I) (t : Nat) (ht : t < T) :
    l1Diff (R.expVal (I.step (clampFin T t))) (R.expVal (I.step (clampFin T (t + 1)))) ≤
      2 * (B : ℝ) := by
  obtain ⟨affected, hlen, hout⟩ := R.cone t ht
  have h := l1Diff_le_of_agree_outside (R.expVal (I.step (clampFin T t)))
    (R.expVal (I.step (clampFin T (t + 1)))) affected
    (R.bounded (I.step (clampFin T t))) (R.bounded (I.step (clampFin T (t + 1)))) hout
  have hB : (affected.length : ℝ) ≤ (B : ℝ) := by exact_mod_cast hlen
  linarith

/-- The rounded readout agrees, at each step, off the same cone of at most `B` positions. -/
theorem local_quantum_rounded_agree_outside {Inst : Type} {n B T : Nat}
    {I : InterpolationPath Inst T} (R : LocalQuantumReadout Inst n B T I) (t : Nat) (ht : t < T) :
    ∃ affected : List (Fin n), affected.length ≤ B ∧
      StepAgreeOutside (roundWord (R.expVal (I.step (clampFin T t))))
        (roundWord (R.expVal (I.step (clampFin T (t + 1))))) affected := by
  obtain ⟨affected, hlen, hout⟩ := R.cone t ht
  refine ⟨affected, hlen, fun i hi => ?_⟩
  unfold roundWord
  rw [hout i hi]

/-- **The rounded readout is step stable with step bound `B`.** -/
theorem local_quantum_rounded_step_stable {Inst : Type} {n B T : Nat}
    {I : InterpolationPath Inst T} (R : LocalQuantumReadout Inst n B T I) :
    IsStepStable I (fun s => roundWord (R.expVal s)) B := by
  intro t ht
  obtain ⟨affected, hlen, hagree⟩ := local_quantum_rounded_agree_outside R t ht
  exact Nat.le_trans (hammingDist_le_of_agree_outside hagree) hlen

/-- **Bounded-cone rounded quantum readouts fall into the overlap gap.** On a path with overlap gap
`(lo, hi)` and `lo + B < hi`, a rounded readout whose overlap with `ref` starts at or above `hi`
and ends at or below `lo` outputs an invalid word at some step. -/
theorem local_quantum_rounded_hits_overlap_gap {Inst : Type} {n B T : Nat}
    {I : InterpolationPath Inst T} (sys : OGPSystem Inst n) (ref : Word n)
    (R : LocalQuantumReadout Inst n B T I) {lo hi : Nat}
    (hGap : HasOverlapGap sys I ref lo hi) (hBand : lo + B < hi)
    (hStart : hi ≤ overlapCount ref (roundWord (R.expVal (I.step ⟨0, Nat.zero_lt_succ T⟩))))
    (hEnd : overlapCount ref (roundWord (R.expVal (I.step ⟨T, Nat.lt_succ_self T⟩))) ≤ lo) :
    ∃ t : Fin (T + 1), ¬ sys.valid (I.step t) (roundWord (R.expVal (I.step t))) :=
  stable_evolution_hits_overlap_gap sys I ref (fun s => roundWord (R.expVal s)) hGap
    (local_quantum_rounded_step_stable R) hBand hStart hEnd

/-! ## 2. Anchors: marginal blindness with nonlocality, and the depth horizon -/

open QuantumOperatorLayer in
/-- **Marginal blindness beside nonlocality at one Bell state.** The reduced state of
`bellPhiPlus` on the first qubit is `(1/2) • 1` (the local view carries no trace of the
correlation), its CHSH value with the standard observables is `2 * √2`, and every finite local
hidden-variable model with `[-1, 1]` responses stays strictly below that value. -/
theorem quantum_marginal_blindness_and_nonlocality_anchor :
    partialTraceB bellPhiPlus.mat = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    (bellPhiPlus.mat * bellChshOp).trace.re = 2 * Real.sqrt 2 ∧
    ∀ (Λ : Type) [Fintype Λ] (p : ObservationalFidelity.FinDist Λ) (a₀ a₁ b₀ b₁ : Λ → ℝ),
      (∀ l, |a₀ l| ≤ 1) → (∀ l, |a₁ l| ≤ 1) → (∀ l, |b₀ l| ≤ 1) → (∀ l, |b₁ l| ≤ 1) →
      |∑ l : Λ, p.w l * (a₀ l * b₀ l + a₀ l * b₁ l + a₁ l * b₀ l - a₁ l * b₁ l)| <
        (bellPhiPlus.mat * bellChshOp).trace.re := by
  refine ⟨bell_local_marginals_blind_and_global_orthogonal.2.2.1,
    bell_chsh_eq_two_sqrt_two.1, ?_⟩
  intro Λ instΛ p a₀ a₁ b₀ b₁ ha₀ ha₁ hb₀ hb₁
  exact lt_of_le_of_lt (lhv_chsh_le_two p a₀ a₁ b₀ b₁ ha₀ ha₁ hb₀ hb₁)
    bell_chsh_eq_two_sqrt_two.2

/-- **Parity needs quadratic leaves; leaves are capped by depth.** A De Morgan formula computing
parity on `n ≥ 1` bits has at least `n * n` leaves, at most `2 ^ depth` leaves, hence
`n * n ≤ 2 ^ depth` (`CompositionalDepth.parity_formula_leaves_quadratic`). -/
theorem compositional_depth_and_lightcone_regime_summary {n : Nat} (hn : 1 ≤ n)
    (φ : CompositionalDepth.DeMorganFormula n)
    (compute : ∀ x, φ.eval x = CompositionalDepth.parity n x) :
    n * n ≤ φ.leaves ∧ φ.leaves ≤ 2 ^ φ.depth ∧ n * n ≤ 2 ^ φ.depth :=
  ⟨(CompositionalDepth.parity_formula_leaves_quadratic hn φ compute).1,
    φ.leaves_le_pow_depth,
    (CompositionalDepth.parity_formula_leaves_quadratic hn φ compute).2⟩

/-- **A depth horizon caps the parity width.** A De Morgan formula of depth at most `d` computing
parity on `n ≥ 1` bits forces `n * n ≤ 2 ^ d`. -/
theorem parity_width_capped_by_depth_horizon {n d : Nat} (hn : 1 ≤ n)
    (φ : CompositionalDepth.DeMorganFormula n)
    (compute : ∀ x, φ.eval x = CompositionalDepth.parity n x) (hDepth : φ.depth ≤ d) :
    n * n ≤ 2 ^ d :=
  Nat.le_trans (CompositionalDepth.parity_formula_leaves_quadratic hn φ compute).2
    (Nat.pow_le_pow_right (by decide) hDepth)

end OverlapGapGluing
