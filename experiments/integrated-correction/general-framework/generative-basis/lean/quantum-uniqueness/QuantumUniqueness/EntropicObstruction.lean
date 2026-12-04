import FrontierB.PostQuantumUniversality
import CausalFlowPhysics.InternalEntropyProduction
import CausalFlowPhysics.DecoherenceAndClassicality
import InevitableLaws.UncertaintyAndFourier
import OperationalSpace.Models.QuantumL3
import Mathlib.Tactic

/-!
# Entropic Obstruction to Post-Quantum Operational Theories (`QuantumUniqueness.EntropicObstruction`)

Machine-checked entropic separation between finite-dimensional quantum theory (`QuantumL3` /
`CausalFlowPhysics`) and post-quantum general probabilistic theories (`gbit` / PR-box in
`FrontierB.PostQuantumUniversality`):

1. **Operational Measurement Entropy on `gbit` and `gbitBip`:**
   - Binary measurement entropy `InevitableLaws.binEnt (e.eval s)` and minimum measurement entropy
     `gbitMeasEnt s := min (binEnt (gbitEffX.eval s)) (binEnt (gbitEffY.eval s))`.
   - `gbit_vertex_measEnt_zero`: every extremal square vertex `gbitVertex a b` has `gbitMeasEnt = 0`.
   - `gbit_center_measEnt_log2`: the maximally mixed center state has `gbitMeasEnt = Real.log 2`.
   - `gbitBipMeasEntAt` and `gbitBipMinMeasEnt`: 4-outcome Shannon measurement entropy minimized
     specifically over the four fixed CHSH `X/Y` product measurement pairs `(x, y) ∈ Bool × Bool`
     on `gbitBipBaseNormSpace` (not over arbitrary local effects, which include deterministic
     trivial/discard effects with zero entropy).
   - `prBox_isExtremeState` and `prBox_pure_state_nonzero_measEnt`: although `prBoxState` is an
     extremal (pure) state of `gbitBipBaseNormSpace`, EVERY local CHSH product measurement yields
     `gbitBipMeasEntAt prBoxState x y = Real.log 2`, so `gbitBipMinMeasEnt prBoxState = Real.log 2 > 0`,
     whereas every product vertex has `gbitBipMinMeasEnt = 0`. In quantum theory, under the four
     CHSH Tsirelson-optimal observables (`|E_xy| = 1/√2`), `bellPhiPlus` has joint Shannon entropy
     `log 2 + h_2((1 + 1/√2)/2) ≈ 1.1096` nats (strictly above `log 2`), whereas under
     computational same-basis (`Z ⊗ Z`) product measurements `bellPhiPlus` gives `log 2`, and under
     a global entangled rank-1 measurement `bellPhiPlus` reaches `0`
     (`bellPhiPlus_vonNeumannEnt_zero`), while `gbitBip` has NO non-separable effects
     (`BoxworldDynamicalTriviality.gbitBip_every_effect_separable`).
2. **Short–Wehner (2010) / Al-Safi–Short (2011) No-Consistent-Causal-Entropy Theorem on PR-Box:**
   - `ConsistentCausalEntropyOnPRBox`: axiomatizes an abstract real-valued subsystem entropy
     assignment `H` satisfying the Short–Wehner (2010) / Al-Safi–Short (2011) table identities
     and decoding lower bounds (`decode_A0_le`, `decode_A1_le`) for the 1-step van Dam PR
     protocol `(A₀, A₁, B_box, M)`, rather than deriving SSA and DPI from a general operational
     Rényi/Shannon entropy functional inside `gbitBipBaseNormSpace`.
   - `no_consistent_causal_entropy_on_prBox : ¬ Nonempty ConsistentCausalEntropyOnPRBox`.
   - Non-vacuity and quantum contrast: `classical_single_bit_entropy_witness` satisfies every field
     except simultaneous `A₁` decoding, and `quantum_tsirelson_information_causality_bound` (via
     `InevitableLaws.binEnt_ge_quad_log2`) proves quantum Tsirelson correlations respect the
     `Real.log 2` information-causality ceiling.
   - `ClassicalJointPRDist` & `prBox_joint_dist_contradiction` + `shannonEnt` bounds: assumes a
     single joint counterfactual distribution over `(a₀, a₁, b₀, b₁, M)` whose input pair
     `(a₀, a₁)` is independent of Bob's counterfactual output pair `(b₀, b₁)` (which is stronger
     than observed marginal no-signaling alone) and shows this counterfactual marginal structure
     forbids exact PR-box decoding.
3. **Quantum Contrast Join (`quantum_satisfies_causal_entropy_balance`):**
   - Joins directly to `CausalFlowPhysics.vonNeumannEnt_pure`, `exact_quantum_entropy_production`,
     and `cz_einselection_entropy_and_classicality` on `QuantumL3`.

All declarations are named and public, use only standard Lean 4 kernel definitions and theorems,
contain zero unused `Prop` hypotheses, and depend only on Lean's three standard axioms
(`Classical.choice`, `Quot.sound`, `propext`).
-/

namespace QuantumUniqueness

open scoped BigOperators Matrix Kronecker
open OperationalSpace
open OperationalSpace.Models.QuantumL3
open FrontierB.PostQuantumUniversality
open CausalFlowPhysics
open InevitableLaws
open QuantumOperatorLayer
open LayerJoins
open UmegakiDPI
open QuantumMultiBody

/-! ## Section 1: Operational Measurement Entropy on `gbit` and `gbitBip`

Note on the quantum vs. post-quantum entropy contrast (`prBox_pure_state_nonzero_measEnt` vs.
`bellPhiPlus_vonNeumannEnt_zero`): under the four CHSH Tsirelson-optimal observables (`|E_xy| = 1/√2`),
`bellPhiPlus` has joint Shannon entropy `log 2 + h_2((1 + 1/√2)/2) ≈ 1.1096` nats (strictly above
`log 2`), whereas under computational same-basis (`Z ⊗ Z`) product measurements `bellPhiPlus` gives
`log 2`, and under a global entangled rank-1 measurement `bellPhiPlus` reaches `0`
(`bellPhiPlus_vonNeumannEnt_zero`), while `gbitBip` has NO non-separable effects
(`BoxworldDynamicalTriviality.gbitBip_every_effect_separable`), so `prBoxState` cannot be read
out deterministically by any fine-grained `gbitBip` measurement without discarding information. -/

section GbitMeasurementEntropy

/-- Operational measurement entropy of a `gbit` state `s` minimized over the canonical
incompatible binary axis effects `gbitEffX` and `gbitEffY`. -/
noncomputable def gbitMeasEnt (s : State gbitBaseNormSpace) : ℝ :=
  min (InevitableLaws.binEnt (gbitEffX.eval s)) (InevitableLaws.binEnt (gbitEffY.eval s))

theorem gbitEffX_vertex (a b : Bool) :
    gbitEffX.eval (gbitVertex a b) = if a then 1 else 0 := by
  cases a <;> simp [gbitEffX, Effect.eval, gbitVertex, signOf]

theorem gbitEffY_vertex (a b : Bool) :
    gbitEffY.eval (gbitVertex a b) = if b then 1 else 0 := by
  cases b <;> simp [gbitEffY, Effect.eval, gbitVertex, signOf]

/-- Every extremal square vertex `gbitVertex a b` has zero operational measurement entropy. -/
theorem gbit_vertex_measEnt_zero (a b : Bool) :
    gbitMeasEnt (gbitVertex a b) = 0 := by
  unfold gbitMeasEnt
  rw [gbitEffX_vertex, gbitEffY_vertex]
  cases a <;> cases b <;>
    simp [InevitableLaws.binEnt_zero, InevitableLaws.binEnt_one]

theorem gbit_center_val :
    (mixState (1 / 2 : ℝ) (by norm_num) (by norm_num)
      (gbitVertex true true) (gbitVertex false false)).val = ![1, 0, 0] := by
  ext i
  fin_cases i <;>
    simp [mixState_val, gbitVertex, signOf] <;> norm_num

/-- The maximally mixed center state of `gbit` has measurement entropy `Real.log 2`. -/
theorem gbit_center_measEnt_log2 :
    gbitMeasEnt (mixState (1 / 2 : ℝ) (by norm_num) (by norm_num)
      (gbitVertex true true) (gbitVertex false false)) = Real.log 2 := by
  have hX :
      gbitEffX.eval (mixState (1 / 2 : ℝ) (by norm_num) (by norm_num)
        (gbitVertex true true) (gbitVertex false false)) = 1 / 2 := by
    change gbitEffX.form (mixState (1 / 2 : ℝ) (by norm_num) (by norm_num)
      (gbitVertex true true) (gbitVertex false false)).val = 1 / 2
    rw [gbit_center_val]
    change ((1 : ℝ) + 0) / 2 = 1 / 2
    ring
  have hY :
      gbitEffY.eval (mixState (1 / 2 : ℝ) (by norm_num) (by norm_num)
        (gbitVertex true true) (gbitVertex false false)) = 1 / 2 := by
    change gbitEffY.form (mixState (1 / 2 : ℝ) (by norm_num) (by norm_num)
      (gbitVertex true true) (gbitVertex false false)).val = 1 / 2
    rw [gbit_center_val]
    change ((1 : ℝ) + 0) / 2 = 1 / 2
    ring
  unfold gbitMeasEnt
  rw [hX, hY, InevitableLaws.binEnt_half, min_self]

/-- Joint 4-outcome probability `p(a, b)` for local binary measurements `x, y : Bool`
(`false => gbitEffX`, `true => gbitEffY`) on a bipartite `gbitBip` state `s`. -/
noncomputable def gbitBipOutcomeProb (s : State gbitBipBaseNormSpace)
    (x y a b : Bool) : ℝ :=
  gbitBipartiteComposite.prodForm (gbitAxisEffect x a).form (gbitAxisEffect y b).form s.val

theorem gbitBipOutcomeProb_nonneg (s : State gbitBipBaseNormSpace) (x y a b : Bool) :
    0 ≤ gbitBipOutcomeProb s x y a b :=
  gbitBipartiteComposite.prodForm_pos (gbitAxisEffect x a) (gbitAxisEffect y b) s.pos

/-- 4-outcome Shannon measurement entropy of `s : State gbitBipBaseNormSpace` under local
axis choices `x, y : Bool`. -/
noncomputable def gbitBipMeasEntAt (s : State gbitBipBaseNormSpace) (x y : Bool) : ℝ :=
  - ∑ a : Bool, ∑ b : Bool,
    gbitBipOutcomeProb s x y a b * Real.log (gbitBipOutcomeProb s x y a b)

/-- Minimum 4-outcome Shannon measurement entropy over the **four fixed CHSH `X/Y` product
measurement pairs** `(x, y) ∈ Bool × Bool` (NOT over all local/bipartite effects, which include
deterministic trivial/discard effects with zero entropy). -/
noncomputable def gbitBipMinMeasEnt (s : State gbitBipBaseNormSpace) : ℝ :=
  min (min (gbitBipMeasEntAt s false false) (gbitBipMeasEntAt s false true))
      (min (gbitBipMeasEntAt s true false) (gbitBipMeasEntAt s true true))

theorem gbitBipMinMeasEnt_le (s : State gbitBipBaseNormSpace) (x y : Bool) :
    gbitBipMinMeasEnt s ≤ gbitBipMeasEntAt s x y := by
  unfold gbitBipMinMeasEnt
  cases x <;> cases y
  · exact le_trans (min_le_left _ _) (min_le_left _ _)
  · exact le_trans (min_le_left _ _) (min_le_right _ _)
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (min_le_right _ _)

theorem prBox_outcomeProb (x y a b : Bool) :
    gbitBipOutcomeProb prBoxState x y a b =
      if (a != b) = (x && y) then (1 / 2 : ℝ) else 0 := by
  change gbitProdForm (gbitAxisEffect x a).form (gbitAxisEffect y b).form prBoxMat = _
  rw [gbitProdForm_axisEffect]
  cases x <;> cases y <;> cases a <;> cases b <;>
    simp [prBoxMat, signOf] <;> norm_num

theorem prBox_measEntAt (x y : Bool) :
    gbitBipMeasEntAt prBoxState x y = Real.log 2 := by
  unfold gbitBipMeasEntAt
  simp only [Fintype.sum_bool, prBox_outcomeProb]
  cases x <;> cases y <;> simp <;> ring

theorem prBox_minMeasEnt :
    gbitBipMinMeasEnt prBoxState = Real.log 2 := by
  unfold gbitBipMinMeasEnt
  simp only [prBox_measEntAt, min_self]

theorem gbitAxisEffect_vertex (x a c d : Bool) :
    (gbitAxisEffect x a).eval (gbitVertex c d) =
      if a = (if x then d else c) then (1 : ℝ) else 0 := by
  cases x <;> cases a <;> cases c <;> cases d <;>
    simp [gbitAxisEffect, gbitEffX, gbitEffY, Effect.complement, Effect.eval,
      gbitVertex, signOf, gbitBaseNormSpace, gbitUnit]

theorem prod_vertex_measEntAt_zero (a b c d x y : Bool) :
    gbitBipMeasEntAt
      (gbitBipartiteComposite.prodState (gbitVertex a b) (gbitVertex c d)) x y = 0 := by
  unfold gbitBipMeasEntAt gbitBipOutcomeProb
  have hprob : ∀ u v : Bool,
      gbitBipartiteComposite.prodForm (gbitAxisEffect x u).form (gbitAxisEffect y v).form
        (gbitBipartiteComposite.prodState (gbitVertex a b) (gbitVertex c d)).val =
      (if u = (if x then b else a) then (1 : ℝ) else 0) *
        (if v = (if y then d else c) then (1 : ℝ) else 0) := by
    intro u v
    rw [gbitBipartiteComposite.prodForm_prodState]
    change (gbitAxisEffect x u).eval (gbitVertex a b) *
      (gbitAxisEffect y v).eval (gbitVertex c d) = _
    rw [gbitAxisEffect_vertex, gbitAxisEffect_vertex]
  simp only [hprob, Fintype.sum_bool]
  cases x <;> cases y <;> cases a <;> cases b <;> cases c <;> cases d <;> simp

theorem prod_vertex_minMeasEnt_zero (a b c d : Bool) :
    gbitBipMinMeasEnt
      (gbitBipartiteComposite.prodState (gbitVertex a b) (gbitVertex c d)) = 0 := by
  unfold gbitBipMinMeasEnt
  simp only [prod_vertex_measEntAt_zero, min_self]

theorem gbitBip_eq_prBox_of_zero_forbidden (s : State gbitBipBaseNormSpace)
    (h00a : gbitBipOutcomeProb s false false true false = 0)
    (h00b : gbitBipOutcomeProb s false false false true = 0)
    (h01a : gbitBipOutcomeProb s false true true false = 0)
    (h01b : gbitBipOutcomeProb s false true false true = 0)
    (h10a : gbitBipOutcomeProb s true false true false = 0)
    (h10b : gbitBipOutcomeProb s true false false true = 0)
    (h11a : gbitBipOutcomeProb s true true true true = 0)
    (h11b : gbitBipOutcomeProb s true true false false = 0) :
    s = prBoxState := by
  have h00 : s.val 0 0 = 1 := s.unit_one
  change gbitProdForm (gbitAxisEffect false true).form (gbitAxisEffect false false).form s.val = 0 at h00a
  change gbitProdForm (gbitAxisEffect false false).form (gbitAxisEffect false true).form s.val = 0 at h00b
  change gbitProdForm (gbitAxisEffect false true).form (gbitAxisEffect true false).form s.val = 0 at h01a
  change gbitProdForm (gbitAxisEffect false false).form (gbitAxisEffect true true).form s.val = 0 at h01b
  change gbitProdForm (gbitAxisEffect true true).form (gbitAxisEffect false false).form s.val = 0 at h10a
  change gbitProdForm (gbitAxisEffect true false).form (gbitAxisEffect false true).form s.val = 0 at h10b
  change gbitProdForm (gbitAxisEffect true true).form (gbitAxisEffect true true).form s.val = 0 at h11a
  change gbitProdForm (gbitAxisEffect true false).form (gbitAxisEffect true false).form s.val = 0 at h11b
  rw [gbitProdForm_axisEffect] at h00a h00b h01a h01b h10a h10b h11a h11b
  simp only [signOf, ↓reduceIte, Bool.false_eq_true] at h00a h00b h01a h01b h10a h10b h11a h11b
  rw [h00] at h00a h00b h01a h01b h10a h10b h11a h11b
  have h11_eq : s.val 1 1 = 1 := by linarith
  have h12_eq : s.val 1 2 = 1 := by linarith
  have h21_eq : s.val 2 1 = 1 := by linarith
  have h22_eq : s.val 2 2 = -1 := by linarith
  have h10_eq : s.val 1 0 = 0 := by linarith
  have h01_eq : s.val 0 1 = 0 := by linarith
  have h02_eq : s.val 0 2 = 0 := by linarith
  have h20_eq : s.val 2 0 = 0 := by linarith
  apply State.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [prBoxState, prBoxMat, h00, h01_eq, h02_eq, h10_eq, h11_eq, h12_eq, h20_eq, h21_eq, h22_eq]

/-- `prBoxState` is an extremal (pure) state of the maximal non-signaling bipartite space
`gbitBipBaseNormSpace`. -/
theorem prBox_isExtremeState :
    IsExtremeState gbitBipBaseNormSpace prBoxState := by
  intro lam h0 h1 s₁ s₂ hEq
  have hSplit : ∀ x y a b : Bool,
      gbitBipOutcomeProb prBoxState x y a b =
        (1 - lam) * gbitBipOutcomeProb s₁ x y a b + lam * gbitBipOutcomeProb s₂ x y a b := by
    intro x y a b
    unfold gbitBipOutcomeProb
    change gbitProdForm (gbitAxisEffect x a).form (gbitAxisEffect y b).form prBoxState.val = _
    rw [hEq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rfl
  have hZero : ∀ x y a b : Bool, (a != b) ≠ (x && y) →
      gbitBipOutcomeProb s₁ x y a b = 0 ∧ gbitBipOutcomeProb s₂ x y a b = 0 := by
    intro x y a b hne
    have hpr : gbitBipOutcomeProb prBoxState x y a b = 0 := by
      rw [prBox_outcomeProb, if_neg hne]
    have hsp := hSplit x y a b
    rw [hpr] at hsp
    have hs1 := gbitBipOutcomeProb_nonneg s₁ x y a b
    have hs2 := gbitBipOutcomeProb_nonneg s₂ x y a b
    have h1m : 0 < 1 - lam := sub_pos.mpr h1
    constructor <;> nlinarith
  have hs1 : s₁ = prBoxState := gbitBip_eq_prBox_of_zero_forbidden s₁
    (hZero false false true false (by decide)).1
    (hZero false false false true (by decide)).1
    (hZero false true true false (by decide)).1
    (hZero false true false true (by decide)).1
    (hZero true false true false (by decide)).1
    (hZero true false false true (by decide)).1
    (hZero true true true true (by decide)).1
    (hZero true true false false (by decide)).1
  have hs2 : s₂ = prBoxState := gbitBip_eq_prBox_of_zero_forbidden s₂
    (hZero false false true false (by decide)).2
    (hZero false false false true (by decide)).2
    (hZero false true true false (by decide)).2
    (hZero false true false true (by decide)).2
    (hZero true false true false (by decide)).2
    (hZero true false false true (by decide)).2
    (hZero true true true true (by decide)).2
    (hZero true true false false (by decide)).2
  exact ⟨hs1, hs2⟩

/-- State-vector representation of `|Φ⁺⟩` on `Fin 2 × Fin 2` for `vonNeumannEnt_pure`. -/
noncomputable def bellPhiPlusVec : Fin 2 × Fin 2 → ℂ :=
  fun p => if p.1 = p.2 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0

theorem bellPhiPlusVec_norm : star bellPhiPlusVec ⬝ᵥ bellPhiPlusVec = 1 := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [dotProduct, bellPhiPlusVec, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num [hs2]

theorem bellPhiPlus_eq_pure :
    bellPhiPlus = DensityState.pure bellPhiPlusVec bellPhiPlusVec_norm := by
  apply DensityState.ext
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    simp [bellPhiPlus, bellPhiPlusMat, DensityState.pure, Matrix.vecMulVec_apply,
      bellPhiPlusVec, hs2]

/-- Pure entangled quantum Bell state `|Φ⁺⟩⟨Φ⁺|` has zero global von Neumann entropy. -/
theorem bellPhiPlus_vonNeumannEnt_zero :
    vonNeumannEnt bellPhiPlus = 0 := by
  rw [bellPhiPlus_eq_pure]
  exact vonNeumannEnt_pure bellPhiPlusVec bellPhiPlusVec_norm

/-- **Post-Quantum Pure-State Nonzero CHSH Product Measurement Entropy (`prBox_pure_state_nonzero_measEnt`):**
On `prBoxState` (an extreme / pure state of `gbitBipBaseNormSpace`), EVERY one of the four fixed
CHSH `X/Y` product measurement pairs `(x, y) ∈ Bool × Bool` yields Shannon entropy `Real.log 2`, so
`gbitBipMinMeasEnt prBoxState = Real.log 2 > 0` (here `gbitBipMinMeasEnt` minimizes specifically over
those four CHSH product pairs, not over trivial/discard effects of entropy `0`). In contrast, every
product vertex has `gbitBipMinMeasEnt = 0`. Pairing this with `bellPhiPlus_vonNeumannEnt_zero`
contrasts the two theories: under the four CHSH Tsirelson-optimal observables (`|E_xy| = 1/√2`),
`bellPhiPlus` has joint Shannon entropy `log 2 + h_2((1 + 1/√2)/2) ≈ 1.1096` nats (strictly above
`log 2`), whereas under computational same-basis (`Z ⊗ Z`) product measurements `bellPhiPlus` gives
`log 2`, and under a global entangled rank-1 measurement `bellPhiPlus` reaches `0`
(`bellPhiPlus_vonNeumannEnt_zero`), while `gbitBip` admits NO non-separable effects
(`BoxworldDynamicalTriviality.gbitBip_every_effect_separable`). -/
theorem prBox_pure_state_nonzero_measEnt :
    IsExtremeState gbitBipBaseNormSpace prBoxState ∧
    (∀ x y : Bool, gbitBipMeasEntAt prBoxState x y = Real.log 2) ∧
    gbitBipMinMeasEnt prBoxState = Real.log 2 ∧
    0 < gbitBipMinMeasEnt prBoxState ∧
    (∀ a b c d : Bool,
      gbitBipMinMeasEnt
        (gbitBipartiteComposite.prodState (gbitVertex a b) (gbitVertex c d)) = 0) ∧
    vonNeumannEnt bellPhiPlus = 0 := by
  refine ⟨prBox_isExtremeState, prBox_measEntAt, prBox_minMeasEnt, ?_,
    prod_vertex_minMeasEnt_zero, bellPhiPlus_vonNeumannEnt_zero⟩
  rw [prBox_minMeasEnt]
  exact Real.log_pos (by norm_num)

end GbitMeasurementEntropy

/-! ## Section 2: Short–Wehner (2010) No-Consistent-Causal-Entropy Theorem on PR-Box -/

section ShortWehnerNoCausalEntropy

/-- Axiomatizes an abstract real-valued subsystem entropy assignment `H` on subsets of
`(A₀, A₁, B_box, M)` in the 1-step van Dam PR-box protocol, satisfying the Short–Wehner (2010) /
Al-Safi–Short (2011) table identities and decoding lower bounds (`decode_A0_le`, `decode_A1_le`),
rather than deriving SSA and DPI from a general operational Rényi/Shannon entropy functional inside
`gbitBipBaseNormSpace`. Each boolean coordinates whether `(A₀, A₁, B_box, M)` is included. -/
structure ConsistentCausalEntropyOnPRBox where
  /-- Operational entropy `H(S)` for subsystem `S ⊆ {A₀, A₁, B_box, M}`. -/
  H : Bool → Bool → Bool → Bool → ℝ
  /-- Uniform marginal entropy `H(A₀) = log 2`. -/
  H_A0 : H true false false false = Real.log 2
  /-- Uniform marginal entropy `H(A₁) = log 2`. -/
  H_A1 : H false true false false = Real.log 2
  /-- Independent uniform input pair `H(A₀, A₁) = 2 log 2`. -/
  H_A0A1 : H true true false false = 2 * Real.log 2
  /-- 1-bit classical message capacity `H(M) ≤ log 2`. -/
  H_M_le : H false false false true ≤ Real.log 2
  /-- Initial no-signaling independence before sending `M`: `I(A₀ A₁ : B_box) = 0`. -/
  initial_independence :
    H true true false false + H false false true false - H true true true false = 0
  /-- Subadditivity for `(B_box, M)`: `H(B_box M) ≤ H(B_box) + H(M)`. -/
  subadditivity_BM :
    H false false true true ≤ H false false true false + H false false false true
  /-- Classical-message monotonicity (`H(M | A₀ A₁ B_box) ≥ 0`):
  `H(A₀ A₁ B_box) ≤ H(A₀ A₁ B_box M)`. -/
  classical_msg_mono :
    H true true true false ≤ H true true true true
  /-- Strong subadditivity (SSA) on `(A₀, A₁, B_box M)`:
  `H(A₀ A₁ B_box M) + H(B_box M) ≤ H(A₀ B_box M) + H(A₁ B_box M)`. -/
  ssa_A0_A1_BM :
    H true true true true + H false false true true ≤
      H true false true true + H false true true true
  /-- Exact van Dam decoding of `A₀` at `y = 0` combined with DPI: `log 2 ≤ I(A₀ : B_box M)`. -/
  decode_A0_le :
    Real.log 2 ≤ H true false false false + H false false true true - H true false true true
  /-- Exact van Dam decoding of `A₁` at `y = 1` combined with DPI: `log 2 ≤ I(A₁ : B_box M)`. -/
  decode_A1_le :
    Real.log 2 ≤ H false true false false + H false false true true - H false true true true

/-- Adding a 1-bit classical message `M` increases `I(A₀ A₁ : B_box)` by at most `H(M) ≤ log 2`. -/
theorem ConsistentCausalEntropyOnPRBox.info_A0A1_BM_le
    (C : ConsistentCausalEntropyOnPRBox) :
    C.H true true false false + C.H false false true true - C.H true true true true ≤ Real.log 2 := by
  linarith [C.H_M_le, C.initial_independence, C.subadditivity_BM, C.classical_msg_mono]

/-- Strong subadditivity plus independence `I(A₀ : A₁) = 0` yields superadditivity of mutual
information: `I(A₀ : B_box M) + I(A₁ : B_box M) ≤ I(A₀ A₁ : B_box M)`. -/
theorem ConsistentCausalEntropyOnPRBox.ssa_mutual_info_superadditive
    (C : ConsistentCausalEntropyOnPRBox) :
    (C.H true false false false + C.H false false true true - C.H true false true true) +
      (C.H false true false false + C.H false false true true - C.H false true true true) ≤
    C.H true true false false + C.H false false true true - C.H true true true true := by
  linarith [C.H_A0, C.H_A1, C.H_A0A1, C.ssa_A0_A1_BM]

/-- **Short–Wehner (2010) / Al-Safi–Short (2011) No-Consistent-Causal-Entropy Theorem:**
No abstract real-valued subsystem entropy assignment `H` on the 1-step van Dam PR-box protocol can
simultaneously satisfy the axiomatized table identities (initial no-signaling independence,
classical-message subadditivity/monotonicity, strong subadditivity) and the exact decoding lower
bounds `decode_A0_le` (`y = 0`) and `decode_A1_le` (`y = 1`). -/
theorem no_consistent_causal_entropy_on_prBox :
    ¬ Nonempty ConsistentCausalEntropyOnPRBox := by
  rintro ⟨C⟩
  have hU : C.H true true false false + C.H false false true true - C.H true true true true ≤
      Real.log 2 := C.info_A0A1_BM_le
  have hS := C.ssa_mutual_info_superadditive
  have h0 := C.decode_A0_le
  have h1 := C.decode_A1_le
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- Concrete classical Shannon entropy assignment (`M = A₀`, independent uniform `A₀, A₁, B_box`)
for `ConsistentCausalEntropyOnPRBox` minus `decode_A1_le`, witnessing non-vacuity of the axioms. -/
noncomputable def classicalSingleBitH (a₀ a₁ b m : Bool) : ℝ :=
  (((if a₀ || m then (1 : ℕ) else 0) + (if a₁ then 1 else 0) + (if b then 1 else 0) : ℕ) : ℝ) *
    Real.log 2

theorem classical_single_bit_entropy_witness :
    classicalSingleBitH true false false false = Real.log 2 ∧
    classicalSingleBitH false true false false = Real.log 2 ∧
    classicalSingleBitH true true false false = 2 * Real.log 2 ∧
    classicalSingleBitH false false false true ≤ Real.log 2 ∧
    (classicalSingleBitH true true false false + classicalSingleBitH false false true false -
      classicalSingleBitH true true true false = 0) ∧
    (classicalSingleBitH false false true true ≤
      classicalSingleBitH false false true false + classicalSingleBitH false false false true) ∧
    (classicalSingleBitH true true true false ≤ classicalSingleBitH true true true true) ∧
    (classicalSingleBitH true true true true + classicalSingleBitH false false true true ≤
      classicalSingleBitH true false true true + classicalSingleBitH false true true true) ∧
    (Real.log 2 ≤ classicalSingleBitH true false false false +
      classicalSingleBitH false false true true - classicalSingleBitH true false true true) ∧
    (classicalSingleBitH false true false false + classicalSingleBitH false false true true -
      classicalSingleBitH false true true true = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [classicalSingleBitH, Bool.or_true, Bool.or_false, ↓reduceIte]
      push_cast
      linarith

/-- **Quantum Tsirelson Information-Causality Compatibility:**
In quantum theory, the Tsirelson-optimal 1-bit RAC success probability `p_TS = (1 + 1/√2)/2`
yields `I(A_y : B_y) = log 2 - binEnt(p_TS) ≤ (1/2) log 2` for each `y ∈ {0, 1}` via
`InevitableLaws.binEnt_ge_quad_log2`, keeping the sum `≤ log 2` (unlike the PR-box's `2 log 2`). -/
theorem quantum_tsirelson_information_causality_bound :
    let pTS : ℝ := (1 + 1 / Real.sqrt 2) / 2
    Real.log 2 - InevitableLaws.binEnt pTS ≤ (1 / 2 : ℝ) * Real.log 2 ∧
    (Real.log 2 - InevitableLaws.binEnt pTS) + (Real.log 2 - InevitableLaws.binEnt pTS) ≤
      Real.log 2 := by
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hu_nonneg : 0 ≤ 1 / Real.sqrt 2 := by positivity
  have hu_le1 : 1 / Real.sqrt 2 ≤ 1 := (div_le_one hs_pos).mpr hs_ge1
  have hu_abs : |1 / Real.sqrt 2| ≤ 1 := by
    rw [abs_of_nonneg hu_nonneg]
    exact hu_le1
  have hquad := InevitableLaws.binEnt_ge_quad_log2 (1 / Real.sqrt 2) hu_abs
  have hsq : 1 - (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hsq] at hquad
  constructor <;> linarith

/-! ### Finite Shannon Entropy & Explicit 4-Variable Joint-Distribution Obstruction -/

/-- Finite Shannon entropy `H(p) = - ∑ x, p x * log (p x)`. -/
noncomputable def shannonEnt {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  - ∑ x : α, p x * Real.log (p x)

theorem shannonEnt_le_log_card {α : Type*} [Fintype α] [Nonempty α]
    (p : α → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x : α, p x = 1) :
    shannonEnt p ≤ Real.log (Fintype.card α : ℝ) := by
  let N : ℝ := (Fintype.card α : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hq0 : 0 ≤ 1 / N := by positivity
  have hq_pos : 0 < 1 / N := by positivity
  have hklein : ∀ x : α, p x - 1 / N ≤ p x * Real.log (p x) - p x * Real.log (1 / N) :=
    fun x => UmegakiDPI.klein_scalar_ineq (p x) (1 / N) (hp0 x) hq0 (fun _ => hq_pos)
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hklein x)
  have hLHS : ∑ _x : α, (1 / N : ℝ) = 1 := by
    have hN_ne : (Fintype.card α : ℝ) ≠ 0 := hN_pos.ne'
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [N]
    field_simp [hN_ne]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp1, hLHS, sub_self,
    ← Finset.sum_mul, hp1, one_mul, one_div, Real.log_inv] at hsum
  unfold shannonEnt
  linarith

/-- Left marginal distribution on `α` of a joint distribution on `α × β`. -/
def margL {α β : Type*} [Fintype β] (p : α × β → ℝ) (x : α) : ℝ :=
  ∑ y : β, p (x, y)

/-- Right marginal distribution on `β` of a joint distribution on `α × β`. -/
def margR {α β : Type*} [Fintype α] (p : α × β → ℝ) (y : β) : ℝ :=
  ∑ x : α, p (x, y)

theorem shannonEnt_subadd {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → ℝ) (hp0 : ∀ xy, 0 ≤ p xy) (hp1 : ∑ xy : α × β, p xy = 1) :
    shannonEnt p ≤ shannonEnt (margL p) + shannonEnt (margR p) := by
  have hmL0 : ∀ x : α, 0 ≤ margL p x :=
    fun x => Finset.sum_nonneg fun y _ => hp0 (x, y)
  have hmR0 : ∀ y : β, 0 ≤ margR p y :=
    fun y => Finset.sum_nonneg fun x _ => hp0 (x, y)
  have hmL1 : ∑ x : α, margL p x = 1 := by
    unfold margL
    rw [← Fintype.sum_prod_type]
    exact hp1
  have hmR1 : ∑ y : β, margR p y = 1 := by
    unfold margR
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact hp1
  have hklein : ∀ x : α, ∀ y : β,
      p (x, y) - margL p x * margR p y ≤
        p (x, y) * Real.log (p (x, y)) - p (x, y) * Real.log (margL p x * margR p y) := by
    intro x y
    refine UmegakiDPI.klein_scalar_ineq (p (x, y)) (margL p x * margR p y)
      (hp0 (x, y)) (mul_nonneg (hmL0 x) (hmR0 y)) ?_
    intro hpos
    have hLx : 0 < margL p x :=
      lt_of_lt_of_le hpos (Finset.single_le_sum (fun y' _ => hp0 (x, y')) (Finset.mem_univ y))
    have hRy : 0 < margR p y :=
      lt_of_lt_of_le hpos (Finset.single_le_sum (fun x' _ => hp0 (x', y)) (Finset.mem_univ x))
    exact mul_pos hLx hRy
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hklein x y
  have hprod_sum : (∑ x : α, ∑ y : β, margL p x * margR p y) = 1 := by
    simp_rw [← Finset.mul_sum, hmR1, mul_one, hmL1]
  have hsum_p : (∑ x : α, ∑ y : β, p (x, y)) = 1 := by
    rw [← Fintype.sum_prod_type]
    exact hp1
  have hlog_split :
      (∑ x : α, ∑ y : β, p (x, y) * Real.log (margL p x * margR p y)) =
        ∑ x : α, ∑ y : β,
          (p (x, y) * Real.log (margL p x) + p (x, y) * Real.log (margR p y)) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hpxy : p (x, y) = 0
    · simp [hpxy]
    · have hpos : 0 < p (x, y) := lt_of_le_of_ne (hp0 (x, y)) (Ne.symm hpxy)
      have hLx : margL p x ≠ 0 := ne_of_gt (lt_of_lt_of_le hpos
        (Finset.single_le_sum (fun y' _ => hp0 (x, y')) (Finset.mem_univ y)))
      have hRy : margR p y ≠ 0 := ne_of_gt (lt_of_lt_of_le hpos
        (Finset.single_le_sum (fun x' _ => hp0 (x', y)) (Finset.mem_univ x)))
      rw [Real.log_mul hLx hRy]
      ring
  have hlogL : (∑ x : α, ∑ y : β, p (x, y) * Real.log (margL p x)) =
      ∑ x : α, margL p x * Real.log (margL p x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul]
    rfl
  have hlogR : (∑ x : α, ∑ y : β, p (x, y) * Real.log (margR p y)) =
      ∑ y : β, margR p y * Real.log (margR p y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul]
    rfl
  simp only [Finset.sum_sub_distrib] at hsum
  rw [hsum_p, hprod_sum, sub_self, hlog_split] at hsum
  have hadd : (∑ x : α, ∑ y : β,
      (p (x, y) * Real.log (margL p x) + p (x, y) * Real.log (margR p y))) =
      (∑ x : α, margL p x * Real.log (margL p x)) +
      (∑ y : β, margR p y * Real.log (margR p y)) := by
    rw [← hlogL, ← hlogR]
    simp_rw [Finset.sum_add_distrib]
  rw [hadd] at hsum
  unfold shannonEnt
  rw [Fintype.sum_prod_type]
  linarith

/-- Hypothetical single joint counterfactual 4-variable probability distribution over
`(a₀, a₁, b₀, b₁)` (augmented by the 1-bit message `M`) for the 1-step van Dam PR-box protocol.
This assumes a joint counterfactual table whose input pair `(a₀, a₁)` (determining `x = a₀ ⊕ a₁`)
is independent of Bob's input and full counterfactual output pair `(b₀, b₁)` — a counterfactual
marginal-independence hypothesis strictly stronger than observed marginal no-signaling alone —
together with zero-error decoding of both `A₀ = M ⊕ b₀` and `A₁ = M ⊕ b₁`. -/
structure ClassicalJointPRDist where
  /-- Joint probability mass function over `(a₀, a₁, c₀, c₁, m) : Bool⁵`. -/
  p : Bool × Bool × Bool × Bool × Bool → ℝ
  /-- Nonnegativity of probabilities. -/
  nonneg : ∀ ω, 0 ≤ p ω
  /-- Normalization to total probability `1`. -/
  sum_one : ∑ ω, p ω = 1
  /-- `(A₀, A₁)` is uniform and independent of Bob's non-signaling box table `(b₀, b₁)`. -/
  uniform_inputs_indep_outputs :
    ∀ a₀ a₁ c₀ c₁ : Bool,
      (∑ m : Bool, p (a₀, a₁, c₀, c₁, m)) =
        (1 / 4 : ℝ) * (∑ x₀ : Bool, ∑ x₁ : Bool, ∑ m : Bool, p (x₀, x₁, c₀, c₁, m))
  /-- Exact PR-box decoding on the support: `M = A₀ ⊕ b₀` and `M = A₁ ⊕ b₁`. -/
  prBox_exact_decoding :
    ∀ a₀ a₁ c₀ c₁ m : Bool,
      0 < p (a₀, a₁, c₀, c₁, m) → m = xor a₀ c₀ ∧ m = xor a₁ c₁

/-- **Explicit Counterfactual Joint-Distribution Obstruction (`prBox_joint_dist_contradiction`):**
No single joint counterfactual distribution over `(a₀, a₁, b₀, b₁, M)` whose input pair `(a₀, a₁)`
is independent of Bob's counterfactual output pair `(b₀, b₁)` (stronger than observed marginal
no-signaling alone) can permit exact PR-box decoding for both `y = 0` and `y = 1`. -/
theorem prBox_joint_dist_contradiction :
    ¬ Nonempty ClassicalJointPRDist := by
  rintro ⟨J⟩
  have hpair_zero : ∀ a₀ a₁ c₀ c₁ : Bool, xor a₀ a₁ ≠ xor c₀ c₁ →
      (∑ m : Bool, J.p (a₀, a₁, c₀, c₁, m)) = 0 := by
    intro a₀ a₁ c₀ c₁ hne
    refine Finset.sum_eq_zero fun m _ => ?_
    by_contra hm
    have hpos : 0 < J.p (a₀, a₁, c₀, c₁, m) :=
      lt_of_le_of_ne (J.nonneg _) (Ne.symm hm)
    obtain ⟨h0, h1⟩ := J.prBox_exact_decoding a₀ a₁ c₀ c₁ m hpos
    apply hne
    rw [h0] at h1
    cases a₀ <;> cases a₁ <;> cases c₀ <;> cases c₁ <;> simp_all
  have hmarg_zero : ∀ c₀ c₁ : Bool,
      (∑ x₀ : Bool, ∑ x₁ : Bool, ∑ m : Bool, J.p (x₀, x₁, c₀, c₁, m)) = 0 := by
    intro c₀ c₁
    have h1 := J.uniform_inputs_indep_outputs true (xor c₀ c₁) c₀ c₁
    have hz : xor true (xor c₀ c₁) ≠ xor c₀ c₁ := by
      cases c₀ <;> cases c₁ <;> decide
    rw [hpair_zero true (xor c₀ c₁) c₀ c₁ hz] at h1
    linarith
  have hall_zero : ∀ a₀ a₁ c₀ c₁ : Bool, (∑ m : Bool, J.p (a₀, a₁, c₀, c₁, m)) = 0 := by
    intro a₀ a₁ c₀ c₁
    rw [J.uniform_inputs_indep_outputs a₀ a₁ c₀ c₁, hmarg_zero c₀ c₁, mul_zero]
  have htot : ∑ ω : Bool × Bool × Bool × Bool × Bool, J.p ω = 0 := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun a₀ _ =>
      Finset.sum_eq_zero fun a₁ _ =>
        Finset.sum_eq_zero fun c₀ _ =>
          Finset.sum_eq_zero fun c₁ _ => hall_zero a₀ a₁ c₀ c₁
  linarith [J.sum_one]

end ShortWehnerNoCausalEntropy

/-! ## Section 3: Quantum Contrast Join (`QuantumL3` & `CausalFlowPhysics`) -/

section QuantumContrastJoin

/-- Universal Reeb–Wolf / ELV entropy production law instantiated directly on `QuantumL3`
composite density states `(S ⊗ E, U)`. -/
theorem quantum_composite_reeb_wolf_balance {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (U : Matrix (s × e) (s × e) ℂ) (hU : IsUnitary U)
    (ρS : DensityState s) (ω : DensityState e)
    (hE : SupportLe (partialTraceA_density
      ((unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρS ω))).mat ω.mat) :
    let ρ' := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρS ω)
    let ρ'S := partialTraceB_density ρ'
    let ρ'E := partialTraceA_density ρ'
    localEntropyProduction ρS ρ'S ρ'E ω = quantumMutualInfo ρ' + umegakiRelEnt ρ'E ω ∧
    0 ≤ localEntropyProduction ρS ρ'S ρ'E ω :=
  let h := exact_quantum_entropy_production U hU ρS ω hE
  ⟨h.2.1, h.2.2⟩

/-- **Quantum Contrast Join (`quantum_satisfies_causal_entropy_balance`):**
Witnesses on `QuantumL3` + `CausalFlowPhysics` that, in contrast to `gbit` / PR-box:
1. Global pure entangled Bell state `bellPhiPlus` (viewed as a `QuantumL3` state) has
   `vonNeumannEnt = 0`, while its local marginal has `vonNeumannEnt = Real.log 2`;
2. Every unitary composite evolution starting from `ρS ⊗ ω` with `SupportLe ρ'E ω` satisfies the
   exact non-negative Reeb–Wolf balance `Σ = I(S':E') + D(ρ'_E ‖ ω) ≥ 0`;
3. Controlled-`Z` einselection `czUnitary` on `|+⟩⟨+| ⊗ (I/2)` preserves global entropy
   (`Real.log 2`), collapses `S` to classical `pinch |+⟩⟨+| = I/2`, and realizes exact positive
   entropy production `Σ = I(S':E') = Real.log 2 > 0`. -/
theorem quantum_satisfies_causal_entropy_balance :
    let ω := DensityState.maxMixed (Fin 2)
    let ρ' := (unitaryKrausChannel czUnitary czUnitary_isUnitary.1).applyDensity
      (DensityState.kronecker CausalFlowPhysics.ketPlusState ω)
    let ρ'S := partialTraceB_density ρ'
    let ρ'E := partialTraceA_density ρ'
    vonNeumannEnt (stateToDensity (densityToState bellPhiPlus)) = 0 ∧
    vonNeumannEnt (partialTraceB_density (stateToDensity (densityToState bellPhiPlus))) =
      Real.log 2 ∧
    (∀ (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hU : IsUnitary U)
      (ρS : DensityState (Fin 2)) (ωE : DensityState (Fin 2)),
      SupportLe (partialTraceA_density
        ((unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρS ωE))).mat ωE.mat →
      let σ' := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρS ωE)
      localEntropyProduction ρS (partialTraceB_density σ') (partialTraceA_density σ') ωE =
        quantumMutualInfo σ' + umegakiRelEnt (partialTraceA_density σ') ωE ∧
      0 ≤ localEntropyProduction ρS (partialTraceB_density σ') (partialTraceA_density σ') ωE) ∧
    vonNeumannEnt ρ' = Real.log 2 ∧
    ρ'S = pinch.applyDensity CausalFlowPhysics.ketPlusState ∧
    quantumMutualInfo ρ' = Real.log 2 ∧
    localEntropyProduction CausalFlowPhysics.ketPlusState ρ'S ρ'E ω = Real.log 2 ∧
    0 < localEntropyProduction CausalFlowPhysics.ketPlusState ρ'S ρ'E ω := by
  dsimp only
  have hBell0 : vonNeumannEnt (stateToDensity (densityToState bellPhiPlus)) = 0 := by
    rw [stateToDensity_densityToState]
    exact bellPhiPlus_vonNeumannEnt_zero
  have hBellMarg :
      vonNeumannEnt (partialTraceB_density (stateToDensity (densityToState bellPhiPlus))) =
        Real.log 2 := by
    rw [stateToDensity_densityToState, bellPhiPlus_marginalS_eq_maxMixed, vonNeumannEnt_maxMixed]
    norm_num
  have hCZ := cz_einselection_entropy_and_classicality
  refine ⟨hBell0, hBellMarg, ?_, hCZ.1, hCZ.2.2.1, hCZ.2.2.2.2.1, hCZ.2.2.2.2.2.1,
    hCZ.2.2.2.2.2.2⟩
  intro U hU ρS ωE hE
  exact quantum_composite_reeb_wolf_balance U hU ρS ωE hE

end QuantumContrastJoin

end QuantumUniqueness
