import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic
import OperationalSpace.Base
import OperationalSpace.SimplexBase
import ProbabilityCore.FiniteProbKrylov
import ProbabilityCore.DonskerVaradhan

/-!
# Classical Bayesian Petz Recovery, Canonical Pinsker & `χ²` Bounds (`ProbabilityCore.ClassicalRecovery`)

Layer 1a (`ProbabilityCore`): hosts canonical `binary_pinsker_ineq` / `classical_pinsker_divergence`,
classical `finDistToState` / `finKernelChannel`, and quantitative Bayesian transpose (Petz)
`ε`-recovery (`petzBayesKernel`, `petzBayesRecovery`, `petz_kl_chain_ineq`,
`petz_approximate_recovery_bound`, `chi2Div`, `epsilon_passthrough_stability`).

What is not proved here: non-commutative Type I/II/III von Neumann Petz recovery and rotated
JRSWW bounds (`QuantumOperatorLayer.PetzRecovery` handles the finite-dimensional matrix case).
-/

namespace ProbabilityCore.ClassicalRecovery

open scoped BigOperators
open OperationalSpace
open OperationalSpace.SimplexBase
open ProbabilityCore.DonskerVaradhan

/-- Canonical embedding `FiniteProb.FinDist U → State (classicalBaseNormSpace U)`. -/
def finDistToState {U : Type*} [Fintype U] (p : FiniteProb.FinDist U) :
    State (classicalBaseNormSpace U) where
  val := p.w
  pos := p.nonneg
  unit_one := p.sum_eq_one

/-- Canonical inverse `State (classicalBaseNormSpace U) → FiniteProb.FinDist U`. -/
def stateToFinDist {U : Type*} [Fintype U] (s : State (classicalBaseNormSpace U)) :
    FiniteProb.FinDist U where
  w := s.val
  nonneg := s.pos
  sum_eq_one := s.unit_one

theorem stateToFinDist_finDistToState {U : Type*} [Fintype U]
    (p : FiniteProb.FinDist U) :
    stateToFinDist (finDistToState p) = p :=
  FiniteProb.FinDist.ext fun _ => rfl

theorem finDistToState_stateToFinDist {U : Type*} [Fintype U]
    (s : State (classicalBaseNormSpace U)) :
    finDistToState (stateToFinDist s) = s :=
  State.ext rfl

/-- Exact metric identification: classical `baseDist` coincides identically with `tvDist`. -/
theorem classical_baseDist_eq_tvDist {U : Type*} [Fintype U]
    (p q : FiniteProb.FinDist U) :
    (classicalBaseNormSpace U).baseDist (finDistToState p).val (finDistToState q).val =
      FiniteProb.tvDist p q := by
  unfold BaseNormSpace.baseDist
  rw [classical_baseSeminorm_eq_l1]
  rfl

/-- Lift any finite Markov kernel `K : FiniteProb.FinKernel U V` directly to a
`PositiveUnitMap (classicalBaseNormSpace U) (classicalBaseNormSpace V)`. -/
noncomputable def finKernelChannel {U V : Type*} [Fintype U] [Fintype V]
    (K : FiniteProb.FinKernel U V) :
    PositiveUnitMap (classicalBaseNormSpace U) (classicalBaseNormSpace V) where
  map :=
    { toFun := fun f v => ∑ u : U, f u * (K u).w v
      map_add' := fun _ _ => funext fun _ => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => funext fun _ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  maps_cone := fun hf v =>
    Finset.sum_nonneg fun u _ => mul_nonneg (hf u) ((K u).nonneg v)
  preserves_trace := fun f => by
    change ∑ v : V, ∑ u : U, f u * (K u).w v = ∑ u : U, f u
    rw [Finset.sum_comm]
    calc
      ∑ u : U, ∑ v : V, f u * (K u).w v
          = ∑ u : U, f u * ∑ v : V, (K u).w v :=
            Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ u : U, f u :=
            Finset.sum_congr rfl fun u _ => by rw [(K u).sum_eq_one, mul_one]

/-- On normalized states, `finKernelChannel K` agrees identically with `pushKernel K`. -/
theorem finKernelChannel_applyState {U V : Type*} [Fintype U] [Fintype V]
    (K : FiniteProb.FinKernel U V) (p : FiniteProb.FinDist U) :
    (finKernelChannel K).applyState (finDistToState p) =
      finDistToState (FiniteProb.pushKernel K p) :=
  State.ext rfl

/-- Classical Markov-kernel TV data processing proved directly from `PositiveUnitMap.baseDist_dpi`. -/
theorem l2_kernel_tv_dpi_via_baseSeminorm {U V : Type*} [Fintype U] [Fintype V]
    (K : FiniteProb.FinKernel U V) (p q : FiniteProb.FinDist U) :
    FiniteProb.tvDist (FiniteProb.pushKernel K p)
      (FiniteProb.pushKernel K q) ≤ FiniteProb.tvDist p q := by
  rw [← classical_baseDist_eq_tvDist, ← classical_baseDist_eq_tvDist,
    ← finKernelChannel_applyState, ← finKernelChannel_applyState]
  exact (finKernelChannel K).baseDist_dpi (finDistToState p) (finDistToState q)

/-! ## Section 3: Classical Bayesian Transpose / Petz Recovery & `ε`-Pass-Through Stability -/

/-- Classical Bayesian transpose (Petz) retrodiction kernel `R_{π, T}(y, x) := π(x) T(x, y) / (T π)(y)`.
When `(T π)(y) = 0`, falls back to the prior `π(x)` so every row remains a normalized distribution. -/
noncomputable def petzBayesKernel {X Y : Type*} [Fintype X] [Fintype Y]
    (π : FiniteProb.FinDist X) (T : FiniteProb.FinKernel X Y) :
    FiniteProb.FinKernel Y X :=
  fun y =>
    { w x := if (FiniteProb.pushKernel T π).w y = 0 then π.w x
        else π.w x * (T x).w y / (FiniteProb.pushKernel T π).w y
      nonneg x := by
        split_ifs
        · exact π.nonneg x
        · exact div_nonneg (mul_nonneg (π.nonneg x) ((T x).nonneg y))
            ((FiniteProb.pushKernel T π).nonneg y)
      sum_eq_one := by
        by_cases hy : (FiniteProb.pushKernel T π).w y = 0
        · simp [hy, π.sum_eq_one]
        · simp only [if_neg hy, ← Finset.sum_div]
          exact div_self hy }

theorem petzBayesKernel_apply_pos {X Y : Type*} [Fintype X] [Fintype Y]
    (π : FiniteProb.FinDist X) (T : FiniteProb.FinKernel X Y)
    {y : Y} (hy : 0 < (FiniteProb.pushKernel T π).w y) (x : X) :
    (petzBayesKernel π T y).w x =
      π.w x * (T x).w y / (FiniteProb.pushKernel T π).w y := by
  simp [petzBayesKernel, ne_of_gt hy]

/-- Operational channel induced by `petzBayesKernel π T`. -/
noncomputable def petzBayesChannel {X Y : Type*} [Fintype X] [Fintype Y]
    (π : FiniteProb.FinDist X) (T : FiniteProb.FinKernel X Y) :
    PositiveUnitMap (classicalBaseNormSpace Y) (classicalBaseNormSpace X) :=
  finKernelChannel (petzBayesKernel π T)

/-- Classical Bayesian Petz recovery pushforward `R_{π, T}(r) := pushKernel (petzBayesKernel π T) r`. -/
noncomputable def petzBayesRecovery {X Y : Type*} [Fintype X] [Fintype Y]
    (π : FiniteProb.FinDist X) (T : FiniteProb.FinKernel X Y)
    (r : FiniteProb.FinDist Y) : FiniteProb.FinDist X :=
  FiniteProb.pushKernel (petzBayesKernel π T) r

/-- `petzBayesRecovery π T` fixes the reference state `T π ↦ π` for every full-support prior `π`. -/
theorem finDist_eq_of_w {X : Type*} [Fintype X] {p q : FiniteProb.FinDist X}
    (h : ∀ x : X, p.w x = q.w x) : p = q := by
  have hw : p.w = q.w := funext h
  rcases p with ⟨pw, _, _⟩
  rcases q with ⟨qw, _, _⟩
  subst hw
  rfl

theorem petzBayesRecovery_fixes_prior {X Y : Type*} [Fintype X] [Fintype Y]
    (π : FiniteProb.FinDist X) (T : FiniteProb.FinKernel X Y) :
    petzBayesRecovery π T (FiniteProb.pushKernel T π) = π := by
  refine finDist_eq_of_w fun x => ?_
  let Tπ := FiniteProb.pushKernel T π
  change ∑ y : Y, Tπ.w y * (petzBayesKernel π T y).w x = π.w x
  have hTerm : ∀ y : Y, Tπ.w y * (petzBayesKernel π T y).w x = π.w x * (T x).w y := by
    intro y
    by_cases hy : Tπ.w y = 0
    · have hle : π.w x * (T x).w y ≤ Tπ.w y :=
        Finset.single_le_sum (fun x' _ => mul_nonneg (π.nonneg x') ((T x').nonneg y)) (Finset.mem_univ x)
      have h0 : π.w x * (T x).w y = 0 :=
        le_antisymm (hy ▸ hle) (mul_nonneg (π.nonneg x) ((T x).nonneg y))
      rw [hy, zero_mul, h0]
    · have hyPos : 0 < Tπ.w y := lt_of_le_of_ne (Tπ.nonneg y) (Ne.symm hy)
      rw [petzBayesKernel_apply_pos π T hyPos x]
      have hy' : (FiniteProb.pushKernel T π).w y ≠ 0 := hy
      change (FiniteProb.pushKernel T π).w y *
        (π.w x * (T x).w y / (FiniteProb.pushKernel T π).w y) = π.w x * (T x).w y
      rw [mul_div_cancel₀ _ hy']
  rw [Finset.sum_congr rfl (fun y _ => hTerm y), ← Finset.mul_sum, (T x).sum_eq_one, mul_one]

/-- Fiberwise sufficiency predicate: the forward Markov kernel `T` preserves likelihood ratios
`p(x) / π(x) = (T p)(y) / (T π)(y)` across every active fiber `T(x, y) > 0`. -/
def IsSufficientFor {X Y : Type*} [Fintype X] [Fintype Y]
    (π : FiniteProb.FinDist X) (T : FiniteProb.FinKernel X Y)
    (p : FiniteProb.FinDist X) : Prop :=
  ∀ x : X, ∀ y : Y, 0 < (T x).w y →
    p.w x * (FiniteProb.pushKernel T π).w y =
      π.w x * (FiniteProb.pushKernel T p).w y

/-- **Exact Classical Petz Recovery on Sufficient Kernels (`petzBayesRecovery_exact_on_sufficient`):**
Whenever `π` has full support and `T` is sufficient for `(p, π)`, Bayesian transpose recovery is
exact: `R_{π, T}(T p) = p`. -/
theorem petzBayesRecovery_exact_on_sufficient {X Y : Type*} [Fintype X] [Fintype Y]
    (π : FiniteProb.FinDist X) (T : FiniteProb.FinKernel X Y)
    (p : FiniteProb.FinDist X)
    (hπ : IsFullSupportPrior (Finset.univ : Finset X) π.w)
    (hSuff : IsSufficientFor π T p) :
    petzBayesRecovery π T (FiniteProb.pushKernel T p) = p := by
  refine finDist_eq_of_w fun x => ?_
  let Tp := FiniteProb.pushKernel T p
  let Tπ := FiniteProb.pushKernel T π
  change ∑ y : Y, Tp.w y * (petzBayesKernel π T y).w x = p.w x
  have hTerm : ∀ y : Y, Tp.w y * (petzBayesKernel π T y).w x = p.w x * (T x).w y := by
    intro y
    by_cases hT : (T x).w y = 0
    · by_cases hy : Tπ.w y = 0
      · have hle : π.w x * (T x).w y ≤ Tπ.w y :=
          Finset.single_le_sum (fun x' _ => mul_nonneg (π.nonneg x') ((T x').nonneg y)) (Finset.mem_univ x)
        have hTp0 : Tp.w y = 0 := by
          by_contra hTpne
          have hpx0 : ∀ x' : X, 0 < (T x').w y → False := fun x' hx' => by
            have h1 := mul_pos (hπ.1 x' (Finset.mem_univ x')) hx'
            have hle' : π.w x' * (T x').w y ≤ Tπ.w y :=
              Finset.single_le_sum (fun z _ => mul_nonneg (π.nonneg z) ((T z).nonneg y)) (Finset.mem_univ x')
            linarith
          have hAll0 : ∀ x' : X, (T x').w y = 0 := fun x' =>
            le_antisymm (not_lt.mp fun hlt => hpx0 x' hlt) ((T x').nonneg y)
          have hsum0 : Tp.w y = 0 := Finset.sum_eq_zero fun x' _ => by rw [hAll0 x', mul_zero]
          exact hTpne hsum0
        rw [hTp0, zero_mul, hT, mul_zero]
      · have hyPos : 0 < Tπ.w y := lt_of_le_of_ne (Tπ.nonneg y) (Ne.symm hy)
        rw [petzBayesKernel_apply_pos π T hyPos x, hT, mul_zero, zero_div, mul_zero, mul_zero]
    · have hTpos : 0 < (T x).w y := lt_of_le_of_ne ((T x).nonneg y) (Ne.symm hT)
      have hπx : 0 < π.w x := hπ.1 x (Finset.mem_univ x)
      have hyPos : 0 < Tπ.w y := lt_of_lt_of_le (mul_pos hπx hTpos)
        (Finset.single_le_sum (fun x' _ => mul_nonneg (π.nonneg x') ((T x').nonneg y)) (Finset.mem_univ x))
      rw [petzBayesKernel_apply_pos π T hyPos x]
      have hS := hSuff x y hTpos
      calc
        Tp.w y * (π.w x * (T x).w y / Tπ.w y)
            = (π.w x * Tp.w y) * (T x).w y / Tπ.w y := by ring
        _ = (p.w x * Tπ.w y) * (T x).w y / Tπ.w y := by rw [hS]
        _ = p.w x * (T x).w y := by field_simp [hyPos.ne']
  rw [Finset.sum_congr rfl (fun y _ => hTerm y), ← Finset.mul_sum, (T x).sum_eq_one, mul_one]

/-- Log-sum inequality on a finite set `s`: `(∑ a) * log ((∑ a)/(∑ b)) ≤ ∑ a_i * (log a_i - log b_i)`. -/
theorem log_sum_ineq_finset {U : Type*} (s : Finset U) (a b : U → ℝ)
    (ha : ∀ u ∈ s, 0 ≤ a u) (hb : ∀ u ∈ s, 0 ≤ b u)
    (hac : ∀ u ∈ s, 0 < a u → 0 < b u)
    (hB : 0 < ∑ u ∈ s, b u) :
    (∑ u ∈ s, a u) * (Real.log (∑ u ∈ s, a u) - Real.log (∑ u ∈ s, b u)) ≤
      ∑ u ∈ s, a u * (Real.log (a u) - Real.log (b u)) := by
  let A := ∑ u ∈ s, a u
  let B := ∑ u ∈ s, b u
  rcases eq_or_lt_of_le (Finset.sum_nonneg ha) with hA0 | hApos
  · have ha_zero : ∀ u ∈ s, a u = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg ha).mp hA0.symm
    have hRHS : ∑ u ∈ s, a u * (Real.log (a u) - Real.log (b u)) = 0 :=
      Finset.sum_eq_zero fun u hu => by rw [ha_zero u hu, zero_mul]
    rw [← hA0, zero_mul, hRHS]
  · have hTerm : ∀ u ∈ s,
        a u * (Real.log (A / B) - (Real.log (a u) - Real.log (b u))) ≤
          (A / B) * b u - a u := fun u hu => by
      rcases eq_or_lt_of_le (ha u hu) with hau0 | hauPos
      · rw [← hau0, zero_mul, sub_zero]
        exact mul_nonneg (div_nonneg hApos.le hB.le) (hb u hu)
      · have hbuPos : 0 < b u := hac u hu hauPos
        have hrPos : 0 < ((A / B) * b u) / a u :=
          div_pos (mul_pos (div_pos hApos hB) hbuPos) hauPos
        have hlog := Real.log_le_sub_one_of_pos hrPos
        have hEqLog : Real.log (((A / B) * b u) / a u) =
            Real.log (A / B) - (Real.log (a u) - Real.log (b u)) := by
          rw [Real.log_div (mul_pos (div_pos hApos hB) hbuPos).ne' hauPos.ne',
            Real.log_mul (div_pos hApos hB).ne' hbuPos.ne']
          ring
        rw [hEqLog] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hauPos.le
        have hRHS : a u * (((A / B) * b u) / a u - 1) = (A / B) * b u - a u := by
          field_simp [hauPos.ne']
        exact hmul.trans_eq hRHS
    have hsum := Finset.sum_le_sum hTerm
    have hL : ∑ u ∈ s, a u * (Real.log (A / B) - (Real.log (a u) - Real.log (b u))) =
        A * (Real.log A - Real.log B) - ∑ u ∈ s, a u * (Real.log (a u) - Real.log (b u)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      dsimp only [A, B]
      rw [Real.log_div hApos.ne' hB.ne']
      ring
    have hR : ∑ u ∈ s, ((A / B) * b u - a u) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      change (A / B) * B - A = 0
      rw [div_mul_cancel₀ A hB.ne', sub_self]
    linarith

/-- Binary Pinsker inequality: `2 * (a - b)^2 ≤ a * (log a - log b) + (1 - a) * (log (1 - a) - log (1 - b))`. -/
theorem binary_pinsker_ineq (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hac0 : 0 < a → 0 < b) (hac1 : 0 < 1 - a → 0 < 1 - b) :
    2 * (a - b) ^ 2 ≤
      a * (Real.log a - Real.log b) + (1 - a) * (Real.log (1 - a) - Real.log (1 - b)) := by
  by_cases hb0' : b = 0
  · subst hb0'
    have ha0' : a = 0 := by
      by_contra hne
      linarith [hac0 (lt_of_le_of_ne ha0 (Ne.symm hne))]
    subst ha0'
    simp
  · by_cases hb1' : b = 1
    · subst hb1'
      have ha1' : a = 1 := by
        by_contra hne
        linarith [hac1 (sub_pos.mpr (lt_of_le_of_ne ha1 hne))]
      subst ha1'
      simp
    · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb0')
      have hb_lt1 : b < 1 := lt_of_le_of_ne hb1 hb1'
      have h1b_pos : 0 < 1 - b := sub_pos.mpr hb_lt1
      let φ : ℝ → ℝ := fun x =>
        (x * Real.log x - x * Real.log b) +
          ((1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - b)) - 2 * (x - b) ^ 2
      let φ' : ℝ → ℝ := fun x =>
        (Real.log x - Real.log b) - (Real.log (1 - x) - Real.log (1 - b)) - 4 * (x - b)
      have hCont : Continuous φ := by
        have hc1 : Continuous (fun x : ℝ => x * Real.log x - x * Real.log b) :=
          Real.continuous_mul_log.sub (continuous_id.mul continuous_const)
        have hc2 : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - b)) :=
          (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).sub
            ((continuous_const.sub continuous_id).mul continuous_const)
        exact (hc1.add hc2).sub (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))
      have hDeriv1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' x) x := fun x ⟨hx0, hx1⟩ => by
        have hx_ne : x ≠ 0 := hx0.ne'
        have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
        have h1x_ne : 1 - x ≠ 0 := h1x_pos.ne'
        have d1 : HasDerivAt (fun t : ℝ => t * Real.log t - t * Real.log b)
            (1 * Real.log x + x * x⁻¹ - 1 * Real.log b) x :=
          ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx_ne)).sub
            ((hasDerivAt_id x).mul_const (Real.log b))
        have d1t : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
          simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
        have d2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t) - (1 - t) * Real.log (1 - b))
            ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1)) - (-1) * Real.log (1 - b)) x :=
          (d1t.mul ((Real.hasDerivAt_log h1x_ne).comp x d1t)).sub (d1t.mul_const (Real.log (1 - b)))
        have d3 : HasDerivAt (fun t : ℝ => 2 * (t - b) ^ 2) (2 * (2 * (x - b) ^ 1 * 1)) x :=
          ((hasDerivAt_id x).sub_const b |>.pow 2).const_mul 2
        convert (d1.add d2).sub d3 using 1
        dsimp [φ']
        field_simp [hx_ne, h1x_ne]
        ring
      have hDeriv2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ' (x⁻¹ + (1 - x)⁻¹ - 4) x := fun x ⟨hx0, hx1⟩ => by
        have hx_ne : x ≠ 0 := hx0.ne'
        have h1x_ne : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
        have d1 : HasDerivAt (fun t : ℝ => Real.log t - Real.log b) x⁻¹ x := by
          simpa using (Real.hasDerivAt_log hx_ne).sub_const (Real.log b)
        have d1t : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
          simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
        have d2 : HasDerivAt (fun t : ℝ => Real.log (1 - t) - Real.log (1 - b))
            ((1 - x)⁻¹ * (-1)) x := by
          simpa using ((Real.hasDerivAt_log h1x_ne).comp x d1t).sub_const (Real.log (1 - b))
        have d3 : HasDerivAt (fun t : ℝ => 4 * (t - b)) 4 x := by
          simpa using ((hasDerivAt_id x).sub_const b).const_mul 4
        convert (d1.sub d2).sub d3 using 1
        ring
      have hMono_φ' : MonotoneOn φ' (Set.Ioo 0 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
        · exact fun x hx => (hDeriv2 x hx).continuousAt.continuousWithinAt
        · exact fun x hx => (hDeriv2 x (interior_subset hx)).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' := interior_subset hx
          rw [(hDeriv2 x hx').deriv]
          have hx0 : 0 < x := hx'.1
          have h1x : 0 < 1 - x := sub_pos.mpr hx'.2
          have hcalc : x⁻¹ + (1 - x)⁻¹ - 4 = (1 - 2 * x) ^ 2 / (x * (1 - x)) := by
            field_simp [hx0.ne', h1x.ne']
            ring
          rw [hcalc]
          exact div_nonneg (sq_nonneg _) (mul_nonneg hx0.le h1x.le)
      have hφb : φ b = 0 := by simp [φ]
      have hφ'b : φ' b = 0 := by simp [φ']
      have hAntitone : AntitoneOn φ (Set.Icc 0 b) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 b) hCont.continuousOn
        · intro x hx
          rw [interior_Icc] at hx
          exact (hDeriv1 x ⟨hx.1, hx.2.trans hb_lt1⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx_in : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hb_lt1⟩
          rw [(hDeriv1 x hx_in).deriv, ← hφ'b]
          exact hMono_φ' hx_in ⟨hb_pos, hb_lt1⟩ hx.2.le
      have hMonotone : MonotoneOn φ (Set.Icc b 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc b 1) hCont.continuousOn
        · intro x hx
          rw [interior_Icc] at hx
          exact (hDeriv1 x ⟨hb_pos.trans hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx_in : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hb_pos.trans hx.1, hx.2⟩
          rw [(hDeriv1 x hx_in).deriv, ← hφ'b]
          exact hMono_φ' ⟨hb_pos, hb_lt1⟩ hx_in hx.1.le
      have hφa : 0 ≤ φ a := by
        rw [← hφb]
        rcases le_total a b with hab | hba
        · exact hAntitone ⟨ha0, hab⟩ ⟨hb_pos.le, le_rfl⟩ hab
        · exact hMonotone ⟨le_rfl, hb_lt1.le⟩ ⟨hba, ha1⟩ hba
      dsimp [φ] at hφa
      linarith

/-- **Classical Pinsker Inequality (`classical_pinsker_divergence`):**
Joined directly with `OperationalSpace.DonskerVaradhan` (`IsSimplexDist`) and `ProbabilityCore.klDiv`:
`2 * tvDist(p, q)² ≤ divergence Finset.univ p.w q.w`. -/
theorem classical_pinsker_divergence {X : Type*} [Fintype X]
    (p q : FiniteProb.FinDist X)
    (hac : ∀ x : X, 0 < p.w x → 0 < q.w x) :
    2 * (FiniteProb.tvDist p q) ^ 2 ≤
      ProbabilityCore.klDiv (Finset.univ : Finset X) p.w q.w := by
  classical
  let sPos : Finset X := Finset.univ.filter (fun x => q.w x ≤ p.w x)
  let sNeg : Finset X := Finset.univ.filter (fun x => p.w x < q.w x)
  let a : ℝ := ∑ x ∈ sPos, p.w x
  let b : ℝ := ∑ x ∈ sPos, q.w x
  have hDisj : Disjoint sPos sNeg := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    linarith
  have hUnion : sPos ∪ sNeg = Finset.univ := by
    ext x
    simp only [Finset.mem_union, sPos, sNeg, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_of_true (le_or_gt (q.w x) (p.w x)) trivial
  have hNegP : ∑ x ∈ sNeg, p.w x = 1 - a := by
    have hs := Finset.sum_union hDisj (f := p.w)
    rw [hUnion, p.sum_eq_one] at hs
    linarith
  have hNegQ : ∑ x ∈ sNeg, q.w x = 1 - b := by
    have hs := Finset.sum_union hDisj (f := q.w)
    rw [hUnion, q.sum_eq_one] at hs
    linarith
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun x _ => p.nonneg x
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun x _ => q.nonneg x
  have ha1 : a ≤ 1 := by
    rw [← p.sum_eq_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => p.nonneg x
  have hb1 : b ≤ 1 := by
    rw [← q.sum_eq_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => q.nonneg x
  have hTV : FiniteProb.tvDist p q = a - b := by
    unfold FiniteProb.tvDist
    rw [← hUnion, Finset.sum_union hDisj]
    have hPos_abs : ∑ x ∈ sPos, |p.w x - q.w x| = a - b := by
      calc
        ∑ x ∈ sPos, |p.w x - q.w x| = ∑ x ∈ sPos, (p.w x - q.w x) :=
          Finset.sum_congr rfl fun x hx => abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hx).2)
        _ = a - b := by rw [Finset.sum_sub_distrib]
    have hNeg_abs : ∑ x ∈ sNeg, |p.w x - q.w x| = (1 - b) - (1 - a) := by
      calc
        ∑ x ∈ sNeg, |p.w x - q.w x| = ∑ x ∈ sNeg, (q.w x - p.w x) :=
          Finset.sum_congr rfl fun x hx => by
            rw [abs_of_neg (sub_neg.mpr (Finset.mem_filter.mp hx).2), neg_sub]
        _ = (1 - b) - (1 - a) := by rw [Finset.sum_sub_distrib, hNegQ, hNegP]
    rw [hPos_abs, hNeg_abs]
    ring
  have hac0 : 0 < a → 0 < b := fun ha => by
    by_contra hb_le
    have hb_eq : b = 0 := le_antisymm (not_lt.mp hb_le) hb0
    have hq_zero : ∀ x ∈ sPos, q.w x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ => q.nonneg x).mp hb_eq
    have hp_zero : ∀ x ∈ sPos, p.w x = 0 := fun x hx => by
      by_contra hpne
      linarith [hac x (lt_of_le_of_ne (p.nonneg x) (Ne.symm hpne)), hq_zero x hx]
    have ha_eq : a = 0 := Finset.sum_eq_zero hp_zero
    linarith
  have hac1 : 0 < 1 - a → 0 < 1 - b := fun h1a => by
    by_contra h1b_le
    have h1b_eq : 1 - b = 0 := le_antisymm (not_lt.mp h1b_le) (sub_nonneg.mpr hb1)
    rw [← hNegQ] at h1b_eq
    have hq_zero : ∀ x ∈ sNeg, q.w x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ => q.nonneg x).mp h1b_eq
    have hp_zero : ∀ x ∈ sNeg, p.w x = 0 := fun x hx => by
      by_contra hpne
      linarith [hac x (lt_of_le_of_ne (p.nonneg x) (Ne.symm hpne)), hq_zero x hx]
    have h1a_eq : 1 - a = 0 := by rw [← hNegP]; exact Finset.sum_eq_zero hp_zero
    linarith
  have hBin := binary_pinsker_ineq a b ha0 ha1 hb0 hb1 hac0 hac1
  have hKL_split : ProbabilityCore.klDiv (Finset.univ : Finset X) p.w q.w =
      (∑ x ∈ sPos, p.w x * (Real.log (p.w x) - Real.log (q.w x))) +
      (∑ x ∈ sNeg, p.w x * (Real.log (p.w x) - Real.log (q.w x))) := by
    unfold ProbabilityCore.klDiv
    rw [← hUnion, Finset.sum_union hDisj]
  have hPos_ineq : a * (Real.log a - Real.log b) ≤
      ∑ x ∈ sPos, p.w x * (Real.log (p.w x) - Real.log (q.w x)) := by
    rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
    · have hp_zero : ∀ x ∈ sPos, p.w x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ => p.nonneg x).mp ha_eq.symm
      rw [← ha_eq, zero_mul, Finset.sum_eq_zero fun x hx => by rw [hp_zero x hx, zero_mul]]
    · exact log_sum_ineq_finset sPos p.w q.w (fun x _ => p.nonneg x) (fun x _ => q.nonneg x)
        (fun x _ => hac x) (hac0 ha_pos)
  have hNeg_ineq : (1 - a) * (Real.log (1 - a) - Real.log (1 - b)) ≤
      ∑ x ∈ sNeg, p.w x * (Real.log (p.w x) - Real.log (q.w x)) := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr ha1) with h1a_eq | h1a_pos
    · have h1a_eq' : ∑ x ∈ sNeg, p.w x = 0 := by rw [hNegP, ← h1a_eq]
      have hp_zero : ∀ x ∈ sNeg, p.w x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ => p.nonneg x).mp h1a_eq'
      rw [← h1a_eq, zero_mul, Finset.sum_eq_zero fun x hx => by rw [hp_zero x hx, zero_mul]]
    · have h1b_pos : 0 < 1 - b := hac1 h1a_pos
      simpa [hNegP, hNegQ] using log_sum_ineq_finset sNeg p.w q.w (fun x _ => p.nonneg x)
        (fun x _ => q.nonneg x) (fun x _ => hac x) (by rw [hNegQ]; exact h1b_pos)
  rw [hTV, hKL_split]
  linarith

/-- **Classical Petz KL Chain Inequality (`petz_kl_chain_ineq`):**
The KL reconstruction error `D_KL(p ‖ R_{π,T}(T p))` is bounded by the relative-entropy drop
`D_KL(p ‖ π) - D_KL(T p ‖ T π)`. -/
theorem petz_kl_chain_ineq {X Y : Type*} [Fintype X] [Fintype Y]
    (π : FiniteProb.FinDist X) (T : FiniteProb.FinKernel X Y)
    (p : FiniteProb.FinDist X)
    (hπ : IsFullSupportPrior (Finset.univ : Finset X) π.w)
    (hTπ : ∀ y : Y, 0 < (FiniteProb.pushKernel T π).w y) :
    ProbabilityCore.klDiv (Finset.univ : Finset X) p.w
        (petzBayesRecovery π T (FiniteProb.pushKernel T p)).w ≤
      ProbabilityCore.klDiv (Finset.univ : Finset X) p.w π.w -
        ProbabilityCore.klDiv (Finset.univ : Finset Y)
          (FiniteProb.pushKernel T p).w
          (FiniteProb.pushKernel T π).w := by
  let Tp := FiniteProb.pushKernel T p
  let Tπ := FiniteProb.pushKernel T π
  let pRec := petzBayesRecovery π T Tp
  have hpRec_eq : ∀ x : X, pRec.w x = π.w x * ∑ y : Y, (T x).w y * (Tp.w y / Tπ.w y) := fun x => by
    simp only [pRec, petzBayesRecovery, FiniteProb.pushKernel]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [petzBayesKernel_apply_pos π T (hTπ y) x]
    ring
  have hpRec_pos : ∀ x : X, 0 < p.w x → 0 < pRec.w x := fun x hp => by
    have hex : ∃ y₀ : Y, 0 < (T x).w y₀ := by
      by_contra hno
      push Not at hno
      have h0 : ∀ y : Y, (T x).w y = 0 := fun y => le_antisymm (hno y) ((T x).nonneg y)
      have hs : ∑ y : Y, (T x).w y = 0 := Finset.sum_eq_zero fun y _ => h0 y
      linarith [(T x).sum_eq_one]
    obtain ⟨y₀, hy₀⟩ := hex
    have hTp_pos : 0 < Tp.w y₀ := lt_of_lt_of_le (mul_pos hp hy₀)
      (Finset.single_le_sum (fun x' _ => mul_nonneg (p.nonneg x') ((T x').nonneg y₀)) (Finset.mem_univ x))
    have hterm_pos : 0 < Tp.w y₀ * (petzBayesKernel π T y₀).w x := by
      rw [petzBayesKernel_apply_pos π T (hTπ y₀) x]
      exact mul_pos hTp_pos (div_pos (mul_pos (hπ.1 x (Finset.mem_univ x)) hy₀) (hTπ y₀))
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum
      (fun y _ => mul_nonneg (Tp.nonneg y) ((petzBayesKernel π T y).nonneg x)) (Finset.mem_univ y₀))
  have hTp_expand : ProbabilityCore.klDiv (Finset.univ : Finset Y) Tp.w Tπ.w =
      ∑ x : X, p.w x * ∑ y : Y, (T x).w y * (Real.log (Tp.w y) - Real.log (Tπ.w y)) := by
    unfold ProbabilityCore.klDiv
    have hterm : ∀ y : Y, Tp.w y * (Real.log (Tp.w y) - Real.log (Tπ.w y)) =
        (∑ x : X, p.w x * (T x).w y) * (Real.log (Tp.w y) - Real.log (Tπ.w y)) := fun _ => rfl
    simp_rw [hterm, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  have hDiff_eq : ProbabilityCore.klDiv (Finset.univ : Finset X) p.w π.w -
        ProbabilityCore.klDiv (Finset.univ : Finset X) p.w pRec.w =
      ∑ x : X, p.w x * (Real.log (pRec.w x) - Real.log (π.w x)) := by
    unfold ProbabilityCore.klDiv
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hx_le : ∀ x : X,
      p.w x * ∑ y : Y, (T x).w y * (Real.log (Tp.w y) - Real.log (Tπ.w y)) ≤
        p.w x * (Real.log (pRec.w x) - Real.log (π.w x)) := fun x => by
    rcases eq_or_lt_of_le (p.nonneg x) with hp0 | hpPos
    · rw [← hp0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ hpPos.le
      let R : ℝ := pRec.w x / π.w x
      have hπx : 0 < π.w x := hπ.1 x (Finset.mem_univ x)
      have hR_pos : 0 < R := div_pos (hpRec_pos x hpPos) hπx
      have hR_eq : ∑ y : Y, (T x).w y * (Tp.w y / Tπ.w y) = R := by
        dsimp [R]
        rw [hpRec_eq x, mul_div_cancel_left₀ _ hπx.ne']
      have hy_le : ∀ y : Y,
          (T x).w y * (Real.log (Tp.w y) - Real.log (Tπ.w y)) - (T x).w y * Real.log R ≤
            (T x).w y * ((Tp.w y / Tπ.w y) / R - 1) := fun y => by
        rcases eq_or_lt_of_le ((T x).nonneg y) with hk0 | hkPos
        · rw [← hk0]
          simp
        · have hTp_y : 0 < Tp.w y := lt_of_lt_of_le (mul_pos hpPos hkPos)
            (Finset.single_le_sum (fun x' _ => mul_nonneg (p.nonneg x') ((T x').nonneg y)) (Finset.mem_univ x))
          have hr_pos : 0 < Tp.w y / Tπ.w y := div_pos hTp_y (hTπ y)
          have hlog := Real.log_le_sub_one_of_pos (div_pos hr_pos hR_pos)
          rw [Real.log_div hr_pos.ne' hR_pos.ne', Real.log_div hTp_y.ne' (hTπ y).ne'] at hlog
          calc
            (T x).w y * (Real.log (Tp.w y) - Real.log (Tπ.w y)) - (T x).w y * Real.log R
                = (T x).w y * (Real.log (Tp.w y) - Real.log (Tπ.w y) - Real.log R) := by ring
            _ ≤ (T x).w y * ((Tp.w y / Tπ.w y) / R - 1) :=
                mul_le_mul_of_nonneg_left hlog hkPos.le
      have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hy_le y
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (T x).sum_eq_one, one_mul] at hsum
      have hRHS0 : ∑ y : Y, (T x).w y * ((Tp.w y / Tπ.w y) / R - 1) = 0 := by
        calc
          ∑ y : Y, (T x).w y * ((Tp.w y / Tπ.w y) / R - 1)
              = (∑ y : Y, (T x).w y * (Tp.w y / Tπ.w y)) / R - ∑ y : Y, (T x).w y := by
            simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, mul_div_assoc', ← Finset.sum_div]
          _ = R / R - 1 := by rw [hR_eq, (T x).sum_eq_one]
          _ = 0 := by rw [div_self hR_pos.ne', sub_self]
      rw [hRHS0] at hsum
      have hLogR : Real.log R = Real.log (pRec.w x) - Real.log (π.w x) :=
        Real.log_div (hpRec_pos x hpPos).ne' hπx.ne'
      linarith
  have hKL_ineq : ProbabilityCore.klDiv (Finset.univ : Finset Y) Tp.w Tπ.w ≤
      ProbabilityCore.klDiv (Finset.univ : Finset X) p.w π.w -
        ProbabilityCore.klDiv (Finset.univ : Finset X) p.w pRec.w := by
    rw [hTp_expand, hDiff_eq]
    exact Finset.sum_le_sum fun x _ => hx_le x
  linarith

/-- **Quantitative Approximate Petz Recovery Bound (`petz_approximate_recovery_bound`):**
If the relative-entropy pass-through loss `D_KL(p ‖ π) - D_KL(T p ‖ T π)` is at most `ε ≥ 0`,
then the Bayesian transpose recovery satisfies both:
1. `‖p - R_{π, T}(T p)‖₁ ≤ Real.sqrt (2 * ε)` (in `classicalBaseNormSpace.baseSeminorm`), and
2. `tvDist p (R_{π, T}(T p)) ≤ Real.sqrt (ε / 2)` (in `tvDist` / `baseDist`). -/
theorem petz_approximate_recovery_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (π : FiniteProb.FinDist X) (T : FiniteProb.FinKernel X Y)
    (p : FiniteProb.FinDist X) {ε : ℝ}
    (hπ : IsFullSupportPrior (Finset.univ : Finset X) π.w)
    (hTπ : ∀ y : Y, 0 < (FiniteProb.pushKernel T π).w y)
    (hLoss : ProbabilityCore.klDiv (Finset.univ : Finset X) p.w π.w -
        ProbabilityCore.klDiv (Finset.univ : Finset Y)
          (FiniteProb.pushKernel T p).w
          (FiniteProb.pushKernel T π).w ≤ ε) :
    (classicalBaseNormSpace X).baseSeminorm
        ((finDistToState p).val -
          (finDistToState (petzBayesRecovery π T (FiniteProb.pushKernel T p))).val) ≤
        Real.sqrt (2 * ε) ∧
      FiniteProb.tvDist p
        (petzBayesRecovery π T (FiniteProb.pushKernel T p)) ≤ Real.sqrt (ε / 2) := by
  let Tp := FiniteProb.pushKernel T p
  let pRec := petzBayesRecovery π T Tp
  have hpRec_pos : ∀ x : X, 0 < p.w x → 0 < pRec.w x := fun x hp => by
    have hex : ∃ y₀ : Y, 0 < (T x).w y₀ := by
      by_contra hno
      push Not at hno
      have h0 : ∀ y : Y, (T x).w y = 0 := fun y => le_antisymm (hno y) ((T x).nonneg y)
      have hs : ∑ y : Y, (T x).w y = 0 := Finset.sum_eq_zero fun y _ => h0 y
      linarith [(T x).sum_eq_one]
    obtain ⟨y₀, hy₀⟩ := hex
    have hTp_pos : 0 < Tp.w y₀ := lt_of_lt_of_le (mul_pos hp hy₀)
      (Finset.single_le_sum (fun x' _ => mul_nonneg (p.nonneg x') ((T x').nonneg y₀)) (Finset.mem_univ x))
    have hterm_pos : 0 < Tp.w y₀ * (petzBayesKernel π T y₀).w x := by
      rw [petzBayesKernel_apply_pos π T (hTπ y₀) x]
      exact mul_pos hTp_pos (div_pos (mul_pos (hπ.1 x (Finset.mem_univ x)) hy₀) (hTπ y₀))
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum
      (fun y _ => mul_nonneg (Tp.nonneg y) ((petzBayesKernel π T y).nonneg x)) (Finset.mem_univ y₀))
  have hPinsker := classical_pinsker_divergence p pRec hpRec_pos
  have hChain := petz_kl_chain_ineq π T p hπ hTπ
  have hTV_sq : (FiniteProb.tvDist p pRec) ^ 2 ≤ ε / 2 := by linarith
  have hTV_le : FiniteProb.tvDist p pRec ≤ Real.sqrt (ε / 2) :=
    (Real.le_sqrt_of_sq_le hTV_sq)
  have hNorm_eq : (classicalBaseNormSpace X).baseSeminorm
      ((finDistToState p).val - (finDistToState pRec).val) =
      2 * FiniteProb.tvDist p pRec := by
    rw [← classical_baseDist_eq_tvDist p pRec]
    unfold BaseNormSpace.baseDist
    ring
  have hNorm_le : (classicalBaseNormSpace X).baseSeminorm
      ((finDistToState p).val - (finDistToState pRec).val) ≤ Real.sqrt (2 * ε) := by
    rw [hNorm_eq]
    have hSqrtEq : 2 * Real.sqrt (ε / 2) = Real.sqrt (2 * ε) := by
      calc
        2 * Real.sqrt (ε / 2) = Real.sqrt (2 ^ 2) * Real.sqrt (ε / 2) := by
          rw [Real.sqrt_sq (by norm_num)]
        _ = Real.sqrt (2 ^ 2 * (ε / 2)) := (Real.sqrt_mul (by norm_num) _).symm
        _ = Real.sqrt (2 * ε) := by ring_nf
    linarith [hTV_le, hSqrtEq]
  exact ⟨hNorm_le, hTV_le⟩

/-- Zero relative-entropy drop forces exact classical Petz recovery `R_{π,T}(T p) = p`. -/
theorem petz_zero_kl_loss_exact {X Y : Type*} [Fintype X] [Fintype Y]
    (π : FiniteProb.FinDist X) (T : FiniteProb.FinKernel X Y)
    (p : FiniteProb.FinDist X)
    (hπ : IsFullSupportPrior (Finset.univ : Finset X) π.w)
    (hTπ : ∀ y : Y, 0 < (FiniteProb.pushKernel T π).w y)
    (hZero : ProbabilityCore.klDiv (Finset.univ : Finset X) p.w π.w -
        ProbabilityCore.klDiv (Finset.univ : Finset Y)
          (FiniteProb.pushKernel T p).w
          (FiniteProb.pushKernel T π).w = 0) :
    petzBayesRecovery π T (FiniteProb.pushKernel T p) = p := by
  have hBound := (petz_approximate_recovery_bound π T p hπ hTπ (le_of_eq hZero)).2
  simp only [zero_div, Real.sqrt_zero] at hBound
  have htv0 : FiniteProb.tvDist p
      (petzBayesRecovery π T (FiniteProb.pushKernel T p)) = 0 :=
    le_antisymm hBound (FiniteProb.tvDist_nonneg _ _)
  exact ((FiniteProb.tvDist_eq_zero_iff _ _).mp htv0).symm

/-- Pearson `χ²`-divergence `∑ x, (p(x) - q(x))² / q(x)` on a finite carrier. -/
noncomputable def chi2Div {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ :=
  ∑ x : X, if q x = 0 then 0 else (p x - q x) ^ 2 / q x

/-- **Cauchy–Schwarz `χ²`-to-`L¹` Bound (`chi2_bounds_l1_sq`):**
`(∑ x, |p(x) - q(x)|)² ≤ χ²(p ‖ q)` whenever `q` is a full-support simplex distribution. -/
theorem chi2_bounds_l1_sq {X : Type*} [Fintype X]
    (p q : FiniteProb.FinDist X) (hq : ∀ x : X, 0 < q.w x) :
    (∑ x : X, |p.w x - q.w x|) ^ 2 ≤ chi2Div p.w q.w := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X)
    (fun x => |p.w x - q.w x| / Real.sqrt (q.w x)) (fun x => Real.sqrt (q.w x))
  have hL : (∑ x : X, (|p.w x - q.w x| / Real.sqrt (q.w x)) * Real.sqrt (q.w x)) =
      ∑ x : X, |p.w x - q.w x| := by
    refine Finset.sum_congr rfl fun x _ => ?_
    exact div_mul_cancel_of_imp fun h => absurd h (Real.sqrt_pos.mpr (hq x)).ne'
  have hR1 : (∑ x : X, (|p.w x - q.w x| / Real.sqrt (q.w x)) ^ 2) = chi2Div p.w q.w := by
    unfold chi2Div
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [if_neg (hq x).ne', div_pow, sq_abs, Real.sq_sqrt (hq x).le]
  have hR2 : (∑ x : X, (Real.sqrt (q.w x)) ^ 2) = 1 := by
    calc
      ∑ x : X, (Real.sqrt (q.w x)) ^ 2 = ∑ x : X, q.w x :=
        Finset.sum_congr rfl fun x _ => Real.sq_sqrt (q.nonneg x)
      _ = 1 := q.sum_eq_one
  rw [hL, hR1, hR2, mul_one] at hCS
  exact hCS

/-- **`ε`-Pass-Through Stability (`epsilon_passthrough_stability`):**
When two states `p, q` suffer relative-entropy pass-through losses at most `ε₁, ε₂ ≥ 0` under
Markov kernel `T` relative to full-support prior `π`, distinguishability passes through `T` up to
`Real.sqrt (ε₁ / 2) + Real.sqrt (ε₂ / 2)` (upgrading zero-loss equality to quantitative
`ε`-stability via `PositiveUnitMap.baseDist_dpi` + `petz_approximate_recovery_bound`). -/
theorem epsilon_passthrough_stability {X Y : Type*} [Fintype X] [Fintype Y]
    (π : FiniteProb.FinDist X) (T : FiniteProb.FinKernel X Y)
    (p q : FiniteProb.FinDist X) {ε₁ ε₂ : ℝ}
    (hπ : IsFullSupportPrior (Finset.univ : Finset X) π.w)
    (hTπ : ∀ y : Y, 0 < (FiniteProb.pushKernel T π).w y)
    (hLoss₁ : ProbabilityCore.klDiv (Finset.univ : Finset X) p.w π.w -
        ProbabilityCore.klDiv (Finset.univ : Finset Y)
          (FiniteProb.pushKernel T p).w
          (FiniteProb.pushKernel T π).w ≤ ε₁)
    (hLoss₂ : ProbabilityCore.klDiv (Finset.univ : Finset X) q.w π.w -
        ProbabilityCore.klDiv (Finset.univ : Finset Y)
          (FiniteProb.pushKernel T q).w
          (FiniteProb.pushKernel T π).w ≤ ε₂) :
    (classicalBaseNormSpace X).baseDist (finDistToState p).val (finDistToState q).val -
        (Real.sqrt (ε₁ / 2) + Real.sqrt (ε₂ / 2)) ≤
      (classicalBaseNormSpace Y).baseDist
        ((finKernelChannel T).applyState (finDistToState p)).val
        ((finKernelChannel T).applyState (finDistToState q)).val := by
  let Tp := FiniteProb.pushKernel T p
  let Tq := FiniteProb.pushKernel T q
  let pRec := petzBayesRecovery π T Tp
  let qRec := petzBayesRecovery π T Tq
  have hpB := (petz_approximate_recovery_bound π T p hπ hTπ hLoss₁).2
  have hqB := (petz_approximate_recovery_bound π T q hπ hTπ hLoss₂).2
  have hDPI := (petzBayesChannel π T).baseDist_dpi (finDistToState Tp) (finDistToState Tq)
  have hTri1 := (classicalBaseNormSpace X).baseDist_triangle
    (finDistToState p).val (finDistToState pRec).val (finDistToState q).val
  have hTri2 := (classicalBaseNormSpace X).baseDist_triangle
    (finDistToState pRec).val (finDistToState qRec).val (finDistToState q).val
  rw [classical_baseDist_eq_tvDist p pRec] at hTri1
  rw [(classicalBaseNormSpace X).baseDist_symm (finDistToState qRec).val (finDistToState q).val,
    classical_baseDist_eq_tvDist q qRec] at hTri2
  have hRecEq1 : (petzBayesChannel π T).applyState (finDistToState Tp) = finDistToState pRec :=
    finKernelChannel_applyState (petzBayesKernel π T) Tp
  have hRecEq2 : (petzBayesChannel π T).applyState (finDistToState Tq) = finDistToState qRec :=
    finKernelChannel_applyState (petzBayesKernel π T) Tq
  rw [hRecEq1, hRecEq2] at hDPI
  rw [finKernelChannel_applyState T p, finKernelChannel_applyState T q]
  linarith


end ProbabilityCore.ClassicalRecovery

namespace ProbabilityCore

noncomputable abbrev binary_pinsker := @ProbabilityCore.ClassicalRecovery.binary_pinsker_ineq
noncomputable abbrev classical_pinsker := @ProbabilityCore.ClassicalRecovery.classical_pinsker_divergence

end ProbabilityCore
