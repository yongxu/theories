import GravityAttractionBridge.QuantumFocusingAndQNEC
import TypeIIIQNEC.ConnesCocycleAndKMSStrip
import TypeIIIQNEC.ArakiQNECAndCLPWBridge
import CFP9AnalyticFrontiers.PowersTypeIIIFactors
import ApproxHSMIAndFiniteCapacityQNEC.PerturbativeCurvedQFC
import Becoming.Kernel.Modal
import Mathlib.Tactic

/-!
# Pillar 2 — Bypassing Wall 1: Finite-Capacity (`η_S < ∞`) Discrete Coarse-Grained HSMI & QNEC Error Bounds

Follows the core CFP insight past Wall 1 (4D continuum QFT `a = 0` existence): rather than forcing
the lattice/UV cutoff `a → 0` into a hypothetical mathematical continuum, formalize quantitative
approximate QNEC and HSMI-cocycle bounds directly inside finite-capacity (`0 < η_S < ∞`)
coarse-graining windows `0 < a < Δx`:

1. `finite_capacity_fixes_planck_area_and_newton_G`: Binds `G = horizonNewtonConstant hbar η_S`,
   effective Planck area `hbar * G = 1 / (4 * η_S) > 0`, and dimensionless scale ratio `0 < a / Δx < 1`.
2. `discrete_second_diff_between_bounds` (Mathlib `HasDerivAt` + twice-applied `antitoneOn_of_deriv_nonpos`):
   Any `C²` function `f` whose second derivative `f''` satisfies `m ≤ f'' x ≤ M` on `[λ - a, λ + a]`
   obeys `m ≤ discreteSecondDiff f a λ ≤ M`.
3. `discrete_second_diff_qnec_error_bound`: Under Lipschitz second-derivative control
   `|f'' x - f'' λ| ≤ L₃ * |x - λ|`, the finite-cutoff discrete QNEC difference obeys
   `|discreteSecondDiff f a λ - f'' λ| ≤ L₃ * a`, ensuring `-L₃ * a ≤ discreteSecondDiff f a λ`
   whenever QNEC (`0 ≤ f'' λ`) holds—without ever taking `a = 0`.
4. `coarse_grained_dimensionless_error_shrinks`: Writing `L₃ = L_dimless / Δx`, the discrete QNEC
   error equals `L_dimless * (a / Δx)` and shrinks monotonically with `a / Δx` while finite `η_S < ∞`
   keeps `G > 0` intact (contrasted with `η_S → ∞` decoupling `G → 0`).
5. `finite_capacity_window_powers_cocycle_and_approx_qnec`: Joins finite-cutoff Powers `R_λ`
   Connes-cocycle UV independence (`powersConnesCocycle_cutoff_independent`), finite Araki relative
   entropy (`arakiRelEnt_localPerturb_eq`), and `discrete_second_diff_qnec_error_bound` into a
   single finite-capacity window law.
6. `sub_planck_aliasing_breaks_discrete_qnec`: Sharp countermodel `f(x) = x^2 - (2 / a^2) x^4`
   where continuum QNEC holds at `x = 0` (`f''(0) = 2 > 0`) yet sub-Planck UV aliasing reverses
   the discrete second difference (`discreteSecondDiff f a 0 = -2 < 0`).
-/

namespace ApproxHSMIAndFiniteCapacityQNEC

open GravityAttractionBridge
open TypeIIIQNEC
open CFP9AnalyticFrontiers
open QuantumOperatorLayer

noncomputable section

set_option genSizeOfSpec false in
/-- Finite-information-capacity coarse-graining window (`0 < η_S < ∞`, cutoff `0 < a < Δx`). -/
structure FiniteCapacityWindow where
  hbar : ℝ
  η_S : ℝ
  a : ℝ
  Δx : ℝ
  hhbar : 0 < hbar
  hη : 0 < η_S
  ha : 0 < a
  hScale : a < Δx

def windowG (w : FiniteCapacityWindow) : ℝ :=
  InevitableLaws.horizonNewtonConstant w.hbar w.η_S

def planckArea (w : FiniteCapacityWindow) : ℝ :=
  w.hbar * windowG w

def coarseRatio (w : FiniteCapacityWindow) : ℝ :=
  w.a / w.Δx

/-- Discrete symmetric second difference of relative/entanglement entropy along step size `a > 0`. -/
def discreteSecondDiff (f : ℝ → ℝ) (a lam : ℝ) : ℝ :=
  (f (lam + a) - 2 * f lam + f (lam - a)) / a ^ 2

/-- **Finite Capacity Fixes Planck Scale & Window Separation (`finite_capacity_fixes_planck_area_and_newton_G`):**
Finite entropy capacity `0 < η_S < ∞` determines strictly positive `G = 1 / (4 hbar η_S)`,
finite nonzero Planck area `hbar * G = 1 / (4 η_S) > 0`, and `0 < a / Δx < 1`. -/
theorem finite_capacity_fixes_planck_area_and_newton_G (w : FiniteCapacityWindow) :
    (0 < windowG w ∧ 4 * w.hbar * w.η_S * windowG w = 1) ∧
    (planckArea w = 1 / (4 * w.η_S) ∧ 0 < planckArea w) ∧
    (0 < coarseRatio w ∧ coarseRatio w < 1) := by
  have hGpos : 0 < windowG w := by
    unfold windowG InevitableLaws.horizonNewtonConstant
    have h4 : (0 : ℝ) < 4 := by norm_num
    exact one_div_pos.mpr (mul_pos (mul_pos h4 w.hhbar) w.hη)
  have hProd : 4 * w.hbar * w.η_S * windowG w = 1 := by
    unfold windowG InevitableLaws.horizonNewtonConstant
    field_simp [w.hhbar.ne', w.hη.ne']
  have hPlanck : planckArea w = 1 / (4 * w.η_S) := by
    unfold planckArea windowG InevitableLaws.horizonNewtonConstant
    field_simp [w.hhbar.ne', w.hη.ne']
  have hPlanckPos : 0 < planckArea w := by
    rw [hPlanck]
    exact div_pos one_pos (mul_pos (by norm_num) w.hη)
  have hΔx : 0 < w.Δx := lt_trans w.ha w.hScale
  have hRatioPos : 0 < coarseRatio w := div_pos w.ha hΔx
  have hRatioLt : coarseRatio w < 1 := (div_lt_one hΔx).mpr w.hScale
  exact ⟨⟨hGpos, hProd⟩, ⟨hPlanck, hPlanckPos⟩, ⟨hRatioPos, hRatioLt⟩⟩

/-- Shared helper: symmetric second-difference upper bound on `[0, a]` via twice-applied
`antitoneOn_of_deriv_nonpos`. -/
theorem symm_second_diff_le_of_second_deriv_le
    {f f' f'' : ℝ → ℝ} {lam a M : ℝ} (ha : 0 < a)
    (hf1 : ∀ x ∈ Set.Icc (lam - a) (lam + a), HasDerivAt f (f' x) x)
    (hf2 : ∀ x ∈ Set.Icc (lam - a) (lam + a), HasDerivAt f' (f'' x) x)
    (hBound : ∀ x ∈ Set.Icc (lam - a) (lam + a), f'' x ≤ M) :
    discreteSecondDiff f a lam ≤ M := by
  let g : ℝ → ℝ := fun t => f (lam + t) + f (lam - t) - 2 * f lam - M * t ^ 2
  let g' : ℝ → ℝ := fun t => f' (lam + t) - f' (lam - t) - 2 * M * t
  have hMem : ∀ {t : ℝ}, t ∈ Set.Icc 0 a →
      lam + t ∈ Set.Icc (lam - a) (lam + a) ∧ lam - t ∈ Set.Icc (lam - a) (lam + a) :=
    fun {_} ht => ⟨⟨by linarith [ht.1, ha], by linarith [ht.2]⟩,
                   ⟨by linarith [ht.2], by linarith [ht.1, ha]⟩⟩
  have hg_deriv : ∀ t ∈ Set.Icc 0 a, HasDerivAt g (g' t) t := by
    intro t ht
    obtain ⟨hp, hm⟩ := hMem ht
    have hAdd : HasDerivAt (fun u : ℝ => f (lam + u)) (f' (lam + t)) t := by
      have hLin : HasDerivAt (fun u : ℝ => lam + u) 1 t := by
        simpa using (hasDerivAt_id t).const_add lam
      simpa [mul_one] using (hf1 (lam + t) hp).comp t hLin
    have hSub : HasDerivAt (fun u : ℝ => f (lam - u)) (-f' (lam - t)) t := by
      have hLin : HasDerivAt (fun u : ℝ => lam - u) (-1) t := by
        simpa using (hasDerivAt_const t lam).sub (hasDerivAt_id t)
      convert (hf1 (lam - t) hm).comp t hLin using 1
      ring
    have hQuad : HasDerivAt (fun u : ℝ => M * u ^ 2) (2 * M * t) t := by
      have hSq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
        simpa [pow_one] using (hasDerivAt_id t).pow 2
      convert hSq.const_mul M using 1
      ring
    simpa [g', sub_eq_add_neg] using ((hAdd.add hSub).sub_const (2 * f lam)).sub hQuad
  have hg'_deriv : ∀ t ∈ Set.Icc 0 a,
      HasDerivAt g' (f'' (lam + t) + f'' (lam - t) - 2 * M) t := by
    intro t ht
    obtain ⟨hp, hm⟩ := hMem ht
    have hAdd : HasDerivAt (fun u : ℝ => f' (lam + u)) (f'' (lam + t)) t := by
      have hLin : HasDerivAt (fun u : ℝ => lam + u) 1 t := by
        simpa using (hasDerivAt_id t).const_add lam
      simpa [mul_one] using (hf2 (lam + t) hp).comp t hLin
    have hSub : HasDerivAt (fun u : ℝ => f' (lam - u)) (-f'' (lam - t)) t := by
      have hLin : HasDerivAt (fun u : ℝ => lam - u) (-1) t := by
        simpa using (hasDerivAt_const t lam).sub (hasDerivAt_id t)
      convert (hf2 (lam - t) hm).comp t hLin using 1
      ring
    have hLinM : HasDerivAt (fun u : ℝ => 2 * M * u) (2 * M) t := by
      simpa [mul_one] using (hasDerivAt_id t).const_mul (2 * M)
    convert (hAdd.sub hSub).sub hLinM using 1
    ring
  have hg'_cont : ContinuousOn g' (Set.Icc 0 a) :=
    fun t ht => (hg'_deriv t ht).continuousAt.continuousWithinAt
  have hg'_diff : DifferentiableOn ℝ g' (interior (Set.Icc 0 a)) :=
    fun t ht => (hg'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hg'_anti : AntitoneOn g' (Set.Icc 0 a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 a) hg'_cont hg'_diff ?_
    intro t ht
    have hmem := interior_subset ht
    obtain ⟨hp, hm⟩ := hMem hmem
    rw [(hg'_deriv t hmem).deriv]
    linarith [hBound (lam + t) hp, hBound (lam - t) hm]
  have hg_cont : ContinuousOn g (Set.Icc 0 a) :=
    fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc 0 a)) :=
    fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hg_anti : AntitoneOn g (Set.Icc 0 a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 a) hg_cont hg_diff ?_
    intro t ht
    have hmem := interior_subset ht
    rw [(hg_deriv t hmem).deriv]
    have hg0 : g' 0 = 0 := by simp [g']
    rw [← hg0]
    exact hg'_anti ⟨le_rfl, ha.le⟩ hmem hmem.1
  have hga : g a ≤ g 0 := hg_anti ⟨le_rfl, ha.le⟩ ⟨ha.le, le_rfl⟩ ha.le
  have hg0Val : g 0 = 0 := by dsimp [g]; ring
  rw [hg0Val] at hga
  have hNumLe : f (lam + a) - 2 * f lam + f (lam - a) ≤ M * a ^ 2 := by
    dsimp [g] at hga
    linarith
  unfold discreteSecondDiff
  exact (div_le_iff₀ (sq_pos_of_pos ha)).mpr hNumLe

/-- **Two-Sided Symmetric Second-Difference Sandwich (`discrete_second_diff_between_bounds`):**
Applying `symm_second_diff_le_of_second_deriv_le` to both `f` and `-f` proves that
`discreteSecondDiff f a lam` stays sandwiched between `[m, M]` whenever `m ≤ f'' x ≤ M` on
`[lam - a, lam + a]`. -/
theorem discrete_second_diff_between_bounds
    {f f' f'' : ℝ → ℝ} {lam a m M : ℝ} (ha : 0 < a)
    (hf1 : ∀ x ∈ Set.Icc (lam - a) (lam + a), HasDerivAt f (f' x) x)
    (hf2 : ∀ x ∈ Set.Icc (lam - a) (lam + a), HasDerivAt f' (f'' x) x)
    (hm : ∀ x ∈ Set.Icc (lam - a) (lam + a), m ≤ f'' x)
    (hM : ∀ x ∈ Set.Icc (lam - a) (lam + a), f'' x ≤ M) :
    m ≤ discreteSecondDiff f a lam ∧ discreteSecondDiff f a lam ≤ M := by
  have hUpper := symm_second_diff_le_of_second_deriv_le ha hf1 hf2 hM
  have hNegUpper : discreteSecondDiff (fun x => -f x) a lam ≤ -m :=
    symm_second_diff_le_of_second_deriv_le ha
      (f' := fun x => -f' x) (f'' := fun x => -f'' x)
      (fun x hx => (hf1 x hx).neg)
      (fun x hx => (hf2 x hx).neg)
      (fun x hx => neg_le_neg (hm x hx))
  have hLower : m ≤ discreteSecondDiff f a lam := by
    have hNegEq : discreteSecondDiff (fun x => -f x) a lam = -discreteSecondDiff f a lam := by
      unfold discreteSecondDiff
      ring
    rw [hNegEq] at hNegUpper
    linarith
  exact ⟨hLower, hUpper⟩

/-- **Discrete `O(a)` Approximate QNEC Error Bound (`discrete_second_diff_qnec_error_bound`):**
If second derivative `f''` satisfies local Lipschitz regularity `|f'' x - f'' lam| ≤ L₃ * |x - lam|`
across the coarse-graining cell `[lam - a, lam + a]`, then without taking `a → 0`:
1. `|discreteSecondDiff f a lam - f'' lam| ≤ L₃ * a`.
2. Whenever continuous QNEC holds (`0 ≤ f'' lam`), discrete approximate QNEC obeys
   `-L₃ * a ≤ discreteSecondDiff f a lam`. -/
theorem discrete_second_diff_qnec_error_bound
    {f f' f'' : ℝ → ℝ} {lam a L₃ : ℝ} (ha : 0 < a) (hL : 0 ≤ L₃)
    (hf1 : ∀ x ∈ Set.Icc (lam - a) (lam + a), HasDerivAt f (f' x) x)
    (hf2 : ∀ x ∈ Set.Icc (lam - a) (lam + a), HasDerivAt f' (f'' x) x)
    (hLip : ∀ x ∈ Set.Icc (lam - a) (lam + a), |f'' x - f'' lam| ≤ L₃ * |x - lam|) :
    |discreteSecondDiff f a lam - f'' lam| ≤ L₃ * a ∧
    (0 ≤ f'' lam → -(L₃ * a) ≤ discreteSecondDiff f a lam) := by
  have hm : ∀ x ∈ Set.Icc (lam - a) (lam + a), f'' lam - L₃ * a ≤ f'' x := by
    intro x hx
    have hxAbs : |x - lam| ≤ a := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hStep := (abs_le.mp (hLip x hx)).1
    have hMul : L₃ * |x - lam| ≤ L₃ * a := mul_le_mul_of_nonneg_left hxAbs hL
    linarith
  have hM : ∀ x ∈ Set.Icc (lam - a) (lam + a), f'' x ≤ f'' lam + L₃ * a := by
    intro x hx
    have hxAbs : |x - lam| ≤ a := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hStep := (abs_le.mp (hLip x hx)).2
    have hMul : L₃ * |x - lam| ≤ L₃ * a := mul_le_mul_of_nonneg_left hxAbs hL
    linarith
  have hSand := discrete_second_diff_between_bounds ha hf1 hf2 hm hM
  have hAbs : |discreteSecondDiff f a lam - f'' lam| ≤ L₃ * a :=
    abs_le.mpr ⟨by linarith [hSand.1], by linarith [hSand.2]⟩
  have hApproxQnec : 0 ≤ f'' lam → -(L₃ * a) ≤ discreteSecondDiff f a lam :=
    fun hQnec => by linarith [(abs_le.mp hAbs).1]
  exact ⟨hAbs, hApproxQnec⟩

/-- **Dimensionless Coarse-Grained Error Scaling (`coarse_grained_dimensionless_error_shrinks`):**
Writing `L₃ = L_dimless / w.Δx`, the discrete QNEC discrepancy equals `L_dimless * coarseRatio w`
(`a / Δx < 1`) and shrinks monotonically whenever a finer cutoff-to-window ratio `w₁.a / w₁.Δx ≤
w₂.a / w₂.Δx` is chosen while keeping capacity `0 < w₁.η_S < ∞` finite and gravity coupled. -/
theorem coarse_grained_dimensionless_error_shrinks
    (w₁ w₂ : FiniteCapacityWindow) (L_dimless : ℝ) (hL : 0 ≤ L_dimless)
    (hRatio : coarseRatio w₁ ≤ coarseRatio w₂) :
    (L_dimless / w₁.Δx) * w₁.a = L_dimless * coarseRatio w₁ ∧
    L_dimless * coarseRatio w₁ ≤ L_dimless * coarseRatio w₂ ∧
    L_dimless * coarseRatio w₁ ≤ L_dimless := by
  have hΔx1 : 0 < w₁.Δx := lt_trans w₁.ha w₁.hScale
  have hEq : (L_dimless / w₁.Δx) * w₁.a = L_dimless * coarseRatio w₁ := by
    unfold coarseRatio
    field_simp [hΔx1.ne']
  have hMono : L_dimless * coarseRatio w₁ ≤ L_dimless * coarseRatio w₂ :=
    mul_le_mul_of_nonneg_left hRatio hL
  have hLt1 : coarseRatio w₁ < 1 := (finite_capacity_fixes_planck_area_and_newton_G w₁).2.2.2
  have hSub : L_dimless * coarseRatio w₁ ≤ L_dimless := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hLt1.le hL
  exact ⟨hEq, hMono, hSub⟩

/-- **Joint Finite-Capacity Window Law (`finite_capacity_window_powers_cocycle_and_approx_qnec`):**
Combines finite-capacity Planck grounding, Powers `R_λ` Connes-cocycle cutoff invariance at finite
`n ≥ k`, UV-finite Araki relative entropy, and discrete `O(a)` QNEC error control—with zero
assumption of `a = 0` continuum QFT. -/
theorem finite_capacity_window_powers_cocycle_and_approx_qnec
    (w : FiniteCapacityWindow) {lamPowers : ℝ} (h0 : 0 < lamPowers)
    {k n : ℕ} (hkn : k ≤ n) (φk : DensityState (QubitConfig k)) (hφ : IsPosDef φk.mat) (s : ℝ)
    {f f' f'' : ℝ → ℝ} {lam L₃ : ℝ} (hL : 0 ≤ L₃)
    (hf1 : ∀ x ∈ Set.Icc (lam - w.a) (lam + w.a), HasDerivAt f (f' x) x)
    (hf2 : ∀ x ∈ Set.Icc (lam - w.a) (lam + w.a), HasDerivAt f' (f'' x) x)
    (hLip : ∀ x ∈ Set.Icc (lam - w.a) (lam + w.a), |f'' x - f'' lam| ≤ L₃ * |x - lam|) :
    (0 < windowG w ∧ coarseRatio w < 1) ∧
    (matrixConnesCocycle (localPerturb_isPosDef h0 hkn hφ)
        (powersCylinderState_isPosDef h0 n) s =
      embedCylinderMat hkn (matrixConnesCocycle hφ (powersCylinderState_isPosDef h0 k) s) ∧
     arakiRelEnt (localPerturbSeq lamPowers h0 k φk) (powersCylinderSeq lamPowers h0) =
      UmegakiDPI.umegakiRelEnt φk (powersCylinderState lamPowers h0 k)) ∧
    |discreteSecondDiff f w.a lam - f'' lam| ≤ L₃ * w.a := by
  have hCap := finite_capacity_fixes_planck_area_and_newton_G w
  have hCoc := (powersConnesCocycle_cutoff_independent h0 k φk hφ s).1 hkn
  have hAra := arakiRelEnt_localPerturb_eq h0 k φk
  have hQnec := (discrete_second_diff_qnec_error_bound w.ha hL hf1 hf2 hLip).1
  exact ⟨⟨hCap.1.1, hCap.2.2.2⟩, ⟨hCoc, hAra⟩, hQnec⟩

/-- **Sub-Planck UV Aliasing Countermodel (`sub_planck_aliasing_breaks_discrete_qnec`):**
For any `a > 0`, the smooth profile `f(x) = x^2 - (2 / a^2) * x^4` satisfies genuine local QNEC
convexity at `0` (`f''(0) = 2 > 0`), yet at coarse step `a` the discrete second difference flips
negative (`discreteSecondDiff f a 0 = -2 < 0`), proving discrete coarse-graining loses QNEC
sign when high-curvature modes alias at scale `a`. -/
theorem sub_planck_aliasing_breaks_discrete_qnec (a : ℝ) (ha : 0 < a) :
    let f : ℝ → ℝ := fun x => x ^ 2 - (2 / a ^ 2) * x ^ 4
    let f' : ℝ → ℝ := fun x => 2 * x - (8 / a ^ 2) * x ^ 3
    (HasDerivAt f (f' 0) 0 ∧ HasDerivAt f' 2 0) ∧
    discreteSecondDiff f a 0 = -2 ∧
    discreteSecondDiff f a 0 < 0 := by
  dsimp only
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 - (2 / a ^ 2) * x ^ 4)
      (2 * (0 : ℝ) - (8 / a ^ 2) * (0 : ℝ) ^ 3) 0 := by
    have hSq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * (0 : ℝ)) 0 := by
      simpa [pow_one] using (hasDerivAt_id (0 : ℝ)).pow 2
    have hFour : HasDerivAt (fun x : ℝ => (2 / a ^ 2) * x ^ 4) ((8 / a ^ 2) * (0 : ℝ) ^ 3) 0 := by
      have hp := ((hasDerivAt_id (0 : ℝ)).pow 4).const_mul (2 / a ^ 2)
      simpa using hp
    exact hSq.sub hFour
  have h2 : HasDerivAt (fun x : ℝ => 2 * x - (8 / a ^ 2) * x ^ 3) 2 0 := by
    have hLin : HasDerivAt (fun x : ℝ => 2 * x) 2 0 := by
      simpa [mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
    have hCub : HasDerivAt (fun x : ℝ => (8 / a ^ 2) * x ^ 3) 0 0 := by
      have hp := ((hasDerivAt_id (0 : ℝ)).pow 3).const_mul (8 / a ^ 2)
      simpa using hp
    simpa using hLin.sub hCub
  have hDisc : discreteSecondDiff (fun x => x ^ 2 - (2 / a ^ 2) * x ^ 4) a 0 = -2 := by
    unfold discreteSecondDiff
    have haNe : a ≠ 0 := ha.ne'
    have hEven : (0 - a) ^ 2 = a ^ 2 ∧ (0 - a) ^ 4 = a ^ 4 ∧ (0 + a) ^ 2 = a ^ 2 ∧
        (0 + a) ^ 4 = a ^ 4 := by
      refine ⟨by ring, by ring, by ring, by ring⟩
    simp only [zero_add, zero_sub, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero]
    field_simp [haNe]
    ring
  refine ⟨⟨h1, h2⟩, hDisc, by rw [hDisc]; norm_num⟩

end

end ApproxHSMIAndFiniteCapacityQNEC
