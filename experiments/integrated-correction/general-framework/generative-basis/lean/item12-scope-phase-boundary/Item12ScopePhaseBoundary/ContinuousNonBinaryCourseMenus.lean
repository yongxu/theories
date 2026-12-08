import Mathlib.Tactic
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence

/-!
# Continuous & Compact-Interval $N$-Player Course Menus (`Item12ScopePhaseBoundary.ContinuousNonBinaryCourseMenus`)

Row `IT12E`, Pillar 3. `L2` Mathlib Std-3 module (`{propext, Classical.choice, Quot.sound}`,
zero `sorry`/`admit`/`axiom`/`lemma`/`private`/`class`/`instance`, zero `UniversalKernel`,
zero restricted-word identifiers, zero market vocabulary).

Formally closes the remaining open part of `07-SIGNIFICANCE.md §10` ("The menu's shape on courses:
continuous and non-binary course menus remain open"):
1. **Continuous Compact Menu & $N$-Player Shared-Renewal Game (`N ≥ 2`):**
   - `ContMenu (M x : ℝ) : Prop := 0 ≤ x ∧ x ≤ M`
   - `ContMenuWidens`, `contMenuWidens_iff_lt`: compact-interval widening `[0, M₁] ⊂ [0, M₂]`
     characterized cleanly by `M₁ < M₂`.
   - `sharedPoolReserve`, `sharedPoolReturn`, `ContPureNash`, `xOpt`, `xNE`, `xOpt_lt_xNE`.
2. **Exact Elementary Equilibrium Uniqueness & Continuous Menu-Widening Nash Obstruction:**
   - `continuous_menu_unique_nash_at_cap`: For `2 ≤ N`, `0 < M ≤ xNE`, `(M, ..., M)` is the
     GLOBAL UNIQUE `ContPureNash` on `[0, M]^N`.
   - `continuous_menu_unique_nash_unconstrained`: For `2 ≤ N`, `xNE ≤ M`, `(xNE, ..., xNE)` is
     the GLOBAL UNIQUE `ContPureNash` on `[0, M]^N` (pure `nlinarith` uniqueness, zero calculus).
   - `continuous_menu_widening_nash_obstruction`: Widening `[0, M₁]` to `[0, M₂]` (`xOpt ≤ M₁ < M₂`,
     `M₁ < xNE`) shifts the unique equilibrium, strictly drops EVERY player's continuation return,
     and strictly drops the shared reserve.
   - `continuous_n_player_reserve_collapse`: For `0 < floor < R / 2` and `(N + 1) > R / floor`,
     unconstrained equilibrium collapses shared reserve below `floor` while narrow `[0, xOpt]`
     holds reserve `R / 2 > floor`.
3. **Two-Threshold Continuous Reciprocal Gate Restoration + Sharp Weak-Gate Wall:**
   - `continuous_reciprocal_gate_stabilizes_opt_iff`: On `[0, M₂]^N` (`xOpt < M₂`), `(xOpt, ..., xOpt)`
     is a `ContPureNash` of `gatedSharedPoolReturn` **iff** `((N - 1) * R) / (2 * N) ≤ κ` (yielding
     both local stabilization and the sharp weak-gate failure wall `weak_continuous_gate_fails_wall`).
   - `continuous_reciprocal_gate_unique_viable_nash`: Whenever `((2 * N - 1) * R) / (2 * N) < κ`
     (satisfied for all `κ ≥ R`, independent of `M₂`), `(xOpt, ..., xOpt)` is the **GLOBAL UNIQUE**
     `ContPureNash` on the still-widened continuous menu `[0, M₂]^N`, restoring every player's
     continuation and shared reserve `R / 2`.
4. **Uncoupled Non-Interference Converse & Dual Boundaries (`验 ⊭`, `独 ⊭`):**
   - `continuous_independent_menus_never_drop_nash`: Uncoupled continuous menus never lower Nash
     continuation under widening.
   - `continuous_menu_finite_prefix_wall` (`验 ⊭`) & `continuous_menu_evaluative_nonentailment` (`独 ⊭`).

## Limitations & Failure Walls
Equilibrium uniqueness theorems assume the concave quadratic shared-renewal payoff `x_i (R - c ∑ x_j)`;
non-concave multi-modal games and real-world empirical institutional menus remain outside these proofs
(Rule 2).
-/

set_option genInjectivity false

namespace Item12ScopePhaseBoundary.ContinuousNonBinaryCourseMenus

open Becoming
open Becoming.Kernel.Modal

/-! ## Section 1: Continuous Compact Menu & $N$-Player Shared-Renewal Game -/

/-- Continuous compact action menu `[0, M]`. -/
def ContMenu (M x : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ M

/-- Strict menu widening over `[0, M₁]` and `[0, M₂]`. -/
def ContMenuWidens (M₁ M₂ : ℝ) : Prop :=
  (∀ x, ContMenu M₁ x → ContMenu M₂ x) ∧ ∃ x, ContMenu M₂ x ∧ ¬ ContMenu M₁ x

/-- For `0 ≤ M₁`, `ContMenuWidens M₁ M₂ ↔ M₁ < M₂`. -/
theorem contMenuWidens_iff_lt {M₁ M₂ : ℝ} (hNonneg : 0 ≤ M₁) :
    ContMenuWidens M₁ M₂ ↔ M₁ < M₂ := by
  constructor
  · intro ⟨hIncl, ⟨x, ⟨hx0, hxM₂⟩, hxNot⟩⟩
    have hM₁M₂ : M₁ ≤ M₂ := (hIncl M₁ ⟨hNonneg, le_rfl⟩).2
    by_cases hEq : M₁ = M₂
    · rw [← hEq] at hxM₂
      exact absurd ⟨hx0, hxM₂⟩ hxNot
    · exact lt_of_le_of_ne hM₁M₂ hEq
  · intro hLt
    exact ⟨fun x ⟨h0, hx⟩ => ⟨h0, le_trans hx (le_of_lt hLt)⟩,
      ⟨M₂, ⟨le_trans hNonneg (le_of_lt hLt), le_rfl⟩, fun ⟨_, h⟩ => not_lt_of_ge h hLt⟩⟩

/-- Shared pool reserve after `N` players' draws `x : Fin N → ℝ`. -/
def sharedPoolReserve (N : ℕ) (R c : ℝ) (x : Fin N → ℝ) : ℝ :=
  R - c * ∑ j : Fin N, x j

/-- Individual continuation return `x i * (R - c * ∑ j, x j)`. -/
def sharedPoolReturn (N : ℕ) (R c : ℝ) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  x i * sharedPoolReserve N R c x

/-- Symmetric continuous pure Nash equilibrium on `[0, M]^N`. -/
def ContPureNash (N : ℕ) (M : ℝ) (u : (Fin N → ℝ) → Fin N → ℝ) (x : Fin N → ℝ) : Prop :=
  (∀ i, ContMenu M (x i)) ∧ ∀ i y, ContMenu M y → u (Function.update x i y) i ≤ u x i

/-- Joint symmetric optimum level `R / (2 * c * N)` (maximizing `N * x * (R - c * N * x)`). -/
noncomputable def xOpt (N : ℕ) (R c : ℝ) : ℝ :=
  R / (2 * c * (N : ℝ))

/-- Unconstrained symmetric Nash equilibrium level `R / (c * (N + 1))`. -/
noncomputable def xNE (N : ℕ) (R c : ℝ) : ℝ :=
  R / (c * ((N : ℝ) + 1))

theorem xOpt_lt_xNE {N : ℕ} {R c : ℝ} (hN : 2 ≤ N) (hR : 0 < R) (hc : 0 < c) :
    0 < xOpt N R c ∧ xOpt N R c < xNE N R c := by
  have hNR : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hNPos : (0 : ℝ) < (N : ℝ) := by linarith
  have hDen1 : 0 < c * ((N : ℝ) + 1) := mul_pos hc (by linarith)
  have hDen2 : 0 < 2 * c * (N : ℝ) := by positivity
  refine ⟨div_pos hR hDen2, ?_⟩
  unfold xOpt xNE
  rw [div_lt_div_iff₀ hDen2 hDen1]
  nlinarith [mul_pos hR hc]

/-! ## Section 2: Elementary Equilibrium Uniqueness & Menu-Widening Nash Obstruction -/

theorem sum_update_eq {N : ℕ} (x : Fin N → ℝ) (i : Fin N) (y : ℝ) :
    ∑ j : Fin N, Function.update x i y j = (∑ j : Fin N, x j) - x i + y := by
  have hUpd := Finset.sum_update_of_mem (s := Finset.univ) (f := x) (i := i) (b := y) (Finset.mem_univ i)
  have hErase := Finset.add_sum_erase (s := Finset.univ) (f := x) (a := i) (Finset.mem_univ i)
  rw [hUpd, Finset.sdiff_singleton_eq_erase]
  linarith [hErase]

theorem sharedPoolReturn_update_diff {N : ℕ} (R c : ℝ) (x : Fin N → ℝ) (i : Fin N) (y : ℝ) :
    sharedPoolReturn N R c (Function.update x i y) i - sharedPoolReturn N R c x i =
      (y - x i) * (R - c * (∑ j : Fin N, x j) - c * y) := by
  unfold sharedPoolReturn sharedPoolReserve
  rw [sum_update_eq]
  simp [Function.update_self]
  ring

/-- **Global Unique Nash at Cap (`0 < M ≤ xNE`):**
Whenever `2 ≤ N`, `0 < R`, `0 < c`, and `0 < M ≤ xNE N R c`, `fun _ => M` is the UNIQUE
`ContPureNash` on `[0, M]^N`. -/
theorem continuous_menu_unique_nash_at_cap {N : ℕ} {R c M : ℝ}
    (hN : 2 ≤ N) (hc : 0 < c) (hM : 0 < M) (hCap : M ≤ xNE N R c) :
    ∀ x, ContPureNash N M (sharedPoolReturn N R c) x ↔ x = fun _ => M := by
  have hNPos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    linarith
  have hBoundMul : M * (c * ((N : ℝ) + 1)) ≤ R := by
    unfold xNE at hCap
    have hDen : 0 < c * ((N : ℝ) + 1) := mul_pos hc (by linarith)
    exact (le_div_iff₀ hDen).mp hCap
  intro x
  constructor
  · intro ⟨hMem, hNash⟩
    ext i
    by_contra hNe
    have hLt : x i < M := lt_of_le_of_ne (hMem i).2 hNe
    let S : ℝ := ∑ j : Fin N, x j
    have hSumStrict : S < (N : ℝ) * M := by
      have hTermLt : ∃ j ∈ (Finset.univ : Finset (Fin N)), x j < M := ⟨i, Finset.mem_univ i, hLt⟩
      have hLtSum := Finset.sum_lt_sum (fun j _ => (hMem j).2) hTermLt
      simpa using hLtSum
    have hDiffPos : 0 < sharedPoolReturn N R c (Function.update x i M) i - sharedPoolReturn N R c x i := by
      rw [sharedPoolReturn_update_diff]
      have hPos1 : 0 < M - x i := sub_pos.mpr hLt
      have hPos2 : 0 < R - c * S - c * M := by nlinarith
      exact mul_pos hPos1 hPos2
    have hLe := hNash i M ⟨le_of_lt hM, le_rfl⟩
    linarith
  · intro hEq
    rw [hEq]
    refine ⟨fun _ => ⟨le_of_lt hM, le_rfl⟩, fun i y hy => ?_⟩
    have hDiffLe : sharedPoolReturn N R c (Function.update (fun _ => M) i y) i -
        sharedPoolReturn N R c (fun _ => M) i ≤ 0 := by
      rw [sharedPoolReturn_update_diff]
      have hSum : (∑ _j : Fin N, M) = (N : ℝ) * M := by simp
      rw [hSum]
      have h1 : y - M ≤ 0 := sub_nonpos.mpr hy.2
      have h2 : 0 ≤ R - c * ((N : ℝ) * M) - c * y := by nlinarith [hy.2]
      exact mul_nonpos_of_nonpos_of_nonneg h1 h2
    linarith

/-- **Global Unique Unconstrained Nash (`xNE ≤ M`):**
Whenever `2 ≤ N`, `0 < R`, `0 < c`, and `xNE N R c ≤ M`, `fun _ => xNE N R c` is the UNIQUE
`ContPureNash` on `[0, M]^N` (pure elementary algebra, zero calculus). -/
theorem continuous_menu_unique_nash_unconstrained {N : ℕ} {R c M : ℝ}
    (hN : 2 ≤ N) (hR : 0 < R) (hc : 0 < c) (hAbove : xNE N R c ≤ M) :
    ∀ x, ContPureNash N M (sharedPoolReturn N R c) x ↔ x = fun _ => xNE N R c := by
  have hNR : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hNPos : (0 : ℝ) < (N : ℝ) := by linarith
  have hDenPos : 0 < c * ((N : ℝ) + 1) := mul_pos hc (by linarith)
  have hNEPos : 0 < xNE N R c := div_pos hR hDenPos
  have hNECard : c * ((N : ℝ) + 1) * xNE N R c = R := by
    unfold xNE
    field_simp [ne_of_gt hc, show (N : ℝ) + 1 ≠ 0 by linarith]
  intro x
  constructor
  · intro ⟨hMem, hNash⟩
    let S : ℝ := ∑ j : Fin N, x j
    have hUpperFOC : ∀ i, x i < M → R ≤ c * S + c * x i := by
      intro i hiLt
      by_contra hNeg
      have hGapPos : 0 < R - c * S - c * x i := by linarith
      let δ : ℝ := min ((M - x i) / 2) ((R - c * S - c * x i) / (2 * c))
      have hDeltaPos : 0 < δ := lt_min (by linarith) (div_pos hGapPos (by positivity))
      have hDeltaLe1 : δ ≤ (M - x i) / 2 := min_le_left _ _
      have hDeltaLe2 : δ ≤ (R - c * S - c * x i) / (2 * c) := min_le_right _ _
      let y : ℝ := x i + δ
      have hyMem : ContMenu M y := ⟨by linarith [(hMem i).1], by linarith⟩
      have hGain : sharedPoolReturn N R c (Function.update x i y) i - sharedPoolReturn N R c x i > 0 := by
        rw [sharedPoolReturn_update_diff]
        have hYSub : y - x i = δ := by dsimp [y]; ring
        have hCDelta : c * δ ≤ (R - c * S - c * x i) / 2 := by
          have hMul := mul_le_mul_of_nonneg_left hDeltaLe2 (le_of_lt hc)
          have hEq : c * ((R - c * S - c * x i) / (2 * c)) = (R - c * S - c * x i) / 2 := by
            field_simp [ne_of_gt hc]
          linarith
        have hBracketPos : 0 < R - c * S - c * y := by
          dsimp [y]
          linarith
        rw [hYSub]
        exact mul_pos hDeltaPos hBracketPos
      linarith [hNash i y hyMem]
    have hLowerFOC : ∀ i, 0 < x i → c * S + c * x i ≤ R := by
      intro i hiPos
      by_contra hNeg
      have hGapPos : 0 < c * S + c * x i - R := by linarith
      let δ : ℝ := min (x i / 2) ((c * S + c * x i - R) / (2 * c))
      have hDeltaPos : 0 < δ := lt_min (by linarith) (div_pos hGapPos (by positivity))
      have hDeltaLe1 : δ ≤ x i / 2 := min_le_left _ _
      have hDeltaLe2 : δ ≤ (c * S + c * x i - R) / (2 * c) := min_le_right _ _
      let y : ℝ := x i - δ
      have hyMem : ContMenu M y := ⟨by linarith, by linarith [(hMem i).2]⟩
      have hGain : sharedPoolReturn N R c (Function.update x i y) i - sharedPoolReturn N R c x i > 0 := by
        rw [sharedPoolReturn_update_diff]
        have hYSub : y - x i = -δ := by dsimp [y]; ring
        have hCDelta : c * δ ≤ (c * S + c * x i - R) / 2 := by
          have hMul := mul_le_mul_of_nonneg_left hDeltaLe2 (le_of_lt hc)
          have hEq : c * ((c * S + c * x i - R) / (2 * c)) = (c * S + c * x i - R) / 2 := by
            field_simp [ne_of_gt hc]
          linarith
        have hBracketNeg : R - c * S - c * y < 0 := by
          dsimp [y]
          linarith
        rw [hYSub]
        nlinarith
      linarith [hNash i y hyMem]
    have hAllPos : ∀ i, 0 < x i := by
      intro i
      by_contra hLe0
      have hi0 : x i = 0 := le_antisymm (not_lt.mp hLe0) (hMem i).1
      have hLtM : x i < M := by linarith
      have hRLe : R ≤ c * S := by
        have hU := hUpperFOC i hLtM
        rw [hi0, mul_zero, add_zero] at hU
        exact hU
      have hAllZero : ∀ j, x j = 0 := by
        intro j
        by_contra hjNe
        have hjPos : 0 < x j := lt_of_le_of_ne (hMem j).1 (Ne.symm hjNe)
        have hL := hLowerFOC j hjPos
        nlinarith [mul_pos hc hjPos]
      have hSZero : S = 0 := by
        dsimp [S]
        simp [hAllZero]
      rw [hSZero, mul_zero] at hRLe
      linarith
    -- Every `x i` satisfies `0 < x i`, so `c * S + c * x i ≤ R`.
    have hExact : ∀ i, c * S + c * x i = R := by
      by_cases hSomeM : ∃ i₀, x i₀ = M
      · obtain ⟨i₀, hi₀⟩ := hSomeM
        have hLeM : c * S + c * M ≤ R := by
          have hL := hLowerFOC i₀ (hAllPos i₀)
          rw [hi₀] at hL
          exact hL
        have hAllGeM : ∀ j, M ≤ x j := by
          intro j
          by_contra hLt
          have hjLt : x j < M := not_le.mp hLt
          have hU := hUpperFOC j hjLt
          nlinarith [mul_lt_mul_of_pos_left hjLt hc]
        have hAllEqM : ∀ j, x j = M := fun j => le_antisymm (hMem j).2 (hAllGeM j)
        have hSVal : S = (N : ℝ) * M := by
          dsimp [S]
          simp [hAllEqM]
        rw [hSVal] at hLeM
        have hMEqNE : M = xNE N R c := by
          have hMLeNE : M ≤ xNE N R c := by
            unfold xNE
            rw [le_div_iff₀ hDenPos]
            linarith
          exact le_antisymm hMLeNE hAbove
        intro i
        rw [hAllEqM i, hSVal, hMEqNE]
        linarith [hNECard]
      · push Not at hSomeM
        intro i
        have hiLt : x i < M := lt_of_le_of_ne (hMem i).2 (hSomeM i)
        exact le_antisymm (hLowerFOC i (hAllPos i)) (hUpperFOC i hiLt)
    have hSumEq : ∑ i : Fin N, (c * S + c * x i) = ∑ _i : Fin N, R :=
      Finset.sum_congr rfl (fun i _ => hExact i)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hSumEq
    have hSEq : S = (N : ℝ) * xNE N R c := by
      have hMul : c * ((N : ℝ) + 1) * S = (N : ℝ) * R := by
        have hFactor : ∑ i : Fin N, c * x i = c * S := by
          rw [← Finset.mul_sum]
        rw [hFactor] at hSumEq
        nlinarith [hSumEq]
      nlinarith [hNECard, hDenPos]
    ext i
    have hEx := hExact i
    rw [hSEq] at hEx
    have hEqX : c * x i = c * xNE N R c := by nlinarith [hNECard]
    exact mul_left_cancel₀ (ne_of_gt hc) hEqX
  · intro hEq
    rw [hEq]
    refine ⟨fun _ => ⟨le_of_lt hNEPos, hAbove⟩, fun i y hy => ?_⟩
    have hDiffLe : sharedPoolReturn N R c (Function.update (fun _ => xNE N R c) i y) i -
        sharedPoolReturn N R c (fun _ => xNE N R c) i ≤ 0 := by
      rw [sharedPoolReturn_update_diff]
      have hSum : (∑ _j : Fin N, xNE N R c) = (N : ℝ) * xNE N R c := by simp
      rw [hSum]
      have hBracket : R - c * ((N : ℝ) * xNE N R c) - c * y = -c * (y - xNE N R c) := by
        nlinarith [hNECard]
      rw [hBracket]
      nlinarith [sq_nonneg (y - xNE N R c), hc]
    linarith

/-- **Continuous Compact-Interval $N$-Player Course Menu Widening Nash Obstruction (`07 §10`):**
When `xOpt N R c ≤ M₁`, `M₁ < M₂`, and `M₁ < xNE N R c`, widening `[0, M₁]` to `[0, M₂]`:
1. Strictly widens the continuous compact menu (`ContMenuWidens M₁ M₂`);
2. Shifts the global unique Nash equilibrium from `fun _ => M₁` to `fun _ => min M₂ (xNE N R c)`;
3. Strictly drops EVERY player's continuation return and strictly drops the shared pool reserve. -/
theorem continuous_menu_widening_nash_obstruction {N : ℕ} {R c M₁ M₂ : ℝ}
    (hN : 2 ≤ N) (hR : 0 < R) (hc : 0 < c)
    (hOptLe : xOpt N R c ≤ M₁) (hLt : M₁ < M₂) (hM₁LtNE : M₁ < xNE N R c) :
    let x₁Star : Fin N → ℝ := fun _ => M₁
    let x₂Star : Fin N → ℝ := fun _ => min M₂ (xNE N R c)
    ContMenuWidens M₁ M₂ ∧
      (∀ x, ContPureNash N M₁ (sharedPoolReturn N R c) x ↔ x = x₁Star) ∧
      (∀ x, ContPureNash N M₂ (sharedPoolReturn N R c) x ↔ x = x₂Star) ∧
      (∀ i, sharedPoolReturn N R c x₂Star i < sharedPoolReturn N R c x₁Star i) ∧
      sharedPoolReserve N R c x₂Star < sharedPoolReserve N R c x₁Star := by
  have hOpt := xOpt_lt_xNE hN hR hc
  have hM₁Pos : 0 < M₁ := lt_of_lt_of_le hOpt.1 hOptLe
  have hNR : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hNPos : (0 : ℝ) < (N : ℝ) := by linarith
  let m₂ := min M₂ (xNE N R c)
  have hM₁Ltm₂ : M₁ < m₂ := lt_min hLt hM₁LtNE
  have hNash₁ : ∀ x, ContPureNash N M₁ (sharedPoolReturn N R c) x ↔ x = fun _ => M₁ :=
    continuous_menu_unique_nash_at_cap hN hc hM₁Pos (le_of_lt hM₁LtNE)
  have hNash₂ : ∀ x, ContPureNash N M₂ (sharedPoolReturn N R c) x ↔ x = fun _ => m₂ := by
    by_cases hCase : M₂ ≤ xNE N R c
    · have hm₂Eq : m₂ = M₂ := min_eq_left hCase
      rw [hm₂Eq]
      exact continuous_menu_unique_nash_at_cap hN hc (lt_trans hM₁Pos hLt) hCase
    · have hNELe : xNE N R c ≤ M₂ := le_of_not_ge hCase
      have hm₂Eq : m₂ = xNE N R c := min_eq_right hNELe
      rw [hm₂Eq]
      exact continuous_menu_unique_nash_unconstrained hN hR hc hNELe
  have hResDrop : sharedPoolReserve N R c (fun _ => m₂) < sharedPoolReserve N R c (fun _ => M₁) := by
    unfold sharedPoolReserve
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hCN : 0 < c * (N : ℝ) := mul_pos hc hNPos
    nlinarith [hM₁Ltm₂]
  have hPayDrop : ∀ i, sharedPoolReturn N R c (fun _ => m₂) i <
      sharedPoolReturn N R c (fun _ => M₁) i := by
    intro i
    unfold sharedPoolReturn sharedPoolReserve
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hOptVal : 2 * c * (N : ℝ) * xOpt N R c = R := by
      unfold xOpt
      field_simp [ne_of_gt hc, ne_of_gt hNPos]
    have hCNPos : 0 < c * (N : ℝ) := mul_pos hc hNPos
    have hAboveR : R < c * (N : ℝ) * (M₁ + m₂) := by nlinarith
    have hDiff : M₁ * (R - c * ((N : ℝ) * M₁)) - m₂ * (R - c * ((N : ℝ) * m₂)) =
        (m₂ - M₁) * (c * (N : ℝ) * (M₁ + m₂) - R) := by ring
    have hDiffPos : 0 < (m₂ - M₁) * (c * (N : ℝ) * (M₁ + m₂) - R) :=
      mul_pos (sub_pos.mpr hM₁Ltm₂) (sub_pos.mpr hAboveR)
    linarith
  exact ⟨(contMenuWidens_iff_lt (le_of_lt hM₁Pos)).mpr hLt, hNash₁, hNash₂, hPayDrop, hResDrop⟩

/-- **$N$-Player Reserve Collapse vs. Optimal Narrow Menu (`07 §10`):**
For any floor `0 < floor < R / 2` and sufficiently large `N` (`R / floor < N + 1`), the
unconstrained equilibrium reserve `R / (N + 1)` falls strictly below `floor`, whereas `[0, xOpt]`
preserves reserve `R / 2 > floor`. -/
theorem continuous_n_player_reserve_collapse {N : ℕ} {R c floor : ℝ}
    (hN : 2 ≤ N) (hR : 0 < R) (hc : 0 < c) (hFloorPos : 0 < floor)
    (hFloorLt : floor < R / 2) (hLargeN : R / floor < (N : ℝ) + 1) :
    sharedPoolReserve N R c (fun _ => xNE N R c) < floor ∧
      floor < sharedPoolReserve N R c (fun _ => xOpt N R c) := by
  have hNR : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hNPos : (0 : ℝ) < (N : ℝ) := by linarith
  have hResOpt : sharedPoolReserve N R c (fun _ => xOpt N R c) = R / 2 := by
    unfold sharedPoolReserve xOpt
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hc, ne_of_gt hNPos]
    ring
  have hResNE : sharedPoolReserve N R c (fun _ => xNE N R c) = R / ((N : ℝ) + 1) := by
    unfold sharedPoolReserve xNE
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hc, show (N : ℝ) + 1 ≠ 0 by linarith]
    ring
  rw [hResNE, hResOpt]
  refine ⟨?_, hFloorLt⟩
  rw [div_lt_iff₀ (by linarith)]
  have hMul := (div_lt_iff₀ hFloorPos).mp hLargeN
  linarith

/-! ## Section 3: Two-Threshold Continuous Reciprocal Gate Restoration + Sharp Wall -/

/-- Threshold-gated continuous payoff penalizing draws above `xOpt N R c` at rate `κ`. -/
noncomputable def gatedSharedPoolReturn (N : ℕ) (R c κ : ℝ) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  sharedPoolReturn N R c x i - κ * max 0 (x i - xOpt N R c)

/-- **Threshold 1 (`continuous_reciprocal_gate_stabilizes_opt_iff`):**
On any widened continuous menu `[0, M₂]^N` (`xOpt N R c < M₂`), the joint optimum
`fun _ => xOpt N R c` is a `ContPureNash` of `gatedSharedPoolReturn N R c κ` **if and only if**
`((N : ℝ) - 1) * R / (2 * (N : ℝ)) ≤ κ`.
The `→` direction simultaneously gives the sharp weak-gate failure wall (`κ < (N - 1)R / (2N)`). -/
theorem continuous_reciprocal_gate_stabilizes_opt_iff {N : ℕ} {R c M₂ κ : ℝ}
    (hN : 2 ≤ N) (hR : 0 < R) (hc : 0 < c) (hWide : xOpt N R c < M₂) :
    ContPureNash N M₂ (gatedSharedPoolReturn N R c κ) (fun _ => xOpt N R c) ↔
      ((N : ℝ) - 1) * R / (2 * (N : ℝ)) ≤ κ := by
  have hNR : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hNPos : (0 : ℝ) < (N : ℝ) := by linarith
  have hOptPos : 0 < xOpt N R c := (xOpt_lt_xNE hN hR hc).1
  have hSumOpt : c * ∑ _j : Fin N, xOpt N R c = R / 2 := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    unfold xOpt
    field_simp [ne_of_gt hc, ne_of_gt hNPos]
  have hcOpt : c * xOpt N R c = R / (2 * (N : ℝ)) := by
    unfold xOpt
    field_simp [ne_of_gt hc, ne_of_gt hNPos]
  constructor
  · intro ⟨_, hNash⟩
    by_contra hWeak
    have hGapPos : 0 < ((N : ℝ) - 1) * R / (2 * (N : ℝ)) - κ := by linarith
    let δ : ℝ := min (M₂ - xOpt N R c) ((((N : ℝ) - 1) * R / (2 * (N : ℝ)) - κ) / (2 * c))
    have hDeltaPos : 0 < δ := lt_min (by linarith) (div_pos hGapPos (by positivity))
    have hDeltaLe1 : δ ≤ M₂ - xOpt N R c := min_le_left _ _
    have hDeltaLe2 : δ ≤ (((N : ℝ) - 1) * R / (2 * (N : ℝ)) - κ) / (2 * c) := min_le_right _ _
    let y : ℝ := xOpt N R c + δ
    have hyMem : ContMenu M₂ y := ⟨by linarith, by linarith⟩
    let i0 : Fin N := ⟨0, Nat.lt_of_lt_of_le (by decide) hN⟩
    have hUpdEq : gatedSharedPoolReturn N R c κ (Function.update (fun _ => xOpt N R c) i0 y) i0 -
        gatedSharedPoolReturn N R c κ (fun _ => xOpt N R c) i0 =
        δ * (((N : ℝ) - 1) * R / (2 * (N : ℝ)) - κ - c * δ) := by
      unfold gatedSharedPoolReturn
      have hMaxY : max 0 (Function.update (fun _ => xOpt N R c) i0 y i0 - xOpt N R c) = δ := by
        simp [Function.update_self, y]
        exact le_of_lt hDeltaPos
      have hMax0 : max 0 (xOpt N R c - xOpt N R c) = 0 := by simp
      rw [hMaxY, hMax0, mul_zero, sub_zero]
      have hDiff := sharedPoolReturn_update_diff R c (fun _ => xOpt N R c) i0 y
      have hYSub : y - xOpt N R c = δ := by dsimp [y]; ring
      have hSumS : ∑ j : Fin N, xOpt N R c = R / (2 * c) := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        unfold xOpt
        field_simp [ne_of_gt hc, ne_of_gt hNPos]
      have hBr : R - c * (∑ j : Fin N, xOpt N R c) - c * y =
          ((N : ℝ) - 1) * R / (2 * (N : ℝ)) - c * δ := by
        rw [hSumS]
        have hYExp : c * y = c * xOpt N R c + c * δ := by dsimp [y]; ring
        rw [hYExp, hcOpt]
        field_simp [ne_of_gt hc, ne_of_gt hNPos]
        ring
      rw [hYSub, hBr] at hDiff
      linarith
    have hCDelta : c * δ ≤ (((N : ℝ) - 1) * R / (2 * (N : ℝ)) - κ) / 2 := by
      have hMul := mul_le_mul_of_nonneg_left hDeltaLe2 (le_of_lt hc)
      have hEq : c * ((((N : ℝ) - 1) * R / (2 * (N : ℝ)) - κ) / (2 * c)) =
          (((N : ℝ) - 1) * R / (2 * (N : ℝ)) - κ) / 2 := by
        field_simp [ne_of_gt hc]
      linarith
    have hGainPos : 0 < δ * (((N : ℝ) - 1) * R / (2 * (N : ℝ)) - κ - c * δ) :=
      mul_pos hDeltaPos (by linarith)
    linarith [hNash i0 y hyMem, hUpdEq]
  · intro hKappa
    refine ⟨fun _ => ⟨le_of_lt hOptPos, le_of_lt hWide⟩, fun i y hy => ?_⟩
    unfold gatedSharedPoolReturn
    have hMax0 : max 0 (xOpt N R c - xOpt N R c) = 0 := by simp
    rw [hMax0, mul_zero, sub_zero]
    have hDiff := sharedPoolReturn_update_diff R c (fun _ => xOpt N R c) i y
    have hSumS : c * (∑ j : Fin N, xOpt N R c) = R / 2 := hSumOpt
    by_cases hyGt : xOpt N R c < y
    · have hMaxY : max 0 (Function.update (fun _ => xOpt N R c) i y i - xOpt N R c) = y - xOpt N R c := by
        rw [Function.update_self]
        exact max_eq_right (le_of_lt (sub_pos.mpr hyGt))
      rw [hMaxY]
      have hPosD : 0 < y - xOpt N R c := sub_pos.mpr hyGt
      have hNegBr : R - c * (∑ j : Fin N, xOpt N R c) - c * y - κ ≤ 0 := by
        rw [hSumS]
        have hCY : c * xOpt N R c < c * y := mul_lt_mul_of_pos_left hyGt hc
        have hEq : R / 2 - R / (2 * (N : ℝ)) = ((N : ℝ) - 1) * R / (2 * (N : ℝ)) := by
          field_simp [ne_of_gt hNPos]
        linarith [hcOpt, hKappa, hEq]
      have hProd : (y - xOpt N R c) * (R - c * (∑ j : Fin N, xOpt N R c) - c * y - κ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hPosD) hNegBr
      linarith
    · have hyLe : y ≤ xOpt N R c := le_of_not_gt hyGt
      have hMaxY : max 0 (Function.update (fun _ => xOpt N R c) i y i - xOpt N R c) = 0 := by
        simp [Function.update_self]
        linarith
      rw [hMaxY, mul_zero, sub_zero]
      have hNonposD : y - xOpt N R c ≤ 0 := sub_nonpos.mpr hyLe
      have hNonnegBr : 0 ≤ R - c * (∑ j : Fin N, xOpt N R c) - c * y := by
        rw [hSumS]
        have hCY : c * y ≤ c * xOpt N R c := mul_le_mul_of_nonneg_left hyLe (le_of_lt hc)
        have hOptLeHalf : R / (2 * (N : ℝ)) ≤ R / 2 := by
          have : (2 : ℝ) ≤ 2 * (N : ℝ) := by linarith
          exact div_le_div_of_nonneg_left (le_of_lt hR) (by norm_num) this
        linarith [hcOpt, hOptLeHalf]
      have hProd : (y - xOpt N R c) * (R - c * (∑ j : Fin N, xOpt N R c) - c * y) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hNonposD hNonnegBr
      linarith

/-- **Threshold 2 (`continuous_reciprocal_gate_unique_viable_nash`):**
Whenever `((2 * (N : ℝ) - 1) * R / (2 * (N : ℝ))) < κ` (e.g. `κ = R`, completely independent of
`M₂`), on the still-widened continuous menu `[0, M₂]^N` (`xOpt N R c ≤ M₂`), `fun _ => xOpt N R c`
is the **GLOBAL UNIQUE** `ContPureNash`, restoring every player's continuation and shared reserve
`R / 2`. -/
theorem continuous_reciprocal_gate_unique_viable_nash {N : ℕ} {R c M₂ κ : ℝ}
    (hN : 2 ≤ N) (hR : 0 < R) (hc : 0 < c) (hWide : xOpt N R c ≤ M₂)
    (hStrongKappa : (2 * (N : ℝ) - 1) * R / (2 * (N : ℝ)) < κ) :
    ∀ x, ContPureNash N M₂ (gatedSharedPoolReturn N R c κ) x ↔ x = fun _ => xOpt N R c := by
  have hNR : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hNPos : (0 : ℝ) < (N : ℝ) := by linarith
  have hOpt : 0 < xOpt N R c ∧ xOpt N R c < xNE N R c := xOpt_lt_xNE hN hR hc
  have hcOpt : c * xOpt N R c = R / (2 * (N : ℝ)) := by
    unfold xOpt
    field_simp [ne_of_gt hc, ne_of_gt hNPos]
  have hThreshold1 : ((N : ℝ) - 1) * R / (2 * (N : ℝ)) ≤ κ := by
    have hCmp : ((N : ℝ) - 1) * R / (2 * (N : ℝ)) ≤ (2 * (N : ℝ) - 1) * R / (2 * (N : ℝ)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [hR, hNR]
    linarith
  have hKappaPos : 0 < κ := by
    have hNm1 : 0 ≤ 2 * (N : ℝ) - 1 := by linarith
    have hPosT : 0 < (2 * (N : ℝ) - 1) * R / (2 * (N : ℝ)) := by
      have hNum : 0 < (2 * (N : ℝ) - 1) * R := mul_pos (by linarith) hR
      exact div_pos hNum (by linarith)
    linarith
  intro x
  constructor
  · intro ⟨hMem, hNash⟩
    have hAllLeOpt : ∀ i, x i ≤ xOpt N R c := by
      intro i
      by_contra hGt
      have hiGt : xOpt N R c < x i := lt_of_not_ge hGt
      have hSumNonneg : 0 ≤ c * ∑ j : Fin N, x j :=
        mul_nonneg (le_of_lt hc) (Finset.sum_nonneg (fun j _ => (hMem j).1))
      have hOptMem : ContMenu M₂ (xOpt N R c) := ⟨le_of_lt hOpt.1, hWide⟩
      have hGain : gatedSharedPoolReturn N R c κ (Function.update x i (xOpt N R c)) i -
          gatedSharedPoolReturn N R c κ x i > 0 := by
        unfold gatedSharedPoolReturn
        have hMaxOpt : max 0 (Function.update x i (xOpt N R c) i - xOpt N R c) = 0 := by
          simp [Function.update_self]
        have hMaxX : max 0 (x i - xOpt N R c) = x i - xOpt N R c :=
          max_eq_right (sub_nonneg.mpr (le_of_lt hiGt))
        rw [hMaxOpt, hMaxX, mul_zero, sub_zero]
        have hDiff := sharedPoolReturn_update_diff R c x i (xOpt N R c)
        have hFactor : R - c * ∑ j : Fin N, x j - c * xOpt N R c < κ := by
          have hEq : R - R / (2 * (N : ℝ)) = (2 * (N : ℝ) - 1) * R / (2 * (N : ℝ)) := by
            field_simp [ne_of_gt hNPos]
          linarith [hcOpt, hSumNonneg, hEq, hStrongKappa]
        have hPosD : 0 < x i - xOpt N R c := sub_pos.mpr hiGt
        have hNegD : xOpt N R c - x i = -(x i - xOpt N R c) := by ring
        rw [hNegD] at hDiff
        nlinarith
      linarith [hNash i (xOpt N R c) hOptMem]
    have hCapNash : ContPureNash N (xOpt N R c) (sharedPoolReturn N R c) x := by
      refine ⟨fun i => ⟨(hMem i).1, hAllLeOpt i⟩, fun i y hy => ?_⟩
      have hGateLe := hNash i y ⟨hy.1, le_trans hy.2 hWide⟩
      unfold gatedSharedPoolReturn at hGateLe
      have hMaxY : max 0 (Function.update x i y i - xOpt N R c) = 0 := by
        simp [Function.update_self]; linarith [hy.2]
      have hMaxX : max 0 (x i - xOpt N R c) = 0 := max_eq_left (sub_nonpos.mpr (hAllLeOpt i))
      simp only [hMaxY, hMaxX, mul_zero, sub_zero] at hGateLe
      exact hGateLe
    exact (continuous_menu_unique_nash_at_cap hN hc hOpt.1 (le_of_lt hOpt.2) x).mp hCapNash
  · intro hEq
    rw [hEq]
    by_cases hStrict : xOpt N R c < M₂
    · exact (continuous_reciprocal_gate_stabilizes_opt_iff hN hR hc hStrict).mpr hThreshold1
    · have hMEq : M₂ = xOpt N R c := le_antisymm (le_of_not_gt hStrict) hWide
      rw [hMEq]
      refine ⟨fun _ => ⟨le_of_lt hOpt.1, le_rfl⟩, fun i y hy => ?_⟩
      unfold gatedSharedPoolReturn
      have hMax0 : max 0 (xOpt N R c - xOpt N R c) = 0 := by simp
      have hMaxY : max 0 (Function.update (fun _ => xOpt N R c) i y i - xOpt N R c) = 0 := by
        simp [Function.update_self]; linarith [hy.2]
      simp only [hMax0, hMaxY, mul_zero, sub_zero]
      exact ((continuous_menu_unique_nash_at_cap hN hc hOpt.1 (le_of_lt hOpt.2) _).mpr rfl).2 i y hy

/-! ## Section 4: Uncoupled Non-Interference Converse & Dual Boundaries (`验 ⊭`, `独 ⊭`) -/

/-- **Uncoupled Non-Interference Converse:**
When each player's return depends solely on their own action (`u x i = f i (x i)`), widening
the continuous menu `M₁ ≤ M₂` NEVER lowers any player's Nash continuation return. -/
theorem continuous_independent_menus_never_drop_nash {N : ℕ} {M₁ M₂ : ℝ}
    (hWide : M₁ ≤ M₂) (f : Fin N → ℝ → ℝ)
    {x₁Star x₂Star : Fin N → ℝ}
    (hN₁ : ContPureNash N M₁ (fun x i => f i (x i)) x₁Star)
    (hN₂ : ContPureNash N M₂ (fun x i => f i (x i)) x₂Star) :
    ∀ i, f i (x₁Star i) ≤ f i (x₂Star i) := by
  intro i
  have hMem : ContMenu M₂ (x₁Star i) := ⟨(hN₁.1 i).1, le_trans (hN₁.1 i).2 hWide⟩
  have hBest := hN₂.2 i (x₁Star i) hMem
  simpa [Function.update_self] using hBest

/-- Prefix of a continuous policy trace `(M_t, κ_t)` over steps `0 .. T - 1`. -/
def menuTracePrefix (T : ℕ) (tr : ℕ → ℝ × ℝ) : List (ℝ × ℝ) :=
  (List.range T).map tr

def gatedForeverTrace (_ : ℕ) : ℝ × ℝ := (10, 10)

def postHorizonGateDropTrace (T t : ℕ) : ℝ × ℝ :=
  if t < T then (10, 10) else (10, 0)

def eternalGateActive (tr : ℕ → ℝ × ℝ) : Prop :=
  ∀ t, 1 ≤ (tr t).2

/-- **`验 ⊭` (`continuous_menu_finite_prefix_wall`):**
Passing finite prefixes `0 .. T - 1` of gated continuous menus never certifies eternal gate
maintenance against silent post-horizon gate withdrawal. -/
theorem continuous_menu_finite_prefix_wall (T : ℕ)
    (cert : (ℕ → ℝ × ℝ) → Prop)
    (hClosed : Kernel.Modal.Closed (fun a b => menuTracePrefix T a = menuTracePrefix T b) cert) :
    ¬ ((∀ tr, eternalGateActive tr → cert tr) ∧ (∀ tr, cert tr → eternalGateActive tr)) := by
  have hAgree : menuTracePrefix T gatedForeverTrace = menuTracePrefix T (postHorizonGateDropTrace T) := by
    unfold menuTracePrefix
    apply List.map_congr_left
    intro t ht
    have hLt : t < T := List.mem_range.mp ht
    simp [gatedForeverTrace, postHorizonGateDropTrace, hLt]
  have hYes : eternalGateActive gatedForeverTrace := fun _ => by norm_num [gatedForeverTrace]
  have hNo : ¬ eternalGateActive (postHorizonGateDropTrace T) := by
    intro hAll
    have hT := hAll T
    simp [postHorizonGateDropTrace] at hT
    linarith
  exact (FinitePrefixFirewall.agree_refutes_exact_classifier
    (Agree := fun a b => menuTracePrefix T a = menuTracePrefix T b)
    hAgree hYes hNo cert hClosed).2.2

/-- **`独 ⊭` (`continuous_menu_evaluative_nonentailment`):**
Even after the continuous reciprocal gate restores unique equilibrium `(xOpt, ..., xOpt)` and
shared reserve `R / 2`, no invariant dynamical law of the gated game entails counting an
uncoupled one-way outsider (`EvaluativeIndependence.Independent` / `ParamIndep.cannot_entail`). -/
theorem continuous_menu_evaluative_nonentailment :
    ∃ (Dyn : Type) (dynLaw : Dyn → Bool → Prop) (d : Dyn) (Target : Bool → Prop),
      Kernel.Modal.ParamIndep dynLaw ∧
        dynLaw d false ∧
        ¬ Target false ∧
        Target true ∧
        (∀ care, dynLaw d care →
          ∀ x, ContPureNash 2 3 (gatedSharedPoolReturn 2 12 1 12) x ↔ x = fun _ => xOpt 2 12 1) ∧
        ¬ (∀ d' care, dynLaw d' care → Target care) := by
  let Dyn := ℝ × ℝ × ℝ
  let dynLaw : Dyn → Bool → Prop := fun (R, c, κ) _ => 0 < R ∧ 0 < c ∧ 3 * R / 4 < κ
  let d0 : Dyn := (12, 1, 12)
  let Target : Bool → Prop := fun care => care = true
  have hd0 : dynLaw d0 false := ⟨by norm_num, by norm_num, by norm_num⟩
  have hInd : Kernel.Modal.ParamIndep dynLaw := fun _ _ _ h => h
  have hUnique : ∀ care, dynLaw d0 care →
      ∀ x, ContPureNash 2 3 (gatedSharedPoolReturn 2 12 1 12) x ↔ x = fun _ => xOpt 2 12 1 := by
    intro _ _
    exact continuous_reciprocal_gate_unique_viable_nash (N := 2) (R := 12) (c := 1) (M₂ := 3) (κ := 12)
      (by decide) (by norm_num) (by norm_num) (by unfold xOpt; norm_num) (by norm_num)
  have hNoEnt : ¬ (∀ d' care, dynLaw d' care → Target care) :=
    Kernel.Modal.ParamIndep.cannot_entail (law := dynLaw) hInd (d := d0) (v := false) hd0 (v₀ := false) Bool.noConfusion
  exact ⟨Dyn, dynLaw, d0, Target, hInd, hd0, Bool.noConfusion, rfl, hUnique, hNoEnt⟩

end Item12ScopePhaseBoundary.ContinuousNonBinaryCourseMenus
