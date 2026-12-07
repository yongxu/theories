import Mathlib.Data.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic

/-!
# Busemann Functions & Co-Ray Foliation (`LorentzianSplittingTheorem.BusemannAndCoRayFoliation`)

Foundational Lorentzian length/causal space layer for `LorentzianSplittingTheorem` (`CFP13B`):
1. `LorentzianCausalSpace`: carrier `X` equipped with a reflexive, transitive causal precedence
   `prec` and non-negative Lorentzian time separation `tau : X → X → ℝ` satisfying `tau x x = 0`,
   `¬ prec x y → tau x y = 0`, and the reverse triangle inequality on causal triples
   `prec x y → prec y z → tau x y + tau y z ≤ tau x z`.
2. `CompleteTimelikeLine`: a complete unit-speed causal line `γ : ℝ → X` with
   `prec (γ s) (γ t) ↔ s ≤ t` and `s ≤ t → tau (γ s) (γ t) = t - s`.
3. Forward/backward Busemann approximants `bPlusApprox`, `bMinusApprox` and asymptotic limits
   `bPlus`, `bMinus`:
   - `bPlusApprox_antitone`: `t ↦ t - tau x (γ t)` is antitone on `{t | S.prec x (γ t)}`.
   - `bMinusApprox_monotone`: `r ↦ -r + tau (γ (-r)) x` is monotone on `{r | S.prec (γ (-r)) x}`.
   - `busemann_minus_le_plus`: `bMinus S γ x ≤ bPlus S γ x` everywhere on the line's chronological domain.
   - `busemann_eq_param_on_line`: `bPlus S γ (γ s) = s` and `bMinus S γ (γ s) = s`.
   - `busemann_steep_time_function`: `prec x y → tau x y ≤ bPlus S γ y - bPlus S γ x` (and same for `bMinus`).
   - `zero_gap_glues_complete_timelike_line`: when a past co-ray `σMinus` and future co-ray `σPlus`
     meet at `x₀` with zero Busemann gap `bPlus S γ x₀ = bMinus S γ x₀`, the glued curve `σ` is a
     complete unit-speed timelike line along which zero Busemann gap persists everywhere.
-/

namespace LorentzianSplittingTheorem

noncomputable section

/-! ## Section 1: Lorentzian Causal Space & Complete Timelike Line -/

/-- A Lorentzian causal-separation space `(X, prec, tau)` obeying reflexivity, transitivity,
vanishing off the causal future, and the reverse triangle inequality. -/
structure LorentzianCausalSpace (X : Type*) where
  prec : X → X → Prop
  prec_refl : ∀ x, prec x x
  prec_trans : ∀ {x y z}, prec x y → prec y z → prec x z
  tau : X → X → ℝ
  tau_nonneg : ∀ x y, 0 ≤ tau x y
  tau_self : ∀ x, tau x x = 0
  tau_zero_of_not_prec : ∀ {x y}, ¬ prec x y → tau x y = 0
  reverse_triangle : ∀ {x y z}, prec x y → prec y z → tau x y + tau y z ≤ tau x z

/-- A future-directed complete unit-speed timelike line `γ : ℝ → X` in `S`. -/
structure CompleteTimelikeLine {X : Type*} (S : LorentzianCausalSpace X) (γ : ℝ → X) : Prop where
  prec_iff_le : ∀ s t : ℝ, S.prec (γ s) (γ t) ↔ s ≤ t
  unit_speed : ∀ {s t : ℝ}, s ≤ t → S.tau (γ s) (γ t) = t - s

/-- Membership in the chronological/causal domain of a timelike line `γ`: points `x` lying to the
future of some `γ (-r₀)` and to the past of some `γ t₁`. -/
structure InLineDomain {X : Type*} (S : LorentzianCausalSpace X) (γ : ℝ → X) (x : X) : Prop where
  past_bound : ∃ r₀ : ℝ, S.prec (γ (-r₀)) x
  future_bound : ∃ t₁ : ℝ, S.prec x (γ t₁)

theorem CompleteTimelikeLine.inLineDomain {X : Type*} {S : LorentzianCausalSpace X} {γ : ℝ → X}
    (hγ : CompleteTimelikeLine S γ) (s : ℝ) : InLineDomain S γ (γ s) where
  past_bound := ⟨-s, (hγ.prec_iff_le (-(-s)) s).mpr (by linarith)⟩
  future_bound := ⟨s, (hγ.prec_iff_le s s).mpr le_rfl⟩

/-! ## Section 2: Busemann Approximants & Monotonicity -/

/-- Forward Busemann approximant `b⁺_t(x) := t - τ(x, γ t)`. -/
def bPlusApprox {X : Type*} (S : LorentzianCausalSpace X) (γ : ℝ → X) (x : X) (t : ℝ) : ℝ :=
  t - S.tau x (γ t)

/-- Backward Busemann approximant `b⁻_r(x) := -r + τ(γ (-r), x)` parameterized by ray radius `r`. -/
def bMinusApprox {X : Type*} (S : LorentzianCausalSpace X) (γ : ℝ → X) (x : X) (r : ℝ) : ℝ :=
  -r + S.tau (γ (-r)) x

/-- Forward Busemann approximant set `{v | ∃ t, S.prec x (γ t) ∧ v = bPlusApprox S γ x t}`. -/
def bPlusSet {X : Type*} (S : LorentzianCausalSpace X) (γ : ℝ → X) (x : X) : Set ℝ :=
  {v : ℝ | ∃ t : ℝ, S.prec x (γ t) ∧ v = bPlusApprox S γ x t}

/-- Backward Busemann approximant set `{v | ∃ r, S.prec (γ (-r)) x ∧ v = bMinusApprox S γ x r}`. -/
def bMinusSet {X : Type*} (S : LorentzianCausalSpace X) (γ : ℝ → X) (x : X) : Set ℝ :=
  {v : ℝ | ∃ r : ℝ, S.prec (γ (-r)) x ∧ v = bMinusApprox S γ x r}

/-- Forward Busemann function `b⁺(x) = inf { t - τ(x, γ t) | x ≺ γ t }`. -/
def bPlus {X : Type*} (S : LorentzianCausalSpace X) (γ : ℝ → X) (x : X) : ℝ :=
  sInf (bPlusSet S γ x)

/-- Backward Busemann function `b⁻(x) = sup { -r + τ(γ (-r), x) | γ (-r) ≺ x }`. -/
def bMinus {X : Type*} (S : LorentzianCausalSpace X) (γ : ℝ → X) (x : X) : ℝ :=
  sSup (bMinusSet S γ x)

/-- **Forward Approximant Antitonicity (`bPlusApprox_antitone`):**
Whenever `x ≺ γ s` and `s ≤ t`, `b⁺_t(x) ≤ b⁺_s(x)` by the reverse triangle inequality along `γ`. -/
theorem bPlusApprox_antitone {X : Type*} {S : LorentzianCausalSpace X} {γ : ℝ → X}
    (hγ : CompleteTimelikeLine S γ) {x : X} {s t : ℝ}
    (hxs : S.prec x (γ s)) (hst : s ≤ t) :
    bPlusApprox S γ x t ≤ bPlusApprox S γ x s := by
  have hγst : S.prec (γ s) (γ t) := (hγ.prec_iff_le s t).mpr hst
  have htri : S.tau x (γ s) + S.tau (γ s) (γ t) ≤ S.tau x (γ t) :=
    S.reverse_triangle hxs hγst
  rw [hγ.unit_speed hst] at htri
  unfold bPlusApprox
  linarith

/-- **Backward Approximant Monotonicity (`bMinusApprox_monotone`):**
Whenever `γ (-r₁) ≺ x` and `r₁ ≤ r₂`, `b⁻_{r₁}(x) ≤ b⁻_{r₂}(x)` by the reverse triangle inequality. -/
theorem bMinusApprox_monotone {X : Type*} {S : LorentzianCausalSpace X} {γ : ℝ → X}
    (hγ : CompleteTimelikeLine S γ) {x : X} {r₁ r₂ : ℝ}
    (hrx : S.prec (γ (-r₁)) x) (hr : r₁ ≤ r₂) :
    bMinusApprox S γ x r₁ ≤ bMinusApprox S γ x r₂ := by
  have hle : -r₂ ≤ -r₁ := neg_le_neg hr
  have hγ21 : S.prec (γ (-r₂)) (γ (-r₁)) := (hγ.prec_iff_le (-r₂) (-r₁)).mpr hle
  have htri : S.tau (γ (-r₂)) (γ (-r₁)) + S.tau (γ (-r₁)) x ≤ S.tau (γ (-r₂)) x :=
    S.reverse_triangle hγ21 hrx
  rw [hγ.unit_speed hle] at htri
  unfold bMinusApprox
  linarith

theorem bMinusApprox_le_bPlusApprox {X : Type*} {S : LorentzianCausalSpace X} {γ : ℝ → X}
    (hγ : CompleteTimelikeLine S γ) {x : X} {r t : ℝ}
    (hr : S.prec (γ (-r)) x) (ht : S.prec x (γ t)) :
    bMinusApprox S γ x r ≤ bPlusApprox S γ x t := by
  have hrt : S.prec (γ (-r)) (γ t) := S.prec_trans hr ht
  have hle : -r ≤ t := (hγ.prec_iff_le (-r) t).mp hrt
  have htri : S.tau (γ (-r)) x + S.tau x (γ t) ≤ S.tau (γ (-r)) (γ t) :=
    S.reverse_triangle hr ht
  rw [hγ.unit_speed hle] at htri
  unfold bMinusApprox bPlusApprox
  linarith

theorem bPlusSet_nonempty {X : Type*} {S : LorentzianCausalSpace X} {γ : ℝ → X}
    {x : X} (hx : InLineDomain S γ x) : (bPlusSet S γ x).Nonempty := by
  obtain ⟨t₁, ht₁⟩ := hx.future_bound
  exact ⟨bPlusApprox S γ x t₁, t₁, ht₁, rfl⟩

theorem bMinusSet_nonempty {X : Type*} {S : LorentzianCausalSpace X} {γ : ℝ → X}
    {x : X} (hx : InLineDomain S γ x) : (bMinusSet S γ x).Nonempty := by
  obtain ⟨r₀, hr₀⟩ := hx.past_bound
  exact ⟨bMinusApprox S γ x r₀, r₀, hr₀, rfl⟩

theorem bPlusSet_bddBelow {X : Type*} {S : LorentzianCausalSpace X} {γ : ℝ → X}
    (hγ : CompleteTimelikeLine S γ) {x : X} (hx : InLineDomain S γ x) :
    BddBelow (bPlusSet S γ x) := by
  obtain ⟨r₀, hr₀⟩ := hx.past_bound
  refine ⟨bMinusApprox S γ x r₀, ?_⟩
  rintro v ⟨t, ht, rfl⟩
  exact bMinusApprox_le_bPlusApprox hγ hr₀ ht

theorem bMinusSet_bddAbove {X : Type*} {S : LorentzianCausalSpace X} {γ : ℝ → X}
    (hγ : CompleteTimelikeLine S γ) {x : X} (hx : InLineDomain S γ x) :
    BddAbove (bMinusSet S γ x) := by
  obtain ⟨t₁, ht₁⟩ := hx.future_bound
  refine ⟨bPlusApprox S γ x t₁, ?_⟩
  rintro v ⟨r, hr, rfl⟩
  exact bMinusApprox_le_bPlusApprox hγ hr ht₁

/-! ## Section 3: Busemann Ordering, Line Calibration & Steep Time-Function Inequality -/

/-- **Fundamental Busemann Ordering (`busemann_minus_le_plus`):**
For every `x` in the chronological domain of `γ`, `b⁻(x) ≤ b⁺(x)`. -/
theorem busemann_minus_le_plus {X : Type*} {S : LorentzianCausalSpace X} {γ : ℝ → X}
    (hγ : CompleteTimelikeLine S γ) {x : X} (hx : InLineDomain S γ x) :
    bMinus S γ x ≤ bPlus S γ x := by
  refine csSup_le (bMinusSet_nonempty hx) ?_
  rintro u ⟨r, hr, rfl⟩
  refine le_csInf (bPlusSet_nonempty hx) ?_
  rintro v ⟨t, ht, rfl⟩
  exact bMinusApprox_le_bPlusApprox hγ hr ht

/-- **Calibration on the Generating Line (`busemann_eq_param_on_line`):**
Along `γ`, both `b⁺(γ s) = s` and `b⁻(γ s) = s`. -/
theorem busemann_eq_param_on_line {X : Type*} {S : LorentzianCausalSpace X} {γ : ℝ → X}
    (hγ : CompleteTimelikeLine S γ) (s : ℝ) :
    bPlus S γ (γ s) = s ∧ bMinus S γ (γ s) = s := by
  have hDom := hγ.inLineDomain s
  constructor
  · apply le_antisymm
    · refine csInf_le (bPlusSet_bddBelow hγ hDom) ?_
      refine ⟨s, (hγ.prec_iff_le s s).mpr le_rfl, ?_⟩
      unfold bPlusApprox
      rw [hγ.unit_speed le_rfl]
      ring
    · refine le_csInf (bPlusSet_nonempty hDom) ?_
      rintro v ⟨t, ht, rfl⟩
      have hst : s ≤ t := (hγ.prec_iff_le s t).mp ht
      unfold bPlusApprox
      rw [hγ.unit_speed hst]
      linarith
  · apply le_antisymm
    · refine csSup_le (bMinusSet_nonempty hDom) ?_
      rintro v ⟨r, hr, rfl⟩
      have hrs : -r ≤ s := (hγ.prec_iff_le (-r) s).mp hr
      unfold bMinusApprox
      rw [hγ.unit_speed hrs]
      linarith
    · refine le_csSup (bMinusSet_bddAbove hγ hDom) ?_
      refine ⟨-s, (hγ.prec_iff_le (-(-s)) s).mpr (by linarith), ?_⟩
      unfold bMinusApprox
      rw [hγ.unit_speed (by linarith : -(-s) ≤ s)]
      ring

/-- **Steep Time-Function Inequality (`busemann_steep_time_function`):**
Whenever `x ≺ y` inside the domain of `γ`, both `b⁺` and `b⁻` increase by at least `τ(x, y)`:
`τ(x, y) ≤ b⁺(y) - b⁺(x)` and `τ(x, y) ≤ b⁻(y) - b⁻(x)`. -/
theorem busemann_steep_time_function {X : Type*} {S : LorentzianCausalSpace X} {γ : ℝ → X}
    (hγ : CompleteTimelikeLine S γ) {x y : X}
    (hx : InLineDomain S γ x) (hy : InLineDomain S γ y) (hxy : S.prec x y) :
    S.tau x y ≤ bPlus S γ y - bPlus S γ x ∧ S.tau x y ≤ bMinus S γ y - bMinus S γ x := by
  constructor
  · have hLe : bPlus S γ x + S.tau x y ≤ bPlus S γ y := by
      refine le_csInf (bPlusSet_nonempty hy) ?_
      rintro v ⟨t, ht, rfl⟩
      have hxt : S.prec x (γ t) := S.prec_trans hxy ht
      have htri : S.tau x y + S.tau y (γ t) ≤ S.tau x (γ t) := S.reverse_triangle hxy ht
      have hInfLe : bPlus S γ x ≤ bPlusApprox S γ x t :=
        csInf_le (bPlusSet_bddBelow hγ hx) ⟨t, hxt, rfl⟩
      unfold bPlusApprox at hInfLe ⊢
      linarith
    linarith
  · have hLe : bMinus S γ x + S.tau x y ≤ bMinus S γ y := by
      have hSub : bMinus S γ x ≤ bMinus S γ y - S.tau x y := by
        refine csSup_le (bMinusSet_nonempty hx) ?_
        rintro v ⟨r, hr, rfl⟩
        have hry : S.prec (γ (-r)) y := S.prec_trans hr hxy
        have htri : S.tau (γ (-r)) x + S.tau x y ≤ S.tau (γ (-r)) y := S.reverse_triangle hr hxy
        have hLeSup : bMinusApprox S γ y r ≤ bMinus S γ y :=
          le_csSup (bMinusSet_bddAbove hγ hy) ⟨r, hry, rfl⟩
        unfold bMinusApprox at hLeSup ⊢
        linarith
      linarith
    linarith

/-! ## Section 4: Zero-Gap Co-Ray Gluing to a Complete Timelike Line -/

/-- A pair of past/future unit-speed co-rays `(σMinus, σPlus)` meeting at `x₀ = σMinus 0 = σPlus 0`,
calibrating `bMinus` on `(-∞, 0]` and `bPlus` on `[0, ∞)` inside `InLineDomain S γ`. -/
structure CoRayPair {X : Type*} (S : LorentzianCausalSpace X) (γ : ℝ → X) (x₀ : X)
    (σMinus σPlus : ℝ → X) : Prop where
  meet_zero : σMinus 0 = x₀ ∧ σPlus 0 = x₀
  past_domain : ∀ s : ℝ, s ≤ 0 → InLineDomain S γ (σMinus s)
  future_domain : ∀ t : ℝ, 0 ≤ t → InLineDomain S γ (σPlus t)
  past_prec : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ → s₂ ≤ 0 → S.prec (σMinus s₁) (σMinus s₂)
  future_prec : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → S.prec (σPlus t₁) (σPlus t₂)
  past_unit : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ → s₂ ≤ 0 → S.tau (σMinus s₁) (σMinus s₂) = s₂ - s₁
  future_unit : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → S.tau (σPlus t₁) (σPlus t₂) = t₂ - t₁
  past_calibrates : ∀ s : ℝ, s ≤ 0 → bMinus S γ (σMinus s) = bMinus S γ x₀ + s
  future_calibrates : ∀ t : ℝ, 0 ≤ t → bPlus S γ (σPlus t) = bPlus S γ x₀ + t
  no_backward_prec : ∀ s t : ℝ, S.prec (if s ≤ 0 then σMinus s else σPlus s)
    (if t ≤ 0 then σMinus t else σPlus t) → s ≤ t

/-- The glued curve obtained by concatenating `σMinus` on `(-∞, 0]` with `σPlus` on `(0, ∞)`. -/
def gluedCoRay {X : Type*} (σMinus σPlus : ℝ → X) (u : ℝ) : X :=
  if u ≤ 0 then σMinus u else σPlus u

theorem gluedCoRay_le_zero {X : Type*} {σMinus σPlus : ℝ → X} {u : ℝ} (hu : u ≤ 0) :
    gluedCoRay σMinus σPlus u = σMinus u := by
  simp [gluedCoRay, hu]

theorem gluedCoRay_nonneg {X : Type*} {S : LorentzianCausalSpace X} {γ : ℝ → X} {x₀ : X}
    {σMinus σPlus : ℝ → X} (hPair : CoRayPair S γ x₀ σMinus σPlus) {u : ℝ} (hu : 0 ≤ u) :
    gluedCoRay σMinus σPlus u = σPlus u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp [gluedCoRay, hPair.meet_zero.1, hPair.meet_zero.2]
  · simp [gluedCoRay, not_le.mpr hpos]

/-- **Zero-Gap Co-Ray Gluing Theorem (`zero_gap_glues_complete_timelike_line`):**
When a past co-ray `σMinus` and future co-ray `σPlus` meet at `x₀` with zero Busemann gap
`bPlus S γ x₀ = bMinus S γ x₀`, the glued curve `gluedCoRay σMinus σPlus` is a complete
unit-speed timelike line (`CompleteTimelikeLine`), and zero Busemann gap persists along the
entire line: `bPlus S γ (σ u) = bMinus S γ (σ u) = bPlus S γ x₀ + u`. -/
theorem zero_gap_glues_complete_timelike_line {X : Type*} {S : LorentzianCausalSpace X} {γ : ℝ → X}
    (hγ : CompleteTimelikeLine S γ) {x₀ : X} {σMinus σPlus : ℝ → X}
    (hPair : CoRayPair S γ x₀ σMinus σPlus) (hZeroGap : bPlus S γ x₀ = bMinus S γ x₀) :
    CompleteTimelikeLine S (gluedCoRay σMinus σPlus) ∧
      ∀ u : ℝ, bPlus S γ (gluedCoRay σMinus σPlus u) = bPlus S γ x₀ + u ∧
               bMinus S γ (gluedCoRay σMinus σPlus u) = bPlus S γ x₀ + u := by
  have hPrec : ∀ s t : ℝ, s ≤ t →
      S.prec (gluedCoRay σMinus σPlus s) (gluedCoRay σMinus σPlus t) := by
    intro s t hst
    by_cases hs : s ≤ 0
    · by_cases ht : t ≤ 0
      · rw [gluedCoRay_le_zero hs, gluedCoRay_le_zero ht]
        exact hPair.past_prec s t hst ht
      · have h0t : 0 ≤ t := (not_le.mp ht).le
        rw [gluedCoRay_le_zero hs, gluedCoRay_nonneg hPair h0t]
        have hs0 : S.prec (σMinus s) x₀ :=
          hPair.meet_zero.1 ▸ hPair.past_prec s 0 hs le_rfl
        have h0tP : S.prec x₀ (σPlus t) :=
          hPair.meet_zero.2 ▸ hPair.future_prec 0 t le_rfl h0t
        exact S.prec_trans hs0 h0tP
    · have h0s : 0 ≤ s := (not_le.mp hs).le
      have h0t : 0 ≤ t := h0s.trans hst
      rw [gluedCoRay_nonneg hPair h0s, gluedCoRay_nonneg hPair h0t]
      exact hPair.future_prec s t h0s hst
  have hUnit : ∀ {s t : ℝ}, s ≤ t →
      S.tau (gluedCoRay σMinus σPlus s) (gluedCoRay σMinus σPlus t) = t - s := by
    intro s t hst
    by_cases hs : s ≤ 0
    · by_cases ht : t ≤ 0
      · rw [gluedCoRay_le_zero hs, gluedCoRay_le_zero ht]
        exact hPair.past_unit s t hst ht
      · have h0t : 0 ≤ t := (not_le.mp ht).le
        rw [gluedCoRay_le_zero hs, gluedCoRay_nonneg hPair h0t]
        have hs0 : S.prec (σMinus s) x₀ :=
          hPair.meet_zero.1 ▸ hPair.past_prec s 0 hs le_rfl
        have h0tP : S.prec x₀ (σPlus t) :=
          hPair.meet_zero.2 ▸ hPair.future_prec 0 t le_rfl h0t
        have hLower : t - s ≤ S.tau (σMinus s) (σPlus t) := by
          have htri := S.reverse_triangle hs0 h0tP
          have h1 : S.tau (σMinus s) x₀ = -s := by
            simpa [hPair.meet_zero.1] using hPair.past_unit s 0 hs le_rfl
          have h2 : S.tau x₀ (σPlus t) = t := by
            simpa [hPair.meet_zero.2] using hPair.future_unit 0 t le_rfl h0t
          linarith
        have hUpper : S.tau (σMinus s) (σPlus t) ≤ t - s := by
          have hSteep := (busemann_steep_time_function hγ (hPair.past_domain s hs)
            (hPair.future_domain t h0t) (S.prec_trans hs0 h0tP)).1
          have hLePlus := busemann_minus_le_plus hγ (hPair.past_domain s hs)
          have hCalM := hPair.past_calibrates s hs
          have hCalP := hPair.future_calibrates t h0t
          linarith
        exact le_antisymm hUpper hLower
    · have h0s : 0 ≤ s := (not_le.mp hs).le
      have h0t : 0 ≤ t := h0s.trans hst
      rw [gluedCoRay_nonneg hPair h0s, gluedCoRay_nonneg hPair h0t]
      exact hPair.future_unit s t h0s hst
  have hLine : CompleteTimelikeLine S (gluedCoRay σMinus σPlus) := {
    prec_iff_le := fun s t => ⟨hPair.no_backward_prec s t, hPrec s t⟩
    unit_speed := fun hst => hUnit hst
  }
  refine ⟨hLine, fun u => ?_⟩
  by_cases hu : u ≤ 0
  · rw [gluedCoRay_le_zero hu]
    have hMinusEq : bMinus S γ (σMinus u) = bPlus S γ x₀ + u := by
      rw [hPair.past_calibrates u hu, hZeroGap]
    have hSteep : S.tau (σMinus u) x₀ ≤ bPlus S γ x₀ - bPlus S γ (σMinus u) := by
      have h0 : S.prec (σMinus u) x₀ :=
        hPair.meet_zero.1 ▸ hPair.past_prec u 0 hu le_rfl
      have hDom0 : InLineDomain S γ x₀ :=
        hPair.meet_zero.1 ▸ hPair.past_domain 0 le_rfl
      exact (busemann_steep_time_function hγ (hPair.past_domain u hu) hDom0 h0).1
    have hTau : S.tau (σMinus u) x₀ = -u := by
      simpa [hPair.meet_zero.1] using hPair.past_unit u 0 hu le_rfl
    have hLe : bMinus S γ (σMinus u) ≤ bPlus S γ (σMinus u) :=
      busemann_minus_le_plus hγ (hPair.past_domain u hu)
    constructor <;> linarith
  · have h0u : 0 ≤ u := (not_le.mp hu).le
    rw [gluedCoRay_nonneg hPair h0u]
    have hPlusEq : bPlus S γ (σPlus u) = bPlus S γ x₀ + u := hPair.future_calibrates u h0u
    have hSteep : S.tau x₀ (σPlus u) ≤ bMinus S γ (σPlus u) - bMinus S γ x₀ := by
      have h0 : S.prec x₀ (σPlus u) :=
        hPair.meet_zero.2 ▸ hPair.future_prec 0 u le_rfl h0u
      have hDom0 : InLineDomain S γ x₀ :=
        hPair.meet_zero.2 ▸ hPair.future_domain 0 le_rfl
      exact (busemann_steep_time_function hγ hDom0 (hPair.future_domain u h0u) h0).2
    have hTau : S.tau x₀ (σPlus u) = u := by
      simpa [hPair.meet_zero.2] using hPair.future_unit 0 u le_rfl h0u
    have hLe : bMinus S γ (σPlus u) ≤ bPlus S γ (σPlus u) :=
      busemann_minus_le_plus hγ (hPair.future_domain u h0u)
    constructor <;> linarith

end

end LorentzianSplittingTheorem
