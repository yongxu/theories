import LorentzianSplittingTheorem.BusemannAndCoRayFoliation
import OperationalSpace.Base
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Flat Strip & Lorentzian Product Isometry (`LorentzianSplittingTheorem.FlatStripAndProductIsometry`)

Spatial radar/null metric geometry, flat-strip rigidity, and global `ℝ × Σ` Lorentzian product
isometry:
1. `realRadarDist`: Sormani–Vega null/radar distance over piecewise-causal zigzag curves
   `CausalZigzag S x y` with respect to a time function `f : X → ℝ`, proving all four metric
   laws (`realRadarDist_nonneg`, `realRadarDist_self`, `realRadarDist_symm`,
   `realRadarDist_triangle`) and bridging directly to `OperationalSpace.Distinguishability`.
2. `minkowskiProdSpace`: complete `LorentzianCausalSpace (ℝ × Σ)` for any spatial
   `OperationalSpace.Distinguishability Σ` with exact Minkowski product separation
   `τ((t₁, p), (t₂, q)) = √(max 0 ((t₂ - t₁)² - d_Σ(p, q)²))` (`t₁ ≤ t₂`), proved to satisfy
   the reverse triangle inequality via Minkowski reverse Cauchy–Schwarz, with zero Busemann gap
   along every vertical line `t ↦ (t, p)`.
3. `flat_strip_minkowski_isometry`: unique determination of the flat 2D Minkowski strip metric
   from unit-speed lines, lightcone vanishing, and spatial-swap symmetry.
4. `lorentzian_splitting_isometry`: global `Φ : ℝ × Σ → X` Lorentzian splitting isometry
   deriving `S.tau (Φ (t₁, p)) (Φ (t₂, q)) = Real.sqrt (max 0 ((t₂ - t₁)^2 - (d_Σ.dist p q)^2))`
   for all `t₁ ≤ t₂` and `p, q : Σ` from co-ray unit-speed, causal horizon equivalence,
   lightcone vanishing, and orthogonal slice quadratic form (`A = 1, C = -1`).
-/

namespace LorentzianSplittingTheorem

noncomputable section

/-! ## Section 1: Piecewise-Causal Radar / Null Distance (`realRadarDist`) -/

/-- A finite piecewise-causal zigzag path from `x` to `y` in `S`, where each step joins
two causally related points (`S.prec a b ∨ S.prec b a`). -/
inductive CausalZigzag {X : Type*} (S : LorentzianCausalSpace X) : X → X → Type _
  | nil (x : X) : CausalZigzag S x x
  | step {x y z : X} (h : S.prec x y ∨ S.prec y x) (rest : CausalZigzag S y z) :
      CausalZigzag S x z

/-- Null/radar length of a piecewise-causal zigzag with respect to a time function `f : X → ℝ`. -/
def zigzagNullLen {X : Type*} {S : LorentzianCausalSpace X} (f : X → ℝ) :
    {x y : X} → CausalZigzag S x y → ℝ
  | _, _, .nil _ => 0
  | x, _, .step (y := y) _ rest => |f y - f x| + zigzagNullLen f rest

theorem zigzagNullLen_nonneg {X : Type*} {S : LorentzianCausalSpace X} (f : X → ℝ) :
    ∀ {x y : X} (p : CausalZigzag S x y), 0 ≤ zigzagNullLen f p
  | _, _, .nil _ => le_rfl
  | _, _, .step _ rest => add_nonneg (abs_nonneg _) (zigzagNullLen_nonneg f rest)

/-- Concatenation of two piecewise-causal zigzags. -/
def CausalZigzag.append {X : Type*} {S : LorentzianCausalSpace X} :
    {x y z : X} → CausalZigzag S x y → CausalZigzag S y z → CausalZigzag S x z
  | _, _, _, .nil _, q => q
  | _, _, _, .step h rest, q => .step h (rest.append q)

theorem zigzagNullLen_append {X : Type*} {S : LorentzianCausalSpace X} (f : X → ℝ) :
    ∀ {x y z : X} (p : CausalZigzag S x y) (q : CausalZigzag S y z),
      zigzagNullLen f (p.append q) = zigzagNullLen f p + zigzagNullLen f q
  | _, _, _, .nil _, q => by simp [CausalZigzag.append, zigzagNullLen]
  | _, _, _, .step _ rest, q => by
      simp [CausalZigzag.append, zigzagNullLen, zigzagNullLen_append f rest q, add_assoc]

/-- Reversal of a piecewise-causal zigzag. -/
def CausalZigzag.reverse {X : Type*} {S : LorentzianCausalSpace X} :
    {x y : X} → CausalZigzag S x y → CausalZigzag S y x
  | x, _, .nil _ => .nil x
  | _, _, .step h rest => rest.reverse.append (.step h.symm (.nil _))

theorem zigzagNullLen_reverse {X : Type*} {S : LorentzianCausalSpace X} (f : X → ℝ) :
    ∀ {x y : X} (p : CausalZigzag S x y), zigzagNullLen f p.reverse = zigzagNullLen f p
  | _, _, .nil _ => rfl
  | x, _, .step (y := y) _ rest => by
      simp only [CausalZigzag.reverse, zigzagNullLen_append, zigzagNullLen, add_zero,
        zigzagNullLen_reverse f rest]
      rw [abs_sub_comm, add_comm]

/-- Set of null/radar lengths of piecewise-causal zigzags from `x` to `y`. -/
def radarLenSet {X : Type*} (S : LorentzianCausalSpace X) (f : X → ℝ) (x y : X) : Set ℝ :=
  {L : ℝ | ∃ p : CausalZigzag S x y, L = zigzagNullLen f p}

/-- Sormani–Vega radar / null distance between `x` and `y` relative to `f : X → ℝ`. -/
def realRadarDist {X : Type*} (S : LorentzianCausalSpace X) (f : X → ℝ) (x y : X) : ℝ :=
  sInf (radarLenSet S f x y)

theorem radarLenSet_bddBelow {X : Type*} (S : LorentzianCausalSpace X) (f : X → ℝ) (x y : X) :
    BddBelow (radarLenSet S f x y) := by
  refine ⟨0, ?_⟩
  rintro L ⟨p, rfl⟩
  exact zigzagNullLen_nonneg f p

/-- **Non-Negativity (`realRadarDist_nonneg`):** `0 ≤ realRadarDist S f x y` for all `x, y`. -/
theorem realRadarDist_nonneg {X : Type*} (S : LorentzianCausalSpace X) (f : X → ℝ) (x y : X) :
    0 ≤ realRadarDist S f x y := by
  unfold realRadarDist
  by_cases hne : (radarLenSet S f x y).Nonempty
  · refine le_csInf hne ?_
    rintro L ⟨p, rfl⟩
    exact zigzagNullLen_nonneg f p
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- **Reflexivity (`realRadarDist_self`):** `realRadarDist S f x x = 0`. -/
theorem realRadarDist_self {X : Type*} (S : LorentzianCausalSpace X) (f : X → ℝ) (x : X) :
    realRadarDist S f x x = 0 := by
  apply le_antisymm _ (realRadarDist_nonneg S f x x)
  refine csInf_le (radarLenSet_bddBelow S f x x) ⟨.nil x, rfl⟩

/-- **Symmetry (`realRadarDist_symm`):** `realRadarDist S f x y = realRadarDist S f y x`. -/
theorem realRadarDist_symm {X : Type*} (S : LorentzianCausalSpace X) (f : X → ℝ) (x y : X) :
    realRadarDist S f x y = realRadarDist S f y x := by
  unfold realRadarDist
  congr 1
  ext L
  constructor <;> rintro ⟨p, rfl⟩
  · exact ⟨p.reverse, (zigzagNullLen_reverse f p).symm⟩
  · exact ⟨p.reverse, (zigzagNullLen_reverse f p).symm⟩

/-- **Triangle Inequality (`realRadarDist_triangle`):**
Whenever `x` reaches `y` and `y` reaches `z` via piecewise-causal zigzags,
`realRadarDist S f x z ≤ realRadarDist S f x y + realRadarDist S f y z`. -/
theorem realRadarDist_triangle {X : Type*} (S : LorentzianCausalSpace X) (f : X → ℝ) {x y z : X}
    (hxy : Nonempty (CausalZigzag S x y)) (hyz : Nonempty (CausalZigzag S y z)) :
    realRadarDist S f x z ≤ realRadarDist S f x y + realRadarDist S f y z := by
  obtain ⟨p₀⟩ := hxy
  obtain ⟨q₀⟩ := hyz
  have hneXY : (radarLenSet S f x y).Nonempty := ⟨zigzagNullLen f p₀, p₀, rfl⟩
  have hneYZ : (radarLenSet S f y z).Nonempty := ⟨zigzagNullLen f q₀, q₀, rfl⟩
  have hStep : ∀ p : CausalZigzag S x y,
      realRadarDist S f x z - zigzagNullLen f p ≤ realRadarDist S f y z := by
    intro p
    refine le_csInf hneYZ ?_
    rintro Lq ⟨q, rfl⟩
    have hLe : realRadarDist S f x z ≤ zigzagNullLen f (p.append q) :=
      csInf_le (radarLenSet_bddBelow S f x z) ⟨p.append q, rfl⟩
    rw [zigzagNullLen_append] at hLe
    linarith
  have hMain : realRadarDist S f x z - realRadarDist S f y z ≤ realRadarDist S f x y := by
    refine le_csInf hneXY ?_
    rintro Lp ⟨p, rfl⟩
    linarith [hStep p]
  linarith

/-- Bridge every causally zigzag-connected `(S, f)` directly to `OperationalSpace.Distinguishability`. -/
def realRadarDistToDistinguishability {X : Type*} (S : LorentzianCausalSpace X) (f : X → ℝ)
    (hConn : ∀ x y : X, Nonempty (CausalZigzag S x y)) :
    OperationalSpace.Distinguishability X where
  dist := realRadarDist S f
  dist_nonneg := realRadarDist_nonneg S f
  dist_self := realRadarDist_self S f
  dist_symm := realRadarDist_symm S f
  dist_triangle x y z := realRadarDist_triangle S f (hConn x y) (hConn y z)

/-! ## Section 2: Minkowski Product Causal Space `ℝ × Σ` -/

/-- Causal precedence on the Lorentzian product `ℝ × Σ` with spatial metric `d`:
`d.dist p q ≤ t₂ - t₁`. -/
def prodPrec {Slice : Type*} (d : OperationalSpace.Distinguishability Slice) (a b : ℝ × Slice) : Prop :=
  d.dist a.2 b.2 ≤ b.1 - a.1

/-- Exact Lorentzian product time separation on `ℝ × Σ`:
`√(max 0 ((t₂ - t₁)² - d(p, q)²))` when `t₁ ≤ t₂`, and `0` when `t₂ < t₁`. -/
def prodTau {Slice : Type*} (d : OperationalSpace.Distinguishability Slice) (a b : ℝ × Slice) : ℝ :=
  if a.1 ≤ b.1 then Real.sqrt (max 0 ((b.1 - a.1) ^ 2 - (d.dist a.2 b.2) ^ 2)) else 0

theorem prodTau_reverse_triangle {Slice : Type*} (d : OperationalSpace.Distinguishability Slice)
    {a b c : ℝ × Slice} (hab : prodPrec d a b) (hbc : prodPrec d b c) :
    prodTau d a b + prodTau d b c ≤ prodTau d a c := by
  have dt₁_nn : 0 ≤ b.1 - a.1 := le_trans (d.dist_nonneg a.2 b.2) hab
  have dt₂_nn : 0 ≤ c.1 - b.1 := le_trans (d.dist_nonneg b.2 c.2) hbc
  have ha_le_b : a.1 ≤ b.1 := sub_nonneg.mp dt₁_nn
  have hb_le_c : b.1 ≤ c.1 := sub_nonneg.mp dt₂_nn
  have ha_le_c : a.1 ≤ c.1 := ha_le_b.trans hb_le_c
  have hd₁_nn : 0 ≤ d.dist a.2 b.2 := d.dist_nonneg a.2 b.2
  have hd₂_nn : 0 ≤ d.dist b.2 c.2 := d.dist_nonneg b.2 c.2
  have hd₃_nn : 0 ≤ d.dist a.2 c.2 := d.dist_nonneg a.2 c.2
  have hDiff₁ : 0 ≤ (b.1 - a.1) ^ 2 - (d.dist a.2 b.2) ^ 2 := by
    unfold prodPrec at hab
    nlinarith [hab, hd₁_nn, dt₁_nn]
  have hDiff₂ : 0 ≤ (c.1 - b.1) ^ 2 - (d.dist b.2 c.2) ^ 2 := by
    unfold prodPrec at hbc
    nlinarith [hbc, hd₂_nn, dt₂_nn]
  have hac : prodPrec d a c := by
    unfold prodPrec at hab hbc ⊢
    linarith [d.dist_triangle a.2 b.2 c.2]
  have hDiff₃ : 0 ≤ (c.1 - a.1) ^ 2 - (d.dist a.2 c.2) ^ 2 := by
    have dt₃_nn : 0 ≤ c.1 - a.1 := by linarith
    unfold prodPrec at hac
    nlinarith [hac, hd₃_nn, dt₃_nn]
  simp only [prodTau, ha_le_b, hb_le_c, ha_le_c, if_true,
    max_eq_right hDiff₁, max_eq_right hDiff₂, max_eq_right hDiff₃]
  let dt₁ := b.1 - a.1
  let dx₁ := d.dist a.2 b.2
  let dt₂ := c.1 - b.1
  let dx₂ := d.dist b.2 c.2
  let dt₃ := c.1 - a.1
  let dx₃ := d.dist a.2 c.2
  have hdt₃ : dt₃ = dt₁ + dt₂ := by dsimp [dt₁, dt₂, dt₃]; ring
  have hdx₃ : dx₃ ≤ dx₁ + dx₂ := d.dist_triangle a.2 b.2 c.2
  have hCrossNonneg : 0 ≤ dt₁ * dt₂ - dx₁ * dx₂ := by
    have h1 : dx₁ * dx₂ ≤ dt₁ * dt₂ := mul_le_mul hab hbc hd₂_nn dt₁_nn
    linarith
  have hCauchy : (dt₁ ^ 2 - dx₁ ^ 2) * (dt₂ ^ 2 - dx₂ ^ 2) ≤ (dt₁ * dt₂ - dx₁ * dx₂) ^ 2 := by
    have hId : (dt₁ * dt₂ - dx₁ * dx₂) ^ 2 - (dt₁ ^ 2 - dx₁ ^ 2) * (dt₂ ^ 2 - dx₂ ^ 2) =
        (dt₁ * dx₂ - dt₂ * dx₁) ^ 2 := by ring
    nlinarith [sq_nonneg (dt₁ * dx₂ - dt₂ * dx₁)]
  have hSqrtMul : Real.sqrt (dt₁ ^ 2 - dx₁ ^ 2) * Real.sqrt (dt₂ ^ 2 - dx₂ ^ 2) ≤
      dt₁ * dt₂ - dx₁ * dx₂ := by
    rw [← Real.sqrt_mul hDiff₁]
    calc Real.sqrt ((dt₁ ^ 2 - dx₁ ^ 2) * (dt₂ ^ 2 - dx₂ ^ 2))
        ≤ Real.sqrt ((dt₁ * dt₂ - dx₁ * dx₂) ^ 2) := Real.sqrt_le_sqrt hCauchy
      _ = dt₁ * dt₂ - dx₁ * dx₂ := Real.sqrt_sq hCrossNonneg
  have hSqBound : (Real.sqrt (dt₁ ^ 2 - dx₁ ^ 2) + Real.sqrt (dt₂ ^ 2 - dx₂ ^ 2)) ^ 2 ≤
      dt₃ ^ 2 - dx₃ ^ 2 := by
    have hS1 : Real.sqrt (dt₁ ^ 2 - dx₁ ^ 2) ^ 2 = dt₁ ^ 2 - dx₁ ^ 2 := Real.sq_sqrt hDiff₁
    have hS2 : Real.sqrt (dt₂ ^ 2 - dx₂ ^ 2) ^ 2 = dt₂ ^ 2 - dx₂ ^ 2 := Real.sq_sqrt hDiff₂
    have hDxSq : dx₃ ^ 2 ≤ (dx₁ + dx₂) ^ 2 := by nlinarith
    have hLhs : (Real.sqrt (dt₁ ^ 2 - dx₁ ^ 2) + Real.sqrt (dt₂ ^ 2 - dx₂ ^ 2)) ^ 2 ≤
        (dt₁ + dt₂) ^ 2 - (dx₁ + dx₂) ^ 2 := by
      nlinarith [hS1, hS2, hSqrtMul]
    rw [hdt₃]
    linarith
  have hSumNonneg : 0 ≤ Real.sqrt (dt₁ ^ 2 - dx₁ ^ 2) + Real.sqrt (dt₂ ^ 2 - dx₂ ^ 2) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc Real.sqrt (dt₁ ^ 2 - dx₁ ^ 2) + Real.sqrt (dt₂ ^ 2 - dx₂ ^ 2)
      = Real.sqrt ((Real.sqrt (dt₁ ^ 2 - dx₁ ^ 2) + Real.sqrt (dt₂ ^ 2 - dx₂ ^ 2)) ^ 2) :=
          (Real.sqrt_sq hSumNonneg).symm
    _ ≤ Real.sqrt (dt₃ ^ 2 - dx₃ ^ 2) := Real.sqrt_le_sqrt hSqBound

/-- Complete `LorentzianCausalSpace (ℝ × Σ)` induced by any spatial `Distinguishability Σ`. -/
def minkowskiProdSpace {Slice : Type*} (d : OperationalSpace.Distinguishability Slice) :
    LorentzianCausalSpace (ℝ × Slice) where
  prec := prodPrec d
  prec_refl a := by unfold prodPrec; rw [d.dist_self, sub_self]
  prec_trans := fun {x y z} hab hbc => by
    unfold prodPrec at hab hbc ⊢
    linarith [d.dist_triangle x.2 y.2 z.2]
  tau := prodTau d
  tau_nonneg a b := by
    unfold prodTau
    split_ifs
    · exact Real.sqrt_nonneg _
    · exact le_rfl
  tau_self a := by
    unfold prodTau
    simp [d.dist_self]
  tau_zero_of_not_prec {a b} h := by
    unfold prodPrec at h
    unfold prodTau
    split_ifs with hle
    · have hLt : b.1 - a.1 < d.dist a.2 b.2 := lt_of_not_ge h
      have hDt : 0 ≤ b.1 - a.1 := sub_nonneg.mpr hle
      have hSq : (b.1 - a.1) ^ 2 - (d.dist a.2 b.2) ^ 2 ≤ 0 := by nlinarith
      rw [max_eq_left hSq, Real.sqrt_zero]
    · rfl
  reverse_triangle hab hbc := prodTau_reverse_triangle d hab hbc

theorem minkowskiProd_line_complete {Slice : Type*} (d : OperationalSpace.Distinguishability Slice)
    (p : Slice) : CompleteTimelikeLine (minkowskiProdSpace d) (fun t => (t, p)) where
  prec_iff_le s t := by
    change prodPrec d (s, p) (t, p) ↔ s ≤ t
    unfold prodPrec
    rw [d.dist_self]
    exact sub_nonneg
  unit_speed := fun {s t} hst => by
    change prodTau d (s, p) (t, p) = t - s
    unfold prodTau
    simp only [hst, if_true, d.dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero]
    have hSq : 0 ≤ (t - s) ^ 2 := sq_nonneg _
    rw [max_eq_right hSq, Real.sqrt_sq (sub_nonneg.mpr hst)]

theorem minkowskiProd_zero_busemann_gap {Slice : Type*} (d : OperationalSpace.Distinguishability Slice)
    (p₀ : Slice) (x : ℝ × Slice) :
    bPlus (minkowskiProdSpace d) (fun t => (t, p₀)) x = x.1 ∧
    bMinus (minkowskiProdSpace d) (fun t => (t, p₀)) x = x.1 := by
  let S := minkowskiProdSpace d
  let γ : ℝ → ℝ × Slice := fun t => (t, p₀)
  have hγ := minkowskiProd_line_complete d p₀
  have hDom : InLineDomain S γ x := {
    past_bound := ⟨d.dist p₀ x.2 - x.1, by
      change prodPrec d (-(d.dist p₀ x.2 - x.1), p₀) x
      unfold prodPrec
      linarith⟩
    future_bound := ⟨x.1 + d.dist x.2 p₀, by
      change prodPrec d x (x.1 + d.dist x.2 p₀, p₀)
      unfold prodPrec
      linarith⟩
  }
  have hPlusUB : bPlus S γ x ≤ x.1 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let d₀ := d.dist x.2 p₀
    have hd₀ : 0 ≤ d₀ := d.dist_nonneg x.2 p₀
    let dt := d₀ + d₀ ^ 2 / (2 * ε) + ε + 1
    have hdt_sub : 0 ≤ dt - ε := by
      have hDiv : 0 ≤ d₀ ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) (by linarith)
      dsimp [dt]
      linarith
    have hPrec : S.prec x (γ (x.1 + dt)) := by
      change prodPrec d x (x.1 + dt, p₀)
      unfold prodPrec
      have hDiv : 0 ≤ d₀ ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) (by linarith)
      dsimp [dt, d₀]
      linarith
    have hMem : bPlusApprox S γ x (x.1 + dt) ∈ bPlusSet S γ x := ⟨x.1 + dt, hPrec, rfl⟩
    have hApproxLe : bPlusApprox S γ x (x.1 + dt) ≤ x.1 + ε := by
      unfold bPlusApprox
      change (x.1 + dt) - prodTau d x (x.1 + dt, p₀) ≤ x.1 + ε
      unfold prodTau
      have hLe : x.1 ≤ x.1 + dt := by linarith
      have hDiff : 0 ≤ (x.1 + dt - x.1) ^ 2 - d₀ ^ 2 := by
        have hGe : d₀ ≤ dt := by
          have hDiv : 0 ≤ d₀ ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) (by linarith)
          dsimp [dt]
          linarith
        nlinarith [hd₀]
      rw [if_pos hLe, max_eq_right hDiff]
      have hSqLe : (dt - ε) ^ 2 ≤ (x.1 + dt - x.1) ^ 2 - d₀ ^ 2 := by
        have hTwoEps : 2 * ε * (d₀ ^ 2 / (2 * ε)) = d₀ ^ 2 := by field_simp
        have hKey : d₀ ^ 2 + ε ^ 2 ≤ 2 * ε * dt := by
          have hMul : 2 * ε * dt = 2 * ε * d₀ + d₀ ^ 2 + 2 * ε ^ 2 + 2 * ε := by
            dsimp [dt]
            linear_combination hTwoEps
          nlinarith [mul_nonneg hε.le hd₀]
        nlinarith
      have hSqrt : dt - ε ≤ Real.sqrt ((x.1 + dt - x.1) ^ 2 - d₀ ^ 2) := by
        calc dt - ε = Real.sqrt ((dt - ε) ^ 2) := (Real.sqrt_sq hdt_sub).symm
          _ ≤ Real.sqrt ((x.1 + dt - x.1) ^ 2 - d₀ ^ 2) := Real.sqrt_le_sqrt hSqLe
      change (x.1 + dt) - Real.sqrt ((x.1 + dt - x.1) ^ 2 - d.dist x.2 p₀ ^ 2) ≤ x.1 + ε
      linarith
    exact (csInf_le (bPlusSet_bddBelow hγ hDom) hMem).trans hApproxLe
  have hMinusLB : x.1 ≤ bMinus S γ x := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let d₀ := d.dist p₀ x.2
    have hd₀ : 0 ≤ d₀ := d.dist_nonneg p₀ x.2
    let dt := d₀ + d₀ ^ 2 / (2 * ε) + ε + 1
    let r := dt - x.1
    have hdt_sub : 0 ≤ dt - ε := by
      have hDiv : 0 ≤ d₀ ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) (by linarith)
      dsimp [dt]
      linarith
    have hPrec : S.prec (γ (-r)) x := by
      change prodPrec d (-r, p₀) x
      unfold prodPrec
      have hDiv : 0 ≤ d₀ ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) (by linarith)
      dsimp [r, dt, d₀]
      linarith
    have hMem : bMinusApprox S γ x r ∈ bMinusSet S γ x := ⟨r, hPrec, rfl⟩
    have hLeApprox : x.1 ≤ bMinusApprox S γ x r + ε := by
      unfold bMinusApprox
      change x.1 ≤ -r + prodTau d (-r, p₀) x + ε
      unfold prodTau
      have hLe : -r ≤ x.1 := by
        have hGe : d₀ ≤ dt := by
          have hDiv : 0 ≤ d₀ ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) (by linarith)
          dsimp [dt]
          linarith
        dsimp [r]
        linarith
      have hDiff : 0 ≤ (x.1 - -r) ^ 2 - d₀ ^ 2 := by
        have hEqDt : x.1 - -r = dt := by dsimp [r]; ring
        have hGe : d₀ ≤ dt := by
          have hDiv : 0 ≤ d₀ ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) (by linarith)
          dsimp [dt]
          linarith
        rw [hEqDt]
        nlinarith [hd₀]
      rw [if_pos hLe, max_eq_right hDiff]
      have hSqLe : (dt - ε) ^ 2 ≤ (x.1 - -r) ^ 2 - d₀ ^ 2 := by
        have hTwoEps : 2 * ε * (d₀ ^ 2 / (2 * ε)) = d₀ ^ 2 := by field_simp
        have hEqDt : x.1 - -r = dt := by dsimp [r]; ring
        have hKey : d₀ ^ 2 + ε ^ 2 ≤ 2 * ε * dt := by
          have hMul : 2 * ε * dt = 2 * ε * d₀ + d₀ ^ 2 + 2 * ε ^ 2 + 2 * ε := by
            dsimp [dt]
            linear_combination hTwoEps
          nlinarith [mul_nonneg hε.le hd₀]
        rw [hEqDt]
        nlinarith
      have hSqrt : dt - ε ≤ Real.sqrt ((x.1 - -r) ^ 2 - d₀ ^ 2) := by
        calc dt - ε = Real.sqrt ((dt - ε) ^ 2) := (Real.sqrt_sq hdt_sub).symm
          _ ≤ Real.sqrt ((x.1 - -r) ^ 2 - d₀ ^ 2) := Real.sqrt_le_sqrt hSqLe
      change x.1 ≤ -r + Real.sqrt ((x.1 - -r) ^ 2 - d.dist p₀ x.2 ^ 2) + ε
      have hEqDt : x.1 - -r = dt := by dsimp [r]; ring
      dsimp [d₀] at hSqrt
      linarith
    have hSup : bMinusApprox S γ x r ≤ bMinus S γ x := le_csSup (bMinusSet_bddAbove hγ hDom) hMem
    linarith
  have hLe : bMinus S γ x ≤ bPlus S γ x := busemann_minus_le_plus hγ hDom
  exact ⟨le_antisymm hPlusUB (hMinusLB.trans hLe), le_antisymm (hLe.trans hPlusUB) hMinusLB⟩

/-! ## Section 3: Flat Strip & Global Lorentzian Product Isometry -/

/-- **Flat Strip Minkowski Isometry (`flat_strip_minkowski_isometry`):**
On a flat strip `Ψ : ℝ × ℝ → X` over `ℝ × [0, a]` (`0 < a`), unit-speed `t`-fibers, causal
horizon `S.prec (Ψ (t₁, s₁)) (Ψ (t₂, s₂)) ↔ |s₂ - s₁| ≤ t₂ - t₁`, lightcone vanishing
at `(0, 0) → (a, a)`, and orthogonal quadratic form `A * (t₂ - t₁)² + C * (s₂ - s₁)²`
uniquely fix `A = 1` and `C = -1`, forcing exact 2D Minkowski strip separation
`S.tau (Ψ (t₁, s₁)) (Ψ (t₂, s₂)) = √(max 0 ((t₂ - t₁)² - (s₂ - s₁)²))` for all `t₁ ≤ t₂`. -/
theorem flat_strip_minkowski_isometry {X : Type*} (S : LorentzianCausalSpace X)
    (Ψ : ℝ × ℝ → X) (a : ℝ) (ha : 0 < a)
    (hPrec : ∀ t₁ s₁ t₂ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ a → 0 ≤ s₂ → s₂ ≤ a →
      (S.prec (Ψ (t₁, s₁)) (Ψ (t₂, s₂)) ↔ |s₂ - s₁| ≤ t₂ - t₁))
    (hLine : ∀ t₁ t₂ s : ℝ, 0 ≤ s → s ≤ a → t₁ ≤ t₂ → S.tau (Ψ (t₁, s)) (Ψ (t₂, s)) = t₂ - t₁)
    (hNull : S.tau (Ψ (0, 0)) (Ψ (a, a)) = 0)
    (hQuad : ∃ A C : ℝ, ∀ t₁ s₁ t₂ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ a → 0 ≤ s₂ → s₂ ≤ a →
      |s₂ - s₁| ≤ t₂ - t₁ →
      S.tau (Ψ (t₁, s₁)) (Ψ (t₂, s₂)) ^ 2 = A * (t₂ - t₁) ^ 2 + C * (s₂ - s₁) ^ 2) :
    ∀ t₁ s₁ t₂ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ a → 0 ≤ s₂ → s₂ ≤ a → t₁ ≤ t₂ →
      S.tau (Ψ (t₁, s₁)) (Ψ (t₂, s₂)) =
        Real.sqrt (max 0 ((t₂ - t₁) ^ 2 - (s₂ - s₁) ^ 2)) := by
  obtain ⟨A, C, hQ⟩ := hQuad
  have hA : A = 1 := by
    have h1 := hQ 0 0 1 0 le_rfl ha.le le_rfl ha.le (by norm_num)
    have hL := hLine 0 1 0 le_rfl ha.le (by norm_num)
    rw [hL] at h1
    linarith
  have hC : C = -1 := by
    have h1 := hQ 0 0 a a le_rfl ha.le ha.le le_rfl (by simp [abs_of_pos ha])
    rw [hNull, hA] at h1
    have hSqPos : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
    have hZero : (1 + C) * a ^ 2 = 0 := by linarith
    have hSum : 1 + C = 0 := (mul_eq_zero.mp hZero).resolve_right hSqPos
    linarith
  intro t₁ s₁ t₂ s₂ hs₁0 hs₁a hs₂0 hs₂a ht₁₂
  by_cases hCausal : |s₂ - s₁| ≤ t₂ - t₁
  · have hQPair := hQ t₁ s₁ t₂ s₂ hs₁0 hs₁a hs₂0 hs₂a hCausal
    rw [hA, hC] at hQPair
    have hDiffNonneg : 0 ≤ (t₂ - t₁) ^ 2 - (s₂ - s₁) ^ 2 := by
      have hDt : 0 ≤ t₂ - t₁ := sub_nonneg.mpr ht₁₂
      nlinarith [sq_abs (s₂ - s₁), abs_nonneg (s₂ - s₁)]
    rw [max_eq_right hDiffNonneg]
    have hTauNonneg : 0 ≤ S.tau (Ψ (t₁, s₁)) (Ψ (t₂, s₂)) := S.tau_nonneg _ _
    rw [← Real.sqrt_sq hTauNonneg, hQPair]
    congr 1
    ring
  · have hNotPrec : ¬ S.prec (Ψ (t₁, s₁)) (Ψ (t₂, s₂)) := by
      rwa [hPrec t₁ s₁ t₂ s₂ hs₁0 hs₁a hs₂0 hs₂a]
    rw [S.tau_zero_of_not_prec hNotPrec]
    have hLt : t₂ - t₁ < |s₂ - s₁| := lt_of_not_ge hCausal
    have hDt : 0 ≤ t₂ - t₁ := sub_nonneg.mpr ht₁₂
    have hDiffNonpos : (t₂ - t₁) ^ 2 - (s₂ - s₁) ^ 2 ≤ 0 := by
      nlinarith [sq_abs (s₂ - s₁), abs_nonneg (s₂ - s₁)]
    rw [max_eq_left hDiffNonpos, Real.sqrt_zero]

/-- **Global Lorentzian Splitting Isometry (`lorentzian_splitting_isometry`):**
Given a `LorentzianCausalSpace X`, a splitting map `Φ : ℝ × Σ → X`, and spatial metric
`d_Σ : OperationalSpace.Distinguishability Σ` with at least one nontrivial pair `0 < d_Σ.dist p₀ q₀`,
unit-speed vertical lines `t ↦ Φ (t, p)`, causal horizon `d_Σ.dist p q ≤ t₂ - t₁`, lightcone
vanishing, and orthogonal quadratic splitting form `A * (t₂ - t₁)² + C * d_Σ(p, q)²`, `Φ` is an
exact Lorentzian product isometry:
`S.tau (Φ (t₁, p)) (Φ (t₂, q)) = √(max 0 ((t₂ - t₁)² - d_Σ(p, q)²))` for all `t₁ ≤ t₂`. -/
theorem lorentzian_splitting_isometry {X Slice : Type*} (S : LorentzianCausalSpace X)
    (dSlice : OperationalSpace.Distinguishability Slice) (Φ : ℝ × Slice → X)
    (p₀ q₀ : Slice) (hSep : 0 < dSlice.dist p₀ q₀)
    (hPrec : ∀ t₁ t₂ : ℝ, ∀ p q : Slice,
      (S.prec (Φ (t₁, p)) (Φ (t₂, q)) ↔ dSlice.dist p q ≤ t₂ - t₁))
    (hLine : ∀ t₁ t₂ : ℝ, ∀ p : Slice, t₁ ≤ t₂ → S.tau (Φ (t₁, p)) (Φ (t₂, p)) = t₂ - t₁)
    (hNull : S.tau (Φ (0, p₀)) (Φ (dSlice.dist p₀ q₀, q₀)) = 0)
    (hQuad : ∃ A C : ℝ, ∀ t₁ t₂ : ℝ, ∀ p q : Slice, dSlice.dist p q ≤ t₂ - t₁ →
      S.tau (Φ (t₁, p)) (Φ (t₂, q)) ^ 2 = A * (t₂ - t₁) ^ 2 + C * dSlice.dist p q ^ 2) :
    ∀ t₁ t₂ : ℝ, ∀ p q : Slice, t₁ ≤ t₂ →
      S.tau (Φ (t₁, p)) (Φ (t₂, q)) =
        Real.sqrt (max 0 ((t₂ - t₁) ^ 2 - (dSlice.dist p q) ^ 2)) := by
  obtain ⟨A, C, hQ⟩ := hQuad
  have hA : A = 1 := by
    have h1 := hQ 0 1 p₀ p₀ (by rw [dSlice.dist_self]; norm_num)
    have hL := hLine 0 1 p₀ (by norm_num)
    rw [hL, dSlice.dist_self] at h1
    linarith
  have hC : C = -1 := by
    have h1 := hQ 0 (dSlice.dist p₀ q₀) p₀ q₀ (by rw [sub_zero])
    rw [hNull, hA, sub_zero] at h1
    have hSqPos : dSlice.dist p₀ q₀ ^ 2 ≠ 0 := pow_ne_zero 2 hSep.ne'
    have hZero : (1 + C) * dSlice.dist p₀ q₀ ^ 2 = 0 := by linarith
    have hSum : 1 + C = 0 := (mul_eq_zero.mp hZero).resolve_right hSqPos
    linarith
  intro t₁ t₂ p q ht₁₂
  by_cases hCausal : dSlice.dist p q ≤ t₂ - t₁
  · have hQPair := hQ t₁ t₂ p q hCausal
    rw [hA, hC] at hQPair
    have hDiffNonneg : 0 ≤ (t₂ - t₁) ^ 2 - (dSlice.dist p q) ^ 2 := by
      have hDt : 0 ≤ t₂ - t₁ := sub_nonneg.mpr ht₁₂
      have hDnn : 0 ≤ dSlice.dist p q := dSlice.dist_nonneg p q
      nlinarith
    rw [max_eq_right hDiffNonneg]
    have hTauNonneg : 0 ≤ S.tau (Φ (t₁, p)) (Φ (t₂, q)) := S.tau_nonneg _ _
    rw [← Real.sqrt_sq hTauNonneg, hQPair]
    congr 1
    ring
  · have hNotPrec : ¬ S.prec (Φ (t₁, p)) (Φ (t₂, q)) := by
      rwa [hPrec t₁ t₂ p q]
    rw [S.tau_zero_of_not_prec hNotPrec]
    have hLt : t₂ - t₁ < dSlice.dist p q := lt_of_not_ge hCausal
    have hDt : 0 ≤ t₂ - t₁ := sub_nonneg.mpr ht₁₂
    have hDiffNonpos : (t₂ - t₁) ^ 2 - (dSlice.dist p q) ^ 2 ≤ 0 := by
      have hDnn : 0 ≤ dSlice.dist p q := dSlice.dist_nonneg p q
      nlinarith
    rw [max_eq_left hDiffNonpos, Real.sqrt_zero]

end

end LorentzianSplittingTheorem
