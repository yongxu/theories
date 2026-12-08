import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic
import OperationalSpace.Base
import ScaleRenormalization.ContinuousTimeScaling

/-!
# Unified Lorentzian Length Space, Sormani–Vega Radar/Null Distance & Minkowski Product (`LorentzianSpacetimeGravity.LorentzianLengthAndRadar`)

Mother-structure foundation unifying `LorentzianContinuumEmergence.LorentzianGHAndNullDistance`
(`CFP11B`) and `LorentzianSplittingTheorem` (`CFP13B`):

1. **Canonical `LorentzianLengthSpace`:** Kunzinger–Sämann Lorentzian pre-length space over `X`
   equipped with reflexive/transitive causal precedence `prec`, non-negative time separation
   `tau : X → X → ℝ` satisfying `tau x x = 0`, `¬ prec x y → tau x y = 0` (`tau_zero_of_not_prec`),
   and the reverse triangle inequality along causal triples.
2. **Canonical `CausalZigzag` & Sormani–Vega `realRadarDist`:** Unified piecewise-causal zigzag
   curves and radar/null distance `realRadarDist` with all metric laws (`realRadarDist_nonneg`,
   `realRadarDist_self`, `realRadarDist_symm`, `realRadarDist_triangle`), exact causal-pair
   identity `realRadarDist_eq_time_diff_on_causal`, and `OperationalSpace.Distinguishability`
   bridge (`realRadarDistToDistinguishability` / `ConnectedLorentzianTimeSpace.toDistinguishability`).
3. **Canonical Minkowski Product `minkowskiProdSpace` & 1+1D Specialization:** Complete
   `LorentzianLengthSpace (ℝ × Slice)` for any `d : OperationalSpace.Distinguishability Slice`
   with `prodTau_reverse_triangle` proved once via reverse Cauchy–Schwarz, unifying
   `minkowski2DSpace := minkowskiProdSpace realLineDistinguishability` (`minkTau_reverse_triangle`),
   plus the genuine asymptotic `∀ ε > 0` proof of `minkowskiProd_zero_busemann_gap`.
4. **Discrete Sprinkling Convergence & Scale-Stable Continuum Dimension:** `δ_n → 0` convergence
   (`discrete_sprinkling_converges_to_lorentzian_limit`, `limit_preserves_reverse_triangle`,
   `limitLorentzianSpace`) and continuum dimension power-law selection via
   `ScaleRenormalization.ContinuousTimeScaling.self_similar_observable_forced_power_law`.

Scope & Limitations (`Not proved`): proves metric/causal convergence under uniform proper-time
distortion `δ_n → 0` and scale-covariant volume laws; does not prove almost-sure `δ_n → 0` for
random Poisson sprinklings in arbitrary curved manifolds.
-/

namespace LorentzianSpacetimeGravity

open Filter Topology Real Classical

noncomputable section

/-! ## 1. Canonical Lorentzian Length Space -/

set_option genSizeOfSpec false in
/-- Unified Kunzinger–Sämann Lorentzian pre-length space over carrier `X` with causal preorder
`prec` and time separation `tau : X → X → ℝ` obeying nonnegativity, zero diagonal, vanishing off
the causal future (`tau_zero_of_not_prec`), and the reverse triangle inequality along causal
triples. -/
structure LorentzianLengthSpace (X : Type*) where
  prec : X → X → Prop
  prec_refl : ∀ x, prec x x
  prec_trans : ∀ {x y z}, prec x y → prec y z → prec x z
  tau : X → X → ℝ
  tau_nonneg : ∀ x y, 0 ≤ tau x y
  tau_self : ∀ x, tau x x = 0
  tau_zero_of_not_prec : ∀ {x y}, ¬ prec x y → tau x y = 0
  reverse_triangle : ∀ {x y z}, prec x y → prec y z → tau x y + tau y z ≤ tau x z

/-! ## 2. Canonical `CausalZigzag` & Sormani–Vega Radar/Null Distance (`realRadarDist`) -/

set_option genSizeOfSpec false in
/-- Canonical finite piecewise-causal zigzag path from `x` to `y` in a `LorentzianLengthSpace X`,
where each step joins two causally related points (`L.prec a b ∨ L.prec b a`). -/
inductive CausalZigzag {X : Type*} (L : LorentzianLengthSpace X) : X → X → Type _
  | nil (x : X) : CausalZigzag L x x
  | step {x y z : X} (h : L.prec x y ∨ L.prec y x) (rest : CausalZigzag L y z) :
      CausalZigzag L x z

/-- Forward-causal zigzag step helper. -/
abbrev CausalZigzag.stepFwd {X : Type*} {L : LorentzianLengthSpace X} {x y z : X}
    (h : L.prec x y) (rest : CausalZigzag L y z) : CausalZigzag L x z :=
  .step (Or.inl h) rest

/-- Backward-causal zigzag step helper. -/
abbrev CausalZigzag.stepBwd {X : Type*} {L : LorentzianLengthSpace X} {x y z : X}
    (h : L.prec y x) (rest : CausalZigzag L y z) : CausalZigzag L x z :=
  .step (Or.inr h) rest

/-- Concatenation of two piecewise-causal zigzags. -/
def CausalZigzag.append {X : Type*} {L : LorentzianLengthSpace X} :
    {x y z : X} → CausalZigzag L x y → CausalZigzag L y z → CausalZigzag L x z
  | _, _, _, .nil _, q => q
  | _, _, _, .step h rest, q => .step h (rest.append q)

/-- Reversal of a piecewise-causal zigzag. -/
def CausalZigzag.reverse {X : Type*} {L : LorentzianLengthSpace X} :
    {x y : X} → CausalZigzag L x y → CausalZigzag L y x
  | x, _, .nil _ => .nil x
  | _, _, .step h rest => rest.reverse.append (.step h.symm (.nil _))

/-- Sormani–Vega radar/null length of a causal zigzag relative to a time function `T : X → ℝ`. -/
def zigzagNullLen {X : Type*} {L : LorentzianLengthSpace X} (T : X → ℝ) :
    {x y : X} → CausalZigzag L x y → ℝ
  | _, _, .nil _ => 0
  | x, _, .step (y := y) _ rest => |T y - T x| + zigzagNullLen T rest

theorem zigzagNullLen_nonneg {X : Type*} {L : LorentzianLengthSpace X} (T : X → ℝ) :
    ∀ {x y : X} (γ : CausalZigzag L x y), 0 ≤ zigzagNullLen T γ
  | _, _, .nil _ => le_rfl
  | _, _, .step _ rest => add_nonneg (abs_nonneg _) (zigzagNullLen_nonneg T rest)

theorem zigzagNullLen_append {X : Type*} {L : LorentzianLengthSpace X} (T : X → ℝ) :
    ∀ {x y z : X} (γ₁ : CausalZigzag L x y) (γ₂ : CausalZigzag L y z),
      zigzagNullLen T (γ₁.append γ₂) = zigzagNullLen T γ₁ + zigzagNullLen T γ₂
  | _, _, _, .nil _, γ₂ => by simp [CausalZigzag.append, zigzagNullLen]
  | _, _, _, .step _ rest, γ₂ => by
      simp [CausalZigzag.append, zigzagNullLen, zigzagNullLen_append T rest γ₂, add_assoc]

theorem zigzagNullLen_reverse {X : Type*} {L : LorentzianLengthSpace X} (T : X → ℝ) :
    ∀ {x y : X} (γ : CausalZigzag L x y), zigzagNullLen T γ.reverse = zigzagNullLen T γ
  | _, _, .nil _ => rfl
  | _, _, .step _ rest => by
      simp only [CausalZigzag.reverse, zigzagNullLen_append, zigzagNullLen, add_zero,
        zigzagNullLen_reverse T rest]
      rw [abs_sub_comm, add_comm]

theorem abs_diff_le_zigzagNullLen {X : Type*} {L : LorentzianLengthSpace X} (T : X → ℝ) :
    ∀ {x y : X} (γ : CausalZigzag L x y), |T y - T x| ≤ zigzagNullLen T γ
  | x, _, .nil _ => by simp [zigzagNullLen]
  | x, z, .step (y := y) _ rest => by
    have ih := abs_diff_le_zigzagNullLen T rest
    have htri : |T z - T x| ≤ |T z - T y| + |T y - T x| := by
      rw [show T z - T x = (T z - T y) + (T y - T x) by ring]
      exact abs_add_le _ _
    simp only [zigzagNullLen]
    linarith

/-- Set of null/radar lengths of all piecewise-causal zigzags from `x` to `y`. -/
def radarLenSet {X : Type*} (L : LorentzianLengthSpace X) (T : X → ℝ) (x y : X) : Set ℝ :=
  { r : ℝ | ∃ γ : CausalZigzag L x y, r = zigzagNullLen T γ }

theorem radarLenSet_bddBelow {X : Type*} (L : LorentzianLengthSpace X) (T : X → ℝ) (x y : X) :
    BddBelow (radarLenSet L T x y) := by
  refine ⟨0, ?_⟩
  rintro r ⟨γ, rfl⟩
  exact zigzagNullLen_nonneg T γ

/-- Unified continuous Sormani–Vega radar/null distance `d_T(x, y)` induced by `T : X → ℝ`. -/
def realRadarDist {X : Type*} (L : LorentzianLengthSpace X) (T : X → ℝ) (x y : X) : ℝ :=
  sInf (radarLenSet L T x y)

theorem realRadarDist_nonneg {X : Type*} (L : LorentzianLengthSpace X) (T : X → ℝ) (x y : X) :
    0 ≤ realRadarDist L T x y := by
  unfold realRadarDist
  by_cases hne : (radarLenSet L T x y).Nonempty
  · exact le_csInf hne fun r ⟨γ, hr⟩ => hr ▸ zigzagNullLen_nonneg T γ
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

theorem realRadarDist_self {X : Type*} (L : LorentzianLengthSpace X) (T : X → ℝ) (x : X) :
    realRadarDist L T x x = 0 := by
  apply le_antisymm _ (realRadarDist_nonneg L T x x)
  exact csInf_le (radarLenSet_bddBelow L T x x) ⟨.nil x, rfl⟩

theorem realRadarDist_symm {X : Type*} (L : LorentzianLengthSpace X) (T : X → ℝ) (x y : X) :
    realRadarDist L T x y = realRadarDist L T y x := by
  unfold realRadarDist
  congr 1
  ext r
  constructor <;> rintro ⟨γ, rfl⟩
  · exact ⟨γ.reverse, (zigzagNullLen_reverse T γ).symm⟩
  · exact ⟨γ.reverse, (zigzagNullLen_reverse T γ).symm⟩

theorem realRadarDist_triangle {X : Type*} (L : LorentzianLengthSpace X) (T : X → ℝ)
    {x y z : X} (hxy : Nonempty (CausalZigzag L x y)) (hyz : Nonempty (CausalZigzag L y z)) :
    realRadarDist L T x z ≤ realRadarDist L T x y + realRadarDist L T y z := by
  obtain ⟨γ₁⟩ := hxy
  obtain ⟨γ₂⟩ := hyz
  have hne_xy : (radarLenSet L T x y).Nonempty := ⟨zigzagNullLen T γ₁, γ₁, rfl⟩
  have hne_yz : (radarLenSet L T y z).Nonempty := ⟨zigzagNullLen T γ₂, γ₂, rfl⟩
  have hStep : ∀ γ : CausalZigzag L x y,
      realRadarDist L T x z - zigzagNullLen T γ ≤ realRadarDist L T y z := by
    intro γ
    refine le_csInf hne_yz ?_
    rintro _ ⟨η, rfl⟩
    have hLe : realRadarDist L T x z ≤ zigzagNullLen T (γ.append η) :=
      csInf_le (radarLenSet_bddBelow L T x z) ⟨γ.append η, rfl⟩
    rw [zigzagNullLen_append] at hLe
    linarith
  have hMain : realRadarDist L T x z - realRadarDist L T y z ≤ realRadarDist L T x y := by
    refine le_csInf hne_xy ?_
    rintro _ ⟨γ, rfl⟩
    linarith [hStep γ]
  linarith

/-- On any causal pair `L.prec x y`, the Sormani–Vega radar/null distance for a causal-monotone
time function `T` equals `T y - T x` exactly. -/
theorem realRadarDist_eq_time_diff_on_causal {X : Type*} (L : LorentzianLengthSpace X)
    (T : X → ℝ) (hT : ∀ {a b}, L.prec a b → T a ≤ T b)
    {x y : X} (hxy : L.prec x y) :
    realRadarDist L T x y = T y - T x := by
  apply le_antisymm
  · have hmem : T y - T x ∈ radarLenSet L T x y := by
      refine ⟨CausalZigzag.stepFwd hxy (.nil y), ?_⟩
      simp [zigzagNullLen, abs_of_nonneg (sub_nonneg.mpr (hT hxy))]
    exact csInf_le (radarLenSet_bddBelow L T x y) hmem
  · have hne : (radarLenSet L T x y).Nonempty :=
      ⟨_, CausalZigzag.stepFwd hxy (.nil y), rfl⟩
    refine le_csInf hne ?_
    rintro r ⟨γ, rfl⟩
    exact (le_abs_self _).trans (abs_diff_le_zigzagNullLen T γ)

/-- Bridge every causally zigzag-connected `(L, T)` directly to `OperationalSpace.Distinguishability`. -/
def realRadarDistToDistinguishability {X : Type*} (L : LorentzianLengthSpace X) (T : X → ℝ)
    (hConn : ∀ x y : X, Nonempty (CausalZigzag L x y)) :
    OperationalSpace.Distinguishability X where
  dist := realRadarDist L T
  dist_nonneg := realRadarDist_nonneg L T
  dist_self := realRadarDist_self L T
  dist_symm := realRadarDist_symm L T
  dist_triangle x y z := realRadarDist_triangle L T (hConn x y) (hConn y z)

set_option genSizeOfSpec false in
/-- A zigzag-connected Lorentzian length space equipped with a causal-monotone time function,
inducing a genuine `OperationalSpace.Distinguishability` pseudometric via `realRadarDist`. -/
structure ConnectedLorentzianTimeSpace (X : Type*) where
  space : LorentzianLengthSpace X
  timeFn : X → ℝ
  time_mono : ∀ {x y}, space.prec x y → timeFn x ≤ timeFn y
  connected : ∀ x y, Nonempty (CausalZigzag space x y)

/-- Embed any `ConnectedLorentzianTimeSpace` into `OperationalSpace.Distinguishability`
using Sormani–Vega radar/null distance `realRadarDist`. -/
def ConnectedLorentzianTimeSpace.toDistinguishability {X : Type*}
    (C : ConnectedLorentzianTimeSpace X) : OperationalSpace.Distinguishability X :=
  realRadarDistToDistinguishability C.space C.timeFn C.connected

/-! ## 3. Canonical Minkowski Product `minkowskiProdSpace` & 1+1D Specialization -/

/-- Causal precedence on the Lorentzian product `ℝ × Slice` with spatial metric `d`:
`d.dist p q ≤ t₂ - t₁`. -/
def prodPrec {Slice : Type*} (d : OperationalSpace.Distinguishability Slice)
    (a b : ℝ × Slice) : Prop :=
  d.dist a.2 b.2 ≤ b.1 - a.1

/-- Exact Lorentzian product time separation on `ℝ × Slice`:
`√(max 0 ((t₂ - t₁)² - d(p, q)²))` when `t₁ ≤ t₂`, and `0` when `t₂ < t₁`. -/
def prodTau {Slice : Type*} (d : OperationalSpace.Distinguishability Slice)
    (a b : ℝ × Slice) : ℝ :=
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

/-- Complete `LorentzianLengthSpace (ℝ × Slice)` induced by any spatial
`OperationalSpace.Distinguishability Slice`. -/
def minkowskiProdSpace {Slice : Type*} (d : OperationalSpace.Distinguishability Slice) :
    LorentzianLengthSpace (ℝ × Slice) where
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

/-- Standard 1D spatial Euclidean distance as an `OperationalSpace.Distinguishability ℝ`. -/
def realLineDistinguishability : OperationalSpace.Distinguishability ℝ where
  dist x y := |x - y|
  dist_nonneg x y := abs_nonneg _
  dist_self x := by simp
  dist_symm x y := abs_sub_comm x y
  dist_triangle x y z := abs_sub_le x y z

/-- Concrete continuum witness: 1+1D Minkowski spacetime realized directly as
`minkowskiProdSpace realLineDistinguishability`. -/
def minkowski2DSpace : LorentzianLengthSpace (ℝ × ℝ) :=
  minkowskiProdSpace realLineDistinguishability

/-- Causal order on 1+1D Minkowski spacetime `ℝ × ℝ`. -/
def minkPrec (p q : ℝ × ℝ) : Prop :=
  p.1 ≤ q.1 ∧ |q.2 - p.2| ≤ q.1 - p.1

theorem minkPrec_iff_prodPrec (p q : ℝ × ℝ) :
    minkPrec p q ↔ prodPrec realLineDistinguishability p q := by
  unfold minkPrec prodPrec realLineDistinguishability
  dsimp only
  rw [abs_sub_comm p.2 q.2]
  constructor
  · exact fun h => h.2
  · intro h
    have h0 : 0 ≤ q.1 - p.1 := (abs_nonneg _).trans h
    exact ⟨sub_nonneg.mp h0, h⟩

theorem minkPrec_refl (p : ℝ × ℝ) : minkPrec p p :=
  (minkPrec_iff_prodPrec p p).mpr (minkowski2DSpace.prec_refl p)

theorem minkPrec_trans {p q r : ℝ × ℝ} (hpq : minkPrec p q) (hqr : minkPrec q r) :
    minkPrec p r :=
  (minkPrec_iff_prodPrec p r).mpr
    (minkowski2DSpace.prec_trans ((minkPrec_iff_prodPrec p q).mp hpq)
      ((minkPrec_iff_prodPrec q r).mp hqr))

/-- Proper-time separation on 1+1D Minkowski spacetime `ℝ × ℝ`. -/
def minkTau (p q : ℝ × ℝ) : ℝ :=
  if minkPrec p q then Real.sqrt ((q.1 - p.1) ^ 2 - (q.2 - p.2) ^ 2) else 0

theorem minkTau_eq_prodTau (p q : ℝ × ℝ) :
    minkTau p q = prodTau realLineDistinguishability p q := by
  unfold minkTau prodTau realLineDistinguishability
  dsimp only
  rw [abs_sub_comm p.2 q.2, sq_abs]
  by_cases h : minkPrec p q
  · have hDiff : 0 ≤ (q.1 - p.1) ^ 2 - (q.2 - p.2) ^ 2 := by
      have h0 : 0 ≤ q.1 - p.1 := sub_nonneg.mpr h.1
      nlinarith [h.2, sq_abs (q.2 - p.2), abs_nonneg (q.2 - p.2)]
    rw [if_pos h, if_pos h.1, max_eq_right hDiff]
  · rw [if_neg h]
    by_cases hle : p.1 ≤ q.1
    · have hLt : q.1 - p.1 < |q.2 - p.2| := by
        by_contra hGe
        exact h ⟨hle, le_of_not_gt hGe⟩
      have hDt : 0 ≤ q.1 - p.1 := sub_nonneg.mpr hle
      have hDiff : (q.1 - p.1) ^ 2 - (q.2 - p.2) ^ 2 ≤ 0 := by
        nlinarith [sq_abs (q.2 - p.2), abs_nonneg (q.2 - p.2)]
      rw [if_pos hle, max_eq_left hDiff, Real.sqrt_zero]
    · rw [if_neg hle]

theorem minkTau_reverse_triangle {p q r : ℝ × ℝ} (hpq : minkPrec p q) (hqr : minkPrec q r) :
    minkTau p q + minkTau q r ≤ minkTau p r := by
  simp only [minkTau_eq_prodTau]
  exact prodTau_reverse_triangle realLineDistinguishability
    ((minkPrec_iff_prodPrec p q).mp hpq) ((minkPrec_iff_prodPrec q r).mp hqr)

/-- Concrete inhabited continuum `ConnectedLorentzianTimeSpace`: 1+1D Minkowski spacetime
with coordinate time `T(t, x) = t`. -/
def minkowski2DTimeSpace : ConnectedLorentzianTimeSpace (ℝ × ℝ) where
  space := minkowski2DSpace
  timeFn p := p.1
  time_mono {p q} h := ((minkPrec_iff_prodPrec p q).mpr h).1
  connected p q := by
    let tStar : ℝ := max p.1 q.1 + |q.2 - p.2|
    let mid : ℝ × ℝ := (tStar, q.2)
    have hpm : minkowski2DSpace.prec p mid := by
      change prodPrec realLineDistinguishability p mid
      unfold prodPrec realLineDistinguishability
      dsimp only [mid, tStar]
      rw [abs_sub_comm p.2 q.2]
      linarith [le_max_left p.1 q.1]
    have hqm : minkowski2DSpace.prec q mid := by
      change prodPrec realLineDistinguishability q mid
      unfold prodPrec realLineDistinguishability
      dsimp only [mid, tStar]
      simp only [sub_self, abs_zero]
      linarith [le_max_right p.1 q.1, abs_nonneg (q.2 - p.2)]
    exact ⟨CausalZigzag.stepFwd hpm (CausalZigzag.stepBwd hqm (.nil q))⟩

/-! ## 4. Complete Timelike Lines, Busemann Core & Asymptotic Zero-Gap Proof -/

/-- A future-directed complete unit-speed timelike line `γ : ℝ → X` in `L`. -/
structure CompleteTimelikeLine {X : Type*} (L : LorentzianLengthSpace X) (γ : ℝ → X) : Prop where
  prec_iff_le : ∀ s t : ℝ, L.prec (γ s) (γ t) ↔ s ≤ t
  unit_speed : ∀ {s t : ℝ}, s ≤ t → L.tau (γ s) (γ t) = t - s

/-- Membership in the chronological/causal domain of a timelike line `γ`: points `x` lying to the
future of some `γ (-r₀)` and to the past of some `γ t₁`. -/
structure InLineDomain {X : Type*} (L : LorentzianLengthSpace X) (γ : ℝ → X) (x : X) : Prop where
  past_bound : ∃ r₀ : ℝ, L.prec (γ (-r₀)) x
  future_bound : ∃ t₁ : ℝ, L.prec x (γ t₁)

theorem CompleteTimelikeLine.inLineDomain {X : Type*} {L : LorentzianLengthSpace X} {γ : ℝ → X}
    (hγ : CompleteTimelikeLine L γ) (s : ℝ) : InLineDomain L γ (γ s) where
  past_bound := ⟨-s, (hγ.prec_iff_le (-(-s)) s).mpr (by linarith)⟩
  future_bound := ⟨s, (hγ.prec_iff_le s s).mpr le_rfl⟩

/-- Forward Busemann approximant `b⁺_t(x) := t - τ(x, γ t)`. -/
def bPlusApprox {X : Type*} (L : LorentzianLengthSpace X) (γ : ℝ → X) (x : X) (t : ℝ) : ℝ :=
  t - L.tau x (γ t)

/-- Backward Busemann approximant `b⁻_r(x) := -r + τ(γ (-r), x)` parameterized by ray radius `r`. -/
def bMinusApprox {X : Type*} (L : LorentzianLengthSpace X) (γ : ℝ → X) (x : X) (r : ℝ) : ℝ :=
  -r + L.tau (γ (-r)) x

/-- Forward Busemann approximant set `{v | ∃ t, L.prec x (γ t) ∧ v = bPlusApprox L γ x t}`. -/
def bPlusSet {X : Type*} (L : LorentzianLengthSpace X) (γ : ℝ → X) (x : X) : Set ℝ :=
  {v : ℝ | ∃ t : ℝ, L.prec x (γ t) ∧ v = bPlusApprox L γ x t}

/-- Backward Busemann approximant set `{v | ∃ r, L.prec (γ (-r)) x ∧ v = bMinusApprox L γ x r}`. -/
def bMinusSet {X : Type*} (L : LorentzianLengthSpace X) (γ : ℝ → X) (x : X) : Set ℝ :=
  {v : ℝ | ∃ r : ℝ, L.prec (γ (-r)) x ∧ v = bMinusApprox L γ x r}

/-- Forward Busemann function `b⁺(x) = inf { t - τ(x, γ t) | x ≺ γ t }`. -/
def bPlus {X : Type*} (L : LorentzianLengthSpace X) (γ : ℝ → X) (x : X) : ℝ :=
  sInf (bPlusSet L γ x)

/-- Backward Busemann function `b⁻(x) = sup { -r + τ(γ (-r), x) | γ (-r) ≺ x }`. -/
def bMinus {X : Type*} (L : LorentzianLengthSpace X) (γ : ℝ → X) (x : X) : ℝ :=
  sSup (bMinusSet L γ x)

/-- **Forward Approximant Antitonicity (`bPlusApprox_antitone`):**
Whenever `x ≺ γ s` and `s ≤ t`, `b⁺_t(x) ≤ b⁺_s(x)` by the reverse triangle inequality along `γ`. -/
theorem bPlusApprox_antitone {X : Type*} {L : LorentzianLengthSpace X} {γ : ℝ → X}
    (hγ : CompleteTimelikeLine L γ) {x : X} {s t : ℝ}
    (hxs : L.prec x (γ s)) (hst : s ≤ t) :
    bPlusApprox L γ x t ≤ bPlusApprox L γ x s := by
  have hγst : L.prec (γ s) (γ t) := (hγ.prec_iff_le s t).mpr hst
  have htri : L.tau x (γ s) + L.tau (γ s) (γ t) ≤ L.tau x (γ t) :=
    L.reverse_triangle hxs hγst
  rw [hγ.unit_speed hst] at htri
  unfold bPlusApprox
  linarith

/-- **Backward Approximant Monotonicity (`bMinusApprox_monotone`):**
Whenever `γ (-r₁) ≺ x` and `r₁ ≤ r₂`, `b⁻_{r₁}(x) ≤ b⁻_{r₂}(x)` by the reverse triangle inequality. -/
theorem bMinusApprox_monotone {X : Type*} {L : LorentzianLengthSpace X} {γ : ℝ → X}
    (hγ : CompleteTimelikeLine L γ) {x : X} {r₁ r₂ : ℝ}
    (hrx : L.prec (γ (-r₁)) x) (hr : r₁ ≤ r₂) :
    bMinusApprox L γ x r₁ ≤ bMinusApprox L γ x r₂ := by
  have hle : -r₂ ≤ -r₁ := neg_le_neg hr
  have hγ21 : L.prec (γ (-r₂)) (γ (-r₁)) := (hγ.prec_iff_le (-r₂) (-r₁)).mpr hle
  have htri : L.tau (γ (-r₂)) (γ (-r₁)) + L.tau (γ (-r₁)) x ≤ L.tau (γ (-r₂)) x :=
    L.reverse_triangle hγ21 hrx
  rw [hγ.unit_speed hle] at htri
  unfold bMinusApprox
  linarith

theorem bMinusApprox_le_bPlusApprox {X : Type*} {L : LorentzianLengthSpace X} {γ : ℝ → X}
    (hγ : CompleteTimelikeLine L γ) {x : X} {r t : ℝ}
    (hr : L.prec (γ (-r)) x) (ht : L.prec x (γ t)) :
    bMinusApprox L γ x r ≤ bPlusApprox L γ x t := by
  have hrt : L.prec (γ (-r)) (γ t) := L.prec_trans hr ht
  have hle : -r ≤ t := (hγ.prec_iff_le (-r) t).mp hrt
  have htri : L.tau (γ (-r)) x + L.tau x (γ t) ≤ L.tau (γ (-r)) (γ t) :=
    L.reverse_triangle hr ht
  rw [hγ.unit_speed hle] at htri
  unfold bMinusApprox bPlusApprox
  linarith

theorem bPlusSet_nonempty {X : Type*} {L : LorentzianLengthSpace X} {γ : ℝ → X}
    {x : X} (hx : InLineDomain L γ x) : (bPlusSet L γ x).Nonempty := by
  obtain ⟨t₁, ht₁⟩ := hx.future_bound
  exact ⟨bPlusApprox L γ x t₁, t₁, ht₁, rfl⟩

theorem bMinusSet_nonempty {X : Type*} {L : LorentzianLengthSpace X} {γ : ℝ → X}
    {x : X} (hx : InLineDomain L γ x) : (bMinusSet L γ x).Nonempty := by
  obtain ⟨r₀, hr₀⟩ := hx.past_bound
  exact ⟨bMinusApprox L γ x r₀, r₀, hr₀, rfl⟩

theorem bPlusSet_bddBelow {X : Type*} {L : LorentzianLengthSpace X} {γ : ℝ → X}
    (hγ : CompleteTimelikeLine L γ) {x : X} (hx : InLineDomain L γ x) :
    BddBelow (bPlusSet L γ x) := by
  obtain ⟨r₀, hr₀⟩ := hx.past_bound
  refine ⟨bMinusApprox L γ x r₀, ?_⟩
  rintro v ⟨t, ht, rfl⟩
  exact bMinusApprox_le_bPlusApprox hγ hr₀ ht

theorem bMinusSet_bddAbove {X : Type*} {L : LorentzianLengthSpace X} {γ : ℝ → X}
    (hγ : CompleteTimelikeLine L γ) {x : X} (hx : InLineDomain L γ x) :
    BddAbove (bMinusSet L γ x) := by
  obtain ⟨t₁, ht₁⟩ := hx.future_bound
  refine ⟨bPlusApprox L γ x t₁, ?_⟩
  rintro v ⟨r, hr, rfl⟩
  exact bMinusApprox_le_bPlusApprox hγ hr ht₁

/-- **Fundamental Busemann Ordering (`busemann_minus_le_plus`):**
For every `x` in the chronological domain of `γ`, `b⁻(x) ≤ b⁺(x)`. -/
theorem busemann_minus_le_plus {X : Type*} {L : LorentzianLengthSpace X} {γ : ℝ → X}
    (hγ : CompleteTimelikeLine L γ) {x : X} (hx : InLineDomain L γ x) :
    bMinus L γ x ≤ bPlus L γ x := by
  refine csSup_le (bMinusSet_nonempty hx) ?_
  rintro u ⟨r, hr, rfl⟩
  refine le_csInf (bPlusSet_nonempty hx) ?_
  rintro v ⟨t, ht, rfl⟩
  exact bMinusApprox_le_bPlusApprox hγ hr ht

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

/-- **Asymptotic Zero Busemann Gap in Minkowski Product (`minkowskiProd_zero_busemann_gap`):**
For any spatial `Distinguishability Slice` and vertical line `t ↦ (t, p₀)`, genuine `∀ ε > 0`
asymptotic limits force `bPlus = x.1` and `bMinus = x.1` identically everywhere on `ℝ × Slice`. -/
theorem minkowskiProd_zero_busemann_gap {Slice : Type*}
    (d : OperationalSpace.Distinguishability Slice) (p₀ : Slice) (x : ℝ × Slice) :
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

/-! ## 5. Discrete Sprinkling Convergence & Scale-Stable Continuum Dimension -/

/-- **Discrete Sprinkling Convergence to Lorentzian Limit (`discrete_sprinkling_converges_to_lorentzian_limit`):**
Whenever discrete proper-time approximations `τ_n` stay within distortion `δ_n → 0` of `τ_lim`
and satisfy the `δ_n`-approximate reverse triangle inequality, `τ_lim` is the exact limit,
obeys `0 ≤ τ_lim`, `τ_lim x x = 0`, and `limit_preserves_reverse_triangle`. -/
theorem discrete_sprinkling_converges_to_lorentzian_limit {X : Type*}
    (prec : X → X → Prop) (τ_n : ℕ → X → X → ℝ) (τ_lim : X → X → ℝ) (δ : ℕ → ℝ)
    (hDelta : Tendsto δ atTop (𝓝 0))
    (hApprox : ∀ n x y, |τ_n n x y - τ_lim x y| ≤ δ n)
    (hNonneg : ∀ n x y, 0 ≤ τ_n n x y + δ n)
    (hSelf : ∀ n x, |τ_n n x x| ≤ δ n)
    (hApproxTri : ∀ n {x y z}, prec x y → prec y z → τ_n n x y + τ_n n y z ≤ τ_n n x z + δ n) :
    (∀ x y, Tendsto (fun n => τ_n n x y) atTop (𝓝 (τ_lim x y))) ∧
      (∀ x y, 0 ≤ τ_lim x y) ∧
      (∀ x, τ_lim x x = 0) ∧
      (∀ {x y z}, prec x y → prec y z → τ_lim x y + τ_lim y z ≤ τ_lim x z) := by
  have hLim : ∀ x y, Tendsto (fun n => τ_n n x y) atTop (𝓝 (τ_lim x y)) := by
    intro x y
    have hlow : ∀ n, τ_lim x y - δ n ≤ τ_n n x y := fun n => by
      have := (abs_le.mp (hApprox n x y)).1
      linarith
    have hhigh : ∀ n, τ_n n x y ≤ τ_lim x y + δ n := fun n => by
      have := (abs_le.mp (hApprox n x y)).2
      linarith
    have htLow : Tendsto (fun n => τ_lim x y - δ n) atTop (𝓝 (τ_lim x y)) := by
      simpa using tendsto_const_nhds.sub hDelta
    have htHigh : Tendsto (fun n => τ_lim x y + δ n) atTop (𝓝 (τ_lim x y)) := by
      simpa using tendsto_const_nhds.add hDelta
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le htLow htHigh hlow hhigh
  have hLimNonneg : ∀ x y, 0 ≤ τ_lim x y := by
    intro x y
    have hle : ∀ n, 0 ≤ τ_lim x y + 2 * δ n := fun n => by
      have := (abs_le.mp (hApprox n x y)).2
      linarith [hNonneg n x y]
    have ht : Tendsto (fun n => τ_lim x y + 2 * δ n) atTop (𝓝 (τ_lim x y)) := by
      simpa using tendsto_const_nhds.add (hDelta.const_mul 2)
    exact ge_of_tendsto ht (Eventually.of_forall hle)
  have hLimSelf : ∀ x, τ_lim x x = 0 := by
    intro x
    have hle : ∀ n, |τ_lim x x| ≤ 2 * δ n := fun n => by
      have ha := abs_le.mp (hApprox n x x)
      have hs := abs_le.mp (hSelf n x)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have ht : Tendsto (fun n => 2 * δ n) atTop (𝓝 0) := by
      simpa using hDelta.const_mul 2
    have hzero : |τ_lim x x| ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds ht hle
    exact abs_nonpos_iff.mp hzero
  have hLimTri : ∀ {x y z}, prec x y → prec y z → τ_lim x y + τ_lim y z ≤ τ_lim x z := by
    intro x y z hxy hyz
    have hle : ∀ n, τ_lim x y + τ_lim y z ≤ τ_lim x z + 4 * δ n := fun n => by
      have h1 := (abs_le.mp (hApprox n x y)).1
      have h2 := (abs_le.mp (hApprox n y z)).1
      have h3 := (abs_le.mp (hApprox n x z)).2
      linarith [hApproxTri n hxy hyz]
    have ht : Tendsto (fun n => τ_lim x z + 4 * δ n) atTop (𝓝 (τ_lim x z)) := by
      simpa using tendsto_const_nhds.add (hDelta.const_mul 4)
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht hle
  exact ⟨hLim, hLimNonneg, hLimSelf, fun hxy hyz => hLimTri hxy hyz⟩

/-- Extract `limit_preserves_reverse_triangle` directly as a standalone theorem. -/
theorem limit_preserves_reverse_triangle {X : Type*}
    (prec : X → X → Prop) (τ_n : ℕ → X → X → ℝ) (τ_lim : X → X → ℝ) (δ : ℕ → ℝ)
    (hDelta : Tendsto δ atTop (𝓝 0))
    (hApprox : ∀ n x y, |τ_n n x y - τ_lim x y| ≤ δ n)
    (hNonneg : ∀ n x y, 0 ≤ τ_n n x y + δ n)
    (hSelf : ∀ n x, |τ_n n x x| ≤ δ n)
    (hApproxTri : ∀ n {x y z}, prec x y → prec y z → τ_n n x y + τ_n n y z ≤ τ_n n x z + δ n)
    {x y z : X} (hxy : prec x y) (hyz : prec y z) :
    τ_lim x y + τ_lim y z ≤ τ_lim x z :=
  (discrete_sprinkling_converges_to_lorentzian_limit prec τ_n τ_lim δ hDelta hApprox hNonneg
    hSelf hApproxTri).2.2.2 hxy hyz

/-- Package the `δ_n → 0` continuum limit as a canonical `LorentzianLengthSpace`
(with `tau x y := if prec x y then τ_lim x y else 0`, satisfying `tau_zero_of_not_prec`). -/
def limitLorentzianSpace {X : Type*}
    (prec : X → X → Prop) (hRefl : ∀ x, prec x x)
    (hTrans : ∀ {x y z}, prec x y → prec y z → prec x z)
    (τ_n : ℕ → X → X → ℝ) (τ_lim : X → X → ℝ) (δ : ℕ → ℝ)
    (hDelta : Tendsto δ atTop (𝓝 0))
    (hApprox : ∀ n x y, |τ_n n x y - τ_lim x y| ≤ δ n)
    (hNonneg : ∀ n x y, 0 ≤ τ_n n x y + δ n)
    (hSelf : ∀ n x, |τ_n n x x| ≤ δ n)
    (hApproxTri : ∀ n {x y z}, prec x y → prec y z → τ_n n x y + τ_n n y z ≤ τ_n n x z + δ n) :
    LorentzianLengthSpace X :=
  let hLim := discrete_sprinkling_converges_to_lorentzian_limit prec τ_n τ_lim δ hDelta
    hApprox hNonneg hSelf hApproxTri
  { prec := prec
    prec_refl := hRefl
    prec_trans := hTrans
    tau := fun x y => if prec x y then τ_lim x y else 0
    tau_nonneg := fun x y => by
      split_ifs
      · exact hLim.2.1 x y
      · exact le_rfl
    tau_self := fun x => by
      rw [if_pos (hRefl x)]
      exact hLim.2.2.1 x
    tau_zero_of_not_prec := fun h => if_neg h
    reverse_triangle := fun {x y z} hxy hyz => by
      have hxz : prec x z := hTrans hxy hyz
      rw [if_pos hxy, if_pos hyz, if_pos hxz]
      exact hLim.2.2.2 hxy hyz }

/-- **Scale-Stable Volume Fixes Continuum Dimension (`scale_stable_volume_fixes_continuum_dim`):**
Routes through `ScaleRenormalization.ContinuousTimeScaling.self_similar_observable_forced_power_law`:
any scale-covariant Alexandrov volume `V(λ τ) = a(λ) * V(τ)` with continuous positive scaling
factor `a` and `V 1 ≠ 0` uniquely fixes a continuum dimension `d : ℝ` such that
`V τ = V 1 * τ ^ d` for all `τ > 0`. -/
theorem scale_stable_volume_fixes_continuum_dim {V a : ℝ → ℝ}
    (hV1 : V 1 ≠ 0)
    (hCont : ContinuousOn a (Set.Ioi 0))
    (hPos : ∀ {x : ℝ}, 0 < x → 0 < a x)
    (hScale : ∀ {lam τ : ℝ}, 0 < lam → 0 < τ → V (lam * τ) = a lam * V τ) :
    ∃! d : ℝ, ∀ {τ : ℝ}, 0 < τ → V τ = V 1 * τ ^ d := by
  obtain ⟨d, hd, hdUniq⟩ :=
    ScaleRenormalization.ContinuousTimeScaling.self_similar_observable_forced_power_law
      hV1 hCont hPos hScale
  refine ⟨d, ?_, ?_⟩
  · intro τ hτ
    rw [hd hτ, mul_comm]
  · intro d' hd'
    apply hdUniq
    intro τ hτ
    rw [hd' hτ, mul_comm]

/-- Direct companion invoking `ScaleRenormalization.ContinuousTimeScaling.continuous_scaling_factor_unique_power_law`
on the scale factor `a(λ)` itself. -/
theorem scale_factor_unique_dim_exponent {a : ℝ → ℝ}
    (hCont : ContinuousOn a (Set.Ioi 0))
    (hPos : ∀ {x : ℝ}, 0 < x → 0 < a x)
    (hMul : ∀ {x y : ℝ}, 0 < x → 0 < y → a (x * y) = a x * a y) :
    ∃! d : ℝ, ∀ {lam : ℝ}, 0 < lam → a lam = lam ^ d :=
  ScaleRenormalization.ContinuousTimeScaling.continuous_scaling_factor_unique_power_law
    hCont hPos hMul

end

end LorentzianSpacetimeGravity
