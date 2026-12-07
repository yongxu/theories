import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic
import OperationalSpace.Base
import ScaleRenormalization.ContinuousTimeScaling

/-!
# Stage 2 Analytic: Lorentzian Length Spaces, Sormani–Vega Null Distance & GH Continuum Limit (`LorentzianGHAndNullDistance`)

Formalizes the Stage 2 analytic transition from discrete causal sets / sprinklings to
continuous Lorentzian length spaces and fixed continuum Hausdorff/Alexandrov dimension:

1. `LorentzianLengthSpace`: Kunzinger–Sämann Lorentzian pre-length space (`prec`, `tau ≥ 0`,
   `tau x x = 0`, reverse triangle inequality) together with an explicit inhabited 1+1D
   Minkowski continuum witness `minkowski2DSpace`.
2. Continuous Sormani–Vega null distance `realNullDist` over causal zigzags `CausalZigzag`,
   proving all metric laws (`realNullDist_self`, `realNullDist_symm`, `realNullDist_triangle`),
   `realNullDist_eq_time_diff_on_causal` along causal pairs, and an embedding into
   `OperationalSpace.Distinguishability` (`ConnectedLorentzianTimeSpace.toDistinguishability`).
3. `discrete_sprinkling_converges_to_lorentzian_limit`: if discrete proper-time approximations
   `τ_n` converge uniformly within `δ_n → 0` and obey the `δ_n`-approximate reverse triangle
   inequality, then the continuum limit `τ_lim` preserves nonnegativity, `τ_lim x x = 0`, and
   exact reverse triangle inequality (`limit_preserves_reverse_triangle`), inducing a genuine
   `LorentzianLengthSpace`.
4. `scale_stable_volume_fixes_continuum_dim`: directly invokes
   `ScaleRenormalization.ContinuousTimeScaling.self_similar_observable_forced_power_law`
   (and `continuous_scaling_factor_unique_power_law`) to prove that a continuous scale-covariant
   Alexandrov interval volume `V(λ τ) = a(λ) V(τ)` uniquely forces `V(τ) = V(1) * τ ^ d` for
   a unique continuum dimension `d : ℝ`.

Scope & Limitations (`Not proved`): proves the metric/causal passage to the limit under
uniform proper-time convergence `δ_n → 0` and scale-covariant volume laws; does not prove
that a specific random Poisson sprinkling almost surely achieves `δ_n → 0` in arbitrary
curved Lorentzian manifolds.
-/

namespace LorentzianContinuumEmergence

open Filter Topology Real Classical

noncomputable section

/-! ## 1. Lorentzian Length Space & 1+1D Minkowski Continuum Witness -/

set_option genSizeOfSpec false in
/-- Kunzinger–Sämann Lorentzian pre-length space over carrier `X` with causal preorder `prec`
and time separation `tau : X → X → ℝ` obeying nonnegativity, zero diagonal, and reverse
triangle inequality along causal triples. -/
structure LorentzianLengthSpace (X : Type*) where
  prec : X → X → Prop
  prec_refl : ∀ x, prec x x
  prec_trans : ∀ {x y z}, prec x y → prec y z → prec x z
  tau : X → X → ℝ
  tau_nonneg : ∀ x y, 0 ≤ tau x y
  tau_self : ∀ x, tau x x = 0
  reverse_triangle : ∀ {x y z}, prec x y → prec y z → tau x y + tau y z ≤ tau x z

/-- Causal order on 1+1D Minkowski spacetime `ℝ × ℝ`. -/
def minkPrec (p q : ℝ × ℝ) : Prop :=
  p.1 ≤ q.1 ∧ |q.2 - p.2| ≤ q.1 - p.1

theorem minkPrec_refl (p : ℝ × ℝ) : minkPrec p p :=
  ⟨le_rfl, by simp⟩

theorem minkPrec_trans {p q r : ℝ × ℝ} (hpq : minkPrec p q) (hqr : minkPrec q r) :
    minkPrec p r := by
  refine ⟨hpq.1.trans hqr.1, ?_⟩
  have htri : |r.2 - p.2| ≤ |r.2 - q.2| + |q.2 - p.2| := by
    rw [show r.2 - p.2 = (r.2 - q.2) + (q.2 - p.2) by ring]
    exact abs_add_le _ _
  linarith [hpq.2, hqr.2]

/-- Proper-time separation on 1+1D Minkowski spacetime `ℝ × ℝ`. -/
def minkTau (p q : ℝ × ℝ) : ℝ :=
  if minkPrec p q then Real.sqrt ((q.1 - p.1) ^ 2 - (q.2 - p.2) ^ 2) else 0

theorem minkPrec_lightcone_nonneg {p q : ℝ × ℝ} (h : minkPrec p q) :
    0 ≤ (q.1 - p.1) - (q.2 - p.2) ∧ 0 ≤ (q.1 - p.1) + (q.2 - p.2) := by
  have hab := abs_le.mp h.2
  exact ⟨by linarith [hab.2], by linarith [hab.1]⟩

theorem minkTau_reverse_triangle {p q r : ℝ × ℝ} (hpq : minkPrec p q) (hqr : minkPrec q r) :
    minkTau p q + minkTau q r ≤ minkTau p r := by
  have hpr := minkPrec_trans hpq hqr
  simp only [minkTau, hpq, hqr, hpr, if_true]
  let a₁ : ℝ := (q.1 - p.1) - (q.2 - p.2)
  let b₁ : ℝ := (q.1 - p.1) + (q.2 - p.2)
  let a₂ : ℝ := (r.1 - q.1) - (r.2 - q.2)
  let b₂ : ℝ := (r.1 - q.1) + (r.2 - q.2)
  have ha₁ : 0 ≤ a₁ := (minkPrec_lightcone_nonneg hpq).1
  have hb₁ : 0 ≤ b₁ := (minkPrec_lightcone_nonneg hpq).2
  have ha₂ : 0 ≤ a₂ := (minkPrec_lightcone_nonneg hqr).1
  have hb₂ : 0 ≤ b₂ := (minkPrec_lightcone_nonneg hqr).2
  have h1 : (q.1 - p.1) ^ 2 - (q.2 - p.2) ^ 2 = a₁ * b₁ := by dsimp [a₁, b₁]; ring
  have h2 : (r.1 - q.1) ^ 2 - (r.2 - q.2) ^ 2 = a₂ * b₂ := by dsimp [a₂, b₂]; ring
  have h3 : (r.1 - p.1) ^ 2 - (r.2 - p.2) ^ 2 = (a₁ + a₂) * (b₁ + b₂) := by
    dsimp [a₁, b₁, a₂, b₂]; ring
  rw [h1, h2, h3]
  have ha₁b₂ : 0 ≤ a₁ * b₂ := mul_nonneg ha₁ hb₂
  have ha₂b₁ : 0 ≤ a₂ * b₁ := mul_nonneg ha₂ hb₁
  have hsq_cross : 0 ≤ (Real.sqrt (a₁ * b₂) - Real.sqrt (a₂ * b₁)) ^ 2 := sq_nonneg _
  have hcross_id : Real.sqrt (a₁ * b₁) * Real.sqrt (a₂ * b₂) =
      Real.sqrt (a₁ * b₂) * Real.sqrt (a₂ * b₁) := by
    rw [← Real.sqrt_mul (mul_nonneg ha₁ hb₁), ← Real.sqrt_mul ha₁b₂]
    congr 1
    ring
  have hsq_le : (Real.sqrt (a₁ * b₁) + Real.sqrt (a₂ * b₂)) ^ 2 ≤ (a₁ + a₂) * (b₁ + b₂) := by
    have hs1 : Real.sqrt (a₁ * b₁) ^ 2 = a₁ * b₁ := Real.sq_sqrt (mul_nonneg ha₁ hb₁)
    have hs2 : Real.sqrt (a₂ * b₂) ^ 2 = a₂ * b₂ := Real.sq_sqrt (mul_nonneg ha₂ hb₂)
    have hc1 : Real.sqrt (a₁ * b₂) ^ 2 = a₁ * b₂ := Real.sq_sqrt ha₁b₂
    have hc2 : Real.sqrt (a₂ * b₁) ^ 2 = a₂ * b₁ := Real.sq_sqrt ha₂b₁
    nlinarith
  have hsum_nn : 0 ≤ Real.sqrt (a₁ * b₁) + Real.sqrt (a₂ * b₂) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hprod_nn : 0 ≤ (a₁ + a₂) * (b₁ + b₂) := mul_nonneg (add_nonneg ha₁ ha₂) (add_nonneg hb₁ hb₂)
  calc Real.sqrt (a₁ * b₁) + Real.sqrt (a₂ * b₂)
      ≤ Real.sqrt ((Real.sqrt (a₁ * b₁) + Real.sqrt (a₂ * b₂)) ^ 2) := by
        rw [Real.sqrt_sq hsum_nn]
    _ ≤ Real.sqrt ((a₁ + a₂) * (b₁ + b₂)) := Real.sqrt_le_sqrt hsq_le

/-- Concrete continuum witness: 1+1D Minkowski spacetime as a `LorentzianLengthSpace`. -/
def minkowski2DSpace : LorentzianLengthSpace (ℝ × ℝ) where
  prec := minkPrec
  prec_refl := minkPrec_refl
  prec_trans := minkPrec_trans
  tau := minkTau
  tau_nonneg p q := by
    unfold minkTau
    split_ifs
    · exact Real.sqrt_nonneg _
    · exact le_rfl
  tau_self p := by
    simp [minkTau, minkPrec_refl p]
  reverse_triangle := minkTau_reverse_triangle

/-! ## 2. Continuous Sormani–Vega Null Distance -/

set_option genSizeOfSpec false in
/-- Piecewise-causal zigzag path between `x` and `y` in a `LorentzianLengthSpace`. -/
inductive CausalZigzag {X : Type*} (L : LorentzianLengthSpace X) : X → X → Type _
  | refl (x : X) : CausalZigzag L x x
  | stepFwd {x y z : X} (h : L.prec x y) (rest : CausalZigzag L y z) : CausalZigzag L x z
  | stepBwd {x y z : X} (h : L.prec y x) (rest : CausalZigzag L y z) : CausalZigzag L x z

/-- Concatenation of two causal zigzags. -/
def CausalZigzag.concat {X : Type*} {L : LorentzianLengthSpace X} {x y z : X} :
    CausalZigzag L x y → CausalZigzag L y z → CausalZigzag L x z
  | .refl _, γ₂ => γ₂
  | .stepFwd h rest, γ₂ => .stepFwd h (rest.concat γ₂)
  | .stepBwd h rest, γ₂ => .stepBwd h (rest.concat γ₂)

/-- Reversal of a causal zigzag. -/
def CausalZigzag.rev {X : Type*} {L : LorentzianLengthSpace X} {x y : X} :
    CausalZigzag L x y → CausalZigzag L y x
  | .refl z => .refl z
  | .stepFwd h rest => rest.rev.concat (.stepBwd h (.refl _))
  | .stepBwd h rest => rest.rev.concat (.stepFwd h (.refl _))

/-- Sormani–Vega null length of a causal zigzag relative to a time function `T : X → ℝ`. -/
def zigzagLength {X : Type*} {L : LorentzianLengthSpace X} (T : X → ℝ) :
    {x y : X} → CausalZigzag L x y → ℝ
  | _, _, .refl _ => 0
  | x, _, .stepFwd (y := y) _ rest => |T y - T x| + zigzagLength T rest
  | x, _, .stepBwd (y := y) _ rest => |T y - T x| + zigzagLength T rest

theorem zigzagLength_nonneg {X : Type*} {L : LorentzianLengthSpace X} (T : X → ℝ) :
    ∀ {x y : X} (γ : CausalZigzag L x y), 0 ≤ zigzagLength T γ
  | _, _, .refl _ => le_rfl
  | _, _, .stepFwd _ rest => add_nonneg (abs_nonneg _) (zigzagLength_nonneg T rest)
  | _, _, .stepBwd _ rest => add_nonneg (abs_nonneg _) (zigzagLength_nonneg T rest)

theorem zigzagLength_concat {X : Type*} {L : LorentzianLengthSpace X} (T : X → ℝ) :
    ∀ {x y z : X} (γ₁ : CausalZigzag L x y) (γ₂ : CausalZigzag L y z),
      zigzagLength T (γ₁.concat γ₂) = zigzagLength T γ₁ + zigzagLength T γ₂
  | _, _, _, .refl _, γ₂ => by simp [CausalZigzag.concat, zigzagLength]
  | _, _, _, .stepFwd h rest, γ₂ => by
    simp only [CausalZigzag.concat, zigzagLength, zigzagLength_concat T rest γ₂]
    ring
  | _, _, _, .stepBwd h rest, γ₂ => by
    simp only [CausalZigzag.concat, zigzagLength, zigzagLength_concat T rest γ₂]
    ring

theorem zigzagLength_rev {X : Type*} {L : LorentzianLengthSpace X} (T : X → ℝ) :
    ∀ {x y : X} (γ : CausalZigzag L x y), zigzagLength T γ.rev = zigzagLength T γ
  | _, _, .refl _ => rfl
  | _, _, .stepFwd h rest => by
    simp only [CausalZigzag.rev, zigzagLength_concat, zigzagLength_rev T rest, zigzagLength,
      abs_sub_comm]
    ring
  | _, _, .stepBwd h rest => by
    simp only [CausalZigzag.rev, zigzagLength_concat, zigzagLength_rev T rest, zigzagLength,
      abs_sub_comm]
    ring

theorem abs_diff_le_zigzagLength {X : Type*} {L : LorentzianLengthSpace X} (T : X → ℝ) :
    ∀ {x y : X} (γ : CausalZigzag L x y), |T y - T x| ≤ zigzagLength T γ
  | x, _, .refl _ => by simp [zigzagLength]
  | x, z, .stepFwd (y := y) _ rest => by
    have ih := abs_diff_le_zigzagLength T rest
    have htri : |T z - T x| ≤ |T z - T y| + |T y - T x| := by
      rw [show T z - T x = (T z - T y) + (T y - T x) by ring]
      exact abs_add_le _ _
    simp only [zigzagLength]
    linarith
  | x, z, .stepBwd (y := y) _ rest => by
    have ih := abs_diff_le_zigzagLength T rest
    have htri : |T z - T x| ≤ |T z - T y| + |T y - T x| := by
      rw [show T z - T x = (T z - T y) + (T y - T x) by ring]
      exact abs_add_le _ _
    simp only [zigzagLength]
    linarith

/-- Set of null lengths of all causal zigzags from `x` to `y`. -/
def nullLengthSet {X : Type*} (L : LorentzianLengthSpace X) (T : X → ℝ) (x y : X) : Set ℝ :=
  { r : ℝ | ∃ γ : CausalZigzag L x y, r = zigzagLength T γ }

theorem nullLengthSet_bddBelow {X : Type*} (L : LorentzianLengthSpace X) (T : X → ℝ) (x y : X) :
    BddBelow (nullLengthSet L T x y) := by
  refine ⟨0, ?_⟩
  rintro r ⟨γ, rfl⟩
  exact zigzagLength_nonneg T γ

/-- Continuous Sormani–Vega null distance `d_T(x, y)` induced by a time function `T : X → ℝ`. -/
def realNullDist {X : Type*} (L : LorentzianLengthSpace X) (T : X → ℝ) (x y : X) : ℝ :=
  sInf (nullLengthSet L T x y)

theorem realNullDist_nonneg {X : Type*} (L : LorentzianLengthSpace X) (T : X → ℝ) (x y : X) :
    0 ≤ realNullDist L T x y := by
  unfold realNullDist
  by_cases hne : (nullLengthSet L T x y).Nonempty
  · exact le_csInf hne fun r ⟨γ, hr⟩ => hr ▸ zigzagLength_nonneg T γ
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

theorem realNullDist_self {X : Type*} (L : LorentzianLengthSpace X) (T : X → ℝ) (x : X) :
    realNullDist L T x x = 0 := by
  apply le_antisymm _ (realNullDist_nonneg L T x x)
  exact csInf_le (nullLengthSet_bddBelow L T x x) ⟨CausalZigzag.refl x, rfl⟩

theorem realNullDist_symm {X : Type*} (L : LorentzianLengthSpace X) (T : X → ℝ) (x y : X) :
    realNullDist L T x y = realNullDist L T y x := by
  unfold realNullDist
  congr 1
  ext r
  constructor <;> rintro ⟨γ, rfl⟩
  · exact ⟨γ.rev, (zigzagLength_rev T γ).symm⟩
  · exact ⟨γ.rev, (zigzagLength_rev T γ).symm⟩

theorem realNullDist_triangle {X : Type*} (L : LorentzianLengthSpace X) (T : X → ℝ)
    {x y z : X} (hxy : Nonempty (CausalZigzag L x y)) (hyz : Nonempty (CausalZigzag L y z)) :
    realNullDist L T x z ≤ realNullDist L T x y + realNullDist L T y z := by
  have hne_xy : (nullLengthSet L T x y).Nonempty := by
    obtain ⟨γ⟩ := hxy
    exact ⟨zigzagLength T γ, γ, rfl⟩
  have hne_yz : (nullLengthSet L T y z).Nonempty := by
    obtain ⟨γ⟩ := hyz
    exact ⟨zigzagLength T γ, γ, rfl⟩
  have hstep : ∀ r₁ ∈ nullLengthSet L T x y, ∀ r₂ ∈ nullLengthSet L T y z,
      realNullDist L T x z ≤ r₁ + r₂ := by
    rintro _ ⟨γ₁, rfl⟩ _ ⟨γ₂, rfl⟩
    exact csInf_le (nullLengthSet_bddBelow L T x z)
      ⟨γ₁.concat γ₂, (zigzagLength_concat T γ₁ γ₂).symm⟩
  have hright : ∀ r₁ ∈ nullLengthSet L T x y,
      realNullDist L T x z - realNullDist L T y z ≤ r₁ := by
    intro r₁ hr₁
    have hle : realNullDist L T x z - r₁ ≤ realNullDist L T y z :=
      le_csInf hne_yz fun r₂ hr₂ => by linarith [hstep r₁ hr₁ r₂ hr₂]
    linarith
  have hleft : realNullDist L T x z - realNullDist L T y z ≤ realNullDist L T x y :=
    le_csInf hne_xy hright
  linarith

/-- On any causal pair `L.prec x y`, the Sormani–Vega null distance for a causal-monotone
time function `T` equals `T y - T x` exactly. -/
theorem realNullDist_eq_time_diff_on_causal {X : Type*} (L : LorentzianLengthSpace X)
    (T : X → ℝ) (hT : ∀ {a b}, L.prec a b → T a ≤ T b)
    {x y : X} (hxy : L.prec x y) :
    realNullDist L T x y = T y - T x := by
  apply le_antisymm
  · have hmem : T y - T x ∈ nullLengthSet L T x y := by
      refine ⟨CausalZigzag.stepFwd hxy (CausalZigzag.refl y), ?_⟩
      simp [zigzagLength, abs_of_nonneg (sub_nonneg.mpr (hT hxy))]
    exact csInf_le (nullLengthSet_bddBelow L T x y) hmem
  · have hne : (nullLengthSet L T x y).Nonempty :=
      ⟨_, CausalZigzag.stepFwd hxy (CausalZigzag.refl y), rfl⟩
    refine le_csInf hne ?_
    rintro r ⟨γ, rfl⟩
    exact (le_abs_self _).trans (abs_diff_le_zigzagLength T γ)

set_option genSizeOfSpec false in
/-- A zigzag-connected Lorentzian length space equipped with a causal-monotone time function,
inducing a genuine `OperationalSpace.Distinguishability` pseudometric via `realNullDist`. -/
structure ConnectedLorentzianTimeSpace (X : Type*) where
  space : LorentzianLengthSpace X
  timeFn : X → ℝ
  time_mono : ∀ {x y}, space.prec x y → timeFn x ≤ timeFn y
  connected : ∀ x y, Nonempty (CausalZigzag space x y)

/-- Embed any `ConnectedLorentzianTimeSpace` into `OperationalSpace.Distinguishability`
using Sormani–Vega null distance `realNullDist`. -/
def ConnectedLorentzianTimeSpace.toDistinguishability {X : Type*}
    (C : ConnectedLorentzianTimeSpace X) : OperationalSpace.Distinguishability X where
  dist := realNullDist C.space C.timeFn
  dist_nonneg := realNullDist_nonneg C.space C.timeFn
  dist_self := realNullDist_self C.space C.timeFn
  dist_symm := realNullDist_symm C.space C.timeFn
  dist_triangle x y z :=
    realNullDist_triangle C.space C.timeFn (C.connected x y) (C.connected y z)

/-- Concrete inhabited continuum `ConnectedLorentzianTimeSpace`: 1+1D Minkowski spacetime
with coordinate time `T(t, x) = t`. -/
def minkowski2DTimeSpace : ConnectedLorentzianTimeSpace (ℝ × ℝ) where
  space := minkowski2DSpace
  timeFn p := p.1
  time_mono h := h.1
  connected p q := by
    let tStar : ℝ := max p.1 q.1 + |q.2 - p.2|
    let mid : ℝ × ℝ := (tStar, q.2)
    have hpm : minkPrec p mid := by
      refine ⟨?_, ?_⟩
      · dsimp [mid, tStar]
        linarith [le_max_left p.1 q.1, abs_nonneg (q.2 - p.2)]
      · dsimp [mid, tStar]
        linarith [le_max_left p.1 q.1]
    have hqm : minkPrec q mid := by
      refine ⟨?_, ?_⟩
      · dsimp [mid, tStar]
        linarith [le_max_right p.1 q.1, abs_nonneg (q.2 - p.2)]
      · dsimp [mid, tStar]
        simp only [sub_self, abs_zero]
        linarith [le_max_right p.1 q.1, abs_nonneg (q.2 - p.2)]
    exact ⟨CausalZigzag.stepFwd hpm (CausalZigzag.stepBwd hqm (CausalZigzag.refl q))⟩

/-! ## 3. Discrete Sprinkling Convergence & Continuum Dimension Selection -/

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

/-- Extract `limit_preserves_reverse_triangle` directly as a standalone theorem and
constructive `LorentzianLengthSpace` constructor. -/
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

/-- Package the `δ_n → 0` continuum limit as a full `LorentzianLengthSpace`. -/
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
    tau := τ_lim
    tau_nonneg := hLim.2.1
    tau_self := hLim.2.2.1
    reverse_triangle := fun hxy hyz => hLim.2.2.2 hxy hyz }

/-- **Scale-Stable Volume Fixes Continuum Dimension (`scale_stable_volume_fixes_continuum_dim`):**
Routes through `ScaleRenormalization.ContinuousTimeScaling.self_similar_observable_forced_power_law`
(backed by `continuous_scaling_factor_unique_power_law`): any scale-covariant Alexandrov volume
`V(λ τ) = a(λ) * V(τ)` with continuous positive scaling factor `a` and `V 1 ≠ 0` uniquely
fixes a power-law continuum dimension `d : ℝ` such that `V τ = V 1 * τ ^ d` for all `τ > 0`. -/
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

end LorentzianContinuumEmergence
