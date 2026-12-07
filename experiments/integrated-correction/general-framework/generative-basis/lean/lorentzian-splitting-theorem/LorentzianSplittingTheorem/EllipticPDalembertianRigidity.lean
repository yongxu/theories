import LorentzianSplittingTheorem.BusemannAndCoRayFoliation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-!
# Elliptic `p`-d'Alembertian Rigidity & Negative-Ricci Countermodel (`LorentzianSplittingTheorem.EllipticPDalembertianRigidity`)

Formalizes the 2024 ellipticity breakthrough (Braun–McCann / Beran et al.) and sharp countermodel:
1. `lorentzPHamiltonian p t x := -(1 / p) * (t^2 - x^2) ^ (p / 2)` on the timelike cone
   `t^2 - x^2 > 0`.
2. `p_hamiltonian_second_deriv`: exact second directional derivative via Mathlib `HasDerivAt`:
   `d²/ds² H_p(t + s * v_t, x + s * v_x)|_{s=0} = (t^2 - x^2)^(p/2 - 2) * ((1 - p) * (t * v_t - x * v_x)^2 + (t * v_x - x * v_t)^2)`.
3. `lorentzian_p_hamiltonian_strictly_convex`: for all `0 < p < 1`, `t^2 - x^2 > 0`, and
   `(v_t, v_x) ≠ (0, 0)`, the Hessian quadratic form is strictly positive (`> 0`).
4. `classical_p2_wave_hamiltonian_indefinite`: at `p = 2` and `(t, x) = (1, 0)`, the classical
   d'Alembertian Hamiltonian is hyperbolic indefinite (`-1 < 0` in `(1, 0)` vs `+1 > 0` in `(0, 1)`).
5. `elliptic_strong_min_forces_zero_busemann_gap`: on a finite connected elliptic-weighted slice,
   any non-negative `p`-superharmonic gap `g ≥ 0` vanishing at `x₀` is forced identically `0`.
6. `desitter2d_negative_timelike_ricci_strict_gap`: full 2D flat-sliced de Sitter causal space
   (`R_tt = -1 < 0`), proving via `Filter.Tendsto` that along `γ(t) = (t, 0)` using
   `cosh τ((0, x₀), (t, 0)) = cosh t - (1/2) * exp t * x₀^2`, any `0 < |x₀| < 1` satisfies
   `bPlus(0, x₀) = -Real.log (1 - x₀^2) > 0` and `bMinus(0, x₀) = 0`, so the Busemann gap is
   strictly positive (`-Real.log (1 - x₀^2) > 0`).
-/

namespace LorentzianSplittingTheorem

open Filter Topology Real Classical
open scoped BigOperators

noncomputable section

/-! ## Section 1: Elliptic `p`-Hamiltonian (`0 < p < 1`) vs. Hyperbolic `p = 2` Wave Operator -/

/-- Dual `p`-Lorentzian Hamiltonian `H_p(t, x) = -(1 / p) (t² - x²)^{p / 2}` on the forward
timelike cone `t² - x² > 0`. -/
def lorentzPHamiltonian (p t x : ℝ) : ℝ :=
  -(1 / p) * (t ^ 2 - x ^ 2) ^ (p / 2)

/-- Exact directional first derivative of `s ↦ H_p(t + s v_t, x + s v_x)` whenever
`(t + s v_t)² - (x + s v_x)² > 0` and `p ≠ 0`. -/
theorem p_hamiltonian_first_deriv {p t x v_t v_x s : ℝ} (hp : p ≠ 0)
    (hCone : 0 < (t + s * v_t) ^ 2 - (x + s * v_x) ^ 2) :
    HasDerivAt (fun u => lorentzPHamiltonian p (t + u * v_t) (x + u * v_x))
      (-(((t + s * v_t) ^ 2 - (x + s * v_x) ^ 2) ^ (p / 2 - 1) *
        ((t + s * v_t) * v_t - (x + s * v_x) * v_x))) s := by
  let qt : ℝ → ℝ := fun u => t + u * v_t
  let qx : ℝ → ℝ := fun u => x + u * v_x
  let Q : ℝ → ℝ := fun u => qt u ^ 2 - qx u ^ 2
  have hqt : HasDerivAt qt v_t s := by
    simpa [qt] using ((hasDerivAt_id s).mul_const v_t).const_add t
  have hqx : HasDerivAt qx v_x s := by
    simpa [qx] using ((hasDerivAt_id s).mul_const v_x).const_add x
  have hQ : HasDerivAt Q (2 * (qt s * v_t - qx s * v_x)) s := by
    have h1 : HasDerivAt (fun u => qt u ^ 2) (2 * qt s ^ (2 - 1) * v_t) s := hqt.pow 2
    have h2 : HasDerivAt (fun u => qx u ^ 2) (2 * qx s ^ (2 - 1) * v_x) s := hqx.pow 2
    have hSub := h1.sub h2
    have hEq : 2 * qt s ^ (2 - 1) * v_t - 2 * qx s ^ (2 - 1) * v_x =
        2 * (qt s * v_t - qx s * v_x) := by
      simp [pow_one]
      ring
    simpa only [Q, hEq] using hSub
  have hPow : HasDerivAt (fun u => Q u ^ (p / 2))
      ((p / 2) * Q s ^ (p / 2 - 1) * (2 * (qt s * v_t - qx s * v_x))) s := by
    change HasDerivAt ((fun y : ℝ => y ^ (p / 2)) ∘ Q) _ s
    exact (Real.hasDerivAt_rpow_const (Or.inl hCone.ne')).comp s hQ
  have hScaled := hPow.const_mul (-(1 / p))
  have hVal : -(1 / p) * ((p / 2) * Q s ^ (p / 2 - 1) * (2 * (qt s * v_t - qx s * v_x))) =
      -(Q s ^ (p / 2 - 1) * (qt s * v_t - qx s * v_x)) := by
    field_simp [hp]
  simpa only [lorentzPHamiltonian, Q, qt, qx, hVal] using hScaled

/-- **Exact Second Directional Derivative (`p_hamiltonian_second_deriv`):**
On `t² - x² > 0` with `p ≠ 0`, `d²/ds² H_p(t + s v_t, x + s v_x)|_{s=0}` equals
`(t² - x²)^{p/2 - 2} * ((1 - p) (t v_t - x v_x)² + (t v_x - x v_t)²)`. -/
theorem p_hamiltonian_second_deriv {p t x v_t v_x : ℝ} (hp : p ≠ 0)
    (hCone : 0 < t ^ 2 - x ^ 2) :
    HasDerivAt (deriv (fun s => lorentzPHamiltonian p (t + s * v_t) (x + s * v_x)))
      ((t ^ 2 - x ^ 2) ^ (p / 2 - 2) *
        ((1 - p) * (t * v_t - x * v_x) ^ 2 + (t * v_x - x * v_t) ^ 2)) 0 := by
  let qt : ℝ → ℝ := fun u => t + u * v_t
  let qx : ℝ → ℝ := fun u => x + u * v_x
  let Q : ℝ → ℝ := fun u => qt u ^ 2 - qx u ^ 2
  let φ : ℝ → ℝ := fun u => lorentzPHamiltonian p (qt u) (qx u)
  let φ₁ : ℝ → ℝ := fun u => -(Q u ^ (p / 2 - 1) * (qt u * v_t - qx u * v_x))
  have hQcont : Continuous Q :=
    ((continuous_const.add (continuous_id.mul continuous_const)).pow 2).sub
      ((continuous_const.add (continuous_id.mul continuous_const)).pow 2)
  have hOpen : IsOpen {u : ℝ | 0 < Q u} := isOpen_lt continuous_const hQcont
  have h0Mem : (0 : ℝ) ∈ {u : ℝ | 0 < Q u} := by simpa [Q, qt, qx] using hCone
  have hEqOn : Set.EqOn (deriv φ) φ₁ {u : ℝ | 0 < Q u} := by
    intro u hu
    exact (p_hamiltonian_first_deriv hp hu).deriv
  have hqt0 : HasDerivAt qt v_t 0 := by
    simpa [qt] using ((hasDerivAt_id 0).mul_const v_t).const_add t
  have hqx0 : HasDerivAt qx v_x 0 := by
    simpa [qx] using ((hasDerivAt_id 0).mul_const v_x).const_add x
  have hQ0 : HasDerivAt Q (2 * (t * v_t - x * v_x)) 0 := by
    have h1 : HasDerivAt (fun u => qt u ^ 2) (2 * qt 0 ^ (2 - 1) * v_t) 0 := hqt0.pow 2
    have h2 : HasDerivAt (fun u => qx u ^ 2) (2 * qx 0 ^ (2 - 1) * v_x) 0 := hqx0.pow 2
    have hSub := h1.sub h2
    have hEq : 2 * qt 0 ^ (2 - 1) * v_t - 2 * qx 0 ^ (2 - 1) * v_x =
        2 * (t * v_t - x * v_x) := by
      simp [qt, qx, pow_one]
      ring
    simpa only [Q, hEq] using hSub
  have hPow1 : HasDerivAt (fun u => Q u ^ (p / 2 - 1))
      ((p / 2 - 1) * (t ^ 2 - x ^ 2) ^ ((p / 2 - 1) - 1) * (2 * (t * v_t - x * v_x))) 0 := by
    have h0Eq : Q 0 = t ^ 2 - x ^ 2 := by simp [Q, qt, qx]
    change HasDerivAt ((fun y : ℝ => y ^ (p / 2 - 1)) ∘ Q) _ 0
    rw [← h0Eq]
    exact (Real.hasDerivAt_rpow_const (Or.inl (by rw [h0Eq]; exact hCone.ne'))).comp 0 hQ0
  have hLin0 : HasDerivAt (fun u => qt u * v_t - qx u * v_x) (v_t ^ 2 - v_x ^ 2) 0 := by
    have h1 := hqt0.mul_const v_t
    have h2 := hqx0.mul_const v_x
    have hSub := h1.sub h2
    have hEq : v_t * v_t - v_x * v_x = v_t ^ 2 - v_x ^ 2 := by ring
    simpa only [hEq] using hSub
  have hProd := (hPow1.mul hLin0).neg
  have hSplitPow : (t ^ 2 - x ^ 2) ^ (p / 2 - 1) =
      (t ^ 2 - x ^ 2) ^ (p / 2 - 2) * (t ^ 2 - x ^ 2) := by
    have hExp : p / 2 - 1 = (p / 2 - 2) + 1 := by ring
    rw [hExp, Real.rpow_add_one hCone.ne']
  have hExp2 : (p / 2 - 1) - 1 = p / 2 - 2 := by ring
  have hVal :
      -(((p / 2 - 1) * (t ^ 2 - x ^ 2) ^ ((p / 2 - 1) - 1) * (2 * (t * v_t - x * v_x))) *
          (qt 0 * v_t - qx 0 * v_x) +
        Q 0 ^ (p / 2 - 1) * (v_t ^ 2 - v_x ^ 2)) =
      (t ^ 2 - x ^ 2) ^ (p / 2 - 2) *
        ((1 - p) * (t * v_t - x * v_x) ^ 2 + (t * v_x - x * v_t) ^ 2) := by
    have hqtZero : qt 0 = t := by simp [qt]
    have hqxZero : qx 0 = x := by simp [qx]
    have hQZero : Q 0 = t ^ 2 - x ^ 2 := by simp [Q, qt, qx]
    rw [hqtZero, hqxZero, hQZero, hExp2, hSplitPow]
    ring
  have hφ₁ : HasDerivAt φ₁ ((t ^ 2 - x ^ 2) ^ (p / 2 - 2) *
      ((1 - p) * (t * v_t - x * v_x) ^ 2 + (t * v_x - x * v_t) ^ 2)) 0 := by
    simpa only [φ₁, hVal] using hProd
  exact hφ₁.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hOpen.mem_nhds h0Mem) hEqOn)

/-- **2024 Ellipticity Breakthrough (`lorentzian_p_hamiltonian_strictly_convex`):**
For every `0 < p < 1`, inside the timelike cone `t² - x² > 0` and for every nonzero tangent
direction `(v_t, v_x) ≠ (0, 0)`, the directional second derivative of `H_p` at `s = 0` is
strictly positive (`> 0`). -/
theorem lorentzian_p_hamiltonian_strictly_convex {p t x v_t v_x : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hCone : 0 < t ^ 2 - x ^ 2) (hv : (v_t, v_x) ≠ (0, 0)) :
    0 < deriv (deriv (fun s => lorentzPHamiltonian p (t + s * v_t) (x + s * v_x))) 0 := by
  have hDeriv := p_hamiltonian_second_deriv (v_t := v_t) (v_x := v_x) hp0.ne' hCone
  rw [hDeriv.deriv]
  have hPowPos : 0 < (t ^ 2 - x ^ 2) ^ (p / 2 - 2) := Real.rpow_pos_of_pos hCone _
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hQuadPos : 0 < (1 - p) * (t * v_t - x * v_x) ^ 2 + (t * v_x - x * v_t) ^ 2 := by
    have hNonneg : 0 ≤ (1 - p) * (t * v_t - x * v_x) ^ 2 + (t * v_x - x * v_t) ^ 2 := by positivity
    refine lt_of_le_of_ne hNonneg ?_
    intro hZero
    have hTerm1 : (1 - p) * (t * v_t - x * v_x) ^ 2 = 0 := by
      nlinarith [sq_nonneg (t * v_x - x * v_t)]
    have hTerm2 : (t * v_x - x * v_t) ^ 2 = 0 := by
      nlinarith [sq_nonneg (t * v_t - x * v_x), h1p]
    have hLin1 : t * v_t - x * v_x = 0 := by
      have hSq : (t * v_t - x * v_x) ^ 2 = 0 := (mul_eq_zero.mp hTerm1).resolve_left h1p.ne'
      exact sq_eq_zero_iff.mp hSq
    have hLin2 : t * v_x - x * v_t = 0 := sq_eq_zero_iff.mp hTerm2
    have hDetT : (t ^ 2 - x ^ 2) * v_t = 0 := by
      calc (t ^ 2 - x ^ 2) * v_t
          = t * (t * v_t - x * v_x) + x * (t * v_x - x * v_t) := by ring
        _ = 0 := by rw [hLin1, hLin2]; ring
    have hDetX : (t ^ 2 - x ^ 2) * v_x = 0 := by
      calc (t ^ 2 - x ^ 2) * v_x
          = t * (t * v_x - x * v_t) + x * (t * v_t - x * v_x) := by ring
        _ = 0 := by rw [hLin1, hLin2]; ring
    have hvt0 : v_t = 0 := (mul_eq_zero.mp hDetT).resolve_left hCone.ne'
    have hvx0 : v_x = 0 := (mul_eq_zero.mp hDetX).resolve_left hCone.ne'
    exact hv (Prod.ext hvt0 hvx0)
  exact mul_pos hPowPos hQuadPos

/-- Named `Prop`-valued summary for `classical_p2_wave_hamiltonian_indefinite`. -/
structure WaveHamiltonianIndefinite : Prop where
  timelike_hessian_eq :
    deriv (deriv (fun s => lorentzPHamiltonian 2 (1 + s * 1) (0 + s * 0))) 0 = -1
  spacelike_hessian_eq :
    deriv (deriv (fun s => lorentzPHamiltonian 2 (1 + s * 0) (0 + s * 1))) 0 = 1
  timelike_neg :
    deriv (deriv (fun s => lorentzPHamiltonian 2 (1 + s * 1) (0 + s * 0))) 0 < 0
  spacelike_pos :
    0 < deriv (deriv (fun s => lorentzPHamiltonian 2 (1 + s * 0) (0 + s * 1))) 0

/-- **Classical `p = 2` Wave Indefiniteness (`classical_p2_wave_hamiltonian_indefinite`):**
At `p = 2` and `(t, x) = (1, 0)`, the d'Alembertian Hessian is strictly hyperbolic indefinite:
`-1 < 0` in the timelike direction `(1, 0)` vs. `+1 > 0` in the spacelike direction `(0, 1)`. -/
theorem classical_p2_wave_hamiltonian_indefinite : WaveHamiltonianIndefinite := by
  have hT := p_hamiltonian_second_deriv (p := 2) (t := 1) (x := 0) (v_t := 1) (v_x := 0)
    (by norm_num) (by norm_num)
  have hX := p_hamiltonian_second_deriv (p := 2) (t := 1) (x := 0) (v_t := 0) (v_x := 1)
    (by norm_num) (by norm_num)
  have hTVal : deriv (deriv (fun s => lorentzPHamiltonian 2 (1 + s * 1) (0 + s * 0))) 0 = -1 := by
    rw [hT.deriv]
    norm_num
  have hXVal : deriv (deriv (fun s => lorentzPHamiltonian 2 (1 + s * 0) (0 + s * 1))) 0 = 1 := by
    rw [hX.deriv]
    norm_num
  exact {
    timelike_hessian_eq := hTVal
    spacelike_hessian_eq := hXVal
    timelike_neg := by linarith
    spacelike_pos := by linarith
  }

/-! ## Section 2: Elliptic Strong Minimum Principle on Connected Slices -/

/-- Reachability along strictly positive elliptic couplings `0 < w u v`. -/
def PositiveWeightReachable {V : Type*} (w : V → V → ℝ) : V → V → Prop :=
  Relation.ReflTransGen (fun u v => 0 < w u v)

/-- **Discrete Elliptic `p`-Superharmonic Strong Minimum Principle
(`elliptic_strong_min_forces_zero_busemann_gap`):**
On a finite connected elliptic-weighted slice `(V, w)` (`w u v ≥ 0`), if `g ≥ 0` vanishes at `x₀`
and is elliptic `p`-superharmonic (`∑ v, w u v * Φ (g v - g u) ≤ 0` for a flux `Φ` with
`Φ 0 = 0` and `0 < y → 0 < Φ y`), then `g y = 0` everywhere on `V`. -/
theorem elliptic_strong_min_forces_zero_busemann_gap {V : Type*} [Fintype V]
    (w : V → V → ℝ) (hw_nonneg : ∀ u v, 0 ≤ w u v)
    (Φ : ℝ → ℝ) (hΦ_zero : Φ 0 = 0) (hΦ_pos : ∀ {y : ℝ}, 0 < y → 0 < Φ y)
    (g : V → ℝ) (hg_nonneg : ∀ u, 0 ≤ g u)
    (hSuper : ∀ u, (∑ v : V, w u v * Φ (g v - g u)) ≤ 0)
    (x₀ : V) (hx₀ : g x₀ = 0)
    (hConn : ∀ y : V, PositiveWeightReachable w x₀ y) :
    ∀ y : V, g y = 0 := by
  have hStep : ∀ {u v : V}, g u = 0 → 0 < w u v → g v = 0 := by
    intro u v hgu hwuv
    have hTermNonneg : ∀ z ∈ (Finset.univ : Finset V), 0 ≤ w u z * Φ (g z - g u) := by
      intro z _
      rw [hgu, sub_zero]
      rcases eq_or_lt_of_le (hg_nonneg z) with hz0 | hzPos
      · rw [← hz0, hΦ_zero, mul_zero]
      · exact mul_nonneg (hw_nonneg u z) (hΦ_pos hzPos).le
    have hSumNonneg : 0 ≤ ∑ z : V, w u z * Φ (g z - g u) :=
      Finset.sum_nonneg hTermNonneg
    have hSumZero : (∑ z : V, w u z * Φ (g z - g u)) = 0 :=
      le_antisymm (hSuper u) hSumNonneg
    have hTermZero : w u v * Φ (g v - g u) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hTermNonneg).mp hSumZero v (Finset.mem_univ v)
    rw [hgu, sub_zero] at hTermZero
    have hPhiZero : Φ (g v) = 0 := (mul_eq_zero.mp hTermZero).resolve_left hwuv.ne'
    rcases eq_or_lt_of_le (hg_nonneg v) with hv0 | hvPos
    · exact hv0.symm
    · exact absurd hPhiZero (hΦ_pos hvPos).ne'
  intro y
  have hReach : PositiveWeightReachable w x₀ y := hConn y
  induction hReach with
  | refl => exact hx₀
  | tail _ hEdge ih => exact hStep ih hEdge

/-! ## Section 3: Sharp Negative-Timelike-Ricci Countermodel (2D Flat-Sliced de Sitter) -/

/-- Timelike Ricci component `R_tt = -1 < 0` in 2D flat-sliced de Sitter `ds² = -dt² + e^{2t} dx²`. -/
def deSitter2DRicci00 : ℝ := -1

/-- Exact de Sitter `cosh τ` kernel between `(t₁, x₁)` and `(t₂, x₂)`:
`cosh(t₂ - t₁) - (1/2) * exp(t₁ + t₂) * (x₂ - x₁)²`. -/
def deSitter2DCoshKernel (t₁ x₁ t₂ x₂ : ℝ) : ℝ :=
  Real.cosh (t₂ - t₁) - (1 / 2 : ℝ) * Real.exp (t₁ + t₂) * (x₂ - x₁) ^ 2

/-- Causal precedence in flat-sliced 2D de Sitter: `t₁ ≤ t₂` and conformal separation
`|x₂ - x₁| ≤ e^{-t₁} - e^{-t₂}`. -/
def deSitter2DPrec (p q : ℝ × ℝ) : Prop :=
  p.1 ≤ q.1 ∧ |q.2 - p.2| ≤ Real.exp (-p.1) - Real.exp (-q.1)

/-- Lorentzian time separation `τ((t₁, x₁), (t₂, x₂))` in flat-sliced 2D de Sitter. -/
def deSitter2DTau (p q : ℝ × ℝ) : ℝ :=
  if deSitter2DPrec p q then Real.arcosh (deSitter2DCoshKernel p.1 p.2 q.1 q.2) else 0

/-- Hyperboloid embedding `Φ : ℝ × ℝ → ℝ^{1,2}` realizing flat-sliced 2D de Sitter as the
unit hyperboloid `-Y₀² + Y₁² + Y₂² = 1`. -/
def deSitterHyperboloid (t x : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sinh t + (1 / 2 : ℝ) * Real.exp t * x ^ 2,
   Real.cosh t - (1 / 2 : ℝ) * Real.exp t * x ^ 2,
   Real.exp t * x)

/-- `ℝ^{1,2}` Minkowski bilinear form `-a₀ b₀ + a₁ b₁ + a₂ b₂`. -/
def mink3 (a b : ℝ × ℝ × ℝ) : ℝ :=
  -a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

theorem mink3_deSitterHyperboloid (t₁ x₁ t₂ x₂ : ℝ) :
    mink3 (deSitterHyperboloid t₁ x₁) (deSitterHyperboloid t₂ x₂) =
      deSitter2DCoshKernel t₁ x₁ t₂ x₂ := by
  unfold mink3 deSitterHyperboloid deSitter2DCoshKernel
  rw [Real.sinh_eq, Real.cosh_eq, Real.sinh_eq, Real.cosh_eq, Real.cosh_eq]
  have hu₁ : (0 : ℝ) < Real.exp t₁ := Real.exp_pos t₁
  have hu₂ : (0 : ℝ) < Real.exp t₂ := Real.exp_pos t₂
  rw [Real.exp_neg, Real.exp_neg, Real.exp_sub, Real.exp_neg, Real.exp_sub, Real.exp_add]
  field_simp [hu₁.ne', hu₂.ne']
  ring

theorem one_le_deSitter2DCoshKernel {p q : ℝ × ℝ} (hpq : deSitter2DPrec p q) :
    1 ≤ deSitter2DCoshKernel p.1 p.2 q.1 q.2 := by
  rcases hpq with ⟨ht, hx⟩
  have hDiffNonneg : 0 ≤ Real.exp (-p.1) - Real.exp (-q.1) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg ht))
  have hSqLe : (q.2 - p.2) ^ 2 ≤ (Real.exp (-p.1) - Real.exp (-q.1)) ^ 2 := by
    nlinarith [sq_abs (q.2 - p.2), abs_nonneg (q.2 - p.2)]
  have hId : deSitter2DCoshKernel p.1 p.2 q.1 q.2 - 1 =
      (1 / 2 : ℝ) * Real.exp (p.1 + q.1) *
        ((Real.exp (-p.1) - Real.exp (-q.1)) ^ 2 - (q.2 - p.2) ^ 2) := by
    unfold deSitter2DCoshKernel
    rw [Real.cosh_eq]
    have hu₁ : (0 : ℝ) < Real.exp p.1 := Real.exp_pos p.1
    have hu₂ : (0 : ℝ) < Real.exp q.1 := Real.exp_pos q.1
    rw [Real.exp_neg (q.1 - p.1), Real.exp_sub, Real.exp_neg p.1, Real.exp_neg q.1, Real.exp_add]
    field_simp [hu₁.ne', hu₂.ne']
    ring
  have hRhsNonneg : 0 ≤ (1 / 2 : ℝ) * Real.exp (p.1 + q.1) *
      ((Real.exp (-p.1) - Real.exp (-q.1)) ^ 2 - (q.2 - p.2) ^ 2) := by
    have hExpPos : 0 < Real.exp (p.1 + q.1) := Real.exp_pos _
    nlinarith
  linarith

theorem deSitter2DCoshKernel_shift (t₁ x₁ t₂ x₂ t₀ x₀ : ℝ) :
    deSitter2DCoshKernel (t₁ - t₀) (Real.exp t₀ * (x₁ - x₀))
        (t₂ - t₀) (Real.exp t₀ * (x₂ - x₀)) =
      deSitter2DCoshKernel t₁ x₁ t₂ x₂ := by
  unfold deSitter2DCoshKernel
  have hSub : (t₂ - t₀) - (t₁ - t₀) = t₂ - t₁ := by ring
  have hExp : Real.exp ((t₁ - t₀) + (t₂ - t₀)) * (Real.exp t₀ * (x₂ - x₀) - Real.exp t₀ * (x₁ - x₀)) ^ 2 =
      Real.exp (t₁ + t₂) * (x₂ - x₁) ^ 2 := by
    have hu : (0 : ℝ) < Real.exp t₀ := Real.exp_pos t₀
    have hSplit : Real.exp ((t₁ - t₀) + (t₂ - t₀)) = Real.exp (t₁ + t₂) * (Real.exp t₀)⁻¹ * (Real.exp t₀)⁻¹ := by
      rw [show (t₁ - t₀) + (t₂ - t₀) = (t₁ + t₂) + (-t₀) + (-t₀) by ring, Real.exp_add, Real.exp_add,
        Real.exp_neg]
    rw [hSplit]
    field_simp [hu.ne']
    ring
  rw [hSub, mul_assoc, hExp, ← mul_assoc]

theorem deSitter2DTau_reverse_triangle {p q r : ℝ × ℝ}
    (hpq : deSitter2DPrec p q) (hqr : deSitter2DPrec q r) :
    deSitter2DTau p q + deSitter2DTau q r ≤ deSitter2DTau p r := by
  have hpr : deSitter2DPrec p r := by
    refine ⟨hpq.1.trans hqr.1, ?_⟩
    have h1 : |r.2 - p.2| ≤ |r.2 - q.2| + |q.2 - p.2| := by
      simpa only [sub_add_sub_cancel] using abs_sub_le r.2 q.2 p.2
    linarith [hpq.2, hqr.2]
  simp only [deSitter2DTau, hpq, hqr, hpr, if_true]
  let s₁ := p.1 - q.1
  let y₁ := Real.exp q.1 * (p.2 - q.2)
  let s₃ := r.1 - q.1
  let y₃ := Real.exp q.1 * (r.2 - q.2)
  let A := deSitterHyperboloid s₁ y₁
  let C := deSitterHyperboloid s₃ y₃
  let c₁ := deSitter2DCoshKernel p.1 p.2 q.1 q.2
  let c₂ := deSitter2DCoshKernel q.1 q.2 r.1 r.2
  let c₃ := deSitter2DCoshKernel p.1 p.2 r.1 r.2
  have hc₁_ge : 1 ≤ c₁ := one_le_deSitter2DCoshKernel hpq
  have hc₂_ge : 1 ≤ c₂ := one_le_deSitter2DCoshKernel hqr
  have hc₃_ge : 1 ≤ c₃ := one_le_deSitter2DCoshKernel hpr
  have hc₁_eq : c₁ = A.2.1 := by
    have hSh := (deSitter2DCoshKernel_shift p.1 p.2 q.1 q.2 q.1 q.2).symm
    have hZero : (q.1 - q.1) = 0 := sub_self q.1
    have hXZero : Real.exp q.1 * (q.2 - q.2) = 0 := by simp
    have hM : mink3 A (deSitterHyperboloid 0 0) = A.2.1 := by
      unfold mink3 deSitterHyperboloid
      simp
    rw [← hM, mink3_deSitterHyperboloid]
    simpa [c₁, s₁, y₁, hZero, hXZero] using hSh
  have hc₂_eq : c₂ = C.2.1 := by
    have hSh := (deSitter2DCoshKernel_shift q.1 q.2 r.1 r.2 q.1 q.2).symm
    have hZero : (q.1 - q.1) = 0 := sub_self q.1
    have hXZero : Real.exp q.1 * (q.2 - q.2) = 0 := by simp
    have hM : mink3 (deSitterHyperboloid 0 0) C = C.2.1 := by
      unfold mink3 deSitterHyperboloid
      simp
    rw [← hM, mink3_deSitterHyperboloid]
    simpa [c₂, s₃, y₃, hZero, hXZero] using hSh
  have hc₃_eq : c₃ = mink3 A C := by
    have hSh := (deSitter2DCoshKernel_shift p.1 p.2 r.1 r.2 q.1 q.2).symm
    rw [mink3_deSitterHyperboloid]
    simpa [c₃, s₁, y₁, s₃, y₃] using hSh
  have hAA : mink3 A A = 1 := by
    rw [mink3_deSitterHyperboloid]
    unfold deSitter2DCoshKernel
    simp
  have hCC : mink3 C C = 1 := by
    rw [mink3_deSitterHyperboloid]
    unfold deSitter2DCoshKernel
    simp
  have hA_norm : A.1 ^ 2 - A.2.2 ^ 2 = c₁ ^ 2 - 1 := by
    unfold mink3 at hAA
    rw [hc₁_eq]
    linarith
  have hC_norm : C.1 ^ 2 - C.2.2 ^ 2 = c₂ ^ 2 - 1 := by
    unfold mink3 at hCC
    rw [hc₂_eq]
    linarith
  have hA1_le : A.1 ≤ 0 := by
    have hs₁ : s₁ ≤ 0 := sub_nonpos.mpr hpq.1
    have hy₁_abs : |y₁| ≤ Real.exp (-s₁) - 1 := by
      have hExpQ : 0 < Real.exp q.1 := Real.exp_pos q.1
      have hMul := mul_le_mul_of_nonneg_left hpq.2 hExpQ.le
      have hAbs : |y₁| = Real.exp q.1 * |q.2 - p.2| := by
        dsimp [y₁]
        rw [abs_mul, abs_of_pos hExpQ, abs_sub_comm]
      have hRhs : Real.exp q.1 * (Real.exp (-p.1) - Real.exp (-q.1)) = Real.exp (-s₁) - 1 := by
        rw [mul_sub, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        congr 1
        congr 1
        dsimp [s₁]
        ring
      linarith
    have hy₁_sq : y₁ ^ 2 ≤ (Real.exp (-s₁) - 1) ^ 2 := by
      have hNonneg : 0 ≤ Real.exp (-s₁) - 1 := sub_nonneg.mpr (Real.one_le_exp (neg_nonneg.mpr hs₁))
      nlinarith [sq_abs y₁, abs_nonneg y₁]
    have hu : (0 : ℝ) < Real.exp s₁ := Real.exp_pos s₁
    have hExp_le : Real.exp s₁ ≤ 1 := Real.exp_le_one_iff.mpr hs₁
    have hStep : Real.sinh s₁ + (1 / 2 : ℝ) * Real.exp s₁ * (Real.exp (-s₁) - 1) ^ 2 = Real.exp s₁ - 1 := by
      rw [Real.sinh_eq, Real.exp_neg]
      field_simp [hu.ne']
      ring
    have hLe : A.1 ≤ Real.sinh s₁ + (1 / 2 : ℝ) * Real.exp s₁ * (Real.exp (-s₁) - 1) ^ 2 := by
      dsimp [A, deSitterHyperboloid]
      nlinarith [hu]
    linarith
  have hC1_ge : 0 ≤ C.1 := by
    have hs₃ : 0 ≤ s₃ := sub_nonneg.mpr hqr.1
    have hSinh : 0 ≤ Real.sinh s₃ := Real.sinh_nonneg_iff.mpr hs₃
    have hExpPos : 0 < Real.exp s₃ := Real.exp_pos s₃
    dsimp [C, deSitterHyperboloid]
    nlinarith [sq_nonneg y₃]
  have hPerpNonneg : 0 ≤ -A.1 * C.1 + A.2.2 * C.2.2 := by
    have hA_sq : A.2.2 ^ 2 ≤ (-A.1) ^ 2 := by
      have h1 : 0 ≤ c₁ ^ 2 - 1 := by nlinarith
      nlinarith [hA_norm]
    have hC_sq : C.2.2 ^ 2 ≤ C.1 ^ 2 := by
      have h2 : 0 ≤ c₂ ^ 2 - 1 := by nlinarith
      nlinarith [hC_norm]
    have hA_abs : |A.2.2| ≤ -A.1 := by
      nlinarith [abs_nonneg A.2.2, sq_abs A.2.2, hA1_le]
    have hC_abs : |C.2.2| ≤ C.1 := by
      nlinarith [abs_nonneg C.2.2, sq_abs C.2.2, hC1_ge]
    have hMul : |A.2.2 * C.2.2| ≤ (-A.1) * C.1 := by
      rw [abs_mul]
      exact mul_le_mul hA_abs hC_abs (abs_nonneg C.2.2) (neg_nonneg.mpr hA1_le)
    linarith [neg_abs_le (A.2.2 * C.2.2)]
  have hPerpSq : (c₁ ^ 2 - 1) * (c₂ ^ 2 - 1) ≤ (-A.1 * C.1 + A.2.2 * C.2.2) ^ 2 := by
    rw [← hA_norm, ← hC_norm]
    have hId : (-A.1 * C.1 + A.2.2 * C.2.2) ^ 2 - (A.1 ^ 2 - A.2.2 ^ 2) * (C.1 ^ 2 - C.2.2 ^ 2) =
        (A.1 * C.2.2 - A.2.2 * C.1) ^ 2 := by ring
    nlinarith [sq_nonneg (A.1 * C.2.2 - A.2.2 * C.1)]
  have hPerpSqrt : Real.sqrt ((c₁ ^ 2 - 1) * (c₂ ^ 2 - 1)) ≤ -A.1 * C.1 + A.2.2 * C.2.2 := by
    calc Real.sqrt ((c₁ ^ 2 - 1) * (c₂ ^ 2 - 1))
        ≤ Real.sqrt ((-A.1 * C.1 + A.2.2 * C.2.2) ^ 2) := Real.sqrt_le_sqrt hPerpSq
      _ = -A.1 * C.1 + A.2.2 * C.2.2 := Real.sqrt_sq hPerpNonneg
  have hc₃_bound : c₁ * c₂ + Real.sqrt (c₁ ^ 2 - 1) * Real.sqrt (c₂ ^ 2 - 1) ≤ c₃ := by
    rw [← Real.sqrt_mul (by nlinarith : 0 ≤ c₁ ^ 2 - 1)]
    rw [hc₃_eq]
    unfold mink3
    rw [← hc₁_eq, ← hc₂_eq]
    linarith
  have hCoshLe : Real.cosh (Real.arcosh c₁ + Real.arcosh c₂) ≤ Real.cosh (Real.arcosh c₃) := by
    rw [Real.cosh_add, Real.cosh_arcosh hc₁_ge, Real.cosh_arcosh hc₂_ge,
      Real.sinh_arcosh hc₁_ge, Real.sinh_arcosh hc₂_ge, Real.cosh_arcosh hc₃_ge]
    exact hc₃_bound
  have hSumNonneg : 0 ≤ Real.arcosh c₁ + Real.arcosh c₂ :=
    add_nonneg (Real.arcosh_nonneg hc₁_ge) (Real.arcosh_nonneg hc₂_ge)
  have hRhsNonneg : 0 ≤ Real.arcosh c₃ := Real.arcosh_nonneg hc₃_ge
  rw [Real.cosh_le_cosh, abs_of_nonneg hSumNonneg, abs_of_nonneg hRhsNonneg] at hCoshLe
  exact hCoshLe

/-- Complete 2D flat-sliced de Sitter `LorentzianCausalSpace` instance on `ℝ × ℝ`. -/
def deSitter2DSpace : LorentzianCausalSpace (ℝ × ℝ) where
  prec := deSitter2DPrec
  prec_refl p := ⟨le_rfl, by simp⟩
  prec_trans := fun {p q r} hpq hqr => by
    refine ⟨hpq.1.trans hqr.1, ?_⟩
    have h1 : |r.2 - p.2| ≤ |r.2 - q.2| + |q.2 - p.2| := abs_sub_le r.2 q.2 p.2
    linarith [hpq.2, hqr.2]
  tau := deSitter2DTau
  tau_nonneg p q := by
    unfold deSitter2DTau
    split_ifs with h
    · exact Real.arcosh_nonneg (one_le_deSitter2DCoshKernel h)
    · exact le_rfl
  tau_self p := by
    have hSelf : deSitter2DPrec p p := ⟨le_rfl, by simp⟩
    simp only [deSitter2DTau, hSelf, if_true]
    unfold deSitter2DCoshKernel
    simp [Real.arcosh_zero]
  tau_zero_of_not_prec h := by simp [deSitter2DTau, h]
  reverse_triangle hpq hqr := deSitter2DTau_reverse_triangle hpq hqr

/-- Vertical worldline `γ(t) = (t, 0)` in 2D flat-sliced de Sitter. -/
def deSitter2DLine (t : ℝ) : ℝ × ℝ := (t, 0)

theorem deSitter2DLine_complete : CompleteTimelikeLine deSitter2DSpace deSitter2DLine where
  prec_iff_le s t := by
    change deSitter2DPrec (s, 0) (t, 0) ↔ s ≤ t
    unfold deSitter2DPrec
    simp only [sub_self, abs_zero]
    exact ⟨fun h => h.1, fun h => ⟨h, sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h))⟩⟩
  unit_speed {s t} hst := by
    have hPrec : deSitter2DPrec (s, 0) (t, 0) := by
      refine ⟨hst, ?_⟩
      simp only [sub_self, abs_zero, sub_nonneg, Real.exp_le_exp, neg_le_neg_iff]
      exact hst
    change deSitter2DTau (s, 0) (t, 0) = t - s
    simp only [deSitter2DTau, hPrec, if_true]
    unfold deSitter2DCoshKernel
    simp [Real.arcosh_cosh (sub_nonneg.mpr hst)]

theorem sInf_eq_tendsto_of_antitone_tail {f : ℝ → ℝ} {t₀ L : ℝ}
    (hAnti : ∀ {s t : ℝ}, t₀ ≤ s → s ≤ t → f t ≤ f s)
    (hLim : Tendsto f atTop (𝓝 L)) :
    sInf {v : ℝ | ∃ t : ℝ, t₀ ≤ t ∧ v = f t} = L := by
  let S : Set ℝ := {v : ℝ | ∃ t : ℝ, t₀ ≤ t ∧ v = f t}
  have hNonempty : S.Nonempty := ⟨f t₀, t₀, le_rfl, rfl⟩
  have hLB : ∀ v ∈ S, L ≤ v := by
    rintro v ⟨t, ht, rfl⟩
    refine le_of_tendsto hLim ?_
    filter_upwards [eventually_ge_atTop t] with u hu
    exact hAnti ht hu
  apply le_antisymm
  · by_contra hGt
    have hLt : L < sInf S := lt_of_not_ge hGt
    have hEv : ∀ᶠ t in atTop, f t < sInf S := hLim.eventually (gt_mem_nhds hLt)
    obtain ⟨t, ht0, hft⟩ := ((eventually_ge_atTop t₀).and hEv).exists
    have hInfLe : sInf S ≤ f t := csInf_le ⟨L, hLB⟩ ⟨t, ht0, rfl⟩
    linarith
  · exact le_csInf hNonempty hLB

theorem sSup_eq_tendsto_of_monotone_tail {f : ℝ → ℝ} {r₀ L : ℝ}
    (hMono : ∀ {s t : ℝ}, r₀ ≤ s → s ≤ t → f s ≤ f t)
    (hLim : Tendsto f atTop (𝓝 L)) :
    sSup {v : ℝ | ∃ r : ℝ, r₀ ≤ r ∧ v = f r} = L := by
  let S : Set ℝ := {v : ℝ | ∃ r : ℝ, r₀ ≤ r ∧ v = f r}
  have hNonempty : S.Nonempty := ⟨f r₀, r₀, le_rfl, rfl⟩
  have hUB : ∀ v ∈ S, v ≤ L := by
    rintro v ⟨r, hr, rfl⟩
    refine ge_of_tendsto hLim ?_
    filter_upwards [eventually_ge_atTop r] with u hu
    exact hMono hr hu
  apply le_antisymm
  · exact csSup_le hNonempty hUB
  · by_contra hLt
    have hGt : sSup S < L := lt_of_not_ge hLt
    have hEv : ∀ᶠ r in atTop, sSup S < f r := hLim.eventually (lt_mem_nhds hGt)
    obtain ⟨r, hr0, hfr⟩ := ((eventually_ge_atTop r₀).and hEv).exists
    have hLeSup : f r ≤ sSup S := le_csSup ⟨L, hUB⟩ ⟨r, hr0, rfl⟩
    linarith

/-- Named `Prop`-valued bundle for the 2D flat-sliced de Sitter negative-Ricci countermodel. -/
structure DeSitter2DStrictGapResult (x₀ : ℝ) : Prop where
  ricci_neg : deSitter2DRicci00 < 0
  cosh_formula : ∀ t : ℝ,
    deSitter2DCoshKernel 0 x₀ t 0 = Real.cosh t - (1 / 2 : ℝ) * Real.exp t * x₀ ^ 2
  bPlus_tendsto :
    Tendsto (fun t => bPlusApprox deSitter2DSpace deSitter2DLine (0, x₀) t)
      atTop (𝓝 (-Real.log (1 - x₀ ^ 2)))
  bMinus_tendsto :
    Tendsto (fun r => bMinusApprox deSitter2DSpace deSitter2DLine (0, x₀) r)
      atTop (𝓝 0)
  bPlus_eq : bPlus deSitter2DSpace deSitter2DLine (0, x₀) = -Real.log (1 - x₀ ^ 2)
  bMinus_eq : bMinus deSitter2DSpace deSitter2DLine (0, x₀) = 0
  strict_gap : 0 < bPlus deSitter2DSpace deSitter2DLine (0, x₀) -
    bMinus deSitter2DSpace deSitter2DLine (0, x₀)

/-- **Sharp Negative-Timelike-Ricci Countermodel (`desitter2d_negative_timelike_ricci_strict_gap`):**
In 2D flat-sliced de Sitter (`R_tt = -1 < 0`), along the complete timelike line `γ(t) = (t, 0)`
with `cosh τ((0, x₀), (t, 0)) = cosh t - (1/2) * exp t * x₀²`, every `0 < |x₀| < 1` satisfies
`bPlus(0, x₀) = -Real.log (1 - x₀²) > 0` and `bMinus(0, x₀) = 0` via `Filter.Tendsto`, yielding
strictly positive Busemann gap `-Real.log (1 - x₀²) > 0`. -/
theorem desitter2d_negative_timelike_ricci_strict_gap {x₀ : ℝ}
    (hx₀Pos : 0 < |x₀|) (hx₀Lt : |x₀| < 1) :
    DeSitter2DStrictGapResult x₀ := by
  have hxSqPos : 0 < x₀ ^ 2 := by nlinarith [sq_abs x₀]
  have hxSqLt : x₀ ^ 2 < 1 := by nlinarith [sq_abs x₀]
  have h1mSqPos : 0 < 1 - x₀ ^ 2 := by linarith
  have h1mAbsPos : 0 < 1 - |x₀| := by linarith
  have h1mAbsLe : 1 - |x₀| ≤ 1 := by linarith [abs_nonneg x₀]
  let t₁ : ℝ := -Real.log (1 - |x₀|)
  let r₀ : ℝ := Real.log (1 + |x₀|)
  have ht₁Nonneg : 0 ≤ t₁ := by
    dsimp [t₁]
    exact neg_nonneg.mpr (Real.log_nonpos h1mAbsPos.le h1mAbsLe)
  have hr₀Nonneg : 0 ≤ r₀ := by
    dsimp [r₀]
    exact Real.log_nonneg (by linarith [abs_nonneg x₀])
  have hPrecF : ∀ {t : ℝ}, t₁ ≤ t → deSitter2DPrec (0, x₀) (t, 0) := by
    intro t ht
    refine ⟨ht₁Nonneg.trans ht, ?_⟩
    have hExpLe : Real.exp (-t) ≤ Real.exp (-t₁) := Real.exp_le_exp.mpr (neg_le_neg ht)
    have hExpT1 : Real.exp (-t₁) = 1 - |x₀| := by
      dsimp [t₁]
      rw [neg_neg, Real.exp_log h1mAbsPos]
    rw [zero_sub, abs_neg, neg_zero, Real.exp_zero]
    linarith
  have hPrecFIff : ∀ t : ℝ, deSitter2DPrec (0, x₀) (t, 0) ↔ t₁ ≤ t := by
    intro t
    constructor
    · rintro ⟨_, hx⟩
      rw [zero_sub, abs_neg, neg_zero, Real.exp_zero] at hx
      have hExpLe : Real.exp (-t) ≤ 1 - |x₀| := by linarith
      have hLog := Real.log_le_log (Real.exp_pos (-t)) hExpLe
      rw [Real.log_exp] at hLog
      dsimp [t₁]
      linarith
    · exact fun ht => hPrecF ht
  have hPrecB : ∀ {r : ℝ}, r₀ ≤ r → deSitter2DPrec (-r, 0) (0, x₀) := by
    intro r hr
    refine ⟨by linarith [hr₀Nonneg.trans hr], ?_⟩
    have hExpLe : Real.exp r₀ ≤ Real.exp r := Real.exp_le_exp.mpr hr
    have hExpR0 : Real.exp r₀ = 1 + |x₀| := by
      dsimp [r₀]
      exact Real.exp_log (by linarith [abs_nonneg x₀])
    rw [sub_zero, neg_neg, neg_zero, Real.exp_zero]
    linarith
  have hPrecBIff : ∀ r : ℝ, deSitter2DPrec (-r, 0) (0, x₀) ↔ r₀ ≤ r := by
    intro r
    constructor
    · rintro ⟨_, hx⟩
      rw [sub_zero, neg_neg, neg_zero, Real.exp_zero] at hx
      have hExpLe : 1 + |x₀| ≤ Real.exp r := by linarith
      have hLog := Real.log_le_log (by linarith [abs_nonneg x₀]) hExpLe
      rw [Real.log_exp] at hLog
      exact hLog
    · exact fun hr => hPrecB hr
  have hExpNeg2 : Tendsto (fun t : ℝ => Real.exp (-2 * t)) atTop (𝓝 0) := by
    have hNeg : Tendsto (fun t : ℝ => -2 * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id
    exact Real.tendsto_exp_atBot.comp hNeg
  have hRatioF : Tendsto (fun t : ℝ =>
      (deSitter2DCoshKernel 0 x₀ t 0 +
        Real.sqrt (deSitter2DCoshKernel 0 x₀ t 0 ^ 2 - 1)) / Real.exp t)
      atTop (𝓝 (1 - x₀ ^ 2)) := by
    let c : ℝ → ℝ := fun t => deSitter2DCoshKernel 0 x₀ t 0
    have hc_eq : ∀ t : ℝ, c t / Real.exp t =
        (1 / 2 : ℝ) * (1 - x₀ ^ 2) + (1 / 2 : ℝ) * Real.exp (-2 * t) := by
      intro t
      dsimp [c, deSitter2DCoshKernel]
      rw [sub_zero, zero_add, Real.cosh_eq]
      have hu : (0 : ℝ) < Real.exp t := Real.exp_pos t
      have hExp2 : Real.exp (-2 * t) = (Real.exp t)⁻¹ * (Real.exp t)⁻¹ := by
        rw [show (-2 * t : ℝ) = -t + -t by ring, Real.exp_add, Real.exp_neg]
      rw [Real.exp_neg, hExp2]
      field_simp [hu.ne']
      ring
    have hDivLim : Tendsto (fun t => c t / Real.exp t) atTop (𝓝 ((1 / 2 : ℝ) * (1 - x₀ ^ 2))) := by
      have hSimp : Tendsto (fun t : ℝ => (1 / 2 : ℝ) * (1 - x₀ ^ 2) + (1 / 2 : ℝ) * Real.exp (-2 * t))
          atTop (𝓝 ((1 / 2 : ℝ) * (1 - x₀ ^ 2) + (1 / 2 : ℝ) * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hExpNeg2)
      rw [mul_zero, add_zero] at hSimp
      exact hSimp.congr (fun t => (hc_eq t).symm)
    have hRadLim : Tendsto (fun t => (c t / Real.exp t) ^ 2 - Real.exp (-2 * t))
        atTop (𝓝 (((1 / 2 : ℝ) * (1 - x₀ ^ 2)) ^ 2)) := by
      have h1 := (hDivLim.pow 2).sub hExpNeg2
      simpa only [sub_zero] using h1
    have hSqrtLim : Tendsto (fun t => Real.sqrt ((c t / Real.exp t) ^ 2 - Real.exp (-2 * t)))
        atTop (𝓝 ((1 / 2 : ℝ) * (1 - x₀ ^ 2))) := by
      have hC := (Real.continuous_sqrt.tendsto _).comp hRadLim
      have hNonneg : 0 ≤ (1 / 2 : ℝ) * (1 - x₀ ^ 2) := by linarith
      simpa only [Real.sqrt_sq hNonneg] using hC
    have hSumLim : Tendsto (fun t => c t / Real.exp t +
        Real.sqrt ((c t / Real.exp t) ^ 2 - Real.exp (-2 * t)))
        atTop (𝓝 (1 - x₀ ^ 2)) := by
      have h2 := hDivLim.add hSqrtLim
      have hEqL : (1 / 2 : ℝ) * (1 - x₀ ^ 2) + (1 / 2 : ℝ) * (1 - x₀ ^ 2) = 1 - x₀ ^ 2 := by ring
      simpa only [hEqL] using h2
    refine hSumLim.congr' ?_
    filter_upwards [eventually_ge_atTop t₁] with t _
    have hu : 0 < Real.exp t := Real.exp_pos t
    have hSq : Real.sqrt (c t ^ 2 - 1) / Real.exp t =
        Real.sqrt ((c t / Real.exp t) ^ 2 - Real.exp (-2 * t)) := by
      have hDivSqrt : Real.sqrt (c t ^ 2 - 1) / Real.exp t =
          Real.sqrt ((c t ^ 2 - 1) / (Real.exp t) ^ 2) := by
        rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hu.le]
      rw [hDivSqrt]
      congr 1
      have hExp2 : Real.exp (-2 * t) = 1 / (Real.exp t) ^ 2 := by
        rw [show (-2 * t : ℝ) = -(2 * t) by ring, Real.exp_neg,
          show (2 * t : ℝ) = t + t by ring, Real.exp_add, sq, one_div]
      rw [hExp2]
      ring
    rw [add_div, hSq]
  have hbPlusTendsto :
      Tendsto (fun t => bPlusApprox deSitter2DSpace deSitter2DLine (0, x₀) t)
        atTop (𝓝 (-Real.log (1 - x₀ ^ 2))) := by
    have hLogLim : Tendsto (fun t => -Real.log ((deSitter2DCoshKernel 0 x₀ t 0 +
        Real.sqrt (deSitter2DCoshKernel 0 x₀ t 0 ^ 2 - 1)) / Real.exp t))
        atTop (𝓝 (-Real.log (1 - x₀ ^ 2))) :=
      (Real.continuousAt_log h1mSqPos.ne').tendsto.comp hRatioF |>.neg
    refine hLogLim.congr' ?_
    filter_upwards [eventually_ge_atTop t₁] with t ht
    have hPr := hPrecF ht
    have hcGe : 1 ≤ deSitter2DCoshKernel 0 x₀ t 0 := one_le_deSitter2DCoshKernel hPr
    have hArgPos : 0 < deSitter2DCoshKernel 0 x₀ t 0 +
        Real.sqrt (deSitter2DCoshKernel 0 x₀ t 0 ^ 2 - 1) := by
      have := Real.sqrt_nonneg (deSitter2DCoshKernel 0 x₀ t 0 ^ 2 - 1)
      linarith
    have hExpPos : 0 < Real.exp t := Real.exp_pos t
    unfold bPlusApprox deSitter2DLine
    change -Real.log ((deSitter2DCoshKernel 0 x₀ t 0 +
        Real.sqrt (deSitter2DCoshKernel 0 x₀ t 0 ^ 2 - 1)) / Real.exp t) =
      t - deSitter2DTau (0, x₀) (t, 0)
    simp only [deSitter2DTau, hPr, if_true]
    rw [Real.log_div hArgPos.ne' hExpPos.ne', Real.log_exp]
    unfold Real.arcosh
    ring
  have hRatioB : Tendsto (fun r : ℝ =>
      (deSitter2DCoshKernel (-r) 0 0 x₀ +
        Real.sqrt (deSitter2DCoshKernel (-r) 0 0 x₀ ^ 2 - 1)) / Real.exp r)
      atTop (𝓝 1) := by
    let cB : ℝ → ℝ := fun r => deSitter2DCoshKernel (-r) 0 0 x₀
    have hcB_eq : ∀ r : ℝ, cB r / Real.exp r =
        (1 / 2 : ℝ) + (1 / 2 : ℝ) * (1 - x₀ ^ 2) * Real.exp (-2 * r) := by
      intro r
      dsimp [cB, deSitter2DCoshKernel]
      rw [sub_neg_eq_add, zero_add, add_zero, sub_zero, Real.cosh_eq]
      have hu : (0 : ℝ) < Real.exp r := Real.exp_pos r
      have hExp2 : Real.exp (-2 * r) = (Real.exp r)⁻¹ * (Real.exp r)⁻¹ := by
        rw [show (-2 * r : ℝ) = -r + -r by ring, Real.exp_add, Real.exp_neg]
      rw [Real.exp_neg, hExp2]
      field_simp [hu.ne']
      ring
    have hDivLim : Tendsto (fun r => cB r / Real.exp r) atTop (𝓝 (1 / 2 : ℝ)) := by
      have hSimp : Tendsto (fun r : ℝ => (1 / 2 : ℝ) + (1 / 2 : ℝ) * (1 - x₀ ^ 2) * Real.exp (-2 * r))
          atTop (𝓝 ((1 / 2 : ℝ) + (1 / 2 : ℝ) * (1 - x₀ ^ 2) * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul hExpNeg2)
      rw [mul_zero, add_zero] at hSimp
      exact hSimp.congr (fun r => (hcB_eq r).symm)
    have hRadLim : Tendsto (fun r => (cB r / Real.exp r) ^ 2 - Real.exp (-2 * r))
        atTop (𝓝 ((1 / 2 : ℝ) ^ 2)) := by
      have h1 := (hDivLim.pow 2).sub hExpNeg2
      simpa only [sub_zero] using h1
    have hSqrtLim : Tendsto (fun r => Real.sqrt ((cB r / Real.exp r) ^ 2 - Real.exp (-2 * r)))
        atTop (𝓝 (1 / 2 : ℝ)) := by
      have hC := (Real.continuous_sqrt.tendsto _).comp hRadLim
      simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] using hC
    have hSumLim : Tendsto (fun r => cB r / Real.exp r +
        Real.sqrt ((cB r / Real.exp r) ^ 2 - Real.exp (-2 * r)))
        atTop (𝓝 1) := by
      have h2 := hDivLim.add hSqrtLim
      simpa only [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] using h2
    refine hSumLim.congr' ?_
    filter_upwards [eventually_ge_atTop r₀] with r _
    have hu : 0 < Real.exp r := Real.exp_pos r
    have hSq : Real.sqrt (cB r ^ 2 - 1) / Real.exp r =
        Real.sqrt ((cB r / Real.exp r) ^ 2 - Real.exp (-2 * r)) := by
      have hDivSqrt : Real.sqrt (cB r ^ 2 - 1) / Real.exp r =
          Real.sqrt ((cB r ^ 2 - 1) / (Real.exp r) ^ 2) := by
        rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hu.le]
      rw [hDivSqrt]
      congr 1
      have hExp2 : Real.exp (-2 * r) = 1 / (Real.exp r) ^ 2 := by
        rw [show (-2 * r : ℝ) = -(2 * r) by ring, Real.exp_neg,
          show (2 * r : ℝ) = r + r by ring, Real.exp_add, sq, one_div]
      rw [hExp2]
      ring
    rw [add_div, hSq]
  have hbMinusTendsto :
      Tendsto (fun r => bMinusApprox deSitter2DSpace deSitter2DLine (0, x₀) r)
        atTop (𝓝 0) := by
    have hLogLim : Tendsto (fun r => Real.log ((deSitter2DCoshKernel (-r) 0 0 x₀ +
        Real.sqrt (deSitter2DCoshKernel (-r) 0 0 x₀ ^ 2 - 1)) / Real.exp r))
        atTop (𝓝 0) := by
      have hC := (Real.continuousAt_log one_ne_zero).tendsto.comp hRatioB
      simpa only [Real.log_one] using hC
    refine hLogLim.congr' ?_
    filter_upwards [eventually_ge_atTop r₀] with r hr
    have hPr := hPrecB hr
    have hcGe : 1 ≤ deSitter2DCoshKernel (-r) 0 0 x₀ := one_le_deSitter2DCoshKernel hPr
    have hArgPos : 0 < deSitter2DCoshKernel (-r) 0 0 x₀ +
        Real.sqrt (deSitter2DCoshKernel (-r) 0 0 x₀ ^ 2 - 1) := by
      have := Real.sqrt_nonneg (deSitter2DCoshKernel (-r) 0 0 x₀ ^ 2 - 1)
      linarith
    have hExpPos : 0 < Real.exp r := Real.exp_pos r
    unfold bMinusApprox deSitter2DLine
    change Real.log ((deSitter2DCoshKernel (-r) 0 0 x₀ +
        Real.sqrt (deSitter2DCoshKernel (-r) 0 0 x₀ ^ 2 - 1)) / Real.exp r) =
      -r + deSitter2DTau (-r, 0) (0, x₀)
    simp only [deSitter2DTau, hPr, if_true]
    rw [Real.log_div hArgPos.ne' hExpPos.ne', Real.log_exp]
    unfold Real.arcosh
    ring
  have hbPlusEq : bPlus deSitter2DSpace deSitter2DLine (0, x₀) = -Real.log (1 - x₀ ^ 2) := by
    have hSetEq : bPlusSet deSitter2DSpace deSitter2DLine (0, x₀) =
        {v : ℝ | ∃ t : ℝ, t₁ ≤ t ∧ v = bPlusApprox deSitter2DSpace deSitter2DLine (0, x₀) t} := by
      ext v
      simp only [bPlusSet, Set.mem_setOf_eq]
      exact exists_congr fun t => and_congr (hPrecFIff t) Iff.rfl
    unfold bPlus
    rw [hSetEq]
    exact sInf_eq_tendsto_of_antitone_tail
      (fun hst hs => bPlusApprox_antitone deSitter2DLine_complete (hPrecF hst) hs)
      hbPlusTendsto
  have hbMinusEq : bMinus deSitter2DSpace deSitter2DLine (0, x₀) = 0 := by
    have hSetEq : bMinusSet deSitter2DSpace deSitter2DLine (0, x₀) =
        {v : ℝ | ∃ r : ℝ, r₀ ≤ r ∧ v = bMinusApprox deSitter2DSpace deSitter2DLine (0, x₀) r} := by
      ext v
      simp only [bMinusSet, Set.mem_setOf_eq]
      exact exists_congr fun r => and_congr (hPrecBIff r) Iff.rfl
    unfold bMinus
    rw [hSetEq]
    exact sSup_eq_tendsto_of_monotone_tail
      (fun hsr hr => bMinusApprox_monotone deSitter2DLine_complete (hPrecB hsr) hr)
      hbMinusTendsto
  have hLogNeg : Real.log (1 - x₀ ^ 2) < 0 :=
    Real.log_neg h1mSqPos (by linarith)
  exact {
    ricci_neg := by unfold deSitter2DRicci00; norm_num
    cosh_formula := fun t => by unfold deSitter2DCoshKernel; ring_nf
    bPlus_tendsto := hbPlusTendsto
    bMinus_tendsto := hbMinusTendsto
    bPlus_eq := hbPlusEq
    bMinus_eq := hbMinusEq
    strict_gap := by rw [hbPlusEq, hbMinusEq, sub_zero]; linarith
  }

end

end LorentzianSplittingTheorem
