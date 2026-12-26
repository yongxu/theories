import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Field-Theoretic Noether Theorems

**Main theorem.** `fieldNoetherFirstTheorem`: an exact infinitesimal field symmetry along a solution to the field Euler–Lagrange equations yields a divergence-free Noether current at every spacetime point.

Proved inside this model over spacetime `Spacetime d := Fin d → ℝ` and multi-component fields
`φ : Spacetime d → Fin m → ℝ` with coordinate partial derivative
`pderiv μ f x := fderiv ℝ f x (Pi.single μ 1)`:

1. **Calculus Helpers & Field Variational Setup**:
   - Linearity, product rule, sum rule, coordinate rules, and Schwarz/Clairaut mixed-partial
     symmetry `pderivComm` (via `ContDiffAt.isSymmSndFDerivAt`).
   - Antisymmetric double-divergence identity `doubleDivAntisymZero`.
   - `lagFieldDeriv`, `lagGradDeriv`, `fieldGrad`, `fieldMomentum`, exact basis splitting
     `fderivFieldConfigSplit`, `fieldEulerLagrangeExpr`, and `SatisfiesFieldEulerLagrange`.
   - Fundamental off-shell variational identity `fieldVariationEulerLagrangeIdentity`:
     `δℒ(x) = ∑ a, E_a(x) * δφ_a(x) + ∑ μ, ∂_μ (∑ a, Π_{a,μ}(x) * δφ_a(x))`.

2. **Field-Theoretic First Noether Theorem**:
   - `fieldNoetherFirstTheorem`: exact infinitesimal field symmetry (`δℒ = 0`) +
     `SatisfiesFieldEulerLagrange` implies `∑ μ, ∂_μ J^μ(x) = 0` at every `x : Spacetime d`
     for `J^μ = ∑ a, Π_{a,μ} * δφ_a`.
   - `fieldNoetherQuasiSymmetryTheorem`: symmetry up to total divergence (`δℒ = ∑ μ, ∂_μ K^μ`) +
     `SatisfiesFieldEulerLagrange` implies `∑ μ, ∂_μ J^μ(x) = 0` for
     `J^μ = ∑ a, Π_{a,μ} * δφ_a - K^μ`.

3. **Noether's Second Theorem (Off-Shell Gauge Differential Identity)**:
   - `fieldNoetherSecondQuasiTheorem`: for any local gauge transformation
     `δφ_a(y) = R_a(y) * ε(y) + ∑ μ, S_{a,μ}(y) * ∂_μ ε(y)` whose Lagrangian variation equals a
     first-order total divergence `∑ μ, ∂_μ (K0^μ(y) * ε(y) + ∑ ν, K1^{μ,ν}(y) * ∂_ν ε(y))` for
     all smooth `ε : Spacetime d → ℝ`, proves the **off-shell** identity at every `x`:
     `∑ a, E_a(x) * R_a(x) - ∑ μ, ∂_μ (∑ a, E_a(x) * S_{a,μ}(x)) = 0`
     using elementary pointwise test polynomials (`1`, `y_ρ - x_ρ`, `(y_ρ - x_ρ)(y_σ - x_σ)`)
     together with `C²` mixed-partial symmetry (zero distributions, zero hidden assumptions).
   - `fieldNoetherSecondTheorem`: exact gauge-invariance specialization (`δℒ[ε] = 0`).

4. **Concrete Physical Instances & Counterexample**:
   - `u1GlobalCurrentConserved`: 2-component real scalar field with global `U(1)` rotation
     `δφ₀ = -φ₁, δφ₁ = φ₀`, deriving `∑ μ, ∂_μ (φ₁ ∂_μ φ₀ - φ₀ ∂_μ φ₁) = 0` (and its negation)
     directly from `fieldNoetherFirstTheorem`.
   - `maxwellFieldStrengthGaugeInvariant`, `maxwellLagrangian`, and
     `maxwellGaugeNoetherSecondIdentity`: Abelian Maxwell gauge potential `A`, field strength
     `F_{μν} = ∂_μ A_ν - ∂_ν A_μ`, proving gauge invariance and the off-shell identity
     `∑ μ, ∂_μ (∑ ν, ∂_ν F_{μν}) = 0` (derived directly from `fieldNoetherSecondTheorem` as
     well as verified via antisymmetry + `C²` mixed-partial symmetry).
   - `procaMassTermBreaksGaugeSymmetry`: adding `(m² / 2) * ∑ μ, A_μ²` (`m ≠ 0`, `0 < d`) breaks
     both infinitesimal and finite local gauge invariance `δA_μ = ∂_μ ε`.

External assumptions & scope:
- Rank-1 Mathlib module (`Dao.Analysis.Dynamics`).
- Does not claim any empirical physical system satisfies a given Lagrangian or gauge symmetry.
-/

namespace Dao.Analysis.Dynamics.FieldNoether

/-! ## 0. Spacetime, Partial Derivatives, and Calculus Helpers -/

/-- `d`-dimensional real spacetime `ℝ^d`. -/
abbrev Spacetime (d : ℕ) : Type := Fin d → ℝ

/-- Target space `ℝ^m` of an `m`-component real field. -/
abbrev FieldSpace (m : ℕ) : Type := Fin m → ℝ

/-- Gradient space `ℝ^{m × d}` storing `(a, μ) ↦ ∂_μ φ_a`. -/
abbrev GradSpace (d m : ℕ) : Type := Fin m → Fin d → ℝ

/-- First-order field jet configuration `(φ(x), ∂φ(x))`. -/
abbrev FieldConfig (d m : ℕ) : Type := FieldSpace m × GradSpace d m

/-- Coordinate partial derivative `∂_μ f(x) = df(x)(e_μ)`. -/
noncomputable def pderiv {d : ℕ} (μ : Fin d) (f : Spacetime d → ℝ) (x : Spacetime d) : ℝ :=
  fderiv ℝ f x (Pi.single μ (1 : ℝ))

/-- Spacetime gradient array `(a, μ) ↦ ∂_μ φ_a(x)` of a multi-component field `φ`. -/
noncomputable def fieldGrad {d m : ℕ} (φ : Spacetime d → FieldSpace m) (x : Spacetime d) :
    GradSpace d m :=
  fun a μ => pderiv μ (fun y => φ y a) x

section PderivRules

variable {d : ℕ} {μ ν : Fin d} {x : Spacetime d}

theorem pderivConst (c : ℝ) : pderiv μ (fun _ : Spacetime d => c) x = 0 := by
  simp [pderiv]

theorem pderivAdd {f g : Spacetime d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv μ (fun y => f y + g y) x = pderiv μ f x + pderiv μ g x := by
  unfold pderiv
  have h : HasFDerivAt (fun y => f y + g y) (fderiv ℝ f x + fderiv ℝ g x) x :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  rw [h.fderiv]
  simp

theorem pderivSub {f g : Spacetime d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv μ (fun y => f y - g y) x = pderiv μ f x - pderiv μ g x := by
  unfold pderiv
  have h : HasFDerivAt (fun y => f y - g y) (fderiv ℝ f x - fderiv ℝ g x) x :=
    hf.hasFDerivAt.sub hg.hasFDerivAt
  rw [h.fderiv]
  simp

theorem pderivNeg {f : Spacetime d → ℝ} :
    pderiv μ (fun y => -f y) x = -pderiv μ f x := by
  unfold pderiv
  change (fderiv ℝ (-f) x) (Pi.single μ (1 : ℝ)) = -((fderiv ℝ f x) (Pi.single μ (1 : ℝ)))
  rw [fderiv_neg]
  simp

theorem pderivConstMul (c : ℝ) {f : Spacetime d → ℝ} (hf : DifferentiableAt ℝ f x) :
    pderiv μ (fun y => c * f y) x = c * pderiv μ f x := by
  unfold pderiv
  have h : HasFDerivAt (fun y => c * f y) (c • fderiv ℝ f x) x :=
    hf.hasFDerivAt.const_mul c
  rw [h.fderiv]
  simp [smul_eq_mul]

theorem pderivMul {f g : Spacetime d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv μ (fun y => f y * g y) x = pderiv μ f x * g x + f x * pderiv μ g x := by
  unfold pderiv
  have h : HasFDerivAt (fun y => f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [h.fderiv]
  simp [smul_eq_mul, add_comm, mul_comm]

theorem pderivSum {ι : Type*} (s : Finset ι) {f : ι → Spacetime d → ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    pderiv μ (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, pderiv μ (f i) x := by
  classical
  unfold pderiv
  have hF : HasFDerivAt (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, fderiv ℝ (f i) x) x := by
    have hs := HasFDerivAt.sum (fun i hi => (hf i hi).hasFDerivAt)
    convert hs using 1
    funext y
    simp
  rw [hF.fderiv]
  simp

theorem pderivCoord (ρ : Fin d) :
    pderiv μ (fun y : Spacetime d => y ρ) x = if ρ = μ then 1 else 0 := by
  unfold pderiv
  let pr : Spacetime d →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) ρ
  have hproj : HasFDerivAt (fun y : Spacetime d => y ρ) pr x := pr.hasFDerivAt
  rw [hproj.fderiv]
  simp [pr, Pi.single_apply]

theorem pderivCoordSub (ρ : Fin d) (x₀ : Spacetime d) :
    pderiv μ (fun y : Spacetime d => y ρ - x₀ ρ) x = if ρ = μ then 1 else 0 := by
  let pr : Spacetime d →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) ρ
  have h1 : DifferentiableAt ℝ (fun y : Spacetime d => y ρ) x := pr.differentiableAt
  rw [pderivSub h1 (differentiableAt_const _), pderivCoord, pderivConst, sub_zero]

theorem pderivCoordSubQuad (ρ σ : Fin d) (x₀ : Spacetime d) :
    pderiv μ (fun y : Spacetime d => (y ρ - x₀ ρ) * (y σ - x₀ σ)) x =
      (if ρ = μ then 1 else 0) * (x σ - x₀ σ) +
      (x ρ - x₀ ρ) * (if σ = μ then 1 else 0) := by
  let prρ : Spacetime d →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) ρ
  let prσ : Spacetime d →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) σ
  have hρ : DifferentiableAt ℝ (fun y : Spacetime d => y ρ - x₀ ρ) x :=
    (prρ.differentiableAt).sub (differentiableAt_const _)
  have hσ : DifferentiableAt ℝ (fun y : Spacetime d => y σ - x₀ σ) x :=
    (prσ.differentiableAt).sub (differentiableAt_const _)
  rw [pderivMul hρ hσ, pderivCoordSub, pderivCoordSub]

theorem pderivTwoCoordSubQuad (ρ σ : Fin d) (x₀ : Spacetime d) :
    pderiv μ (pderiv ν (fun y : Spacetime d => (y ρ - x₀ ρ) * (y σ - x₀ σ))) x₀ =
      (if ρ = ν then 1 else 0) * (if σ = μ then 1 else 0) +
      (if ρ = μ then 1 else 0) * (if σ = ν then 1 else 0) := by
  have hfun : pderiv ν (fun y : Spacetime d => (y ρ - x₀ ρ) * (y σ - x₀ σ)) =
      fun y => (if ρ = ν then 1 else 0) * (y σ - x₀ σ) +
        (y ρ - x₀ ρ) * (if σ = ν then 1 else 0) := by
    funext y
    exact pderivCoordSubQuad ρ σ x₀
  rw [hfun]
  let prρ : Spacetime d →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) ρ
  let prσ : Spacetime d →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) σ
  have hρ : DifferentiableAt ℝ (fun y : Spacetime d => y ρ - x₀ ρ) x₀ :=
    (prρ.differentiableAt).sub (differentiableAt_const _)
  have hσ : DifferentiableAt ℝ (fun y : Spacetime d => y σ - x₀ σ) x₀ :=
    (prσ.differentiableAt).sub (differentiableAt_const _)
  rw [pderivAdd (hσ.const_mul _) (hρ.mul_const _)]
  rw [pderivConstMul _ hσ]
  have hmul : pderiv μ (fun y : Spacetime d => (y ρ - x₀ ρ) * (if σ = ν then (1 : ℝ) else 0)) x₀ =
      pderiv μ (fun y : Spacetime d => y ρ - x₀ ρ) x₀ * (if σ = ν then (1 : ℝ) else 0) := by
    rw [pderivMul hρ (differentiableAt_const _), pderivConst]
    ring
  rw [hmul, pderivCoordSub, pderivCoordSub]

/-- Differentiability of `pderiv μ f` at `x` from `C²` regularity of `f` at `x`. -/
theorem differentiableAtPderivOfContDiffAt {f : Spacetime d → ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (pderiv μ f) x := by
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ f) x := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
    exact h1.differentiableAt one_ne_zero
  let ev : (Spacetime d →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single μ (1 : ℝ))
  have happ : HasFDerivAt (fun y => ev (fderiv ℝ f y)) (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    ev.hasFDerivAt.comp x hfderiv.hasFDerivAt
  exact happ.differentiableAt

/-- Value of the second partial derivative `∂_μ ∂_ν f(x)` in terms of `fderiv ℝ (fderiv ℝ f) x`. -/
theorem pderivTwoEqSecondFDeriv {f : Spacetime d → ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    pderiv μ (pderiv ν f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single μ (1 : ℝ)) (Pi.single ν (1 : ℝ)) := by
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ f) x := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
    exact h1.differentiableAt one_ne_zero
  let ev : (Spacetime d →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single ν (1 : ℝ))
  have happ : HasFDerivAt (fun y => ev (fderiv ℝ f y)) (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    ev.hasFDerivAt.comp x hfderiv.hasFDerivAt
  unfold pderiv
  have heq : (fun y => fderiv ℝ f y (Pi.single ν (1 : ℝ))) =
      fun y => ev (fderiv ℝ f y) := rfl
  rw [heq, happ.fderiv]
  simp [ev]

/-- Schwarz/Clairaut symmetry of mixed partial derivatives for `C²` functions on `Spacetime d`. -/
theorem pderivComm {f : Spacetime d → ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    pderiv μ (pderiv ν f) x = pderiv ν (pderiv μ f) x := by
  rw [pderivTwoEqSecondFDeriv hf, pderivTwoEqSecondFDeriv hf]
  have hsymm : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  exact hsymm.eq (Pi.single μ (1 : ℝ)) (Pi.single ν (1 : ℝ))

/-- Double divergence of any `C²` antisymmetric tensor vanishes identically at `x`:
`∑ μ, ∑ ν, ∂_μ ∂_ν T_{μ,ν}(x) = 0`. -/
theorem doubleDivAntisymZero (T : Fin d → Fin d → Spacetime d → ℝ)
    (hAnti : ∀ μ ν y, T μ ν y = -T ν μ y)
    (hC2 : ∀ μ ν, ContDiffAt ℝ 2 (T μ ν) x) :
    ∑ μ : Fin d, ∑ ν : Fin d, pderiv μ (pderiv ν (T μ ν)) x = 0 := by
  set S : ℝ := ∑ μ : Fin d, ∑ ν : Fin d, pderiv μ (pderiv ν (T μ ν)) x
  have hNeg : S = -S := by
    calc
      S = ∑ μ : Fin d, ∑ ν : Fin d, pderiv ν (pderiv μ (T μ ν)) x := by
        apply Finset.sum_congr rfl; intro μ _
        apply Finset.sum_congr rfl; intro ν _
        exact pderivComm (hC2 μ ν)
      _ = ∑ ν : Fin d, ∑ μ : Fin d, pderiv ν (pderiv μ (T μ ν)) x := Finset.sum_comm
      _ = ∑ μ : Fin d, ∑ ν : Fin d, pderiv μ (pderiv ν (T ν μ)) x := rfl
      _ = ∑ μ : Fin d, ∑ ν : Fin d, pderiv μ (pderiv ν (fun y => -T μ ν y)) x := by
        apply Finset.sum_congr rfl; intro μ _
        apply Finset.sum_congr rfl; intro ν _
        have hfun : T ν μ = fun y => -T μ ν y := by
          funext y
          have h := hAnti μ ν y
          linarith
        rw [hfun]
      _ = ∑ μ : Fin d, ∑ ν : Fin d, -pderiv μ (pderiv ν (T μ ν)) x := by
        apply Finset.sum_congr rfl; intro μ _
        apply Finset.sum_congr rfl; intro ν _
        have hp : pderiv ν (fun y => -T μ ν y) = fun y => -pderiv ν (T μ ν) y := by
          funext y
          exact pderivNeg
        rw [hp, pderivNeg]
      _ = -S := by
        simp [S, Finset.sum_neg_distrib]
  linarith

theorem pderivCongrLocally {f g : Spacetime d → ℝ}
    (h : f = g) : pderiv μ f x = pderiv μ g x := by
  rw [h]

theorem differentiableAtSum {ι : Type*} (s : Finset ι) {f : ι → Spacetime d → ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y => ∑ i ∈ s, f i y) x := by
  have hs := (HasFDerivAt.sum (fun i hi => (hf i hi).hasFDerivAt)).differentiableAt
  convert hs using 1
  funext y
  simp

theorem differentiableAtComponent {m : ℕ} {φ : Spacetime d → FieldSpace m}
    (hφ : DifferentiableAt ℝ φ x) (a : Fin m) :
    DifferentiableAt ℝ (fun y => φ y a) x := by
  let pr : FieldSpace m →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) a
  exact (pr.hasFDerivAt.comp x hφ.hasFDerivAt).differentiableAt

/-- Continuous linear projection `(u, du) ↦ u a` from `FieldConfig d m`. -/
noncomputable def projField {d m : ℕ} (a : Fin m) : FieldConfig d m →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) a).comp
    (ContinuousLinearMap.fst ℝ (FieldSpace m) (GradSpace d m))

/-- Continuous linear projection `(u, du) ↦ du a μ` from `FieldConfig d m`. -/
noncomputable def projGrad {d m : ℕ} (a : Fin m) (μ : Fin d) : FieldConfig d m →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) μ).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin d → ℝ) a).comp
      (ContinuousLinearMap.snd ℝ (FieldSpace m) (GradSpace d m)))

@[simp] theorem projFieldApply {d m : ℕ} (a : Fin m) (p : FieldConfig d m) :
    projField a p = p.1 a := rfl

@[simp] theorem projGradApply {d m : ℕ} (a : Fin m) (μ : Fin d) (p : FieldConfig d m) :
    projGrad a μ p = p.2 a μ := rfl

theorem pderivZeroAt {f : Spacetime d → ℝ}
    (hf : f = fun _ => 0) : pderiv μ f x = 0 := by
  rw [hf, pderivConst]

end PderivRules

/-! ## 1. Field Lagrangian Derivatives, Euler–Lagrange PDE, and Off-Shell Identity -/

section FieldVariational

variable {d m : ℕ}

/-- Partial derivative `∂ℒ/∂φ_a` evaluated at `(u, du)`. -/
noncomputable def lagFieldDeriv (ℒ : FieldConfig d m → ℝ)
    (u : FieldSpace m) (du : GradSpace d m) (a : Fin m) : ℝ :=
  fderiv ℝ ℒ (u, du) (Pi.single a (1 : ℝ), 0)

/-- Partial derivative `Π_{a,μ} = ∂ℒ/∂(∂_μ φ_a)` evaluated at `(u, du)`. -/
noncomputable def lagGradDeriv (ℒ : FieldConfig d m → ℝ)
    (u : FieldSpace m) (du : GradSpace d m) (a : Fin m) (μ : Fin d) : ℝ :=
  fderiv ℝ ℒ (u, du) (0, Pi.single a (Pi.single μ (1 : ℝ)))

/-- Field polymomentum `Π_{a,μ}(x) = (∂ℒ/∂(∂_μ φ_a))(φ(x), ∂φ(x))`. -/
noncomputable def fieldMomentum (ℒ : FieldConfig d m → ℝ)
    (φ : Spacetime d → FieldSpace m) (x : Spacetime d) (a : Fin m) (μ : Fin d) : ℝ :=
  lagGradDeriv ℒ (φ x) (fieldGrad φ x) a μ

/-- Field Euler–Lagrange expression `E_a(x) = ∂ℒ/∂φ_a - ∑_μ ∂_μ Π_{a,μ}`. -/
noncomputable def fieldEulerLagrangeExpr (ℒ : FieldConfig d m → ℝ)
    (φ : Spacetime d → FieldSpace m) (x : Spacetime d) (a : Fin m) : ℝ :=
  lagFieldDeriv ℒ (φ x) (fieldGrad φ x) a -
    ∑ μ : Fin d, pderiv μ (fun y => fieldMomentum ℒ φ y a μ) x

/-- Field Euler–Lagrange PDE: `∑_μ ∂_μ Π_{a,μ}(x) = (∂ℒ/∂φ_a)(φ(x), ∂φ(x))` everywhere. -/
def SatisfiesFieldEulerLagrange (ℒ : FieldConfig d m → ℝ)
    (φ : Spacetime d → FieldSpace m) : Prop :=
  ∀ (x : Spacetime d) (a : Fin m),
    ∑ μ : Fin d, pderiv μ (fun y => fieldMomentum ℒ φ y a μ) x =
      lagFieldDeriv ℒ (φ x) (fieldGrad φ x) a

theorem fieldEulerLagrangeExprEqZeroOfSatisfies {ℒ : FieldConfig d m → ℝ}
    {φ : Spacetime d → FieldSpace m}
    (hEL : SatisfiesFieldEulerLagrange ℒ φ) (x : Spacetime d) (a : Fin m) :
    fieldEulerLagrangeExpr ℒ φ x a = 0 := by
  unfold fieldEulerLagrangeExpr
  rw [hEL x a, sub_self]

/-- Exact basis decomposition of `fderiv ℝ ℒ (u, du) (δu, δdu)` into `∂ℒ/∂φ_a` and
`∂ℒ/∂(∂_μ φ_a)` components. -/
theorem fderivFieldConfigSplit (ℒ : FieldConfig d m → ℝ)
    (u : FieldSpace m) (du : GradSpace d m)
    (δu : FieldSpace m) (δdu : GradSpace d m) :
    fderiv ℝ ℒ (u, du) (δu, δdu) =
      (∑ a : Fin m, lagFieldDeriv ℒ u du a * δu a) +
      (∑ a : Fin m, ∑ μ : Fin d, lagGradDeriv ℒ u du a μ * δdu a μ) := by
  have h1 : δu = ∑ a : Fin m, δu a • Pi.single a (1 : ℝ) := by
    funext b
    simp [Pi.single_apply]
  have h2 : δdu = ∑ a : Fin m, ∑ μ : Fin d,
      δdu a μ • Pi.single a (Pi.single μ (1 : ℝ)) := by
    funext b ν
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte, Pi.single_apply]
      rw [Finset.sum_eq_single ν]
      · simp
      · intro μ _ hμ; simp [hμ.symm]
      · intro h; exact absurd (Finset.mem_univ ν) h
    · intro a _ ha; simp [ha.symm]
    · intro h; exact absurd (Finset.mem_univ b) h
  have hpair : (δu, δdu) =
      (∑ a : Fin m, δu a • (Pi.single a (1 : ℝ), (0 : GradSpace d m))) +
      (∑ a : Fin m, ∑ μ : Fin d,
        δdu a μ • ((0 : FieldSpace m), Pi.single a (Pi.single μ (1 : ℝ)))) := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero,
        Finset.sum_const_zero, add_zero]
      exact h1
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero,
        Finset.sum_const_zero, zero_add]
      exact h2
  rw [hpair, map_add, map_sum, map_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro a _
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  · apply Finset.sum_congr rfl; intro a _
    rw [map_sum]
    apply Finset.sum_congr rfl; intro μ _
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl

/-- Canonical Noether current `J^μ(x) = ∑_a Π_{a,μ}(x) * δφ_a(x)`. -/
noncomputable def fieldNoetherCurrent (ℒ : FieldConfig d m → ℝ)
    (φ δφ : Spacetime d → FieldSpace m) (x : Spacetime d) (μ : Fin d) : ℝ :=
  ∑ a : Fin m, fieldMomentum ℒ φ x a μ * δφ x a

/-- Infinitesimal variation `δℒ(x) = dℒ(φ(x), ∂φ(x))(δφ(x), ∂(δφ)(x))`. -/
noncomputable def lagVariation (ℒ : FieldConfig d m → ℝ)
    (φ δφ : Spacetime d → FieldSpace m) (x : Spacetime d) : ℝ :=
  fderiv ℝ ℒ (φ x, fieldGrad φ x) (δφ x, fieldGrad δφ x)

/-- **Fundamental Off-Shell Field Variation Identity**:
`δℒ(x) = ∑_a E_a(x) * δφ_a(x) + ∑_μ ∂_μ (∑_a Π_{a,μ}(x) * δφ_a(x))`. -/
theorem fieldVariationEulerLagrangeIdentity (ℒ : FieldConfig d m → ℝ)
    (φ δφ : Spacetime d → FieldSpace m) (x : Spacetime d)
    (hMom : ∀ a μ, DifferentiableAt ℝ (fun y => fieldMomentum ℒ φ y a μ) x)
    (hδφ : ∀ a, DifferentiableAt ℝ (fun y => δφ y a) x) :
    lagVariation ℒ φ δφ x =
      (∑ a : Fin m, fieldEulerLagrangeExpr ℒ φ x a * δφ x a) +
      (∑ μ : Fin d, pderiv μ (fun y => fieldNoetherCurrent ℒ φ δφ y μ) x) := by
  have hDiv :
      ∑ μ : Fin d, pderiv μ (fun y => fieldNoetherCurrent ℒ φ δφ y μ) x =
        (∑ a : Fin m, (∑ μ : Fin d, pderiv μ (fun y => fieldMomentum ℒ φ y a μ) x) * δφ x a) +
        (∑ a : Fin m, ∑ μ : Fin d, fieldMomentum ℒ φ x a μ * fieldGrad δφ x a μ) := by
    calc
      ∑ μ : Fin d, pderiv μ (fun y => ∑ a : Fin m, fieldMomentum ℒ φ y a μ * δφ y a) x
          = ∑ μ : Fin d, ∑ a : Fin m,
              pderiv μ (fun y => fieldMomentum ℒ φ y a μ * δφ y a) x := by
            apply Finset.sum_congr rfl; intro μ _
            exact pderivSum Finset.univ (fun a _ => (hMom a μ).mul (hδφ a))
      _ = ∑ μ : Fin d, ∑ a : Fin m,
            (pderiv μ (fun y => fieldMomentum ℒ φ y a μ) x * δφ x a +
              fieldMomentum ℒ φ x a μ * pderiv μ (fun y => δφ y a) x) := by
            apply Finset.sum_congr rfl; intro μ _
            apply Finset.sum_congr rfl; intro a _
            exact pderivMul (hMom a μ) (hδφ a)
      _ = (∑ μ : Fin d, ∑ a : Fin m,
            pderiv μ (fun y => fieldMomentum ℒ φ y a μ) x * δφ x a) +
          (∑ μ : Fin d, ∑ a : Fin m,
            fieldMomentum ℒ φ x a μ * fieldGrad δφ x a μ) := by
            simp only [Finset.sum_add_distrib, fieldGrad]
      _ = (∑ a : Fin m, ∑ μ : Fin d,
            pderiv μ (fun y => fieldMomentum ℒ φ y a μ) x * δφ x a) +
          (∑ a : Fin m, ∑ μ : Fin d,
            fieldMomentum ℒ φ x a μ * fieldGrad δφ x a μ) := by
            rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
              (f := fun μ a => fieldMomentum ℒ φ x a μ * fieldGrad δφ x a μ)]
      _ = (∑ a : Fin m, (∑ μ : Fin d, pderiv μ (fun y => fieldMomentum ℒ φ y a μ) x) * δφ x a) +
          (∑ a : Fin m, ∑ μ : Fin d,
            fieldMomentum ℒ φ x a μ * fieldGrad δφ x a μ) := by
            congr 1
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.sum_mul]
  rw [hDiv]
  unfold lagVariation
  rw [fderivFieldConfigSplit ℒ (φ x) (fieldGrad φ x) (δφ x) (fieldGrad δφ x)]
  have hEL :
      (∑ a : Fin m, fieldEulerLagrangeExpr ℒ φ x a * δφ x a) +
        (∑ a : Fin m, (∑ μ : Fin d, pderiv μ (fun y => fieldMomentum ℒ φ y a μ) x) * δφ x a) =
      ∑ a : Fin m, lagFieldDeriv ℒ (φ x) (fieldGrad φ x) a * δφ x a := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    unfold fieldEulerLagrangeExpr
    ring
  change (∑ a : Fin m, lagFieldDeriv ℒ (φ x) (fieldGrad φ x) a * δφ x a) +
      (∑ a : Fin m, ∑ μ : Fin d, fieldMomentum ℒ φ x a μ * fieldGrad δφ x a μ) =
    (∑ a : Fin m, fieldEulerLagrangeExpr ℒ φ x a * δφ x a) +
      ((∑ a : Fin m, (∑ μ : Fin d, pderiv μ (fun y => fieldMomentum ℒ φ y a μ) x) * δφ x a) +
        (∑ a : Fin m, ∑ μ : Fin d, fieldMomentum ℒ φ x a μ * fieldGrad δφ x a μ))
  linarith [hEL]

end FieldVariational

/-! ## 2. Field-Theoretic First Noether Theorem -/

section FieldNoetherFirst

variable {d m : ℕ}

/-- **Field-Theoretic First Noether Theorem**:
if `φ` satisfies the field Euler–Lagrange PDE and `δφ` is an exact infinitesimal symmetry
(`δℒ(x) = 0`), then the Noether current `J^μ(x) = ∑_a Π_{a,μ}(x) * δφ_a(x)` is divergence-free:
`∑_μ ∂_μ J^μ(x) = 0` at every `x : Spacetime d`. -/
theorem fieldNoetherFirstTheorem (ℒ : FieldConfig d m → ℝ)
    (φ δφ : Spacetime d → FieldSpace m)
    (hEL : SatisfiesFieldEulerLagrange ℒ φ)
    (hMom : ∀ x a μ, DifferentiableAt ℝ (fun y => fieldMomentum ℒ φ y a μ) x)
    (hδφ : ∀ x a, DifferentiableAt ℝ (fun y => δφ y a) x)
    (hSym : ∀ x, lagVariation ℒ φ δφ x = 0)
    (x : Spacetime d) :
    ∑ μ : Fin d, pderiv μ (fun y => fieldNoetherCurrent ℒ φ δφ y μ) x = 0 := by
  have hId := fieldVariationEulerLagrangeIdentity ℒ φ δφ x (hMom x) (hδφ x)
  have hE0 : ∑ a : Fin m, fieldEulerLagrangeExpr ℒ φ x a * δφ x a = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    rw [fieldEulerLagrangeExprEqZeroOfSatisfies hEL x a, zero_mul]
  rw [hSym x, hE0, zero_add] at hId
  exact hId.symm

/-- **Field-Theoretic First Noether Quasi-Symmetry Theorem**:
if `φ` satisfies the field Euler–Lagrange PDE and `δφ` is a quasi-symmetry with
`δℒ(x) = ∑_μ ∂_μ K^μ(x)`, then the improved Noether current
`J^μ(x) = ∑_a Π_{a,μ}(x) * δφ_a(x) - K^μ(x)` satisfies `∑_μ ∂_μ J^μ(x) = 0` at every `x`. -/
theorem fieldNoetherQuasiSymmetryTheorem (ℒ : FieldConfig d m → ℝ)
    (φ δφ : Spacetime d → FieldSpace m)
    (K : Spacetime d → Fin d → ℝ)
    (hEL : SatisfiesFieldEulerLagrange ℒ φ)
    (hMom : ∀ x a μ, DifferentiableAt ℝ (fun y => fieldMomentum ℒ φ y a μ) x)
    (hδφ : ∀ x a, DifferentiableAt ℝ (fun y => δφ y a) x)
    (hK : ∀ x μ, DifferentiableAt ℝ (fun y => K y μ) x)
    (hQuasiSym : ∀ x, lagVariation ℒ φ δφ x = ∑ μ : Fin d, pderiv μ (fun y => K y μ) x)
    (x : Spacetime d) :
    ∑ μ : Fin d, pderiv μ (fun y => fieldNoetherCurrent ℒ φ δφ y μ - K y μ) x = 0 := by
  have hJdiff : ∀ μ : Fin d, DifferentiableAt ℝ (fun y => fieldNoetherCurrent ℒ φ δφ y μ) x :=
    fun μ => differentiableAtSum Finset.univ (fun a _ => (hMom x a μ).mul (hδφ x a))
  have hSplit :
      ∑ μ : Fin d, pderiv μ (fun y => fieldNoetherCurrent ℒ φ δφ y μ - K y μ) x =
        (∑ μ : Fin d, pderiv μ (fun y => fieldNoetherCurrent ℒ φ δφ y μ) x) -
        (∑ μ : Fin d, pderiv μ (fun y => K y μ) x) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro μ _
    exact pderivSub (hJdiff μ) (hK x μ)
  rw [hSplit]
  have hId := fieldVariationEulerLagrangeIdentity ℒ φ δφ x (hMom x) (hδφ x)
  have hE0 : ∑ a : Fin m, fieldEulerLagrangeExpr ℒ φ x a * δφ x a = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    rw [fieldEulerLagrangeExprEqZeroOfSatisfies hEL x a, zero_mul]
  rw [hQuasiSym x, hE0, zero_add] at hId
  linarith

end FieldNoetherFirst

/-! ## 3. Noether's Second Theorem (Off-Shell Gauge Differential Identity) -/

section FieldNoetherSecond

variable {d m : ℕ}

/-- Linear first-order local gauge variation
`δφ_a(y) = R_a(y) * ε(y) + ∑_μ S_{a,μ}(y) * ∂_μ ε(y)`. -/
noncomputable def gaugeVariation
    (R : Fin m → Spacetime d → ℝ)
    (S : Fin m → Fin d → Spacetime d → ℝ)
    (ε : Spacetime d → ℝ) (y : Spacetime d) (a : Fin m) : ℝ :=
  R a y * ε y + ∑ μ : Fin d, S a μ y * pderiv μ ε y

/-- Expansion of the divergence of `C_μ(y) * ε(y) + ∑_ν D_{μ,ν}(y) * ∂_ν ε(y)` into coefficients
of `ε`, `∂_ν ε`, and `∂_μ ∂_ν ε`. -/
private theorem expandedGaugeDivIdentity
    (A : Spacetime d → ℝ)
    (B C : Fin d → Spacetime d → ℝ)
    (D : Fin d → Fin d → Spacetime d → ℝ)
    (ε : Spacetime d → ℝ) (y : Spacetime d)
    (hC : ∀ μ, DifferentiableAt ℝ (C μ) y)
    (hD : ∀ μ ν, DifferentiableAt ℝ (D μ ν) y)
    (hε : ContDiffAt ℝ 2 ε y) :
    A y * ε y + (∑ ν : Fin d, B ν y * pderiv ν ε y) +
      (∑ μ : Fin d, pderiv μ (fun z => C μ z * ε z + ∑ ν : Fin d, D μ ν z * pderiv ν ε z) y) =
    (A y + ∑ μ : Fin d, pderiv μ (C μ) y) * ε y +
      (∑ ν : Fin d, (B ν y + C ν y + ∑ μ : Fin d, pderiv μ (D μ ν) y) * pderiv ν ε y) +
      (∑ μ : Fin d, ∑ ν : Fin d, D μ ν y * pderiv μ (pderiv ν ε) y) := by
  have hε1 : DifferentiableAt ℝ ε y := hε.differentiableAt (by norm_num)
  have hpε : ∀ ν : Fin d, DifferentiableAt ℝ (pderiv ν ε) y :=
    fun ν => differentiableAtPderivOfContDiffAt hε
  have hTerm : ∀ μ : Fin d,
      pderiv μ (fun z => C μ z * ε z + ∑ ν : Fin d, D μ ν z * pderiv ν ε z) y =
        pderiv μ (C μ) y * ε y + C μ y * pderiv μ ε y +
        (∑ ν : Fin d, pderiv μ (D μ ν) y * pderiv ν ε y) +
        (∑ ν : Fin d, D μ ν y * pderiv μ (pderiv ν ε) y) := by
    intro μ
    have hs : DifferentiableAt ℝ (fun z => ∑ ν : Fin d, D μ ν z * pderiv ν ε z) y :=
      differentiableAtSum Finset.univ (fun ν _ => (hD μ ν).mul (hpε ν))
    have h1 : DifferentiableAt ℝ (fun z => C μ z * ε z) y := (hC μ).mul hε1
    have hps := pderivSum (μ := μ) Finset.univ (f := fun ν z => D μ ν z * pderiv ν ε z)
      (fun ν _ => (hD μ ν).mul (hpε ν))
    rw [pderivAdd h1 hs, pderivMul (hC μ) hε1, hps]
    have hDsum :
        ∑ ν : Fin d, pderiv μ (fun z => D μ ν z * pderiv ν ε z) y =
          (∑ ν : Fin d, pderiv μ (D μ ν) y * pderiv ν ε y) +
          (∑ ν : Fin d, D μ ν y * pderiv μ (pderiv ν ε) y) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro ν _
      exact pderivMul (hD μ ν) (hpε ν)
    rw [hDsum]
    ring
  calc
    A y * ε y + (∑ ν : Fin d, B ν y * pderiv ν ε y) +
        (∑ μ : Fin d, pderiv μ (fun z => C μ z * ε z + ∑ ν : Fin d, D μ ν z * pderiv ν ε z) y)
      = A y * ε y + (∑ ν : Fin d, B ν y * pderiv ν ε y) +
          ((∑ μ : Fin d, pderiv μ (C μ) y * ε y) +
            (∑ μ : Fin d, C μ y * pderiv μ ε y) +
            (∑ μ : Fin d, ∑ ν : Fin d, pderiv μ (D μ ν) y * pderiv ν ε y) +
            (∑ μ : Fin d, ∑ ν : Fin d, D μ ν y * pderiv μ (pderiv ν ε) y)) := by
          congr 1
          calc
            ∑ μ : Fin d, pderiv μ (fun z => C μ z * ε z + ∑ ν : Fin d, D μ ν z * pderiv ν ε z) y
              = ∑ μ : Fin d,
                  (pderiv μ (C μ) y * ε y + C μ y * pderiv μ ε y +
                    (∑ ν : Fin d, pderiv μ (D μ ν) y * pderiv ν ε y) +
                    (∑ ν : Fin d, D μ ν y * pderiv μ (pderiv ν ε) y)) := by
                  apply Finset.sum_congr rfl; intro μ _; exact hTerm μ
            _ = _ := by simp [Finset.sum_add_distrib]
    _ = (A y + ∑ μ : Fin d, pderiv μ (C μ) y) * ε y +
          (∑ ν : Fin d, (B ν y + C ν y + ∑ μ : Fin d, pderiv μ (D μ ν) y) * pderiv ν ε y) +
          (∑ μ : Fin d, ∑ ν : Fin d, D μ ν y * pderiv μ (pderiv ν ε) y) := by
          have h1 : (∑ μ : Fin d, pderiv μ (C μ) y) * ε y =
              ∑ μ : Fin d, pderiv μ (C μ) y * ε y := Finset.sum_mul _ _ _
          have h2 : ∑ μ : Fin d, ∑ ν : Fin d, pderiv μ (D μ ν) y * pderiv ν ε y =
              ∑ ν : Fin d, (∑ μ : Fin d, pderiv μ (D μ ν) y) * pderiv ν ε y := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro ν _
            rw [Finset.sum_mul]
          have h3 : ∑ ν : Fin d, (B ν y + C ν y + ∑ μ : Fin d, pderiv μ (D μ ν) y) * pderiv ν ε y =
              (∑ ν : Fin d, B ν y * pderiv ν ε y) +
              (∑ ν : Fin d, C ν y * pderiv ν ε y) +
              (∑ ν : Fin d, (∑ μ : Fin d, pderiv μ (D μ ν) y) * pderiv ν ε y) := by
            simp only [add_mul, Finset.sum_add_distrib]
          linarith [h1, h2, h3]

/-- **Core Pointwise Test-Polynomial Lemma for Noether's Second Theorem**:
if `A ε + ∑ ν B_ν ∂_ν ε + ∑ μ ∂_μ (C_μ ε + ∑ ν D_{μ,ν} ∂_ν ε) = 0` holds for every smooth
`ε : Spacetime d → ℝ`, then at every point `x`:
1. `A(x) + ∑ μ ∂_μ C_μ(x) = 0`,
2. `B_ρ(x) + C_ρ(x) + ∑ μ ∂_μ D_{μ,ρ}(x) = 0`,
3. `D_{ρ,σ}(x) + D_{σ,ρ}(x) = 0` (exact antisymmetry of `D`!), and
4. `A(x) - ∑ μ ∂_μ B_μ(x) = 0` (with zero assumptions on the symmetric part of `S`). -/
theorem gaugeOperatorIdentityImpliesNoetherSecond
    (A : Spacetime d → ℝ)
    (B C : Fin d → Spacetime d → ℝ)
    (D : Fin d → Fin d → Spacetime d → ℝ)
    (hB : ∀ ν y, DifferentiableAt ℝ (B ν) y)
    (hC : ∀ μ y, DifferentiableAt ℝ (C μ) y)
    (hDC2 : ∀ μ ν y, ContDiffAt ℝ 2 (D μ ν) y)
    (hAll : ∀ (ε : Spacetime d → ℝ), ContDiff ℝ (⊤ : ℕ∞) ε → ∀ y : Spacetime d,
      A y * ε y + (∑ ν : Fin d, B ν y * pderiv ν ε y) +
        (∑ μ : Fin d, pderiv μ (fun z => C μ z * ε z + ∑ ν : Fin d, D μ ν z * pderiv ν ε z) y) = 0) :
    (∀ y, A y + ∑ μ : Fin d, pderiv μ (C μ) y = 0) ∧
    (∀ ρ y, B ρ y + C ρ y + ∑ μ : Fin d, pderiv μ (D μ ρ) y = 0) ∧
    (∀ ρ σ y, D ρ σ y + D σ ρ y = 0) ∧
    (∀ x, A x - ∑ μ : Fin d, pderiv μ (B μ) x = 0) := by
  have hDdiff : ∀ μ ν y, DifferentiableAt ℝ (D μ ν) y :=
    fun μ ν y => (hDC2 μ ν y).differentiableAt (by norm_num)
  have hEq1 : ∀ y, A y + ∑ μ : Fin d, pderiv μ (C μ) y = 0 := by
    intro y
    let ε : Spacetime d → ℝ := fun _ => 1
    have hεS : ContDiff ℝ (⊤ : ℕ∞) ε := contDiff_const
    have h0 := hAll ε hεS y
    have hε2 : ContDiffAt ℝ 2 ε y := hεS.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    rw [expandedGaugeDivIdentity A B C D ε y (fun μ => hC μ y) (fun μ ν => hDdiff μ ν y) hε2] at h0
    have hp1 : ∀ ν : Fin d, pderiv ν ε y = 0 := fun ν => pderivConst 1
    have hp2 : ∀ μ ν : Fin d, pderiv μ (pderiv ν ε) y = 0 := by
      intro μ ν
      have hfun : pderiv ν ε = fun _ => 0 := funext fun z => pderivConst 1
      rw [hfun, pderivConst]
    simpa [ε, hp1, hp2] using h0
  have hEq2 : ∀ ρ y, B ρ y + C ρ y + ∑ μ : Fin d, pderiv μ (D μ ρ) y = 0 := by
    intro ρ y
    let ε : Spacetime d → ℝ := fun z => z ρ - y ρ
    have hεS : ContDiff ℝ (⊤ : ℕ∞) ε :=
      (contDiff_apply ℝ ℝ ρ).sub contDiff_const
    have h0 := hAll ε hεS y
    have hε2 : ContDiffAt ℝ 2 ε y := hεS.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    rw [expandedGaugeDivIdentity A B C D ε y (fun μ => hC μ y) (fun μ ν => hDdiff μ ν y) hε2] at h0
    have hεy : ε y = 0 := by simp [ε]
    have hp1 : ∀ ν : Fin d, pderiv ν ε y = if ρ = ν then 1 else 0 :=
      fun ν => pderivCoordSub ρ y
    have hp2 : ∀ μ ν : Fin d, pderiv μ (pderiv ν ε) y = 0 := by
      intro μ ν
      have hfun : pderiv ν ε = fun _ => if ρ = ν then 1 else 0 :=
        funext fun z => pderivCoordSub ρ y
      rw [hfun, pderivConst]
    simp [hεy, hp1, hp2] at h0
    exact h0
  have hEq3 : ∀ ρ σ y, D ρ σ y + D σ ρ y = 0 := by
    intro ρ σ y
    let ε : Spacetime d → ℝ := fun z => (z ρ - y ρ) * (z σ - y σ)
    have hεS : ContDiff ℝ (⊤ : ℕ∞) ε :=
      ((contDiff_apply ℝ ℝ ρ).sub contDiff_const).mul
        ((contDiff_apply ℝ ℝ σ).sub contDiff_const)
    have h0 := hAll ε hεS y
    have hε2 : ContDiffAt ℝ 2 ε y := hεS.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    rw [expandedGaugeDivIdentity A B C D ε y (fun μ => hC μ y) (fun μ ν => hDdiff μ ν y) hε2] at h0
    have hεy : ε y = 0 := by simp [ε]
    have hp1 : ∀ ν : Fin d, pderiv ν ε y = 0 := by
      intro ν
      simp [ε, pderivCoordSubQuad]
    have hp2 : ∀ μ ν : Fin d, pderiv μ (pderiv ν ε) y =
        (if ρ = ν then 1 else 0) * (if σ = μ then 1 else 0) +
        (if ρ = μ then 1 else 0) * (if σ = ν then 1 else 0) :=
      fun μ ν => pderivTwoCoordSubQuad ρ σ y
    rw [hεy, mul_zero, zero_add] at h0
    have hmid :
        ∑ ν : Fin d, (B ν y + C ν y + ∑ μ : Fin d, pderiv μ (D μ ν) y) * pderiv ν ε y = 0 := by
      simp [hp1]
    rw [hmid, zero_add] at h0
    have hquad :
        ∑ μ : Fin d, ∑ ν : Fin d, D μ ν y * pderiv μ (pderiv ν ε) y =
          D σ ρ y + D ρ σ y := by
      simp only [hp2, mul_add, Finset.sum_add_distrib]
      have hterm1 :
          ∑ μ : Fin d, ∑ ν : Fin d,
            D μ ν y * ((if ρ = ν then (1 : ℝ) else 0) * (if σ = μ then (1 : ℝ) else 0)) =
            D σ ρ y := by
        simp [mul_ite]
      have hterm2 :
          ∑ μ : Fin d, ∑ ν : Fin d,
            D μ ν y * ((if ρ = μ then (1 : ℝ) else 0) * (if σ = ν then (1 : ℝ) else 0)) =
            D ρ σ y := by
        simp [mul_ite]
      rw [hterm1, hterm2]
    rw [hquad] at h0
    linarith
  have hMain : ∀ x, A x - ∑ μ : Fin d, pderiv μ (B μ) x = 0 := by
    intro x
    have h1 := hEq1 x
    have hDiffEq2 : ∀ ρ : Fin d,
        pderiv ρ (B ρ) x + pderiv ρ (C ρ) x +
          ∑ μ : Fin d, pderiv ρ (pderiv μ (D μ ρ)) x = 0 := by
      intro ρ
      have hfun : (fun y => B ρ y + C ρ y + ∑ μ : Fin d, pderiv μ (D μ ρ) y) = fun _ => 0 :=
        funext (hEq2 ρ)
      have hpD : ∀ μ : Fin d, DifferentiableAt ℝ (pderiv μ (D μ ρ)) x :=
        fun μ => differentiableAtPderivOfContDiffAt (hDC2 μ ρ x)
      have hsumD : DifferentiableAt ℝ (fun y => ∑ μ : Fin d, pderiv μ (D μ ρ) y) x :=
        differentiableAtSum Finset.univ (fun μ _ => hpD μ)
      have hzero : pderiv ρ (fun y => B ρ y + C ρ y + ∑ μ : Fin d, pderiv μ (D μ ρ) y) x = 0 := by
        rw [hfun, pderivConst]
      have hBC : DifferentiableAt ℝ (fun y => B ρ y + C ρ y) x := (hB ρ x).add (hC ρ x)
      rw [pderivAdd hBC hsumD, pderivAdd (hB ρ x) (hC ρ x),
        pderivSum Finset.univ (fun μ _ => hpD μ)] at hzero
      exact hzero
    have hSumEq2 :
        (∑ ρ : Fin d, pderiv ρ (B ρ) x) +
        (∑ ρ : Fin d, pderiv ρ (C ρ) x) +
        (∑ ρ : Fin d, ∑ μ : Fin d, pderiv ρ (pderiv μ (D μ ρ)) x) = 0 := by
      have h := Finset.sum_eq_zero (s := Finset.univ) (fun ρ _ => hDiffEq2 ρ)
      simpa [Finset.sum_add_distrib] using h
    have hAntiZero : ∑ ρ : Fin d, ∑ μ : Fin d, pderiv ρ (pderiv μ (D μ ρ)) x = 0 := by
      let T : Fin d → Fin d → Spacetime d → ℝ := fun ρ μ y => D μ ρ y
      exact doubleDivAntisymZero T
        (fun ρ μ y => by have h := hEq3 μ ρ y; simp only [T]; linarith)
        (fun ρ μ => hDC2 μ ρ x)
    linarith [h1, hSumEq2, hAntiZero]
  exact ⟨hEq1, hEq2, hEq3, hMain⟩

/-- **Noether's Second Theorem (Total-Divergence Quasi-Gauge Form)**:
for a local gauge transformation `δφ_a(y) = R_a(y) * ε(y) + ∑_μ S_{a,μ}(y) * ∂_μ ε(y)` whose
Lagrangian variation equals a total divergence
`∑_μ ∂_μ (K0^μ(y) * ε(y) + ∑_ν K1^{μ,ν}(y) * ∂_ν ε(y))` for all smooth `ε : Spacetime d → ℝ`,
the **off-shell** differential identity
`∑_a E_a(x) * R_a(x) - ∑_μ ∂_μ (∑_a E_a(x) * S_{a,μ}(x)) = 0`
holds at every `x : Spacetime d` (without assuming Euler–Lagrange equations!). -/
theorem fieldNoetherSecondQuasiTheorem (ℒ : FieldConfig d m → ℝ)
    (φ : Spacetime d → FieldSpace m)
    (R : Fin m → Spacetime d → ℝ)
    (S : Fin m → Fin d → Spacetime d → ℝ)
    (K0 : Fin d → Spacetime d → ℝ)
    (K1 : Fin d → Fin d → Spacetime d → ℝ)
    (hR : ∀ a y, DifferentiableAt ℝ (R a) y)
    (hS : ∀ a μ y, DifferentiableAt ℝ (S a μ) y)
    (hMom : ∀ a μ y, DifferentiableAt ℝ (fun z => fieldMomentum ℒ φ z a μ) y)
    (hB : ∀ ν y, DifferentiableAt ℝ (fun z => ∑ a : Fin m, fieldEulerLagrangeExpr ℒ φ z a * S a ν z) y)
    (hC : ∀ μ y, DifferentiableAt ℝ (fun z => (∑ a : Fin m, fieldMomentum ℒ φ z a μ * R a z) - K0 μ z) y)
    (hDC2 : ∀ μ ν y, ContDiffAt ℝ 2
      (fun z => (∑ a : Fin m, fieldMomentum ℒ φ z a μ * S a ν z) - K1 μ ν z) y)
    (hK0 : ∀ μ y, DifferentiableAt ℝ (K0 μ) y)
    (hK1 : ∀ μ ν y, DifferentiableAt ℝ (K1 μ ν) y)
    (hGauge : ∀ (ε : Spacetime d → ℝ), ContDiff ℝ (⊤ : ℕ∞) ε → ∀ y : Spacetime d,
      lagVariation ℒ φ (gaugeVariation R S ε) y =
        ∑ μ : Fin d, pderiv μ (fun z => K0 μ z * ε z + ∑ ν : Fin d, K1 μ ν z * pderiv ν ε z) y)
    (x : Spacetime d) :
    (∑ a : Fin m, fieldEulerLagrangeExpr ℒ φ x a * R a x) -
      (∑ μ : Fin d, pderiv μ (fun z => ∑ a : Fin m, fieldEulerLagrangeExpr ℒ φ z a * S a μ z) x) = 0 := by
  let A : Spacetime d → ℝ := fun z => ∑ a : Fin m, fieldEulerLagrangeExpr ℒ φ z a * R a z
  let B : Fin d → Spacetime d → ℝ :=
    fun ν z => ∑ a : Fin m, fieldEulerLagrangeExpr ℒ φ z a * S a ν z
  let C : Fin d → Spacetime d → ℝ :=
    fun μ z => (∑ a : Fin m, fieldMomentum ℒ φ z a μ * R a z) - K0 μ z
  let D : Fin d → Fin d → Spacetime d → ℝ :=
    fun μ ν z => (∑ a : Fin m, fieldMomentum ℒ φ z a μ * S a ν z) - K1 μ ν z
  have hAll : ∀ (ε : Spacetime d → ℝ), ContDiff ℝ (⊤ : ℕ∞) ε → ∀ y : Spacetime d,
      A y * ε y + (∑ ν : Fin d, B ν y * pderiv ν ε y) +
        (∑ μ : Fin d, pderiv μ (fun z => C μ z * ε z + ∑ ν : Fin d, D μ ν z * pderiv ν ε z) y) = 0 := by
    intro ε hεS y
    have hε2 : ContDiffAt ℝ 2 ε y := hεS.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    have hε1 : DifferentiableAt ℝ ε y := hε2.differentiableAt (by norm_num)
    have hpε : ∀ ν : Fin d, DifferentiableAt ℝ (pderiv ν ε) y :=
      fun ν => differentiableAtPderivOfContDiffAt hε2
    have hδφDiff : ∀ a : Fin m, DifferentiableAt ℝ (fun z => gaugeVariation R S ε z a) y :=
      fun a => ((hR a y).mul hε1).add
        (differentiableAtSum Finset.univ (fun ν _ => (hS a ν y).mul (hpε ν)))
    have hId := fieldVariationEulerLagrangeIdentity ℒ φ (gaugeVariation R S ε) y
      (fun a μ => hMom a μ y) hδφDiff
    rw [hGauge ε hεS y] at hId
    have hEsplit :
        ∑ a : Fin m, fieldEulerLagrangeExpr ℒ φ y a * gaugeVariation R S ε y a =
          A y * ε y + ∑ ν : Fin d, B ν y * pderiv ν ε y := by
      simp only [gaugeVariation, mul_add, Finset.sum_add_distrib, Finset.mul_sum, A, B]
      congr 1
      · rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _
        ring
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro ν _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _
        ring
    have hJsplit : ∀ μ z,
        fieldNoetherCurrent ℒ φ (gaugeVariation R S ε) z μ -
          (K0 μ z * ε z + ∑ ν : Fin d, K1 μ ν z * pderiv ν ε z) =
        C μ z * ε z + ∑ ν : Fin d, D μ ν z * pderiv ν ε z := by
      intro μ z
      simp only [fieldNoetherCurrent, gaugeVariation, C, D, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
      have h1 : ∑ a : Fin m, fieldMomentum ℒ φ z a μ * (R a z * ε z) =
          (∑ a : Fin m, fieldMomentum ℒ φ z a μ * R a z) * ε z := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _; ring
      have h2 : ∑ a : Fin m, ∑ ν : Fin d, fieldMomentum ℒ φ z a μ * (S a ν z * pderiv ν ε z) =
          ∑ ν : Fin d, (∑ a : Fin m, fieldMomentum ℒ φ z a μ * S a ν z) * pderiv ν ε z := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro ν _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _; ring
      linarith [h1, h2]
    have hDivSub :
        (∑ μ : Fin d, pderiv μ (fun z => fieldNoetherCurrent ℒ φ (gaugeVariation R S ε) z μ) y) -
        (∑ μ : Fin d, pderiv μ (fun z => K0 μ z * ε z + ∑ ν : Fin d, K1 μ ν z * pderiv ν ε z) y) =
        ∑ μ : Fin d, pderiv μ (fun z => C μ z * ε z + ∑ ν : Fin d, D μ ν z * pderiv ν ε z) y := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro μ _
      have hJμ : DifferentiableAt ℝ (fun z => fieldNoetherCurrent ℒ φ (gaugeVariation R S ε) z μ) y :=
        differentiableAtSum Finset.univ (fun a _ => (hMom a μ y).mul (hδφDiff a))
      have hKμ : DifferentiableAt ℝ (fun z => K0 μ z * ε z + ∑ ν : Fin d, K1 μ ν z * pderiv ν ε z) y :=
        ((hK0 μ y).mul hε1).add
          (differentiableAtSum Finset.univ (fun ν _ => (hK1 μ ν y).mul (hpε ν)))
      rw [← pderivSub hJμ hKμ]
      exact pderivCongrLocally (funext fun z => hJsplit μ z)
    linarith [hId, hEsplit, hDivSub]
  exact (gaugeOperatorIdentityImpliesNoetherSecond A B C D hB hC hDC2 hAll).2.2.2 x

/-- **Noether's Second Theorem (Exact Gauge-Invariance Form)**:
if the local gauge transformation `δφ_a(y) = R_a(y) * ε(y) + ∑_μ S_{a,μ}(y) * ∂_μ ε(y)` satisfies
`δℒ(y) = 0` for all smooth gauge functions `ε : Spacetime d → ℝ`, then at every `x : Spacetime d`
the **off-shell** differential identity
`∑_a E_a(x) * R_a(x) - ∑_μ ∂_μ (∑_a E_a(x) * S_{a,μ}(x)) = 0` holds without assuming any field
equations. -/
theorem fieldNoetherSecondTheorem (ℒ : FieldConfig d m → ℝ)
    (φ : Spacetime d → FieldSpace m)
    (R : Fin m → Spacetime d → ℝ)
    (S : Fin m → Fin d → Spacetime d → ℝ)
    (hR : ∀ a y, DifferentiableAt ℝ (R a) y)
    (hS : ∀ a μ y, DifferentiableAt ℝ (S a μ) y)
    (hMom : ∀ a μ y, DifferentiableAt ℝ (fun z => fieldMomentum ℒ φ z a μ) y)
    (hB : ∀ ν y, DifferentiableAt ℝ (fun z => ∑ a : Fin m, fieldEulerLagrangeExpr ℒ φ z a * S a ν z) y)
    (hC : ∀ μ y, DifferentiableAt ℝ (fun z => ∑ a : Fin m, fieldMomentum ℒ φ z a μ * R a z) y)
    (hDC2 : ∀ μ ν y, ContDiffAt ℝ 2 (fun z => ∑ a : Fin m, fieldMomentum ℒ φ z a μ * S a ν z) y)
    (hGauge : ∀ (ε : Spacetime d → ℝ), ContDiff ℝ (⊤ : ℕ∞) ε → ∀ y : Spacetime d,
      lagVariation ℒ φ (gaugeVariation R S ε) y = 0)
    (x : Spacetime d) :
    (∑ a : Fin m, fieldEulerLagrangeExpr ℒ φ x a * R a x) -
      (∑ μ : Fin d, pderiv μ (fun z => ∑ a : Fin m, fieldEulerLagrangeExpr ℒ φ z a * S a μ z) x) = 0 :=
  fieldNoetherSecondQuasiTheorem ℒ φ R S (fun _ _ => 0) (fun _ _ _ => 0)
    hR hS hMom hB
    (fun μ y => by simpa using hC μ y)
    (fun μ ν y => by simpa using hDC2 μ ν y)
    (fun _ _ => differentiableAt_const 0)
    (fun _ _ _ => differentiableAt_const 0)
    (fun ε hεS y => by
      rw [hGauge ε hεS y]
      symm
      apply Finset.sum_eq_zero; intro μ _
      simp [pderivConst])
    x

end FieldNoetherSecond

/-! ## 4. Concrete Physical Instances & Proca Counterexample -/

section U1ScalarField

variable {d : ℕ}

/-- Two-component real scalar field Lagrangian with `U(1)`-invariant potential:
`ℒ(φ, ∂φ) = ½ ∑_μ ((∂_μ φ₀)² + (∂_μ φ₁)²) - V(φ₀² + φ₁²)`. -/
noncomputable def u1ScalarLagrangian (V : ℝ → ℝ) (p : FieldConfig d 2) : ℝ :=
  (1 / 2 : ℝ) * (∑ μ : Fin d, ((p.2 0 μ) ^ 2 + (p.2 1 μ) ^ 2)) -
    V ((p.1 0) ^ 2 + (p.1 1) ^ 2)

/-- Infinitesimal `U(1)` rotation generator `δφ₀ = -φ₁`, `δφ₁ = φ₀`. -/
noncomputable def u1Generator (φ : Spacetime d → FieldSpace 2) (x : Spacetime d) : FieldSpace 2 :=
  ![-(φ x 1), φ x 0]

/-- Exact Fréchet derivative of `u1ScalarLagrangian V`. -/
theorem hasFDerivAtU1ScalarLagrangian (V : ℝ → ℝ) (u : FieldSpace 2) (du : GradSpace d 2)
    (hV : DifferentiableAt ℝ V ((u 0) ^ 2 + (u 1) ^ 2)) :
    HasFDerivAt (u1ScalarLagrangian V)
      ((∑ μ : Fin d, (du 0 μ • projGrad (d := d) (m := 2) 0 μ +
          du 1 μ • projGrad (d := d) (m := 2) 1 μ)) -
        (2 * deriv V ((u 0) ^ 2 + (u 1) ^ 2)) •
          (u 0 • projField (d := d) (m := 2) 0 + u 1 • projField (d := d) (m := 2) 1))
      (u, du) := by
  have hGradComp : ∀ (a : Fin 2) (μ : Fin d),
      HasFDerivAt (fun p : FieldConfig d 2 => (p.2 a μ) ^ 2)
        ((2 * du a μ) • projGrad a μ) (u, du) := by
    intro a μ
    have hL : HasFDerivAt (fun p : FieldConfig d 2 => p.2 a μ) (projGrad a μ) (u, du) :=
      (projGrad a μ).hasFDerivAt
    convert (hasDerivAt_pow 2 (du a μ)).comp_hasFDerivAt (u, du) hL using 1
    simp [pow_one]
  have hKinSum :
      HasFDerivAt (fun p : FieldConfig d 2 => ∑ μ : Fin d, ((p.2 0 μ) ^ 2 + (p.2 1 μ) ^ 2))
        (∑ μ : Fin d, ((2 * du 0 μ) • projGrad 0 μ + (2 * du 1 μ) • projGrad 1 μ))
        (u, du) := by
    have hs := HasFDerivAt.sum (fun μ (_ : μ ∈ (Finset.univ : Finset (Fin d))) =>
      (hGradComp 0 μ).add (hGradComp 1 μ))
    convert hs using 1
    funext p
    simp
  have hKin :
      HasFDerivAt (fun p : FieldConfig d 2 =>
          (1 / 2 : ℝ) * ∑ μ : Fin d, ((p.2 0 μ) ^ 2 + (p.2 1 μ) ^ 2))
        (∑ μ : Fin d, (du 0 μ • projGrad 0 μ + du 1 μ • projGrad 1 μ))
        (u, du) := by
    convert hKinSum.const_mul (1 / 2 : ℝ) using 1
    apply ContinuousLinearMap.ext
    rintro ⟨dq, ddu⟩
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, projGradApply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro μ _
    ring
  have hFieldComp : ∀ a : Fin 2,
      HasFDerivAt (fun p : FieldConfig d 2 => (p.1 a) ^ 2)
        ((2 * u a) • projField a) (u, du) := by
    intro a
    have hL : HasFDerivAt (fun p : FieldConfig d 2 => p.1 a) (projField a) (u, du) :=
      (projField a).hasFDerivAt
    convert (hasDerivAt_pow 2 (u a)).comp_hasFDerivAt (u, du) hL using 1
    simp [pow_one]
  have hArg :
      HasFDerivAt (fun p : FieldConfig d 2 => (p.1 0) ^ 2 + (p.1 1) ^ 2)
        ((2 * u 0) • projField 0 + (2 * u 1) • projField 1) (u, du) :=
    (hFieldComp 0).add (hFieldComp 1)
  have hPot :
      HasFDerivAt (fun p : FieldConfig d 2 => V ((p.1 0) ^ 2 + (p.1 1) ^ 2))
        ((2 * deriv V ((u 0) ^ 2 + (u 1) ^ 2)) •
          (u 0 • projField 0 + u 1 • projField 1)) (u, du) := by
    convert hV.hasDerivAt.comp_hasFDerivAt (u, du) hArg using 1
    apply ContinuousLinearMap.ext
    rintro ⟨dq, ddu⟩
    simp [smul_eq_mul]
    ring
  exact hKin.sub hPot

theorem fieldMomentumU1Scalar (V : ℝ → ℝ) (φ : Spacetime d → FieldSpace 2)
    (x : Spacetime d) (a : Fin 2) (μ : Fin d)
    (hV : DifferentiableAt ℝ V ((φ x 0) ^ 2 + (φ x 1) ^ 2)) :
    fieldMomentum (u1ScalarLagrangian V) φ x a μ = fieldGrad φ x a μ := by
  unfold fieldMomentum lagGradDeriv
  rw [(hasFDerivAtU1ScalarLagrangian V (φ x) (fieldGrad φ x) hV).fderiv]
  fin_cases a <;> simp [Pi.single_apply]

/-- **`U(1)` Global Current Conservation** (derived directly from `fieldNoetherFirstTheorem`):
for a 2-component real scalar field with `ℒ = ½ ∑_μ ((∂_μ φ₀)² + (∂_μ φ₁)²) - V(φ₀² + φ₁²)`,
any Euler–Lagrange solution satisfies the continuity equation
`∑_μ ∂_μ (φ₁ ∂_μ φ₀ - φ₀ ∂_μ φ₁) = 0` (and equivalently `∑_μ ∂_μ (φ₀ ∂_μ φ₁ - φ₁ ∂_μ φ₀) = 0`). -/
theorem u1GlobalCurrentConserved (V : ℝ → ℝ) (φ : Spacetime d → FieldSpace 2)
    (hV : Differentiable ℝ V)
    (hφ : ∀ x a, DifferentiableAt ℝ (fun y => φ y a) x)
    (hφ2 : ∀ x a μ, DifferentiableAt ℝ (fun y => fieldGrad φ y a μ) x)
    (hEL : SatisfiesFieldEulerLagrange (u1ScalarLagrangian V) φ)
    (x : Spacetime d) :
    ∑ μ : Fin d, pderiv μ (fun y =>
      φ y 1 * pderiv μ (fun z => φ z 0) y - φ y 0 * pderiv μ (fun z => φ z 1) y) x = 0 := by
  have hMom : ∀ y a μ, DifferentiableAt ℝ (fun z => fieldMomentum (u1ScalarLagrangian V) φ z a μ) y := by
    intro y a μ
    have heq : (fun z => fieldMomentum (u1ScalarLagrangian V) φ z a μ) =
        fun z => fieldGrad φ z a μ :=
      funext fun z => fieldMomentumU1Scalar V φ z a μ (hV _)
    rw [heq]
    exact hφ2 y a μ
  have hδφ : ∀ y a, DifferentiableAt ℝ (fun z => u1Generator φ z a) y := by
    intro y a
    fin_cases a
    · simpa [u1Generator] using (hφ y 1).neg
    · simpa [u1Generator] using hφ y 0
  have hSym : ∀ y, lagVariation (u1ScalarLagrangian V) φ (u1Generator φ) y = 0 := by
    intro y
    unfold lagVariation
    rw [(hasFDerivAtU1ScalarLagrangian V (φ y) (fieldGrad φ y) (hV _)).fderiv]
    have hg0 : ∀ μ, fieldGrad (u1Generator φ) y 0 μ = -fieldGrad φ y 1 μ := by
      intro μ
      simp only [fieldGrad, u1Generator, Matrix.cons_val_zero]
      exact pderivNeg
    have hg1 : ∀ μ, fieldGrad (u1Generator φ) y 1 μ = fieldGrad φ y 0 μ := by
      intro μ
      simp [fieldGrad, u1Generator]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      projGradApply, projFieldApply, smul_eq_mul,
      u1Generator, Matrix.cons_val_zero, Matrix.cons_val_one, hg0, hg1]
    have hKin0 : ∑ μ : Fin d,
        (fieldGrad φ y 0 μ * -fieldGrad φ y 1 μ +
          fieldGrad φ y 1 μ * fieldGrad φ y 0 μ) = 0 := by
      apply Finset.sum_eq_zero; intro μ _; ring
    rw [hKin0]
    ring
  have hFirst := fieldNoetherFirstTheorem (u1ScalarLagrangian V) φ (u1Generator φ)
    hEL hMom hδφ hSym x
  have hCurEq : ∀ y μ,
      fieldNoetherCurrent (u1ScalarLagrangian V) φ (u1Generator φ) y μ =
        -(φ y 1 * pderiv μ (fun z => φ z 0) y - φ y 0 * pderiv μ (fun z => φ z 1) y) := by
    intro y μ
    unfold fieldNoetherCurrent
    rw [Fin.sum_univ_two,
      fieldMomentumU1Scalar V φ y 0 μ (hV _),
      fieldMomentumU1Scalar V φ y 1 μ (hV _)]
    simp only [fieldGrad, u1Generator, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hNegDiv :
      ∑ μ : Fin d, pderiv μ (fun y =>
        -(φ y 1 * pderiv μ (fun z => φ z 0) y - φ y 0 * pderiv μ (fun z => φ z 1) y)) x = 0 := by
    simpa [hCurEq] using hFirst
  have hPull :
      ∑ μ : Fin d, pderiv μ (fun y =>
        -(φ y 1 * pderiv μ (fun z => φ z 0) y - φ y 0 * pderiv μ (fun z => φ z 1) y)) x =
      -(∑ μ : Fin d, pderiv μ (fun y =>
        φ y 1 * pderiv μ (fun z => φ z 0) y - φ y 0 * pderiv μ (fun z => φ z 1) y) x) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro μ _
    exact pderivNeg
  linarith [hNegDiv, hPull]

end U1ScalarField

section MaxwellAndProca

variable {d : ℕ}

/-- Abelian electromagnetic field strength tensor `F_{μν}(x) = ∂_μ A_ν(x) - ∂_ν A_μ(x)`. -/
noncomputable def maxwellFieldStrength (A : Spacetime d → FieldSpace d)
    (x : Spacetime d) (μ ν : Fin d) : ℝ :=
  pderiv μ (fun y => A y ν) x - pderiv ν (fun y => A y μ) x

theorem maxwellFieldStrengthAntisym (A : Spacetime d → FieldSpace d)
    (x : Spacetime d) (μ ν : Fin d) :
    maxwellFieldStrength A x μ ν = -maxwellFieldStrength A x ν μ := by
  unfold maxwellFieldStrength
  ring

/-- Abelian gauge invariance of `F_{μν}` under `A_μ ↦ A_μ + ∂_μ ε` for any `C²` gauge function `ε`. -/
theorem maxwellFieldStrengthGaugeInvariant (A : Spacetime d → FieldSpace d)
    (ε : Spacetime d → ℝ) (x : Spacetime d) (μ ν : Fin d)
    (hA : ∀ ρ, DifferentiableAt ℝ (fun y => A y ρ) x)
    (hε : ContDiffAt ℝ 2 ε x) :
    maxwellFieldStrength (fun y ρ => A y ρ + pderiv ρ ε y) x μ ν =
      maxwellFieldStrength A x μ ν := by
  unfold maxwellFieldStrength
  have hpε : ∀ ρ, DifferentiableAt ℝ (pderiv ρ ε) x :=
    fun ρ => differentiableAtPderivOfContDiffAt hε
  rw [pderivAdd (hA ν) (hpε ν), pderivAdd (hA μ) (hpε μ), pderivComm hε]
  ring

/-- Abelian Maxwell Lagrangian density `ℒ = -(1/4) ∑_{μ,ν} F_{μν}²` (Euclidean signature). -/
noncomputable def maxwellLagrangian (d : ℕ) (p : FieldConfig d d) : ℝ :=
  -(1 / 4 : ℝ) * ∑ μ : Fin d, ∑ ν : Fin d, (p.2 ν μ - p.2 μ ν) ^ 2

/-- Exact Fréchet derivative of `maxwellLagrangian d`. -/
theorem hasFDerivAtMaxwellLagrangian (u : FieldSpace d) (du : GradSpace d d) :
    HasFDerivAt (maxwellLagrangian d)
      (-(1 / 2 : ℝ) • ∑ μ : Fin d, ∑ ν : Fin d,
        (du ν μ - du μ ν) • (projGrad ν μ - projGrad μ ν))
      (u, du) := by
  have hPair : ∀ μ ν : Fin d,
      HasFDerivAt (fun p : FieldConfig d d => (p.2 ν μ - p.2 μ ν) ^ 2)
        ((2 * (du ν μ - du μ ν)) • (projGrad ν μ - projGrad μ ν))
        (u, du) := by
    intro μ ν
    have hL : HasFDerivAt (fun p : FieldConfig d d => p.2 ν μ - p.2 μ ν)
        (projGrad ν μ - projGrad μ ν) (u, du) :=
      (projGrad ν μ - projGrad μ ν).hasFDerivAt
    convert (hasDerivAt_pow 2 (du ν μ - du μ ν)).comp_hasFDerivAt (u, du) hL using 1
    simp [pow_one]
  have hSum :
      HasFDerivAt (fun p : FieldConfig d d => ∑ μ : Fin d, ∑ ν : Fin d, (p.2 ν μ - p.2 μ ν) ^ 2)
        (∑ μ : Fin d, ∑ ν : Fin d, (2 * (du ν μ - du μ ν)) • (projGrad ν μ - projGrad μ ν))
        (u, du) := by
    have hs := HasFDerivAt.sum (fun μ (_ : μ ∈ (Finset.univ : Finset (Fin d))) =>
      HasFDerivAt.sum (fun ν (_ : ν ∈ (Finset.univ : Finset (Fin d))) => hPair μ ν))
    convert hs using 1
    funext p
    simp
  convert hSum.const_mul (-(1 / 4 : ℝ)) using 1
  apply ContinuousLinearMap.ext
  rintro ⟨dq, ddu⟩
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.sub_apply, projGradApply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro μ _
  apply Finset.sum_congr rfl; intro ν _
  ring

theorem fieldMomentumMaxwell (A : Spacetime d → FieldSpace d)
    (x : Spacetime d) (a ρ : Fin d) :
    fieldMomentum (maxwellLagrangian d) A x a ρ = maxwellFieldStrength A x a ρ := by
  unfold fieldMomentum lagGradDeriv
  rw [(hasFDerivAtMaxwellLagrangian (A x) (fieldGrad A x)).fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.sub_apply, projGradApply, smul_eq_mul, Pi.single_apply]
  have hsingle : ∀ (c r s t : Fin d),
      (if c = r then (Pi.single s (1 : ℝ) : Fin d → ℝ) else 0) t =
        if c = r then (if t = s then (1 : ℝ) else 0) else 0 := by
    intro c r s t; by_cases h : c = r <;> simp [h, Pi.single_apply]
  simp only [hsingle]
  have h1 :
      ∑ μ : Fin d, ∑ ν : Fin d,
        (fieldGrad A x ν μ - fieldGrad A x μ ν) *
          (if ν = a then (if μ = ρ then (1 : ℝ) else 0) else 0) =
        fieldGrad A x a ρ - fieldGrad A x ρ a := by
    simp [mul_ite]
  have h2 :
      ∑ μ : Fin d, ∑ ν : Fin d,
        (fieldGrad A x ν μ - fieldGrad A x μ ν) *
          (if μ = a then (if ν = ρ then (1 : ℝ) else 0) else 0) =
        fieldGrad A x ρ a - fieldGrad A x a ρ := by
    simp [mul_ite]
  have hsplit :
      ∑ μ : Fin d, ∑ ν : Fin d,
        (fieldGrad A x ν μ - fieldGrad A x μ ν) *
          ((if ν = a then if μ = ρ then (1 : ℝ) else 0 else 0) -
           (if μ = a then if ν = ρ then (1 : ℝ) else 0 else 0)) =
        (∑ μ : Fin d, ∑ ν : Fin d,
          (fieldGrad A x ν μ - fieldGrad A x μ ν) *
            (if ν = a then if μ = ρ then (1 : ℝ) else 0 else 0)) -
        (∑ μ : Fin d, ∑ ν : Fin d,
          (fieldGrad A x ν μ - fieldGrad A x μ ν) *
            (if μ = a then if ν = ρ then (1 : ℝ) else 0 else 0)) := by
    simp [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit, h1, h2]
  unfold fieldGrad maxwellFieldStrength
  ring

theorem lagFieldDerivMaxwell (u : FieldSpace d) (du : GradSpace d d) (a : Fin d) :
    lagFieldDeriv (maxwellLagrangian d) u du a = 0 := by
  unfold lagFieldDeriv
  rw [(hasFDerivAtMaxwellLagrangian u du).fderiv]
  simp

/-- **Maxwell Off-Shell Noether Second Identity** (derived directly from
`fieldNoetherSecondTheorem` with `R_a = 0`, `S_{a,μ} = δ_{a,μ}`):
for any `C³` Abelian gauge potential `A : Spacetime d → Fin d → ℝ`, the field strength
`F_{μν} = ∂_μ A_ν - ∂_ν A_μ` satisfies the off-shell identity
`∑_μ ∂_μ (∑_ν ∂_ν F_{μν}) = 0` at every `x : Spacetime d`. -/
theorem maxwellGaugeNoetherSecondIdentity (A : Spacetime d → FieldSpace d)
    (hA : ∀ ν, ContDiff ℝ 3 (fun y => A y ν))
    (x : Spacetime d) :
    ∑ μ : Fin d, pderiv μ (fun y => ∑ ν : Fin d, pderiv ν (fun z => maxwellFieldStrength A z μ ν) y) x = 0 := by
  have hFC2 : ∀ μ ν y, ContDiffAt ℝ 2 (fun z => maxwellFieldStrength A z μ ν) y := by
    intro μ ν y
    have h1 : ContDiff ℝ 2 (pderiv μ (fun z => A z ν)) := by
      have hfd : ContDiff ℝ 2 (fderiv ℝ (fun z => A z ν)) :=
        (hA ν).fderiv_right (by norm_num)
      exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single μ (1 : ℝ))).contDiff.comp hfd
    have h2 : ContDiff ℝ 2 (pderiv ν (fun z => A z μ)) := by
      have hfd : ContDiff ℝ 2 (fderiv ℝ (fun z => A z μ)) :=
        (hA μ).fderiv_right (by norm_num)
      exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single ν (1 : ℝ))).contDiff.comp hfd
    exact (h1.sub h2).contDiffAt
  have hMomEq : ∀ a μ, (fun z => fieldMomentum (maxwellLagrangian d) A z a μ) =
      fun z => maxwellFieldStrength A z a μ :=
    fun a μ => funext fun z => fieldMomentumMaxwell A z a μ
  let R : Fin d → Spacetime d → ℝ := fun _ _ => 0
  let S : Fin d → Fin d → Spacetime d → ℝ := fun a μ _ => if a = μ then 1 else 0
  have hELexpr : ∀ a z, fieldEulerLagrangeExpr (maxwellLagrangian d) A z a =
      -∑ ν : Fin d, pderiv ν (fun w => maxwellFieldStrength A w a ν) z := by
    intro a z
    unfold fieldEulerLagrangeExpr
    rw [lagFieldDerivMaxwell]
    simp only [hMomEq, zero_sub]
  have hB : ∀ ν y, DifferentiableAt ℝ
      (fun z => ∑ a : Fin d, fieldEulerLagrangeExpr (maxwellLagrangian d) A z a * S a ν z) y := by
    intro ν y
    have heq : (fun z => ∑ a : Fin d, fieldEulerLagrangeExpr (maxwellLagrangian d) A z a * S a ν z) =
        fun z => -∑ ρ : Fin d, pderiv ρ (fun w => maxwellFieldStrength A w ν ρ) z := by
      funext z
      simp [S, hELexpr]
    rw [heq]
    exact (differentiableAtSum Finset.univ
      (fun ρ _ => differentiableAtPderivOfContDiffAt (hFC2 ν ρ y))).neg
  have hDC2 : ∀ μ ν y, ContDiffAt ℝ 2
      (fun z => ∑ a : Fin d, fieldMomentum (maxwellLagrangian d) A z a μ * S a ν z) y := by
    intro μ ν y
    have heq : (fun z => ∑ a : Fin d, fieldMomentum (maxwellLagrangian d) A z a μ * S a ν z) =
        fun z => maxwellFieldStrength A z ν μ := by
      funext z
      simp [S, fieldMomentumMaxwell]
    rw [heq]
    exact hFC2 ν μ y
  have hGauge : ∀ (ε : Spacetime d → ℝ), ContDiff ℝ (⊤ : ℕ∞) ε → ∀ y : Spacetime d,
      lagVariation (maxwellLagrangian d) A (gaugeVariation R S ε) y = 0 := by
    intro ε hεS y
    have hε2 : ContDiffAt ℝ 2 ε y := hεS.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    unfold lagVariation
    rw [(hasFDerivAtMaxwellLagrangian (A y) (fieldGrad A y)).fderiv]
    have hGV : ∀ a, (fun z => gaugeVariation R S ε z a) = pderiv a ε := by
      intro a; funext z; simp [gaugeVariation, R, S]
    have hfg : ∀ a μ, fieldGrad (gaugeVariation R S ε) y a μ =
        pderiv μ (pderiv a ε) y := by
      intro a μ; unfold fieldGrad; rw [hGV a]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.sub_apply, projGradApply, smul_eq_mul, hfg]
    have hSymm : ∀ μ ν : Fin d, pderiv μ (pderiv ν ε) y - pderiv ν (pderiv μ ε) y = 0 := by
      intro μ ν
      rw [pderivComm hε2, sub_self]
    simp [hSymm]
  have hNoether2 := fieldNoetherSecondTheorem (maxwellLagrangian d) A R S
    (fun _ _ => differentiableAt_const 0)
    (fun _ _ _ => differentiableAt_const _)
    (fun a μ y => by rw [hMomEq]; exact (hFC2 a μ y).differentiableAt (by norm_num))
    hB
    (fun _ _ => by simp [R])
    hDC2
    hGauge
    x
  have hSimp :
      (∑ μ : Fin d, pderiv μ (fun z => ∑ a : Fin d, fieldEulerLagrangeExpr (maxwellLagrangian d) A z a * S a μ z) x) =
      -(∑ μ : Fin d, pderiv μ (fun y => ∑ ν : Fin d, pderiv ν (fun z => maxwellFieldStrength A z μ ν) y) x) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro μ _
    have heq : (fun z => ∑ a : Fin d, fieldEulerLagrangeExpr (maxwellLagrangian d) A z a * S a μ z) =
        fun z => -∑ ν : Fin d, pderiv ν (fun w => maxwellFieldStrength A w μ ν) z := by
      funext z
      simp [S, hELexpr]
    rw [heq, pderivNeg]
  have hR0 : ∑ a : Fin d, fieldEulerLagrangeExpr (maxwellLagrangian d) A x a * R a x = 0 := by
    simp [R]
  rw [hR0, zero_sub, hSimp, neg_neg] at hNoether2
  exact hNoether2

/-- Proca Lagrangian density: Maxwell kinetic term plus photon mass term `(m² / 2) ∑_μ A_μ²`. -/
noncomputable def procaLagrangian (d : ℕ) (m : ℝ) (p : FieldConfig d d) : ℝ :=
  maxwellLagrangian d p + (m ^ 2 / 2) * ∑ μ : Fin d, (p.1 μ) ^ 2

/-- Exact Fréchet derivative of `procaLagrangian d m`. -/
theorem hasFDerivAtProcaLagrangian (m : ℝ) (u : FieldSpace d) (du : GradSpace d d) :
    HasFDerivAt (procaLagrangian d m)
      ((-(1 / 2 : ℝ) • ∑ μ : Fin d, ∑ ν : Fin d,
          (du ν μ - du μ ν) • (projGrad ν μ - projGrad μ ν)) +
        m ^ 2 • ∑ μ : Fin d, u μ • projField μ)
      (u, du) := by
  have hSq : ∀ μ : Fin d,
      HasFDerivAt (fun p : FieldConfig d d => (p.1 μ) ^ 2)
        ((2 * u μ) • projField μ) (u, du) := by
    intro μ
    have hL : HasFDerivAt (fun p : FieldConfig d d => p.1 μ) (projField μ) (u, du) :=
      (projField μ).hasFDerivAt
    convert (hasDerivAt_pow 2 (u μ)).comp_hasFDerivAt (u, du) hL using 1
    simp [pow_one]
  have hMassSum :
      HasFDerivAt (fun p : FieldConfig d d => ∑ μ : Fin d, (p.1 μ) ^ 2)
        (∑ μ : Fin d, (2 * u μ) • projField μ) (u, du) := by
    have hs := HasFDerivAt.sum (fun μ (_ : μ ∈ (Finset.univ : Finset (Fin d))) => hSq μ)
    convert hs using 1
    funext p
    simp
  have hMass :
      HasFDerivAt (fun p : FieldConfig d d => (m ^ 2 / 2) * ∑ μ : Fin d, (p.1 μ) ^ 2)
        (m ^ 2 • ∑ μ : Fin d, u μ • projField μ) (u, du) := by
    convert hMassSum.const_mul (m ^ 2 / 2) using 1
    apply ContinuousLinearMap.ext
    rintro ⟨dq, ddu⟩
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
      projFieldApply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro μ _
    ring
  exact (hasFDerivAtMaxwellLagrangian u du).add hMass

/-- **Proca Mass Counterexample (`procaMassTermBreaksGaugeSymmetry`)**:
for any `d > 0` and nonzero mass `m ≠ 0`, there exist explicit smooth `A : Spacetime d → Fin d → ℝ`,
smooth `ε : Spacetime d → ℝ`, and `x : Spacetime d` such that under the local gauge transformation
`δA_μ = ∂_μ ε`:
1. the infinitesimal variation of `procaLagrangian d m` is nonzero (`δℒ = m² ≠ 0`), and
2. the finite gauge transformation `A'_μ = A_μ + ∂_μ ε` strictly changes `procaLagrangian d m`
   (`ℒ(A') ≠ ℒ(A)`). -/
theorem procaMassTermBreaksGaugeSymmetry (hd : 0 < d) (m : ℝ) (hm : m ≠ 0) :
    ∃ (A : Spacetime d → FieldSpace d) (ε : Spacetime d → ℝ) (x : Spacetime d),
      ContDiff ℝ (⊤ : ℕ∞) ε ∧
      (∀ μ, ContDiff ℝ (⊤ : ℕ∞) (fun y => A y μ)) ∧
      lagVariation (procaLagrangian d m) A (fun y μ => pderiv μ ε y) x ≠ 0 ∧
      procaLagrangian d m (fun μ => A x μ + pderiv μ ε x,
          fieldGrad (fun y μ => A y μ + pderiv μ ε y) x) ≠
        procaLagrangian d m (A x, fieldGrad A x) := by
  let μ₀ : Fin d := ⟨0, hd⟩
  let A : Spacetime d → FieldSpace d := fun _ μ => if μ = μ₀ then 1 else 0
  let ε : Spacetime d → ℝ := fun y => y μ₀
  let x : Spacetime d := 0
  refine ⟨A, ε, x, contDiff_apply ℝ ℝ μ₀, fun _ => contDiff_const, ?_, ?_⟩
  · have hgradA : ∀ μ ν, fieldGrad A x μ ν = 0 := fun _ _ => pderivConst _
    have hpε : ∀ μ, pderiv μ ε x = if μ₀ = μ then 1 else 0 := fun μ => pderivCoord μ₀
    have hgradδA : ∀ μ ν, fieldGrad (fun y ρ => pderiv ρ ε y) x μ ν = 0 := by
      intro μ ν
      unfold fieldGrad
      have hfun : (fun y : Spacetime d => pderiv μ ε y) = fun _ => if μ₀ = μ then 1 else 0 :=
        funext fun y => pderivCoord μ₀
      rw [hfun, pderivConst]
    unfold lagVariation
    rw [(hasFDerivAtProcaLagrangian m (A x) (fieldGrad A x)).fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply, ContinuousLinearMap.sub_apply,
      projGradApply, projFieldApply,
      smul_eq_mul, hgradA, hgradδA, sub_self, Finset.sum_const_zero,
      mul_zero, zero_add, A, hpε]
    have hSum : ∑ μ : Fin d, (if μ = μ₀ then (1 : ℝ) else 0) * (if μ₀ = μ then 1 else 0) = 1 := by
      simp
    rw [hSum, mul_one]
    exact pow_ne_zero 2 hm
  · have hpε : ∀ y μ, pderiv μ ε y = if μ₀ = μ then 1 else 0 := fun y μ => pderivCoord μ₀
    have hgradA : fieldGrad A x = 0 := by funext μ ν; exact pderivConst _
    have hgradA' : fieldGrad (fun y μ => A y μ + pderiv μ ε y) x = 0 := by
      funext μ ν
      unfold fieldGrad
      have hfun : (fun y : Spacetime d => A y μ + pderiv μ ε y) =
          fun _ => (if μ = μ₀ then 1 else 0) + (if μ₀ = μ then 1 else 0) :=
        funext fun y => by simp [A, hpε]
      rw [hfun, pderivConst]
      rfl
    have hMax0 : maxwellLagrangian d (A x, 0) = 0 := by simp [maxwellLagrangian]
    have hMax1 : maxwellLagrangian d (fun μ => A x μ + pderiv μ ε x, 0) = 0 := by
      simp [maxwellLagrangian]
    rw [hgradA, hgradA']
    unfold procaLagrangian
    rw [hMax0, hMax1, zero_add, zero_add]
    have hS0 : ∑ μ : Fin d, (A x μ) ^ 2 = 1 := by
      have hsq : ∀ μ : Fin d, (A x μ) ^ 2 = if μ = μ₀ then (1 : ℝ) else 0 := by
        intro μ; by_cases h : μ = μ₀ <;> simp [A, h]
      simp [hsq]
    have hS1 : ∑ μ : Fin d, (A x μ + pderiv μ ε x) ^ 2 = 4 := by
      have hsq : ∀ μ : Fin d, (A x μ + pderiv μ ε x) ^ 2 = if μ = μ₀ then (4 : ℝ) else 0 := by
        intro μ
        by_cases h : μ = μ₀
        · simp [A, hpε, h]; norm_num
        · simp [A, hpε, h, Ne.symm h]
      simp [hsq]
    rw [hS0, hS1]
    intro hEq
    have hm2 : m ^ 2 = 0 := by linarith
    exact pow_ne_zero 2 hm hm2

end MaxwellAndProca

end Dao.Analysis.Dynamics.FieldNoether
