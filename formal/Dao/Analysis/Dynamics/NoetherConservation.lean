import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Smooth Noether Conservation Theorem

**Main theorem.** `noetherFirstTheorem`: for a Lagrangian on any real normed space `Q`, the Euler–Lagrange equations plus infinitesimal invariance imply zero derivative and constancy of `noetherCharge` for all `t : ℝ`.

Proved inside this model:
1. **General Normed-Space Lagrangian Formulation & Noether's Theorem**:
   - Partial Fréchet derivatives `partialPosDeriv` and `partialVelDeriv` derived directly from
     `fderiv ℝ L (q, v)`, paired with the exact splitting lemma `fderivPairSplit`.
   - `conjugateMomentum L q t : StrongDual ℝ Q`, `noetherCharge L q ξ t : ℝ`, and the
     Euler–Lagrange predicate `SatisfiesEulerLagrange L q` in dual-pairing form.
   - `noetherFirstTheorem`: for any real normed space `Q`, Euler–Lagrange plus infinitesimal
     invariance `fderiv ℝ L (q t, deriv q t) (ξ t, deriv ξ t) = 0` implies
     `HasDerivAt (noetherCharge L q ξ) 0 t` and hence `noetherCharge L q ξ t = noetherCharge L q ξ 0`
     for all `t : ℝ` (via `is_const_of_deriv_eq_zero`).
   - `infinitesimalInvarianceOfFamily` and `noetherFirstTheoremFromFamily`: derive the
     infinitesimal invariance hypothesis directly from a one-parameter family of variations
     `Φ : ℝ → ℝ → Q` leaving `L` invariant.
   - `noetherGaugeQuasiSymmetryTheorem` and `noetherQuasiSymmetryTheorem`: quasi-symmetry
     extensions where `dL(q, q̇)(ξ, ξ̇)` equals a total time derivative `G'(t)` (respectively
     `d/dt F(q(t))`), proving conservation of `noetherCharge L q ξ t - G t` (respectively
     `noetherCharge L q ξ t - F (q t)`) for all `t : ℝ`.
2. **Smooth Manifold Curve Conservation**:
   - `manifoldCurveConservation`: for a `ModelWithCorners ℝ E H` manifold `M`, a
     manifold-differentiable curve `γ : ℝ → M`, and a manifold-differentiable observable
     `f : M → ℝ`, vanishing of `mfderiv I 𝓘(ℝ, ℝ) f (γ t)` along the tangent velocity
     `mfderiv 𝓘(ℝ, ℝ) I γ t 1` yields `HasDerivAt (f ∘ γ) 0 t` and hence `f (γ t) = f (γ 0)`
     for all `t : ℝ`.
   - `manifoldCurveConservationOfContMDiff`: `C¹` (`IsManifold I 1 M`, `ContMDiff`) corollary.
3. **Canonical Classical Physics Instances** (all derived from Part 1):
   - `translationSymmetryConservesMomentum`: on any real `InnerProductSpace ℝ Q`, translation
     invariance `V (q + s • a) = V q` for `L(q, v) = (m / 2) * ‖v‖^2 - V q` implies
     `m * ⟪deriv q t, a⟫` is constant for all `t : ℝ`.
   - `rotationSymmetryConservesAngularMomentum`: on `EuclideanSpace ℝ (Fin 2)` with central
     potential `L(q, v) = (m / 2) * ‖v‖^2 - U (‖q‖^2)`, angular momentum
     `m * (q t 0 * deriv q t 1 - q t 1 * deriv q t 0)` is constant for all `t : ℝ`.
   - `autonomousLagrangianConservesEnergy`: on any real normed space `Q`, an autonomous
     Lagrangian `L(q, v)` conserves the Hamiltonian/energy
     `energyFunctional L q t = conjugateMomentum L q t (deriv q t) - L (q t, deriv q t)`
     for all `t : ℝ`.
4. **Broken-Symmetry Counterexample**:
   - `brokenSymmetryNonConserved`: for `L(x, v) = (m / 2) * v^2 - g * x` with `m > 0` and
     `g ≠ 0`, the explicit trajectory `q(t) = -(g / (2 * m)) * t^2` satisfies Euler–Lagrange,
     breaks translation symmetry, and has strictly non-constant momentum `p(t) = -g * t`
     (`p 1 ≠ p 0`).

External assumptions & scope:
- Rank-1 Mathlib module (`Dao.Analysis.Dynamics`).
- Does not claim that any empirical physical system satisfies a given Lagrangian or symmetry.
-/

namespace Dao.Analysis.Dynamics.NoetherConservation

open scoped Manifold RealInnerProductSpace

/-! ## 0. Constancy From Vanishing Derivative -/

/-- A real-valued function with zero derivative everywhere on `ℝ` is constant. -/
theorem constOfHasDerivAtZero {f : ℝ → ℝ} (hf : ∀ t : ℝ, HasDerivAt f 0 t) (t : ℝ) :
    f t = f 0 := by
  have hDiff : Differentiable ℝ f := fun s => (hf s).differentiableAt
  have hDerivZero : ∀ s : ℝ, deriv f s = 0 := fun s => (hf s).deriv
  exact is_const_of_deriv_eq_zero hDiff hDerivZero t 0

/-! ## 1. General Normed-Space Lagrangian Mechanics & Noether's Theorem -/

section NormedSpaceNoether

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Partial Fréchet derivative of `L : Q × Q → ℝ` with respect to the position argument `q`. -/
noncomputable def partialPosDeriv (L : Q × Q → ℝ) (q v : Q) : StrongDual ℝ Q :=
  (fderiv ℝ L (q, v)).comp (ContinuousLinearMap.inl ℝ Q Q)

/-- Partial Fréchet derivative of `L : Q × Q → ℝ` with respect to the velocity argument `v`. -/
noncomputable def partialVelDeriv (L : Q × Q → ℝ) (q v : Q) : StrongDual ℝ Q :=
  (fderiv ℝ L (q, v)).comp (ContinuousLinearMap.inr ℝ Q Q)

/-- Exact splitting of the total Fréchet derivative of `L` into position and velocity parts. -/
theorem fderivPairSplit (L : Q × Q → ℝ) (q v δq δv : Q) :
    fderiv ℝ L (q, v) (δq, δv) = partialPosDeriv L q v δq + partialVelDeriv L q v δv := by
  have hsplit : (δq, δv) = (δq, (0 : Q)) + ((0 : Q), δv) := by
    ext <;> simp
  conv_lhs => rw [hsplit]
  rw [map_add]
  rfl

/-- Conjugate momentum covector `p(t) = (∂L/∂v)(q(t), q̇(t)) ∈ Q*` along a curve `q : ℝ → Q`. -/
noncomputable def conjugateMomentum (L : Q × Q → ℝ) (q : ℝ → Q) (t : ℝ) : StrongDual ℝ Q :=
  partialVelDeriv L (q t) (deriv q t)

/-- Noether charge `J(t) = p(t)(ξ(t))` pairing the conjugate momentum with an infinitesimal
generator `ξ : ℝ → Q`. -/
noncomputable def noetherCharge (L : Q × Q → ℝ) (q ξ : ℝ → Q) (t : ℝ) : ℝ :=
  conjugateMomentum L q t (ξ t)

/-- Euler–Lagrange equation along `q : ℝ → Q` in exact dual-space form:
`d/dt (∂L/∂v)(q(t), q̇(t)) = (∂L/∂q)(q(t), q̇(t))` at every `t : ℝ`. -/
def SatisfiesEulerLagrange (L : Q × Q → ℝ) (q : ℝ → Q) : Prop :=
  ∀ t : ℝ, HasDerivAt (conjugateMomentum L q) (partialPosDeriv L (q t) (deriv q t)) t

/-- Pointwise vanishing derivative of the Noether charge under Euler–Lagrange dynamics and
infinitesimal symmetry invariance. -/
theorem hasDerivAtNoetherChargeZero (L : Q × Q → ℝ) (q ξ : ℝ → Q)
    (hEL : SatisfiesEulerLagrange L q)
    (hξ : ∀ t : ℝ, HasDerivAt ξ (deriv ξ t) t)
    (hInv : ∀ t : ℝ, fderiv ℝ L (q t, deriv q t) (ξ t, deriv ξ t) = 0)
    (t : ℝ) :
    HasDerivAt (noetherCharge L q ξ) 0 t := by
  have hprod :
      HasDerivAt (noetherCharge L q ξ)
        (partialPosDeriv L (q t) (deriv q t) (ξ t) + conjugateMomentum L q t (deriv ξ t)) t :=
    (hEL t).clm_apply (hξ t)
  have hval :
      partialPosDeriv L (q t) (deriv q t) (ξ t) + conjugateMomentum L q t (deriv ξ t) = 0 := by
    change partialPosDeriv L (q t) (deriv q t) (ξ t) +
      partialVelDeriv L (q t) (deriv q t) (deriv ξ t) = 0
    rw [← fderivPairSplit L (q t) (deriv q t) (ξ t) (deriv ξ t)]
    exact hInv t
  simpa [hval] using hprod

/-- **Noether's First Theorem** on an arbitrary real normed space `Q`:
if `q : ℝ → Q` satisfies Euler–Lagrange and `ξ : ℝ → Q` is an infinitesimal symmetry with
`dL(q(t), q̇(t))(ξ(t), ξ̇(t)) = 0` for all `t`, then the Noether charge
`J(t) = (∂L/∂v)(q(t), q̇(t))(ξ(t))` has derivative `0` everywhere and satisfies `J(t) = J(0)`
for all `t : ℝ`. -/
theorem noetherFirstTheorem (L : Q × Q → ℝ) (q ξ : ℝ → Q)
    (hEL : SatisfiesEulerLagrange L q)
    (hξ : ∀ t : ℝ, HasDerivAt ξ (deriv ξ t) t)
    (hInv : ∀ t : ℝ, fderiv ℝ L (q t, deriv q t) (ξ t, deriv ξ t) = 0) :
    (∀ t : ℝ, HasDerivAt (noetherCharge L q ξ) 0 t) ∧
    (∀ t : ℝ, noetherCharge L q ξ t = noetherCharge L q ξ 0) := by
  have hderiv := hasDerivAtNoetherChargeZero L q ξ hEL hξ hInv
  exact ⟨hderiv, fun t => constOfHasDerivAtZero hderiv t⟩

/-- Derives the infinitesimal symmetry identity `dL(q(t), q̇(t))(ξ(t), ξ̇(t)) = 0` from a
one-parameter variation family `Φ : ℝ → ℝ → Q` with `Φ 0 t = q t` leaving `L` invariant. -/
theorem infinitesimalInvarianceOfFamily (L : Q × Q → ℝ) (q ξ : ℝ → Q) (Φ : ℝ → ℝ → Q)
    (t : ℝ)
    (hL : DifferentiableAt ℝ L (q t, deriv q t))
    (hΦ0 : Φ 0 = q)
    (hVarPos : HasDerivAt (fun s => Φ s t) (ξ t) 0)
    (hVarVel : HasDerivAt (fun s => deriv (Φ s) t) (deriv ξ t) 0)
    (hFamilyInv : ∀ s : ℝ, L (Φ s t, deriv (Φ s) t) = L (q t, deriv q t)) :
    fderiv ℝ L (q t, deriv q t) (ξ t, deriv ξ t) = 0 := by
  have hPair : HasDerivAt (fun s => (Φ s t, deriv (Φ s) t)) (ξ t, deriv ξ t) 0 :=
    hVarPos.prodMk hVarVel
  have hEq0 : (Φ 0 t, deriv (Φ 0) t) = (q t, deriv q t) := by
    simp [hΦ0]
  have hComp :
      HasDerivAt (fun s => L (Φ s t, deriv (Φ s) t))
        (fderiv ℝ L (q t, deriv q t) (ξ t, deriv ξ t)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 hL.hasFDerivAt hPair hEq0.symm
  have hConst : HasDerivAt (fun s => L (Φ s t, deriv (Φ s) t)) 0 0 := by
    have heq : (fun s => L (Φ s t, deriv (Φ s) t)) = fun _ => L (q t, deriv q t) :=
      funext hFamilyInv
    rw [heq]
    exact hasDerivAt_const 0 (L (q t, deriv q t))
  exact hComp.unique hConst

/-- **Noether's First Theorem (One-Parameter Family Form)** on an arbitrary real normed space `Q`. -/
theorem noetherFirstTheoremFromFamily (L : Q × Q → ℝ) (q ξ : ℝ → Q) (Φ : ℝ → ℝ → Q)
    (hL : ∀ t : ℝ, DifferentiableAt ℝ L (q t, deriv q t))
    (hEL : SatisfiesEulerLagrange L q)
    (hξ : ∀ t : ℝ, HasDerivAt ξ (deriv ξ t) t)
    (hΦ0 : Φ 0 = q)
    (hVarPos : ∀ t : ℝ, HasDerivAt (fun s => Φ s t) (ξ t) 0)
    (hVarVel : ∀ t : ℝ, HasDerivAt (fun s => deriv (Φ s) t) (deriv ξ t) 0)
    (hFamilyInv : ∀ s t : ℝ, L (Φ s t, deriv (Φ s) t) = L (q t, deriv q t)) :
    (∀ t : ℝ, HasDerivAt (noetherCharge L q ξ) 0 t) ∧
    (∀ t : ℝ, noetherCharge L q ξ t = noetherCharge L q ξ 0) :=
  noetherFirstTheorem L q ξ hEL hξ fun t =>
    infinitesimalInvarianceOfFamily L q ξ Φ t (hL t) hΦ0 (hVarPos t) (hVarVel t)
      (fun s => hFamilyInv s t)

/-- **Noether Quasi-Symmetry Theorem (General Gauge Form)**:
if `dL(q(t), q̇(t))(ξ(t), ξ̇(t)) = G'(t)` along an Euler–Lagrange trajectory `q`, then
`J(t) - G(t)` has derivative `0` everywhere and is conserved for all `t : ℝ`. -/
theorem noetherGaugeQuasiSymmetryTheorem (L : Q × Q → ℝ) (q ξ : ℝ → Q) (G gDeriv : ℝ → ℝ)
    (hEL : SatisfiesEulerLagrange L q)
    (hξ : ∀ t : ℝ, HasDerivAt ξ (deriv ξ t) t)
    (hG : ∀ t : ℝ, HasDerivAt G (gDeriv t) t)
    (hQuasiInv : ∀ t : ℝ, fderiv ℝ L (q t, deriv q t) (ξ t, deriv ξ t) = gDeriv t) :
    (∀ t : ℝ, HasDerivAt (fun τ => noetherCharge L q ξ τ - G τ) 0 t) ∧
    (∀ t : ℝ, noetherCharge L q ξ t - G t = noetherCharge L q ξ 0 - G 0) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun τ => noetherCharge L q ξ τ - G τ) 0 t := by
    intro t
    have hJ :
        HasDerivAt (noetherCharge L q ξ)
          (partialPosDeriv L (q t) (deriv q t) (ξ t) + conjugateMomentum L q t (deriv ξ t)) t :=
      (hEL t).clm_apply (hξ t)
    have hval :
        partialPosDeriv L (q t) (deriv q t) (ξ t) + conjugateMomentum L q t (deriv ξ t) =
          gDeriv t := by
      change partialPosDeriv L (q t) (deriv q t) (ξ t) +
        partialVelDeriv L (q t) (deriv q t) (deriv ξ t) = gDeriv t
      rw [← fderivPairSplit L (q t) (deriv q t) (ξ t) (deriv ξ t)]
      exact hQuasiInv t
    have hJ' : HasDerivAt (noetherCharge L q ξ) (gDeriv t) t := by
      simpa [hval] using hJ
    simpa [sub_self] using hJ'.sub (hG t)
  exact ⟨hderiv, fun t => constOfHasDerivAtZero hderiv t⟩

/-- **Noether Quasi-Symmetry Theorem (Boundary Potential Form)**:
if the infinitesimal variation of `L` equals the total time derivative `d/dt F(q(t))` of a
differentiable potential `F : Q → ℝ`, then `J(t) - F(q(t))` has derivative `0` everywhere and
satisfies `J(t) - F(q(t)) = J(0) - F(q(0))` for all `t : ℝ`. -/
theorem noetherQuasiSymmetryTheorem (L : Q × Q → ℝ) (q ξ : ℝ → Q) (F : Q → ℝ)
    (hEL : SatisfiesEulerLagrange L q)
    (hξ : ∀ t : ℝ, HasDerivAt ξ (deriv ξ t) t)
    (hq : ∀ t : ℝ, HasDerivAt q (deriv q t) t)
    (hF : ∀ t : ℝ, DifferentiableAt ℝ F (q t))
    (hQuasiInv :
      ∀ t : ℝ, fderiv ℝ L (q t, deriv q t) (ξ t, deriv ξ t) = fderiv ℝ F (q t) (deriv q t)) :
    (∀ t : ℝ, HasDerivAt (fun τ => noetherCharge L q ξ τ - F (q τ)) 0 t) ∧
    (∀ t : ℝ, noetherCharge L q ξ t - F (q t) = noetherCharge L q ξ 0 - F (q 0)) :=
  noetherGaugeQuasiSymmetryTheorem L q ξ
    (fun t => F (q t))
    (fun t => fderiv ℝ F (q t) (deriv q t))
    hEL hξ
    (fun t => (hF t).hasFDerivAt.comp_hasDerivAt t (hq t))
    hQuasiInv

end NormedSpaceNoether

/-! ## 2. Smooth Manifold Curve Conservation -/

section ManifoldConservation

/-- **Manifold Curve Conservation**:
on a smooth manifold modeled on `I : ModelWithCorners ℝ E H`, if `γ : ℝ → M` is a
manifold-differentiable curve and `f : M → ℝ` is a manifold-differentiable observable whose
manifold derivative `mfderiv I 𝓘(ℝ, ℝ) f (γ t)` vanishes along the tangent velocity vector
`mfderiv 𝓘(ℝ, ℝ) I γ t 1` at every `t : ℝ`, then `HasDerivAt (f ∘ γ) 0 t` and
`f (γ t) = f (γ 0)` for all `t : ℝ`. -/
theorem manifoldCurveConservation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (γ : ℝ → M) (f : M → ℝ)
    (hγ : MDifferentiable 𝓘(ℝ, ℝ) I γ)
    (hf : MDifferentiable I 𝓘(ℝ, ℝ) f)
    (hZero : ∀ t : ℝ, mfderiv I 𝓘(ℝ, ℝ) f (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = 0) :
    (∀ t : ℝ, HasDerivAt (f ∘ γ) 0 t) ∧
    (∀ t : ℝ, f (γ t) = f (γ 0)) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (f ∘ γ) 0 t := by
    intro t
    have hCompMDiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ γ) t :=
      (hf (γ t)).comp t (hγ t)
    have hHasFDeriv : HasFDerivAt (f ∘ γ) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ γ) t) t :=
      (hasMFDerivAt_iff_hasFDerivAt).mp hCompMDiff.hasMFDerivAt
    have hHasDeriv : HasDerivAt (f ∘ γ) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ γ) t (1 : ℝ)) t :=
      hHasFDeriv.hasDerivAt
    have hEvalZero : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ γ) t (1 : ℝ) = 0 := by
      rw [mfderiv_comp_apply t (hf (γ t)) (hγ t) (1 : ℝ)]
      exact hZero t
    rwa [hEvalZero] at hHasDeriv
  exact ⟨hderiv, fun t => constOfHasDerivAtZero hderiv t⟩

/-- `C¹` manifold corollary deriving `MDifferentiable` hypotheses from `ContMDiff` regularity on
an `IsManifold I 1 M` manifold. -/
theorem manifoldCurveConservationOfContMDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (γ : ℝ → M) (f : M → ℝ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    (hZero : ∀ t : ℝ, mfderiv I 𝓘(ℝ, ℝ) f (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = 0) :
    (∀ t : ℝ, HasDerivAt (f ∘ γ) 0 t) ∧
    (∀ t : ℝ, f (γ t) = f (γ 0)) :=
  manifoldCurveConservation I γ f
    (hγ.mdifferentiable one_ne_zero)
    (hf.mdifferentiable one_ne_zero)
    hZero

end ManifoldConservation

/-! ## 3. Canonical Classical Physics Instances -/

section MechanicalLagrangian

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- Standard mechanical Lagrangian `L(q, v) = (m / 2) * ‖v‖^2 - V(q)` on a real inner product
space `Q`. -/
noncomputable def mechanicalLagrangian (m : ℝ) (V : Q → ℝ) (p : Q × Q) : ℝ :=
  (m / 2) * ‖p.2‖ ^ 2 - V p.1

/-- Fréchet derivative of the squared norm `v ↦ ‖v‖^2` on a real inner product space is
`w ↦ 2 * ⟪v, w⟫`. -/
theorem hasFDerivAtNormSq (v : Q) :
    HasFDerivAt (fun x : Q => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ v) v := by
  have hInner :
      HasFDerivAt (fun x : Q => @inner ℝ Q _ x x)
        (innerSL ℝ v + innerSL ℝ v) v := by
    have h := (hasFDerivAt_id v).inner ℝ (hasFDerivAt_id v)
    convert h using 1
    ext w
    simp [real_inner_comm]
  have hEqFun : (fun x : Q => ‖x‖ ^ 2) = fun x : Q => @inner ℝ Q _ x x := by
    funext x
    exact (real_inner_self_eq_norm_sq x).symm
  rw [hEqFun]
  convert hInner using 1
  ext w
  simp [two_mul]

/-- Exact Fréchet derivative of `mechanicalLagrangian m V` at `(q, v)`. -/
theorem hasFDerivAtMechanicalLagrangian (m : ℝ) (V : Q → ℝ) (q v : Q)
    (hV : DifferentiableAt ℝ V q) :
    HasFDerivAt (mechanicalLagrangian m V)
      ((m • innerSL ℝ v).comp (ContinuousLinearMap.snd ℝ Q Q) -
        (fderiv ℝ V q).comp (ContinuousLinearMap.fst ℝ Q Q))
      (q, v) := by
  have hKin :
      HasFDerivAt (fun p : Q × Q => (m / 2) * ‖p.2‖ ^ 2)
        ((m • innerSL ℝ v).comp (ContinuousLinearMap.snd ℝ Q Q)) (q, v) := by
    have hSnd : HasFDerivAt (fun p : Q × Q => p.2) (ContinuousLinearMap.snd ℝ Q Q) (q, v) :=
      ContinuousLinearMap.snd ℝ Q Q |>.hasFDerivAt
    have hNorm :
        HasFDerivAt (fun p : Q × Q => ‖p.2‖ ^ 2)
          (((2 : ℝ) • innerSL ℝ v).comp (ContinuousLinearMap.snd ℝ Q Q)) (q, v) :=
      HasFDerivAt.comp (f := fun p : Q × Q => p.2) (g := fun x : Q => ‖x‖ ^ 2)
        (q, v) (hasFDerivAtNormSq v) hSnd
    convert hNorm.const_mul (m / 2) using 1
    apply ContinuousLinearMap.ext
    rintro ⟨dq, dv⟩
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hPot :
      HasFDerivAt (fun p : Q × Q => V p.1)
        ((fderiv ℝ V q).comp (ContinuousLinearMap.fst ℝ Q Q)) (q, v) :=
    hV.hasFDerivAt.comp (q, v) (ContinuousLinearMap.fst ℝ Q Q |>.hasFDerivAt)
  exact hKin.sub hPot

/-- Exact velocity partial derivative `(∂L/∂v)(q, v)(w) = m * ⟪v, w⟫` for a mechanical
Lagrangian. -/
theorem partialVelDerivMechanical (m : ℝ) (V : Q → ℝ) (q v w : Q)
    (hV : DifferentiableAt ℝ V q) :
    partialVelDeriv (mechanicalLagrangian m V) q v w = m * ⟪v, w⟫ := by
  unfold partialVelDeriv
  rw [(hasFDerivAtMechanicalLagrangian m V q v hV).fderiv]
  simp

/-- Exact position partial derivative `(∂L/∂q)(q, v)(w) = -dV(q)(w)` for a mechanical
Lagrangian. -/
theorem partialPosDerivMechanical (m : ℝ) (V : Q → ℝ) (q v w : Q)
    (hV : DifferentiableAt ℝ V q) :
    partialPosDeriv (mechanicalLagrangian m V) q v w = -fderiv ℝ V q w := by
  unfold partialPosDeriv
  rw [(hasFDerivAtMechanicalLagrangian m V q v hV).fderiv]
  simp

/-- Directional derivative of a translation-invariant potential `V` along `a` vanishes. -/
theorem directionalDerivZeroOfShiftInv (V : Q → ℝ) (q a : Q)
    (hV : DifferentiableAt ℝ V q)
    (hVInv : ∀ s : ℝ, V (q + s • a) = V q) :
    fderiv ℝ V q a = 0 := by
  have hLine : HasDerivAt (fun s : ℝ => q + s • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add q
  have hComp : HasDerivAt (fun s : ℝ => V (q + s • a)) (fderiv ℝ V q a) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 hV.hasFDerivAt hLine (by simp)
  have hConst : HasDerivAt (fun s : ℝ => V (q + s • a)) 0 0 := by
    have heq : (fun s : ℝ => V (q + s • a)) = fun _ => V q := funext hVInv
    rw [heq]
    exact hasDerivAt_const 0 (V q)
  exact hComp.unique hConst

/-- **Translation Symmetry Conserves Linear Momentum** (derived from `noetherFirstTheorem`):
for `L(q, v) = (m / 2) * ‖v‖^2 - V(q)` on any real inner product space `Q`, if
`V(q + s • a) = V(q)` for all `q : Q` and `s : ℝ`, then along any Euler–Lagrange trajectory
`q : ℝ → Q`, the linear momentum component `m * ⟪deriv q t, a⟫` is constant for all `t : ℝ`. -/
theorem translationSymmetryConservesMomentum (m : ℝ) (V : Q → ℝ) (a : Q) (q : ℝ → Q)
    (hV : Differentiable ℝ V)
    (hVInv : ∀ (x : Q) (s : ℝ), V (x + s • a) = V x)
    (hEL : SatisfiesEulerLagrange (mechanicalLagrangian m V) q) :
    (∀ t : ℝ, HasDerivAt (fun τ => m * ⟪deriv q τ, a⟫) 0 t) ∧
    (∀ t : ℝ, m * ⟪deriv q t, a⟫ = m * ⟪deriv q 0, a⟫) := by
  have hNoether := noetherFirstTheorem (mechanicalLagrangian m V) q (fun _ => a) hEL
    (fun t => by simpa [deriv_const] using hasDerivAt_const t a)
    (fun t => by
      rw [fderivPairSplit,
        partialPosDerivMechanical m V (q t) (deriv q t) a (hV (q t)),
        partialVelDerivMechanical m V (q t) (deriv q t) (deriv (fun _ : ℝ => a) t) (hV (q t))]
      simp [deriv_const, directionalDerivZeroOfShiftInv V (q t) a (hV (q t)) (hVInv (q t))])
  have hChargeEq :
      noetherCharge (mechanicalLagrangian m V) q (fun _ => a) =
        fun τ => m * ⟪deriv q τ, a⟫ := by
    funext τ
    exact partialVelDerivMechanical m V (q τ) (deriv q τ) a (hV (q τ))
  simpa [hChargeEq] using hNoether

end MechanicalLagrangian

section PlanarRotation

/-- Euclidean plane `ℝ²` equipped with its standard inner product and Euclidean norm. -/
abbrev Plane2D : Type := EuclideanSpace ℝ (Fin 2)

/-- Linear infinitesimal rotation generator `(x, y) ↦ (-y, x)` on `Plane2D`. -/
noncomputable def rotGen2DLinear : Plane2D →ₗ[ℝ] Plane2D where
  toFun p := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(p 1), p 0]
  map_add' p q := by
    ext i
    fin_cases i <;> (simp [Matrix.cons_val_zero, Matrix.cons_val_one]; try ring)
  map_smul' c p := by
    ext i
    fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Continuous linear infinitesimal rotation generator `(x, y) ↦ (-y, x)` on `Plane2D`. -/
noncomputable def rotGen2D : Plane2D →L[ℝ] Plane2D :=
  rotGen2DLinear.toContinuousLinearMap

@[simp] theorem rotGen2DApplyZero (p : Plane2D) : rotGen2D p 0 = -(p 1) := by
  simp [rotGen2D, rotGen2DLinear]

@[simp] theorem rotGen2DApplyOne (p : Plane2D) : rotGen2D p 1 = p 0 := by
  simp [rotGen2D, rotGen2DLinear]

/-- The rotation generator is skew-symmetric: `⟪p, rotGen2D p⟫ = 0`. -/
theorem innerRotGen2DSelf (p : Plane2D) : ⟪p, rotGen2D p⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, rotGen2DApplyZero, rotGen2DApplyOne]
  ring

/-- Inner product with the rotation generator gives the 2D cross product `q₀ v₁ - q₁ v₀`. -/
theorem innerRotGen2DEq (q v : Plane2D) :
    ⟪v, rotGen2D q⟫ = q 0 * v 1 - q 1 * v 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, rotGen2DApplyZero, rotGen2DApplyOne]
  ring

/-- Central potential `q ↦ U(‖q‖²)` on `Plane2D`. -/
noncomputable def centralPotential (U : ℝ → ℝ) (q : Plane2D) : ℝ :=
  U (‖q‖ ^ 2)

/-- 2D angular momentum `m * (q₀ v₁ - q₁ v₀)` along a planar trajectory `q : ℝ → Plane2D`. -/
noncomputable def angularMomentum2D (m : ℝ) (q : ℝ → Plane2D) (t : ℝ) : ℝ :=
  m * (q t 0 * deriv q t 1 - q t 1 * deriv q t 0)

/-- **Rotation Symmetry Conserves 2D Angular Momentum** (derived from `noetherFirstTheorem`):
for a central-potential Lagrangian `L(q, v) = (m / 2) * ‖v‖^2 - U(‖q‖^2)` on `Plane2D`, any
Euler–Lagrange trajectory `q : ℝ → Plane2D` conserves angular momentum
`m * (q t 0 * deriv q t 1 - q t 1 * deriv q t 0)` for all `t : ℝ`. -/
theorem rotationSymmetryConservesAngularMomentum (m : ℝ) (U : ℝ → ℝ) (q : ℝ → Plane2D)
    (hU : Differentiable ℝ U)
    (hq : ∀ t : ℝ, HasDerivAt q (deriv q t) t)
    (hEL : SatisfiesEulerLagrange (mechanicalLagrangian m (centralPotential U)) q) :
    (∀ t : ℝ, HasDerivAt (angularMomentum2D m q) 0 t) ∧
    (∀ t : ℝ, angularMomentum2D m q t = angularMomentum2D m q 0) := by
  let ξ : ℝ → Plane2D := fun t => rotGen2D (q t)
  have hPotDiff : ∀ x : Plane2D, DifferentiableAt ℝ (centralPotential U) x := fun x =>
    (hU (‖x‖ ^ 2)).comp x (hasFDerivAtNormSq x).differentiableAt
  have hξ : ∀ t : ℝ, HasDerivAt ξ (rotGen2D (deriv q t)) t := fun t =>
    rotGen2D.hasFDerivAt.comp_hasDerivAt t (hq t)
  have hξDerivEq : ∀ t : ℝ, deriv ξ t = rotGen2D (deriv q t) := fun t => (hξ t).deriv
  have hNoether :=
    noetherFirstTheorem (mechanicalLagrangian m (centralPotential U)) q ξ hEL
      (fun t => by rw [hξDerivEq t]; exact hξ t)
      (fun t => by
        rw [fderivPairSplit,
          partialPosDerivMechanical m (centralPotential U) (q t) (deriv q t) (ξ t)
            (hPotDiff (q t)),
          partialVelDerivMechanical m (centralPotential U) (q t) (deriv q t) (deriv ξ t)
            (hPotDiff (q t)),
          hξDerivEq t]
        have hPotFDeriv :
            HasFDerivAt (centralPotential U)
              ((deriv U (‖q t‖ ^ 2)) • ((2 : ℝ) • innerSL ℝ (q t))) (q t) := by
          have hcomp := (hU (‖q t‖ ^ 2)).hasDerivAt.comp_hasFDerivAt (q t) (hasFDerivAtNormSq (q t))
          exact hcomp
        rw [hPotFDeriv.fderiv]
        have hPosZero :
            (((deriv U (‖q t‖ ^ 2)) • ((2 : ℝ) • innerSL ℝ (q t))) (ξ t)) = 0 := by
          simp [ξ, innerRotGen2DSelf]
        have hVelZero : m * ⟪deriv q t, rotGen2D (deriv q t)⟫ = 0 := by
          simp [innerRotGen2DSelf]
        rw [hPosZero, hVelZero]
        ring)
  have hChargeEq :
      noetherCharge (mechanicalLagrangian m (centralPotential U)) q ξ =
        angularMomentum2D m q := by
    funext τ
    unfold noetherCharge conjugateMomentum angularMomentum2D
    rw [partialVelDerivMechanical m (centralPotential U) (q τ) (deriv q τ) (ξ τ)
      (hPotDiff (q τ))]
    simp [ξ, innerRotGen2DEq]
  simpa [hChargeEq] using hNoether

end PlanarRotation

section EnergyConservation

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Hamiltonian / energy functional `H(t) = (∂L/∂v)(q(t), q̇(t))(q̇(t)) - L(q(t), q̇(t))`. -/
noncomputable def energyFunctional (L : Q × Q → ℝ) (q : ℝ → Q) (t : ℝ) : ℝ :=
  conjugateMomentum L q t (deriv q t) - L (q t, deriv q t)

/-- **Time-Translation Symmetry Conserves Energy** (derived from
`noetherGaugeQuasiSymmetryTheorem`):
for any autonomous differentiable Lagrangian `L : Q × Q → ℝ` on an arbitrary real normed space `Q`,
along any Euler–Lagrange curve `q : ℝ → Q` with differentiable velocity `deriv q`, the energy
`H(t) = (∂L/∂v)(q(t), q̇(t))(q̇(t)) - L(q(t), q̇(t))` has derivative `0` everywhere and satisfies
`H(t) = H(0)` for all `t : ℝ`. -/
theorem autonomousLagrangianConservesEnergy (L : Q × Q → ℝ) (q : ℝ → Q)
    (hL : ∀ t : ℝ, DifferentiableAt ℝ L (q t, deriv q t))
    (hq : ∀ t : ℝ, HasDerivAt q (deriv q t) t)
    (hqDeriv : ∀ t : ℝ, HasDerivAt (deriv q) (deriv (deriv q) t) t)
    (hEL : SatisfiesEulerLagrange L q) :
    (∀ t : ℝ, HasDerivAt (energyFunctional L q) 0 t) ∧
    (∀ t : ℝ, energyFunctional L q t = energyFunctional L q 0) :=
  noetherGaugeQuasiSymmetryTheorem L q (deriv q)
    (fun t => L (q t, deriv q t))
    (fun t => fderiv ℝ L (q t, deriv q t) (deriv q t, deriv (deriv q) t))
    hEL hqDeriv
    (fun t => (hL t).hasFDerivAt.comp_hasDerivAt t ((hq t).prodMk (hqDeriv t)))
    (fun _ => rfl)

end EnergyConservation

/-! ## 4. Broken-Symmetry Counterexample (Uniform Gravity) -/

section BrokenSymmetryCounterexample

/-- 1D uniform-gravity Lagrangian `L(x, v) = (m / 2) * v^2 - g * x` breaking translation
invariance whenever `g ≠ 0`. -/
noncomputable def gravityLagrangian (m g : ℝ) (p : ℝ × ℝ) : ℝ :=
  (m / 2) * p.2 ^ 2 - g * p.1

/-- Explicit free-fall trajectory `q(t) = -(g / (2 * m)) * t^2`. -/
noncomputable def gravityTrajectory (m g t : ℝ) : ℝ :=
  -(g / (2 * m)) * t ^ 2

/-- Exact velocity `q̇(t) = -(g / m) * t` of the free-fall trajectory. -/
theorem gravityTrajectoryDeriv (m g t : ℝ) (hm : m ≠ 0) :
    deriv (gravityTrajectory m g) t = -(g / m) * t := by
  have h : HasDerivAt (gravityTrajectory m g) (-(g / (2 * m)) * (2 * t)) t := by
    unfold gravityTrajectory
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      ((hasDerivAt_pow 2 t).const_mul (-(g / (2 * m))))
  rw [h.deriv]
  field_simp [hm]

/-- Exact Fréchet derivative of `gravityLagrangian m g`. -/
theorem hasFDerivAtGravityLagrangian (m g x v : ℝ) :
    HasFDerivAt (gravityLagrangian m g)
      ((m * v) • ContinuousLinearMap.snd ℝ ℝ ℝ - g • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (x, v) := by
  have hKin :
      HasFDerivAt (fun p : ℝ × ℝ => (m / 2) * p.2 ^ 2)
        ((m * v) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, v) := by
    have hSnd : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (x, v) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hPow : HasFDerivAt (fun p : ℝ × ℝ => p.2 ^ 2)
        ((2 * v) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, v) := by
      have hsq := ((hasDerivAt_pow 2 v).comp_hasFDerivAt (x, v) hSnd)
      convert hsq using 1
      apply ContinuousLinearMap.ext
      rintro ⟨dx, dv⟩
      simp
    convert hPow.const_mul (m / 2) using 1
    apply ContinuousLinearMap.ext
    rintro ⟨dx, dv⟩
    simp
    ring
  have hPot :
      HasFDerivAt (fun p : ℝ × ℝ => g * p.1)
        (g • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, v) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (x, v))).const_mul g
  exact hKin.sub hPot

/-- The free-fall trajectory satisfies the Euler–Lagrange equation for `gravityLagrangian m g`. -/
theorem gravityTrajectorySatisfiesEulerLagrange (m g : ℝ) (hm : m ≠ 0) :
    SatisfiesEulerLagrange (gravityLagrangian m g) (gravityTrajectory m g) := by
  intro t
  have hMomEq :
      conjugateMomentum (gravityLagrangian m g) (gravityTrajectory m g) =
        fun τ : ℝ => (-g * τ) • ContinuousLinearMap.id ℝ ℝ := by
    funext τ
    apply ContinuousLinearMap.ext
    intro w
    unfold conjugateMomentum partialVelDeriv
    rw [(hasFDerivAtGravityLagrangian m g
      (gravityTrajectory m g τ) (deriv (gravityTrajectory m g) τ)).fderiv]
    rw [gravityTrajectoryDeriv m g τ hm]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.id_apply, smul_eq_mul, mul_zero, sub_zero]
    field_simp [hm]
  have hPosEq :
      partialPosDeriv (gravityLagrangian m g)
        (gravityTrajectory m g t) (deriv (gravityTrajectory m g) t) =
        (-g) • ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro w
    unfold partialPosDeriv
    rw [(hasFDerivAtGravityLagrangian m g
      (gravityTrajectory m g t) (deriv (gravityTrajectory m g) t)).fderiv]
    simp [smul_eq_mul]
  rw [hMomEq, hPosEq]
  have hLin : HasDerivAt (fun τ : ℝ => -g * τ) (-g) t := by
    simpa using (hasDerivAt_id t).const_mul (-g)
  exact hLin.smul_const (ContinuousLinearMap.id ℝ ℝ)

/-- **Broken-Symmetry Counterexample (`brokenSymmetryNonConserved`)**:
for `L(x, v) = (m / 2) * v^2 - g * x` with `m > 0` and `g ≠ 0`:
1. translation symmetry is broken (`L(1, 0) ≠ L(0, 0)`);
2. `q(t) = -(g / (2 * m)) * t^2` satisfies Euler–Lagrange everywhere on `ℝ`;
3. conjugate momentum evaluates to `p(t) = m * q̇(t) = -g * t` for all `t : ℝ`;
4. momentum is strictly non-constant (`p 1 ≠ p 0`). -/
theorem brokenSymmetryNonConserved (m g : ℝ) (hm : 0 < m) (hg : g ≠ 0) :
    gravityLagrangian m g (0 + 1, 0) ≠ gravityLagrangian m g (0, 0) ∧
    SatisfiesEulerLagrange (gravityLagrangian m g) (gravityTrajectory m g) ∧
    (∀ t : ℝ,
      conjugateMomentum (gravityLagrangian m g) (gravityTrajectory m g) t 1 = -g * t ∧
      m * deriv (gravityTrajectory m g) t = -g * t) ∧
    conjugateMomentum (gravityLagrangian m g) (gravityTrajectory m g) 1 1 ≠
      conjugateMomentum (gravityLagrangian m g) (gravityTrajectory m g) 0 1 := by
  have hmNe : m ≠ 0 := hm.ne'
  have hBroken : gravityLagrangian m g (0 + 1, 0) ≠ gravityLagrangian m g (0, 0) := by
    simp [gravityLagrangian, hg]
  have hEL := gravityTrajectorySatisfiesEulerLagrange m g hmNe
  have hMom : ∀ t : ℝ,
      conjugateMomentum (gravityLagrangian m g) (gravityTrajectory m g) t 1 = -g * t ∧
      m * deriv (gravityTrajectory m g) t = -g * t := by
    intro t
    have hVel : m * deriv (gravityTrajectory m g) t = -g * t := by
      rw [gravityTrajectoryDeriv m g t hmNe]
      field_simp [hmNe]
    have hConj :
        conjugateMomentum (gravityLagrangian m g) (gravityTrajectory m g) t 1 = -g * t := by
      unfold conjugateMomentum partialVelDeriv
      rw [(hasFDerivAtGravityLagrangian m g
        (gravityTrajectory m g t) (deriv (gravityTrajectory m g) t)).fderiv]
      rw [gravityTrajectoryDeriv m g t hmNe]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
        smul_eq_mul, mul_zero, sub_zero, mul_one]
      field_simp [hmNe]
    exact ⟨hConj, hVel⟩
  have hNonConst :
      conjugateMomentum (gravityLagrangian m g) (gravityTrajectory m g) 1 1 ≠
        conjugateMomentum (gravityLagrangian m g) (gravityTrajectory m g) 0 1 := by
    rw [(hMom 1).1, (hMom 0).1]
    simp [hg]
  exact ⟨hBroken, hEL, hMom, hNonConst⟩

end BrokenSymmetryCounterexample

end Dao.Analysis.Dynamics.NoetherConservation
