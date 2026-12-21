import Dao.Analysis.Dynamics.LieAlgebraDynamics
import Dao.Analysis.Dynamics.NoetherConservation
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Symplectic Geometry, Poisson Brackets & Hamiltonian Flows (`Dao.Analysis.Dynamics.SymplecticPoisson`)

Proved inside this module:
1. **Canonical Symplectic Form & Symplectic Group**:
   - `PhaseSpace n := Fin n ⊕ Fin n → ℝ`, canonical skew-symmetric matrix
     `symplecticJ n := Matrix.J (Fin n) ℝ = fromBlocks 0 (-1) 1 0`, and bilinear form
     `omega2n u v := dotProduct u (symplecticJ n *ᵥ v)`.
   - `omega2nSkew`, `omega2nNondegenerate`, `omega2nLinearLeft`, `omega2nLinearRight`, and
     `symplecticMatrixPreservesOmega` (connecting `Matrix.symplecticGroup (Fin n) ℝ` directly to
     preservation of `omega2n`).
2. **Smooth Poisson Bracket & Genuine `C²` Jacobi Identity**:
   - `phaseGrad f z` (coordinate gradient via `fderiv ℝ f z (Pi.single k 1)`) and
     `poissonBracket f g z := dotProduct (phaseGrad f z) ((-symplecticJ n) *ᵥ phaseGrad g z)`,
     together with `poissonBracketCoordEq` matching
     `∑ i, (∂f/∂qᵢ * ∂g/∂pᵢ - ∂f/∂pᵢ * ∂g/∂qᵢ)`.
   - Bilinearity over `ℝ`: `poissonBracketAddLeft`, `poissonBracketAddRight`,
     `poissonBracketSmulLeft`, `poissonBracketSmulRight`.
   - `poissonBracketSkew` (`{f, g} = -{g, f}`).
   - `poissonBracketLeibniz` (`{f, g * h} = {f, g} * h + g * {f, h}`).
   - `poissonBracketJacobi`: genuine Jacobi identity
     `{f, {g, h}}(x) + {g, {h, f}}(x) + {h, {f, g}}(x) = 0` for `C²` functions (`ContDiffAt ℝ 2`),
     proved strictly from symmetry of second Fréchet derivatives (`ContDiffAt.isSymmSndFDerivAt`)
     and skew-symmetry of `-symplecticJ n`.
3. **Hamiltonian Vector Fields & Conservation Laws**:
   - `hamiltonianField H z := (-symplecticJ n) *ᵥ phaseGrad H z` and
     `SatisfiesHamiltonEqs H z := ∀ t, HasDerivAt z (hamiltonianField H (z t)) t`.
   - `poissonBracketEvolution`: `HasDerivAt (fun t => f (z t)) (poissonBracket f H (z t)) t`.
   - `hamiltonianEnergyConserved`: `H (z t) = H (z 0)` for all `t : ℝ`.
   - `poissonCommutingConserved`: `{F, H} = 0` everywhere implies `F (z t) = F (z 0)` for all
     `t : ℝ`.
4. **Linear Hamiltonian Matrix Exponential Flows**:
   - `IsHamiltonianMatrix A := Aᵀ * symplecticJ n + symplecticJ n * A = 0`.
   - `symplecticLinearFlowMemGroup` and `symplecticLinearFlowPreservesOmega`: reusing
     `LieAlgebraDynamics.matExpFlow` and `LieAlgebraDynamics.matExpFlowPreservesMetricMatrix`,
     every Hamiltonian generator `A` produces a one-parameter flow inside
     `Matrix.symplecticGroup (Fin n) ℝ` preserving `omega2n` for all `t : ℝ`.
5. **Non-Hamiltonian Damping Counterexample**:
   - `dampedOscillatorMatrix γ` for the damped 1D oscillator `q̇ = p`, `ṗ = -q - γ p`.
   - `dampedFlowOmegaDecay`: for any `γ : ℝ` and any pair of trajectories solving
     `u' = A *ᵥ u`, `v' = A *ᵥ v` (in particular under `matExpFlow (dampedOscillatorMatrix γ)`),
     `omega2n (u t) (v t) = Real.exp (-γ * t) * omega2n (u 0) (v 0)` for all `t : ℝ`.
   - `nonHamiltonianDampingBreaksSymplectic`: for every `γ > 0`, the explicit damped flow on
     `u₀ = Sum.elim ![1] ![0]`, `v₀ = Sum.elim ![0] ![1]` satisfies the exact decay law and
     breaks symplectic preservation (`omega2n (u 1) (v 1) ≠ omega2n u₀ v₀`), while the matrix
     fails `IsHamiltonianMatrix`.

External assumptions & scope:
- Rank-1 Mathlib module (`Dao.Analysis.Dynamics`), standard Mathlib axioms only (`propext`,
  `Classical.choice`, `Quot.sound`; zero `sorryAx`).
- Does not assert that any empirical system realizes a given Hamiltonian or damping law.
-/

namespace Dao.Analysis.Dynamics.SymplecticPoisson

open Dao.Analysis.Dynamics.LieAlgebraDynamics
open Dao.Analysis.Dynamics.NoetherConservation
open scoped BigOperators Matrix

/-! ## 1. Canonical Symplectic Matrix & Bilinear Form -/

/-- Canonical `2n`-dimensional phase space indexed by `Fin n ⊕ Fin n`, where `Sum.inl i`
denotes position coordinate `qᵢ` and `Sum.inr i` denotes momentum coordinate `pᵢ`. -/
abbrev PhaseSpace (n : ℕ) : Type := Fin n ⊕ Fin n → ℝ

/-- Canonical `2n × 2n` skew-symmetric matrix `J = [[0, -I], [I, 0]]`, reusing `Matrix.J`. -/
abbrev symplecticJ (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.J (Fin n) ℝ

/-- Canonical symplectic bilinear form `ω(u, v) = uᵀ J v` on `PhaseSpace n`. -/
noncomputable def omega2n {n : ℕ} (u v : PhaseSpace n) : ℝ :=
  dotProduct u (symplecticJ n *ᵥ v)

/-- Standard basis vector `eₖ = Pi.single k 1` in `PhaseSpace n`. -/
def basisVec {n : ℕ} (k : Fin n ⊕ Fin n) : PhaseSpace n :=
  Pi.single k 1

/-- Explicit coordinate formula `ω(u, v) = ∑ i, (p₁ᵢ q₂ᵢ - q₁ᵢ p₂ᵢ)`. -/
theorem omega2nCoordEq {n : ℕ} (u v : PhaseSpace n) :
    omega2n u v = ∑ i : Fin n, (u (Sum.inr i) * v (Sum.inl i) - u (Sum.inl i) * v (Sum.inr i)) := by
  unfold omega2n symplecticJ Matrix.J
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, zero_mul, Finset.sum_const_zero,
    zero_add, add_zero, ite_mul, one_mul, neg_mul, Finset.sum_neg_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Skew-symmetry of the canonical symplectic form: `ω(u, v) = -ω(v, u)`. -/
theorem omega2nSkew {n : ℕ} (u v : PhaseSpace n) :
    omega2n u v = -omega2n v u := by
  rw [omega2nCoordEq, omega2nCoordEq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- The symplectic form vanishes on the diagonal: `ω(u, u) = 0`. -/
@[simp] theorem omega2nSelf {n : ℕ} (u : PhaseSpace n) : omega2n u u = 0 := by
  linarith [omega2nSkew u u]

/-- Non-degeneracy of the canonical symplectic form: `(∀ v, ω(u, v) = 0) → u = 0`. -/
theorem omega2nNondegenerate {n : ℕ} {u : PhaseSpace n}
    (h : ∀ v : PhaseSpace n, omega2n u v = 0) : u = 0 := by
  have hv := h (symplecticJ n *ᵥ u)
  unfold omega2n at hv
  rw [Matrix.mulVec_mulVec, symplecticJ, Matrix.J_squared, Matrix.neg_mulVec, Matrix.one_mulVec,
    dotProduct_neg, neg_eq_zero] at hv
  ext k
  have hsum : ∑ i : Fin n ⊕ Fin n, u i * u i = 0 := by simpa [dotProduct] using hv
  exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (u j)).mp hsum k (Finset.mem_univ k))

/-- Explicit matrix pullback identity: `ω(S u, S v) = uᵀ (Sᵀ J S) v`. -/
theorem omega2nMulVec {n : ℕ} (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (u v : PhaseSpace n) :
    omega2n (S *ᵥ u) (S *ᵥ v) = dotProduct u ((Sᵀ * symplecticJ n * S) *ᵥ v) := by
  unfold omega2n
  calc
    dotProduct (S *ᵥ u) (symplecticJ n *ᵥ (S *ᵥ v))
        = dotProduct (u ᵥ* Sᵀ) (symplecticJ n *ᵥ (S *ᵥ v)) := by
          rw [Matrix.vecMul_transpose]
    _ = dotProduct u (Sᵀ *ᵥ (symplecticJ n *ᵥ (S *ᵥ v))) :=
          (Matrix.dotProduct_mulVec u Sᵀ (symplecticJ n *ᵥ (S *ᵥ v))).symm
    _ = dotProduct u ((Sᵀ * symplecticJ n * S) *ᵥ v) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Every symplectic matrix `S ∈ Matrix.symplecticGroup (Fin n) ℝ` preserves `omega2n`. -/
theorem symplecticMatrixPreservesOmega {n : ℕ}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hS : S ∈ Matrix.symplecticGroup (Fin n) ℝ)
    (u v : PhaseSpace n) :
    omega2n (S *ᵥ u) (S *ᵥ v) = omega2n u v := by
  rw [omega2nMulVec, (SymplecticGroup.mem_iff'.mp hS)]
  rfl

/-- Explicit equivalence: `S` preserves `omega2n` iff `Sᵀ * J * S = J` iff
`S ∈ Matrix.symplecticGroup (Fin n) ℝ`. -/
theorem preservesOmegaIffMemSymplecticGroup {n : ℕ}
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    (∀ u v : PhaseSpace n, omega2n (S *ᵥ u) (S *ᵥ v) = omega2n u v) ↔
      S ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  constructor
  · intro h
    rw [SymplecticGroup.mem_iff']
    ext a b
    have hEntry := h (basisVec a) (basisVec b)
    rw [omega2nMulVec] at hEntry
    simpa [omega2n, basisVec, Matrix.mulVec_single, dotProduct_single] using hEntry
  · intro hS u v
    exact symplecticMatrixPreservesOmega hS u v

/-! ## 2. Smooth Poisson Bracket & `C²` Jacobi Identity -/

/-- Coordinate partial derivative `∂ₖ f(z) = fderiv ℝ f z eₖ`. -/
noncomputable def partialCoord {n : ℕ} (f : PhaseSpace n → ℝ) (z : PhaseSpace n)
    (k : Fin n ⊕ Fin n) : ℝ :=
  fderiv ℝ f z (basisVec k)

/-- Gradient vector `∇f(z) : PhaseSpace n` built from the Fréchet derivative `fderiv ℝ f z`. -/
noncomputable def phaseGrad {n : ℕ} (f : PhaseSpace n → ℝ) (z : PhaseSpace n) : PhaseSpace n :=
  fun k => partialCoord f z k

/-- Any vector `v : PhaseSpace n` expands in the standard basis `basisVec`. -/
theorem expandBasisVec {n : ℕ} (v : PhaseSpace n) :
    v = ∑ k : Fin n ⊕ Fin n, v k • basisVec k := by
  ext j
  simp [basisVec, Finset.sum_apply, Pi.single_apply]

/-- Pairing a continuous linear functional with `v` equals the dot product with its coordinate
components. -/
theorem clmApplyEqDotGrad {n : ℕ} (L : PhaseSpace n →L[ℝ] ℝ) (v : PhaseSpace n) :
    L v = dotProduct (fun k => L (basisVec k)) v := by
  conv_lhs => rw [expandBasisVec v]
  rw [map_sum]
  simp only [dotProduct, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Fréchet derivative evaluation equals the dot product with `phaseGrad`. -/
theorem fderivEqDotPhaseGrad {n : ℕ} (f : PhaseSpace n → ℝ) (z v : PhaseSpace n) :
    fderiv ℝ f z v = dotProduct (phaseGrad f z) v :=
  clmApplyEqDotGrad (fderiv ℝ f z) v

/-- Negative canonical symplectic matrix `K = -J = [[0, I], [-I, 0]]` giving the standard
Poisson bracket sign `{qᵢ, pⱼ} = δᵢⱼ`. -/
abbrev poissonMatrix (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  -symplecticJ n

/-- Skew-symmetry of `poissonMatrix`: `Kᵀ = -K`. -/
theorem poissonMatrixTranspose (n : ℕ) : (poissonMatrix n)ᵀ = -poissonMatrix n := by
  simp [poissonMatrix, symplecticJ]

/-- Entrywise skew-symmetry of `poissonMatrix`: `K b a = - K a b`. -/
theorem poissonMatrixSkewEntry {n : ℕ} (a b : Fin n ⊕ Fin n) :
    poissonMatrix n b a = -poissonMatrix n a b := by
  have h := congrFun (congrFun (poissonMatrixTranspose n) a) b
  simpa [Matrix.transpose_apply] using h

/-- Canonical Poisson bracket `{f, g}(z) = (∇f(z))ᵀ (-J) (∇g(z))` on `PhaseSpace n → ℝ`. -/
noncomputable def poissonBracket {n : ℕ} (f g : PhaseSpace n → ℝ) (z : PhaseSpace n) : ℝ :=
  dotProduct (phaseGrad f z) (poissonMatrix n *ᵥ phaseGrad g z)

/-- Relation between the Poisson bracket and `omega2n`: `{f, g}(z) = ω(∇g(z), ∇f(z))`. -/
theorem poissonBracketEqOmega {n : ℕ} (f g : PhaseSpace n → ℝ) (z : PhaseSpace n) :
    poissonBracket f g z = omega2n (phaseGrad g z) (phaseGrad f z) := by
  unfold poissonBracket poissonMatrix
  rw [Matrix.neg_mulVec, dotProduct_neg]
  change -omega2n (phaseGrad f z) (phaseGrad g z) = omega2n (phaseGrad g z) (phaseGrad f z)
  rw [omega2nSkew (phaseGrad f z) (phaseGrad g z), neg_neg]

/-- Double-sum expansion of `poissonBracket` in terms of `poissonMatrix` entries and partial
derivatives. -/
theorem poissonBracketSumEq {n : ℕ} (f g : PhaseSpace n → ℝ) (z : PhaseSpace n) :
    poissonBracket f g z =
      ∑ a : Fin n ⊕ Fin n, ∑ b : Fin n ⊕ Fin n,
        poissonMatrix n a b * (partialCoord f z a * partialCoord g z b) := by
  unfold poissonBracket phaseGrad
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Explicit canonical coordinate formula `{f, g} = ∑ i, (∂f/∂qᵢ * ∂g/∂pᵢ - ∂f/∂pᵢ * ∂g/∂qᵢ)`. -/
theorem poissonBracketCoordEq {n : ℕ} (f g : PhaseSpace n → ℝ) (z : PhaseSpace n) :
    poissonBracket f g z =
      ∑ i : Fin n,
        (partialCoord f z (Sum.inl i) * partialCoord g z (Sum.inr i) -
         partialCoord f z (Sum.inr i) * partialCoord g z (Sum.inl i)) := by
  rw [poissonBracketEqOmega, omega2nCoordEq]
  refine Finset.sum_congr rfl fun i _ => by
    unfold phaseGrad
    ring

/-- Left-gradient linearity of `phaseGrad` under addition. -/
theorem phaseGradAdd {n : ℕ} {f g : PhaseSpace n → ℝ} {z : PhaseSpace n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    phaseGrad (f + g) z = phaseGrad f z + phaseGrad g z := by
  ext k
  unfold phaseGrad partialCoord
  change fderiv ℝ (f + g) z (basisVec k) =
    fderiv ℝ f z (basisVec k) + fderiv ℝ g z (basisVec k)
  rw [fderiv_add hf hg]
  rfl

/-- Linearity of `phaseGrad` under scalar multiplication. -/
theorem phaseGradSmul {n : ℕ} (c : ℝ) {f : PhaseSpace n → ℝ} {z : PhaseSpace n}
    (hf : DifferentiableAt ℝ f z) :
    phaseGrad (c • f) z = c • phaseGrad f z := by
  ext k
  unfold phaseGrad partialCoord
  change fderiv ℝ (c • f) z (basisVec k) = c * fderiv ℝ f z (basisVec k)
  rw [fderiv_const_smul hf]
  rfl

/-- Leibniz rule for `phaseGrad`. -/
theorem phaseGradMul {n : ℕ} {g h : PhaseSpace n → ℝ} {z : PhaseSpace n}
    (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z) :
    phaseGrad (g * h) z = h z • phaseGrad g z + g z • phaseGrad h z := by
  ext k
  unfold phaseGrad partialCoord
  have hmul : HasFDerivAt (fun y => g y * h y)
      (g z • fderiv ℝ h z + h z • fderiv ℝ g z) z :=
    hg.hasFDerivAt.mul hh.hasFDerivAt
  change fderiv ℝ (fun y => g y * h y) z (basisVec k) =
    h z * fderiv ℝ g z (basisVec k) + g z * fderiv ℝ h z (basisVec k)
  rw [hmul.fderiv]
  simp [add_comm]

/-- Left additivity of the Poisson bracket: `{f₁ + f₂, g}(z) = {f₁, g}(z) + {f₂, g}(z)`. -/
theorem poissonBracketAddLeft {n : ℕ} {f₁ f₂ g : PhaseSpace n → ℝ} {z : PhaseSpace n}
    (hf₁ : DifferentiableAt ℝ f₁ z) (hf₂ : DifferentiableAt ℝ f₂ z) :
    poissonBracket (f₁ + f₂) g z = poissonBracket f₁ g z + poissonBracket f₂ g z := by
  unfold poissonBracket
  rw [phaseGradAdd hf₁ hf₂, add_dotProduct]

/-- Right additivity of the Poisson bracket: `{f, g₁ + g₂}(z) = {f, g₁}(z) + {f, g₂}(z)`. -/
theorem poissonBracketAddRight {n : ℕ} {f g₁ g₂ : PhaseSpace n → ℝ} {z : PhaseSpace n}
    (hg₁ : DifferentiableAt ℝ g₁ z) (hg₂ : DifferentiableAt ℝ g₂ z) :
    poissonBracket f (g₁ + g₂) z = poissonBracket f g₁ z + poissonBracket f g₂ z := by
  unfold poissonBracket
  rw [phaseGradAdd hg₁ hg₂, Matrix.mulVec_add, dotProduct_add]

/-- Left scalar linearity of the Poisson bracket: `{c • f, g}(z) = c * {f, g}(z)`. -/
theorem poissonBracketSmulLeft {n : ℕ} (c : ℝ) {f g : PhaseSpace n → ℝ} {z : PhaseSpace n}
    (hf : DifferentiableAt ℝ f z) :
    poissonBracket (c • f) g z = c * poissonBracket f g z := by
  unfold poissonBracket
  rw [phaseGradSmul c hf, smul_dotProduct, smul_eq_mul]

/-- Right scalar linearity of the Poisson bracket: `{f, c • g}(z) = c * {f, g}(z)`. -/
theorem poissonBracketSmulRight {n : ℕ} (c : ℝ) {f g : PhaseSpace n → ℝ} {z : PhaseSpace n}
    (hg : DifferentiableAt ℝ g z) :
    poissonBracket f (c • g) z = c * poissonBracket f g z := by
  unfold poissonBracket
  rw [phaseGradSmul c hg, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- Skew-symmetry (antisymmetry) of the Poisson bracket: `{f, g}(z) = -{g, f}(z)`. -/
theorem poissonBracketSkew {n : ℕ} (f g : PhaseSpace n → ℝ) (z : PhaseSpace n) :
    poissonBracket f g z = -poissonBracket g f z := by
  rw [poissonBracketEqOmega, poissonBracketEqOmega, omega2nSkew]

/-- Self-bracket vanishes identically: `{f, f}(z) = 0`. -/
@[simp] theorem poissonBracketSelf {n : ℕ} (f : PhaseSpace n → ℝ) (z : PhaseSpace n) :
    poissonBracket f f z = 0 := by
  linarith [poissonBracketSkew f f z]

/-- Leibniz derivation rule in the right slot: `{f, g * h} = {f, g} * h + g * {f, h}`. -/
theorem poissonBracketLeibniz {n : ℕ} {f g h : PhaseSpace n → ℝ} {z : PhaseSpace n}
    (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z) :
    poissonBracket f (g * h) z =
      poissonBracket f g z * h z + g z * poissonBracket f h z := by
  unfold poissonBracket
  rw [phaseGradMul hg hh, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Helper: second partial derivative `∂_a ∂_b f(x) = fderiv ℝ (fderiv ℝ f) x eₐ e_b`. -/
noncomputable def sndPartialCoord {n : ℕ} (f : PhaseSpace n → ℝ) (x : PhaseSpace n)
    (a b : Fin n ⊕ Fin n) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x (basisVec a) (basisVec b)

/-- Symmetry of mixed second partial derivatives (Schwarz theorem) derived directly from
Mathlib's `ContDiffAt.isSymmSndFDerivAt`. -/
theorem sndPartialCoordSymm {n : ℕ} {f : PhaseSpace n → ℝ} {x : PhaseSpace n}
    (hf : ContDiffAt ℝ 2 f x) (a b : Fin n ⊕ Fin n) :
    sndPartialCoord f x a b = sndPartialCoord f x b a := by
  have hSymm : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  exact hSymm (basisVec a) (basisVec b)

/-- Fréchet derivative of a coordinate partial derivative `y ↦ partialCoord f y a` for a `C²`
function `f`. -/
theorem hasFDerivAtPartialCoord {n : ℕ} {f : PhaseSpace n → ℝ} {x : PhaseSpace n}
    (hf : ContDiffAt ℝ 2 f x) (a : Fin n ⊕ Fin n) :
    HasFDerivAt (fun y => partialCoord f y a)
      ((ContinuousLinearMap.apply ℝ ℝ (basisVec a)).comp (fderiv ℝ (fderiv ℝ f) x)) x := by
  have hDiffFDeriv : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  exact (ContinuousLinearMap.apply ℝ ℝ (basisVec a)).hasFDerivAt.comp x hDiffFDeriv.hasFDerivAt

/-- Product-rule formula for the partial derivative `∂_c {g, h}(x)` of a Poisson bracket of `C²`
functions. -/
theorem partialCoordPoissonBracket {n : ℕ} {g h : PhaseSpace n → ℝ} {x : PhaseSpace n}
    (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) (c : Fin n ⊕ Fin n) :
    partialCoord (poissonBracket g h) x c =
      ∑ a : Fin n ⊕ Fin n, ∑ b : Fin n ⊕ Fin n,
        poissonMatrix n a b *
          (sndPartialCoord g x c a * partialCoord h x b +
           partialCoord g x a * sndPartialCoord h x c b) := by
  have hEqFun : poissonBracket g h =
      fun y => ∑ a : Fin n ⊕ Fin n, ∑ b : Fin n ⊕ Fin n,
        poissonMatrix n a b * (partialCoord g y a * partialCoord h y b) :=
    funext fun y => poissonBracketSumEq g h y
  have hTerm : ∀ a b : Fin n ⊕ Fin n,
      HasFDerivAt
        (fun y => poissonMatrix n a b * (partialCoord g y a * partialCoord h y b))
        (poissonMatrix n a b •
          (partialCoord g x a •
              ((ContinuousLinearMap.apply ℝ ℝ (basisVec b)).comp (fderiv ℝ (fderiv ℝ h) x)) +
            partialCoord h x b •
              ((ContinuousLinearMap.apply ℝ ℝ (basisVec a)).comp (fderiv ℝ (fderiv ℝ g) x)))) x := by
    intro a b
    have hMul := (hasFDerivAtPartialCoord hg a).mul (hasFDerivAtPartialCoord hh b)
    exact hMul.const_smul (poissonMatrix n a b)
  have hSum : HasFDerivAt (poissonBracket g h)
      (∑ a : Fin n ⊕ Fin n, ∑ b : Fin n ⊕ Fin n,
        poissonMatrix n a b •
          (partialCoord g x a •
              ((ContinuousLinearMap.apply ℝ ℝ (basisVec b)).comp (fderiv ℝ (fderiv ℝ h) x)) +
            partialCoord h x b •
              ((ContinuousLinearMap.apply ℝ ℝ (basisVec a)).comp (fderiv ℝ (fderiv ℝ g) x)))) x := by
    rw [hEqFun]
    exact HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun b _ => hTerm a b
  unfold partialCoord
  rw [hSum.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul, sndPartialCoord, partialCoord]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **Genuine `C²` Jacobi Identity (`poissonBracketJacobi`)**:
for any three functions `f, g, h : PhaseSpace n → ℝ` that are `C²` at `x` (`ContDiffAt ℝ 2`),
`{f, {g, h}}(x) + {g, {h, f}}(x) + {h, {f, g}}(x) = 0`.
Proved strictly from `ContDiffAt.isSymmSndFDerivAt` (symmetry of second derivatives) and
skew-symmetry of `poissonMatrix n = -symplecticJ n`. -/
theorem poissonBracketJacobi {n : ℕ} {f g h : PhaseSpace n → ℝ} {x : PhaseSpace n}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) :
    poissonBracket f (poissonBracket g h) x +
      poissonBracket g (poissonBracket h f) x +
      poissonBracket h (poissonBracket f g) x = 0 := by
  let t1 (u v w : PhaseSpace n → ℝ) : ℝ :=
    ∑ p : Fin n ⊕ Fin n, ∑ c : Fin n ⊕ Fin n, ∑ a : Fin n ⊕ Fin n, ∑ b : Fin n ⊕ Fin n,
      poissonMatrix n p c * poissonMatrix n a b *
        partialCoord u x p * partialCoord w x b * sndPartialCoord v x c a
  let t2 (u v w : PhaseSpace n → ℝ) : ℝ :=
    ∑ p : Fin n ⊕ Fin n, ∑ c : Fin n ⊕ Fin n, ∑ a : Fin n ⊕ Fin n, ∑ b : Fin n ⊕ Fin n,
      poissonMatrix n p c * poissonMatrix n a b *
        partialCoord u x p * partialCoord v x a * sndPartialCoord w x c b
  have hExpand : ∀ {u v w : PhaseSpace n → ℝ},
      ContDiffAt ℝ 2 v x → ContDiffAt ℝ 2 w x →
      poissonBracket u (poissonBracket v w) x = t1 u v w + t2 u v w := by
    intro u v w hv hw
    rw [poissonBracketSumEq]
    have hstep :
        ∑ p : Fin n ⊕ Fin n, ∑ c : Fin n ⊕ Fin n,
          poissonMatrix n p c * (partialCoord u x p * partialCoord (poissonBracket v w) x c) =
        ∑ p : Fin n ⊕ Fin n, ∑ c : Fin n ⊕ Fin n, ∑ a : Fin n ⊕ Fin n, ∑ b : Fin n ⊕ Fin n,
          (poissonMatrix n p c * poissonMatrix n a b *
              partialCoord u x p * partialCoord w x b * sndPartialCoord v x c a +
           poissonMatrix n p c * poissonMatrix n a b *
              partialCoord u x p * partialCoord v x a * sndPartialCoord w x c b) := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c _ => ?_
      rw [partialCoordPoissonBracket hv hw c]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hstep]
    simp only [t1, t2, Finset.sum_add_distrib]
  have hCancel : ∀ {u v w : PhaseSpace n → ℝ},
      ContDiffAt ℝ 2 w x → t2 u v w + t1 v w u = 0 := by
    intro u v w hw
    suffices hNeg : t1 v w u = -t2 u v w by linarith
    dsimp only [t1, t2]
    -- Reorder (p₀, c₀, a₀, b₀) ↦ (b₀, a₀, p₀, c₀) = (p, c, a, b)
    conv_lhs =>
      arg 2; ext p₀; arg 2; ext c₀
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext p₀
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext b₀; arg 2; ext p₀
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext b₀
      rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [poissonMatrixSkewEntry p c, sndPartialCoordSymm hw b c]
    ring
  rw [hExpand hg hh, hExpand hh hf, hExpand hf hg]
  have h1 := hCancel (u := f) (v := g) hh
  have h2 := hCancel (u := g) (v := h) hf
  have h3 := hCancel (u := h) (v := f) hg
  linarith

/-! ## 3. Hamiltonian Vector Field & Conservation Laws -/

/-- Hamiltonian vector field `X_H(z) = (-J) ∇H(z)` (`q̇ᵢ = ∂H/∂pᵢ`, `ṗᵢ = -∂H/∂qᵢ`). -/
noncomputable def hamiltonianField {n : ℕ} (H : PhaseSpace n → ℝ) (z : PhaseSpace n) :
    PhaseSpace n :=
  poissonMatrix n *ᵥ phaseGrad H z

/-- Position component of the Hamiltonian vector field: `(X_H(z))(inl i) = ∂H/∂pᵢ(z)`. -/
theorem hamiltonianFieldPos {n : ℕ} (H : PhaseSpace n → ℝ) (z : PhaseSpace n) (i : Fin n) :
    hamiltonianField H z (Sum.inl i) = partialCoord H z (Sum.inr i) := by
  unfold hamiltonianField poissonMatrix symplecticJ Matrix.J phaseGrad
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

/-- Momentum component of the Hamiltonian vector field: `(X_H(z))(inr i) = -∂H/∂qᵢ(z)`. -/
theorem hamiltonianFieldMom {n : ℕ} (H : PhaseSpace n → ℝ) (z : PhaseSpace n) (i : Fin n) :
    hamiltonianField H z (Sum.inr i) = -partialCoord H z (Sum.inl i) := by
  unfold hamiltonianField poissonMatrix symplecticJ Matrix.J phaseGrad
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

/-- Predicate that a curve `z : ℝ → PhaseSpace n` satisfies Hamilton's equations
`z'(t) = X_H(z(t))` everywhere on `ℝ`. -/
def SatisfiesHamiltonEqs {n : ℕ} (H : PhaseSpace n → ℝ) (z : ℝ → PhaseSpace n) : Prop :=
  ∀ t : ℝ, HasDerivAt z (hamiltonianField H (z t)) t

/-- **Poisson Bracket Time Evolution (`poissonBracketEvolution`)**:
along any curve `z` satisfying Hamilton's equations for `H`, any observable `f` differentiable
at `z t` evolves by `d/dt f(z(t)) = {f, H}(z(t))`. -/
theorem poissonBracketEvolution {n : ℕ} {H f : PhaseSpace n → ℝ} {z : ℝ → PhaseSpace n} {t : ℝ}
    (hz : SatisfiesHamiltonEqs H z)
    (hf : DifferentiableAt ℝ f (z t)) :
    HasDerivAt (fun τ => f (z τ)) (poissonBracket f H (z t)) t := by
  have hComp : HasDerivAt (fun τ => f (z τ)) (fderiv ℝ f (z t) (hamiltonianField H (z t))) t :=
    hf.hasFDerivAt.comp_hasDerivAt t (hz t)
  have hVal : fderiv ℝ f (z t) (hamiltonianField H (z t)) = poissonBracket f H (z t) := by
    rw [fderivEqDotPhaseGrad]
    rfl
  rwa [hVal] at hComp

/-- **Hamiltonian Energy Conservation (`hamiltonianEnergyConserved`)**:
along any Hamiltonian trajectory `z` for a differentiable Hamiltonian `H`,
`H (z t) = H (z 0)` for all `t : ℝ`. -/
theorem hamiltonianEnergyConserved {n : ℕ} {H : PhaseSpace n → ℝ} {z : ℝ → PhaseSpace n}
    (hz : SatisfiesHamiltonEqs H z)
    (hH : ∀ t : ℝ, DifferentiableAt ℝ H (z t)) (t : ℝ) :
    H (z t) = H (z 0) := by
  refine constOfHasDerivAtZero (f := fun τ => H (z τ)) (fun s => ?_) t
  simpa [poissonBracketSelf] using poissonBracketEvolution hz (hH s)

/-- **Poisson-Commuting Observable Conservation (`poissonCommutingConserved`)**:
if `{F, H} = 0` everywhere on phase space, then along any differentiable Hamiltonian trajectory
`z` for `H`, `F (z t) = F (z 0)` for all `t : ℝ`. -/
theorem poissonCommutingConserved {n : ℕ} {H F : PhaseSpace n → ℝ} {z : ℝ → PhaseSpace n}
    (hz : SatisfiesHamiltonEqs H z)
    (hF : ∀ t : ℝ, DifferentiableAt ℝ F (z t))
    (hComm : ∀ x : PhaseSpace n, poissonBracket F H x = 0) (t : ℝ) :
    F (z t) = F (z 0) := by
  refine constOfHasDerivAtZero (f := fun τ => F (z τ)) (fun s => ?_) t
  simpa [hComm (z s)] using poissonBracketEvolution hz (hF s)

/-! ## 4. Linear Hamiltonian Matrix Exponential Flows -/

/-- A `2n × 2n` real matrix `A` is Hamiltonian (lies in the symplectic Lie algebra `sp(2n, ℝ)`)
iff `Aᵀ J + J A = 0`. -/
def IsHamiltonianMatrix {n : ℕ} (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : Prop :=
  Aᵀ * symplecticJ n + symplecticJ n * A = 0

/-- For any Hamiltonian matrix `A`, `matExpFlow A t` lies in `Matrix.symplecticGroup (Fin n) ℝ`
for all `t : ℝ` (direct instance of `LieAlgebraDynamics.matExpFlowPreservesMetricMatrix`). -/
theorem symplecticLinearFlowMemGroup {n : ℕ}
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : IsHamiltonianMatrix A) (t : ℝ) :
    matExpFlow A t ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  rw [SymplecticGroup.mem_iff']
  exact matExpFlowPreservesMetricMatrix hA t

/-- **Linear Symplectic Flow Preservation (`symplecticLinearFlowPreservesOmega`)**:
for any Hamiltonian matrix `A` (`Aᵀ J + J A = 0`), the matrix exponential flow
`matExpFlow A t` preserves `omega2n` for all `t : ℝ` and all `u, v : PhaseSpace n`. -/
theorem symplecticLinearFlowPreservesOmega {n : ℕ}
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : IsHamiltonianMatrix A) (t : ℝ) (u v : PhaseSpace n) :
    omega2n (matExpFlow A t *ᵥ u) (matExpFlow A t *ᵥ v) = omega2n u v :=
  symplecticMatrixPreservesOmega (symplecticLinearFlowMemGroup hA t) u v

/-! ## 5. Non-Hamiltonian Damping Counterexample -/

/-- Matrix generator of the damped 1D linear oscillator `q̇ = p`, `ṗ = -q - γ p`. -/
def dampedOscillatorMatrix (γ : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks 0 1 (-1) (-(γ • (1 : Matrix (Fin 1) (Fin 1) ℝ)))

/-- For any `γ ≠ 0`, `dampedOscillatorMatrix γ` is not a Hamiltonian matrix. -/
theorem dampedOscillatorNotHamiltonian {γ : ℝ} (hγ : γ ≠ 0) :
    ¬ IsHamiltonianMatrix (dampedOscillatorMatrix γ) := by
  intro hHam
  have hEntry := congrFun (congrFun hHam (Sum.inl 0)) (Sum.inr 0)
  simp [dampedOscillatorMatrix, symplecticJ, Matrix.J,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply] at hEntry
  exact hγ hEntry

/-- Pointwise differential equation for the symplectic area along any pair of solutions to the
damped 1D oscillator: `d/dt ω(u(t), v(t)) = -γ * ω(u(t), v(t))`. -/
theorem hasDerivAtDampedOmega (γ : ℝ) (u v : ℝ → PhaseSpace 1) (t : ℝ)
    (hu : ∀ k, HasDerivAt (fun s => u s k) ((dampedOscillatorMatrix γ *ᵥ u t) k) t)
    (hv : ∀ k, HasDerivAt (fun s => v s k) ((dampedOscillatorMatrix γ *ᵥ v t) k) t) :
    HasDerivAt (fun s => omega2n (u s) (v s)) (-γ * omega2n (u t) (v t)) t := by
  have hEq : (fun s => omega2n (u s) (v s)) =
      fun s => u s (Sum.inr 0) * v s (Sum.inl 0) - u s (Sum.inl 0) * v s (Sum.inr 0) := by
    funext s
    rw [omega2nCoordEq]
    simp
  rw [hEq]
  have hRaw := ((hu (Sum.inr 0)).mul (hv (Sum.inl 0))).sub ((hu (Sum.inl 0)).mul (hv (Sum.inr 0)))
  have hVal :
      ((dampedOscillatorMatrix γ *ᵥ u t) (Sum.inr 0) * v t (Sum.inl 0) +
          u t (Sum.inr 0) * (dampedOscillatorMatrix γ *ᵥ v t) (Sum.inl 0)) -
        ((dampedOscillatorMatrix γ *ᵥ u t) (Sum.inl 0) * v t (Sum.inr 0) +
          u t (Sum.inl 0) * (dampedOscillatorMatrix γ *ᵥ v t) (Sum.inr 0)) =
      -γ * omega2n (u t) (v t) := by
    rw [omega2nCoordEq]
    simp [dampedOscillatorMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    ring
  rwa [hVal] at hRaw

/-- Exact exponential symplectic-area decay along the damped 1D oscillator flow:
`ω(Φ_t u₀, Φ_t v₀) = exp (-γ * t) * ω(u₀, v₀)` for all `γ, t : ℝ` and all `u₀, v₀`. -/
theorem dampedFlowOmegaDecay (γ : ℝ) (u₀ v₀ : PhaseSpace 1) (t : ℝ) :
    omega2n (matExpFlow (dampedOscillatorMatrix γ) t *ᵥ u₀)
        (matExpFlow (dampedOscillatorMatrix γ) t *ᵥ v₀) =
      Real.exp (-γ * t) * omega2n u₀ v₀ := by
  let u : ℝ → PhaseSpace 1 := fun s => matExpFlow (dampedOscillatorMatrix γ) s *ᵥ u₀
  let v : ℝ → PhaseSpace 1 := fun s => matExpFlow (dampedOscillatorMatrix γ) s *ᵥ v₀
  have hConst : ∀ s : ℝ, Real.exp (γ * s) * omega2n (u s) (v s) = omega2n u₀ v₀ := by
    intro s
    have h := constOfHasDerivAtZero (f := fun τ => Real.exp (γ * τ) * omega2n (u τ) (v τ))
      (fun τ => by
        have hExp : HasDerivAt (fun r => Real.exp (γ * r)) (Real.exp (γ * τ) * γ) τ := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using
            ((hasDerivAt_id τ).const_mul γ).exp
        have hOmega := hasDerivAtDampedOmega γ u v τ
          (fun k => hasDerivAtMatExpTraj (dampedOscillatorMatrix γ) u₀ τ k)
          (fun k => hasDerivAtMatExpTraj (dampedOscillatorMatrix γ) v₀ τ k)
        have hProd := hExp.mul hOmega
        have hZero :
            Real.exp (γ * τ) * γ * omega2n (u τ) (v τ) +
              Real.exp (γ * τ) * (-γ * omega2n (u τ) (v τ)) = 0 := by ring
        rwa [hZero] at hProd) s
    simpa [u, v, matExpFlowZero] using h
  calc
    omega2n (u t) (v t)
        = Real.exp (-γ * t) * (Real.exp (γ * t) * omega2n (u t) (v t)) := by
          rw [← mul_assoc, ← Real.exp_add]
          have hSum : -γ * t + γ * t = 0 := by ring
          rw [hSum, Real.exp_zero, one_mul]
    _ = Real.exp (-γ * t) * omega2n u₀ v₀ := by rw [hConst t]

/-- **Non-Hamiltonian Damping Counterexample (`nonHamiltonianDampingBreaksSymplectic`)**:
for any damping coefficient `γ > 0`, taking the damped 1D oscillator `q̇ = p, ṗ = -q - γ p`
with initial pair `u₀ = Sum.elim ![0] ![1]`, `v₀ = Sum.elim ![1] ![0]` (so `ω(u₀, v₀) = 1`):
1. the generator matrix fails `IsHamiltonianMatrix`;
2. along the exact flow `matExpFlow (dampedOscillatorMatrix γ) t`, the symplectic area decays as
   `ω(u t, v t) = Real.exp (-γ * t) * ω(u₀, v₀)` for all `t : ℝ`;
3. at `t = 1`, `ω(u 1, v 1) ≠ ω(u₀, v₀)` (explicitly `exp (-γ) ≠ 1`). -/
theorem nonHamiltonianDampingBreaksSymplectic {γ : ℝ} (hγ : 0 < γ) :
    let u₀ : PhaseSpace 1 := Sum.elim ![0] ![1]
    let v₀ : PhaseSpace 1 := Sum.elim ![1] ![0]
    let u : ℝ → PhaseSpace 1 := fun t => matExpFlow (dampedOscillatorMatrix γ) t *ᵥ u₀
    let v : ℝ → PhaseSpace 1 := fun t => matExpFlow (dampedOscillatorMatrix γ) t *ᵥ v₀
    ¬ IsHamiltonianMatrix (dampedOscillatorMatrix γ) ∧
    (∀ t : ℝ, omega2n (u t) (v t) = Real.exp (-γ * t) * omega2n u₀ v₀) ∧
    omega2n u₀ v₀ = 1 ∧
    omega2n (u 1) (v 1) ≠ omega2n u₀ v₀ := by
  intro u₀ v₀ u v
  have hOmega0 : omega2n u₀ v₀ = 1 := by
    rw [omega2nCoordEq]
    simp [u₀, v₀]
  have hDecay : ∀ t : ℝ, omega2n (u t) (v t) = Real.exp (-γ * t) * omega2n u₀ v₀ :=
    fun t => dampedFlowOmegaDecay γ u₀ v₀ t
  have hNe : omega2n (u 1) (v 1) ≠ omega2n u₀ v₀ := by
    rw [hDecay 1, hOmega0, mul_one, mul_one]
    exact ne_of_lt (Real.exp_lt_one_iff.mpr (by linarith))
  exact ⟨dampedOscillatorNotHamiltonian hγ.ne', hDecay, hOmega0, hNe⟩

end Dao.Analysis.Dynamics.SymplecticPoisson
