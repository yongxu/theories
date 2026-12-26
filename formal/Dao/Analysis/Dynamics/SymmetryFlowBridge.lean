import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Linear Representations, Invariant Decoupling & Continuous-Time Flows

**Main theorem.** `equivariantProjectionDecouplesDynamics`: any idempotent linear projection `P` commuting with `T` commutes with all iterates `T^[n]`, preserves both `range P` and `ker P`, and splits trajectories into their direct sum.

Proved inside this model:
1. **Linear Group Representations & Invariant Subspace Decoupling**:
   - `LinearRep`, `Intertwiner`, `fixedSubspace`, `intertwinerPreservesFixedSubspace`,
     `intertwinerIter`, `intertwinerIterPreservesFixedSubspace`.
   - `equivariantProjectionDecouplesDynamics`: any idempotent linear projection `P : V →ₗ[ℝ] V`
     commuting with `T : V →ₗ[ℝ] V` commutes with `T^[n]`, leaves both `range P` and `ker P`
     invariant under `T^[n]`, and yields the direct-sum step decomposition
     `T^[n] v = T^[n] (P v) + T^[n] (v - P v)`.
   - `involutiveSymProjection` / `involutiveAntiSymProjection` and `finiteAvgProjection`:
     explicit idempotent equivariant projections linking `LinearRep` and `Intertwiner` directly
     to `equivariantProjectionDecouplesDynamics` (including `range (finiteAvgProjection ρ) = fixedSubspace ρ`).
   - `nonIntertwiningBreaksDecoupling`: explicit 2D symmetry-breaking shear perturbation
     `T_ε (x, y) = (x + ε * y, y)` (`ε ≠ 0`) that fails to intertwine the `ZMod 2` swap
     representation, fails to commute with the symmetric projection `P₊`, destroys invariance of
     both `range P₊` and `ker P₊`, and couples the `y`-axis into the `x`-axis.
2. **Continuous-Time Semigroup Flow & Conservation Bridge**:
   - `SemiFlow` (for `t, s ≥ 0`) and `GroupFlow` (for all `t, s : ℝ`, coercing to `SemiFlow`).
   - `semiflowSamplesToDiscreteIter`: `Φ (n * Δt) x = (Φ Δt)^[n] x` for all `n : ℕ` and `Δt ≥ 0`.
   - `commutingSymmetryPreservesOrbitInvariant` and `orbitFlowPreservesSymInvariant`, plus
     `linearSemiFlowIntertwinerBridge` uniting Parts 1 and 2 via stroboscopic sampling.
   - `rotGroupFlow` / `rotSemiFlow` / `rotLinearRep` and `rotationalNormConserved`: explicit 2D
     rotation flow conserving `x^2 + y^2` for all `t : ℝ`, paired with the stroboscopic return
     witness `rotationalPeriodicSampling`.
   - `dissipativeScalingBreaksNorm`: explicit 2D scaling flow `scaleAct γ t (x, y) = e^{-γt} (x, y)`
     that remains `SO(2)`-equivariant yet strictly decreases `x^2 + y^2` for all `γ > 0`, `t > 0`,
     and `p ≠ (0, 0)`, showing that commuting symmetry alone does not entail norm conservation.

External assumptions & scope:
- Rank-1 Mathlib module (`Dao.Analysis.Dynamics`).
- Does not claim that any empirical physical or software system realizes a given `LinearRep` or `SemiFlow`.
-/

namespace Dao.Analysis.Dynamics.SymmetryFlowBridge

open scoped BigOperators

/-! ## 1. Linear Group Representations & Invariant Subspace Decoupling -/

section LinearRepresentations

variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A real linear representation of a group `G` on a real vector space `V`. -/
structure LinearRep (G : Type*) [Group G] (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- Action of `g : G` as a linear endomorphism of `V`. -/
  act : G → V →ₗ[ℝ] V
  /-- The identity group element acts as the identity map. -/
  map_one : act 1 = LinearMap.id
  /-- Group multiplication corresponds to composition of linear maps. -/
  map_mul : ∀ g h : G, act (g * h) = (act g).comp (act h)

namespace LinearRep

/-- Pointwise identity action law. -/
@[simp] theorem actOne (ρ : LinearRep G V) (v : V) : ρ.act 1 v = v := by
  simpa using congrArg (fun f : V →ₗ[ℝ] V => f v) ρ.map_one

/-- Pointwise composition law. -/
@[simp] theorem actMul (ρ : LinearRep G V) (g h : G) (v : V) :
    ρ.act (g * h) v = ρ.act g (ρ.act h v) := by
  simpa [LinearMap.comp_apply] using congrArg (fun f : V →ₗ[ℝ] V => f v) (ρ.map_mul g h)

/-- Left inverse action law `ρ(g⁻¹) (ρ(g) v) = v`. -/
@[simp] theorem actInvSelf (ρ : LinearRep G V) (g : G) (v : V) :
    ρ.act g⁻¹ (ρ.act g v) = v := by
  rw [← ρ.actMul, inv_mul_cancel, ρ.actOne]

/-- Right inverse action law `ρ(g) (ρ(g⁻¹) v) = v`. -/
@[simp] theorem actSelfInv (ρ : LinearRep G V) (g : G) (v : V) :
    ρ.act g (ρ.act g⁻¹ v) = v := by
  rw [← ρ.actMul, mul_inv_cancel, ρ.actOne]

/-- Every element of a group representation acts by a linear automorphism. -/
def toLinearEquiv (ρ : LinearRep G V) (g : G) : V ≃ₗ[ℝ] V where
  toLinearMap := ρ.act g
  invFun := ρ.act g⁻¹
  left_inv := ρ.actInvSelf g
  right_inv := ρ.actSelfInv g

/-- The fixed-point (`G`-invariant) submodule `{v ∈ V | ∀ g, ρ(g) v = v}`. -/
def fixedSubspace (ρ : LinearRep G V) : Submodule ℝ V where
  carrier := {v : V | ∀ g : G, ρ.act g v = v}
  add_mem' := by
    intro u v hu hv g
    rw [map_add, hu g, hv g]
  zero_mem' := by
    intro g
    exact map_zero (ρ.act g)
  smul_mem' := by
    intro c v hv g
    rw [map_smul, hv g]

theorem memFixedSubspaceIff (ρ : LinearRep G V) (v : V) :
    v ∈ ρ.fixedSubspace ↔ ∀ g : G, ρ.act g v = v := Iff.rfl

end LinearRep

/-- A linear operator `T : V →ₗ[ℝ] V` intertwines `ρ` when it commutes with every `ρ(g)`. -/
def Intertwiner (ρ : LinearRep G V) (T : V →ₗ[ℝ] V) : Prop :=
  ∀ (g : G) (v : V), T (ρ.act g v) = ρ.act g (T v)

/-- Any intertwiner maps the fixed-point subspace into itself. -/
theorem intertwinerPreservesFixedSubspace (ρ : LinearRep G V) (T : V →ₗ[ℝ] V)
    (hT : Intertwiner ρ T) {v : V} (hv : v ∈ ρ.fixedSubspace) :
    T v ∈ ρ.fixedSubspace := by
  intro g
  rw [← hT g v, hv g]

/-- Every discrete iterate `T^[n]` of an intertwiner is again an intertwiner. -/
theorem intertwinerIter (ρ : LinearRep G V) (T : V →ₗ[ℝ] V)
    (hT : Intertwiner ρ T) (n : ℕ) (g : G) (v : V) :
    T^[n] (ρ.act g v) = ρ.act g (T^[n] v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    rw [hT g v, ih (T v)]

/-- Every discrete iterate `T^[n]` of an intertwiner preserves the fixed-point subspace. -/
theorem intertwinerIterPreservesFixedSubspace (ρ : LinearRep G V) (T : V →ₗ[ℝ] V)
    (hT : Intertwiner ρ T) (n : ℕ) {v : V} (hv : v ∈ ρ.fixedSubspace) :
    T^[n] v ∈ ρ.fixedSubspace := by
  intro g
  rw [← intertwinerIter ρ T hT n g v, hv g]

/-- Iterating a linear map preserves linearity (expressed pointwise). -/
theorem linearIter_map_add (T : V →ₗ[ℝ] V) (n : ℕ) (u v : V) :
    T^[n] (u + v) = T^[n] u + T^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply, map_add]
    exact ih (T u) (T v)

/-- **Equivariant Projection Decoupling Theorem**:
If an idempotent linear projection `P : V →ₗ[ℝ] V` commutes with `T : V →ₗ[ℝ] V`, then for every
step count `n : ℕ`:
1. `P` commutes with `T^[n]`: `P (T^[n] v) = T^[n] (P v)`;
2. `T^[n]` leaves `LinearMap.range P` invariant;
3. `T^[n]` leaves `LinearMap.ker P` invariant;
4. Every trajectory decomposes cleanly across `range P ⊕ ker P`:
   `T^[n] v = T^[n] (P v) + T^[n] (v - P v)` with components in `range P` and `ker P`. -/
theorem equivariantProjectionDecouplesDynamics
    (P T : V →ₗ[ℝ] V)
    (hIdem : P.comp P = P)
    (hComm : ∀ v : V, P (T v) = T (P v)) :
    (∀ (n : ℕ) (v : V), P (T^[n] v) = T^[n] (P v)) ∧
    (∀ (n : ℕ) {v : V}, v ∈ LinearMap.range P → T^[n] v ∈ LinearMap.range P) ∧
    (∀ (n : ℕ) {v : V}, v ∈ LinearMap.ker P → T^[n] v ∈ LinearMap.ker P) ∧
    (∀ (n : ℕ) (v : V),
      T^[n] v = T^[n] (P v) + T^[n] (v - P v) ∧
      T^[n] (P v) ∈ LinearMap.range P ∧
      T^[n] (v - P v) ∈ LinearMap.ker P) := by
  have hP_iter : ∀ (n : ℕ) (v : V), P (T^[n] v) = T^[n] (P v) := by
    intro n
    induction n with
    | zero => intro v; rfl
    | succ n ih =>
      intro v
      simp only [Function.iterate_succ_apply]
      rw [ih (T v), hComm v]
  have hP_idem_apply : ∀ v : V, P (P v) = P v := by
    intro v
    exact congrArg (fun f : V →ₗ[ℝ] V => f v) hIdem
  have hRange : ∀ (n : ℕ) {v : V}, v ∈ LinearMap.range P → T^[n] v ∈ LinearMap.range P := by
    intro n v hv
    rcases hv with ⟨w, rfl⟩
    refine ⟨T^[n] w, ?_⟩
    exact hP_iter n w
  have hKer : ∀ (n : ℕ) {v : V}, v ∈ LinearMap.ker P → T^[n] v ∈ LinearMap.ker P := by
    intro n v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hP_iter n v, hv]
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply, map_zero, ih]
  refine ⟨hP_iter, hRange, hKer, ?_⟩
  intro n v
  refine ⟨?_, ?_, ?_⟩
  · have hsplit : v = P v + (v - P v) := by abel
    conv_lhs => rw [hsplit]
    exact linearIter_map_add T n (P v) (v - P v)
  · exact hRange n ⟨v, rfl⟩
  · apply hKer n
    rw [LinearMap.mem_ker, map_sub, hP_idem_apply, sub_self]

/-- Symmetric projection `P₊ v = (1/2) • (v + s v)` associated with an involution `s`. -/
noncomputable def involutiveSymProjection (s : V →ₗ[ℝ] V) : V →ₗ[ℝ] V :=
  ((2 : ℝ)⁻¹) • (LinearMap.id + s)

/-- Antisymmetric projection `P₋ v = (1/2) • (v - s v)` associated with an involution `s`. -/
noncomputable def involutiveAntiSymProjection (s : V →ₗ[ℝ] V) : V →ₗ[ℝ] V :=
  ((2 : ℝ)⁻¹) • (LinearMap.id - s)

theorem involutiveSymProjection_comp_self (s : V →ₗ[ℝ] V) (hs : s.comp s = LinearMap.id) :
    (involutiveSymProjection s).comp (involutiveSymProjection s) = involutiveSymProjection s := by
  ext v
  have hss : s (s v) = v := congrArg (fun f : V →ₗ[ℝ] V => f v) hs
  simp only [LinearMap.comp_apply, involutiveSymProjection, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.id_apply, map_smul, map_add, hss]
  rw [← smul_add]
  have hsum : v + s v + (s v + v) = (2 : ℝ) • (v + s v) := by
    rw [two_smul]
    abel
  rw [hsum, smul_smul, smul_smul]
  have hcoeff : (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ * 2 = (2 : ℝ)⁻¹ := by norm_num
  rw [hcoeff]

theorem involutiveSymProjection_comm (s T : V →ₗ[ℝ] V) (hT : ∀ v : V, T (s v) = s (T v)) :
    ∀ v : V, involutiveSymProjection s (T v) = T (involutiveSymProjection s v) := by
  intro v
  simp only [involutiveSymProjection, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, map_smul, map_add, hT v]

/-- Reynolds averaging projection onto the fixed subspace of a finite group representation. -/
noncomputable def finiteAvgProjection [Fintype G] (ρ : LinearRep G V) : V →ₗ[ℝ] V :=
  ((Fintype.card G : ℝ)⁻¹) • ∑ g : G, ρ.act g

theorem finiteAvgProjection_apply [Fintype G] (ρ : LinearRep G V) (v : V) :
    finiteAvgProjection ρ v = ((Fintype.card G : ℝ)⁻¹) • ∑ g : G, ρ.act g v := by
  simp [finiteAvgProjection, LinearMap.sum_apply]

theorem finiteAvgProjection_fixed [Fintype G] (ρ : LinearRep G V) (h : G) (v : V) :
    ρ.act h (finiteAvgProjection ρ v) = finiteAvgProjection ρ v := by
  rw [finiteAvgProjection_apply, map_smul, map_sum]
  congr 1
  calc
    ∑ g : G, ρ.act h (ρ.act g v) = ∑ g : G, ρ.act (h * g) v := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← ρ.actMul]
    _ = ∑ g : G, ρ.act g v := by
      exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => ρ.act g v)

theorem finiteAvgProjection_eq_self_of_fixed [Fintype G] (ρ : LinearRep G V) {v : V}
    (hv : v ∈ ρ.fixedSubspace) :
    finiteAvgProjection ρ v = v := by
  rw [finiteAvgProjection_apply]
  have hsum : ∑ g : G, ρ.act g v = (Fintype.card G : ℝ) • v := by
    calc
      ∑ g : G, ρ.act g v = ∑ _g : G, v := Finset.sum_congr rfl fun g _ => hv g
      _ = Fintype.card G • v := by simp
      _ = (Fintype.card G : ℝ) • v := by rw [Nat.cast_smul_eq_nsmul]
  rw [hsum, smul_smul]
  have hpos : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [inv_mul_cancel₀ hpos, one_smul]

/-- The Reynolds averaging projection is idempotent. -/
theorem finiteAvgProjection_comp_self [Fintype G] (ρ : LinearRep G V) :
    (finiteAvgProjection ρ).comp (finiteAvgProjection ρ) = finiteAvgProjection ρ := by
  ext v
  simp only [LinearMap.comp_apply]
  exact finiteAvgProjection_eq_self_of_fixed ρ (fun g => finiteAvgProjection_fixed ρ g v)

/-- The image of the Reynolds averaging projection is exactly `ρ.fixedSubspace`. -/
theorem rangeFiniteAvgProjection [Fintype G] (ρ : LinearRep G V) :
    LinearMap.range (finiteAvgProjection ρ) = ρ.fixedSubspace := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩ g
    exact finiteAvgProjection_fixed ρ g w
  · intro hv
    exact ⟨v, finiteAvgProjection_eq_self_of_fixed ρ hv⟩

/-- Every intertwiner commutes with the Reynolds averaging projection. -/
theorem finiteAvgProjection_comm [Fintype G] (ρ : LinearRep G V) (T : V →ₗ[ℝ] V)
    (hT : Intertwiner ρ T) (v : V) :
    finiteAvgProjection ρ (T v) = T (finiteAvgProjection ρ v) := by
  rw [finiteAvgProjection_apply, finiteAvgProjection_apply, map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun g _ => (hT g v).symm

/-- Corollary combining Reynolds averaging with `equivariantProjectionDecouplesDynamics`:
every intertwiner of a finite-group representation decouples `T^[n]` across
`ρ.fixedSubspace` and `ker (finiteAvgProjection ρ)`. -/
theorem finiteRepIntertwinerDecouples [Fintype G] (ρ : LinearRep G V) (T : V →ₗ[ℝ] V)
    (hT : Intertwiner ρ T) :
    (∀ (n : ℕ) (v : V),
      finiteAvgProjection ρ (T^[n] v) = T^[n] (finiteAvgProjection ρ v)) ∧
    (∀ (n : ℕ) {v : V}, v ∈ ρ.fixedSubspace → T^[n] v ∈ ρ.fixedSubspace) ∧
    (∀ (n : ℕ) {v : V},
      v ∈ LinearMap.ker (finiteAvgProjection ρ) →
      T^[n] v ∈ LinearMap.ker (finiteAvgProjection ρ)) := by
  have h := equivariantProjectionDecouplesDynamics
    (finiteAvgProjection ρ) T (finiteAvgProjection_comp_self ρ) (finiteAvgProjection_comm ρ T hT)
  refine ⟨h.1, ?_, h.2.2.1⟩
  intro n v hv
  rw [← rangeFiniteAvgProjection ρ] at hv ⊢
  exact h.2.1 n hv

end LinearRepresentations

/-! ### Explicit 2D Symmetry-Breaking Perturbation Witness -/

section SymmetryBreakingWitness

/-- Coordinate-swap linear involution on `ℝ × ℝ`. -/
def swapMap : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.2, p.1)
  map_add' p q := by ext <;> simp
  map_smul' c p := by ext <;> simp

theorem swapMap_comp_self : swapMap.comp swapMap = LinearMap.id := by
  ext <;> simp [swapMap]

/-- `ℤ/2` (`Multiplicative (ZMod 2)`) swap representation on `ℝ × ℝ`. -/
def swapRep : LinearRep (Multiplicative (ZMod 2)) (ℝ × ℝ) where
  act g := if Multiplicative.toAdd g = 0 then LinearMap.id else swapMap
  map_one := by simp
  map_mul g h := by
    apply LinearMap.ext
    intro p
    have hg : Multiplicative.toAdd g = 0 ∨ Multiplicative.toAdd g = 1 := by
      generalize Multiplicative.toAdd g = x
      fin_cases x
      · left; rfl
      · right; rfl
    have hh : Multiplicative.toAdd h = 0 ∨ Multiplicative.toAdd h = 1 := by
      generalize Multiplicative.toAdd h = x
      fin_cases x
      · left; rfl
      · right; rfl
    rcases hg with hg | hg <;> rcases hh with hh | hh
    · simp [hg, hh]
    · simp [hg, hh]
    · simp [hg, hh]
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp [hg, hh, h11, swapMap]

/-- Symmetric projection `P₊ (x, y) = ((x + y)/2, (x + y)/2)` for `swapMap`. -/
noncomputable def swapSymProj : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  involutiveSymProjection swapMap

theorem swapSymProj_apply (p : ℝ × ℝ) :
    swapSymProj p = ((p.1 + p.2) / 2, (p.1 + p.2) / 2) := by
  ext <;> simp [swapSymProj, involutiveSymProjection, swapMap, div_eq_inv_mul] <;> ring

/-- Unperturbed diagonal-identity dynamics vs. off-diagonal shear perturbation
`T_ε (x, y) = (x + ε * y, y)`. -/
def shearPerturb (ε : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 + ε * p.2, p.2)
  map_add' p q := by ext <;> (simp; try ring)
  map_smul' c p := by ext <;> (simp; try ring)

/-- At `ε = 0`, `shearPerturb 0` is the identity, so it intertwines `swapRep` and commutes
with `swapSymProj`. -/
theorem shearZero_intertwines :
    Intertwiner swapRep (shearPerturb 0) ∧
    (∀ p : ℝ × ℝ, swapSymProj (shearPerturb 0 p) = shearPerturb 0 (swapSymProj p)) := by
  have h0 : shearPerturb 0 = LinearMap.id := by
    ext <;> simp [shearPerturb]
  rw [h0]
  exact ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- **Sharpness Witness (`nonIntertwiningBreaksDecoupling`)**:
For every nonzero off-diagonal coupling `ε ≠ 0`, `shearPerturb ε`:
1. is NOT an intertwiner of `swapRep`;
2. does NOT commute with the symmetric projection `swapSymProj`;
3. breaks invariance of `range swapSymProj` (sends `(1, 1) ∈ range swapSymProj` outside it);
4. breaks invariance of `ker swapSymProj` (sends `(1, -1) ∈ ker swapSymProj` outside it);
5. couples the `y`-axis into the `x`-axis (`(shearPerturb ε (0, 1)).1 = ε ≠ 0`). -/
theorem nonIntertwiningBreaksDecoupling (ε : ℝ) (hε : ε ≠ 0) :
    ¬ Intertwiner swapRep (shearPerturb ε) ∧
    ¬ (∀ p : ℝ × ℝ, swapSymProj (shearPerturb ε p) = shearPerturb ε (swapSymProj p)) ∧
    ((1, 1) ∈ LinearMap.range swapSymProj ∧
      shearPerturb ε (1, 1) ∉ LinearMap.range swapSymProj) ∧
    ((1, -1) ∈ LinearMap.ker swapSymProj ∧
      shearPerturb ε (1, -1) ∉ LinearMap.ker swapSymProj) ∧
    (shearPerturb ε (0, 1)).1 ≠ 0 := by
  have hNotIntertwine : ¬ Intertwiner swapRep (shearPerturb ε) := by
    intro hInt
    have h := hInt (Multiplicative.ofAdd (1 : ZMod 2)) (1, 0)
    have h1 : (1 : ZMod 2) ≠ 0 := by decide
    have hfst := congrArg Prod.fst h
    simp [swapRep, h1, shearPerturb, swapMap] at hfst
    exact hε hfst
  have hNotComm : ¬ (∀ p : ℝ × ℝ,
      swapSymProj (shearPerturb ε p) = shearPerturb ε (swapSymProj p)) := by
    intro hComm
    have h := congrArg Prod.snd (hComm (1, -1))
    rw [swapSymProj_apply, swapSymProj_apply] at h
    simp only [shearPerturb, LinearMap.coe_mk, AddHom.coe_mk] at h
    exact hε (by linarith)
  have hRangeIn : (1, 1) ∈ LinearMap.range swapSymProj := by
    refine ⟨(1, 1), ?_⟩
    rw [swapSymProj_apply]
    norm_num
  have hRangeOut : shearPerturb ε (1, 1) ∉ LinearMap.range swapSymProj := by
    rintro ⟨q, hq⟩
    rw [swapSymProj_apply] at hq
    have h1 := congrArg Prod.fst hq
    have h2 := congrArg Prod.snd hq
    simp only [shearPerturb, LinearMap.coe_mk, AddHom.coe_mk] at h1 h2
    exact hε (by linarith)
  have hKerIn : (1, -1) ∈ LinearMap.ker swapSymProj := by
    rw [LinearMap.mem_ker, swapSymProj_apply]
    norm_num
  have hKerOut : shearPerturb ε (1, -1) ∉ LinearMap.ker swapSymProj := by
    rw [LinearMap.mem_ker, swapSymProj_apply]
    intro h
    have hfst := congrArg Prod.fst h
    simp only [shearPerturb, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_zero] at hfst
    exact hε (by linarith)
  have hAxisCouple : (shearPerturb ε (0, 1)).1 ≠ 0 := by
    simp [shearPerturb, hε]
  exact ⟨hNotIntertwine, hNotComm, ⟨hRangeIn, hRangeOut⟩, ⟨hKerIn, hKerOut⟩, hAxisCouple⟩

end SymmetryBreakingWitness

/-! ## 2. Continuous-Time Semigroup Flow & Conservation Bridge -/

section ContinuousFlows

/-- A continuous-time additive semiflow `Φ : ℝ → S → S` defined for nonnegative times `t, s ≥ 0`. -/
structure SemiFlow (S : Type*) where
  /-- Flow map at elapsed time `t`. -/
  act : ℝ → S → S
  /-- Zero elapsed time fixes every state. -/
  map_zero : ∀ x : S, act 0 x = x
  /-- Semigroup addition law for nonnegative times `t, s ≥ 0`. -/
  map_add : ∀ {t s : ℝ}, 0 ≤ t → 0 ≤ s → ∀ x : S, act (t + s) x = act t (act s x)

/-- A continuous-time additive group flow `Φ : ℝ → S → S` satisfying the addition law for all `t, s : ℝ`. -/
structure GroupFlow (S : Type*) where
  /-- Flow map at time `t : ℝ`. -/
  act : ℝ → S → S
  /-- Zero time fixes every state. -/
  map_zero : ∀ x : S, act 0 x = x
  /-- Group addition law for all `t, s : ℝ`. -/
  map_add_all : ∀ (t s : ℝ) (x : S), act (t + s) x = act t (act s x)

/-- Forget negative times to view any `GroupFlow` as a `SemiFlow`. -/
def GroupFlow.toSemiFlow {S : Type*} (Φ : GroupFlow S) : SemiFlow S where
  act := Φ.act
  map_zero := Φ.map_zero
  map_add _ _ x := Φ.map_add_all _ _ x

/-- Inverse flow law for a `GroupFlow`. -/
theorem GroupFlow.actNegSelf {S : Type*} (Φ : GroupFlow S) (t : ℝ) (x : S) :
    Φ.act (-t) (Φ.act t x) = x := by
  rw [← Φ.map_add_all, neg_add_cancel, Φ.map_zero]

/-- **Sampling Bridge (`semiflowSamplesToDiscreteIter`)**:
Evaluating a continuous-time semiflow at stroboscopic times `n * Δt` (`Δt ≥ 0`) equals the
`n`-th discrete iterate of the single-step map `Φ.act Δt`. -/
theorem semiflowSamplesToDiscreteIter {S : Type*} (Φ : SemiFlow S)
    (Δt : ℝ) (hΔt : 0 ≤ Δt) (n : ℕ) (x : S) :
    Φ.act ((n : ℝ) * Δt) x = (Φ.act Δt)^[n] x := by
  induction n with
  | zero =>
    simp [Φ.map_zero]
  | succ n ih =>
    have hn : 0 ≤ (n : ℝ) * Δt := mul_nonneg (Nat.cast_nonneg n) hΔt
    have hstep : ((n + 1 : ℕ) : ℝ) * Δt = Δt + (n : ℝ) * Δt := by
      push_cast
      ring
    rw [hstep, Φ.map_add hΔt hn x, ih, Function.iterate_succ_apply']

/-- **A symmetry carries conserved quantities to conserved quantities
(`commutingSymmetryPreservesOrbitInvariant`)**:
If a state transformation `g : S → S` commutes with `Φ.act t` for every `t ≥ 0`, then:
1. `Φ.act t` preserves the fixed-point set `{x | g x = x}`;
2. `Φ.act t` is equivariant with respect to the entire discrete `g`-orbit `g^[k]`;
3. For any observable `I : S → α` conserved along `Φ`, the symmetry-shifted observable
   `x ↦ I (g x)` is also conserved along every forward orbit of `Φ`. -/
theorem commutingSymmetryPreservesOrbitInvariant
    {S α : Type*} (Φ : SemiFlow S) (g : S → S)
    (hComm : ∀ {t : ℝ}, 0 ≤ t → ∀ x : S, g (Φ.act t x) = Φ.act t (g x)) :
    (∀ {t : ℝ}, 0 ≤ t → ∀ {x : S}, g x = x → g (Φ.act t x) = Φ.act t x) ∧
    (∀ {t : ℝ}, 0 ≤ t → ∀ (k : ℕ) (x : S), g^[k] (Φ.act t x) = Φ.act t (g^[k] x)) ∧
    (∀ (I : S → α),
      (∀ {t : ℝ}, 0 ≤ t → ∀ x : S, I (Φ.act t x) = I x) →
      ∀ {t : ℝ}, 0 ≤ t → ∀ x : S, I (g (Φ.act t x)) = I (g x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht x hx
    rw [hComm ht x, hx]
  · intro t ht k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      simp only [Function.iterate_succ_apply]
      rw [hComm ht x, ih (g x)]
  · intro I hI t ht x
    rw [hComm ht x, hI ht (g x)]

/-- If a flow `Φ` always evolves inside the orbits of a group action `act : G → S → S`, then
every `G`-invariant observable `I : S → α` is conserved along all forward orbits of `Φ`. -/
theorem orbitFlowPreservesSymInvariant
    {G S α : Type*} (Φ : SemiFlow S) (act : G → S → S) (I : S → α)
    (hOrbit : ∀ {t : ℝ}, 0 ≤ t → ∀ x : S, ∃ g : G, Φ.act t x = act g x)
    (hInv : ∀ (g : G) (x : S), I (act g x) = I x)
    {t : ℝ} (ht : 0 ≤ t) (x : S) :
    I (Φ.act t x) = I x := by
  rcases hOrbit ht x with ⟨g, hg⟩
  rw [hg, hInv g x]

/-- **Unified Representation–Flow Sampling Bridge (`linearSemiFlowIntertwinerBridge`)**:
When a continuous-time semiflow acts by linear intertwiners of a representation `ρ`, every
stroboscopic sample `Φ (n * Δt)` preserves `ρ.fixedSubspace`, and any idempotent linear
projection `P` commuting with `Φ Δt` decouples `Φ (n * Δt)` onto `range P` and `ker P`. -/
theorem linearSemiFlowIntertwinerBridge
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℝ V]
    (ρ : LinearRep G V) (Φ : SemiFlow V) (Tstep : ℝ → V →ₗ[ℝ] V)
    (hRealize : ∀ (t : ℝ) (v : V), Φ.act t v = Tstep t v)
    (hInt : ∀ {t : ℝ}, 0 ≤ t → Intertwiner ρ (Tstep t))
    (P : V →ₗ[ℝ] V) (hIdem : P.comp P = P)
    (Δt : ℝ) (hΔt : 0 ≤ Δt)
    (hPComm : ∀ v : V, P (Tstep Δt v) = Tstep Δt (P v)) :
    (∀ (n : ℕ) {v : V}, v ∈ ρ.fixedSubspace → Φ.act ((n : ℝ) * Δt) v ∈ ρ.fixedSubspace) ∧
    (∀ (n : ℕ) (v : V), P (Φ.act ((n : ℝ) * Δt) v) = Φ.act ((n : ℝ) * Δt) (P v)) ∧
    (∀ (n : ℕ) {v : V}, v ∈ LinearMap.range P → Φ.act ((n : ℝ) * Δt) v ∈ LinearMap.range P) ∧
    (∀ (n : ℕ) {v : V}, v ∈ LinearMap.ker P → Φ.act ((n : ℝ) * Δt) v ∈ LinearMap.ker P) := by
  have hIterEq : ∀ (n : ℕ) (v : V), Φ.act ((n : ℝ) * Δt) v = (Tstep Δt)^[n] v := by
    intro n v
    rw [semiflowSamplesToDiscreteIter Φ Δt hΔt n v]
    have hfun : Φ.act Δt = (Tstep Δt : V → V) := funext (hRealize Δt)
    rw [hfun]
  have hDec := equivariantProjectionDecouplesDynamics P (Tstep Δt) hIdem hPComm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n v hv
    rw [hIterEq n v]
    exact intertwinerIterPreservesFixedSubspace ρ (Tstep Δt) (hInt hΔt) n hv
  · intro n v
    rw [hIterEq n v, hIterEq n (P v)]
    exact hDec.1 n v
  · intro n v hv
    rw [hIterEq n v]
    exact hDec.2.1 n hv
  · intro n v hv
    rw [hIterEq n v]
    exact hDec.2.2.1 n hv

end ContinuousFlows

/-! ### Explicit 2D Rotational Conservation Witness & Dissipative Scaling Counterexample -/

section PlanarFlows

/-- Squared Euclidean norm `x^2 + y^2` on `ℝ × ℝ`. -/
def normSq2D (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2

/-- Planar rotation flow by angle `t : ℝ`. -/
noncomputable def rotAct (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.cos t - p.2 * Real.sin t, p.1 * Real.sin t + p.2 * Real.cos t)

/-- Planar rotation is a genuine continuous-time additive `GroupFlow` on `ℝ × ℝ`. -/
noncomputable def rotGroupFlow : GroupFlow (ℝ × ℝ) where
  act := rotAct
  map_zero p := by
    ext <;> simp [rotAct]
  map_add_all t s p := by
    ext <;> simp only [rotAct, Real.cos_add, Real.sin_add] <;> ring

/-- Induced `SemiFlow` of planar rotations. -/
noncomputable def rotSemiFlow : SemiFlow (ℝ × ℝ) := rotGroupFlow.toSemiFlow

/-- Planar rotation viewed as a linear endomorphism of `ℝ × ℝ`. -/
noncomputable def rotLinearMap (t : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun := rotAct t
  map_add' p q := by ext <;> simp [rotAct] <;> ring
  map_smul' c p := by ext <;> simp [rotAct] <;> ring

/-- Planar rotations form a genuine linear group representation of `(ℝ, +)` (`Multiplicative ℝ`). -/
noncomputable def rotLinearRep : LinearRep (Multiplicative ℝ) (ℝ × ℝ) where
  act g := rotLinearMap (Multiplicative.toAdd g)
  map_one := by
    apply LinearMap.ext
    intro p
    simp [rotLinearMap, rotAct]
  map_mul g h := by
    apply LinearMap.ext
    intro p
    have hadd := rotGroupFlow.map_add_all (Multiplicative.toAdd g) (Multiplicative.toAdd h) p
    change rotAct (Multiplicative.toAdd (g * h)) p =
      rotAct (Multiplicative.toAdd g) (rotAct (Multiplicative.toAdd h) p)
    rw [toAdd_mul]
    exact hadd

/-- Rotations commute with one another (`SO(2)` is abelian). -/
theorem rotAct_comm (s t : ℝ) (p : ℝ × ℝ) :
    rotAct s (rotAct t p) = rotAct t (rotAct s p) := by
  change rotGroupFlow.act s (rotGroupFlow.act t p) = rotGroupFlow.act t (rotGroupFlow.act s p)
  rw [← rotGroupFlow.map_add_all, add_comm, rotGroupFlow.map_add_all]

/-- **Explicit Rotational Conservation Witness (`rotationalNormConserved`)**:
The continuous-time planar rotation flow conserves `x^2 + y^2` for every time `t : ℝ` and every
initial state `p : ℝ × ℝ`. -/
theorem rotationalNormConserved (t : ℝ) (p : ℝ × ℝ) :
    normSq2D (rotAct t p) = normSq2D p := by
  unfold normSq2D rotAct
  have hpyth := Real.sin_sq_add_cos_sq t
  nlinarith [sq_nonneg p.1, sq_nonneg p.2]

/-- Stroboscopic sampling corollary: iterating a rotation of angle `2π / k` (`k ≥ 1`) exactly
`k` times returns every point `p : ℝ × ℝ` to itself. -/
theorem rotationalPeriodicSampling (k : ℕ) (hk : 0 < k) (p : ℝ × ℝ) :
    (rotAct (2 * Real.pi / (k : ℝ)))^[k] p = p := by
  have hΔt : 0 ≤ 2 * Real.pi / (k : ℝ) := by positivity
  have hsamp := semiflowSamplesToDiscreteIter rotSemiFlow (2 * Real.pi / (k : ℝ)) hΔt k p
  change (rotSemiFlow.act (2 * Real.pi / (k : ℝ)))^[k] p = p
  rw [← hsamp]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hangle : (k : ℝ) * (2 * Real.pi / (k : ℝ)) = 2 * Real.pi := by
    field_simp [hk_ne]
  rw [hangle]
  ext <;> simp [rotSemiFlow, GroupFlow.toSemiFlow, rotGroupFlow, rotAct, Real.cos_two_pi, Real.sin_two_pi]

/-- Dissipative isotropic scaling flow `Φ_γ(t)(x, y) = e^{-γt} (x, y)` on `ℝ × ℝ`. -/
noncomputable def scaleAct (γ t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.exp (-γ * t) * p.1, Real.exp (-γ * t) * p.2)

/-- Isotropic scaling is a genuine continuous-time additive `GroupFlow` on `ℝ × ℝ`. -/
noncomputable def scaleGroupFlow (γ : ℝ) : GroupFlow (ℝ × ℝ) where
  act := scaleAct γ
  map_zero p := by
    ext <;> simp [scaleAct]
  map_add_all t s p := by
    ext <;> simp only [scaleAct] <;>
    rw [show -γ * (t + s) = -γ * t + -γ * s by ring, Real.exp_add] <;> ring

/-- Induced `SemiFlow` of isotropic scaling. -/
noncomputable def scaleSemiFlow (γ : ℝ) : SemiFlow (ℝ × ℝ) := (scaleGroupFlow γ).toSemiFlow

/-- Exact scaling law for the squared Euclidean norm under `scaleAct`. -/
theorem scaleAct_normSq2D (γ t : ℝ) (p : ℝ × ℝ) :
    normSq2D (scaleAct γ t p) = Real.exp (-2 * γ * t) * normSq2D p := by
  unfold normSq2D scaleAct
  have hexp : Real.exp (-γ * t) ^ 2 = Real.exp (-2 * γ * t) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  calc
    (Real.exp (-γ * t) * p.1) ^ 2 + (Real.exp (-γ * t) * p.2) ^ 2
        = Real.exp (-γ * t) ^ 2 * (p.1 ^ 2 + p.2 ^ 2) := by ring
    _ = Real.exp (-2 * γ * t) * (p.1 ^ 2 + p.2 ^ 2) := by rw [hexp]

/-- Isotropic scaling still commutes with every planar rotation (`SO(2)`-equivariant). -/
theorem scaleAct_comm_rotAct (γ t θ : ℝ) (p : ℝ × ℝ) :
    scaleAct γ t (rotAct θ p) = rotAct θ (scaleAct γ t p) := by
  ext <;> simp [scaleAct, rotAct] <;> ring

/-- **Sharpness Counterexample (`dissipativeScalingBreaksNorm`)**:
For every positive damping rate `γ > 0`, every positive time `t > 0`, and every nonzero state
`p ≠ (0, 0)`, the scaling flow `scaleAct γ` strictly contracts `x^2 + y^2` (hence breaks norm
conservation), even though it commutes with every rotation in `SO(2)`. -/
theorem dissipativeScalingBreaksNorm (γ t : ℝ) (hγ : 0 < γ) (ht : 0 < t)
    (p : ℝ × ℝ) (hp : p ≠ (0, 0)) :
    (∀ θ : ℝ, scaleAct γ t (rotAct θ p) = rotAct θ (scaleAct γ t p)) ∧
    normSq2D (scaleAct γ t p) < normSq2D p ∧
    normSq2D (scaleAct γ t p) ≠ normSq2D p := by
  have hnorm_pos : 0 < normSq2D p := by
    unfold normSq2D
    by_contra hle
    push Not at hle
    have h1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    have h2 : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    exact hp (Prod.ext h1 h2)
  have hneg : -2 * γ * t < 0 := by nlinarith
  have hfactor : Real.exp (-2 * γ * t) < 1 := Real.exp_lt_one_iff.mpr hneg
  have hlt : normSq2D (scaleAct γ t p) < normSq2D p := by
    rw [scaleAct_normSq2D]
    nlinarith
  exact ⟨fun θ => scaleAct_comm_rotAct γ t θ p, hlt, ne_of_lt hlt⟩

end PlanarFlows

end Dao.Analysis.Dynamics.SymmetryFlowBridge
