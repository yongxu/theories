import FrontierB.PostQuantumUniversality
import OperationalSpace.Base
import OperationalSpace.Classicality
import QuantumOperatorLayer.QuantumL3
import CausalFlowPhysics.DecoherenceAndClassicality
import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Boxworld Dynamical Triviality vs. Quantum Entangling Dynamics (`QuantumUniqueness.BoxworldDynamicalTriviality`)

Machine-checked formalization of the Gross–Müller–Colbeck–Dahlsten (2010) reversible-dynamics
collapse for generalized bits (`gbit`) in `OperationalSpace`, contrasted with explicit unitary
entanglement generation in finite-dimensional quantum theory:

1. **Reversible Automorphisms (`RevAuto`):**
   - `RevAuto B`: invertible `OperationalChannel B B` pairs `(fwd, inv)` with two-sided inverses,
     preserving states, extreme states (`RevAuto.preserves_isExtremeState`), and zero-probability
     effect evaluations (`RevAuto.preserves_zero_iff`).
2. **Single-`gbit` Reversible Symmetry Group is Discrete $D_4$:**
   - `gbit_isExtremeState_iff`: extreme states of `gbitBaseNormSpace` are precisely `gbitVertex a b`.
   - `gbit_revAuto_permutes_vertices`: every `T : RevAuto gbitBaseNormSpace` permutes `gbitVertex`.
   - `gbit_revAuto_is_d4`: every `T : RevAuto gbitBaseNormSpace` acts as one of the 8 discrete
     dihedral maps `d4LinearMap swap s₁ s₂`.
   - `gbit_no_continuous_revAuto_path`: every continuous path `γ : ℝ → GbitVec →ₗ[ℝ] GbitVec`
     of reversible automorphisms on `[0, 1]` starting at `id` satisfies `γ 1 = id`.
3. **Dual-Cone Separability of ALL Bipartite `gbit` Effects:**
   - `gbitRayEff`, `gbitProdRay`: the 4 local coordinate effects and 16 product ray effects.
   - `gbitBip_pos_iff_sixteen_rays`: `gbitBipPos M ↔ ∀ i j : Fin 4, 0 ≤ (gbitProdRay i j).form M`.
   - `gbitBip_every_effect_separable`: via `ProperCone.innerDual_innerDual` in
     `EuclideanSpace ℝ (Fin 3 × Fin 3)` and compactness of bounded nonnegative coefficients, every
     `E : Effect gbitBipBaseNormSpace` is a nonnegative linear combination of the 16 `gbitProdRay`.
   - `gbitBip_sixteen_rays_extreme`: explicit witness `gbitWitness00` transported across all 16 pairs
     proves no `gbitProdRay` lies in the nonnegative cone spanned by the other 15 rays.
4. **Gross–Müller–Colbeck–Dahlsten Trivial Bipartite Reversible Dynamics:**
   - `revAuto_maps_extreme_effect_ray`: every `T : RevAuto gbitBipBaseNormSpace` permutes the 16
     `gbitProdRay` rays up to positive scalars (`Equiv.Perm (Fin 4 × Fin 4)`).
   - `gbitBip_revAuto_preserves_zeroRayCount`: `T` preserves the facet zero-count `zeroRayCount`.
   - `zeroRayCount_prodVertex` (`= 12`) and `zeroRayCount_prBoxState` (`= 8`), yielding
     `gbitBip_no_reversible_entangling_gate` (`T.fwd.applyState (prodState vertex) ≠ prBoxState`).
   - `gbitBip_revAuto_maps_prodVertex_to_prodVertex`, `gbitBip_revAuto_preserves_separable`, and
     `gbitBip_no_product_to_nonlocal_chsh`: every `RevAuto gbitBipBaseNormSpace` maps product
     states to separable states, preserving `|CHSH| ≤ 2`.
5. **Quantum Contrast (`quantum_has_reversible_entangling_gate`):**
   - `bellPrepUnitary := (1 ⊗ₖ hadamardMat) * czUnitary` defines an explicit unitary
     `RevAuto (quantumBaseNormSpace (Fin 2 × Fin 2))` taking the product state `|+⟩⟨+| ⊗ |+⟩⟨+|`
     to `bellPhiPlus`, achieving `CHSH = 2 * Real.sqrt 2 > 2`.

All declarations are named and exported cleanly without proof escapes, custom typeclasses,
or custom instances, contain zero unused `Prop` hypotheses, and depend only on Lean's three
standard axioms (`Classical.choice`, `Quot.sound`, `propext`).
-/

namespace QuantumUniqueness

open scoped Matrix BigOperators Kronecker RealInnerProductSpace
open OperationalSpace
open OperationalSpace.Models.QuantumL3
open FrontierB.PostQuantumUniversality
open QuantumOperatorLayer
open CausalFlowPhysics

/-! ## Section 1: Reversible Automorphisms on Arbitrary `BaseNormSpace` -/

section ReversibleAutomorphisms

/-- Reversible operational automorphism of a `BaseNormSpace V`: a pair of mutually inverse
operational channels `(fwd, inv)`. -/
structure RevAuto {V : Type*} [AddCommGroup V] [Module ℝ V] (B : BaseNormSpace V) where
  fwd : OperationalChannel B B
  inv : OperationalChannel B B
  left_inv : ∀ x : V, inv.map (fwd.map x) = x
  right_inv : ∀ x : V, fwd.map (inv.map x) = x

/-- Identity reversible automorphism on `B`. -/
def RevAuto.id {V : Type*} [AddCommGroup V] [Module ℝ V] (B : BaseNormSpace V) : RevAuto B where
  fwd := PositiveUnitMap.id B
  inv := PositiveUnitMap.id B
  left_inv _ := rfl
  right_inv _ := rfl

/-- Inverse reversible automorphism obtained by swapping `fwd` and `inv`. -/
def RevAuto.symm {V : Type*} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (T : RevAuto B) : RevAuto B where
  fwd := T.inv
  inv := T.fwd
  left_inv := T.right_inv
  right_inv := T.left_inv

/-- Sequential composition of reversible automorphisms. -/
def RevAuto.comp {V : Type*} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (T₂ T₁ : RevAuto B) : RevAuto B where
  fwd := T₂.fwd.comp T₁.fwd
  inv := T₁.inv.comp T₂.inv
  left_inv x := by
    change T₁.inv.map (T₂.inv.map (T₂.fwd.map (T₁.fwd.map x))) = x
    rw [T₂.left_inv, T₁.left_inv]
  right_inv x := by
    change T₂.fwd.map (T₁.fwd.map (T₁.inv.map (T₂.inv.map x))) = x
    rw [T₁.right_inv, T₂.right_inv]

theorem RevAuto.applyState_left_inv {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (T : RevAuto B) (s : State B) :
    T.inv.applyState (T.fwd.applyState s) = s :=
  State.ext (T.left_inv s.val)

theorem RevAuto.applyState_right_inv {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (T : RevAuto B) (s : State B) :
    T.fwd.applyState (T.inv.applyState s) = s :=
  State.ext (T.right_inv s.val)

theorem RevAuto.maps_pos_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (T : RevAuto B) (x : V) :
    B.cone (T.fwd.map x) ↔ B.cone x := by
  constructor
  · intro h
    have hinv := T.inv.maps_cone h
    rwa [T.left_inv] at hinv
  · exact T.fwd.maps_cone

theorem RevAuto.eval_pullback {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (T : RevAuto B) (e : Effect B) (s : State B) :
    e.eval (T.fwd.applyState s) = (e.pullback T.fwd).eval s :=
  rfl

theorem RevAuto.preserves_zero_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (T : RevAuto B) (e : Effect B) (s : State B) :
    e.eval (T.fwd.applyState s) = 0 ↔ (e.pullback T.fwd).eval s = 0 := by
  rw [T.eval_pullback]

theorem RevAuto.preserves_isExtremeState {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (T : RevAuto B) {s : State B} (hs : IsExtremeState B s) :
    IsExtremeState B (T.fwd.applyState s) := by
  intro lam h0 h1 s₁ s₂ hEq
  have hInvEq : s.val = (1 - lam) • (T.inv.applyState s₁).val + lam • (T.inv.applyState s₂).val := by
    have hmap := congrArg T.inv.map hEq
    change T.inv.map (T.fwd.map s.val) =
      T.inv.map ((1 - lam) • s₁.val + lam • s₂.val) at hmap
    rw [T.left_inv, map_add, map_smul, map_smul] at hmap
    exact hmap
  obtain ⟨hs1, hs2⟩ := hs lam h0 h1 (T.inv.applyState s₁) (T.inv.applyState s₂) hInvEq
  constructor
  · have h := congrArg T.fwd.applyState hs1
    rwa [T.applyState_right_inv] at h
  · have h := congrArg T.fwd.applyState hs2
    rwa [T.applyState_right_inv] at h

/-- Predicate asserting that a linear endomorphism `L` is the forward map of a `RevAuto B`. -/
def IsRevAuto {V : Type*} [AddCommGroup V] [Module ℝ V] (B : BaseNormSpace V)
    (L : V →ₗ[ℝ] V) : Prop :=
  ∃ T : RevAuto B, T.fwd.map = L

end ReversibleAutomorphisms

/-! ## Section 2: Single-`gbit` Reversible Symmetry Group is Discrete $D_4$ -/

section SingleGbitD4

theorem gbit_isExtremeState_iff (s : State gbitBaseNormSpace) :
    IsExtremeState gbitBaseNormSpace s ↔ ∃ a b : Bool, s = gbitVertex a b := by
  constructor
  · intro hExt
    have hs0 : s.val 0 = 1 := s.unit_one
    have hs1pos : |s.val 1| ≤ 1 := by simpa [hs0] using s.pos.1
    have hs2pos : |s.val 2| ≤ 1 := by simpa [hs0] using s.pos.2
    have hx_abs : |s.val 1| = 1 := by
      rcases lt_or_eq_of_le hs1pos with hlt | heq
      · exfalso
        let eps : ℝ := (1 - |s.val 1|) / 2
        have heps : 0 < eps := by dsimp [eps]; linarith
        have h1p : |s.val 1 + eps| ≤ 1 := by
          have htri : |s.val 1 + eps| ≤ |s.val 1| + |eps| := abs_add_le _ _
          rw [abs_of_pos heps] at htri
          dsimp [eps] at htri
          linarith
        have h1m : |s.val 1 - eps| ≤ 1 := by
          have htri : |s.val 1 - eps| ≤ |s.val 1| + |eps| := abs_sub _ _
          rw [abs_of_pos heps] at htri
          dsimp [eps] at htri
          linarith
        let s₁ : State gbitBaseNormSpace :=
          { val := ![1, s.val 1 + eps, s.val 2]
            pos := ⟨h1p, hs2pos⟩
            unit_one := rfl }
        let s₂ : State gbitBaseNormSpace :=
          { val := ![1, s.val 1 - eps, s.val 2]
            pos := ⟨h1m, hs2pos⟩
            unit_one := rfl }
        have hMid : s.val = (1 - (1 / 2 : ℝ)) • s₁.val + (1 / 2 : ℝ) • s₂.val := by
          ext i
          fin_cases i
          · change s.val 0 = (1 - (1 / 2 : ℝ)) * 1 + (1 / 2 : ℝ) * 1
            rw [hs0]; ring
          · change s.val 1 = (1 - (1 / 2 : ℝ)) * (s.val 1 + eps) + (1 / 2 : ℝ) * (s.val 1 - eps)
            ring
          · change s.val 2 = (1 - (1 / 2 : ℝ)) * s.val 2 + (1 / 2 : ℝ) * s.val 2
            ring
        have hs1 := (hExt (1 / 2) (by norm_num) (by norm_num) s₁ s₂ hMid).1
        have hc := congrFun (congrArg State.val hs1) 1
        change s.val 1 + eps = s.val 1 at hc
        linarith
      · exact heq
    have hy_abs : |s.val 2| = 1 := by
      rcases lt_or_eq_of_le hs2pos with hlt | heq
      · exfalso
        let eps : ℝ := (1 - |s.val 2|) / 2
        have heps : 0 < eps := by dsimp [eps]; linarith
        have h2p : |s.val 2 + eps| ≤ 1 := by
          have htri : |s.val 2 + eps| ≤ |s.val 2| + |eps| := abs_add_le _ _
          rw [abs_of_pos heps] at htri
          dsimp [eps] at htri
          linarith
        have h2m : |s.val 2 - eps| ≤ 1 := by
          have htri : |s.val 2 - eps| ≤ |s.val 2| + |eps| := abs_sub _ _
          rw [abs_of_pos heps] at htri
          dsimp [eps] at htri
          linarith
        let s₁ : State gbitBaseNormSpace :=
          { val := ![1, s.val 1, s.val 2 + eps]
            pos := ⟨hs1pos, h2p⟩
            unit_one := rfl }
        let s₂ : State gbitBaseNormSpace :=
          { val := ![1, s.val 1, s.val 2 - eps]
            pos := ⟨hs1pos, h2m⟩
            unit_one := rfl }
        have hMid : s.val = (1 - (1 / 2 : ℝ)) • s₁.val + (1 / 2 : ℝ) • s₂.val := by
          ext i
          fin_cases i
          · change s.val 0 = (1 - (1 / 2 : ℝ)) * 1 + (1 / 2 : ℝ) * 1
            rw [hs0]; ring
          · change s.val 1 = (1 - (1 / 2 : ℝ)) * s.val 1 + (1 / 2 : ℝ) * s.val 1
            ring
          · change s.val 2 = (1 - (1 / 2 : ℝ)) * (s.val 2 + eps) + (1 / 2 : ℝ) * (s.val 2 - eps)
            ring
        have hs1 := (hExt (1 / 2) (by norm_num) (by norm_num) s₁ s₂ hMid).1
        have hc := congrFun (congrArg State.val hs1) 2
        change s.val 2 + eps = s.val 2 at hc
        linarith
      · exact heq
    refine ⟨decide (s.val 1 = 1), decide (s.val 2 = 1), State.ext ?_⟩
    ext i
    fin_cases i
    · exact hs0
    · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hx_abs with hx1 | hxm1
      · simp [gbitVertex, signOf, hx1]
      · simp [gbitVertex, signOf, hxm1]
    · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hy_abs with hy1 | hym1
      · simp [gbitVertex, signOf, hy1]
      · simp [gbitVertex, signOf, hym1]
  · rintro ⟨a, b, rfl⟩
    exact (gbit_extreme_unique_product_marginal a b).1

/-- Any reversible automorphism of `gbitBaseNormSpace` permutes the four square vertices. -/
theorem gbit_revAuto_permutes_vertices (T : RevAuto gbitBaseNormSpace) (a b : Bool) :
    ∃ a' b' : Bool, T.fwd.applyState (gbitVertex a b) = gbitVertex a' b' :=
  (gbit_isExtremeState_iff (T.fwd.applyState (gbitVertex a b))).mp
    (T.preserves_isExtremeState (gbit_extreme_unique_product_marginal a b).1)

/-- The 8 dihedral $D_4$ linear maps acting on `GbitVec = Fin 3 → ℝ`:
`(t, x, y) ↦ (t, s₁ * x, s₂ * y)` or `(t, s₁ * y, s₂ * x)` with `s₁, s₂ ∈ {+1, -1}`. -/
def d4LinearMap (swap s₁ s₂ : Bool) : GbitVec →ₗ[ℝ] GbitVec where
  toFun v :=
    if swap then ![v 0, signOf s₁ * v 2, signOf s₂ * v 1]
    else ![v 0, signOf s₁ * v 1, signOf s₂ * v 2]
  map_add' u v := by
    cases swap <;> ext i <;> fin_cases i <;> simp <;> ring
  map_smul' c v := by
    cases swap <;> ext i <;> fin_cases i <;> simp <;> ring

theorem d4LinearMap_pos (swap s₁ s₂ : Bool) {v : GbitVec} (hv : gbitBaseNormSpace.cone v) :
    gbitBaseNormSpace.cone (d4LinearMap swap s₁ s₂ v) := by
  cases swap <;> refine ⟨?_, ?_⟩
  · change |signOf s₁ * v 1| ≤ v 0
    rw [abs_mul, signOf_abs, one_mul]; exact hv.1
  · change |signOf s₂ * v 2| ≤ v 0
    rw [abs_mul, signOf_abs, one_mul]; exact hv.2
  · change |signOf s₁ * v 2| ≤ v 0
    rw [abs_mul, signOf_abs, one_mul]; exact hv.2
  · change |signOf s₂ * v 1| ≤ v 0
    rw [abs_mul, signOf_abs, one_mul]; exact hv.1

/-- Each of the 8 $D_4$ symmetries packaged as an explicit `RevAuto gbitBaseNormSpace`. -/
def d4RevAuto (swap s₁ s₂ : Bool) : RevAuto gbitBaseNormSpace where
  fwd :=
    { map := d4LinearMap swap s₁ s₂
      maps_cone := fun hv => d4LinearMap_pos swap s₁ s₂ hv
      preserves_trace := fun v => by cases swap <;> rfl }
  inv :=
    { map := if swap then d4LinearMap true s₂ s₁ else d4LinearMap false s₁ s₂
      maps_cone := fun hv => by
        cases swap
        · exact d4LinearMap_pos false s₁ s₂ hv
        · exact d4LinearMap_pos true s₂ s₁ hv
      preserves_trace := fun v => by cases swap <;> rfl }
  left_inv v := by
    cases swap <;> cases s₁ <;> cases s₂ <;> ext i <;> fin_cases i <;>
      simp [d4LinearMap, signOf]
  right_inv v := by
    cases swap <;> cases s₁ <;> cases s₂ <;> ext i <;> fin_cases i <;>
      simp [d4LinearMap, signOf]

theorem gbitVertex_sum_eq_two_t (a b : Bool) :
    (gbitVertex a b).val + (gbitVertex (!a) (!b)).val = ![2, 0, 0] := by
  ext i
  fin_cases i
  · simp [gbitVertex]; norm_num
  · simp [gbitVertex, signOf_not]
  · simp [gbitVertex, signOf_not]

theorem gbitVertex_all_sum :
    (gbitVertex true true).val + (gbitVertex true false).val +
      (gbitVertex false true).val + (gbitVertex false false).val = ![4, 0, 0] := by
  ext i
  fin_cases i
  · simp [gbitVertex]; norm_num
  · simp [gbitVertex, signOf]
  · simp [gbitVertex, signOf]

/-- **Discrete $D_4$ Symmetry Classification (`gbit_revAuto_is_d4`):**
Every reversible automorphism `T : RevAuto gbitBaseNormSpace` coincides on `GbitVec` with one of
the 8 dihedral symmetries `d4LinearMap swap s₁ s₂`. -/
theorem gbit_revAuto_is_d4 (T : RevAuto gbitBaseNormSpace) :
    ∃ swap s₁ s₂ : Bool, ∀ v : GbitVec, T.fwd.map v = d4LinearMap swap s₁ s₂ v := by
  obtain ⟨a₁, b₁, h1⟩ := gbit_revAuto_permutes_vertices T true true
  obtain ⟨a₂, b₂, h2⟩ := gbit_revAuto_permutes_vertices T true false
  obtain ⟨a₃, b₃, h3⟩ := gbit_revAuto_permutes_vertices T false true
  obtain ⟨a₄, b₄, h4⟩ := gbit_revAuto_permutes_vertices T false false
  have hv1 : T.fwd.map (gbitVertex true true).val = (gbitVertex a₁ b₁).val := congrArg State.val h1
  have hv2 : T.fwd.map (gbitVertex true false).val = (gbitVertex a₂ b₂).val := congrArg State.val h2
  have hv3 : T.fwd.map (gbitVertex false true).val = (gbitVertex a₃ b₃).val := congrArg State.val h3
  have hv4 : T.fwd.map (gbitVertex false false).val = (gbitVertex a₄ b₄).val := congrArg State.val h4
  have hAnti : (gbitVertex a₁ b₁).val + (gbitVertex a₄ b₄).val =
      (gbitVertex a₂ b₂).val + (gbitVertex a₃ b₃).val := by
    rw [← hv1, ← hv4, ← hv2, ← hv3, ← map_add, ← map_add]
    congr 1
    ext i
    fin_cases i <;> simp [gbitVertex, signOf]
  have hInj : Function.Injective T.fwd.map := fun x y hxy => by
    have h := congrArg T.inv.map hxy
    rwa [T.left_inv, T.left_inv] at h
  have hne12 : (a₁, b₁) ≠ (a₂, b₂) := by
    intro heq
    have hst : T.fwd.map (gbitVertex true true).val = T.fwd.map (gbitVertex true false).val := by
      rw [hv1, hv2]; cases heq; rfl
    have hbad := congrFun (hInj hst) 2
    simp [gbitVertex, signOf] at hbad
    norm_num at hbad
  have hne13 : (a₁, b₁) ≠ (a₃, b₃) := by
    intro heq
    have hst : T.fwd.map (gbitVertex true true).val = T.fwd.map (gbitVertex false true).val := by
      rw [hv1, hv3]; cases heq; rfl
    have hbad := congrFun (hInj hst) 1
    simp [gbitVertex, signOf] at hbad
    norm_num at hbad
  have hne14 : (a₁, b₁) ≠ (a₄, b₄) := by
    intro heq
    have hst : T.fwd.map (gbitVertex true true).val = T.fwd.map (gbitVertex false false).val := by
      rw [hv1, hv4]; cases heq; rfl
    have hbad := congrFun (hInj hst) 1
    simp [gbitVertex, signOf] at hbad
    norm_num at hbad
  have hne23 : (a₂, b₂) ≠ (a₃, b₃) := by
    intro heq
    have hst : T.fwd.map (gbitVertex true false).val = T.fwd.map (gbitVertex false true).val := by
      rw [hv2, hv3]; cases heq; rfl
    have hbad := congrFun (hInj hst) 1
    simp [gbitVertex, signOf] at hbad
    norm_num at hbad
  have hne24 : (a₂, b₂) ≠ (a₄, b₄) := by
    intro heq
    have hst : T.fwd.map (gbitVertex true false).val = T.fwd.map (gbitVertex false false).val := by
      rw [hv2, hv4]; cases heq; rfl
    have hbad := congrFun (hInj hst) 1
    simp [gbitVertex, signOf] at hbad
    norm_num at hbad
  have hne34 : (a₃, b₃) ≠ (a₄, b₄) := by
    intro heq
    have hst : T.fwd.map (gbitVertex false true).val = T.fwd.map (gbitVertex false false).val := by
      rw [hv3, hv4]; cases heq; rfl
    have hbad := congrFun (hInj hst) 2
    simp [gbitVertex, signOf] at hbad
    norm_num at hbad
  have hAllSum : (gbitVertex a₁ b₁).val + (gbitVertex a₄ b₄).val +
      ((gbitVertex a₂ b₂).val + (gbitVertex a₃ b₃).val) = ![4, 0, 0] := by
    have hmem : ∀ p : Bool × Bool, p = (a₁, b₁) ∨ p = (a₂, b₂) ∨ p = (a₃, b₃) ∨ p = (a₄, b₄) := by
      have hsub : (Finset.univ : Finset (Bool × Bool)) ⊆ {(a₁, b₁), (a₂, b₂), (a₃, b₃), (a₄, b₄)} := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          (by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton]
            · decide
            · simp [hne34]
            · simp [hne23, hne24]
            · simp [hne12, hne13, hne14]) |> fun heq => heq.symm.subset
      intro p
      have hp := hsub (Finset.mem_univ p)
      simpa [Finset.mem_insert, Finset.mem_singleton] using hp
    have hSumEq : (∑ p : Bool × Bool, (gbitVertex p.1 p.2).val) =
        (gbitVertex a₁ b₁).val + (gbitVertex a₂ b₂).val +
          (gbitVertex a₃ b₃).val + (gbitVertex a₄ b₄).val := by
      have hcard : ({(a₁, b₁), (a₂, b₂), (a₃, b₃), (a₄, b₄)} : Finset (Bool × Bool)) = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr fun p => by
          simpa [Finset.mem_insert, Finset.mem_singleton] using hmem p
      rw [← hcard, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · abel
      · simp [hne34]
      · simp [hne23, hne24]
      · simp [hne12, hne13, hne14]
    have hUniv : (∑ p : Bool × Bool, (gbitVertex p.1 p.2).val) = ![4, 0, 0] := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      ext i
      fin_cases i <;> simp [gbitVertex, signOf]
      norm_num
    rw [← hUniv, hSumEq]
    abel
  have hPair14 : (gbitVertex a₁ b₁).val + (gbitVertex a₄ b₄).val = ![2, 0, 0] := by
    rw [← hAnti] at hAllSum
    ext i
    have hi := congrFun hAllSum i
    fin_cases i <;> simp at hi ⊢ <;> linarith
  have hPair23 : (gbitVertex a₂ b₂).val + (gbitVertex a₃ b₃).val = ![2, 0, 0] := by
    rw [← hAnti, hPair14]
  have h4eq : a₄ = !a₁ ∧ b₄ = !b₁ := by
    have h1x := congrFun hPair14 1
    have h1y := congrFun hPair14 2
    cases a₁ <;> cases a₄ <;> cases b₁ <;> cases b₄ <;>
      simp [gbitVertex, signOf] at h1x h1y <;> exact ⟨rfl, rfl⟩
  have h3eq : a₃ = !a₂ ∧ b₃ = !b₂ := by
    have h2x := congrFun hPair23 1
    have h2y := congrFun hPair23 2
    cases a₂ <;> cases a₃ <;> cases b₂ <;> cases b₃ <;>
      simp [gbitVertex, signOf] at h2x h2y <;> exact ⟨rfl, rfl⟩
  rcases h4eq with ⟨rfl, rfl⟩
  rcases h3eq with ⟨rfl, rfl⟩
  have hBasis0 : T.fwd.map (Pi.single 0 1) = Pi.single 0 1 := by
    have hde : Pi.single (0 : Fin 3) (1 : ℝ) =
        (1 / 2 : ℝ) • ((gbitVertex true true).val + (gbitVertex false false).val) := by
      ext i
      fin_cases i <;> simp [gbitVertex, signOf]
      norm_num
    conv_lhs => rw [hde]
    rw [map_smul, map_add, hv1, hv4, hPair14]
    ext i
    fin_cases i <;> simp
  have hBasis12 : ∀ e0 e1 e2 : GbitVec,
      T.fwd.map (Pi.single 0 1) = e0 →
      T.fwd.map (Pi.single 1 1) = e1 →
      T.fwd.map (Pi.single 2 1) = e2 →
      ∀ v : GbitVec, T.fwd.map v = v 0 • e0 + v 1 • e1 + v 2 • e2 := by
    intro e0 e1 e2 he0 he1 he2 v
    have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_add, map_smul, map_smul, map_smul, he0, he1, he2]
  have hCase : (a₂ = a₁ ∧ b₂ = !b₁) ∨ (a₂ = !a₁ ∧ b₂ = b₁) := by
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
      first
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr ⟨rfl, rfl⟩
      | exact absurd rfl hne12
      | exact absurd rfl hne24
  rcases hCase with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
  · refine ⟨false, a₁, b₁, fun v => ?_⟩
    have hE1 : T.fwd.map (Pi.single 1 1) = signOf a₁ • Pi.single 1 1 := by
      have hde : Pi.single (1 : Fin 3) (1 : ℝ) =
          (1 / 2 : ℝ) • ((gbitVertex true true).val + (gbitVertex true false).val) - Pi.single 0 1 := by
        ext i; fin_cases i <;> simp [gbitVertex, signOf] <;> norm_num
      conv_lhs => rw [hde]
      rw [map_sub, map_smul, map_add, hv1, hv2, ha2, hb2, hBasis0]
      cases a₁ <;> cases b₁ <;> ext i <;> fin_cases i <;> simp [gbitVertex, signOf] <;> norm_num
    have hE2 : T.fwd.map (Pi.single 2 1) = signOf b₁ • Pi.single 2 1 := by
      have hde : Pi.single (2 : Fin 3) (1 : ℝ) =
          (1 / 2 : ℝ) • ((gbitVertex true true).val + (gbitVertex false true).val) - Pi.single 0 1 := by
        ext i; fin_cases i <;> simp [gbitVertex, signOf] <;> norm_num
      conv_lhs => rw [hde]
      rw [map_sub, map_smul, map_add, hv1, hv3, ha2, hb2, hBasis0]
      cases a₁ <;> cases b₁ <;> ext i <;> fin_cases i <;> simp [gbitVertex, signOf] <;> norm_num
    rw [hBasis12 _ _ _ hBasis0 hE1 hE2 v]
    ext i; fin_cases i <;> simp [d4LinearMap] <;> ring
  · refine ⟨true, a₁, b₁, fun v => ?_⟩
    have hE1 : T.fwd.map (Pi.single 1 1) = signOf b₁ • Pi.single 2 1 := by
      have hde : Pi.single (1 : Fin 3) (1 : ℝ) =
          (1 / 2 : ℝ) • ((gbitVertex true true).val + (gbitVertex true false).val) - Pi.single 0 1 := by
        ext i; fin_cases i <;> simp [gbitVertex, signOf] <;> norm_num
      conv_lhs => rw [hde]
      rw [map_sub, map_smul, map_add, hv1, hv2, ha2, hb2, hBasis0]
      cases a₁ <;> cases b₁ <;> ext i <;> fin_cases i <;> simp [gbitVertex, signOf] <;> norm_num
    have hE2 : T.fwd.map (Pi.single 2 1) = signOf a₁ • Pi.single 1 1 := by
      have hde : Pi.single (2 : Fin 3) (1 : ℝ) =
          (1 / 2 : ℝ) • ((gbitVertex true true).val + (gbitVertex false true).val) - Pi.single 0 1 := by
        ext i; fin_cases i <;> simp [gbitVertex, signOf] <;> norm_num
      conv_lhs => rw [hde]
      rw [map_sub, map_smul, map_add, hv1, hv3, ha2, hb2, hBasis0]
      cases a₁ <;> cases b₁ <;> ext i <;> fin_cases i <;> simp [gbitVertex, signOf] <;> norm_num
    rw [hBasis12 _ _ _ hBasis0 hE1 hE2 v]
    ext i; fin_cases i <;> simp [d4LinearMap] <;> ring

theorem d4LinearMap_entry_discrete (swap s₁ s₂ : Bool) (i j : Fin 3) :
    d4LinearMap swap s₁ s₂ (Pi.single i 1) j ∈ ({(-1 : ℝ), 0, 1} : Set ℝ) := by
  cases swap <;> cases s₁ <;> cases s₂ <;> fin_cases i <;> fin_cases j <;>
    simp [d4LinearMap, signOf]

/-- **No Continuous Reversible Dynamics on `gbit` (`gbit_no_continuous_revAuto_path`):**
Any path `γ : ℝ → GbitVec →ₗ[ℝ] GbitVec` of reversible automorphisms of `gbitBaseNormSpace` on
`[0, 1]` whose action on each vector is continuous and satisfies `γ 0 = LinearMap.id` must be
identically trivial at `t = 1`: `γ 1 = LinearMap.id`. -/
theorem gbit_no_continuous_revAuto_path
    (γ : ℝ → (GbitVec →ₗ[ℝ] GbitVec))
    (hcont : ∀ v : GbitVec, Continuous (fun t => γ t v))
    (h0 : γ 0 = LinearMap.id)
    (hrev : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsRevAuto gbitBaseNormSpace (γ t)) :
    γ 1 = LinearMap.id := by
  have hEntry : ∀ i j : Fin 3, (γ 1 (Pi.single i 1)) j = (γ 0 (Pi.single i 1)) j := by
    intro i j
    let f : ℝ → ℝ := fun t => (γ t (Pi.single i 1)) j
    have hf_cont : Continuous f := (continuous_apply j).comp (hcont (Pi.single i 1))
    have hf_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ ({(-1 : ℝ), 0, 1} : Set ℝ) := by
      intro t ht
      obtain ⟨T, hT⟩ := hrev t ht
      obtain ⟨swap, s₁, s₂, hD4⟩ := gbit_revAuto_is_d4 T
      have hEq : γ t (Pi.single i 1) = d4LinearMap swap s₁ s₂ (Pi.single i 1) := by
        rw [← hT]
        exact hD4 (Pi.single i 1)
      change (γ t (Pi.single i 1)) j ∈ _
      rw [hEq]
      exact d4LinearMap_entry_discrete swap s₁ s₂ i j
    have hGap : ∀ a b : ℝ,
        a ∈ ({(-1 : ℝ), 0, 1} : Set ℝ) → b ∈ ({(-1 : ℝ), 0, 1} : Set ℝ) → a < b →
        ∃ m ∈ Set.Icc a b, m ∉ ({(-1 : ℝ), 0, 1} : Set ℝ) := by
      intro a b ha hb hab
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · linarith
      · refine ⟨-(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; norm_num
      · refine ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; norm_num
      · linarith
      · linarith
      · refine ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; norm_num
      · linarith
      · linarith
      · linarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨m, hmIcc, hmNot⟩ :=
        hGap (f 1) (f 0) (hf_mem 1 (Set.right_mem_Icc.mpr zero_le_one))
          (hf_mem 0 (Set.left_mem_Icc.mpr zero_le_one)) hlt
      have him := intermediate_value_Icc' zero_le_one hf_cont.continuousOn hmIcc
      obtain ⟨t, ht, hft⟩ := him
      exact hmNot (hft ▸ hf_mem t ht)
    · obtain ⟨m, hmIcc, hmNot⟩ :=
        hGap (f 0) (f 1) (hf_mem 0 (Set.left_mem_Icc.mpr zero_le_one))
          (hf_mem 1 (Set.right_mem_Icc.mpr zero_le_one)) hgt
      have him := intermediate_value_Icc zero_le_one hf_cont.continuousOn hmIcc
      obtain ⟨t, ht, hft⟩ := him
      exact hmNot (hft ▸ hf_mem t ht)
  apply LinearMap.ext
  intro v
  have h1 : γ 1 v = ∑ i : Fin 3, v i • γ 1 (Pi.single i 1) := by
    conv_lhs => rw [show v = ∑ i : Fin 3, v i • Pi.single i (1 : ℝ) by
      ext k; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul]
  have h0v : γ 0 v = ∑ i : Fin 3, v i • γ 0 (Pi.single i 1) := by
    conv_lhs => rw [show v = ∑ i : Fin 3, v i • Pi.single i (1 : ℝ) by
      ext k; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul]
  have hEq0 : γ 1 v = γ 0 v := by
    rw [h1, h0v]
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => congrArg (v i * ·) (hEntry i k)
  rw [hEq0, h0]

end SingleGbitD4

/-! ## Section 3: Dual-Cone Separability of ALL Bipartite `gbit` Effects -/

section BipartiteDualCone

/-- The four extremal ray effects of a single `gbit`: `X⁺, X⁻, Y⁺, Y⁻`. -/
noncomputable def gbitRayEff : Fin 4 → Effect gbitBaseNormSpace
  | 0 => gbitEffX
  | 1 => gbitEffX.complement
  | 2 => gbitEffY
  | 3 => gbitEffY.complement

theorem gbitRayEff_coord (i : Fin 4) (k : Fin 3) :
    (gbitRayEff i).form (Pi.single k 1) =
      match i, k with
      | 0, 0 => (1 / 2 : ℝ)
      | 0, 1 => (1 / 2 : ℝ)
      | 0, 2 => 0
      | 1, 0 => (1 / 2 : ℝ)
      | 1, 1 => -(1 / 2 : ℝ)
      | 1, 2 => 0
      | 2, 0 => (1 / 2 : ℝ)
      | 2, 1 => 0
      | 2, 2 => (1 / 2 : ℝ)
      | 3, 0 => (1 / 2 : ℝ)
      | 3, 1 => 0
      | 3, 2 => -(1 / 2 : ℝ) := by
  fin_cases i <;> fin_cases k <;>
    simp [gbitRayEff, gbitEffX, gbitEffY, Effect.complement, gbitBaseNormSpace, gbitUnit] <;>
    norm_num

theorem gbitRayEff_pair_sum_01 (v : GbitVec) :
    (gbitRayEff 0).form v + (gbitRayEff 1).form v = gbitBaseNormSpace.trace v := by
  change gbitEffX.form v + (gbitBaseNormSpace.trace v - gbitEffX.form v) = gbitBaseNormSpace.trace v
  ring

theorem gbitRayEff_pair_sum_23 (v : GbitVec) :
    (gbitRayEff 2).form v + (gbitRayEff 3).form v = gbitBaseNormSpace.trace v := by
  change gbitEffY.form v + (gbitBaseNormSpace.trace v - gbitEffY.form v) = gbitBaseNormSpace.trace v
  ring

/-- Every single-`gbit` effect is a nonnegative combination of the four ray effects `gbitRayEff`. -/
theorem gbit_effect_eq_nonneg_sum_rays (e : Effect gbitBaseNormSpace) :
    ∃ c : Fin 4 → ℝ, (∀ i : Fin 4, 0 ≤ c i) ∧
      ∀ v : GbitVec, e.form v = ∑ i : Fin 4, c i * (gbitRayEff i).form v := by
  let e0 := e.form (Pi.single 0 1)
  let e1 := e.form (Pi.single 1 1)
  let e2 := e.form (Pi.single 2 1)
  have hL1 : |e1| + |e2| ≤ e0 := gbit_effect_l1_le_t e
  let a0 := max e1 0
  let a1 := max (-e1) 0
  let a2 := max e2 0
  let a3 := max (-e2) 0
  let r := e0 - (|e1| + |e2|)
  have hr : 0 ≤ r := sub_nonneg.mpr hL1
  let c : Fin 4 → ℝ := ![2 * a0 + r, 2 * a1 + r, 2 * a2, 2 * a3]
  refine ⟨c, ?_, ?_⟩
  · intro i
    fin_cases i <;> dsimp [c, a0, a1, a2, a3] <;> linarith [le_max_right e1 0, le_max_right (-e1) 0,
      le_max_right e2 0, le_max_right (-e2) 0, hr]
  · intro v
    have hev : e.form v = v 0 * e0 + v 1 * e1 + v 2 * e2 :=
      by rw [gbit_linear_expand e.form v, Fin.sum_univ_three]
    have h0 : a0 - a1 = e1 := by
      dsimp [a0, a1]; rcases le_total 0 e1 with h | h <;> simp [h]
    have h1 : a0 + a1 = |e1| := by
      dsimp [a0, a1]; rcases le_total 0 e1 with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h]
    have h2 : a2 - a3 = e2 := by
      dsimp [a2, a3]; rcases le_total 0 e2 with h | h <;> simp [h]
    have h3 : a2 + a3 = |e2| := by
      dsimp [a2, a3]; rcases le_total 0 e2 with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h]
    have hray : ∀ i : Fin 4, (gbitRayEff i).form v =
        v 0 * (gbitRayEff i).form (Pi.single 0 1) +
        v 1 * (gbitRayEff i).form (Pi.single 1 1) +
        v 2 * (gbitRayEff i).form (Pi.single 2 1) :=
      fun i => by rw [gbit_linear_expand (gbitRayEff i).form v, Fin.sum_univ_three]
    have hc0v : c 0 = 2 * a0 + r := rfl
    have hc1v : c 1 = 2 * a1 + r := rfl
    have hc2v : c 2 = 2 * a2 := rfl
    have hc3v : c 3 = 2 * a3 := rfl
    rw [hev, Fin.sum_univ_four, hc0v, hc1v, hc2v, hc3v]
    simp only [hray, gbitRayEff_coord]
    have he0 : e0 = a0 + a1 + a2 + a3 + r := by dsimp [r]; linarith [h1, h3]
    rw [he0, ← h0, ← h2]
    ring

theorem gbitProdForm_add_left (f₁ f₂ g : GbitVec →ₗ[ℝ] ℝ) (M : GbitBip) :
    gbitProdForm (f₁ + f₂) g M = gbitProdForm f₁ g M + gbitProdForm f₂ g M :=
  gbitBipartiteComposite.prodForm_add_left f₁ f₂ g M

theorem gbitProdForm_smul_left (c : ℝ) (f g : GbitVec →ₗ[ℝ] ℝ) (M : GbitBip) :
    gbitProdForm (c • f) g M = c * gbitProdForm f g M :=
  gbitBipartiteComposite.prodForm_smul_left c f g M

theorem gbitProdForm_add_right (f g₁ g₂ : GbitVec →ₗ[ℝ] ℝ) (M : GbitBip) :
    gbitProdForm f (g₁ + g₂) M = gbitProdForm f g₁ M + gbitProdForm f g₂ M :=
  gbitBipartiteComposite.prodForm_add_right f g₁ g₂ M

theorem gbitProdForm_smul_right (c : ℝ) (f g : GbitVec →ₗ[ℝ] ℝ) (M : GbitBip) :
    gbitProdForm f (c • g) M = c * gbitProdForm f g M :=
  gbitBipartiteComposite.prodForm_smul_right c f g M

/-- The 16 bipartite product ray effects `(gbitRayEff i) ⊗ (gbitRayEff j)` on `GbitBip`. -/
noncomputable def gbitProdRay (i j : Fin 4) : Effect gbitBipBaseNormSpace where
  form := gbitProdForm (gbitRayEff i).form (gbitRayEff j).form
  nonneg_on_pos := fun {M} hM => hM (gbitRayEff i) (gbitRayEff j)
  le_unit_on_pos := fun {M} hM => by
    have h1 : 0 ≤ gbitProdForm (gbitRayEff i).form (gbitRayEff j).complement.form M :=
      hM (gbitRayEff i) (gbitRayEff j).complement
    have h2 : 0 ≤ gbitProdForm (gbitRayEff i).complement.form
        (Effect.unitEff gbitBaseNormSpace).form M :=
      hM (gbitRayEff i).complement (Effect.unitEff gbitBaseNormSpace)
    have hej : (gbitRayEff j).form + (gbitRayEff j).complement.form = gbitBaseNormSpace.trace := by
      ext v; simp [Effect.complement_form]
    have hei : (gbitRayEff i).form + (gbitRayEff i).complement.form = gbitBaseNormSpace.trace := by
      ext v; simp [Effect.complement_form]
    have hsum : gbitProdForm (gbitRayEff i).form (gbitRayEff j).form M +
        gbitProdForm (gbitRayEff i).form (gbitRayEff j).complement.form M +
        gbitProdForm (gbitRayEff i).complement.form (Effect.unitEff gbitBaseNormSpace).form M =
        gbitBipBaseNormSpace.trace M := by
      rw [← gbitProdForm_add_right, hej]
      change gbitProdForm (gbitRayEff i).form gbitBaseNormSpace.trace M +
          gbitProdForm (gbitRayEff i).complement.form gbitBaseNormSpace.trace M = _
      rw [← gbitProdForm_add_left, hei]
      exact gbitBipartiteComposite.prodForm_unit M
    linarith

/-- Membership in the maximal non-signaling cone `gbitBipPos` is equivalent to nonnegativity on
the 16 product ray effects `gbitProdRay i j`. -/
theorem gbitBip_pos_iff_sixteen_rays (M : GbitBip) :
    gbitBipPos M ↔ ∀ i j : Fin 4, 0 ≤ (gbitProdRay i j).form M := by
  constructor
  · intro hM i j
    exact hM (gbitRayEff i) (gbitRayEff j)
  · intro hRays e f
    obtain ⟨c, hc0, hcEq⟩ := gbit_effect_eq_nonneg_sum_rays e
    obtain ⟨d, hd0, hdEq⟩ := gbit_effect_eq_nonneg_sum_rays f
    have he_form : e.form = ∑ i : Fin 4, c i • (gbitRayEff i).form := by
      ext v; simp [hcEq]
    have hf_form : f.form = ∑ j : Fin 4, d j • (gbitRayEff j).form := by
      ext v; simp [hdEq]
    have hprod : gbitProdForm e.form f.form M =
        ∑ i : Fin 4, ∑ j : Fin 4, (c i * d j) * (gbitProdRay i j).form M := by
      rw [he_form, hf_form]
      have hleft : ∀ (S : Finset (Fin 4)) (g : GbitVec →ₗ[ℝ] ℝ),
          gbitProdForm (∑ i ∈ S, c i • (gbitRayEff i).form) g M =
            ∑ i ∈ S, c i * gbitProdForm (gbitRayEff i).form g M := by
        classical
        intro S g
        induction S using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          have h0 : (0 : GbitVec →ₗ[ℝ] ℝ) = (0 : ℝ) • gbitBaseNormSpace.trace := by
            ext v; simp
          rw [h0, gbitProdForm_smul_left, zero_mul]
        | insert a S ha ih =>
          rw [Finset.sum_insert ha, gbitProdForm_add_left,
            gbitProdForm_smul_left, ih, Finset.sum_insert ha]
      have hright : ∀ (i : Fin 4) (S : Finset (Fin 4)),
          gbitProdForm (gbitRayEff i).form (∑ j ∈ S, d j • (gbitRayEff j).form) M =
            ∑ j ∈ S, d j * (gbitProdRay i j).form M := by
        classical
        intro i S
        induction S using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          have h0 : (0 : GbitVec →ₗ[ℝ] ℝ) = (0 : ℝ) • gbitBaseNormSpace.trace := by
            ext v; simp
          rw [h0, gbitProdForm_smul_right, zero_mul]
        | insert b S hb ih =>
          rw [Finset.sum_insert hb, gbitProdForm_add_right,
            gbitProdForm_smul_right, ih, Finset.sum_insert hb]
          rfl
      rw [hleft]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hright, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hprod]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hc0 i) (hd0 j)) (hRays i j)

/-- Euclidean space `ℝ^(Fin 3 × Fin 3)` carrying the Riesz dual geometry of `GbitBip`. -/
abbrev GbitBipEuc : Type := EuclideanSpace ℝ (Fin 3 × Fin 3)

/-- Linear embedding of correlation tables `GbitBip` into `GbitBipEuc`. -/
noncomputable def gbitBipToEuc : GbitBip →ₗ[ℝ] GbitBipEuc where
  toFun M := WithLp.toLp 2 (fun p : Fin 3 × Fin 3 => M p.1 p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Riesz vector representation of a linear functional `φ : GbitBip →ₗ[ℝ] ℝ` in `GbitBipEuc`. -/
noncomputable def gbitFormToEuc (φ : GbitBip →ₗ[ℝ] ℝ) : GbitBipEuc :=
  WithLp.toLp 2 (fun p : Fin 3 × Fin 3 => φ (fun a b => if a = p.1 ∧ b = p.2 then 1 else 0))

theorem gbitBip_expand (M : GbitBip) :
    M = ∑ p : Fin 3 × Fin 3, M p.1 p.2 • (fun a b : Fin 3 => if a = p.1 ∧ b = p.2 then (1 : ℝ) else 0) := by
  ext a b
  rw [Finset.sum_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (a, b)]
  · simp
  · intro q _ hq
    have hne : ¬ (a = q.1 ∧ b = q.2) := fun h => hq (Prod.ext h.1.symm h.2.symm)
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ (a, b)) hmem

theorem inner_gbitFormToEuc (φ : GbitBip →ₗ[ℝ] ℝ) (M : GbitBip) :
    ⟪gbitFormToEuc φ, gbitBipToEuc M⟫ = φ M := by
  rw [PiLp.inner_apply]
  have h1 : ∀ p : Fin 3 × Fin 3,
      ⟪(gbitFormToEuc φ) p, (gbitBipToEuc M) p⟫ =
        M p.1 p.2 * φ (fun a b => if a = p.1 ∧ b = p.2 then 1 else 0) := by
    intro p
    rfl
  simp_rw [h1]
  conv_rhs => rw [gbitBip_expand M]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, smul_eq_mul]

/-- Euclidean ray vector corresponding to `gbitProdRay p.1 p.2`. -/
noncomputable def gbitRayVec (p : Fin 4 × Fin 4) : GbitBipEuc :=
  gbitFormToEuc (gbitProdRay p.1 p.2).form

/-- Unit table `(0,0) ↦ 1`, else `0` (the maximally mixed `gbit` bipartite state). -/
def gbitUnitTable : GbitBip :=
  fun i j => if i = 0 ∧ j = 0 then 1 else 0

theorem gbitProdRay_unitTable (p : Fin 4 × Fin 4) :
    (gbitProdRay p.1 p.2).form gbitUnitTable = 1 / 4 := by
  rcases p with ⟨i, j⟩
  change gbitProdForm (gbitRayEff i).form (gbitRayEff j).form gbitUnitTable = 1 / 4
  rw [gbitProdForm_apply]
  simp only [gbitUnitTable, Fin.sum_univ_three]
  have h01 : (gbitRayEff i).form (Pi.single 0 1) = 1 / 2 := by
    fin_cases i <;> simp [gbitRayEff_coord]
  have h02 : (gbitRayEff j).form (Pi.single 0 1) = 1 / 2 := by
    fin_cases j <;> simp [gbitRayEff_coord]
  simp [h01, h02]
  norm_num

theorem inner_gbitRayVec_unitTable (p : Fin 4 × Fin 4) :
    ⟪gbitRayVec p, gbitBipToEuc gbitUnitTable⟫ = 1 / 4 := by
  rw [gbitRayVec, inner_gbitFormToEuc, gbitProdRay_unitTable]

/-- Closed pointed cone generated by the 16 product ray vectors in `GbitBipEuc`. -/
noncomputable def gbitSepCone : ProperCone ℝ GbitBipEuc where
  carrier := { y : GbitBipEuc | ∃ c : Fin 4 × Fin 4 → ℝ,
    (∀ p, 0 ≤ c p) ∧ y = ∑ p : Fin 4 × Fin 4, c p • gbitRayVec p }
  zero_mem' := ⟨fun _ => 0, fun _ => le_rfl, by simp⟩
  add_mem' := by
    rintro y₁ y₂ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    refine ⟨fun p => c₁ p + c₂ p, fun p => add_nonneg (hc₁ p) (hc₂ p), ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => (add_smul _ _ _).symm
  smul_mem' := by
    rintro ⟨r, hr⟩ y ⟨c, hc, rfl⟩
    refine ⟨fun p => r * c p, fun p => mul_nonneg hr (hc p), ?_⟩
    change (r : ℝ) • ∑ p : Fin 4 × Fin 4, c p • gbitRayVec p = _
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => smul_smul r (c p) (gbitRayVec p)
  isClosed' := by
    apply IsSeqClosed.isClosed
    intro yseq y hy hLim
    choose c hc0 hcEq using hy
    let u := gbitBipToEuc gbitUnitTable
    have huLim : Filter.Tendsto (fun n => ⟪yseq n, u⟫) Filter.atTop (nhds ⟪y, u⟫) :=
      hLim.inner tendsto_const_nhds
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp huLim 1 one_pos
    let M0 : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      (fun n => ⟪yseq n, u⟫)
    let B : ℝ := 4 * max (‖⟪y, u⟫‖ + 1) (max M0 0)
    have hcBound : ∀ n p, c n p ∈ Set.Icc (0 : ℝ) B := by
      intro n p
      refine ⟨hc0 n p, ?_⟩
      have hInner : ⟪yseq n, u⟫ = (1 / 4 : ℝ) * ∑ q : Fin 4 × Fin 4, c n q := by
        rw [hcEq n, sum_inner]
        have hEqSum : (∑ q : Fin 4 × Fin 4, ⟪c n q • gbitRayVec q, u⟫) =
            ∑ q : Fin 4 × Fin 4, c n q * (1 / 4 : ℝ) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [real_inner_smul_left]
          exact congrArg (c n q * ·) (inner_gbitRayVec_unitTable q)
        rw [hEqSum, ← Finset.sum_mul]
        ring
      have hSingle : c n p ≤ ∑ q : Fin 4 × Fin 4, c n q :=
        Finset.single_le_sum (fun q _ => hc0 n q) (Finset.mem_univ p)
      have hUbound : ⟪yseq n, u⟫ ≤ max (‖⟪y, u⟫‖ + 1) (max M0 0) := by
        by_cases hn : N ≤ n
        · have hdist := hN n hn
          rw [Real.dist_eq] at hdist
          have hle1 : ⟪yseq n, u⟫ ≤ ⟪y, u⟫ + 1 := by linarith [(abs_lt.mp hdist).2]
          have hle2 : ⟪y, u⟫ + 1 ≤ ‖⟪y, u⟫‖ + 1 := by
            rw [Real.norm_eq_abs]
            linarith [le_abs_self ⟪y, u⟫]
          exact le_trans (hle1.trans hle2) (le_max_left _ _)
        · have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
          have hleM0 : ⟪yseq n, u⟫ ≤ M0 := Finset.le_sup' (fun k => ⟪yseq k, u⟫) hmem
          exact le_trans hleM0 (le_trans (le_max_left _ _) (le_max_right _ _))
      dsimp [B]
      rw [Real.norm_eq_abs] at hUbound
      linarith
    let K : Set (Fin 4 × Fin 4 → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) B
    have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
    have hmemK : ∀ n, c n ∈ K := fun n p _ => hcBound n p
    obtain ⟨cLim, hcLimMem, φ, hφMono, hcTend⟩ := hK.tendsto_subseq hmemK
    have hSumTend : Filter.Tendsto (fun k => ∑ p : Fin 4 × Fin 4, c (φ k) p • gbitRayVec p)
        Filter.atTop (nhds (∑ p : Fin 4 × Fin 4, cLim p • gbitRayVec p)) := by
      refine tendsto_finsetSum Finset.univ fun p _ => ?_
      exact ((continuous_apply p).tendsto _ |>.comp hcTend).smul tendsto_const_nhds
    have hySubLim : Filter.Tendsto (fun k => yseq (φ k)) Filter.atTop (nhds y) :=
      hLim.comp hφMono.tendsto_atTop
    have hEqSeq : (fun k => ∑ p : Fin 4 × Fin 4, c (φ k) p • gbitRayVec p) = fun k => yseq (φ k) := by
      funext k; exact (hcEq (φ k)).symm
    rw [hEqSeq] at hSumTend
    have hyEq : y = ∑ p : Fin 4 × Fin 4, cLim p • gbitRayVec p :=
      tendsto_nhds_unique hySubLim hSumTend
    exact ⟨cLim, fun p => (hcLimMem p (Set.mem_univ p)).1, hyEq⟩

/-- **Dual-Cone Separability of ALL Bipartite `gbit` Effects (`gbitBip_every_effect_separable`):**
Every bipartite `gbit` effect `E : Effect gbitBipBaseNormSpace` is an exact nonnegative linear
combination of the 16 product ray effects `gbitProdRay i j`. -/
theorem gbitBip_every_effect_separable (E : Effect gbitBipBaseNormSpace) :
    ∃ c : Fin 4 × Fin 4 → ℝ, (∀ p : Fin 4 × Fin 4, 0 ≤ c p) ∧
      ∀ M : GbitBip, E.form M = ∑ p : Fin 4 × Fin 4, c p * (gbitProdRay p.1 p.2).form M := by
  let eVec : GbitBipEuc := gbitFormToEuc E.form
  have heInDouble : eVec ∈ ProperCone.innerDual (ProperCone.innerDual (gbitSepCone : Set GbitBipEuc)) := by
    rw [ProperCone.mem_innerDual]
    intro m hm
    rw [SetLike.mem_coe, ProperCone.mem_innerDual] at hm
    let M : GbitBip := fun i j => m (i, j)
    have hMEq : gbitBipToEuc M = m := by
      ext p; rfl
    have hPosRays : ∀ i j : Fin 4, 0 ≤ (gbitProdRay i j).form M := by
      intro i j
      have hr : gbitRayVec (i, j) ∈ (gbitSepCone : Set GbitBipEuc) := by
        refine ⟨fun p => if p = (i, j) then 1 else 0, fun p => by dsimp only; split_ifs <;> norm_num, ?_⟩
        rw [Finset.sum_eq_single (i, j)]
        · simp
        · intro q _ hq; simp [hq]
        · intro hmem; exact absurd (Finset.mem_univ (i, j)) hmem
      have hInn := hm hr
      rw [← hMEq, gbitRayVec, inner_gbitFormToEuc] at hInn
      exact hInn
    have hPosM : gbitBipPos M := (gbitBip_pos_iff_sixteen_rays M).mpr hPosRays
    have hEnn : 0 ≤ E.form M := E.nonneg_on_pos hPosM
    rw [← inner_gbitFormToEuc E.form M, hMEq, real_inner_comm] at hEnn
    exact hEnn
  rw [ProperCone.innerDual_innerDual] at heInDouble
  obtain ⟨c, hc0, hcEq⟩ := heInDouble
  refine ⟨c, hc0, fun M => ?_⟩
  rw [← inner_gbitFormToEuc E.form M]
  change ⟪eVec, gbitBipToEuc M⟫ = _
  rw [hcEq, sum_inner]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [real_inner_smul_left, gbitRayVec, inner_gbitFormToEuc]

/-- Explicit integer witness separating ray `(0, 0)` from the other 15 product rays. -/
def gbitWitness00 : GbitBip
  | 0, 0 => 1
  | 0, 1 => -1
  | 1, 0 => -1
  | 1, 1 => -2
  | _, _ => 0

theorem gbitProdRay_witness00_zero :
    (gbitProdRay 0 0).form gbitWitness00 = -(3 / 4 : ℝ) := by
  change gbitProdForm (gbitRayEff 0).form (gbitRayEff 0).form gbitWitness00 = -(3 / 4 : ℝ)
  rw [gbitProdForm_apply]
  simp only [Fin.sum_univ_three, gbitRayEff_coord, gbitWitness00]
  norm_num

theorem gbitProdRay_witness00_other {i j : Fin 4} (h : (i, j) ≠ (0, 0)) :
    0 ≤ (gbitProdRay i j).form gbitWitness00 := by
  change 0 ≤ gbitProdForm (gbitRayEff i).form (gbitRayEff j).form gbitWitness00
  rw [gbitProdForm_apply]
  fin_cases i <;> fin_cases j
  · exact absurd rfl h
  all_goals
    simp only [Fin.sum_univ_three, gbitRayEff_coord, gbitWitness00]
    norm_num

/-- Linear coordinate symmetry sending `gbitRayEff k` to `gbitRayEff 0` via pullback. -/
def gbitRayLift (k : Fin 4) : GbitVec →ₗ[ℝ] GbitVec :=
  match k with
  | 0 => d4LinearMap false true true
  | 1 => d4LinearMap false false true
  | 2 => d4LinearMap true true true
  | 3 => d4LinearMap true true false

/-- Permutation on `Fin 4` induced by `gbitRayLift k` on `gbitRayEff`. -/
def gbitRayPermIdx (k i : Fin 4) : Fin 4 :=
  match k, i with
  | 0, i => i
  | 1, 0 => 1
  | 1, 1 => 0
  | 1, 2 => 2
  | 1, 3 => 3
  | 2, 0 => 2
  | 2, 1 => 3
  | 2, 2 => 0
  | 2, 3 => 1
  | 3, 0 => 2
  | 3, 1 => 3
  | 3, 2 => 1
  | 3, 3 => 0

theorem gbitRayPermIdx_eq_zero_iff (k i : Fin 4) :
    gbitRayPermIdx k i = 0 ↔ i = k := by
  fin_cases k <;> fin_cases i <;> decide

theorem gbitRayEff_comp_lift (k i : Fin 4) (v : GbitVec) :
    (gbitRayEff i).form (gbitRayLift k v) = (gbitRayEff (gbitRayPermIdx k i)).form v := by
  fin_cases k <;> fin_cases i <;>
    simp [gbitRayEff, gbitRayLift, gbitRayPermIdx, d4LinearMap, gbitEffX, gbitEffY,
      Effect.complement, gbitBaseNormSpace, gbitUnit, signOf] <;>
    ring

/-- Witness table `gbitWitness i₀ j₀` evaluating strictly negative on `(i₀, j₀)` and nonnegative
on all other 15 product rays. -/
noncomputable def gbitWitness (i₀ j₀ : Fin 4) : GbitBip :=
  fun a b => ∑ c : Fin 3, ∑ d : Fin 3,
    (gbitRayLift i₀ (Pi.single c 1)) a * (gbitRayLift j₀ (Pi.single d 1)) b * gbitWitness00 c d

theorem gbitProdRay_witness_eval (i₀ j₀ i j : Fin 4) :
    (gbitProdRay i j).form (gbitWitness i₀ j₀) =
      (gbitProdRay (gbitRayPermIdx i₀ i) (gbitRayPermIdx j₀ j)).form gbitWitness00 := by
  change gbitProdForm (gbitRayEff i).form (gbitRayEff j).form (gbitWitness i₀ j₀) =
    gbitProdForm (gbitRayEff (gbitRayPermIdx i₀ i)).form (gbitRayEff (gbitRayPermIdx j₀ j)).form
      gbitWitness00
  rw [gbitProdForm_apply, gbitProdForm_apply]
  have hL : ∀ c : Fin 3,
      ∑ a : Fin 3, (gbitRayEff i).form (Pi.single a 1) * (gbitRayLift i₀ (Pi.single c 1)) a =
        (gbitRayEff (gbitRayPermIdx i₀ i)).form (Pi.single c 1) := by
    intro c
    calc
      ∑ a : Fin 3, (gbitRayEff i).form (Pi.single a 1) * (gbitRayLift i₀ (Pi.single c 1)) a
          = ∑ a : Fin 3, (gbitRayLift i₀ (Pi.single c 1)) a * (gbitRayEff i).form (Pi.single a 1) :=
        Finset.sum_congr rfl fun a _ => mul_comm _ _
      _ = (gbitRayEff i).form (gbitRayLift i₀ (Pi.single c 1)) :=
        (gbit_linear_expand (gbitRayEff i).form (gbitRayLift i₀ (Pi.single c 1))).symm
      _ = (gbitRayEff (gbitRayPermIdx i₀ i)).form (Pi.single c 1) :=
        gbitRayEff_comp_lift i₀ i (Pi.single c 1)
  have hR : ∀ d : Fin 3,
      ∑ b : Fin 3, (gbitRayEff j).form (Pi.single b 1) * (gbitRayLift j₀ (Pi.single d 1)) b =
        (gbitRayEff (gbitRayPermIdx j₀ j)).form (Pi.single d 1) := by
    intro d
    calc
      ∑ b : Fin 3, (gbitRayEff j).form (Pi.single b 1) * (gbitRayLift j₀ (Pi.single d 1)) b
          = ∑ b : Fin 3, (gbitRayLift j₀ (Pi.single d 1)) b * (gbitRayEff j).form (Pi.single b 1) :=
        Finset.sum_congr rfl fun b _ => mul_comm _ _
      _ = (gbitRayEff j).form (gbitRayLift j₀ (Pi.single d 1)) :=
        (gbit_linear_expand (gbitRayEff j).form (gbitRayLift j₀ (Pi.single d 1))).symm
      _ = (gbitRayEff (gbitRayPermIdx j₀ j)).form (Pi.single d 1) :=
        gbitRayEff_comp_lift j₀ j (Pi.single d 1)
  calc
    ∑ a : Fin 3, ∑ b : Fin 3, (gbitRayEff i).form (Pi.single a 1) *
        (gbitRayEff j).form (Pi.single b 1) *
        (∑ c : Fin 3, ∑ d : Fin 3, (gbitRayLift i₀ (Pi.single c 1)) a *
          (gbitRayLift j₀ (Pi.single d 1)) b * gbitWitness00 c d)
        = ∑ c : Fin 3, ∑ d : Fin 3,
            (∑ a : Fin 3, (gbitRayEff i).form (Pi.single a 1) * (gbitRayLift i₀ (Pi.single c 1)) a) *
            (∑ b : Fin 3, (gbitRayEff j).form (Pi.single b 1) * (gbitRayLift j₀ (Pi.single d 1)) b) *
            gbitWitness00 c d := by
      simp only [Fin.sum_univ_three]; ring
    _ = ∑ c : Fin 3, ∑ d : Fin 3,
          (gbitRayEff (gbitRayPermIdx i₀ i)).form (Pi.single c 1) *
          (gbitRayEff (gbitRayPermIdx j₀ j)).form (Pi.single d 1) * gbitWitness00 c d := by
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by rw [hL c, hR d]

theorem gbitProdRay_witness_self (i₀ j₀ : Fin 4) :
    (gbitProdRay i₀ j₀).form (gbitWitness i₀ j₀) = -(3 / 4 : ℝ) := by
  rw [gbitProdRay_witness_eval]
  have hi : gbitRayPermIdx i₀ i₀ = 0 := (gbitRayPermIdx_eq_zero_iff i₀ i₀).mpr rfl
  have hj : gbitRayPermIdx j₀ j₀ = 0 := (gbitRayPermIdx_eq_zero_iff j₀ j₀).mpr rfl
  rw [hi, hj, gbitProdRay_witness00_zero]

theorem gbitProdRay_witness_other {i₀ j₀ i j : Fin 4} (hne : (i, j) ≠ (i₀, j₀)) :
    0 ≤ (gbitProdRay i j).form (gbitWitness i₀ j₀) := by
  rw [gbitProdRay_witness_eval]
  refine gbitProdRay_witness00_other ?_
  intro heq
  apply hne
  have hi := (gbitRayPermIdx_eq_zero_iff i₀ i).mp (congrArg Prod.fst heq)
  have hj := (gbitRayPermIdx_eq_zero_iff j₀ j).mp (congrArg Prod.snd heq)
  exact Prod.ext hi hj

/-- **Extremality of All 16 Product Rays (`gbitBip_sixteen_rays_extreme`):**
No product ray effect `gbitProdRay i₀ j₀` lies in the nonnegative cone spanned by the other 15
rays (in particular, no two distinct rays are positive scalar multiples of each other). -/
theorem gbitBip_sixteen_rays_extreme (i₀ j₀ : Fin 4)
    (c : Fin 4 × Fin 4 → ℝ) (hc0 : ∀ p, 0 ≤ c p) (hcSelf : c (i₀, j₀) = 0) :
    ¬ (∀ M : GbitBip, (gbitProdRay i₀ j₀).form M =
        ∑ p : Fin 4 × Fin 4, c p * (gbitProdRay p.1 p.2).form M) := by
  intro hEq
  have hW := hEq (gbitWitness i₀ j₀)
  rw [gbitProdRay_witness_self] at hW
  have hNonneg : 0 ≤ ∑ p : Fin 4 × Fin 4, c p * (gbitProdRay p.1 p.2).form (gbitWitness i₀ j₀) := by
    refine Finset.sum_nonneg fun p _ => ?_
    by_cases hp : p = (i₀, j₀)
    · subst hp; simp [hcSelf]
    · exact mul_nonneg (hc0 p) (gbitProdRay_witness_other hp)
  linarith

end BipartiteDualCone

/-! ## Section 4: Gross–Müller–Colbeck–Dahlsten Trivial Reversible Dynamics -/

section BoxworldTrivialDynamics

theorem gbitProdRay_nonneg_degen_forced (p₀ : Fin 4 × Fin 4) (w : Fin 4 × Fin 4 → ℝ)
    (hw0 : ∀ r, 0 ≤ w r)
    (hEq : ∀ M : GbitBip, (gbitProdRay p₀.1 p₀.2).form M =
      ∑ r : Fin 4 × Fin 4, w r * (gbitProdRay r.1 r.2).form M) :
    w p₀ = 1 ∧ ∀ r : Fin 4 × Fin 4, r ≠ p₀ → w r = 0 := by
  have hUnit := hEq gbitUnitTable
  simp_rw [gbitProdRay_unitTable] at hUnit
  have hSumOne : ∑ r : Fin 4 × Fin 4, w r = 1 := by
    have hmul : (1 / 4 : ℝ) = (∑ r : Fin 4 × Fin 4, w r) * (1 / 4 : ℝ) := by
      simpa [← Finset.sum_mul] using hUnit
    linarith
  have hw_le_one : w p₀ ≤ 1 := by
    rw [← hSumOne]
    exact Finset.single_le_sum (fun r _ => hw0 r) (Finset.mem_univ p₀)
  have hwp0_eq_one : w p₀ = 1 := by
    by_contra hne
    have hlt : w p₀ < 1 := lt_of_le_of_ne hw_le_one hne
    have hpos : 0 < 1 - w p₀ := sub_pos.mpr hlt
    let c : Fin 4 × Fin 4 → ℝ := fun r => if r = p₀ then 0 else w r / (1 - w p₀)
    refine gbitBip_sixteen_rays_extreme p₀.1 p₀.2 c
      (fun r => by dsimp only [c]; split_ifs; exact le_rfl; exact div_nonneg (hw0 r) hpos.le)
      (by simp [c]) (fun M => ?_)
    have hM := hEq M
    have hSplit : (∑ r : Fin 4 × Fin 4, w r * (gbitProdRay r.1 r.2).form M) =
        w p₀ * (gbitProdRay p₀.1 p₀.2).form M +
        ∑ r ∈ Finset.univ.erase p₀, w r * (gbitProdRay r.1 r.2).form M := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₀)]
    rw [hSplit] at hM
    have hDiff : (1 - w p₀) * (gbitProdRay p₀.1 p₀.2).form M =
        ∑ r ∈ Finset.univ.erase p₀, w r * (gbitProdRay r.1 r.2).form M := by linarith
    have hDiv : (gbitProdRay p₀.1 p₀.2).form M =
        ∑ r ∈ Finset.univ.erase p₀, (w r / (1 - w p₀)) * (gbitProdRay r.1 r.2).form M := by
      have hmul : (gbitProdRay p₀.1 p₀.2).form M =
          (∑ r ∈ Finset.univ.erase p₀, w r * (gbitProdRay r.1 r.2).form M) / (1 - w p₀) := by
        field_simp [hpos.ne']; linarith
      rw [hmul, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hDiv, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₀)]
    simp only [c, ↓reduceIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hne' : r ≠ p₀ := (Finset.mem_erase.mp hr).1
    simp [hne']
  refine ⟨hwp0_eq_one, fun r hr => ?_⟩
  have hRest : ∑ q ∈ Finset.univ.erase p₀, w q = 0 := by
    have hsp := Finset.add_sum_erase Finset.univ w (Finset.mem_univ p₀)
    linarith
  have hle : w r ≤ ∑ q ∈ Finset.univ.erase p₀, w q :=
    Finset.single_le_sum (fun q _ => hw0 q) (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
  linarith [hw0 r]

/-- **Ray Permutation Theorem (`revAuto_maps_extreme_effect_ray`):**
Any reversible automorphism `T : RevAuto gbitBipBaseNormSpace` maps each of the 16 product ray
effects `(gbitProdRay p.1 p.2).pullback T.fwd` to a positive scalar multiple of a unique
product ray effect `gbitProdRay q.1 q.2`, inducing a bijection `Fin 4 × Fin 4 ≃ Fin 4 × Fin 4`. -/
theorem revAuto_maps_extreme_effect_ray (T : RevAuto gbitBipBaseNormSpace) (p : Fin 4 × Fin 4) :
    ∃! q : Fin 4 × Fin 4, ∃ α : ℝ, 0 < α ∧
      ∀ M : GbitBip, ((gbitProdRay p.1 p.2).pullback T.fwd).form M =
        α * (gbitProdRay q.1 q.2).form M := by
  obtain ⟨c, hc0, hcEq⟩ := gbitBip_every_effect_separable ((gbitProdRay p.1 p.2).pullback T.fwd)
  have hd : ∀ q : Fin 4 × Fin 4, ∃ d : Fin 4 × Fin 4 → ℝ, (∀ r, 0 ≤ d r) ∧
      ∀ M : GbitBip, ((gbitProdRay q.1 q.2).pullback T.inv).form M =
        ∑ r : Fin 4 × Fin 4, d r * (gbitProdRay r.1 r.2).form M :=
    fun q => gbitBip_every_effect_separable ((gbitProdRay q.1 q.2).pullback T.inv)
  choose d hd0 hdEq using hd
  let w : Fin 4 × Fin 4 → ℝ := fun r => ∑ q : Fin 4 × Fin 4, c q * d q r
  have hw0 : ∀ r, 0 ≤ w r := fun r =>
    Finset.sum_nonneg fun q _ => mul_nonneg (hc0 q) (hd0 q r)
  have hwEq : ∀ M : GbitBip, (gbitProdRay p.1 p.2).form M =
      ∑ r : Fin 4 × Fin 4, w r * (gbitProdRay r.1 r.2).form M := by
    intro M
    have hRt : (gbitProdRay p.1 p.2).form M =
        ((gbitProdRay p.1 p.2).pullback T.fwd).form (T.inv.map M) := by
      change (gbitProdRay p.1 p.2).form M = (gbitProdRay p.1 p.2).form (T.fwd.map (T.inv.map M))
      rw [T.right_inv]
    rw [hRt, hcEq (T.inv.map M)]
    have h1 : ∀ q, ((gbitProdRay q.1 q.2).form (T.inv.map M)) =
        ∑ r : Fin 4 × Fin 4, d q r * (gbitProdRay r.1 r.2).form M := fun q => hdEq q M
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [w, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => by ring
  obtain ⟨_, hwOther⟩ := gbitProdRay_nonneg_degen_forced p w hw0 hwEq
  have hExQ : ∃ q₀ : Fin 4 × Fin 4, 0 < c q₀ := by
    by_contra hnone
    push Not at hnone
    have hcz : ∀ q, c q = 0 := fun q => le_antisymm (hnone q) (hc0 q)
    have hwz : w p = 0 := by simp [w, hcz]
    linarith
  obtain ⟨q₀, hcq0⟩ := hExQ
  have hDq0_other : ∀ r, r ≠ p → d q₀ r = 0 := by
    intro r hr
    have hsum0 : ∑ q : Fin 4 × Fin 4, c q * d q r = 0 := hwOther r hr
    have hle : c q₀ * d q₀ r ≤ ∑ q : Fin 4 × Fin 4, c q * d q r :=
      Finset.single_le_sum (fun q _ => mul_nonneg (hc0 q) (hd0 q r)) (Finset.mem_univ q₀)
    have h0 : c q₀ * d q₀ r = 0 := le_antisymm (hsum0 ▸ hle) (mul_nonneg (hc0 q₀) (hd0 q₀ r))
    exact (mul_eq_zero.mp h0).resolve_left hcq0.ne'
  have hdq0_pos : 0 < d q₀ p := by
    by_contra hle
    have hdz : d q₀ p = 0 := le_antisymm (not_lt.mp hle) (hd0 q₀ p)
    have hInvZero : ((gbitProdRay q₀.1 q₀.2).pullback T.inv).form (T.fwd.map gbitUnitTable) = 0 := by
      rw [hdEq q₀ (T.fwd.map gbitUnitTable), Finset.sum_eq_single p]
      · simp [hdz]
      · intro r _ hr; simp [hDq0_other r hr]
      · intro hmem; exact absurd (Finset.mem_univ p) hmem
    change (gbitProdRay q₀.1 q₀.2).form (T.inv.map (T.fwd.map gbitUnitTable)) = 0 at hInvZero
    rw [T.left_inv, gbitProdRay_unitTable] at hInvZero
    norm_num at hInvZero
  have hUnique : ∀ q : Fin 4 × Fin 4, 0 < c q → q = q₀ := by
    intro q hcq
    have hDq_other : ∀ r, r ≠ p → d q r = 0 := by
      intro r hr
      have hsum0 : ∑ q' : Fin 4 × Fin 4, c q' * d q' r = 0 := hwOther r hr
      have hle : c q * d q r ≤ ∑ q' : Fin 4 × Fin 4, c q' * d q' r :=
        Finset.single_le_sum (fun q' _ => mul_nonneg (hc0 q') (hd0 q' r)) (Finset.mem_univ q)
      have h0 : c q * d q r = 0 := le_antisymm (hsum0 ▸ hle) (mul_nonneg (hc0 q) (hd0 q r))
      exact (mul_eq_zero.mp h0).resolve_left hcq.ne'
    have hdq_pos : 0 < d q p := by
      by_contra hle
      have hdz : d q p = 0 := le_antisymm (not_lt.mp hle) (hd0 q p)
      have hInvZero : ((gbitProdRay q.1 q.2).pullback T.inv).form (T.fwd.map gbitUnitTable) = 0 := by
        rw [hdEq q (T.fwd.map gbitUnitTable), Finset.sum_eq_single p]
        · simp [hdz]
        · intro r _ hr; simp [hDq_other r hr]
        · intro hmem; exact absurd (Finset.mem_univ p) hmem
      change (gbitProdRay q.1 q.2).form (T.inv.map (T.fwd.map gbitUnitTable)) = 0 at hInvZero
      rw [T.left_inv, gbitProdRay_unitTable] at hInvZero
      norm_num at hInvZero
    by_contra hne
    have hProp : ∀ M : GbitBip, (gbitProdRay q.1 q.2).form M =
        (d q p / d q₀ p) * (gbitProdRay q₀.1 q₀.2).form M := by
      intro M
      have hqM : (gbitProdRay q.1 q.2).form M =
          ((gbitProdRay q.1 q.2).pullback T.inv).form (T.fwd.map M) := by
        change _ = (gbitProdRay q.1 q.2).form (T.inv.map (T.fwd.map M))
        rw [T.left_inv]
      have hq0M : (gbitProdRay q₀.1 q₀.2).form M =
          ((gbitProdRay q₀.1 q₀.2).pullback T.inv).form (T.fwd.map M) := by
        change _ = (gbitProdRay q₀.1 q₀.2).form (T.inv.map (T.fwd.map M))
        rw [T.left_inv]
      rw [hqM, hdEq q (T.fwd.map M), Finset.sum_eq_single p _ (fun hm => absurd (Finset.mem_univ p) hm)]
      · rw [hq0M, hdEq q₀ (T.fwd.map M), Finset.sum_eq_single p _ (fun hm => absurd (Finset.mem_univ p) hm)]
        · field_simp [hdq0_pos.ne']
        · intro r _ hr; simp [hDq0_other r hr]
      · intro r _ hr; simp [hDq_other r hr]
    let c' : Fin 4 × Fin 4 → ℝ := fun r => if r = q₀ then d q p / d q₀ p else 0
    refine gbitBip_sixteen_rays_extreme q.1 q.2 c'
      (fun r => by dsimp only [c']; split_ifs; exact div_nonneg hdq_pos.le hdq0_pos.le; exact le_rfl)
      (by simp [c', hne]) (fun M => ?_)
    rw [hProp M, Finset.sum_eq_single q₀]
    · simp [c']
    · intro r _ hr; simp [c', hr]
    · intro hmem; exact absurd (Finset.mem_univ q₀) hmem
  refine ⟨q₀, ⟨c q₀, hcq0, fun M => ?_⟩, ?_⟩
  · rw [hcEq M, Finset.sum_eq_single q₀]
    · intro r _ hr
      have hcr0 : c r = 0 := by
        by_contra hne0
        exact hr (hUnique r (lt_of_le_of_ne (hc0 r) (Ne.symm hne0)))
      simp [hcr0]
    · intro hmem; exact absurd (Finset.mem_univ q₀) hmem
  · intro q' ⟨α', hα'0, hα'Eq⟩
    by_contra hne
    have hProp : ∀ M : GbitBip, (gbitProdRay q'.1 q'.2).form M =
        (c q₀ / α') * (gbitProdRay q₀.1 q₀.2).form M := by
      intro M
      have h1 := hα'Eq M
      have h2 : ((gbitProdRay p.1 p.2).pullback T.fwd).form M =
          c q₀ * (gbitProdRay q₀.1 q₀.2).form M := by
        rw [hcEq M, Finset.sum_eq_single q₀]
        · intro r _ hr
          have hcr0 : c r = 0 := by
            by_contra hne0
            exact hr (hUnique r (lt_of_le_of_ne (hc0 r) (Ne.symm hne0)))
          simp [hcr0]
        · intro hmem; exact absurd (Finset.mem_univ q₀) hmem
      rw [h1] at h2
      field_simp [hα'0.ne']; linarith
    let c' : Fin 4 × Fin 4 → ℝ := fun r => if r = q₀ then c q₀ / α' else 0
    exact gbitBip_sixteen_rays_extreme q'.1 q'.2 c'
      (fun r => by dsimp only [c']; split_ifs; exact div_nonneg hcq0.le hα'0.le; exact le_rfl)
      (by simp [c', hne]) (fun M => by
        rw [hProp M, Finset.sum_eq_single q₀]
        · simp [c']
        · intro r _ hr; simp [c', hr]
        · intro hmem; exact absurd (Finset.mem_univ q₀) hmem)

/-- Induced permutation on the 16 product rays `Fin 4 × Fin 4` associated with `T : RevAuto gbitBipBaseNormSpace`. -/
noncomputable def revAutoRayPerm (T : RevAuto gbitBipBaseNormSpace) : Equiv.Perm (Fin 4 × Fin 4) :=
  let toFun : Fin 4 × Fin 4 → Fin 4 × Fin 4 := fun p => Classical.choose (revAuto_maps_extreme_effect_ray T p)
  have hSpec : ∀ p, ∃ α : ℝ, 0 < α ∧
      ∀ M : GbitBip, ((gbitProdRay p.1 p.2).pullback T.fwd).form M =
        α * (gbitProdRay (toFun p).1 (toFun p).2).form M :=
    fun p => (Classical.choose_spec (revAuto_maps_extreme_effect_ray T p)).1
  have hInj : Function.Injective toFun := by
    intro p₁ p₂ hp
    by_contra hne
    obtain ⟨α₁, hα₁, hEq₁⟩ := hSpec p₁
    obtain ⟨α₂, hα₂, hEq₂⟩ := hSpec p₂
    have hProp : ∀ M : GbitBip, (gbitProdRay p₁.1 p₁.2).form M =
        (α₁ / α₂) * (gbitProdRay p₂.1 p₂.2).form M := by
      intro M
      have h1 := hEq₁ (T.inv.map M)
      have h2 := hEq₂ (T.inv.map M)
      change (gbitProdRay p₁.1 p₁.2).form (T.fwd.map (T.inv.map M)) = _ at h1
      change (gbitProdRay p₂.1 p₂.2).form (T.fwd.map (T.inv.map M)) = _ at h2
      rw [T.right_inv] at h1 h2
      rw [hp] at h1
      rw [h1, h2]
      field_simp [hα₂.ne']
    let c' : Fin 4 × Fin 4 → ℝ := fun r => if r = p₂ then α₁ / α₂ else 0
    exact gbitBip_sixteen_rays_extreme p₁.1 p₁.2 c'
      (fun r => by dsimp only [c']; split_ifs; exact div_nonneg hα₁.le hα₂.le; exact le_rfl)
      (by simp [c', hne]) (fun M => by
        rw [hProp M, Finset.sum_eq_single p₂]
        · simp [c']
        · intro r _ hr; simp [c', hr]
        · intro hmem; exact absurd (Finset.mem_univ p₂) hmem)
  Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hInj, rfl⟩)

theorem revAutoRayPerm_spec (T : RevAuto gbitBipBaseNormSpace) (p : Fin 4 × Fin 4) :
    ∃ α : ℝ, 0 < α ∧
      ∀ M : GbitBip, ((gbitProdRay p.1 p.2).pullback T.fwd).form M =
        α * (gbitProdRay (revAutoRayPerm T p).1 (revAutoRayPerm T p).2).form M :=
  (Classical.choose_spec (revAuto_maps_extreme_effect_ray T p)).1

/-- Number of the 16 bipartite product ray effects vanishing on state `s`. -/
noncomputable def zeroRayCount (s : State gbitBipBaseNormSpace) : ℕ :=
  (Finset.univ.filter fun p : Fin 4 × Fin 4 => (gbitProdRay p.1 p.2).eval s = 0).card

/-- Every `RevAuto gbitBipBaseNormSpace` preserves `zeroRayCount`. -/
theorem gbitBip_revAuto_preserves_zeroRayCount (T : RevAuto gbitBipBaseNormSpace)
    (s : State gbitBipBaseNormSpace) :
    zeroRayCount (T.fwd.applyState s) = zeroRayCount s := by
  unfold zeroRayCount
  refine Finset.card_equiv (revAutoRayPerm T) fun p => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [T.preserves_zero_iff]
  obtain ⟨α, hα, hEq⟩ := revAutoRayPerm_spec T p
  change ((gbitProdRay p.1 p.2).pullback T.fwd).form s.val = 0 ↔
    (gbitProdRay (revAutoRayPerm T p).1 (revAutoRayPerm T p).2).form s.val = 0
  rw [hEq s.val, mul_eq_zero]
  simp [hα.ne']

theorem gbitProdRay_eval_prodState (i j : Fin 4) (s₁ s₂ : State gbitBaseNormSpace) :
    (gbitProdRay i j).eval (gbitBipartiteComposite.prodState s₁ s₂) =
      (gbitRayEff i).eval s₁ * (gbitRayEff j).eval s₂ :=
  gbitBipartiteComposite.prodForm_prodState (gbitRayEff i).form (gbitRayEff j).form s₁ s₂

theorem gbitRayEff_eval_vertex (i : Fin 4) (a b : Bool) :
    (gbitRayEff i).eval (gbitVertex a b) =
      match i with
      | 0 => if a then 1 else 0
      | 1 => if a then 0 else 1
      | 2 => if b then 1 else 0
      | 3 => if b then 0 else 1 := by
  fin_cases i <;> cases a <;> cases b <;>
    simp [gbitRayEff, gbitEffX, gbitEffY, Effect.complement, Effect.eval, gbitVertex,
      gbitBaseNormSpace, gbitUnit, signOf]

/-- Every product vertex `gbitVertex a b ⊗ gbitVertex c d` vanishes on exactly 12 of the 16 rays. -/
theorem zeroRayCount_prodVertex (a b c d : Bool) :
    zeroRayCount (gbitBipartiteComposite.prodState (gbitVertex a b) (gbitVertex c d)) = 12 := by
  unfold zeroRayCount
  have hRayZ : ∀ (x y : Bool) (k : Fin 4),
      (gbitRayEff k).eval (gbitVertex x y) = 0 ↔
        (k = (if x then (1 : Fin 4) else 0) ∨ k = (if y then (3 : Fin 4) else 2)) := by
    intro x y k
    rw [gbitRayEff_eval_vertex]
    cases x <;> cases y <;> fin_cases k <;> simp
  have hPred : ∀ p : Fin 4 × Fin 4,
      (gbitProdRay p.1 p.2).eval (gbitBipartiteComposite.prodState (gbitVertex a b) (gbitVertex c d)) = 0 ↔
        (p.1 = (if a then (1 : Fin 4) else 0) ∨ p.1 = (if b then (3 : Fin 4) else 2) ∨
         p.2 = (if c then (1 : Fin 4) else 0) ∨ p.2 = (if d then (3 : Fin 4) else 2)) := by
    rintro ⟨i, j⟩
    rw [gbitProdRay_eval_prodState, mul_eq_zero, hRayZ a b i, hRayZ c d j]
    tauto
  rw [Finset.filter_congr (fun p _ => hPred p)]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The Popescu–Rohrlich box `prBoxState` vanishes on exactly 8 of the 16 rays. -/
theorem zeroRayCount_prBoxState :
    zeroRayCount prBoxState = 8 := by
  unfold zeroRayCount
  have hEval : ∀ p : Fin 4 × Fin 4,
      (gbitProdRay p.1 p.2).eval prBoxState = 0 ↔
        p ∈ ({(0, 1), (1, 0), (0, 3), (1, 2), (2, 1), (3, 0), (2, 2), (3, 3)} :
          Finset (Fin 4 × Fin 4)) := by
    rintro ⟨i, j⟩
    change gbitProdForm (gbitRayEff i).form (gbitRayEff j).form prBoxMat = 0 ↔ _
    rw [gbitProdForm_apply]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three, gbitRayEff_coord, prBoxMat]
  rw [Finset.filter_congr (fun p _ => hEval p), Finset.filter_mem_eq_inter, Finset.univ_inter]
  decide

/-- **Gross–Müller–Colbeck–Dahlsten Obstruction (`gbitBip_no_reversible_entangling_gate`):**
No reversible automorphism of `gbitBipBaseNormSpace` can map any product vertex state to `prBoxState`. -/
theorem gbitBip_no_reversible_entangling_gate (T : RevAuto gbitBipBaseNormSpace)
    (a b c d : Bool) :
    T.fwd.applyState (gbitBipartiteComposite.prodState (gbitVertex a b) (gbitVertex c d)) ≠
      prBoxState := by
  intro hEq
  have hcnt := congrArg zeroRayCount hEq
  rw [gbitBip_revAuto_preserves_zeroRayCount, zeroRayCount_prodVertex, zeroRayCount_prBoxState] at hcnt
  omega

/-- Any bipartite `gbit` state with `zeroRayCount s = 12` is necessarily a product vertex state. -/
theorem gbitBip_zeroRayCount_twelve_eq_prodVertex (s : State gbitBipBaseNormSpace)
    (h12 : zeroRayCount s = 12) :
    ∃ a b c d : Bool, s = gbitBipartiteComposite.prodState (gbitVertex a b) (gbitVertex c d) := by
  let nzCount (S : Finset (Fin 4 × Fin 4)) : ℕ :=
    (S.filter fun p => (gbitProdRay p.1 p.2).eval s ≠ 0).card
  let Q00 : Finset (Fin 4 × Fin 4) := {(0, 0), (0, 1), (1, 0), (1, 1)}
  let Q01 : Finset (Fin 4 × Fin 4) := {(0, 2), (0, 3), (1, 2), (1, 3)}
  let Q10 : Finset (Fin 4 × Fin 4) := {(2, 0), (2, 1), (3, 0), (3, 1)}
  let Q11 : Finset (Fin 4 × Fin 4) := {(2, 2), (2, 3), (3, 2), (3, 3)}
  have hPart : (Finset.univ : Finset (Fin 4 × Fin 4)) = Q00 ∪ Q01 ∪ Q10 ∪ Q11 := by decide
  have hQ_sum1 : ∀ Q ∈ ({Q00, Q01, Q10, Q11} : Finset (Finset (Fin 4 × Fin 4))),
      ∑ p ∈ Q, (gbitProdRay p.1 p.2).eval s = 1 := by
    intro Q hQ
    have hUnit : s.val 0 0 = 1 := s.unit_one
    rcases Finset.mem_insert.mp hQ with rfl | hQ
    · dsimp only [Q00]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      change gbitProdForm (gbitRayEff 0).form (gbitRayEff 0).form s.val +
          (gbitProdForm (gbitRayEff 0).form (gbitRayEff 1).form s.val +
          (gbitProdForm (gbitRayEff 1).form (gbitRayEff 0).form s.val +
          gbitProdForm (gbitRayEff 1).form (gbitRayEff 1).form s.val)) = 1
      simp only [gbitProdForm_apply, gbitRayEff_coord, Fin.sum_univ_three]
      linarith
    rcases Finset.mem_insert.mp hQ with rfl | hQ
    · dsimp only [Q01]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      change gbitProdForm (gbitRayEff 0).form (gbitRayEff 2).form s.val +
          (gbitProdForm (gbitRayEff 0).form (gbitRayEff 3).form s.val +
          (gbitProdForm (gbitRayEff 1).form (gbitRayEff 2).form s.val +
          gbitProdForm (gbitRayEff 1).form (gbitRayEff 3).form s.val)) = 1
      simp only [gbitProdForm_apply, gbitRayEff_coord, Fin.sum_univ_three]
      linarith
    rcases Finset.mem_insert.mp hQ with rfl | hQ
    · dsimp only [Q10]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      change gbitProdForm (gbitRayEff 2).form (gbitRayEff 0).form s.val +
          (gbitProdForm (gbitRayEff 2).form (gbitRayEff 1).form s.val +
          (gbitProdForm (gbitRayEff 3).form (gbitRayEff 0).form s.val +
          gbitProdForm (gbitRayEff 3).form (gbitRayEff 1).form s.val)) = 1
      simp only [gbitProdForm_apply, gbitRayEff_coord, Fin.sum_univ_three]
      linarith
    · rw [Finset.mem_singleton.mp hQ]
      dsimp only [Q11]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      change gbitProdForm (gbitRayEff 2).form (gbitRayEff 2).form s.val +
          (gbitProdForm (gbitRayEff 2).form (gbitRayEff 3).form s.val +
          (gbitProdForm (gbitRayEff 3).form (gbitRayEff 2).form s.val +
          gbitProdForm (gbitRayEff 3).form (gbitRayEff 3).form s.val)) = 1
      simp only [gbitProdForm_apply, gbitRayEff_coord, Fin.sum_univ_three]
      linarith
  have hQ_ge1 : ∀ Q ∈ ({Q00, Q01, Q10, Q11} : Finset (Finset (Fin 4 × Fin 4))),
      1 ≤ nzCount Q := by
    intro Q hQ
    by_contra hlt
    have h0 : nzCount Q = 0 := Nat.lt_one_iff.mp (not_le.mp hlt)
    have hAllZero : ∀ p ∈ Q, (gbitProdRay p.1 p.2).eval s = 0 := by
      intro p hp
      by_contra hnz
      have hmem : p ∈ Q.filter (fun q => (gbitProdRay q.1 q.2).eval s ≠ 0) :=
        Finset.mem_filter.mpr ⟨hp, hnz⟩
      have hpos : 0 < nzCount Q := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    have hsum0 : ∑ p ∈ Q, (gbitProdRay p.1 p.2).eval s = 0 := Finset.sum_eq_zero hAllZero
    linarith [hQ_sum1 Q hQ]
  have hTotalNZ : nzCount Finset.univ = 4 := by
    have hsum : zeroRayCount s + nzCount Finset.univ = Fintype.card (Fin 4 × Fin 4) := by
      unfold zeroRayCount nzCount
      rw [← Finset.card_union_of_disjoint]
      · rw [Finset.filter_union_filter_not_eq, Finset.card_univ]
      · exact Finset.disjoint_filter.mpr fun p _ h1 h2 => h2 h1
    rw [h12, Fintype.card_prod, Fintype.card_fin] at hsum
    omega
  have hDisj01 : Disjoint Q00 Q01 := by decide
  have hDisj01_10 : Disjoint (Q00 ∪ Q01) Q10 := by decide
  have hDisj0110_11 : Disjoint (Q00 ∪ Q01 ∪ Q10) Q11 := by decide
  have hSumNZ : nzCount Finset.univ = nzCount Q00 + nzCount Q01 + nzCount Q10 + nzCount Q11 := by
    unfold nzCount
    have hfDisj0110_11 : Disjoint
        (Q00.filter (fun p => (gbitProdRay p.1 p.2).eval s ≠ 0) ∪
          Q01.filter (fun p => (gbitProdRay p.1 p.2).eval s ≠ 0) ∪
          Q10.filter (fun p => (gbitProdRay p.1 p.2).eval s ≠ 0))
        (Q11.filter (fun p => (gbitProdRay p.1 p.2).eval s ≠ 0)) := by
      refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
      have hp1 : p ∈ Q00 ∪ Q01 ∪ Q10 := by
        rcases Finset.mem_union.mp h1 with h1a | h1b
        · rcases Finset.mem_union.mp h1a with h00 | h01
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mp h00).1)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mp h01).1)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mp h1b).1
      exact Finset.disjoint_left.mp hDisj0110_11 hp1 (Finset.mem_filter.mp h2).1
    have hfDisj01_10 : Disjoint
        (Q00.filter (fun p => (gbitProdRay p.1 p.2).eval s ≠ 0) ∪
          Q01.filter (fun p => (gbitProdRay p.1 p.2).eval s ≠ 0))
        (Q10.filter (fun p => (gbitProdRay p.1 p.2).eval s ≠ 0)) := by
      refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
      have hp1 : p ∈ Q00 ∪ Q01 := by
        rcases Finset.mem_union.mp h1 with h00 | h01
        · exact Finset.mem_union_left _ (Finset.mem_filter.mp h00).1
        · exact Finset.mem_union_right _ (Finset.mem_filter.mp h01).1
      exact Finset.disjoint_left.mp hDisj01_10 hp1 (Finset.mem_filter.mp h2).1
    have hfDisj01 : Disjoint
        (Q00.filter (fun p => (gbitProdRay p.1 p.2).eval s ≠ 0))
        (Q01.filter (fun p => (gbitProdRay p.1 p.2).eval s ≠ 0)) :=
      Finset.disjoint_left.mpr fun p h1 h2 =>
        Finset.disjoint_left.mp hDisj01 (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
    rw [hPart, Finset.filter_union, Finset.filter_union, Finset.filter_union,
      Finset.card_union_of_disjoint hfDisj0110_11,
      Finset.card_union_of_disjoint hfDisj01_10,
      Finset.card_union_of_disjoint hfDisj01]
  have hQ00_eq1 : nzCount Q00 = 1 := by
    have h0 := hQ_ge1 Q00 (by simp)
    have h1 := hQ_ge1 Q01 (by simp)
    have h2 := hQ_ge1 Q10 (by simp)
    have h3 := hQ_ge1 Q11 (by simp)
    omega
  have hQ11_eq1 : nzCount Q11 = 1 := by
    have h0 := hQ_ge1 Q00 (by simp)
    have h1 := hQ_ge1 Q01 (by simp)
    have h2 := hQ_ge1 Q10 (by simp)
    have h3 := hQ_ge1 Q11 (by simp)
    omega
  obtain ⟨p1, hp1⟩ := Finset.card_eq_one.mp hQ00_eq1
  obtain ⟨p4, hp4⟩ := Finset.card_eq_one.mp hQ11_eq1
  have hp1_mem : p1 ∈ Q00 ∧ (gbitProdRay p1.1 p1.2).eval s ≠ 0 := by
    have hm : p1 ∈ ({p1} : Finset _) := Finset.mem_singleton_self p1
    rw [← hp1] at hm
    exact Finset.mem_filter.mp hm
  have hp4_mem : p4 ∈ Q11 ∧ (gbitProdRay p4.1 p4.2).eval s ≠ 0 := by
    have hm : p4 ∈ ({p4} : Finset _) := Finset.mem_singleton_self p4
    rw [← hp4] at hm
    exact Finset.mem_filter.mp hm
  have hp1_val : (gbitProdRay p1.1 p1.2).eval s = 1 := by
    have hs := hQ_sum1 Q00 (by simp)
    rw [← Finset.add_sum_erase Q00 _ hp1_mem.1] at hs
    have hrest : ∀ q ∈ Q00.erase p1, (gbitProdRay q.1 q.2).eval s = 0 := by
      intro q hq
      by_contra hnz
      have hqm : q ∈ Q00.filter (fun r => (gbitProdRay r.1 r.2).eval s ≠ 0) :=
        Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hq).2, hnz⟩
      rw [hp1, Finset.mem_singleton] at hqm
      exact (Finset.mem_erase.mp hq).1 hqm
    rw [Finset.sum_eq_zero hrest, add_zero] at hs
    exact hs
  have hp4_val : (gbitProdRay p4.1 p4.2).eval s = 1 := by
    have hs := hQ_sum1 Q11 (by simp)
    rw [← Finset.add_sum_erase Q11 _ hp4_mem.1] at hs
    have hrest : ∀ q ∈ Q11.erase p4, (gbitProdRay q.1 q.2).eval s = 0 := by
      intro q hq
      by_contra hnz
      have hqm : q ∈ Q11.filter (fun r => (gbitProdRay r.1 r.2).eval s ≠ 0) :=
        Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hq).2, hnz⟩
      rw [hp4, Finset.mem_singleton] at hqm
      exact (Finset.mem_erase.mp hq).1 hqm
    rw [Finset.sum_eq_zero hrest, add_zero] at hs
    exact hs
  have hp1_other : ∀ q ∈ Q00, q ≠ p1 → (gbitProdRay q.1 q.2).eval s = 0 := by
    intro q hq hne
    by_contra hnz
    have hqm : q ∈ Q00.filter (fun r => (gbitProdRay r.1 r.2).eval s ≠ 0) :=
      Finset.mem_filter.mpr ⟨hq, hnz⟩
    rw [hp1, Finset.mem_singleton] at hqm
    exact hne hqm
  have hp4_other : ∀ q ∈ Q11, q ≠ p4 → (gbitProdRay q.1 q.2).eval s = 0 := by
    intro q hq hne
    by_contra hnz
    have hqm : q ∈ Q11.filter (fun r => (gbitProdRay r.1 r.2).eval s ≠ 0) :=
      Finset.mem_filter.mpr ⟨hq, hnz⟩
    rw [hp4, Finset.mem_singleton] at hqm
    exact hne hqm
  let a : Bool := decide (p1.1 = 0)
  let b : Bool := decide (p4.1 = 2)
  let c : Bool := decide (p1.2 = 0)
  let d : Bool := decide (p4.2 = 2)
  have h10 : s.val 1 0 = signOf a := by
    have hid : s.val 1 0 = (gbitProdRay 0 0).eval s + (gbitProdRay 0 1).eval s -
        (gbitProdRay 1 0).eval s - (gbitProdRay 1 1).eval s := by
      change s.val 1 0 = gbitProdForm (gbitRayEff 0).form (gbitRayEff 0).form s.val +
          gbitProdForm (gbitRayEff 0).form (gbitRayEff 1).form s.val -
          gbitProdForm (gbitRayEff 1).form (gbitRayEff 0).form s.val -
          gbitProdForm (gbitRayEff 1).form (gbitRayEff 1).form s.val
      simp only [gbitProdForm_apply, gbitRayEff_coord, Fin.sum_univ_three]; ring
    rw [hid]
    rcases Finset.mem_insert.mp hp1_mem.1 with h | h
    · dsimp [a]; rw [h] at hp1_val hp1_other ⊢
      simp [hp1_val, hp1_other (0, 1) (by decide) (by decide),
        hp1_other (1, 0) (by decide) (by decide), hp1_other (1, 1) (by decide) (by decide), signOf]
    rcases Finset.mem_insert.mp h with h | h
    · dsimp [a]; rw [h] at hp1_val hp1_other ⊢
      simp [hp1_val, hp1_other (0, 0) (by decide) (by decide),
        hp1_other (1, 0) (by decide) (by decide), hp1_other (1, 1) (by decide) (by decide), signOf]
    rcases Finset.mem_insert.mp h with h | h
    · dsimp [a]; rw [h] at hp1_val hp1_other ⊢
      simp [hp1_val, hp1_other (0, 0) (by decide) (by decide),
        hp1_other (0, 1) (by decide) (by decide), hp1_other (1, 1) (by decide) (by decide), signOf]
    · have h' := Finset.mem_singleton.mp h
      dsimp [a]; rw [h'] at hp1_val hp1_other ⊢
      simp [hp1_val, hp1_other (0, 0) (by decide) (by decide),
        hp1_other (0, 1) (by decide) (by decide), hp1_other (1, 0) (by decide) (by decide), signOf]
  have h01 : s.val 0 1 = signOf c := by
    have hid : s.val 0 1 = (gbitProdRay 0 0).eval s - (gbitProdRay 0 1).eval s +
        (gbitProdRay 1 0).eval s - (gbitProdRay 1 1).eval s := by
      change s.val 0 1 = gbitProdForm (gbitRayEff 0).form (gbitRayEff 0).form s.val -
          gbitProdForm (gbitRayEff 0).form (gbitRayEff 1).form s.val +
          gbitProdForm (gbitRayEff 1).form (gbitRayEff 0).form s.val -
          gbitProdForm (gbitRayEff 1).form (gbitRayEff 1).form s.val
      simp only [gbitProdForm_apply, gbitRayEff_coord, Fin.sum_univ_three]; ring
    rw [hid]
    rcases Finset.mem_insert.mp hp1_mem.1 with h | h
    · dsimp [c]; rw [h] at hp1_val hp1_other ⊢
      simp [hp1_val, hp1_other (0, 1) (by decide) (by decide),
        hp1_other (1, 0) (by decide) (by decide), hp1_other (1, 1) (by decide) (by decide), signOf]
    rcases Finset.mem_insert.mp h with h | h
    · dsimp [c]; rw [h] at hp1_val hp1_other ⊢
      simp [hp1_val, hp1_other (0, 0) (by decide) (by decide),
        hp1_other (1, 0) (by decide) (by decide), hp1_other (1, 1) (by decide) (by decide), signOf]
    rcases Finset.mem_insert.mp h with h | h
    · dsimp [c]; rw [h] at hp1_val hp1_other ⊢
      simp [hp1_val, hp1_other (0, 0) (by decide) (by decide),
        hp1_other (0, 1) (by decide) (by decide), hp1_other (1, 1) (by decide) (by decide), signOf]
    · have h' := Finset.mem_singleton.mp h
      dsimp [c]; rw [h'] at hp1_val hp1_other ⊢
      simp [hp1_val, hp1_other (0, 0) (by decide) (by decide),
        hp1_other (0, 1) (by decide) (by decide), hp1_other (1, 0) (by decide) (by decide), signOf]
  have h20 : s.val 2 0 = signOf b := by
    have hid : s.val 2 0 = (gbitProdRay 2 2).eval s + (gbitProdRay 2 3).eval s -
        (gbitProdRay 3 2).eval s - (gbitProdRay 3 3).eval s := by
      change s.val 2 0 = gbitProdForm (gbitRayEff 2).form (gbitRayEff 2).form s.val +
          gbitProdForm (gbitRayEff 2).form (gbitRayEff 3).form s.val -
          gbitProdForm (gbitRayEff 3).form (gbitRayEff 2).form s.val -
          gbitProdForm (gbitRayEff 3).form (gbitRayEff 3).form s.val
      simp only [gbitProdForm_apply, gbitRayEff_coord, Fin.sum_univ_three]; ring
    rw [hid]
    rcases Finset.mem_insert.mp hp4_mem.1 with h | h
    · dsimp [b]; rw [h] at hp4_val hp4_other ⊢
      simp [hp4_val, hp4_other (2, 3) (by decide) (by decide),
        hp4_other (3, 2) (by decide) (by decide), hp4_other (3, 3) (by decide) (by decide), signOf]
    rcases Finset.mem_insert.mp h with h | h
    · dsimp [b]; rw [h] at hp4_val hp4_other ⊢
      simp [hp4_val, hp4_other (2, 2) (by decide) (by decide),
        hp4_other (3, 2) (by decide) (by decide), hp4_other (3, 3) (by decide) (by decide), signOf]
    rcases Finset.mem_insert.mp h with h | h
    · dsimp [b]; rw [h] at hp4_val hp4_other ⊢
      simp [hp4_val, hp4_other (2, 2) (by decide) (by decide),
        hp4_other (2, 3) (by decide) (by decide), hp4_other (3, 3) (by decide) (by decide), signOf]
    · have h' := Finset.mem_singleton.mp h
      dsimp [b]; rw [h'] at hp4_val hp4_other ⊢
      simp [hp4_val, hp4_other (2, 2) (by decide) (by decide),
        hp4_other (2, 3) (by decide) (by decide), hp4_other (3, 2) (by decide) (by decide), signOf]
  have h02 : s.val 0 2 = signOf d := by
    have hid : s.val 0 2 = (gbitProdRay 2 2).eval s - (gbitProdRay 2 3).eval s +
        (gbitProdRay 3 2).eval s - (gbitProdRay 3 3).eval s := by
      change s.val 0 2 = gbitProdForm (gbitRayEff 2).form (gbitRayEff 2).form s.val -
          gbitProdForm (gbitRayEff 2).form (gbitRayEff 3).form s.val +
          gbitProdForm (gbitRayEff 3).form (gbitRayEff 2).form s.val -
          gbitProdForm (gbitRayEff 3).form (gbitRayEff 3).form s.val
      simp only [gbitProdForm_apply, gbitRayEff_coord, Fin.sum_univ_three]; ring
    rw [hid]
    rcases Finset.mem_insert.mp hp4_mem.1 with h | h
    · dsimp [d]; rw [h] at hp4_val hp4_other ⊢
      simp [hp4_val, hp4_other (2, 3) (by decide) (by decide),
        hp4_other (3, 2) (by decide) (by decide), hp4_other (3, 3) (by decide) (by decide), signOf]
    rcases Finset.mem_insert.mp h with h | h
    · dsimp [d]; rw [h] at hp4_val hp4_other ⊢
      simp [hp4_val, hp4_other (2, 2) (by decide) (by decide),
        hp4_other (3, 2) (by decide) (by decide), hp4_other (3, 3) (by decide) (by decide), signOf]
    rcases Finset.mem_insert.mp h with h | h
    · dsimp [d]; rw [h] at hp4_val hp4_other ⊢
      simp [hp4_val, hp4_other (2, 2) (by decide) (by decide),
        hp4_other (2, 3) (by decide) (by decide), hp4_other (3, 3) (by decide) (by decide), signOf]
    · have h' := Finset.mem_singleton.mp h
      dsimp [d]; rw [h'] at hp4_val hp4_other ⊢
      simp [hp4_val, hp4_other (2, 2) (by decide) (by decide),
        hp4_other (2, 3) (by decide) (by decide), hp4_other (3, 2) (by decide) (by decide), signOf]
  have h00 : s.val 0 0 = 1 := s.unit_one
  have h11 : s.val 1 1 = signOf a * signOf c := by
    simpa using gbit_bip_entry_eq_prod_of_extreme_marginals s.val s.pos h00 false false a c h10 h01
  have h12 : s.val 1 2 = signOf a * signOf d := by
    simpa using gbit_bip_entry_eq_prod_of_extreme_marginals s.val s.pos h00 false true a d h10 h02
  have h21 : s.val 2 1 = signOf b * signOf c := by
    simpa using gbit_bip_entry_eq_prod_of_extreme_marginals s.val s.pos h00 true false b c h20 h01
  have h22 : s.val 2 2 = signOf b * signOf d := by
    simpa using gbit_bip_entry_eq_prod_of_extreme_marginals s.val s.pos h00 true true b d h20 h02
  refine ⟨a, b, c, d, State.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gbitBipartiteComposite, gbitVertex, h00, h10, h20, h01, h02, h11, h12, h21, h22]

/-- Every reversible automorphism on `gbitBipBaseNormSpace` maps product vertices to product vertices. -/
theorem gbitBip_revAuto_maps_prodVertex_to_prodVertex (T : RevAuto gbitBipBaseNormSpace)
    (a b c d : Bool) :
    ∃ a' b' c' d' : Bool,
      T.fwd.applyState (gbitBipartiteComposite.prodState (gbitVertex a b) (gbitVertex c d)) =
        gbitBipartiteComposite.prodState (gbitVertex a' b') (gbitVertex c' d') := by
  refine gbitBip_zeroRayCount_twelve_eq_prodVertex _ ?_
  rw [gbitBip_revAuto_preserves_zeroRayCount, zeroRayCount_prodVertex]

/-- Every single-`gbit` state is a convex combination of the four square vertices `gbitVertex a b`. -/
theorem gbitState_eq_convex_vertices (s : State gbitBaseNormSpace) :
    ∃ w : Bool × Bool → ℝ, (∀ p, 0 ≤ w p) ∧ (∑ p : Bool × Bool, w p = 1) ∧
      s.val = ∑ p : Bool × Bool, w p • (gbitVertex p.1 p.2).val := by
  let x := s.val 1
  let y := s.val 2
  have hu : s.val 0 = 1 := s.unit_one
  have hx : |x| ≤ 1 := by simpa [x, hu] using s.pos.1
  have hy : |y| ≤ 1 := by simpa [y, hu] using s.pos.2
  let w : Bool × Bool → ℝ := fun p => ((1 + signOf p.1 * x) / 2) * ((1 + signOf p.2 * y) / 2)
  refine ⟨w, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩
    have ha : 0 ≤ (1 + signOf a * x) / 2 := by
      cases a <;> simp [signOf] <;> linarith [abs_le.mp hx]
    have hb : 0 ≤ (1 + signOf b * y) / 2 := by
      cases b <;> simp [signOf] <;> linarith [abs_le.mp hy]
    exact mul_nonneg ha hb
  · rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [w, signOf, ↓reduceIte, Bool.false_eq_true]
    ring
  · ext i
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_bool]
    fin_cases i
    · change s.val 0 = _
      rw [hu]; simp [w, gbitVertex, signOf]; ring
    · change x = _; simp [w, gbitVertex, signOf]; ring
    · change y = _; simp [w, gbitVertex, signOf]; ring

/-- Every reversible automorphism on `gbitBipBaseNormSpace` preserves `IsSeparableState`. -/
theorem gbitBip_revAuto_preserves_separable (T : RevAuto gbitBipBaseNormSpace)
    {s : State gbitBipBaseNormSpace} (hs : IsSeparableState gbitBipartiteComposite s) :
    IsSeparableState gbitBipartiteComposite (T.fwd.applyState s) := by
  rcases hs with ⟨n, w, s₁, s₂, hw, hsum, hsEq⟩
  have hVert : ∀ k : Fin n, ∃ (w₁ w₂ : Bool × Bool → ℝ),
      (∀ p, 0 ≤ w₁ p) ∧ (∑ p, w₁ p = 1) ∧
      (∀ q, 0 ≤ w₂ q) ∧ (∑ q, w₂ q = 1) ∧
      (gbitBipartiteComposite.prodState (s₁ k) (s₂ k)).val =
        ∑ p : Bool × Bool, ∑ q : Bool × Bool, (w₁ p * w₂ q) •
          (gbitBipartiteComposite.prodState (gbitVertex p.1 p.2) (gbitVertex q.1 q.2)).val := by
    intro k
    obtain ⟨w₁, hw₁, hs₁, hEq₁⟩ := gbitState_eq_convex_vertices (s₁ k)
    obtain ⟨w₂, hw₂, hs₂, hEq₂⟩ := gbitState_eq_convex_vertices (s₂ k)
    refine ⟨w₁, w₂, hw₁, hs₁, hw₂, hs₂, ?_⟩
    ext i j
    change (s₁ k).val i * (s₂ k).val j = _
    rw [hEq₁, hEq₂]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    change w₁ p * (gbitVertex p.1 p.2).val i * (w₂ q * (gbitVertex q.1 q.2).val j) =
      (w₁ p * w₂ q) * ((gbitVertex p.1 p.2).val i * (gbitVertex q.1 q.2).val j)
    ring
  choose w₁ w₂ hw₁ hs₁ hw₂ hs₂ hProdEq using hVert
  have hMapVert : ∀ p q : Bool × Bool, ∃ r₁ r₂ : State gbitBaseNormSpace,
      T.fwd.map (gbitBipartiteComposite.prodState (gbitVertex p.1 p.2) (gbitVertex q.1 q.2)).val =
        (gbitBipartiteComposite.prodState r₁ r₂).val := by
    intro p q
    obtain ⟨a', b', c', d', hEq⟩ :=
      gbitBip_revAuto_maps_prodVertex_to_prodVertex T p.1 p.2 q.1 q.2
    exact ⟨gbitVertex a' b', gbitVertex c' d', congrArg State.val hEq⟩
  choose r₁ r₂ hrEq using hMapVert
  let e : (Fin n × (Bool × Bool) × (Bool × Bool)) ≃
      Fin (Fintype.card (Fin n × (Bool × Bool) × (Bool × Bool))) :=
    Fintype.equivFin _
  refine ⟨Fintype.card (Fin n × (Bool × Bool) × (Bool × Bool)),
    fun idx => let t := e.symm idx; w t.1 * (w₁ t.1 t.2.1 * w₂ t.1 t.2.2),
    fun idx => let t := e.symm idx; r₁ t.2.1 t.2.2,
    fun idx => let t := e.symm idx; r₂ t.2.1 t.2.2,
    fun idx => mul_nonneg (hw _) (mul_nonneg (hw₁ _ _) (hw₂ _ _)), ?_, ?_⟩
  · rw [Equiv.sum_comp e.symm (fun t : Fin n × (Bool × Bool) × (Bool × Bool) =>
      w t.1 * (w₁ t.1 t.2.1 * w₂ t.1 t.2.2))]
    rw [Fintype.sum_prod_type]
    have hInner : ∀ k : Fin n,
        ∑ pq : (Bool × Bool) × (Bool × Bool), w k * (w₁ k pq.1 * w₂ k pq.2) = w k := by
      intro k
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
      have hpq : ∑ p : Bool × Bool, ∑ q : Bool × Bool, w₁ k p * w₂ k q = 1 := by
        simp_rw [← Finset.mul_sum, hs₂ k, mul_one, hs₁ k]
      rw [hpq, mul_one]
    simp_rw [hInner]
    exact hsum
  · change T.fwd.map s.val = _
    rw [hsEq, map_sum]
    simp_rw [map_smul]
    simp_rw [hProdEq]
    simp_rw [map_sum, map_smul]
    have hSwap : ∑ k : Fin n, w k • ∑ p : Bool × Bool, ∑ q : Bool × Bool,
        (w₁ k p * w₂ k q) • T.fwd.map (gbitBipartiteComposite.prodState (gbitVertex p.1 p.2)
          (gbitVertex q.1 q.2)).val =
        ∑ t : Fin n × (Bool × Bool) × (Bool × Bool),
          (w t.1 * (w₁ t.1 t.2.1 * w₂ t.1 t.2.2)) •
            (gbitBipartiteComposite.prodState (r₁ t.2.1 t.2.2) (r₂ t.2.1 t.2.2)).val := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.smul_sum]
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [smul_smul]
      exact congrArg ((w k * (w₁ k p * w₂ k q)) • ·) (hrEq p q)
    rw [hSwap]
    exact (Equiv.sum_comp e.symm (fun t : Fin n × (Bool × Bool) × (Bool × Bool) =>
      (w t.1 * (w₁ t.1 t.2.1 * w₂ t.1 t.2.2)) •
        (gbitBipartiteComposite.prodState (r₁ t.2.1 t.2.2) (r₂ t.2.1 t.2.2)).val)).symm

/-- **Boxworld Reversible Dynamics Cannot Generate CHSH Nonlocality (`gbitBip_no_product_to_nonlocal_chsh`):**
For every reversible automorphism `T : RevAuto gbitBipBaseNormSpace`, every product state
`prodState s₁ s₂` remains operationally separable under `T`, and hence obeys `|CHSH| ≤ 2` across
all local binary effects `(a₀, a₁, b₀, b₁)`. -/
theorem gbitBip_no_product_to_nonlocal_chsh (T : RevAuto gbitBipBaseNormSpace)
    (s₁ s₂ : State gbitBaseNormSpace)
    (a₀ a₁ b₀ b₁ : Effect gbitBaseNormSpace) :
    |gbitBipartiteComposite.chshValue a₀ a₁ b₀ b₁
        (T.fwd.applyState (gbitBipartiteComposite.prodState s₁ s₂))| ≤ 2 := by
  have hProdSep : IsSeparableState gbitBipartiteComposite
      (gbitBipartiteComposite.prodState s₁ s₂) :=
    ⟨1, fun _ => 1, fun _ => s₁, fun _ => s₂, fun _ => zero_le_one, by simp, by simp⟩
  exact chsh_le_two_of_separable gbitBipartiteComposite
    (T.fwd.applyState (gbitBipartiteComposite.prodState s₁ s₂))
    (gbitBip_revAuto_preserves_separable T hProdSep) a₀ a₁ b₀ b₁

end BoxworldTrivialDynamics

/-! ## Section 5: Quantum Contrast (`quantum_has_reversible_entangling_gate`) -/

section QuantumContrast

/-- Operational channel on `quantumBaseNormSpace n` induced by a matrix `U` with `Uᴴ * U = 1`. -/
noncomputable def unitaryOperationalChannel {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : Uᴴ * U = 1) :
    OperationalChannel (quantumBaseNormSpace n) (quantumBaseNormSpace n) where
  map :=
    { toFun := fun X => ⟨U * X.1 * Uᴴ, (herm_isHermitian X).conj_right U⟩
      map_add' := fun X Y => Subtype.ext (by
        change U * (X.1 + Y.1) * Uᴴ = U * X.1 * Uᴴ + U * Y.1 * Uᴴ
        rw [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun r X => Subtype.ext (by
        change U * (r • X).1 * Uᴴ =
          (r • (⟨U * X.1 * Uᴴ, (herm_isHermitian X).conj_right U⟩ : HermMat n)).1
        rw [herm_smul_val, herm_smul_val, Matrix.mul_smul, Matrix.smul_mul]) }
  maps_cone hX := hX.conj_right U
  preserves_trace X := by
    change (U * X.1 * Uᴴ).trace.re = X.1.trace.re
    have htr : (U * X.1 * Uᴴ).trace = X.1.trace := by
      calc
        (U * X.1 * Uᴴ).trace = (U * (X.1 * Uᴴ)).trace := by rw [Matrix.mul_assoc]
        _ = (X.1 * Uᴴ * U).trace := Matrix.trace_mul_comm _ _
        _ = (X.1 * (Uᴴ * U)).trace := by rw [Matrix.mul_assoc]
        _ = (X.1 * 1).trace := by rw [hU]
        _ = X.1.trace := by rw [Matrix.mul_one]
    rw [htr]

/-- Every unitary matrix `U` (`IsUnitary U`) defines a `RevAuto (quantumBaseNormSpace n)`. -/
noncomputable def unitaryRevAuto {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : IsUnitary U) : RevAuto (quantumBaseNormSpace n) where
  fwd := unitaryOperationalChannel U hU.1
  inv := unitaryOperationalChannel Uᴴ (by simpa [Matrix.conjTranspose_conjTranspose] using hU.2)
  left_inv X := by
    apply Subtype.ext
    dsimp only [unitaryOperationalChannel, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Matrix.conjTranspose_conjTranspose]
    calc
      Uᴴ * (U * X.1 * Uᴴ) * U = (Uᴴ * U) * X.1 * (Uᴴ * U) := by
        simp only [Matrix.mul_assoc]
      _ = 1 * X.1 * 1 := by rw [hU.1]
      _ = X.1 := by rw [Matrix.one_mul, Matrix.mul_one]
  right_inv X := by
    apply Subtype.ext
    dsimp only [unitaryOperationalChannel, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Matrix.conjTranspose_conjTranspose]
    calc
      U * (Uᴴ * X.1 * U) * Uᴴ = (U * Uᴴ) * X.1 * (U * Uᴴ) := by
        simp only [Matrix.mul_assoc]
      _ = 1 * X.1 * 1 := by rw [hU.2]
      _ = X.1 := by rw [Matrix.one_mul, Matrix.mul_one]

/-- Single-qubit Hadamard unitary `(1/√2) • !![1, 1; 1, -1]`. -/
noncomputable def hadamardMat : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • !![1, 1; 1, -1]

theorem hadamardMat_isHermitian : IsHermitian hadamardMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hadamardMat, Matrix.conjTranspose_apply]

theorem hadamardMat_sq : hadamardMat * hadamardMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardMat, Matrix.mul_apply, Fin.sum_univ_two, UmegakiDPI.inv_sqrt_two_inv_C] <;>
    norm_num

theorem hadamardMat_isUnitary : IsUnitary hadamardMat :=
  ⟨by rw [hadamardMat_isHermitian.eq, hadamardMat_sq],
   by rw [hadamardMat_isHermitian.eq, hadamardMat_sq]⟩

/-- Two-qubit Bell-state preparation unitary `(I ⊗ H) * CZ` on `Fin 2 × Fin 2`. -/
noncomputable def bellPrepUnitary : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ hadamardMat) * czUnitary

theorem bellPrepUnitary_isUnitary : IsUnitary bellPrepUnitary := by
  have hIH : IsUnitary ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ hadamardMat) := by
    constructor
    · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, hadamardMat_isUnitary.1,
        Matrix.one_kronecker_one]
    · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, hadamardMat_isUnitary.2,
        Matrix.one_kronecker_one]
  constructor
  · rw [bellPrepUnitary, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((1 ⊗ₖ hadamardMat)ᴴ) (1 ⊗ₖ hadamardMat) czUnitary,
      hIH.1, Matrix.one_mul, czUnitary_isUnitary.1]
  · rw [bellPrepUnitary, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc czUnitary czUnitaryᴴ _,
      czUnitary_isUnitary.2, Matrix.one_mul, hIH.2]

theorem bellPrepUnitary_maps_plusPlus_to_bellPhiPlus :
    (unitaryRevAuto bellPrepUnitary bellPrepUnitary_isUnitary).fwd.applyState
      ((quantumBipartiteComposite (Fin 2) (Fin 2)).prodState
        (densityToState ketPlusState) (densityToState ketPlusState)) =
      densityToState bellPhiPlus := by
  apply State.ext
  apply Subtype.ext
  change bellPrepUnitary * (ketPlusState.mat ⊗ₖ ketPlusState.mat) * bellPrepUnitaryᴴ =
    bellPhiPlus.mat
  have hs2_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, UmegakiDPI.inv_sqrt_two_inv_C]
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    simp [bellPrepUnitary, czUnitary, pointerControlledUnitary, czFamily, bellPauliZ,
      hadamardMat, ketPlusState_mat_entry, bellPhiPlus, bellPhiPlusMat,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    ring_nf <;>
    (try rw [hs2_sq]) <;>
    norm_num

/-- **Quantum Reversible Entangling Gate (`quantum_has_reversible_entangling_gate`):**
In finite-dimensional quantum theory (`quantumBaseNormSpace (Fin 2 × Fin 2)`), there exists an
explicit unitary reversible automorphism `T` mapping a product state `|+⟩⟨+| ⊗ |+⟩⟨+|` to the
maximally entangled Bell state `bellPhiPlus`, achieving `CHSH = 2 * √2 > 2`. -/
theorem quantum_has_reversible_entangling_gate :
    ∃ (T : RevAuto (quantumBaseNormSpace (Fin 2 × Fin 2)))
      (s₁ s₂ : State (quantumBaseNormSpace (Fin 2)))
      (a₀ a₁ b₀ b₁ : Effect (quantumBaseNormSpace (Fin 2))),
      T.fwd.applyState ((quantumBipartiteComposite (Fin 2) (Fin 2)).prodState s₁ s₂) =
        densityToState bellPhiPlus ∧
      (quantumBipartiteComposite (Fin 2) (Fin 2)).chshValue a₀ a₁ b₀ b₁
        (T.fwd.applyState ((quantumBipartiteComposite (Fin 2) (Fin 2)).prodState s₁ s₂)) =
        2 * Real.sqrt 2 ∧
      2 < (quantumBipartiteComposite (Fin 2) (Fin 2)).chshValue a₀ a₁ b₀ b₁
        (T.fwd.applyState ((quantumBipartiteComposite (Fin 2) (Fin 2)).prodState s₁ s₂)) := by
  refine ⟨unitaryRevAuto bellPrepUnitary bellPrepUnitary_isUnitary,
    densityToState ketPlusState, densityToState ketPlusState,
    involutionEffect chshA₀ chshA₀_involution,
    involutionEffect chshA₁ chshA₁_involution,
    involutionEffect chshB₀ chshB₀_involution,
    involutionEffect chshB₁ chshB₁_involution,
    bellPrepUnitary_maps_plusPlus_to_bellPhiPlus, ?_, ?_⟩
  · rw [bellPrepUnitary_maps_plusPlus_to_bellPhiPlus, chshValue_involutionEffect]
    exact bell_chsh_eq_two_sqrt_two.1
  · rw [bellPrepUnitary_maps_plusPlus_to_bellPhiPlus, chshValue_involutionEffect]
    exact bell_chsh_eq_two_sqrt_two.2

/-- **Boxworld vs. Quantum Dynamical Contrast (`boxworld_vs_quantum_dynamical_contrast`):**
Packages the three-way separation:
1. Single-`gbit` reversible symmetries form the discrete 8-element group $D_4$ (no continuous
   connected component of reversible gates).
2. Bipartite `gbit` reversible symmetries preserve separability and `|CHSH| ≤ 2` on all product
   states (and can never produce `prBoxState` from any product vertex).
3. Quantum `Fin 2 × Fin 2` admits an explicit unitary reversible automorphism mapping a product
   state to `bellPhiPlus` with `CHSH = 2 * √2 > 2`. -/
theorem boxworld_vs_quantum_dynamical_contrast :
    (∀ T : RevAuto gbitBaseNormSpace,
      ∃ swap s₁ s₂ : Bool, ∀ v : GbitVec, T.fwd.map v = d4LinearMap swap s₁ s₂ v) ∧
    (∀ (T : RevAuto gbitBipBaseNormSpace) (s₁ s₂ : State gbitBaseNormSpace)
      (a₀ a₁ b₀ b₁ : Effect gbitBaseNormSpace),
      |gbitBipartiteComposite.chshValue a₀ a₁ b₀ b₁
        (T.fwd.applyState (gbitBipartiteComposite.prodState s₁ s₂))| ≤ 2) ∧
    (∃ (T : RevAuto (quantumBaseNormSpace (Fin 2 × Fin 2)))
      (s₁ s₂ : State (quantumBaseNormSpace (Fin 2)))
      (a₀ a₁ b₀ b₁ : Effect (quantumBaseNormSpace (Fin 2))),
      2 < (quantumBipartiteComposite (Fin 2) (Fin 2)).chshValue a₀ a₁ b₀ b₁
        (T.fwd.applyState ((quantumBipartiteComposite (Fin 2) (Fin 2)).prodState s₁ s₂))) := by
  refine ⟨gbit_revAuto_is_d4, gbitBip_no_product_to_nonlocal_chsh, ?_⟩
  obtain ⟨T, s₁, s₂, a₀, a₁, b₀, b₁, _, _, hgt⟩ := quantum_has_reversible_entangling_gate
  exact ⟨T, s₁, s₂, a₀, a₁, b₀, b₁, hgt⟩

end QuantumContrast

end QuantumUniqueness
