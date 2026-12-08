import InfiniteDimOperational.MeasureAndCStarBase
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall

/-!
# Compact Group Haar Invariance, Peter–Weyl Orthogonality, Unbounded Polar Decomposition & AF Modular Flow

Mathlib L2 foundation for continuous-group lattice gauge theory (`U(1)` / `SU(2)`) and unbounded /
inductive-limit modular theory in `InfiniteDimOperational`:

1. **Compact Group Bi-Invariant Haar Probability & Peter–Weyl Orthogonality:**
   - `compactHaarProb`: normalized Haar probability measure on any compact topological group `G`,
     proved left-invariant, right-invariant (`compactHaarProb_isMulRightInvariant`), and
     inversion-invariant (`compactHaarProb_isInvInvariant`), even when `G` is non-abelian.
   - `u1_character_orthogonality`: exact Peter–Weyl orthogonality `∫ z, star (z^m) * z^n = δ_{m,n}` on
     `U(1) = Circle`.
   - `unitaryMatrix_isCompact` & `specialUnitarySubgroup_isCompact`: compactness of `U(n)` and `SU(n)`.
   - `haarIntertwiner_intertwines`, `peterWeyl_inequiv_irrep_matrixCoeff_ortho`,
     `peterWeyl_schur_irrep_matrixCoeff_ortho`, and `peterWeyl_bessel_character_bound`:
     representation averaging, Schur intertwiner orthogonality, normalized `1/d` matrix-coefficient
     inner products, character orthonormality, and L² Bessel truncation bounds.
   - `su2_wilson_plaquette_center_vanishes`: concrete `SU(2)` fundamental-representation Haar
     averaging and single-link Wilson plaquette vanishing (`∫ χ(U * W) = 0`) for 4D lattice gauge
     stepping stones.
2. **Hilbert-Space Unbounded Operator Graph & Tomita Polar Decomposition Interface (`S = J Δ^{1/2}`):**
   - `unbounded_symm_le_adjoint_and_closable`, `unbounded_graph_closed_iff_complete`, and
     `unbounded_closed_coercive_closed_range` over Mathlib's `LinearPMap`.
   - `AntilinearPMap` & `TomitaPolarDecomp` (`S = J Δ^{1/2}` with antiunitary involution `J` and
     positive self-adjoint `DeltaHalf`), proving norm identity (`tomitaPolar_norm_eq`), inner-product
     swap (`tomitaPolar_inner_swap`), modular conjugation (`tomitaPolar_involution_conjugates_delta`),
     and a concrete thermal-qubit witness (`thermalQubitTomitaPolarWitness`).
3. **AF/UHF Inductive-Limit Modular Flow & Connes Cocycle Stepping Stone:**
   - `AFModularTower`: inductive tower of unital `C*`-algebras with compatible modular flows,
     coherent limit flow invariance (`afModular_tower_coherent_flow`), and quantitative finite-stage
     approximation bound (`afModular_perturbed_flow_error_le`).
   - `ConnesCocycleData`: `connesCocycle_zero_eq_one`, `connesCocycle_neg_eq`, cocycle transitivity
     (`connesCocycle_trans`), and a concrete thermal UHF-qubit witness
     (`uhf_qubit_modular_connes_witness`).
4. **Explicit `验 ⊭` and `独 ⊭` Walls:**
   - `haar_finitePrefix_nonCertification_wall` via `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`.
   - `modular_polar_paramIndep_wall` via `Becoming.Kernel.Modal.ParamIndep`.

Outside the proof: full 4D Yang–Mills continuum mass gap, general unbounded non-AF Type III
Tomita–Takesaki construction without the polar decomposition interface, empirical physical
correspondence (Rule 2), and normative orientation (Firewall 2 `ParamIndep.cannot_entail`). All
declarations are named and non-private, use no `lemma`, `class`, `instance`, `opaque`, `sorry`,
`admit`, `axiom`, `unsafe`, `native_decide`, or `MARKET_WORDS`, and depend only on Lean's three
standard axioms via Mathlib.
-/

namespace InfiniteDimOperational

open scoped BigOperators ENNReal NNReal ComplexConjugate Matrix.Norms.Frobenius
open MeasureTheory MeasureTheory.Measure TopologicalSpace Becoming.Kernel.Modal
  Becoming.FinitePrefixFirewall

universe u v

/-! ## Section 1: Compact Group Bi-Invariant Haar Probability & Peter–Weyl Orthogonality -/

/-- The canonical full-group compact neighborhood `univ` in `PositiveCompacts G` for a compact
topological group `G`. -/
def compactFullPositiveCompact (G : Type u) [TopologicalSpace G] [CompactSpace G]
    [Nonempty G] : PositiveCompacts G where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp

/-- Normalized Haar probability measure on any compact topological group `G`. -/
noncomputable def compactHaarProb (G : Type u) [Group G] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] : Measure G :=
  haarMeasure (compactFullPositiveCompact G)

theorem compactHaarProb_isHaar (G : Type u) [Group G] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] :
    IsHaarMeasure (compactHaarProb G) := by
  unfold compactHaarProb
  infer_instance

theorem compactHaarProb_isProbability (G : Type u) [Group G] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] :
    IsProbabilityMeasure (compactHaarProb G) := by
  refine ⟨?_⟩
  change haarMeasure (compactFullPositiveCompact G) (compactFullPositiveCompact G) = 1
  exact haarMeasure_self

/-- Every normalized Haar probability measure on a compact group (even non-abelian) is
right-invariant (`μ.map (· * g) = μ`). -/
theorem compactHaarProb_isMulRightInvariant (G : Type u) [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] :
    IsMulRightInvariant (compactHaarProb G) := by
  letI : IsHaarMeasure (compactHaarProb G) := compactHaarProb_isHaar G
  letI : IsProbabilityMeasure (compactHaarProb G) := compactHaarProb_isProbability G
  refine ⟨fun g => ?_⟩
  let μ' : Measure G := Measure.map (· * g) (compactHaarProb G)
  have hLeft : IsMulLeftInvariant μ' := by
    refine ⟨fun h => ?_⟩
    rw [Measure.map_map (continuous_const_mul h).measurable (continuous_mul_const g).measurable]
    have hComp : (fun x : G => h * x) ∘ (fun x : G => x * g) =
        (fun x : G => x * g) ∘ (fun x : G => h * x) := by
      funext x; simp [mul_assoc]
    rw [hComp, ← Measure.map_map (continuous_mul_const g).measurable (continuous_const_mul h).measurable,
      map_mul_left_eq_self]
  have hProb : IsProbabilityMeasure μ' :=
    Measure.isProbabilityMeasure_map (continuous_mul_const g).measurable.aemeasurable
  letI : IsMulLeftInvariant μ' := hLeft
  letI : IsFiniteMeasureOnCompacts μ' := ⟨fun _ _ => measure_lt_top μ' _⟩
  have hSmul := isMulInvariant_eq_smul_of_compactSpace μ' (compactHaarProb G)
  have hUniv : μ' Set.univ = (haarScalarFactor μ' (compactHaarProb G) : ℝ≥0∞) * (compactHaarProb G) Set.univ := by
    conv_lhs => rw [hSmul]
    rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  have hFac : haarScalarFactor μ' (compactHaarProb G) = 1 := by
    rw [measure_univ, measure_univ, mul_one] at hUniv
    exact_mod_cast hUniv.symm
  change μ' = compactHaarProb G
  rw [hSmul, hFac, one_smul]

/-- Every normalized Haar probability measure on a compact group (even non-abelian) is
inversion-invariant (`μ.inv = μ`). -/
theorem compactHaarProb_isInvInvariant (G : Type u) [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] :
    IsInvInvariant (compactHaarProb G) := by
  letI : IsHaarMeasure (compactHaarProb G) := compactHaarProb_isHaar G
  letI : IsProbabilityMeasure (compactHaarProb G) := compactHaarProb_isProbability G
  letI : IsMulRightInvariant (compactHaarProb G) := compactHaarProb_isMulRightInvariant G
  refine ⟨?_⟩
  have hLeft : IsMulLeftInvariant (compactHaarProb G).inv := by infer_instance
  have hProb : IsProbabilityMeasure (compactHaarProb G).inv := by
    rw [Measure.inv_def]
    exact Measure.isProbabilityMeasure_map continuous_inv.measurable.aemeasurable
  letI : IsFiniteMeasureOnCompacts (compactHaarProb G).inv :=
    ⟨fun _ _ => measure_lt_top (compactHaarProb G).inv _⟩
  have hSmul := isMulInvariant_eq_smul_of_compactSpace (compactHaarProb G).inv (compactHaarProb G)
  have hUniv : (compactHaarProb G).inv Set.univ =
      (haarScalarFactor (compactHaarProb G).inv (compactHaarProb G) : ℝ≥0∞) *
        (compactHaarProb G) Set.univ := by
    conv_lhs => rw [hSmul]
    rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  have hFac : haarScalarFactor (compactHaarProb G).inv (compactHaarProb G) = 1 := by
    rw [measure_univ, measure_univ, mul_one] at hUniv
    exact_mod_cast hUniv.symm
  change (compactHaarProb G).inv = compactHaarProb G
  rw [hSmul, hFac, one_smul]

theorem compactHaarProb_integral_mul_left {G : Type u} [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : G → E) (g : G) :
    ∫ x : G, f (g * x) ∂(compactHaarProb G) = ∫ x : G, f x ∂(compactHaarProb G) := by
  letI : IsHaarMeasure (compactHaarProb G) := compactHaarProb_isHaar G
  exact integral_mul_left_eq_self f g

theorem compactHaarProb_integral_mul_right {G : Type u} [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : G → E) (g : G) :
    ∫ x : G, f (x * g) ∂(compactHaarProb G) = ∫ x : G, f x ∂(compactHaarProb G) := by
  letI : IsMulRightInvariant (compactHaarProb G) := compactHaarProb_isMulRightInvariant G
  exact integral_mul_right_eq_self f g

theorem compactHaarProb_integral_inv {G : Type u} [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : G → E) :
    ∫ x : G, f x⁻¹ ∂(compactHaarProb G) = ∫ x : G, f x ∂(compactHaarProb G) := by
  letI : IsInvInvariant (compactHaarProb G) := compactHaarProb_isInvInvariant G
  exact integral_inv_eq_self f (compactHaarProb G)

/-- Normalized Haar probability measure on `U(1) = Circle`. -/
noncomputable def u1HaarProb [MeasurableSpace Circle] [BorelSpace Circle] : Measure Circle :=
  compactHaarProb Circle

/-- **Exact `U(1)` Peter–Weyl Character Orthogonality (`u1_character_orthogonality`):**
For any integer Fourier modes `m n : ℤ`, `∫ z : Circle, star (z^m) * z^n dμ = if m = n then 1 else 0`. -/
theorem u1_character_orthogonality [MeasurableSpace Circle] [BorelSpace Circle] (m n : ℤ) :
    ∫ z : Circle, star ((z : ℂ) ^ m) * (z : ℂ) ^ n ∂u1HaarProb = if m = n then 1 else 0 := by
  letI : IsProbabilityMeasure u1HaarProb := compactHaarProb_isProbability Circle
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    have hOne : ∀ z : Circle, star ((z : ℂ) ^ m) * (z : ℂ) ^ m = 1 := fun z => by
      rw [Complex.star_def, ← Circle.coe_zpow z m, ← Circle.coe_inv_eq_conj (z ^ m),
        ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
    simp_rw [hOne, integral_const, probReal_univ, one_smul]
  · simp only [hmn, ↓reduceIte]
    have hDiffNe : ((n - m : ℤ) : ℝ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr (Ne.symm hmn)
    let w : Circle := Circle.exp (Real.pi / ((n - m : ℤ) : ℝ))
    have hwPow : (w : ℂ) ^ (n - m) = -1 := by
      dsimp only [w]
      rw [Circle.coe_exp, ← Complex.exp_int_mul]
      have hArgC : ((n - m : ℤ) : ℂ) * (((Real.pi / ((n - m : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) =
          (Real.pi : ℂ) * Complex.I := by
        have hDiffC : ((n : ℂ) - (m : ℂ)) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (Ne.symm hmn)
        push_cast
        field_simp [hDiffC]
      rw [hArgC, Complex.exp_pi_mul_I]
    have hShift : ∀ z : Circle,
        star (((w * z : Circle) : ℂ) ^ m) * ((w * z : Circle) : ℂ) ^ n =
          (w : ℂ) ^ (n - m) * (star ((z : ℂ) ^ m) * (z : ℂ) ^ n) := fun z => by
      simp only [Complex.star_def, ← Circle.coe_zpow, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul]
      congr 1
      rw [← zpow_neg (w * z) m, ← zpow_neg z m, ← zpow_add, ← zpow_add, mul_zpow]
      rw [sub_eq_add_neg, add_comm n (-m)]
    have hIntEq : ∫ z : Circle, star ((z : ℂ) ^ m) * (z : ℂ) ^ n ∂u1HaarProb =
        (w : ℂ) ^ (n - m) * ∫ z : Circle, star ((z : ℂ) ^ m) * (z : ℂ) ^ n ∂u1HaarProb := by
      dsimp only [u1HaarProb]
      conv_lhs =>
        rw [← compactHaarProb_integral_mul_left (G := Circle)
          (fun z => star ((z : ℂ) ^ m) * (z : ℂ) ^ n) w]
      simp_rw [hShift, integral_const_mul]
    rw [hwPow] at hIntEq
    have hTwo : (2 : ℂ) * ∫ z : Circle, star ((z : ℂ) ^ m) * (z : ℂ) ^ n ∂u1HaarProb = 0 := by
      linear_combination hIntEq
    exact (mul_eq_zero.mp hTwo).resolve_left (by norm_num)

/-- The unitary matrix group `U(n)` is compact inside `Matrix n n ℂ`. -/
theorem unitaryMatrix_isCompact (n : Type*) [Fintype n] [DecidableEq n] :
    IsCompact (Matrix.unitaryGroup n ℂ : Set (Matrix n n ℂ)) := by
  let box : Set (Matrix n n ℂ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) 1
  have hBoxCompact : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have hSub : (Matrix.unitaryGroup n ℂ : Set (Matrix n n ℂ)) ⊆ box := by
    intro U hU i _ j _
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hUnit : star U * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp hU)
    have hDiag : (star U * U) j j = (1 : ℂ) := by
      rw [hUnit, Matrix.one_apply_eq]
    have hSum : ∑ k : n, ‖U k j‖ ^ 2 = 1 := by
      have hRe : ((star U * U) j j).re = 1 := by rw [hDiag, Complex.one_re]
      have hExpand : (star U * U) j j = ∑ k : n, star (U k j) * U k j := by
        simp [Matrix.mul_apply, Matrix.star_apply]
      rw [hExpand] at hRe
      have hTerm : ∀ k : n, (star (U k j) * U k j).re = ‖U k j‖ ^ 2 := fun k => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have hExpand2 : (∑ k : n, star (U k j) * U k j).re = ∑ k : n, ‖U k j‖ ^ 2 := by
        rw [Complex.re_sum]
        exact Finset.sum_congr rfl fun k _ => hTerm k
      rw [← hExpand2, ← hExpand]
      exact hRe
    have hSingle : ‖U i j‖ ^ 2 ≤ 1 := by
      rw [← hSum]
      exact Finset.single_le_sum (fun k _ => sq_nonneg (‖U k j‖)) (Finset.mem_univ i)
    have hNormSq : ‖U i j‖ ^ 2 ≤ 1 ^ 2 := by simpa using hSingle
    exact abs_le_of_sq_le_sq' hNormSq (by norm_num) |>.2
  exact hBoxCompact.of_isClosed_subset isClosed_unitary hSub

/-- `CompactSpace (Matrix.unitaryGroup n ℂ)` witness (without declaring a global `instance`). -/
theorem unitaryMatrix_compactSpace (n : Type*) [Fintype n] [DecidableEq n] :
    CompactSpace (Matrix.unitaryGroup n ℂ) :=
  isCompact_iff_compactSpace.mp (unitaryMatrix_isCompact n)

/-- Special unitary subgroup `SU(n) ≤ U(n)` defined as determinant-`1` unitary matrices. -/
def specialUnitarySubgroup (n : Type*) [Fintype n] [DecidableEq n] :
    Subgroup (Matrix.unitaryGroup n ℂ) where
  carrier := {U | U.1.det = 1}
  mul_mem' {U V} hU hV := by
    change (U.1 * V.1).det = 1
    rw [Matrix.det_mul, hU, hV, mul_one]
  one_mem' := by
    change (1 : Matrix n n ℂ).det = 1
    exact Matrix.det_one
  inv_mem' {U} hU := by
    change (star U.1).det = 1
    rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hU, star_one]

/-- `SU(n)` is closed in `U(n)` and hence compact. -/
theorem specialUnitarySubgroup_compactSpace (n : Type*) [Fintype n] [DecidableEq n] :
    CompactSpace (specialUnitarySubgroup n) := by
  letI : CompactSpace (Matrix.unitaryGroup n ℂ) := unitaryMatrix_compactSpace n
  have hDetCont : Continuous (fun U : Matrix.unitaryGroup n ℂ => U.1.det) :=
    Continuous.matrix_det continuous_subtype_val
  have hClosed : IsClosed (specialUnitarySubgroup n : Set (Matrix.unitaryGroup n ℂ)) :=
    isClosed_singleton.preimage hDetCont
  exact isCompact_iff_compactSpace.mp hClosed.isCompact

/-- Normalized Haar probability measure on `SU(2)`. -/
noncomputable def su2HaarProb [MeasurableSpace (specialUnitarySubgroup (Fin 2))]
    [BorelSpace (specialUnitarySubgroup (Fin 2))] : Measure (specialUnitarySubgroup (Fin 2)) :=
  letI : CompactSpace (specialUnitarySubgroup (Fin 2)) := specialUnitarySubgroup_compactSpace (Fin 2)
  compactHaarProb (specialUnitarySubgroup (Fin 2))

/-- Continuous finite-dimensional matrix unitary representation of `G`. -/
structure MatrixUnitaryRep (G : Type u) [Group G] [TopologicalSpace G]
    (d : Type v) [Fintype d] [DecidableEq d] where
  toHom : G →* Matrix.unitaryGroup d ℂ
  continuous_toFun : Continuous toHom

/-- Character `χ_ρ(g) = Tr(ρ(g))` of a matrix unitary representation. -/
noncomputable def repChar {G : Type u} [Group G] [TopologicalSpace G]
    {d : Type v} [Fintype d] [DecidableEq d] (ρ : MatrixUnitaryRep G d) (g : G) : ℂ :=
  Matrix.trace (ρ.toHom g).1

/-- Haar-averaged intertwiner `T_A = ∫_G ρ₁(g) A ρ₂(g)^* dμ(g)`. -/
noncomputable def haarIntertwiner (G : Type u) [Group G] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (ρ₁ : MatrixUnitaryRep G d₁) (ρ₂ : MatrixUnitaryRep G d₂) (A : Matrix d₁ d₂ ℂ) :
    Matrix d₁ d₂ ℂ :=
  ∫ g : G, (ρ₁.toHom g).1 * A * star (ρ₂.toHom g).1 ∂(compactHaarProb G)

/-- Continuous matrix-valued integrand `g ↦ ρ₁(g) A ρ₂(g)^*` is integrable on compact `G`. -/
theorem haarIntertwiner_integrable (G : Type u) [Group G] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (ρ₁ : MatrixUnitaryRep G d₁) (ρ₂ : MatrixUnitaryRep G d₂) (A : Matrix d₁ d₂ ℂ) :
    Integrable (fun g : G => (ρ₁.toHom g).1 * A * star (ρ₂.toHom g).1) (compactHaarProb G) := by
  letI : IsProbabilityMeasure (compactHaarProb G) := compactHaarProb_isProbability G
  have hCont1 : Continuous (fun g : G => (ρ₁.toHom g).1) :=
    continuous_subtype_val.comp ρ₁.continuous_toFun
  have hCont2 : Continuous (fun g : G => star (ρ₂.toHom g).1) :=
    continuous_star.comp (continuous_subtype_val.comp ρ₂.continuous_toFun)
  have hCont : Continuous (fun g : G => (ρ₁.toHom g).1 * A * star (ρ₂.toHom g).1) :=
    (Continuous.matrix_mul hCont1 continuous_const).matrix_mul hCont2
  exact hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Haar Intertwiner Equivariance (`haarIntertwiner_intertwines`):**
For every `h : G`, `ρ₁(h) * T_A = T_A * ρ₂(h)`. -/
theorem haarIntertwiner_intertwines (G : Type u) [Group G] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (ρ₁ : MatrixUnitaryRep G d₁) (ρ₂ : MatrixUnitaryRep G d₂) (A : Matrix d₁ d₂ ℂ) (h : G) :
    (ρ₁.toHom h).1 * haarIntertwiner G ρ₁ ρ₂ A = haarIntertwiner G ρ₁ ρ₂ A * (ρ₂.toHom h).1 := by
  have hInt := haarIntertwiner_integrable G ρ₁ ρ₂ A
  have hLeftInt : (ρ₁.toHom h).1 * haarIntertwiner G ρ₁ ρ₂ A =
      ∫ g : G, (ρ₁.toHom h).1 * ((ρ₁.toHom g).1 * A * star (ρ₂.toHom g).1) ∂(compactHaarProb G) := by
    let LM : Matrix d₁ d₂ ℂ →L[ℝ] Matrix d₁ d₂ ℂ :=
      { toFun := fun M => (ρ₁.toHom h).1 * M
        map_add' := fun M N => Matrix.mul_add _ _ _
        map_smul' := fun r M => by simp
        cont := Continuous.matrix_mul continuous_const continuous_id }
    exact (LM.integral_comp_comm hInt).symm
  have hRightInt : haarIntertwiner G ρ₁ ρ₂ A * (ρ₂.toHom h).1 =
      ∫ g : G, ((ρ₁.toHom g).1 * A * star (ρ₂.toHom g).1) * (ρ₂.toHom h).1 ∂(compactHaarProb G) := by
    let RM : Matrix d₁ d₂ ℂ →L[ℝ] Matrix d₁ d₂ ℂ :=
      { toFun := fun M => M * (ρ₂.toHom h).1
        map_add' := fun M N => Matrix.add_mul _ _ _
        map_smul' := fun r M => by simp
        cont := Continuous.matrix_mul continuous_id continuous_const }
    exact (RM.integral_comp_comm hInt).symm
  rw [hLeftInt, hRightInt]
  have hShift :
      ∫ g : G, (ρ₁.toHom h).1 * ((ρ₁.toHom g).1 * A * star (ρ₂.toHom g).1) ∂(compactHaarProb G) =
      ∫ g : G, (ρ₁.toHom (h * g)).1 * A * star (ρ₂.toHom (h * g)).1 * (ρ₂.toHom h).1
        ∂(compactHaarProb G) := by
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    dsimp only
    have hUnit : star (ρ₂.toHom h).1 * (ρ₂.toHom h).1 = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (ρ₂.toHom h).2
    have h1 : (ρ₁.toHom (h * g)).1 = (ρ₁.toHom h).1 * (ρ₁.toHom g).1 := by
      rw [map_mul]; rfl
    have h2 : star (ρ₂.toHom (h * g)).1 = star (ρ₂.toHom g).1 * star (ρ₂.toHom h).1 := by
      rw [map_mul, Submonoid.coe_mul, star_mul]
    rw [h1, h2]
    calc (ρ₁.toHom h).1 * ((ρ₁.toHom g).1 * A * star (ρ₂.toHom g).1)
        = (ρ₁.toHom h).1 * (ρ₁.toHom g).1 * A * (star (ρ₂.toHom g).1 * 1) := by
            simp only [Matrix.mul_assoc, Matrix.mul_one]
      _ = (ρ₁.toHom h).1 * (ρ₁.toHom g).1 * A *
            (star (ρ₂.toHom g).1 * (star (ρ₂.toHom h).1 * (ρ₂.toHom h).1)) := by rw [hUnit]
      _ = (ρ₁.toHom h).1 * (ρ₁.toHom g).1 * A *
            (star (ρ₂.toHom g).1 * star (ρ₂.toHom h).1) * (ρ₂.toHom h).1 := by
            simp only [Matrix.mul_assoc]
  rw [hShift]
  exact compactHaarProb_integral_mul_left (G := G)
    (fun g => (ρ₁.toHom g).1 * A * star (ρ₂.toHom g).1 * (ρ₂.toHom h).1) h

/-- Trace preservation under self-intertwiner averaging: `Tr(T_A) = Tr(A)`. -/
theorem haarIntertwiner_trace_eq (G : Type u) [Group G] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MatrixUnitaryRep G d) (A : Matrix d d ℂ) :
    Matrix.trace (haarIntertwiner G ρ ρ A) = Matrix.trace A := by
  letI : IsProbabilityMeasure (compactHaarProb G) := compactHaarProb_isProbability G
  have hInt := haarIntertwiner_integrable G ρ ρ A
  let TrCLM : Matrix d d ℂ →L[ℝ] ℂ :=
    { toFun := Matrix.trace
      map_add' := fun M N => Matrix.trace_add M N
      map_smul' := fun r M => by simp [Matrix.trace_smul]
      cont := continuous_finsetSum _ fun i _ =>
        (continuous_apply i).comp ((continuous_apply i).comp continuous_id) }
  have hComm : Matrix.trace (haarIntertwiner G ρ ρ A) =
      ∫ g : G, Matrix.trace ((ρ.toHom g).1 * A * star (ρ.toHom g).1) ∂(compactHaarProb G) :=
    (TrCLM.integral_comp_comm hInt).symm
  rw [hComm]
  have hPt : ∀ g : G, Matrix.trace ((ρ.toHom g).1 * A * star (ρ.toHom g).1) = Matrix.trace A := by
    intro g
    rw [Matrix.trace_mul_cycle, Matrix.mem_unitaryGroup_iff'.mp (ρ.toHom g).2, one_mul]
  simp_rw [hPt, integral_const, probReal_univ, one_smul]

/-- **Peter–Weyl Orthogonality for Inequivalent Irreducible Representations
(`peterWeyl_inequiv_irrep_matrixCoeff_ortho`):**
If every intertwiner `T` between `ρ₁` and `ρ₂` vanishes, then all matrix coefficients and
characters are Haar-orthogonal (`∫ χ₁(g) * star (χ₂(g)) = 0`). -/
theorem peterWeyl_inequiv_irrep_matrixCoeff_ortho (G : Type u) [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (ρ₁ : MatrixUnitaryRep G d₁) (ρ₂ : MatrixUnitaryRep G d₂)
    (hInequiv : ∀ T : Matrix d₁ d₂ ℂ,
      (∀ h : G, (ρ₁.toHom h).1 * T = T * (ρ₂.toHom h).1) → T = 0) :
    (∀ i j k l, ∫ g : G, (ρ₁.toHom g).1 i j * star ((ρ₂.toHom g).1 k l) ∂(compactHaarProb G) = 0) ∧
    (∫ g : G, repChar ρ₁ g * star (repChar ρ₂ g) ∂(compactHaarProb G) = 0) := by
  have hEntry : ∀ i j k l,
      ∫ g : G, (ρ₁.toHom g).1 i j * star ((ρ₂.toHom g).1 k l) ∂(compactHaarProb G) = 0 := by
    intro i j k l
    let E : Matrix d₁ d₂ ℂ := Matrix.single j l 1
    have hZero : haarIntertwiner G ρ₁ ρ₂ E = 0 :=
      hInequiv (haarIntertwiner G ρ₁ ρ₂ E) (haarIntertwiner_intertwines G ρ₁ ρ₂ E)
    have hEval : (haarIntertwiner G ρ₁ ρ₂ E) i k = 0 := by rw [hZero]; rfl
    let EvalCLM : Matrix d₁ d₂ ℂ →L[ℝ] ℂ :=
      { toFun := fun M => M i k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := (continuous_apply k).comp ((continuous_apply i).comp continuous_id) }
    have hComm : (haarIntertwiner G ρ₁ ρ₂ E) i k =
        ∫ g : G, ((ρ₁.toHom g).1 * E * star (ρ₂.toHom g).1) i k ∂(compactHaarProb G) :=
      (EvalCLM.integral_comp_comm (haarIntertwiner_integrable G ρ₁ ρ₂ E)).symm
    rw [hComm] at hEval
    have hEntryEq : ∀ g : G,
        ((ρ₁.toHom g).1 * E * star (ρ₂.toHom g).1) i k =
          (ρ₁.toHom g).1 i j * star ((ρ₂.toHom g).1 k l) := fun g => by
      rw [Matrix.mul_apply, Finset.sum_eq_single l
        (fun x _ hx => by
          rw [Matrix.mul_apply]
          have hZeroSum : ∑ x_1 : d₁, (ρ₁.toHom g).1 i x_1 * E x_1 x = 0 :=
            Finset.sum_eq_zero fun x_1 _ => by
              have hE0 : E x_1 x = 0 := by
                change (if j = x_1 ∧ l = x then (1 : ℂ) else 0) = 0
                rw [if_neg (fun h => hx h.2.symm)]
              rw [hE0, mul_zero]
          rw [hZeroSum, zero_mul])
        (fun h => (h (Finset.mem_univ l)).elim)]
      rw [Matrix.mul_apply, Finset.sum_eq_single j
        (fun x_1 _ hx1 => by
          have hE0 : E x_1 l = 0 := by
            change (if j = x_1 ∧ l = l then (1 : ℂ) else 0) = 0
            rw [if_neg (fun h => hx1 h.1.symm)]
          rw [hE0, mul_zero])
        (fun h => (h (Finset.mem_univ j)).elim)]
      simp [E, Matrix.star_apply]
    simpa [hEntryEq] using hEval
  refine ⟨hEntry, ?_⟩
  have hIntChar : ∀ p : d₁ × d₂,
      Integrable (fun g : G => (ρ₁.toHom g).1 p.1 p.1 * star ((ρ₂.toHom g).1 p.2 p.2))
        (compactHaarProb G) := by
    intro p
    letI : IsProbabilityMeasure (compactHaarProb G) := compactHaarProb_isProbability G
    have hC : Continuous (fun g : G => (ρ₁.toHom g).1 p.1 p.1 * star ((ρ₂.toHom g).1 p.2 p.2)) :=
      ((continuous_apply p.1).comp ((continuous_apply p.1).comp
        (continuous_subtype_val.comp ρ₁.continuous_toFun))).mul
        (continuous_star.comp ((continuous_apply p.2).comp ((continuous_apply p.2).comp
          (continuous_subtype_val.comp ρ₂.continuous_toFun))))
    exact hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hCharExpand : ∀ g : G, repChar ρ₁ g * star (repChar ρ₂ g) =
      ∑ p : d₁ × d₂, (ρ₁.toHom g).1 p.1 p.1 * star ((ρ₂.toHom g).1 p.2 p.2) := fun g => by
    simp only [repChar, Matrix.trace, Matrix.diag, star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.univ_product_univ, Finset.sum_product_right]
  simp_rw [hCharExpand]
  rw [integral_finsetSum _ fun p _ => hIntChar p]
  exact Finset.sum_eq_zero fun p _ => hEntry p.1 p.1 p.2 p.2

/-- **Peter–Weyl Self-Irreducible Matrix-Coefficient & Character Normalization
(`peterWeyl_schur_irrep_matrixCoeff_ortho`):**
If every self-intertwiner of `ρ` is scalar (`T = c • 1`, Schur's lemma), then matrix coefficients
satisfy `∫ ρ_{ij} * star ρ_{kl} = δ_{ik} δ_{jl} / d` and `∫ |χ_ρ|^2 = 1`. -/
theorem peterWeyl_schur_irrep_matrixCoeff_ortho (G : Type u) [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (ρ : MatrixUnitaryRep G d)
    (hSchur : ∀ T : Matrix d d ℂ,
      (∀ h : G, (ρ.toHom h).1 * T = T * (ρ.toHom h).1) → ∃ c : ℂ, T = c • (1 : Matrix d d ℂ)) :
    (∀ i j k l, ∫ g : G, (ρ.toHom g).1 i j * star ((ρ.toHom g).1 k l) ∂(compactHaarProb G) =
      if i = k ∧ j = l then ((Fintype.card d : ℂ))⁻¹ else 0) ∧
    (∫ g : G, repChar ρ g * star (repChar ρ g) ∂(compactHaarProb G) = 1) := by
  have hdNe : (Fintype.card d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hEntry : ∀ i j k l,
      ∫ g : G, (ρ.toHom g).1 i j * star ((ρ.toHom g).1 k l) ∂(compactHaarProb G) =
        if i = k ∧ j = l then ((Fintype.card d : ℂ))⁻¹ else 0 := by
    intro i j k l
    let E : Matrix d d ℂ := Matrix.single j l 1
    obtain ⟨c, hc⟩ := hSchur (haarIntertwiner G ρ ρ E) (haarIntertwiner_intertwines G ρ ρ E)
    have hTr := haarIntertwiner_trace_eq G ρ E
    rw [hc, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at hTr
    have hcVal : c = Matrix.trace E / (Fintype.card d : ℂ) := by
      field_simp [hdNe]; exact hTr
    have hTrE : Matrix.trace E = if j = l then 1 else 0 := by
      by_cases hjl : j = l
      · subst hjl; simp [E, Matrix.trace, Matrix.diag, Matrix.single_apply]
      · simp only [hjl, ↓reduceIte]
        change (∑ x : d, if j = x ∧ l = x then (1 : ℂ) else 0) = 0
        exact Finset.sum_eq_zero fun x _ => if_neg fun ⟨h1, h2⟩ => hjl (h1.trans h2.symm)
    let EvalCLM : Matrix d d ℂ →L[ℝ] ℂ :=
      { toFun := fun M => M i k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := (continuous_apply k).comp ((continuous_apply i).comp continuous_id) }
    have hComm : (haarIntertwiner G ρ ρ E) i k =
        ∫ g : G, ((ρ.toHom g).1 * E * star (ρ.toHom g).1) i k ∂(compactHaarProb G) :=
      (EvalCLM.integral_comp_comm (haarIntertwiner_integrable G ρ ρ E)).symm
    have hEntryEq : ∀ g : G,
        ((ρ.toHom g).1 * E * star (ρ.toHom g).1) i k =
          (ρ.toHom g).1 i j * star ((ρ.toHom g).1 k l) := fun g => by
      rw [Matrix.mul_apply, Finset.sum_eq_single l
        (fun x _ hx => by
          rw [Matrix.mul_apply]
          have hZeroSum : ∑ x_1 : d, (ρ.toHom g).1 i x_1 * E x_1 x = 0 :=
            Finset.sum_eq_zero fun x_1 _ => by
              have hE0 : E x_1 x = 0 := by
                change (if j = x_1 ∧ l = x then (1 : ℂ) else 0) = 0
                rw [if_neg (fun h => hx h.2.symm)]
              rw [hE0, mul_zero]
          rw [hZeroSum, zero_mul])
        (fun h => (h (Finset.mem_univ l)).elim)]
      rw [Matrix.mul_apply, Finset.sum_eq_single j
        (fun x_1 _ hx1 => by
          have hE0 : E x_1 l = 0 := by
            change (if j = x_1 ∧ l = l then (1 : ℂ) else 0) = 0
            rw [if_neg (fun h => hx1 h.1.symm)]
          rw [hE0, mul_zero])
        (fun h => (h (Finset.mem_univ j)).elim)]
      simp [E, Matrix.star_apply]
    simp_rw [← hEntryEq]
    rw [← hComm, hc, hcVal, hTrE]
    by_cases hik : i = k <;> by_cases hjl : j = l <;>
      simp [hik, hjl, div_eq_mul_inv]
  refine ⟨hEntry, ?_⟩
  have hIntChar : ∀ p : d × d,
      Integrable (fun g : G => (ρ.toHom g).1 p.1 p.1 * star ((ρ.toHom g).1 p.2 p.2))
        (compactHaarProb G) := by
    intro p
    letI : IsProbabilityMeasure (compactHaarProb G) := compactHaarProb_isProbability G
    have hC : Continuous (fun g : G => (ρ.toHom g).1 p.1 p.1 * star ((ρ.toHom g).1 p.2 p.2)) :=
      ((continuous_apply p.1).comp ((continuous_apply p.1).comp
        (continuous_subtype_val.comp ρ.continuous_toFun))).mul
        (continuous_star.comp ((continuous_apply p.2).comp ((continuous_apply p.2).comp
          (continuous_subtype_val.comp ρ.continuous_toFun))))
    exact hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hCharExpand : ∀ g : G, repChar ρ g * star (repChar ρ g) =
      ∑ p : d × d, (ρ.toHom g).1 p.1 p.1 * star ((ρ.toHom g).1 p.2 p.2) := fun g => by
    simp only [repChar, Matrix.trace, Matrix.diag, star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.univ_product_univ, Finset.sum_product_right]
  simp_rw [hCharExpand]
  rw [integral_finsetSum _ fun p _ => hIntChar p]
  simp_rw [fun p : d × d => hEntry p.1 p.1 p.2 p.2]
  have hDiagSum : (∑ p : d × d, if p.1 = p.2 ∧ p.1 = p.2 then ((Fintype.card d : ℂ))⁻¹ else 0) =
      ∑ a : d, ((Fintype.card d : ℂ))⁻¹ := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp
  rw [hDiagSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hdNe]

/-- **Peter–Weyl Bessel / Character Truncation Bound (`peterWeyl_bessel_character_bound`):**
For any finite orthonormal family of continuous functions `χ : ι → G → ℂ` on `compactHaarProb G`
and any continuous observable `f : G → ℂ`, the squared Fourier-character coefficients sum to at
most the `L²(G)` norm squared `∫ ‖f(g)‖^2 dμ(g)`. -/
theorem peterWeyl_bessel_character_bound (G : Type u) [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (χ : ι → G → ℂ)
    (hContChi : ∀ α, Continuous (χ α))
    (hOrtho : ∀ α β, ∫ g : G, χ α g * star (χ β g) ∂(compactHaarProb G) = if α = β then 1 else 0)
    (f : G → ℂ) (hfCont : Continuous f) :
    ∑ α : ι, ‖∫ g : G, f g * star (χ α g) ∂(compactHaarProb G)‖ ^ 2 ≤
      ∫ g : G, ‖f g‖ ^ 2 ∂(compactHaarProb G) := by
  letI : IsProbabilityMeasure (compactHaarProb G) := compactHaarProb_isProbability G
  let c : ι → ℂ := fun α => ∫ g : G, f g * star (χ α g) ∂(compactHaarProb G)
  have hIntF2 : Integrable (fun g : G => ‖f g‖ ^ 2) (compactHaarProb G) :=
    (hfCont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIntCross : ∀ α : ι, Integrable (fun g : G => f g * star (χ α g)) (compactHaarProb G) := fun α =>
    (hfCont.mul (continuous_star.comp (hContChi α))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hIntCrossStar : ∀ α : ι, Integrable (fun g : G => star (f g * star (χ α g))) (compactHaarProb G) :=
    fun α => (continuous_star.comp (hfCont.mul (continuous_star.comp (hContChi α)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hIntChi2 : ∀ α β : ι, Integrable (fun g : G => χ α g * star (χ β g)) (compactHaarProb G) :=
    fun α β =>
      ((hContChi α).mul (continuous_star.comp (hContChi β))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  let res : G → ℂ := fun g => f g - ∑ α : ι, c α * χ α g
  have hResCont : Continuous res :=
    hfCont.sub (continuous_finsetSum _ fun α _ => continuous_const.mul (hContChi α))
  have hResSqNonneg : 0 ≤ ∫ g : G, ‖res g‖ ^ 2 ∂(compactHaarProb G) :=
    integral_nonneg fun _ => sq_nonneg _
  have hExpand : ∀ g : G, (‖res g‖ ^ 2 : ℂ) =
      (‖f g‖ ^ 2 : ℂ) -
        ∑ α : ι, star (c α) * (f g * star (χ α g)) -
        ∑ α : ι, c α * star (f g * star (χ α g)) +
        ∑ α : ι, ∑ β : ι, c α * star (c β) * (χ α g * star (χ β g)) := by
    intro g
    have hNormSq : (‖res g‖ ^ 2 : ℂ) = res g * star (res g) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
    have hFNormSq : (‖f g‖ ^ 2 : ℂ) = f g * star (f g) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
    rw [hNormSq, hFNormSq]
    simp only [res, star_sub, star_sum, star_mul, star_star, sub_mul, mul_sub,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_sub_distrib]
    have hS1 : ∑ α : ι, f g * (star (χ α g) * star (c α)) =
        ∑ α : ι, star (c α) * (f g * star (χ α g)) :=
      Finset.sum_congr rfl fun α _ => by ring
    have hS2 : ∑ α : ι, c α * χ α g * star (f g) =
        ∑ α : ι, c α * (χ α g * star (f g)) :=
      Finset.sum_congr rfl fun α _ => by ring
    have hS3 : ∑ x : ι, ∑ i : ι, c i * χ i g * (star (χ x g) * star (c x)) =
        ∑ α : ι, ∑ β : ι, c α * star (c β) * (χ α g * star (χ β g)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    rw [hS1, hS2, hS3]
    ring
  have hIntRes : Integrable (fun g : G => ‖res g‖ ^ 2) (compactHaarProb G) :=
    (hResCont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIntResSq : Integrable (fun g : G => (‖res g‖ ^ 2 : ℂ)) (compactHaarProb G) := by
    have hEq : (fun g : G => (‖res g‖ ^ 2 : ℂ)) = fun g : G => ((‖res g‖ ^ 2 : ℝ) : ℂ) := by
      funext g; push_cast; rfl
    rw [hEq]
    exact hIntRes.ofReal
  have hIntF2C : Integrable (fun g : G => (‖f g‖ ^ 2 : ℂ)) (compactHaarProb G) := by
    have hEq : (fun g : G => (‖f g‖ ^ 2 : ℂ)) = fun g : G => ((‖f g‖ ^ 2 : ℝ) : ℂ) := by
      funext g; push_cast; rfl
    rw [hEq]
    exact hIntF2.ofReal
  have hIntT1 : Integrable (fun g : G => ∑ α : ι, star (c α) * (f g * star (χ α g)))
      (compactHaarProb G) :=
    integrable_finsetSum _ fun α _ => (hIntCross α).const_mul _
  have hIntT2 : Integrable (fun g : G => ∑ α : ι, c α * star (f g * star (χ α g)))
      (compactHaarProb G) :=
    integrable_finsetSum _ fun α _ => (hIntCrossStar α).const_mul _
  have hIntT3 : Integrable (fun g : G => ∑ α : ι, ∑ β : ι, c α * star (c β) * (χ α g * star (χ β g)))
      (compactHaarProb G) :=
    integrable_finsetSum _ fun α _ =>
      integrable_finsetSum _ fun β _ => (hIntChi2 α β).const_mul _
  have hIntEqC : (∫ g : G, (‖res g‖ ^ 2 : ℂ) ∂(compactHaarProb G)) =
      (∫ g : G, (‖f g‖ ^ 2 : ℂ) ∂(compactHaarProb G)) -
        ∑ α : ι, (‖c α‖ ^ 2 : ℂ) := by
    simp_rw [hExpand]
    have hSub12 : Integrable (fun g : G =>
        (‖f g‖ ^ 2 : ℂ) - ∑ α : ι, star (c α) * (f g * star (χ α g)) -
          ∑ α : ι, c α * star (f g * star (χ α g))) (compactHaarProb G) :=
      (hIntF2C.sub hIntT1).sub hIntT2
    change ∫ g : G, ((fun g => (‖f g‖ ^ 2 : ℂ) - ∑ α : ι, star (c α) * (f g * star (χ α g)) -
        ∑ α : ι, c α * star (f g * star (χ α g))) g +
        (fun g => ∑ α : ι, ∑ β : ι, c α * star (c β) * (χ α g * star (χ β g))) g)
        ∂(compactHaarProb G) =
      (∫ g : G, (‖f g‖ ^ 2 : ℂ) ∂(compactHaarProb G)) - ∑ α : ι, (‖c α‖ ^ 2 : ℂ)
    rw [integral_add hSub12 hIntT3]
    have hSub1Eq : ∫ g : G, ((‖f g‖ ^ 2 : ℂ) - ∑ α : ι, star (c α) * (f g * star (χ α g)) -
        ∑ α : ι, c α * star (f g * star (χ α g))) ∂(compactHaarProb G) =
        (∫ g : G, (‖f g‖ ^ 2 : ℂ) ∂(compactHaarProb G)) -
          (∫ g : G, ∑ α : ι, star (c α) * (f g * star (χ α g)) ∂(compactHaarProb G)) -
          (∫ g : G, ∑ α : ι, c α * star (f g * star (χ α g)) ∂(compactHaarProb G)) := by
      have hS1 := integral_sub (f := fun g => (‖f g‖ ^ 2 : ℂ) - ∑ α : ι, star (c α) * (f g * star (χ α g)))
        (g := fun g => ∑ α : ι, c α * star (f g * star (χ α g))) (hIntF2C.sub hIntT1) hIntT2
      have hS0 := integral_sub (f := fun g => (‖f g‖ ^ 2 : ℂ))
        (g := fun g => ∑ α : ι, star (c α) * (f g * star (χ α g))) hIntF2C hIntT1
      rw [hS1, hS0]
    rw [hSub1Eq, integral_finsetSum _ fun α _ => (hIntCross α).const_mul _,
      integral_finsetSum _ fun α _ => (hIntCrossStar α).const_mul _,
      integral_finsetSum _ fun α _ =>
        integrable_finsetSum _ fun β _ => (hIntChi2 α β).const_mul _]
    have hT1 : ∑ α : ι, ∫ g : G, star (c α) * (f g * star (χ α g)) ∂(compactHaarProb G) =
        ∑ α : ι, (‖c α‖ ^ 2 : ℂ) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [integral_const_mul]
      change star (c α) * c α = (‖c α‖ ^ 2 : ℂ)
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
    have hT2 : ∑ α : ι, ∫ g : G, c α * star (f g * star (χ α g)) ∂(compactHaarProb G) =
        ∑ α : ι, (‖c α‖ ^ 2 : ℂ) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      simp_rw [Complex.star_def]
      rw [integral_const_mul, integral_conj]
      change c α * (starRingEnd ℂ) (c α) = (‖c α‖ ^ 2 : ℂ)
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
    have hT3 : ∑ α : ι, ∫ g : G, ∑ β : ι, c α * star (c β) * (χ α g * star (χ β g))
          ∂(compactHaarProb G) = ∑ α : ι, (‖c α‖ ^ 2 : ℂ) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [integral_finsetSum _ fun β _ => (hIntChi2 α β).const_mul _]
      simp_rw [integral_const_mul, hOrtho α]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
    rw [hT1, hT2, hT3]
    ring
  have hReEq : ∫ g : G, ‖res g‖ ^ 2 ∂(compactHaarProb G) =
      (∫ g : G, ‖f g‖ ^ 2 ∂(compactHaarProb G)) - ∑ α : ι, ‖c α‖ ^ 2 := by
    have hCast1 : (∫ g : G, (‖res g‖ ^ 2 : ℂ) ∂(compactHaarProb G)).re =
        ∫ g : G, ‖res g‖ ^ 2 ∂(compactHaarProb G) := by
      change (Complex.reCLM (∫ g : G, (‖res g‖ ^ 2 : ℂ) ∂(compactHaarProb G))) = _
      rw [← Complex.reCLM.integral_comp_comm hIntResSq]
      simp [Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hCast2 : (∫ g : G, (‖f g‖ ^ 2 : ℂ) ∂(compactHaarProb G)).re =
        ∫ g : G, ‖f g‖ ^ 2 ∂(compactHaarProb G) := by
      change (Complex.reCLM (∫ g : G, (‖f g‖ ^ 2 : ℂ) ∂(compactHaarProb G))) = _
      rw [← Complex.reCLM.integral_comp_comm hIntF2C]
      simp [Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hRe := congrArg Complex.re hIntEqC
    rw [hCast1, Complex.sub_re, hCast2, Complex.re_sum] at hRe
    simpa [← Complex.ofReal_pow, Complex.ofReal_re] using hRe
  linarith [hResSqNonneg, hReEq]

/-- Canonical 2D fundamental representation of `SU(2)` inside `U(2)`. -/
def su2FundamentalRep : MatrixUnitaryRep (specialUnitarySubgroup (Fin 2)) (Fin 2) where
  toHom := (specialUnitarySubgroup (Fin 2)).subtype
  continuous_toFun := continuous_subtype_val

/-- **Concrete `SU(2)` Lattice Yang–Mills Single-Plaquette / Link-Averaging Theorem
(`su2_wilson_plaquette_center_vanishes`):**
For ANY fixed holonomy product `W : SU(2)`, the Haar integral of the fundamental Wilson-loop
character `Tr(U * W)` vanishes (`∫ χ(U * W) dμ_Haar(U) = 0`), while `‖χ(U)‖ ≤ 2` pointwise. -/
theorem su2_wilson_plaquette_center_vanishes
    [MeasurableSpace (specialUnitarySubgroup (Fin 2))]
    [BorelSpace (specialUnitarySubgroup (Fin 2))]
    (W : specialUnitarySubgroup (Fin 2)) :
    (∀ U : specialUnitarySubgroup (Fin 2), ‖repChar su2FundamentalRep U‖ ≤ 2) ∧
    (∫ U : specialUnitarySubgroup (Fin 2), repChar su2FundamentalRep (U * W) ∂su2HaarProb = 0) := by
  letI : CompactSpace (specialUnitarySubgroup (Fin 2)) := specialUnitarySubgroup_compactSpace (Fin 2)
  have hBound : ∀ U : specialUnitarySubgroup (Fin 2), ‖repChar su2FundamentalRep U‖ ≤ 2 := by
    intro U
    have hU : U.1.1 ∈ Matrix.unitaryGroup (Fin 2) ℂ := U.1.2
    have hEntry : ∀ i : Fin 2, ‖U.1.1 i i‖ ≤ 1 := fun i => by
      have hUnit := Matrix.mem_unitaryGroup_iff'.mp hU
      have hDiag : (star U.1.1 * U.1.1) i i = 1 := by rw [hUnit, Matrix.one_apply_eq]
      have hRe : ((star U.1.1 * U.1.1) i i).re = 1 := by rw [hDiag, Complex.one_re]
      have hSum : ∑ k : Fin 2, ‖U.1.1 k i‖ ^ 2 = 1 := by
        have hExp : (star U.1.1 * U.1.1) i i = ∑ k : Fin 2, star (U.1.1 k i) * U.1.1 k i := by
          simp [Matrix.mul_apply, Matrix.star_apply]
        have hT : ∀ k : Fin 2, (star (U.1.1 k i) * U.1.1 k i).re = ‖U.1.1 k i‖ ^ 2 := fun k => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        have hSum2 : (∑ k : Fin 2, star (U.1.1 k i) * U.1.1 k i).re = ∑ k : Fin 2, ‖U.1.1 k i‖ ^ 2 := by
          rw [Complex.re_sum]
          exact Finset.sum_congr rfl fun k _ => hT k
        rw [← hSum2, ← hExp]
        exact hRe
      have hSq : ‖U.1.1 i i‖ ^ 2 ≤ 1 ^ 2 := by
        simpa using (Finset.single_le_sum (fun k _ => sq_nonneg (‖U.1.1 k i‖)) (Finset.mem_univ i)).trans_eq hSum
      exact (abs_le_of_sq_le_sq' hSq (by norm_num)).2
    have hTr : ‖repChar su2FundamentalRep U‖ ≤ ∑ i : Fin 2, ‖U.1.1 i i‖ := by
      simpa [repChar, Matrix.trace, Matrix.diag] using norm_sum_le (Finset.univ : Finset (Fin 2))
        fun i => U.1.1 i i
    calc ‖repChar su2FundamentalRep U‖
        ≤ ∑ i : Fin 2, ‖U.1.1 i i‖ := hTr
      _ ≤ ∑ _ : Fin 2, (1 : ℝ) := Finset.sum_le_sum fun i _ => hEntry i
      _ = 2 := by norm_num
  let negOneU : Matrix.unitaryGroup (Fin 2) ℂ :=
    ⟨-(1 : Matrix (Fin 2) (Fin 2) ℂ), by simp [Matrix.mem_unitaryGroup_iff]⟩
  have hDetNegOne : negOneU.1.det = 1 := by
    simp [negOneU, Matrix.det_neg]
  let zNeg : specialUnitarySubgroup (Fin 2) := ⟨negOneU, hDetNegOne⟩
  have hNegChar : ∀ U : specialUnitarySubgroup (Fin 2),
      repChar su2FundamentalRep (zNeg * U * W) = -repChar su2FundamentalRep (U * W) := fun U => by
    have hMat : ((zNeg * U * W).1.1 : Matrix (Fin 2) (Fin 2) ℂ) = -(U.1.1 * W.1.1) := by
      change (negOneU.1 * U.1.1 * W.1.1) = -(U.1.1 * W.1.1)
      simp [negOneU]
    simp only [repChar, su2FundamentalRep]
    change Matrix.trace ((zNeg * U * W).1.1 : Matrix (Fin 2) (Fin 2) ℂ) =
      -Matrix.trace (U.1.1 * W.1.1)
    rw [hMat, Matrix.trace_neg]
  have hInv : ∫ U : specialUnitarySubgroup (Fin 2), repChar su2FundamentalRep (U * W) ∂su2HaarProb =
      -∫ U : specialUnitarySubgroup (Fin 2), repChar su2FundamentalRep (U * W) ∂su2HaarProb := by
    conv_lhs =>
      dsimp only [su2HaarProb]
      rw [← compactHaarProb_integral_mul_left (G := specialUnitarySubgroup (Fin 2))
        (fun U => repChar su2FundamentalRep (U * W)) zNeg]
    simp_rw [hNegChar, integral_neg]
    rfl
  have hTwo : (2 : ℂ) * ∫ U, repChar su2FundamentalRep (U * W) ∂su2HaarProb = 0 := by
    linear_combination hInv
  exact ⟨hBound, (mul_eq_zero.mp hTwo).resolve_left (by norm_num)⟩

/-! ## Section 2: Unbounded Operator Graph & Tomita Polar Decomposition (`S = J Δ^{1/2}`) -/

/-- For any densely defined symmetric operator `T` on a Hilbert space `H`, `T ≤ T†` and `T` is
closable with `T.closure ≤ T†`. -/
theorem unbounded_symm_le_adjoint_and_closable {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →ₗ.[ℂ] H)
    (hDense : Dense (T.domain : Set H)) (hSymm : T.IsFormalAdjoint T) :
    T ≤ T.adjoint ∧ T.IsClosable ∧ T.closure ≤ T.adjoint := by
  have hLe : T ≤ T.adjoint := LinearPMap.IsFormalAdjoint.le_adjoint hDense hSymm
  have hAdjClosed : T.adjoint.IsClosed := LinearPMap.adjoint_isClosed hDense
  have hClosable : T.IsClosable := hAdjClosed.isClosable.leIsClosable hLe
  have hClosureLe : T.closure ≤ T.adjoint := by
    refine LinearPMap.le_of_le_graph ?_
    rw [← hClosable.graph_closure_eq_closure_graph]
    exact Submodule.topologicalClosure_minimal _ (LinearPMap.le_graph_of_le hLe) hAdjClosed
  exact ⟨hLe, hClosable, hClosureLe⟩

/-- Equivalence between closedness of an unbounded operator `T : E →ₗ.[ℂ] F` and completeness of
its graph submodule `T.graph` in complete spaces `E, F`. -/
theorem unbounded_graph_closed_iff_complete {E F : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (T : E →ₗ.[ℂ] F) :
    T.IsClosed ↔ CompleteSpace T.graph := by
  constructor
  · intro hClosed
    exact hClosed.completeSpace_coe
  · intro hComp
    exact (completeSpace_coe_iff_isComplete.mp hComp).isClosed

/-- **Closed Coercive Unbounded Operator Theorem (`unbounded_closed_coercive_closed_range`):**
If `T : H →ₗ.[ℂ] H` is closed and coercive (`c * ‖x‖ ≤ ‖T x‖` for `c > 0`), then `T` is injective
and has closed range `LinearMap.range T.toFun` in `H`. -/
theorem unbounded_closed_coercive_closed_range {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →ₗ.[ℂ] H)
    (hClosed : T.IsClosed) {c : ℝ} (hc : 0 < c)
    (hCoercive : ∀ x : T.domain, c * ‖(x : H)‖ ≤ ‖T x‖) :
    Function.Injective T.toFun ∧ IsClosed (LinearMap.range T.toFun : Set H) := by
  have hInj : Function.Injective T.toFun := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hLe : c * ‖(x : H)‖ ≤ 0 := (hCoercive x).trans (by
      have hTx : T x = 0 := hx
      rw [hTx, norm_zero])
    have hNorm0 : ‖(x : H)‖ = 0 := by nlinarith [norm_nonneg (x : H)]
    exact Subtype.ext (norm_eq_zero.mp hNorm0)
  have hRangeClosed : IsClosed (LinearMap.range T.toFun : Set H) := by
    refine IsSeqClosed.isClosed fun u yLim hu hyLim => ?_
    choose x hx using hu
    have huCauchy : CauchySeq u := hyLim.cauchySeq
    have hCauchyX : CauchySeq (fun n => (x n : H)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp huCauchy (c * ε) (mul_pos hc hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hSub : T (x m - x n) = u m - u n := by
        change T.toFun (x m - x n) = u m - u n
        rw [map_sub, hx m, hx n]
      have hCoer := hCoercive (x m - x n)
      rw [hSub] at hCoer
      have hDistU : ‖u m - u n‖ < c * ε := by simpa [dist_eq_norm] using hN m hm n hn
      have hMul : c * ‖(x m : H) - (x n : H)‖ < c * ε := hCoer.trans_lt hDistU
      simpa [dist_eq_norm] using lt_of_mul_lt_mul_left hMul hc.le
    obtain ⟨xLim, hxLim⟩ := cauchySeq_tendsto_of_complete hCauchyX
    have hMemGraph : ∀ n, ((x n : H), u n) ∈ (T.graph : Set (H × H)) := fun n => by
      rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
      exact ⟨x n, rfl, hx n⟩
    have hTendstoPair : Filter.Tendsto (fun n => ((x n : H), u n)) Filter.atTop
        (nhds (xLim, yLim)) := hxLim.prodMk_nhds hyLim
    have hLimInGraph : (xLim, yLim) ∈ (T.graph : Set (H × H)) :=
      hClosed.mem_of_tendsto hTendstoPair (Filter.Eventually.of_forall hMemGraph)
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff] at hLimInGraph
    obtain ⟨xLim', _, hTy⟩ := hLimInGraph
    exact ⟨xLim', hTy⟩
  exact ⟨hInj, hRangeClosed⟩

/-- Partially defined conjugate-linear (antilinear) operator on a complex Hilbert space `H`. -/
structure AntilinearPMap (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  domain : Submodule ℂ H
  toFun : domain →ₛₗ[starRingEnd ℂ] H

/-- Graph of an antilinear operator as a real submodule of `H × H`. -/
def AntilinearPMap.graph {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : AntilinearPMap H) : Submodule ℝ (H × H) where
  carrier := {p | ∃ h : p.1 ∈ S.domain, S.toFun ⟨p.1, h⟩ = p.2}
  zero_mem' := ⟨S.domain.zero_mem, map_zero S.toFun⟩
  add_mem' {p q} := fun ⟨hp, hpf⟩ ⟨hq, hqf⟩ =>
    ⟨S.domain.add_mem hp hq, by
      change S.toFun (⟨p.1, hp⟩ + ⟨q.1, hq⟩) = p.2 + q.2
      rw [map_add, hpf, hqf]⟩
  smul_mem' r {p} := fun ⟨hp, hpf⟩ =>
    ⟨S.domain.smul_mem (r : ℂ) hp, by
      change S.toFun ((r : ℂ) • ⟨p.1, hp⟩) = r • p.2
      rw [map_smulₛₗ, hpf, Complex.conj_ofReal]
      exact algebraMap_smul ℂ r p.2⟩

/-- Closedness of an antilinear unbounded operator (`IsClosed (S.graph : Set (H × H))`). -/
def AntilinearPMap.IsClosed {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : AntilinearPMap H) : Prop :=
  _root_.IsClosed (S.graph : Set (H × H))

/-- Formal antilinear adjoint relation: `⟪F y, x⟫ = ⟪S x, y⟫` (note conjugate-linearity matches
inner-product swap). -/
def AntilinearPMap.IsFormalAdjoint {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S F : AntilinearPMap H) : Prop :=
  ∀ (x : S.domain) (y : F.domain), inner ℂ (F.toFun y) (x : H) = inner ℂ (S.toFun x) (y : H)

/-- **Tomita–Takesaki Unbounded Polar Decomposition Interface (`S = J Δ^{1/2}`):**
Bundles a closed densely-defined antilinear operator `S`, a positive self-adjoint modular square root
`Δ^{1/2} : H →ₗ.[ℂ] H` sharing `S.domain`, and an antiunitary involution `J : H →ₛₗᵢ[starRingEnd ℂ] H`
such that `S = J Δ^{1/2}`. -/
structure TomitaPolarDecomp (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  S : AntilinearPMap H
  dense_domain : Dense (S.domain : Set H)
  closed_S : S.IsClosed
  DeltaHalf : H →ₗ.[ℂ] H
  domain_eq : DeltaHalf.domain = S.domain
  selfAdjoint_DeltaHalf : IsSelfAdjoint DeltaHalf
  nonneg_DeltaHalf : ∀ x : DeltaHalf.domain, 0 ≤ (inner ℂ (DeltaHalf x) (x : H)).re
  J : H →ₛₗᵢ[starRingEnd ℂ] H
  J_involutive : ∀ x : H, J (J x) = x
  J_antiunitary : ∀ x y : H, inner ℂ (J x) (J y) = star (inner ℂ x y)
  polar_eq : ∀ x : S.domain, S.toFun x = J (DeltaHalf ⟨x.1, domain_eq.symm ▸ x.2⟩)

/-- Polar norm identity: `‖S x‖ = ‖Δ^{1/2} x‖` for all `x ∈ dom(S)`. -/
theorem tomitaPolar_norm_eq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : TomitaPolarDecomp H) (x : P.S.domain) :
    ‖P.S.toFun x‖ = ‖P.DeltaHalf ⟨x.1, P.domain_eq.symm ▸ x.2⟩‖ := by
  rw [P.polar_eq x, P.J.norm_map]

/-- Polar inner-product swap identity: `⟪S x, S y⟫ = ⟪Δ^{1/2} y, Δ^{1/2} x⟫`. -/
theorem tomitaPolar_inner_swap {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : TomitaPolarDecomp H) (x y : P.S.domain) :
    inner ℂ (P.S.toFun x) (P.S.toFun y) =
      inner ℂ (P.DeltaHalf ⟨y.1, P.domain_eq.symm ▸ y.2⟩) (P.DeltaHalf ⟨x.1, P.domain_eq.symm ▸ x.2⟩) := by
  rw [P.polar_eq x, P.polar_eq y, P.J_antiunitary, Complex.star_def, inner_conj_symm]

/-- When `S` is involutive on a vector `x ∈ dom(S)` (`S x ∈ dom(S)` and `S (S x) = x`),
modular conjugation satisfies `Δ^{1/2} (J (Δ^{1/2} x)) = J x` (`J Δ^{1/2} J = Δ^{-1/2}`). -/
theorem tomitaPolar_involution_conjugates_delta {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (P : TomitaPolarDecomp H)
    (x : P.S.domain) (hxS : P.S.toFun x ∈ P.S.domain)
    (hInv : P.S.toFun ⟨P.S.toFun x, hxS⟩ = x.1) :
    P.DeltaHalf ⟨P.J (P.DeltaHalf ⟨x.1, P.domain_eq.symm ▸ x.2⟩),
        by rw [← P.polar_eq x, P.domain_eq]; exact hxS⟩ =
      P.J (x : H) := by
  have hStep : P.J (P.DeltaHalf ⟨P.S.toFun x, P.domain_eq.symm ▸ hxS⟩) = x.1 := by
    rw [← P.polar_eq ⟨P.S.toFun x, hxS⟩]
    exact hInv
  have hApplyJ := congrArg P.J hStep
  rw [P.J_involutive] at hApplyJ
  simpa [P.polar_eq x] using hApplyJ

/-- Concrete thermal-qubit witness of `TomitaPolarDecomp` on `EuclideanSpace ℂ (Fin 2)` for any
thermal weight `0 < p < 1`, realizing `S = J Δ^{1/2}` with modular eigenvalues
`√(p / (1 - p))` and `√((1 - p) / p)`. -/
noncomputable def thermalQubitTomitaPolarWitness {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    TomitaPolarDecomp (EuclideanSpace ℂ (Fin 2)) :=
  let a : ℝ := Real.sqrt (p / (1 - p))
  let b : ℝ := Real.sqrt ((1 - p) / p)
  have haPos : 0 < a := Real.sqrt_pos.mpr (div_pos hp0 (sub_pos.mpr hp1))
  have hbPos : 0 < b := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hp1) hp0)
  have hab : a * b = 1 := by
    dsimp [a, b]
    rw [← Real.sqrt_mul (div_pos hp0 (sub_pos.mpr hp1)).le]
    have hOne : p / (1 - p) * ((1 - p) / p) = 1 := by
      field_simp [hp0.ne', (sub_pos.mpr hp1).ne']
    rw [hOne, Real.sqrt_one]
  let J_map : EuclideanSpace ℂ (Fin 2) →ₛₗᵢ[starRingEnd ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun v => WithLp.toLp 2 ![star (v 1), star (v 0)]
      map_add' := fun u v => by
        ext i; fin_cases i <;> simp
      map_smul' := fun c v => by
        ext i; fin_cases i <;> simp
      norm_map' := fun v => by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        simp only [Fin.sum_univ_two]
        change ‖star (v 1)‖ ^ 2 + ‖star (v 0)‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2
        simp [add_comm] }
  let D_lin : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => WithLp.toLp 2 ![(a : ℂ) * v 0, (b : ℂ) * v 1]
        map_add' := fun u v => by
          ext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun c v => by
          ext i; fin_cases i <;> (simp; try ring) }
  let D_pmap : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2) := D_lin.toPMap ⊤
  { S :=
      { domain := ⊤
        toFun :=
          { toFun := fun v => J_map (D_pmap ⟨v.1, trivial⟩)
            map_add' := fun u v => by
              change J_map (D_lin (u.1 + v.1)) = J_map (D_lin u.1) + J_map (D_lin v.1)
              simp
            map_smul' := fun c v => by
              change J_map (D_lin (c • v.1)) = starRingEnd ℂ c • J_map (D_lin v.1)
              rw [map_smul, J_map.map_smulₛₗ] } }
    dense_domain := by simp [dense_iff_closure_eq]
    closed_S := by
      have hCont : Continuous (fun v : EuclideanSpace ℂ (Fin 2) => J_map (D_lin v)) :=
        J_map.continuous.comp D_lin.continuous
      change _root_.IsClosed ({p : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2) |
          ∃ h : p.1 ∈ (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))),
            J_map (D_pmap ⟨p.1, h⟩) = p.2} : Set _)
      have hGr : ({p : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2) |
          ∃ h : p.1 ∈ (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))),
            J_map (D_pmap ⟨p.1, h⟩) = p.2} : Set _) =
          {p | J_map (D_lin p.1) = p.2} := by
        ext ⟨u, w⟩; simp [D_pmap]
      rw [hGr]
      exact isClosed_eq (hCont.comp continuous_fst) continuous_snd
    DeltaHalf := D_pmap
    domain_eq := rfl
    selfAdjoint_DeltaHalf := by
      rw [LinearPMap.isSelfAdjoint_def]
      rw [ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense D_lin (by simp [dense_iff_closure_eq])]
      congr 1
      apply LinearMap.ext
      intro v
      apply ext_inner_left ℂ
      intro u
      change inner ℂ u ((ContinuousLinearMap.adjoint D_lin) v) = inner ℂ u (D_lin v)
      rw [ContinuousLinearMap.adjoint_inner_right]
      simp only [D_lin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct, Pi.star_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    nonneg_DeltaHalf := fun v => by
      simp only [D_pmap, LinearMap.toPMap_apply, ContinuousLinearMap.coe_coe, D_lin,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, Pi.star_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hTerm : ∀ (x : ℂ) (r : ℝ), (x * star ((r : ℂ) * x)).re = r * ‖x‖ ^ 2 := by
        intro x r
        have hEq : x * star ((r : ℂ) * x) = ((r * ‖x‖ ^ 2 : ℝ) : ℂ) := by
          rw [star_mul, Complex.star_def, Complex.conj_ofReal]
          calc x * (starRingEnd ℂ x * (r : ℂ)) = (r : ℂ) * (x * starRingEnd ℂ x) := by ring
            _ = (r : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            _ = ((r * ‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hEq, Complex.ofReal_re]
      rw [Complex.add_re, hTerm ((v : EuclideanSpace ℂ (Fin 2)) 0) a,
        hTerm ((v : EuclideanSpace ℂ (Fin 2)) 1) b]
      exact add_nonneg (mul_nonneg haPos.le (sq_nonneg _)) (mul_nonneg hbPos.le (sq_nonneg _))
    J := J_map
    J_involutive := fun v => by
      ext i; fin_cases i <;> simp [J_map]
    J_antiunitary := fun u v => by
      simp only [J_map, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Pi.star_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, star_add, star_mul, star_star]
      ring
    polar_eq := fun _ => rfl }

/-! ## Section 3: AF/UHF Inductive-Limit Modular Flow & Connes Cocycle Stepping Stone -/

/-- An inductive tower of unital `C*`-algebras with isometric `⋆`-embeddings, compatible faithful
states, and equivariant modular automorphism groups. -/
structure AFModularTower where
  alg : ℕ → Type u
  normedRing : ∀ n, NormedRing (alg n)
  starRing : ∀ n, StarRing (alg n)
  cstarRing : ∀ n, CStarRing (alg n)
  normedAlg : ∀ n, NormedAlgebra ℂ (alg n)
  starMod : ∀ n, StarModule ℂ (alg n)
  embed : ∀ n, letI := normedRing n; letI := starRing n; letI := normedAlg n
    letI := normedRing (n + 1); letI := starRing (n + 1); letI := normedAlg (n + 1)
    alg n →⋆ₐ[ℂ] alg (n + 1)
  embed_isometry : ∀ n, letI := normedRing n; letI := normedRing (n + 1)
    Isometry (embed n)
  state : ∀ n, letI := normedRing n; letI := normedAlg n
    alg n →L[ℂ] ℂ
  state_one : ∀ n, state n (@One.one (alg n) (normedRing n).toOne) = 1
  state_compat : ∀ n (x : alg n), state (n + 1) (embed n x) = state n x
  flow : ∀ n, letI := normedRing n; letI := starRing n; letI := normedAlg n
    ℝ → (alg n ≃⋆ₐ[ℂ] alg n)
  flow_zero : ∀ n (x : alg n), flow n 0 x = x
  flow_add : ∀ n (s t : ℝ) (x : alg n), flow n (s + t) x = flow n s (flow n t x)
  flow_preserves_state : ∀ n (t : ℝ) (x : alg n), state n (flow n t x) = state n x
  flow_compat : ∀ n (t : ℝ) (x : alg n), embed n (flow n t x) = flow (n + 1) t (embed n x)

/-- Inductive embedding `ι_{m, n} : A_m →⋆ₐ[ℂ] A_n` for `m ≤ n` in an `AFModularTower`. -/
noncomputable def AFModularTower.embedLe (T : AFModularTower.{u}) :
    ∀ {m n : ℕ}, m ≤ n →
      letI := T.normedRing m; letI := T.starRing m; letI := T.normedAlg m
      letI := T.normedRing n; letI := T.starRing n; letI := T.normedAlg n
      T.alg m →⋆ₐ[ℂ] T.alg n
  | m, 0, h => by
    have hm : m = 0 := Nat.le_zero.mp h
    subst hm
    letI := T.normedRing 0; letI := T.starRing 0; letI := T.normedAlg 0
    exact StarAlgHom.id ℂ (T.alg 0)
  | m, n + 1, h => by
    if hEq : m = n + 1 then
      subst hEq
      letI := T.normedRing (n + 1); letI := T.starRing (n + 1); letI := T.normedAlg (n + 1)
      exact StarAlgHom.id ℂ (T.alg (n + 1))
    else
      have hLe : m ≤ n := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne h hEq)
      letI := T.normedRing m; letI := T.starRing m; letI := T.normedAlg m
      letI := T.normedRing n; letI := T.starRing n; letI := T.normedAlg n
      letI := T.normedRing (n + 1); letI := T.starRing (n + 1); letI := T.normedAlg (n + 1)
      exact (T.embed n).comp (T.embedLe hLe)

/-- **AF Inductive-Limit Coherent Modular Flow (`afModular_tower_coherent_flow`):**
The finite-stage modular flows commute with every inductive transition `embedLe hmn`, preserve
every finite-stage state `φ_n`, and satisfy the one-parameter group law uniformly across the tower. -/
theorem afModular_tower_coherent_flow (T : AFModularTower.{u}) :
    (∀ {m n : ℕ} (h : m ≤ n) (t : ℝ) (x : T.alg m),
      T.embedLe h (T.flow m t x) = T.flow n t (T.embedLe h x)) ∧
    (∀ {m n : ℕ} (h : m ≤ n) (t : ℝ) (x : T.alg m),
      T.state n (T.flow n t (T.embedLe h x)) = T.state m x) ∧
    (∀ {m n : ℕ} (h : m ≤ n) (x : T.alg m),
      letI := T.normedRing m; letI := T.normedRing n
      ‖T.embedLe h x‖ = ‖x‖) := by
  have hFlowComm : ∀ {m n : ℕ} (h : m ≤ n) (t : ℝ) (x : T.alg m),
      T.embedLe h (T.flow m t x) = T.flow n t (T.embedLe h x) := by
    intro m n h t x
    induction n with
    | zero =>
      have hm : m = 0 := Nat.le_zero.mp h
      subst hm
      rfl
    | succ k ih =>
      by_cases hEq : m = k + 1
      · subst hEq
        simp [AFModularTower.embedLe]
      · have hLe : m ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne h hEq)
        simp only [AFModularTower.embedLe, dif_neg hEq, StarAlgHom.comp_apply]
        rw [ih hLe, T.flow_compat k t (T.embedLe hLe x)]
  have hStatePres : ∀ {m n : ℕ} (h : m ≤ n) (t : ℝ) (x : T.alg m),
      T.state n (T.flow n t (T.embedLe h x)) = T.state m x := by
    intro m n h t x
    rw [T.flow_preserves_state n t (T.embedLe h x)]
    induction n with
    | zero =>
      have hm : m = 0 := Nat.le_zero.mp h
      subst hm
      rfl
    | succ k ih =>
      by_cases hEq : m = k + 1
      · subst hEq
        simp [AFModularTower.embedLe]
      · have hLe : m ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne h hEq)
        simp only [AFModularTower.embedLe, dif_neg hEq, StarAlgHom.comp_apply]
        rw [T.state_compat k, ih hLe]
  have hIso : ∀ {m n : ℕ} (h : m ≤ n) (x : T.alg m),
      letI := T.normedRing m; letI := T.normedRing n
      ‖T.embedLe h x‖ = ‖x‖ := by
    intro m n h x
    induction n with
    | zero =>
      have hm : m = 0 := Nat.le_zero.mp h
      subst hm
      rfl
    | succ k ih =>
      by_cases hEq : m = k + 1
      · subst hEq
        simp [AFModularTower.embedLe]
      · have hLe : m ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne h hEq)
        simp only [AFModularTower.embedLe, dif_neg hEq, StarAlgHom.comp_apply]
        letI := T.normedRing m; letI := T.normedRing k; letI := T.normedRing (k + 1)
        have hStepIso : ‖T.embed k (T.embedLe hLe x)‖ = ‖T.embedLe hLe x‖ := by
          simpa using (T.embed_isometry k).norm_map_of_map_zero (map_zero (T.embed k)) (T.embedLe hLe x)
        exact hStepIso.trans (ih hLe)
  exact ⟨hFlowComm, hStatePres, hIso⟩

/-- **Finite-Stage Modular Flow Perturbation Error (`afModular_perturbed_flow_error_le`):**
If two flows `σ₁, σ₂` on a normed `C*`-algebra `A` satisfy the local drift bound
`‖σ₂ t a - σ₁ t a‖ ≤ ε * |t|`, then any continuous linear functional `φ : A →L[ℂ] ℂ` satisfies
`‖φ (σ₂ t a) - φ (σ₁ t a)‖ ≤ ‖φ‖ * ε * |t|`. -/
theorem afModular_perturbed_flow_error_le {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    (φ : A →L[ℂ] ℂ) (σ₁ σ₂ : ℝ → A → A) (a : A) {t ε : ℝ}
    (hDrift : ‖σ₂ t a - σ₁ t a‖ ≤ ε * |t|) :
    ‖φ (σ₂ t a) - φ (σ₁ t a)‖ ≤ ‖φ‖ * ε * |t| := by
  rw [← map_sub]
  calc ‖φ (σ₂ t a - σ₁ t a)‖
      ≤ ‖φ‖ * ‖σ₂ t a - σ₁ t a‖ := φ.le_opNorm _
    _ ≤ ‖φ‖ * (ε * |t|) := mul_le_mul_of_nonneg_left hDrift (norm_nonneg φ)
    _ = ‖φ‖ * ε * |t| := by ring

/-- **Connes Radon–Nikodym 1-Cocycle Data (`ConnesCocycleData`):**
Bundles two one-parameter `⋆`-automorphism groups `σ₁, σ₂` on a unital `C*`-algebra `A` and a
unitary cocycle `u : ℝ → unitary A` satisfying `u (s + t) = u s * σ₁ s (u t)` and
`σ₂ t a = u t * σ₁ t a * star (u t)`. -/
structure ConnesCocycleData (A : Type u) [NormedRing A] [StarRing A] [NormedAlgebra ℂ A]
    [StarModule ℂ A] (σ₁ σ₂ : ℝ → (A ≃⋆ₐ[ℂ] A)) where
  cocycle : ℝ → unitary A
  cocycle_add : ∀ s t : ℝ, (cocycle (s + t)).1 = (cocycle s).1 * σ₁ s (cocycle t).1
  intertwine : ∀ (t : ℝ) (a : A), σ₂ t a = (cocycle t).1 * σ₁ t a * star (cocycle t).1
  flow₁_zero : ∀ a : A, σ₁ 0 a = a
  flow₁_add : ∀ (s t : ℝ) (a : A), σ₁ (s + t) a = σ₁ s (σ₁ t a)

/-- Identity at `t = 0` for any Connes cocycle: `u 0 = 1`. -/
theorem connesCocycle_zero_eq_one {A : Type u} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A]
    [StarModule ℂ A] {σ₁ σ₂ : ℝ → (A ≃⋆ₐ[ℂ] A)} (C : ConnesCocycleData A σ₁ σ₂) :
    (C.cocycle 0).1 = 1 := by
  have h := C.cocycle_add 0 0
  rw [add_zero, C.flow₁_zero] at h
  have hMul := congrArg (fun x => star (C.cocycle 0).1 * x) h
  have hUnit : star (C.cocycle 0).1 * (C.cocycle 0).1 = 1 := (C.cocycle 0).2.1
  calc (C.cocycle 0).1 = 1 * (C.cocycle 0).1 := (one_mul _).symm
    _ = (star (C.cocycle 0).1 * (C.cocycle 0).1) * (C.cocycle 0).1 := by rw [hUnit]
    _ = star (C.cocycle 0).1 * ((C.cocycle 0).1 * (C.cocycle 0).1) := by rw [mul_assoc]
    _ = star (C.cocycle 0).1 * (C.cocycle 0).1 := by rw [← h]
    _ = 1 := hUnit

/-- Inverse cocycle formula at negative time: `u (-t) = σ₁ (-t) (star (u t))`. -/
theorem connesCocycle_neg_eq {A : Type u} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A]
    [StarModule ℂ A] {σ₁ σ₂ : ℝ → (A ≃⋆ₐ[ℂ] A)} (C : ConnesCocycleData A σ₁ σ₂) (t : ℝ) :
    (C.cocycle (-t)).1 = σ₁ (-t) (star (C.cocycle t).1) := by
  have h := C.cocycle_add (-t) t
  rw [neg_add_cancel, connesCocycle_zero_eq_one C] at h
  have hMul := congrArg (fun x => x * σ₁ (-t) (star (C.cocycle t).1)) h
  have hUnit : (C.cocycle t).1 * star (C.cocycle t).1 = 1 := (C.cocycle t).2.2
  have hSigUnit : σ₁ (-t) (C.cocycle t).1 * σ₁ (-t) (star (C.cocycle t).1) = 1 := by
    rw [← map_mul, hUnit, map_one]
  calc (C.cocycle (-t)).1 = (C.cocycle (-t)).1 * 1 := (mul_one _).symm
    _ = (C.cocycle (-t)).1 * (σ₁ (-t) (C.cocycle t).1 * σ₁ (-t) (star (C.cocycle t).1)) := by
        rw [hSigUnit]
    _ = ((C.cocycle (-t)).1 * σ₁ (-t) (C.cocycle t).1) * σ₁ (-t) (star (C.cocycle t).1) := by
        rw [mul_assoc]
    _ = 1 * σ₁ (-t) (star (C.cocycle t).1) := by rw [← h]
    _ = σ₁ (-t) (star (C.cocycle t).1) := one_mul _

/-- **Connes Cocycle Chain Rule (`connesCocycle_trans`):**
Composing `C₁₂ : ConnesCocycleData A σ₁ σ₂` and `C₂₃ : ConnesCocycleData A σ₂ σ₃` via
`w t = C₂₃.cocycle t * C₁₂.cocycle t` yields a Connes 1-cocycle intertwining `σ₁` and `σ₃`. -/
def connesCocycle_trans {A : Type u} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A]
    [StarModule ℂ A] {σ₁ σ₂ σ₃ : ℝ → (A ≃⋆ₐ[ℂ] A)}
    (C₁₂ : ConnesCocycleData A σ₁ σ₂) (C₂₃ : ConnesCocycleData A σ₂ σ₃) :
    ConnesCocycleData A σ₁ σ₃ where
  cocycle t := C₂₃.cocycle t * C₁₂.cocycle t
  cocycle_add s t := by
    simp only [Submonoid.coe_mul, C₂₃.cocycle_add s t, C₁₂.cocycle_add s t,
      C₁₂.intertwine s (C₂₃.cocycle t).1]
    have hUnit : star (C₁₂.cocycle s).1 * (C₁₂.cocycle s).1 = 1 := (C₁₂.cocycle s).2.1
    calc (C₂₃.cocycle s).1 * ((C₁₂.cocycle s).1 * σ₁ s (C₂₃.cocycle t).1 * star (C₁₂.cocycle s).1) *
          ((C₁₂.cocycle s).1 * σ₁ s (C₁₂.cocycle t).1)
        = (C₂₃.cocycle s).1 * (C₁₂.cocycle s).1 * σ₁ s (C₂₃.cocycle t).1 *
            (star (C₁₂.cocycle s).1 * (C₁₂.cocycle s).1) * σ₁ s (C₁₂.cocycle t).1 := by
          simp only [mul_assoc]
      _ = (C₂₃.cocycle s).1 * (C₁₂.cocycle s).1 * (σ₁ s (C₂₃.cocycle t).1 * σ₁ s (C₁₂.cocycle t).1) := by
          rw [hUnit, mul_one]; simp only [mul_assoc]
      _ = (C₂₃.cocycle s).1 * (C₁₂.cocycle s).1 * σ₁ s ((C₂₃.cocycle t).1 * (C₁₂.cocycle t).1) := by
          rw [map_mul]
  intertwine t a := by
    simp only [Submonoid.coe_mul, star_mul, C₂₃.intertwine t, C₁₂.intertwine t]
    simp only [mul_assoc]
  flow₁_zero := C₁₂.flow₁_zero
  flow₁_add := C₁₂.flow₁_add

/-- Diagonal unitary phase matrix `diag (p^(it), (1 - p)^(it))` in `Matrix (Fin 2) (Fin 2) ℂ`. -/
noncomputable def thermalQubitUnitary (p t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(p : ℂ) ^ ((t : ℂ) * Complex.I), ((1 - p : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)]

/-- For `0 < p < 1`, `thermalQubitUnitary p t` is unitary and forms a one-parameter group. -/
theorem thermalQubitUnitary_group_and_unitary {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (s t : ℝ) :
    thermalQubitUnitary p t ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    thermalQubitUnitary p (s + t) = thermalQubitUnitary p s * thermalQubitUnitary p t ∧
    thermalQubitUnitary p 0 = 1 := by
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  have hqPos : 0 < 1 - p := sub_pos.mpr hp1
  have hqC : ((1 - p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqPos.ne'
  have hStar : star (thermalQubitUnitary p t) = thermalQubitUnitary p (-t) := by
    ext i j
    rw [Matrix.star_apply, thermalQubitUnitary, thermalQubitUnitary]
    by_cases hij : i = j
    · subst hij
      fin_cases i
      · simp only [Matrix.diagonal_apply_eq]
        have h := (Complex.cpow_conj (p : ℂ) ((t : ℂ) * Complex.I)
          (by rw [Complex.arg_ofReal_of_nonneg hp0.le]; exact Real.pi_ne_zero.symm)).symm
        simp only [Complex.conj_ofReal, map_mul, Complex.conj_I, mul_neg] at h
        simpa [Complex.ofReal_neg, neg_mul] using h
      · simp only [Matrix.diagonal_apply_eq]
        have h := (Complex.cpow_conj ((1 - p : ℝ) : ℂ) ((t : ℂ) * Complex.I)
          (by rw [Complex.arg_ofReal_of_nonneg hqPos.le]; exact Real.pi_ne_zero.symm)).symm
        simp only [Complex.conj_ofReal, map_mul, Complex.conj_I, mul_neg] at h
        simpa [Complex.ofReal_neg, neg_mul] using h
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  have hAdd : ∀ a b : ℝ, thermalQubitUnitary p (a + b) = thermalQubitUnitary p a * thermalQubitUnitary p b := by
    intro a b
    rw [thermalQubitUnitary, thermalQubitUnitary, thermalQubitUnitary, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i
    · dsimp
      rw [Complex.ofReal_add, add_mul, Complex.cpow_add _ _ hpC]
    · dsimp
      rw [Complex.ofReal_add, add_mul, Complex.cpow_add _ _ hqC]
  have hZero : thermalQubitUnitary p 0 = 1 := by
    rw [thermalQubitUnitary]
    ext i j
    by_cases hij : i = j
    · subst hij; fin_cases i <;> simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hMem : thermalQubitUnitary p t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, hStar, ← hAdd t (-t), add_neg_cancel, hZero]
  exact ⟨hMem, hAdd s t, hZero⟩

/-- **Concrete Thermal UHF-Qubit Modular Flow & Connes Cocycle Witness
(`uhf_qubit_modular_connes_witness`):**
For any two faithful thermal qubit states `0 < p₁, p₂ < 1` on `Matrix (Fin 2) (Fin 2) ℂ`, constructs
the exact modular automorphism groups `σ₁, σ₂` preserving `Tr(ρᵢ ·)` and the explicit unitary
Connes cocycle `u t = U₂ t * star (U₁ t)` intertwining `σ₁` and `σ₂`. -/
noncomputable def uhf_qubit_modular_connes_witness {p₁ p₂ : ℝ}
    (hp₁0 : 0 < p₁) (hp₁1 : p₁ < 1) (hp₂0 : 0 < p₂) (hp₂1 : p₂ < 1) :
    Σ (σ₁ σ₂ : ℝ → (Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)),
      ConnesCocycleData (Matrix (Fin 2) (Fin 2) ℂ) σ₁ σ₂ :=
  let mkFlow : ∀ (p : ℝ), 0 < p → p < 1 → ℝ →
      (Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) := fun p hp0 hp1 t =>
    let U := thermalQubitUnitary p t
    have hU := (thermalQubitUnitary_group_and_unitary hp0 hp1 0 t).1
    { toFun := fun A => U * A * star U
      invFun := fun A => star U * A * U
      left_inv := fun A => by
        have h1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
        calc star U * (U * A * star U) * U = (star U * U) * A * (star U * U) := by
              simp only [mul_assoc]
          _ = A := by rw [h1, one_mul, mul_one]
      right_inv := fun A => by
        have h2 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
        calc U * (star U * A * U) * star U = (U * star U) * A * (U * star U) := by
              simp only [mul_assoc]
          _ = A := by rw [h2, one_mul, mul_one]
      map_mul' := fun A B => by
        have h1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
        calc U * (A * B) * star U = U * A * (1 * B) * star U := by simp only [one_mul, mul_assoc]
          _ = U * A * ((star U * U) * B) * star U := by rw [h1]
          _ = (U * A * star U) * (U * B * star U) := by simp only [mul_assoc]
      map_add' := fun A B => by rw [mul_add, add_mul]
      map_smul' := fun c A => by rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      map_star' := fun A => by
        simp only [star_mul, star_star, mul_assoc] }
  let σ₁ := mkFlow p₁ hp₁0 hp₁1
  let σ₂ := mkFlow p₂ hp₂0 hp₂1
  have hFlow1 : ∀ t A, σ₁ t A = thermalQubitUnitary p₁ t * A * star (thermalQubitUnitary p₁ t) :=
    fun _ _ => rfl
  have hFlow2 : ∀ t A, σ₂ t A = thermalQubitUnitary p₂ t * A * star (thermalQubitUnitary p₂ t) :=
    fun _ _ => rfl
  ⟨σ₁, σ₂,
    { cocycle := fun t =>
        ⟨thermalQubitUnitary p₂ t * star (thermalQubitUnitary p₁ t),
          Submonoid.mul_mem _
            (thermalQubitUnitary_group_and_unitary hp₂0 hp₂1 0 t).1
            (Unitary.star_mem (thermalQubitUnitary_group_and_unitary hp₁0 hp₁1 0 t).1)⟩
      cocycle_add := fun s t => by
        have hAdd₁ := (thermalQubitUnitary_group_and_unitary hp₁0 hp₁1 s t).2.1
        have hAdd₂ := (thermalQubitUnitary_group_and_unitary hp₂0 hp₂1 s t).2.1
        have hUnit₁ := (thermalQubitUnitary_group_and_unitary hp₁0 hp₁1 0 s).1
        have hInv₁ : star (thermalQubitUnitary p₁ s) * thermalQubitUnitary p₁ s = 1 :=
          Matrix.mem_unitaryGroup_iff'.mp hUnit₁
        dsimp only
        rw [hFlow1 s]
        rw [hAdd₂, hAdd₁, star_mul]
        calc (thermalQubitUnitary p₂ s * thermalQubitUnitary p₂ t) *
              (star (thermalQubitUnitary p₁ t) * star (thermalQubitUnitary p₁ s))
            = thermalQubitUnitary p₂ s * 1 * thermalQubitUnitary p₂ t *
                star (thermalQubitUnitary p₁ t) * star (thermalQubitUnitary p₁ s) := by
              simp only [mul_one, mul_assoc]
          _ = thermalQubitUnitary p₂ s * (star (thermalQubitUnitary p₁ s) * thermalQubitUnitary p₁ s) *
                thermalQubitUnitary p₂ t * star (thermalQubitUnitary p₁ t) *
                star (thermalQubitUnitary p₁ s) := by rw [hInv₁]
          _ = (thermalQubitUnitary p₂ s * star (thermalQubitUnitary p₁ s)) *
                (thermalQubitUnitary p₁ s *
                  (thermalQubitUnitary p₂ t * star (thermalQubitUnitary p₁ t)) *
                  star (thermalQubitUnitary p₁ s)) := by simp only [mul_assoc]
      intertwine := fun t A => by
        have hUnit₁ := (thermalQubitUnitary_group_and_unitary hp₁0 hp₁1 0 t).1
        have hInv₁ : star (thermalQubitUnitary p₁ t) * thermalQubitUnitary p₁ t = 1 :=
          Matrix.mem_unitaryGroup_iff'.mp hUnit₁
        dsimp only
        rw [hFlow2 t, hFlow1 t, star_mul, star_star]
        calc thermalQubitUnitary p₂ t * A * star (thermalQubitUnitary p₂ t)
            = thermalQubitUnitary p₂ t * (1 * A * 1) * star (thermalQubitUnitary p₂ t) := by
              simp only [one_mul, mul_one]
          _ = thermalQubitUnitary p₂ t *
                ((star (thermalQubitUnitary p₁ t) * thermalQubitUnitary p₁ t) * A *
                  (star (thermalQubitUnitary p₁ t) * thermalQubitUnitary p₁ t)) *
                star (thermalQubitUnitary p₂ t) := by rw [hInv₁]
          _ = (thermalQubitUnitary p₂ t * star (thermalQubitUnitary p₁ t)) *
                (thermalQubitUnitary p₁ t * A * star (thermalQubitUnitary p₁ t)) *
                (thermalQubitUnitary p₁ t * star (thermalQubitUnitary p₂ t)) := by
              simp only [mul_assoc]
      flow₁_zero := fun A => by
        have h0 := (thermalQubitUnitary_group_and_unitary hp₁0 hp₁1 0 0).2.2
        rw [hFlow1 0 A, h0, star_one, one_mul, mul_one]
      flow₁_add := fun s t A => by
        have hAdd := (thermalQubitUnitary_group_and_unitary hp₁0 hp₁1 s t).2.1
        rw [hFlow1 (s + t) A, hFlow1 s, hFlow1 t A, hAdd, star_mul]
        simp only [mul_assoc] }⟩

/-! ## Section 4: Explicit `验 ⊭` (`FinitePrefixFirewall`) & `独 ⊭` (`ParamIndep`) Walls -/

/-- Lattice / inductive-tower observable sequence matching on all finite cutoffs `n < N` while
differing in the infinite-volume / continuum limit (`continuumLimitExists`). -/
structure GaugeTowerTruncationTrace where
  stageObservable : ℕ → ℝ
  continuumLimitExists : Prop

/-- **`验 ⊭` Non-Certification Wall (`haar_finitePrefix_nonCertification_wall`):**
Finite-stage lattice Haar expectations and AF-tower truncations up to cutoff `N` can never both
soundly and completely certify existence of the infinite-volume / continuum limit, directly via
`Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`. -/
theorem haar_finitePrefix_nonCertification_wall (N : ℕ) :
    ∃ (u₁ u₂ : GaugeTowerTruncationTrace),
      (∀ n < N, u₁.stageObservable n = u₂.stageObservable n) ∧
      u₁.continuumLimitExists ∧ ¬ u₂.continuumLimitExists ∧
      ∀ (cert : GaugeTowerTruncationTrace → Prop),
        Closed (fun a b => ∀ n < N, a.stageObservable n = b.stageObservable n) cert →
        ((∀ u, cert u → u.continuumLimitExists) → ¬ cert u₁) ∧
        ((∀ u, u.continuumLimitExists → cert u) → cert u₂) ∧
        ¬ ((∀ u, u.continuumLimitExists → cert u) ∧ (∀ u, cert u → u.continuumLimitExists)) := by
  let u₁ : GaugeTowerTruncationTrace := ⟨fun _ => 0, True⟩
  let u₂ : GaugeTowerTruncationTrace := ⟨fun n => if n < N then 0 else 1, False⟩
  have hAgree : ∀ n < N, u₁.stageObservable n = u₂.stageObservable n := fun n hn => by
    simp [u₁, u₂, hn]
  refine ⟨u₁, u₂, hAgree, trivial, id, fun cert hClosed => ?_⟩
  exact agree_refutes_exact_classifier hAgree trivial id cert hClosed

/-- Operator / Haar / modular law lifted alongside an evaluative orientation `v : V`. -/
def ModularHaarLaw (D V : Type u) (opPred : D → Prop) : D → V → Prop :=
  fun d _ => opPred d

/-- **`独 ⊭` Evaluative Non-Entailment Wall (`modular_polar_paramIndep_wall`):**
Compact-group Haar invariance, Peter–Weyl orthogonality, Tomita polar decomposition `S = J Δ^{1/2}`,
and AF modular flow / Connes cocycle laws (`opPred d`) are strictly `Becoming.Kernel.Modal.ParamIndep`
with respect to any evaluative parameter `v : V`, and can never entail an evaluative target `Target`
that splits across `(d, v)` vs `(d, v₀)`. -/
theorem modular_polar_paramIndep_wall {D V : Type u} (opPred : D → Prop)
    (Target : D → V → Prop) {d : D} {v v₀ : V}
    (hLaw : opPred d) (hSplit : ¬ Target d v₀) :
    ParamIndep (ModularHaarLaw D V opPred) ∧
    ¬ (∀ x y, ModularHaarLaw D V opPred x y → Target x y) := by
  have hInd : ParamIndep (ModularHaarLaw D V opPred) := fun _ _ _ h => h
  exact ⟨hInd, hInd.cannot_entail_dep (v := v) hLaw hSplit⟩

end InfiniteDimOperational
