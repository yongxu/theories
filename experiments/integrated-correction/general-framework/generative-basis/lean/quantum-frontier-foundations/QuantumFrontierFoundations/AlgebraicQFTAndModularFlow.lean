import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import InfiniteDimOperational.InfiniteDimNoBroadcasting
import QuantumDeepFoundations.SpatialCollapseAndMicrocausality
import UmegakiDPI.Core

/-!
# Algebraic QFT, Type III No-Trace Obstruction & Modular Flow / Unruh Bridge

Pillar 2A/2B of `QuantumFrontierFoundations` (Row `CFP8`) under **Seeing the Way (`见道`)**.
Advances `CFP7` (`SpatialCollapseAndMicrocausality`) and `WH1` (`InfiniteDimOperational`) from
finite-dimensional matrix `StarSubalgebra` microcausality to infinite-dimensional
`VonNeumannAlgebra H` Haag–Kastler nets, Murray–von Neumann / Type III no-finite-trace
obstructions, and algebraic modular flow / KMS / Bisognano–Wichmann Unruh thermodynamics:

1. **Infinite-Dimensional Haag–Kastler `VonNeumannMicrocausalityNet`:**
   - Assigns a concrete `VonNeumannAlgebra H` (`alg R`, satisfying `centralizer_centralizer`)
     to each causal region `R : Reg` with isotony (`(alg R₁).toStarSubalgebra ≤ (alg R₂).toStarSubalgebra`)
     and symmetric irreflexive `Spacelike` commutation via Mathlib's `Set.centralizer`.
   - Lifts local unitary conjugations (`u * b * star u`) and finite-rank local Kraus channels
     (`HilbertKrausChannel` → `UnitalPositiveMap`, `PositiveUnitMap`, `CompletelyPositiveMap`)
     localized in `net.alg R₁`, proving exact algebraic spacelike no-signaling
     (`vnNet_unitary_no_signaling`, `vnNet_kraus_no_signaling`) and refuting instantaneous
     spacelike collapse signaling (`vnNet_no_instantaneous_spacelike_collapse_signaling`).
   - Constructs the concrete infinite-dimensional bipartite net `l2CompositeMicrocausalityNet`
     on `L2Composite = lp (fun _ : ℕ => ℓ²(ℕ, ℂ)) 2` (`l2LeftVN`, `l2RightVN`) and bridges both
     to `WH1` (`cstar_unital_positive_baseDist_dpi`) and finite-dimensional
     `QuantumDeepFoundations.MicrocausalityNet` (`finiteMicrocausalityNet_to_vonNeumann`).
2. **Type III / Infinite Factor No-Trace Obstruction vs. `WH1` Operational Survival:**
   - Formalizes `FaithfulFiniteTrace M` and Murray–von Neumann halving / infinite isometry splits
     (`HasTwoSelfOrthogonalIsometries M`, `HasInfiniteIsometrySplit M`).
   - Proves the sharp **Type III / Infinite Factor No-Finite-Trace Theorem**
     (`typeIII_no_faithful_finite_trace`): any `VonNeumannAlgebra H` admitting two mutually
     orthogonal isometries equivalent to `1` (`v₁, v₂ ∈ M`, `star v₁ * v₁ = 1`,
     `star v₂ * v₂ = 1`, `star v₁ * v₂ = 0`) admits NO faithful finite tracial state.
   - Exhibits concrete infinite-dimensional witnesses via `evenShift` and `oddShift` on
     `ℓ²(ℕ, ℂ)` (`boundedOpL2_hasTwoSelfOrthogonalIsometries`, `l2LeftVN_no_faithful_finite_trace`),
     contrasted with (i) Type I finite-matrix `DensityState` / `EuclideanSpace` trace survival
     (`typeI_density_admits_faithful_trace`), and (ii) `WH1` (`OperationalSpace` /
     `InfiniteDimOperational`) `baseDist` monotonicity which survives on `M.toStarSubalgebra` and
     `B(H)` without any density matrix trace (`typeIII_operational_dpi_survives`).
3. **Modular Flow, KMS Thermal Condition & Bisognano–Wichmann / Unruh Bridge:**
   - Defines complex-time algebraic modular flow `cstarFlow K z a = exp(i z K) a exp(-i z K)` on
     any `CStarAlgebra A` (unitary `StarAlgEquiv` at real `t : ℝ`, entire analytic strip
     `Differentiable ℂ`) and `matrixFlow K z a` on `Matrix n n ℂ`, together with `IsKMSState`.
   - Proves `cstar_gibbs_satisfies_kms` and `modular_automorphism_satisfies_kms` (every full-rank
     `IsPosDef` finite `DensityState n` satisfies the modular KMS condition at `β = 1` under
     `K_mod = -log ρ`).
   - Proves the **Bisognano–Wichmann / Unruh Temperature Bridge**
     (`bisognano_wichmann_unruh_kms_temperature`): when wedge modular generator `K_wedge` aligns
     with Rindler boost generator `H_boost` scaled by `2π / a` (`a > 0`), the `β = 1` modular
     KMS state satisfies the KMS condition for `H_boost` at `β_Rindler = 2π / a` (Unruh
     temperature `T_Unruh = a / (2π)`), instantiated on `rindlerUnruhGibbsState`.
   - Proves the sharp **Countermodel Wall** (`unruh_shift_countermodel_wall_misaligned_boost`):
     using `BellBlindness.bellPhiPlus` and `partialTraceB_bellPhiPlus`, trace-splitting a pure
     entangled Bell pair yields a maximally mixed marginal that FAILS the Unruh KMS condition at
     `β = 2π / a` when boost-to-modular generator alignment fails.

**Explicit Scope, Limitations & What Is Not Proved (Rule 2):**
- **Open Mathematical Problem (Not Proved):** Existence of interacting 4D constructive Yang–Mills
  quantum field theory and non-trivial 4D interacting Haag–Kastler local nets remain open problems
  in mathematical physics and are NOT proved here.
- **Mathlib Infrastructure Boundary:** General unbounded Tomita–Takesaki modular operators
  (`Δ^{it}`, modular conjugation `J`) and Murray–von Neumann Type I/II/III factor classification
  are not yet constructed in Mathlib; modular flow here is formalized for bounded self-adjoint
  generators on `CStarAlgebra` / `VonNeumannAlgebra.toStarSubalgebra` and full-rank finite-dimensional
  `DensityState` / hyperfinite slices.
- **Model–World & Is–Ought Non-Entailments:** Finite experimental prefixes never certify eternal
  microcausality or Bisognano–Wichmann alignment (`验 ⊭`), and descriptive AQFT/KMS dynamics never
  entail normative orientation (`独 ⊭`). All declarations are named and non-private, avoid
  `UniversalKernel` imports, and depend only on Lean's three standard foundational axioms via Mathlib.
-/

namespace QuantumFrontierFoundations

open scoped BigOperators ENNReal NNReal Matrix
open InfiniteDimOperational
open OperationalSpace
open OperationalSpace.InfiniteDim
open QuantumOperatorLayer
open QuantumDeepFoundations

/-! ## Section 1: Concrete `VonNeumannAlgebra` Constructors & Haag–Kastler Net -/

/-- The commutant `(s ∪ star s).centralizer` of any operator set `s : Set (H →L[ℂ] H)`,
packaged directly as a concrete `VonNeumannAlgebra H` via `Set.centralizer_centralizer_centralizer`. -/
noncomputable def vonNeumannCentralizer {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (s : Set (H →L[ℂ] H)) :
    VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ s
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer (StarSubalgebra.centralizer ℂ s : Set (H →L[ℂ] H))) =
      (StarSubalgebra.centralizer ℂ s : Set (H →L[ℂ] H))
    simp

/-- The full algebra `B(H) = (H →L[ℂ] H)` as a concrete `VonNeumannAlgebra H`. -/
noncomputable def topVonNeumannAlgebra (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : VonNeumannAlgebra H where
  toStarSubalgebra := ⊤
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer ((⊤ : StarSubalgebra ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H))) =
      ((⊤ : StarSubalgebra ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H))
    rw [StarSubalgebra.coe_top]
    ext x
    refine ⟨fun _ => Set.mem_univ x, fun _ y hy => ?_⟩
    exact (hy x (Set.mem_univ x)).symm

theorem topVonNeumannAlgebra_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (a : H →L[ℂ] H) :
    a ∈ topVonNeumannAlgebra H :=
  @id (a ∈ topVonNeumannAlgebra H) (Set.mem_univ a)

theorem vonNeumann_isClosed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) :
    IsClosed (M : Set (H →L[ℂ] H)) := by
  rw [← M.centralizer_centralizer]
  exact Set.isClosed_centralizer _

/-- Every concrete `VonNeumannAlgebra H` is a norm-closed `C*`-subalgebra of `H →L[ℂ] H`. -/
@[implicit_reducible]
noncomputable def vonNeumannCStarAlgebra {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) :
    CStarAlgebra M.toStarSubalgebra :=
  StarSubalgebra.cstarAlgebra M.toStarSubalgebra (h_closed := vonNeumann_isClosed M)

set_option genSizeOfSpec false in
/-- **Infinite-Dimensional Haag–Kastler Net (`VonNeumannMicrocausalityNet`):**
Assigns a concrete `VonNeumannAlgebra H` to each causal spacetime region `R : Reg` with
isotony (`(alg R₁).toStarSubalgebra ≤ (alg R₂).toStarSubalgebra`) and symmetric irreflexive
`Spacelike` commutation via Mathlib's `Set.centralizer`. -/
structure VonNeumannMicrocausalityNet (Reg : Type*) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  leRegion : Reg → Reg → Prop
  leRegion_refl : ∀ R, leRegion R R
  leRegion_trans : ∀ {R₁ R₂ R₃}, leRegion R₁ R₂ → leRegion R₂ R₃ → leRegion R₁ R₃
  Spacelike : Reg → Reg → Prop
  spacelike_symm : ∀ {R₁ R₂}, Spacelike R₁ R₂ → Spacelike R₂ R₁
  spacelike_irrefl : ∀ R, ¬ Spacelike R R
  spacelike_mono : ∀ {R₁ R₁' R₂ R₂'},
    leRegion R₁' R₁ → leRegion R₂' R₂ → Spacelike R₁ R₂ → Spacelike R₁' R₂'
  alg : Reg → VonNeumannAlgebra H
  isotone : ∀ {R₁ R₂}, leRegion R₁ R₂ → (alg R₁).toStarSubalgebra ≤ (alg R₂).toStarSubalgebra
  microcausal : ∀ {R₁ R₂}, Spacelike R₁ R₂ →
    (alg R₁ : Set (H →L[ℂ] H)) ⊆ Set.centralizer (alg R₂ : Set (H →L[ℂ] H))

theorem vnNet_comm_of_spacelike {Reg H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (net : VonNeumannMicrocausalityNet Reg H) {R₁ R₂ : Reg}
    (hSpace : net.Spacelike R₁ R₂) {a b : H →L[ℂ] H}
    (ha : a ∈ net.alg R₁) (hb : b ∈ net.alg R₂) :
    a * b = b * a :=
  (net.microcausal hSpace ha b hb).symm

theorem vnNet_alg_le_commutant {Reg H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (net : VonNeumannMicrocausalityNet Reg H) {R₁ R₂ : Reg}
    (hSpace : net.Spacelike R₁ R₂) :
    net.alg R₁ ≤ (net.alg R₂).commutant := by
  intro a ha
  rw [VonNeumannAlgebra.mem_commutant_iff]
  intro b hb
  exact (vnNet_comm_of_spacelike net hSpace ha hb).symm

theorem vnNet_unitary_heisenberg_eq {Reg H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (net : VonNeumannMicrocausalityNet Reg H) {R₁ R₂ : Reg}
    (hSpace : net.Spacelike R₁ R₂) {u b : H →L[ℂ] H}
    (hu : u ∈ net.alg R₁) (hu_unit : u * star u = 1) (hb : b ∈ net.alg R₂) :
    u * b * star u = b := by
  have hcomm : u * b = b * u := vnNet_comm_of_spacelike net hSpace hu hb
  rw [hcomm, mul_assoc, hu_unit, mul_one]

theorem vnNet_unitary_adjoint_eq {Reg H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (net : VonNeumannMicrocausalityNet Reg H) {R₁ R₂ : Reg}
    (hSpace : net.Spacelike R₁ R₂) {u b : H →L[ℂ] H}
    (hu : u ∈ net.alg R₁) (hu_iso : star u * u = 1) (hb : b ∈ net.alg R₂) :
    star u * b * u = b := by
  have hsu : star u ∈ net.alg R₁ := star_mem hu
  have hcomm : star u * b = b * star u := vnNet_comm_of_spacelike net hSpace hsu hb
  rw [hcomm, mul_assoc, hu_iso, mul_one]

/-- **Exact Algebraic Unitary No-Signaling (`vnNet_unitary_no_signaling`):**
For any spacelike regions `R₁, R₂`, any local unitary conjugation `u * b * star u` with
`u ∈ net.alg R₁` leaves every algebraic/normal functional `ω : (H →L[ℂ] H) →L[ℂ] ℂ`
expectation on `b ∈ net.alg R₂` identically invariant. -/
theorem vnNet_unitary_no_signaling {Reg H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (net : VonNeumannMicrocausalityNet Reg H) {R₁ R₂ : Reg}
    (hSpace : net.Spacelike R₁ R₂) {u b : H →L[ℂ] H}
    (hu : u ∈ net.alg R₁) (hu_unit : u * star u = 1) (hb : b ∈ net.alg R₂)
    (ω : (H →L[ℂ] H) →L[ℂ] ℂ) :
    ω (u * b * star u) = ω b := by
  rw [vnNet_unitary_heisenberg_eq net hSpace hu hu_unit hb]

set_option genSizeOfSpec false in
/-- Finite-rank Kraus channel on `B(H) = (H →L[ℂ] H)` with `∑ k, star (kraus k) * kraus k = 1`. -/
structure HilbertKrausChannel (ι : Type*) [Fintype ι] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  kraus : ι → (H →L[ℂ] H)
  tp : ∑ k : ι, star (kraus k) * kraus k = 1

/-- Heisenberg-picture adjoint action `b ↦ ∑ k, star (kraus k) * b * kraus k` on `B(H)`. -/
noncomputable def HilbertKrausChannel.adjoint {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Φ : HilbertKrausChannel ι H) (b : H →L[ℂ] H) : H →L[ℂ] H :=
  ∑ k : ι, star (Φ.kraus k) * b * Φ.kraus k

theorem HilbertKrausChannel.adjoint_one {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Φ : HilbertKrausChannel ι H) :
    Φ.adjoint 1 = 1 := by
  unfold HilbertKrausChannel.adjoint
  simp only [mul_one, Φ.tp]

theorem HilbertKrausChannel.adjoint_nonneg {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Φ : HilbertKrausChannel ι H) {b : H →L[ℂ] H} (hb : IsCStarNonneg b) :
    IsCStarNonneg (Φ.adjoint b) := by
  obtain ⟨c, rfl⟩ := (isCStarNonneg_iff_exists_star_mul_self b).mp hb
  unfold HilbertKrausChannel.adjoint
  refine Finset.sum_induction _ (fun x => IsCStarNonneg x)
    (fun _ _ hx hy => isCStarNonneg_add hx hy) isCStarNonneg_zero fun k _ => ?_
  have hterm : star (Φ.kraus k) * (star c * c) * Φ.kraus k =
      star (c * Φ.kraus k) * (c * Φ.kraus k) := by
    simp only [star_mul, mul_assoc]
  rw [hterm]
  exact isCStarNonneg_star_mul_self (c * Φ.kraus k)

/-- Bounded `ℂ`-linear Heisenberg-picture map `Φ.adjoint` on `H →L[ℂ] H`. -/
noncomputable def HilbertKrausChannel.adjointCLM {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Φ : HilbertKrausChannel ι H) : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun := Φ.adjoint
      map_add' := fun a b => by
        simp only [HilbertKrausChannel.adjoint, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [HilbertKrausChannel.adjoint, mul_smul_comm, smul_mul_assoc,
          Finset.smul_sum, RingHom.id_apply] }
    (∑ k : ι, ‖Φ.kraus k‖ ^ 2)
    (fun b => by
      change ‖Φ.adjoint b‖ ≤ (∑ k : ι, ‖Φ.kraus k‖ ^ 2) * ‖b‖
      unfold HilbertKrausChannel.adjoint
      calc ‖∑ k : ι, star (Φ.kraus k) * b * Φ.kraus k‖
          ≤ ∑ k : ι, ‖star (Φ.kraus k) * b * Φ.kraus k‖ := norm_sum_le _ _
        _ ≤ ∑ k : ι, ‖Φ.kraus k‖ ^ 2 * ‖b‖ := by
            refine Finset.sum_le_sum fun k _ => ?_
            calc ‖star (Φ.kraus k) * b * Φ.kraus k‖
                ≤ ‖star (Φ.kraus k) * b‖ * ‖Φ.kraus k‖ := norm_mul_le _ _
              _ ≤ (‖star (Φ.kraus k)‖ * ‖b‖) * ‖Φ.kraus k‖ :=
                  mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
              _ = ‖Φ.kraus k‖ ^ 2 * ‖b‖ := by
                  rw [norm_star]; ring
        _ = (∑ k : ι, ‖Φ.kraus k‖ ^ 2) * ‖b‖ := (Finset.sum_mul _ _ _).symm)

/-- Heisenberg-picture `UnitalPositiveMap` of a `HilbertKrausChannel` on `B(H)`. -/
noncomputable def HilbertKrausChannel.heisenbergUnitMap {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Φ : HilbertKrausChannel ι H) :
    UnitalPositiveMap (H →L[ℂ] H) (H →L[ℂ] H) where
  toCLM := Φ.adjointCLM
  map_one := Φ.adjoint_one
  map_nonneg _ hb := Φ.adjoint_nonneg hb

/-- Schrödinger-picture `PositiveUnitMap` on `cstarBaseNormSpace (H →L[ℂ] H)` obtained by
pulling states back along `Φ.heisenbergUnitMap`. -/
noncomputable def HilbertKrausChannel.schrodingerUnitMap {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Φ : HilbertKrausChannel ι H) :
    PositiveUnitMap (cstarBaseNormSpace (H →L[ℂ] H)) (cstarBaseNormSpace (H →L[ℂ] H)) :=
  Φ.heisenbergUnitMap.pullbackUnitMap

theorem cstarMatrix_sum_apply {m n A ι : Type*} [AddCommMonoid A]
    (s : Finset ι) (f : ι → CStarMatrix m n A) (i : m) (j : n) :
    (∑ k ∈ s, f k) i j = ∑ k ∈ s, f k i j := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, CStarMatrix.add_apply, ih]

/-- Every `HilbertKrausChannel` induces a Mathlib `CompletelyPositiveMap` on `H →L[ℂ] H`
under the `CStarAlgebra.spectralOrder`. -/
noncomputable def HilbertKrausChannel.toCompletelyPositiveMap {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Φ : HilbertKrausChannel ι H)
    [PartialOrder (H →L[ℂ] H)] [StarOrderedRing (H →L[ℂ] H)] :
    CompletelyPositiveMap (H →L[ℂ] H) (H →L[ℂ] H) where
  toLinearMap := Φ.adjointCLM.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    rw [StarOrderedRing.nonneg_iff] at hM
    induction hM using AddSubmonoid.closure_induction with
    | mem X hX =>
      obtain ⟨C, rfl⟩ := hX
      have hEq : (star C * C).map Φ.adjointCLM.toLinearMap =
          ∑ m : ι, star (C.map (fun x => x * Φ.kraus m)) * (C.map (fun x => x * Φ.kraus m)) := by
        apply CStarMatrix.ext
        intro i j
        rw [CStarMatrix.map_apply]
        change (∑ m : ι, star (Φ.kraus m) * (star C * C) i j * Φ.kraus m) = _
        rw [cstarMatrix_sum_apply]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [CStarMatrix.mul_apply, CStarMatrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [CStarMatrix.star_apply, CStarMatrix.map_apply, star_mul, mul_assoc]
      rw [hEq]
      refine Finset.sum_induction _
        (fun Y => (0 : CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H)) ≤ Y)
        (fun _ _ ha hb => add_nonneg ha hb) le_rfl fun m _ => ?_
      exact star_mul_self_nonneg _
    | zero =>
      have hZero : (0 : CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H)).map Φ.adjointCLM.toLinearMap =
          0 := by
        apply CStarMatrix.ext
        intro i j
        simp [CStarMatrix.map_apply]
      rw [hZero]
    | add X Y _ _ hX hY =>
      have hAdd : (X + Y).map Φ.adjointCLM.toLinearMap =
          X.map Φ.adjointCLM.toLinearMap + Y.map Φ.adjointCLM.toLinearMap := by
        apply CStarMatrix.ext
        intro i j
        simp [CStarMatrix.map_apply, CStarMatrix.add_apply]
      rw [hAdd]
      exact add_nonneg hX hY

/-- A `HilbertKrausChannel` is localized in `R` when every Kraus operator lies in `net.alg R`. -/
def IsLocalHilbertKrausChannel {Reg ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (net : VonNeumannMicrocausalityNet Reg H) (R : Reg) (Φ : HilbertKrausChannel ι H) : Prop :=
  ∀ k : ι, Φ.kraus k ∈ net.alg R

theorem vnNet_kraus_heisenberg_eq {Reg ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (net : VonNeumannMicrocausalityNet Reg H) {R₁ R₂ : Reg}
    (hSpace : net.Spacelike R₁ R₂) (Φ : HilbertKrausChannel ι H)
    (hLoc : IsLocalHilbertKrausChannel net R₁ Φ) {b : H →L[ℂ] H} (hb : b ∈ net.alg R₂) :
    Φ.adjoint b = b := by
  unfold HilbertKrausChannel.adjoint
  have hterm : ∀ k : ι, star (Φ.kraus k) * b * Φ.kraus k = (star (Φ.kraus k) * Φ.kraus k) * b := by
    intro k
    have hcomm : Φ.kraus k * b = b * Φ.kraus k := vnNet_comm_of_spacelike net hSpace (hLoc k) hb
    rw [mul_assoc, ← hcomm, ← mul_assoc]
  simp_rw [hterm]
  rw [← Finset.sum_mul, Φ.tp, one_mul]

/-- **Exact Algebraic Kraus No-Signaling (`vnNet_kraus_no_signaling`):**
For any spacelike regions `R₁, R₂`, any local `HilbertKrausChannel` in `net.alg R₁` preserves the
expectation of every observable `b ∈ net.alg R₂` across both arbitrary bounded functionals
`ω : (H →L[ℂ] H) →L[ℂ] ℂ` and normalized operational states `ρ : State (cstarBaseNormSpace (H →L[ℂ] H))`. -/
theorem vnNet_kraus_no_signaling {Reg ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (net : VonNeumannMicrocausalityNet Reg H) {R₁ R₂ : Reg}
    (hSpace : net.Spacelike R₁ R₂) (Φ : HilbertKrausChannel ι H)
    (hLoc : IsLocalHilbertKrausChannel net R₁ Φ) {b : H →L[ℂ] H} (hb : b ∈ net.alg R₂)
    (ω : (H →L[ℂ] H) →L[ℂ] ℂ)
    (ρ : State (cstarBaseNormSpace (H →L[ℂ] H))) :
    ω (Φ.adjoint b) = ω b ∧
    (Φ.schrodingerUnitMap.applyState ρ).val.1 b = ρ.val.1 b := by
  have hadj : Φ.adjoint b = b := vnNet_kraus_heisenberg_eq net hSpace Φ hLoc hb
  refine ⟨by rw [hadj], ?_⟩
  change ρ.val.1 (Φ.adjoint b) = ρ.val.1 b
  rw [hadj]

/-- A state-update map on `State (cstarBaseNormSpace (H →L[ℂ] H))` is locally Kraus-realizable in
`R₁` when a `HilbertKrausChannel` localized in `net.alg R₁` implements it on all states. -/
def IsLocallyRealizableVNStateUpdate {Reg H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (net : VonNeumannMicrocausalityNet Reg H) (R₁ : Reg)
    (stateUpdate : State (cstarBaseNormSpace (H →L[ℂ] H)) →
      State (cstarBaseNormSpace (H →L[ℂ] H))) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Φ : HilbertKrausChannel ι H),
    IsLocalHilbertKrausChannel net R₁ Φ ∧
    ∀ ρ : State (cstarBaseNormSpace (H →L[ℂ] H)), stateUpdate ρ = Φ.schrodingerUnitMap.applyState ρ

/-- **No Instantaneous Spacelike Collapse Signaling on `VonNeumannMicrocausalityNet`:**
Any instantaneous state update `stateUpdate` altering the expectation of a remote observable
`b ∈ net.alg R₂` (`Spacelike R₁ R₂`) cannot be realized by any local `HilbertKrausChannel` in `R₁`. -/
theorem vnNet_no_instantaneous_spacelike_collapse_signaling {Reg H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (net : VonNeumannMicrocausalityNet Reg H) {R₁ R₂ : Reg}
    (hSpace : net.Spacelike R₁ R₂)
    (stateUpdate : State (cstarBaseNormSpace (H →L[ℂ] H)) →
      State (cstarBaseNormSpace (H →L[ℂ] H)))
    (ρ : State (cstarBaseNormSpace (H →L[ℂ] H))) {b : H →L[ℂ] H} (hb : b ∈ net.alg R₂)
    (hSig : (stateUpdate ρ).val.1 b ≠ ρ.val.1 b) :
    ¬ IsLocallyRealizableVNStateUpdate net R₁ stateUpdate := by
  rintro ⟨ι, _, Φ, hLoc, hImpl⟩
  apply hSig
  rw [hImpl ρ]
  exact (vnNet_kraus_no_signaling net hSpace Φ hLoc hb ρ.val.1 ρ).2

/-! ### Concrete Infinite-Dimensional Witness on `L2Composite` & Bridges to `CFP7` / `WH1` -/

/-- Right-factor von Neumann algebra `(Set.range actLeftHom)'` on infinite-dimensional
`L2Composite := lp (fun _ : ℕ => ℓ²(ℕ, ℂ)) 2`. -/
noncomputable def l2RightVN : VonNeumannAlgebra L2Composite :=
  vonNeumannCentralizer (Set.range actLeftHom)

/-- Left-factor von Neumann algebra `l2RightVN'` on `L2Composite` (contains `actLeftHom a`). -/
noncomputable def l2LeftVN : VonNeumannAlgebra L2Composite :=
  l2RightVN.commutant

theorem actLeftHom_mem_l2LeftVN (a : BoundedOpL2) :
    actLeftHom a ∈ l2LeftVN := by
  rw [l2LeftVN, VonNeumannAlgebra.mem_commutant_iff]
  intro z hz
  change z ∈ StarSubalgebra.centralizer ℂ (Set.range actLeftHom) at hz
  rw [StarSubalgebra.mem_centralizer_iff] at hz
  exact (hz (actLeftHom a) ⟨a, rfl⟩).1.symm

theorem actRightHom_mem_l2RightVN (b : BoundedOpL2) :
    actRightHom b ∈ l2RightVN := by
  change actRightHom b ∈ StarSubalgebra.centralizer ℂ (Set.range actLeftHom)
  rw [StarSubalgebra.mem_centralizer_iff]
  rintro _ ⟨a, rfl⟩
  refine ⟨actLeft_actRight_comm a b, ?_⟩
  rw [← map_star]
  exact actLeft_actRight_comm (star a) b

/-- Concrete infinite-dimensional Haag–Kastler `VonNeumannMicrocausalityNet` on `L2Composite`
indexed by `QuantumDeepFoundations.BipartiteRegion`. -/
noncomputable def l2CompositeMicrocausalityNet :
    VonNeumannMicrocausalityNet BipartiteRegion L2Composite where
  leRegion R₁ R₂ := R₁ = R₂ ∨ R₂ = .global
  leRegion_refl _ := Or.inl rfl
  leRegion_trans := by
    intro R₁ R₂ R₃ h₁₂ h₂₃
    rcases h₁₂ with rfl | rfl
    · exact h₂₃
    · rcases h₂₃ with rfl | rfl <;> exact Or.inr rfl
  Spacelike R₁ R₂ := (R₁ = .left ∧ R₂ = .right) ∨ (R₁ = .right ∧ R₂ = .left)
  spacelike_symm := by
    rintro R₁ R₂ (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  spacelike_irrefl R h := by
    cases R <;> simp at h
  spacelike_mono := by
    rintro R₁ R₁' R₂ R₂' h₁ h₂ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rcases h₁ with rfl | hgl1
      · rcases h₂ with rfl | hgl2
        · exact Or.inl ⟨rfl, rfl⟩
        · cases hgl2
      · cases hgl1
    · rcases h₁ with rfl | hgl1
      · rcases h₂ with rfl | hgl2
        · exact Or.inr ⟨rfl, rfl⟩
        · cases hgl2
      · cases hgl1
  alg
    | .left => l2LeftVN
    | .right => l2RightVN
    | .global => topVonNeumannAlgebra L2Composite
  isotone := by
    rintro R₁ R₂ (rfl | rfl)
    · exact le_rfl
    · exact le_top
  microcausal := by
    rintro R₁ R₂ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) a ha b hb
    · dsimp only at ha hb
      rw [l2LeftVN, SetLike.mem_coe, VonNeumannAlgebra.mem_commutant_iff] at ha
      exact ha b hb
    · dsimp only at ha hb
      rw [l2LeftVN, SetLike.mem_coe, VonNeumannAlgebra.mem_commutant_iff] at hb
      exact (hb a ha).symm

/-- Lift a single-factor `HilbertKrausChannel ι L2Nat` onto the `.left` subsystem of `L2Composite`. -/
noncomputable def liftLeftKrausChannel {ι : Type*} [Fintype ι]
    (Φ : HilbertKrausChannel ι L2Nat) : HilbertKrausChannel ι L2Composite where
  kraus k := actLeftHom (Φ.kraus k)
  tp := by
    simp_rw [← map_star, ← map_mul, ← map_sum, Φ.tp, map_one]

theorem liftLeftKrausChannel_isLocal {ι : Type*} [Fintype ι]
    (Φ : HilbertKrausChannel ι L2Nat) :
    IsLocalHilbertKrausChannel l2CompositeMicrocausalityNet .left (liftLeftKrausChannel Φ) :=
  fun k => actLeftHom_mem_l2LeftVN (Φ.kraus k)

/-- **Combined `WH1` + `VonNeumannMicrocausalityNet` Theorem on `L2Composite`:**
Any local `HilbertKrausChannel Φ` on `L2Nat` lifted to `l2CompositeMicrocausalityNet` preserves
every right-region `actRightHom b` expectation AND contracts `cstarBaseNormSpace B(L2Composite)`
`baseDist` via `WH1` `cstar_unital_positive_baseDist_dpi`, while `L2Nat` stays genuinely
infinite-dimensional and non-broadcastable (`l2Nat_no_broadcasting_witness`). -/
theorem l2Composite_left_channel_no_signaling_and_wh1_dpi {ι : Type*} [Fintype ι]
    (Φ : HilbertKrausChannel ι L2Nat) (b : BoundedOpL2)
    (ρ σ : State (cstarBaseNormSpace (L2Composite →L[ℂ] L2Composite))) :
    ((liftLeftKrausChannel Φ).schrodingerUnitMap.applyState ρ).val.1 (actRightHom b) =
      ρ.val.1 (actRightHom b) ∧
    (cstarBaseNormSpace (L2Composite →L[ℂ] L2Composite)).baseDist
        ((liftLeftKrausChannel Φ).schrodingerUnitMap.applyState ρ).val
        ((liftLeftKrausChannel Φ).schrodingerUnitMap.applyState σ).val ≤
      (cstarBaseNormSpace (L2Composite →L[ℂ] L2Composite)).baseDist ρ.val σ.val := by
  have hSpace : l2CompositeMicrocausalityNet.Spacelike .left .right := Or.inl ⟨rfl, rfl⟩
  have hNS := (vnNet_kraus_no_signaling l2CompositeMicrocausalityNet hSpace
    (liftLeftKrausChannel Φ) (liftLeftKrausChannel_isLocal Φ)
    (actRightHom_mem_l2RightVN b) ρ.val.1 ρ).2
  have hDPI := cstar_unital_positive_baseDist_dpi
    (liftLeftKrausChannel Φ).heisenbergUnitMap ρ.val σ.val
  exact ⟨hNS, hDPI⟩

/-- Canonical `StarAlgEquiv` identifying `Matrix (Fin d) (Fin d) ℂ` with bounded operators on
`EuclideanSpace ℂ (Fin d)`. -/
noncomputable def matrixToEuclideanCLMStarAlgEquiv (d : ℕ) :
    Matrix (Fin d) (Fin d) ℂ ≃⋆ₐ[ℂ]
      (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :=
  StarAlgEquiv.ofAlgEquiv
    ((Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (Fin d) ℂ).toBasis).trans
      (Module.End.toContinuousLinearMap (EuclideanSpace ℂ (Fin d))))
    (fun A => by
      rw [ContinuousLinearMap.star_eq_adjoint]
      apply ContinuousLinearMap.ext
      intro x
      refine ext_inner_left ℂ fun y => ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      change inner ℂ y ((Aᴴ.toEuclideanLin) x) = inner ℂ ((A.toEuclideanLin) y) x
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right])

/-- **Bridge from `CFP7` Finite `MicrocausalityNet` to `VonNeumannMicrocausalityNet`:**
Every finite-dimensional `QuantumDeepFoundations.MicrocausalityNet Reg (Fin d)` lifts via
`matrixToEuclideanCLMStarAlgEquiv d` and double centralizer completion to a concrete
`VonNeumannMicrocausalityNet Reg (EuclideanSpace ℂ (Fin d))` preserving causal order,
spacelike relation, and all algebraic inclusions. -/
noncomputable def finiteMicrocausalityNet_to_vonNeumann {Reg : Type*} {d : ℕ}
    (net : QuantumDeepFoundations.MicrocausalityNet Reg (Fin d)) :
    VonNeumannMicrocausalityNet Reg (EuclideanSpace ℂ (Fin d)) where
  leRegion := net.leRegion
  leRegion_refl := net.leRegion_refl
  leRegion_trans := net.leRegion_trans
  Spacelike := net.Spacelike
  spacelike_symm := net.spacelike_symm
  spacelike_irrefl := net.spacelike_irrefl
  spacelike_mono := net.spacelike_mono
  alg R := (vonNeumannCentralizer
    ((net.alg R).map (StarAlgHomClass.toStarAlgHom (matrixToEuclideanCLMStarAlgEquiv d)) :
      Set (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)))).commutant
  isotone {R₁ R₂} hle := by
    let e := StarAlgHomClass.toStarAlgHom (matrixToEuclideanCLMStarAlgEquiv d)
    have hSub : ((net.alg R₁).map e :
          Set (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))) ⊆
        ((net.alg R₂).map e :
          Set (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))) := by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨a, net.isotone hle ha, rfl⟩
    intro x hx
    change x ∈ (vonNeumannCentralizer
      ((net.alg R₁).map e : Set (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)))).commutant at hx
    change x ∈ (vonNeumannCentralizer
      ((net.alg R₂).map e : Set (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)))).commutant
    rw [VonNeumannAlgebra.mem_commutant_iff] at hx ⊢
    intro z hz
    refine hx z ?_
    change z ∈ StarSubalgebra.centralizer ℂ _ at hz ⊢
    exact StarSubalgebra.centralizer_le ℂ _ _ hSub hz
  microcausal {R₁ R₂} hSpace x hx y hy := by
    let e := StarAlgHomClass.toStarAlgHom (matrixToEuclideanCLMStarAlgEquiv d)
    have hy_mem : y ∈ vonNeumannCentralizer
        ((net.alg R₁).map e :
          Set (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))) := by
      change y ∈ StarSubalgebra.centralizer ℂ _
      rw [StarSubalgebra.mem_centralizer_iff]
      rintro _ ⟨A, hA, rfl⟩
      rw [SetLike.mem_coe, VonNeumannAlgebra.mem_commutant_iff] at hy
      have hcomm : ∀ A' ∈ net.alg R₁, e A' * y = y * e A' := by
        intro A' hA'
        refine hy (e A') ?_
        change e A' ∈ StarSubalgebra.centralizer ℂ _
        rw [StarSubalgebra.mem_centralizer_iff]
        rintro _ ⟨B, hB, rfl⟩
        refine ⟨?_, ?_⟩
        · change (matrixToEuclideanCLMStarAlgEquiv d B) * (matrixToEuclideanCLMStarAlgEquiv d A') =
            (matrixToEuclideanCLMStarAlgEquiv d A') * (matrixToEuclideanCLMStarAlgEquiv d B)
          rw [← map_mul, ← map_mul, (sub_eq_zero.mp (net.microcausal hSpace hA' hB)).symm]
        · change star (matrixToEuclideanCLMStarAlgEquiv d B) * (matrixToEuclideanCLMStarAlgEquiv d A') =
            (matrixToEuclideanCLMStarAlgEquiv d A') * star (matrixToEuclideanCLMStarAlgEquiv d B)
          rw [← map_star, ← map_mul, ← map_mul,
            (sub_eq_zero.mp (net.microcausal hSpace hA' (star_mem hB))).symm]
      refine ⟨hcomm A hA, ?_⟩
      change star (matrixToEuclideanCLMStarAlgEquiv d A) * y =
        y * star (matrixToEuclideanCLMStarAlgEquiv d A)
      rw [← map_star]
      exact hcomm (star A) (star_mem hA)
    rw [SetLike.mem_coe, VonNeumannAlgebra.mem_commutant_iff] at hx
    exact hx y hy_mem

/-! ## Section 2: Type III / Infinite Factor No-Trace Obstruction vs. `WH1` Operational Survival -/

set_option genSizeOfSpec false in
/-- A normalized faithful finite trace on a concrete `VonNeumannAlgebra H`: a `ℂ`-linear
functional invariant under `a * b ↔ b * a` on `M`, normalized (`τ 1 = 1`), nonnegative on
`star a * a` (`a ∈ M`), and faithful (`τ (star a * a) = 0 → a = 0` for `a ∈ M`). -/
structure FaithfulFiniteTrace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) where
  toFun : (H →L[ℂ] H) →ₗ[ℂ] ℂ
  tracial : ∀ {a b : H →L[ℂ] H}, a ∈ M → b ∈ M → toFun (a * b) = toFun (b * a)
  normalized : toFun 1 = 1
  nonneg : ∀ {a : H →L[ℂ] H}, a ∈ M → 0 ≤ (toFun (star a * a)).re
  faithful : ∀ {a : H →L[ℂ] H}, a ∈ M → toFun (star a * a) = 0 → a = 0

set_option genSizeOfSpec false in
/-- Two mutually orthogonal isometries `v₁, v₂ ∈ M` each equivalent to `1`
(`star v₁ * v₁ = 1`, `star v₂ * v₂ = 1`, `star v₁ * v₂ = 0`), the Murray–von Neumann halving
signature of properly infinite / Type III von Neumann algebras. -/
structure HasTwoSelfOrthogonalIsometries {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) where
  v₁ : H →L[ℂ] H
  v₂ : H →L[ℂ] H
  v₁_mem : v₁ ∈ M
  v₂_mem : v₂ ∈ M
  v₁_iso : star v₁ * v₁ = 1
  v₂_iso : star v₂ * v₂ = 1
  orth : star v₁ * v₂ = 0

set_option genSizeOfSpec false in
/-- Countable infinite family of pairwise orthogonal isometries in `M` equivalent to `1`. -/
structure HasInfiniteIsometrySplit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) where
  seq : ℕ → H →L[ℂ] H
  mem : ∀ n, seq n ∈ M
  iso : ∀ n, star (seq n) * seq n = 1
  pairwise_orth : ∀ {m n}, m ≠ n → star (seq m) * seq n = 0

/-- Every `HasInfiniteIsometrySplit M` yields `HasTwoSelfOrthogonalIsometries M`. -/
def HasInfiniteIsometrySplit.toTwoSelfOrthogonalIsometries {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    (hInf : HasInfiniteIsometrySplit M) : HasTwoSelfOrthogonalIsometries M where
  v₁ := hInf.seq 0
  v₂ := hInf.seq 1
  v₁_mem := hInf.mem 0
  v₂_mem := hInf.mem 1
  v₁_iso := hInf.iso 0
  v₂_iso := hInf.iso 1
  orth := hInf.pairwise_orth (by decide : (0 : ℕ) ≠ 1)

theorem HasTwoSelfOrthogonalIsometries.complement_eq_star_mul_self {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} (hIso : HasTwoSelfOrthogonalIsometries M) :
    let p₁ := hIso.v₁ * star hIso.v₁
    let p₂ := hIso.v₂ * star hIso.v₂
    let q := (1 : H →L[ℂ] H) - (p₁ + p₂)
    q ∈ M ∧ star q * q = q ∧ IsCStarLE (p₁ + p₂) 1 := by
  dsimp only
  set p₁ : H →L[ℂ] H := hIso.v₁ * star hIso.v₁
  set p₂ : H →L[ℂ] H := hIso.v₂ * star hIso.v₂
  set q : H →L[ℂ] H := 1 - (p₁ + p₂)
  have hp₁_mem : p₁ ∈ M := mul_mem hIso.v₁_mem (star_mem hIso.v₁_mem)
  have hp₂_mem : p₂ ∈ M := mul_mem hIso.v₂_mem (star_mem hIso.v₂_mem)
  have hq_mem : q ∈ M := sub_mem (one_mem M) (add_mem hp₁_mem hp₂_mem)
  have hp₁_star : star p₁ = p₁ := by
    dsimp only [p₁]
    rw [star_mul, star_star]
  have hp₂_star : star p₂ = p₂ := by
    dsimp only [p₂]
    rw [star_mul, star_star]
  have hp₁_idem : p₁ * p₁ = p₁ := by
    dsimp only [p₁]
    calc hIso.v₁ * star hIso.v₁ * (hIso.v₁ * star hIso.v₁)
        = hIso.v₁ * (star hIso.v₁ * hIso.v₁) * star hIso.v₁ := by simp only [mul_assoc]
      _ = hIso.v₁ * 1 * star hIso.v₁ := by rw [hIso.v₁_iso]
      _ = hIso.v₁ * star hIso.v₁ := by rw [mul_one]
  have hp₂_idem : p₂ * p₂ = p₂ := by
    dsimp only [p₂]
    calc hIso.v₂ * star hIso.v₂ * (hIso.v₂ * star hIso.v₂)
        = hIso.v₂ * (star hIso.v₂ * hIso.v₂) * star hIso.v₂ := by simp only [mul_assoc]
      _ = hIso.v₂ * 1 * star hIso.v₂ := by rw [hIso.v₂_iso]
      _ = hIso.v₂ * star hIso.v₂ := by rw [mul_one]
  have hp₁₂ : p₁ * p₂ = 0 := by
    dsimp only [p₁, p₂]
    calc hIso.v₁ * star hIso.v₁ * (hIso.v₂ * star hIso.v₂)
        = hIso.v₁ * (star hIso.v₁ * hIso.v₂) * star hIso.v₂ := by simp only [mul_assoc]
      _ = hIso.v₁ * 0 * star hIso.v₂ := by rw [hIso.orth]
      _ = 0 := by simp
  have hp₂₁ : p₂ * p₁ = 0 := by
    have hst : star (p₁ * p₂) = star (0 : H →L[ℂ] H) := congrArg star hp₁₂
    simpa only [star_mul, hp₁_star, hp₂_star, star_zero] using hst
  have hsum_idem : (p₁ + p₂) * (p₁ + p₂) = p₁ + p₂ := by
    rw [add_mul, mul_add, mul_add, hp₁_idem, hp₂_idem, hp₁₂, hp₂₁, add_zero, zero_add]
  have hq_star : star q = q := by
    dsimp only [q]
    rw [star_sub, star_one, star_add, hp₁_star, hp₂_star]
  have hq_idem : q * q = q := by
    dsimp only [q]
    simp only [sub_mul, mul_sub, one_mul, mul_one, hsum_idem, sub_self, sub_zero]
  have hstar_q_q : star q * q = q := by rw [hq_star, hq_idem]
  have hle : IsCStarLE (p₁ + p₂) 1 := by
    rw [isCStarLE_iff_sub_nonneg]
    change IsCStarNonneg q
    rw [← hstar_q_q]
    exact isCStarNonneg_star_mul_self q
  exact ⟨hq_mem, hstar_q_q, hle⟩

/-- **Type III / Properly Infinite Von Neumann Algebra No-Finite-Trace Theorem
(`typeIII_no_faithful_finite_trace`):**
If a `VonNeumannAlgebra H` admits two mutually orthogonal isometries equivalent to `1`
(`HasTwoSelfOrthogonalIsometries M`, satisfied by all Type III and infinite factors),
NO `FaithfulFiniteTrace M` can exist (`τ(v₁ v₁*) = τ(v₁* v₁) = 1` and `τ(v₂ v₂*) = 1` force
`0 ≤ τ(1 - v₁ v₁* - v₂ v₂*) = 1 - 1 - 1 = -1`, contradiction). -/
theorem typeIII_no_faithful_finite_trace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    (hIso : HasTwoSelfOrthogonalIsometries M) :
    IsEmpty (FaithfulFiniteTrace M) := by
  refine ⟨fun τ => ?_⟩
  obtain ⟨hq_mem, hstar_q_q, _⟩ := hIso.complement_eq_star_mul_self
  have hq_nonneg : 0 ≤ (τ.toFun (1 - (hIso.v₁ * star hIso.v₁ + hIso.v₂ * star hIso.v₂))).re := by
    have hnn := τ.nonneg hq_mem
    rwa [hstar_q_q] at hnn
  have hp₁ : τ.toFun (hIso.v₁ * star hIso.v₁) = 1 := by
    rw [τ.tracial hIso.v₁_mem (star_mem hIso.v₁_mem), hIso.v₁_iso, τ.normalized]
  have hp₂ : τ.toFun (hIso.v₂ * star hIso.v₂) = 1 := by
    rw [τ.tracial hIso.v₂_mem (star_mem hIso.v₂_mem), hIso.v₂_iso, τ.normalized]
  rw [map_sub, map_add, τ.normalized, hp₁, hp₂] at hq_nonneg
  norm_num at hq_nonneg

theorem typeIII_infinite_split_no_faithful_finite_trace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    (hInf : HasInfiniteIsometrySplit M) :
    IsEmpty (FaithfulFiniteTrace M) :=
  typeIII_no_faithful_finite_trace hInf.toTwoSelfOrthogonalIsometries

/-! ### Concrete Infinite-Dimensional Witness (`evenShift`, `oddShift` on `ℓ²(ℕ, ℂ)`) -/

/-- Sequence map sending `f ∈ ℓ²(ℕ, ℂ)` to the even sublattice `n ↦ if n % 2 = 0 then f (n / 2) else 0`. -/
noncomputable def evenShiftFun (f : L2Nat) : L2Nat :=
  ⟨fun n => if n % 2 = 0 then f (n / 2) else 0, (memℓp_two_iff _).mpr <| by
    have hf : Summable (fun k : ℕ => ‖f k‖ ^ 2) := (memℓp_two_iff (f : ℕ → ℂ)).mp f.2
    apply Summable.even_add_odd
    · refine hf.congr fun k => ?_
      rw [if_pos (by omega : (2 * k) % 2 = 0), show (2 * k) / 2 = k by omega]
    · refine summable_zero.congr fun k => ?_
      rw [if_neg (by omega : (2 * k + 1) % 2 ≠ 0)]
      simp⟩

/-- Sequence map sending `f ∈ ℓ²(ℕ, ℂ)` to the odd sublattice `n ↦ if n % 2 = 1 then f (n / 2) else 0`. -/
noncomputable def oddShiftFun (f : L2Nat) : L2Nat :=
  ⟨fun n => if n % 2 = 1 then f (n / 2) else 0, (memℓp_two_iff _).mpr <| by
    have hf : Summable (fun k : ℕ => ‖f k‖ ^ 2) := (memℓp_two_iff (f : ℕ → ℂ)).mp f.2
    apply Summable.even_add_odd
    · refine summable_zero.congr fun k => ?_
      rw [if_neg (by omega : (2 * k) % 2 ≠ 1)]
      simp
    · refine hf.congr fun k => ?_
      rw [if_pos (by omega : (2 * k + 1) % 2 = 1), show (2 * k + 1) / 2 = k by omega]⟩

theorem evenShiftFun_norm (f : L2Nat) : ‖evenShiftFun f‖ = ‖f‖ := by
  have hsq : ‖evenShiftFun f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [lp_two_norm_sq_eq_tsum, lp_two_norm_sq_eq_tsum]
    let g : ℕ → ℝ := fun n => if n % 2 = 0 then ‖f (n / 2)‖ ^ 2 else 0
    have hEq : (fun n : ℕ => ‖evenShiftFun f n‖ ^ 2) = g := by
      funext n
      change ‖if n % 2 = 0 then f (n / 2) else 0‖ ^ 2 = g n
      dsimp only [g]
      split_ifs <;> simp
    rw [hEq]
    have hf : Summable (fun k : ℕ => ‖f k‖ ^ 2) := (memℓp_two_iff (f : ℕ → ℂ)).mp f.2
    have he : Summable (fun k : ℕ => g (2 * k)) := by
      refine hf.congr fun k => ?_
      dsimp only [g]
      rw [if_pos (by omega : (2 * k) % 2 = 0), show (2 * k) / 2 = k by omega]
    have ho : Summable (fun k : ℕ => g (2 * k + 1)) := by
      refine summable_zero.congr fun k => ?_
      dsimp only [g]
      rw [if_neg (by omega : (2 * k + 1) % 2 ≠ 0)]
    rw [← tsum_even_add_odd (f := g) he ho]
    have hSumE : (∑' k : ℕ, g (2 * k)) = ∑' k : ℕ, ‖f k‖ ^ 2 := by
      refine tsum_congr fun k => ?_
      dsimp only [g]
      rw [if_pos (by omega : (2 * k) % 2 = 0), show (2 * k) / 2 = k by omega]
    have hSumO : (∑' k : ℕ, g (2 * k + 1)) = 0 := by
      refine (tsum_congr fun k => ?_).trans tsum_zero
      dsimp only [g]
      rw [if_neg (by omega : (2 * k + 1) % 2 ≠ 0)]
    rw [hSumE, hSumO, add_zero]
  nlinarith [norm_nonneg (evenShiftFun f), norm_nonneg f]

theorem oddShiftFun_norm (f : L2Nat) : ‖oddShiftFun f‖ = ‖f‖ := by
  have hsq : ‖oddShiftFun f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [lp_two_norm_sq_eq_tsum, lp_two_norm_sq_eq_tsum]
    let g : ℕ → ℝ := fun n => if n % 2 = 1 then ‖f (n / 2)‖ ^ 2 else 0
    have hEq : (fun n : ℕ => ‖oddShiftFun f n‖ ^ 2) = g := by
      funext n
      change ‖if n % 2 = 1 then f (n / 2) else 0‖ ^ 2 = g n
      dsimp only [g]
      split_ifs <;> simp
    rw [hEq]
    have hf : Summable (fun k : ℕ => ‖f k‖ ^ 2) := (memℓp_two_iff (f : ℕ → ℂ)).mp f.2
    have he : Summable (fun k : ℕ => g (2 * k)) := by
      refine summable_zero.congr fun k => ?_
      dsimp only [g]
      rw [if_neg (by omega : (2 * k) % 2 ≠ 1)]
    have ho : Summable (fun k : ℕ => g (2 * k + 1)) := by
      refine hf.congr fun k => ?_
      dsimp only [g]
      rw [if_pos (by omega : (2 * k + 1) % 2 = 1), show (2 * k + 1) / 2 = k by omega]
    rw [← tsum_even_add_odd (f := g) he ho]
    have hSumE : (∑' k : ℕ, g (2 * k)) = 0 := by
      refine (tsum_congr fun k => ?_).trans tsum_zero
      dsimp only [g]
      rw [if_neg (by omega : (2 * k) % 2 ≠ 1)]
    have hSumO : (∑' k : ℕ, g (2 * k + 1)) = ∑' k : ℕ, ‖f k‖ ^ 2 := by
      refine tsum_congr fun k => ?_
      dsimp only [g]
      rw [if_pos (by omega : (2 * k + 1) % 2 = 1), show (2 * k + 1) / 2 = k by omega]
    rw [hSumE, hSumO, zero_add]
  nlinarith [norm_nonneg (oddShiftFun f), norm_nonneg f]

/-- Even-sublattice shift isometry `e_k ↦ e_{2k}` in `BoundedOpL2`. -/
noncomputable def evenShift : BoundedOpL2 :=
  LinearMap.mkContinuous
    { toFun := evenShiftFun
      map_add' := fun f g => by
        apply lp.ext; funext n
        change (if n % 2 = 0 then (f + g) (n / 2) else 0) =
          (if n % 2 = 0 then f (n / 2) else 0) + (if n % 2 = 0 then g (n / 2) else 0)
        rw [lp.coeFn_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c f => by
        apply lp.ext; funext n
        change (if n % 2 = 0 then (c • f) (n / 2) else 0) =
          c • (if n % 2 = 0 then f (n / 2) else 0)
        rw [lp.coeFn_smul, Pi.smul_apply]
        split_ifs <;> simp }
    1
    (fun f => by rw [one_mul]; exact le_of_eq (evenShiftFun_norm f))

/-- Odd-sublattice shift isometry `e_k ↦ e_{2k+1}` in `BoundedOpL2`. -/
noncomputable def oddShift : BoundedOpL2 :=
  LinearMap.mkContinuous
    { toFun := oddShiftFun
      map_add' := fun f g => by
        apply lp.ext; funext n
        change (if n % 2 = 1 then (f + g) (n / 2) else 0) =
          (if n % 2 = 1 then f (n / 2) else 0) + (if n % 2 = 1 then g (n / 2) else 0)
        rw [lp.coeFn_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c f => by
        apply lp.ext; funext n
        change (if n % 2 = 1 then (c • f) (n / 2) else 0) =
          c • (if n % 2 = 1 then f (n / 2) else 0)
        rw [lp.coeFn_smul, Pi.smul_apply]
        split_ifs <;> simp }
    1
    (fun f => by rw [one_mul]; exact le_of_eq (oddShiftFun_norm f))

theorem star_evenShift_mul_evenShift : star evenShift * evenShift = 1 := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro g
  refine ext_inner_left ℂ fun f => ?_
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.one_apply, lp.inner_eq_tsum, lp.inner_eq_tsum]
  let h : ℕ → ℂ := fun n => if n % 2 = 0 then inner ℂ (f (n / 2)) (g (n / 2)) else 0
  have hEq : (fun n : ℕ => inner ℂ (evenShift f n) (evenShift g n)) = h := by
    funext n
    change inner ℂ (if n % 2 = 0 then f (n / 2) else 0)
      (if n % 2 = 0 then g (n / 2) else 0) = h n
    dsimp only [h]
    split_ifs <;> simp
  rw [hEq]
  have hfg : Summable (fun k : ℕ => inner ℂ (f k) (g k)) := lp.summable_inner f g
  have he : Summable (fun k : ℕ => h (2 * k)) := by
    refine hfg.congr fun k => ?_
    dsimp only [h]
    rw [if_pos (by omega : (2 * k) % 2 = 0), show (2 * k) / 2 = k by omega]
  have ho : Summable (fun k : ℕ => h (2 * k + 1)) := by
    refine summable_zero.congr fun k => ?_
    dsimp only [h]
    rw [if_neg (by omega : (2 * k + 1) % 2 ≠ 0)]
  rw [← tsum_even_add_odd (f := h) he ho]
  have hSumE : (∑' k : ℕ, h (2 * k)) = ∑' k : ℕ, inner ℂ (f k) (g k) := by
    refine tsum_congr fun k => ?_
    dsimp only [h]
    rw [if_pos (by omega : (2 * k) % 2 = 0), show (2 * k) / 2 = k by omega]
  have hSumO : (∑' k : ℕ, h (2 * k + 1)) = 0 := by
    refine (tsum_congr fun k => ?_).trans tsum_zero
    dsimp only [h]
    rw [if_neg (by omega : (2 * k + 1) % 2 ≠ 0)]
  rw [hSumE, hSumO, add_zero]

theorem star_oddShift_mul_oddShift : star oddShift * oddShift = 1 := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro g
  refine ext_inner_left ℂ fun f => ?_
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.one_apply, lp.inner_eq_tsum, lp.inner_eq_tsum]
  let h : ℕ → ℂ := fun n => if n % 2 = 1 then inner ℂ (f (n / 2)) (g (n / 2)) else 0
  have hEq : (fun n : ℕ => inner ℂ (oddShift f n) (oddShift g n)) = h := by
    funext n
    change inner ℂ (if n % 2 = 1 then f (n / 2) else 0)
      (if n % 2 = 1 then g (n / 2) else 0) = h n
    dsimp only [h]
    split_ifs <;> simp
  rw [hEq]
  have hfg : Summable (fun k : ℕ => inner ℂ (f k) (g k)) := lp.summable_inner f g
  have he : Summable (fun k : ℕ => h (2 * k)) := by
    refine summable_zero.congr fun k => ?_
    dsimp only [h]
    rw [if_neg (by omega : (2 * k) % 2 ≠ 1)]
  have ho : Summable (fun k : ℕ => h (2 * k + 1)) := by
    refine hfg.congr fun k => ?_
    dsimp only [h]
    rw [if_pos (by omega : (2 * k + 1) % 2 = 1), show (2 * k + 1) / 2 = k by omega]
  rw [← tsum_even_add_odd (f := h) he ho]
  have hSumE : (∑' k : ℕ, h (2 * k)) = 0 := by
    refine (tsum_congr fun k => ?_).trans tsum_zero
    dsimp only [h]
    rw [if_neg (by omega : (2 * k) % 2 ≠ 1)]
  have hSumO : (∑' k : ℕ, h (2 * k + 1)) = ∑' k : ℕ, inner ℂ (f k) (g k) := by
    refine tsum_congr fun k => ?_
    dsimp only [h]
    rw [if_pos (by omega : (2 * k + 1) % 2 = 1), show (2 * k + 1) / 2 = k by omega]
  rw [hSumE, hSumO, zero_add]

theorem star_evenShift_mul_oddShift : star evenShift * oddShift = 0 := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro g
  refine ext_inner_left ℂ fun f => ?_
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.zero_apply, inner_zero_right, lp.inner_eq_tsum]
  refine (tsum_congr fun n => ?_).trans tsum_zero
  change inner ℂ (if n % 2 = 0 then f (n / 2) else 0)
    (if n % 2 = 1 then g (n / 2) else 0) = 0
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Concrete witness of `HasTwoSelfOrthogonalIsometries` on `topVonNeumannAlgebra L2Nat`. -/
noncomputable def boundedOpL2_hasTwoSelfOrthogonalIsometries :
    HasTwoSelfOrthogonalIsometries (topVonNeumannAlgebra L2Nat) where
  v₁ := evenShift
  v₂ := oddShift
  v₁_mem := topVonNeumannAlgebra_mem evenShift
  v₂_mem := topVonNeumannAlgebra_mem oddShift
  v₁_iso := star_evenShift_mul_evenShift
  v₂_iso := star_oddShift_mul_oddShift
  orth := star_evenShift_mul_oddShift

/-- Concrete witness of `HasTwoSelfOrthogonalIsometries` inside `l2LeftVN` on `L2Composite`. -/
noncomputable def l2LeftVN_hasTwoSelfOrthogonalIsometries :
    HasTwoSelfOrthogonalIsometries l2LeftVN where
  v₁ := actLeftHom evenShift
  v₂ := actLeftHom oddShift
  v₁_mem := actLeftHom_mem_l2LeftVN evenShift
  v₂_mem := actLeftHom_mem_l2LeftVN oddShift
  v₁_iso := by rw [← map_star, ← map_mul, star_evenShift_mul_evenShift, map_one]
  v₂_iso := by rw [← map_star, ← map_mul, star_oddShift_mul_oddShift, map_one]
  orth := by rw [← map_star, ← map_mul, star_evenShift_mul_oddShift, map_zero]

theorem l2LeftVN_no_faithful_finite_trace :
    IsEmpty (FaithfulFiniteTrace l2LeftVN) :=
  typeIII_no_faithful_finite_trace l2LeftVN_hasTwoSelfOrthogonalIsometries

/-- **Type I Finite-Matrix Faithful Trace Witness (`typeI_density_admits_faithful_trace`):**
In stark contrast to `l2LeftVN` and Type III algebras, every finite-dimensional Type I matrix
algebra `B(EuclideanSpace ℂ (Fin d))` (`0 < d`) admits an explicit `FaithfulFiniteTrace`
(`τ(T) = (1 / d) Tr(T)`) together with the faithful `DensityState.maxMixed (Fin d)` witness. -/
noncomputable def typeI_density_admits_faithful_trace (d : ℕ) (hd : 0 < d) :
    FaithfulFiniteTrace (topVonNeumannAlgebra (EuclideanSpace ℂ (Fin d))) ×
      DensityState (Fin d) :=
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let τ : FaithfulFiniteTrace (topVonNeumannAlgebra (EuclideanSpace ℂ (Fin d))) :=
    { toFun := ((1 / (d : ℂ)) • LinearMap.trace ℂ (EuclideanSpace ℂ (Fin d))).comp
        (ContinuousLinearMap.coeLM ℂ)
      tracial := fun {a b} _ _ => by
        change (1 / (d : ℂ)) * LinearMap.trace ℂ (EuclideanSpace ℂ (Fin d))
            (a.toLinearMap * b.toLinearMap) =
          (1 / (d : ℂ)) * LinearMap.trace ℂ (EuclideanSpace ℂ (Fin d))
            (b.toLinearMap * a.toLinearMap)
        rw [LinearMap.trace_mul_comm]
      normalized := by
        change (1 / (d : ℂ)) * LinearMap.trace ℂ (EuclideanSpace ℂ (Fin d)) LinearMap.id = 1
        rw [LinearMap.trace_id, finrank_euclideanSpace_fin]
        have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
        field_simp [hdC]
      nonneg := fun {a} _ => by
        let b := EuclideanSpace.basisFun (Fin d) ℂ
        have hTr : LinearMap.trace ℂ (EuclideanSpace ℂ (Fin d)) (star a * a).toLinearMap =
            ((∑ i : Fin d, ‖a (b i)‖ ^ 2 : ℝ) : ℂ) := by
          rw [LinearMap.trace_eq_sum_inner _ b]
          push_cast
          refine Finset.sum_congr rfl fun i _ => ?_
          change inner ℂ (b i) ((star a * a) (b i)) = _
          rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
          norm_cast
        change 0 ≤ ((1 / (d : ℂ)) * LinearMap.trace ℂ (EuclideanSpace ℂ (Fin d))
          (star a * a).toLinearMap).re
        rw [hTr]
        have hEqRe : (((1 : ℂ) / (d : ℂ)) * ((∑ i : Fin d, ‖a (b i)‖ ^ 2 : ℝ) : ℂ)).re =
            (∑ i : Fin d, ‖a (b i)‖ ^ 2) / (d : ℝ) := by
          have hdC : ((1 : ℂ) / (d : ℂ)) = (((1 / (d : ℝ) : ℝ) : ℂ)) := by push_cast; rfl
          rw [hdC, ← Complex.ofReal_mul, Complex.ofReal_re]
          ring
        rw [hEqRe]
        exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg d)
      faithful := fun {a} _ hzero => by
        let b := EuclideanSpace.basisFun (Fin d) ℂ
        have hTr : LinearMap.trace ℂ (EuclideanSpace ℂ (Fin d)) (star a * a).toLinearMap =
            ((∑ i : Fin d, ‖a (b i)‖ ^ 2 : ℝ) : ℂ) := by
          rw [LinearMap.trace_eq_sum_inner _ b]
          push_cast
          refine Finset.sum_congr rfl fun i _ => ?_
          change inner ℂ (b i) ((star a * a) (b i)) = _
          rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
          norm_cast
        change (1 / (d : ℂ)) * LinearMap.trace ℂ (EuclideanSpace ℂ (Fin d))
          (star a * a).toLinearMap = 0 at hzero
        rw [hTr] at hzero
        have hdC : (1 / (d : ℂ)) ≠ 0 := by
          simp [Nat.cast_ne_zero.mpr hd.ne']
        have hSumC : ((∑ i : Fin d, ‖a (b i)‖ ^ 2 : ℝ) : ℂ) = 0 :=
          (mul_eq_zero.mp hzero).resolve_left hdC
        have hSumR : ∑ i : Fin d, ‖a (b i)‖ ^ 2 = 0 := Complex.ofReal_eq_zero.mp hSumC
        have hAll : ∀ i : Fin d, a (b i) = 0 := fun i => by
          have hsq : ‖a (b i)‖ ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hSumR i (Finset.mem_univ i)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        apply ContinuousLinearMap.ext
        intro x
        have hLin : a.toLinearMap = 0 := b.toBasis.ext fun i => by
          simpa using hAll i
        exact congrArg (fun f => f x) hLin }
  (τ, DensityState.maxMixed (Fin d))

/-- **`WH1` Operational Survival Without a Density Matrix Trace (`typeIII_operational_dpi_survives`):**
Even when a `VonNeumannAlgebra H` admits `HasTwoSelfOrthogonalIsometries M` (so NO
`FaithfulFiniteTrace M` exists), the intrinsic operational base-norm space
`cstarBaseNormSpace M.toStarSubalgebra` (built via `vonNeumannCStarAlgebra M`) remains separated
and satisfies exact `baseDist` data-processing monotonicity under EVERY `UnitalPositiveMap`
on `M.toStarSubalgebra` (without needing any trace or density matrix). -/
theorem typeIII_operational_dpi_survives {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (hIso : HasTwoSelfOrthogonalIsometries M) :
    letI : CStarAlgebra M.toStarSubalgebra := vonNeumannCStarAlgebra M
    IsEmpty (FaithfulFiniteTrace M) ∧
    (cstarBaseNormSpace M.toStarSubalgebra).IsSeparated ∧
    ∀ (T : UnitalPositiveMap M.toStarSubalgebra M.toStarSubalgebra)
      (ρ σ : CStarHermSpan M.toStarSubalgebra),
      (cstarBaseNormSpace M.toStarSubalgebra).baseDist
          (T.pullbackUnitMap.map ρ) (T.pullbackUnitMap.map σ) ≤
        (cstarBaseNormSpace M.toStarSubalgebra).baseDist ρ σ := by
  letI : CStarAlgebra M.toStarSubalgebra := vonNeumannCStarAlgebra M
  exact ⟨typeIII_no_faithful_finite_trace hIso,
    cstarBaseNormSpace_isSeparated M.toStarSubalgebra,
    fun T ρ σ => cstar_unital_positive_baseDist_dpi T ρ σ⟩

/-! ## Section 3: Modular Flow, KMS Thermal Condition & Bisognano–Wichmann / Unruh Bridge -/

/-- General KMS boundary condition at inverse temperature `β : ℝ` for a complex-time flow
`σ : ℂ → A →ₗ[ℂ] A` and linear functional `ω : A →ₗ[ℂ] ℂ`:
`ω (a * σ (t + i β) b) = ω (σ t b * a)` for all `t : ℝ` and `a, b : A`. -/
def IsKMSState {A : Type*} [Ring A] [Algebra ℂ A]
    (ω : A →ₗ[ℂ] ℂ) (σ : ℂ → A →ₗ[ℂ] A) (β : ℝ) : Prop :=
  ∀ (t : ℝ) (a b : A),
    ω (a * σ ((t : ℂ) + Complex.I * (β : ℂ)) b) = ω (σ (t : ℂ) b * a)

/-- Complex-time Heisenberg modular flow generated by `K : A` on any unital `C*`-algebra `A`:
`cstarFlow K z a = exp((i z) • K) * a * exp(-(i z) • K)`. -/
noncomputable def cstarFlow {A : Type*} [CStarAlgebra A] (K : A) (z : ℂ) (a : A) : A :=
  NormedSpace.exp ((Complex.I * z) • K) * a * NormedSpace.exp (-(Complex.I * z) • K)

theorem cstarFlow_zero {A : Type*} [CStarAlgebra A] (K a : A) :
    cstarFlow K 0 a = a := by
  simp [cstarFlow, NormedSpace.exp_zero]

theorem cstarFlow_add {A : Type*} [CStarAlgebra A] (K : A) (z w : ℂ) (a : A) :
    cstarFlow K (z + w) a = cstarFlow K z (cstarFlow K w a) := by
  letI : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hcomm1 : Commute ((Complex.I * z) • K) ((Complex.I * w) • K) :=
    (Commute.refl K).smul_left _ |>.smul_right _
  have hcomm2 : Commute (-(Complex.I * w) • K) (-(Complex.I * z) • K) :=
    (Commute.refl K).smul_left _ |>.smul_right _
  have hexp1 : NormedSpace.exp ((Complex.I * (z + w)) • K) =
      NormedSpace.exp ((Complex.I * z) • K) * NormedSpace.exp ((Complex.I * w) • K) := by
    rw [mul_add, add_smul]
    exact NormedSpace.exp_add_of_commute hcomm1
  have hexp2 : NormedSpace.exp (-(Complex.I * (z + w)) • K) =
      NormedSpace.exp (-(Complex.I * w) • K) * NormedSpace.exp (-(Complex.I * z) • K) := by
    have hneg : -(Complex.I * (z + w)) • K = (-(Complex.I * w) • K) + (-(Complex.I * z) • K) := by
      rw [← add_smul]
      congr 1
      ring
    rw [hneg]
    exact NormedSpace.exp_add_of_commute hcomm2
  unfold cstarFlow
  rw [hexp1, hexp2]
  simp only [mul_assoc]

theorem cstarFlow_real_unitary {A : Type*} [CStarAlgebra A] {K : A} (hK : IsSelfAdjoint K)
    (t : ℝ) :
    star (NormedSpace.exp ((Complex.I * (t : ℂ)) • K)) =
      NormedSpace.exp (-(Complex.I * (t : ℂ)) • K) := by
  rw [NormedSpace.star_exp, star_smul, star_mul', Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I, hK.star_eq]
  congr 1
  ring

/-- `cstarFlow K (t : ℂ)` packaged as a unital `StarAlgEquiv` (`*-automorphism`) for any
self-adjoint `K : A` and real `t : ℝ`. -/
noncomputable def cstarFlowStarAut {A : Type*} [CStarAlgebra A] {K : A} (hK : IsSelfAdjoint K)
    (t : ℝ) : A ≃⋆ₐ[ℂ] A where
  toFun := cstarFlow K (t : ℂ)
  invFun := cstarFlow K (-t : ℂ)
  left_inv a := by
    rw [← cstarFlow_add, neg_add_cancel, cstarFlow_zero]
  right_inv a := by
    rw [← cstarFlow_add, add_neg_cancel, cstarFlow_zero]
  map_mul' a b := by
    letI : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    have hinv : NormedSpace.exp (-(Complex.I * (t : ℂ)) • K) *
        NormedSpace.exp ((Complex.I * (t : ℂ)) • K) = 1 := by
      rw [← NormedSpace.exp_add_of_commute ((Commute.refl K).smul_left _ |>.smul_right _),
        ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
    unfold cstarFlow
    calc NormedSpace.exp ((Complex.I * (t : ℂ)) • K) * (a * b) *
          NormedSpace.exp (-(Complex.I * (t : ℂ)) • K)
        = NormedSpace.exp ((Complex.I * (t : ℂ)) • K) * a * 1 * b *
            NormedSpace.exp (-(Complex.I * (t : ℂ)) • K) := by simp only [mul_one, mul_assoc]
      _ = NormedSpace.exp ((Complex.I * (t : ℂ)) • K) * a *
            (NormedSpace.exp (-(Complex.I * (t : ℂ)) • K) *
              NormedSpace.exp ((Complex.I * (t : ℂ)) • K)) *
            b * NormedSpace.exp (-(Complex.I * (t : ℂ)) • K) := by rw [hinv]
      _ = cstarFlow K (t : ℂ) a * cstarFlow K (t : ℂ) b := by simp only [cstarFlow, mul_assoc]
  map_add' a b := by simp only [cstarFlow, mul_add, add_mul]
  map_smul' c a := by simp only [cstarFlow, mul_smul_comm, smul_mul_assoc]
  map_star' a := by
    unfold cstarFlow
    rw [star_mul, star_mul, cstarFlow_real_unitary hK t, ← cstarFlow_real_unitary hK t,
      star_star, mul_assoc]

/-- Linear-map view of complex-time `cstarFlow K z` on `A`. -/
noncomputable def cstarFlowLM {A : Type*} [CStarAlgebra A] (K : A) (z : ℂ) : A →ₗ[ℂ] A where
  toFun := cstarFlow K z
  map_add' a b := by simp only [cstarFlow, mul_add, add_mul]
  map_smul' c a := by simp only [cstarFlow, mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

/-- **Entire Analytic Strip of `cstarFlow` (`cstarFlow_analytic`):**
For any bounded functional `ω : A →L[ℂ] ℂ` and `a, b : A`, `z ↦ ω (a * cstarFlow K z b)` is
complex-differentiable everywhere on `ℂ` (hence analytic on every KMS strip `0 ≤ Im z ≤ β`). -/
theorem cstarFlow_analytic {A : Type*} [CStarAlgebra A] (K : A)
    (ω : A →L[ℂ] ℂ) (a b : A) :
    Differentiable ℂ (fun z : ℂ => ω (a * cstarFlow K z b)) := by
  have h1 : Differentiable ℂ (fun z : ℂ => (Complex.I * z) • K) :=
    ((differentiable_const Complex.I).mul differentiable_id).smul_const K
  have h2 : Differentiable ℂ (fun z : ℂ => -(Complex.I * z) • K) :=
    (((differentiable_const Complex.I).mul differentiable_id).neg).smul_const K
  have he1 : Differentiable ℂ (fun z : ℂ => NormedSpace.exp ((Complex.I * z) • K)) :=
    fun z => (NormedSpace.exp_analytic ((Complex.I * z) • K)).differentiableAt.comp z (h1 z)
  have he2 : Differentiable ℂ (fun z : ℂ => NormedSpace.exp (-(Complex.I * z) • K)) :=
    fun z => (NormedSpace.exp_analytic (-(Complex.I * z) • K)).differentiableAt.comp z (h2 z)
  have hprod : Differentiable ℂ (fun z : ℂ => a * cstarFlow K z b) := by
    have heq : (fun z : ℂ => a * cstarFlow K z b) =
        fun z : ℂ => (a * (NormedSpace.exp ((Complex.I * z) • K) * b)) *
          NormedSpace.exp (-(Complex.I * z) • K) := by
      funext z
      simp only [cstarFlow, mul_assoc]
    rw [heq]
    exact (((he1.mul_const b).const_mul a)).mul he2
  exact fun z => ω.differentiableAt.comp z (hprod z)

/-- **General `C*`-Algebraic Gibbs KMS Theorem (`cstar_gibbs_satisfies_kms`):**
Given a bounded tracial functional `τ : A →L[ℂ] ℂ`, a generator `K : A`, and `β : ℝ` with
nonzero partition function `Z = τ (exp (-β • K))`, the normalized Gibbs functional
`ω(a) = τ (exp (-β • K) * a) / Z` satisfies `IsKMSState ω (cstarFlowLM K) β`. -/
theorem cstar_gibbs_satisfies_kms {A : Type*} [CStarAlgebra A]
    (τ : A →L[ℂ] ℂ) (hτ : ∀ x y : A, τ (x * y) = τ (y * x))
    (K : A) (β : ℝ) :
    let expNeg := NormedSpace.exp ((-β : ℂ) • K)
    let Z : ℂ := τ expNeg
    let ω : A →ₗ[ℂ] ℂ :=
      { toFun := fun a => τ (expNeg * a) / Z
        map_add' := fun a b => by simp only [mul_add, map_add, add_div]
        map_smul' := fun c a => by simp only [mul_smul_comm, map_smul, smul_eq_mul, mul_div_assoc,
          RingHom.id_apply] }
    IsKMSState ω (cstarFlowLM K) β := by
  intro expNeg Z ω t a b
  letI : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hcomm_b : Commute ((-β : ℂ) • K) ((Complex.I * (t : ℂ)) • K) :=
    (Commute.refl K).smul_left _ |>.smul_right _
  have hcomm_t : Commute (-(Complex.I * (t : ℂ)) • K) ((β : ℂ) • K) :=
    (Commute.refl K).smul_left _ |>.smul_right _
  have hexpL : NormedSpace.exp ((Complex.I * ((t : ℂ) + Complex.I * (β : ℂ))) • K) =
      expNeg * NormedSpace.exp ((Complex.I * (t : ℂ)) • K) := by
    have hsc : (Complex.I * ((t : ℂ) + Complex.I * (β : ℂ))) • K =
        ((-β : ℂ) • K) + ((Complex.I * (t : ℂ)) • K) := by
      rw [← add_smul]
      congr 1
      calc Complex.I * ((t : ℂ) + Complex.I * (β : ℂ))
          = Complex.I * (t : ℂ) + (Complex.I * Complex.I) * (β : ℂ) := by ring
        _ = (-β : ℂ) + Complex.I * (t : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hsc]
    exact NormedSpace.exp_add_of_commute hcomm_b
  have hexpR : NormedSpace.exp (-(Complex.I * ((t : ℂ) + Complex.I * (β : ℂ))) • K) =
      NormedSpace.exp (-(Complex.I * (t : ℂ)) • K) * NormedSpace.exp ((β : ℂ) • K) := by
    have hsc : -(Complex.I * ((t : ℂ) + Complex.I * (β : ℂ))) • K =
        (-(Complex.I * (t : ℂ)) • K) + ((β : ℂ) • K) := by
      rw [← add_smul]
      congr 1
      calc -(Complex.I * ((t : ℂ) + Complex.I * (β : ℂ)))
          = -(Complex.I * (t : ℂ)) - (Complex.I * Complex.I) * (β : ℂ) := by ring
        _ = -(Complex.I * (t : ℂ)) + (β : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hsc]
    exact NormedSpace.exp_add_of_commute hcomm_t
  have hInv : NormedSpace.exp ((β : ℂ) • K) * expNeg = 1 := by
    dsimp only [expNeg]
    rw [← NormedSpace.exp_add_of_commute ((Commute.refl K).smul_left _ |>.smul_right _),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  dsimp only [ω, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  change τ (expNeg * (a * cstarFlow K ((t : ℂ) + Complex.I * (β : ℂ)) b)) =
    τ (expNeg * (cstarFlow K (t : ℂ) b * a))
  have hFlowEq : cstarFlow K ((t : ℂ) + Complex.I * (β : ℂ)) b =
      expNeg * cstarFlow K (t : ℂ) b * NormedSpace.exp ((β : ℂ) • K) := by
    unfold cstarFlow
    rw [hexpL, hexpR]
    simp only [mul_assoc]
  rw [hFlowEq]
  calc τ (expNeg * (a * (expNeg * cstarFlow K (t : ℂ) b * NormedSpace.exp ((β : ℂ) • K))))
      = τ ((expNeg * a * expNeg * cstarFlow K (t : ℂ) b) * NormedSpace.exp ((β : ℂ) • K)) := by
          simp only [mul_assoc]
    _ = τ (NormedSpace.exp ((β : ℂ) • K) * (expNeg * a * expNeg * cstarFlow K (t : ℂ) b)) :=
          hτ _ _
    _ = τ ((NormedSpace.exp ((β : ℂ) • K) * expNeg) * a * expNeg * cstarFlow K (t : ℂ) b) := by
          simp only [mul_assoc]
    _ = τ (a * (expNeg * cstarFlow K (t : ℂ) b)) := by
          rw [hInv, one_mul]; simp only [mul_assoc]
    _ = τ (expNeg * cstarFlow K (t : ℂ) b * a) := hτ _ _
    _ = τ (expNeg * (cstarFlow K (t : ℂ) b * a)) := by rw [mul_assoc]

/-! ### Finite-Dimensional Modular Automorphism (`β = 1`) & KMS Theorem -/

/-- Complex-time algebraic flow generated by `K : Matrix n n ℂ` on `Matrix n n ℂ`:
`matrixFlow K z a = exp((i z) • K) * a * exp(-(i z) • K)`. -/
noncomputable def matrixFlow {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun a := NormedSpace.exp ((Complex.I * z) • K) * a * NormedSpace.exp (-(Complex.I * z) • K)
  map_add' a b := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c a := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- Expectation linear functional `a ↦ (ρ.mat * a).trace` of a finite `DensityState n`. -/
noncomputable def densityExpectation {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) : Matrix n n ℂ →ₗ[ℂ] ℂ where
  toFun a := (ρ.mat * a).trace
  map_add' a b := by simp only [Matrix.mul_add, Matrix.trace_add]
  map_smul' c a := by simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]

/-- Construct a `PosSpectralWitness` directly from `IsPosDef A`. -/
noncomputable def posSpectralWitnessOfPosDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsPosDef A) : PosSpectralWitness A where
  toSpectralWitness := SpectralWitness.ofHermitian hA.1
  pos := (Matrix.IsHermitian.posDef_iff_eigenvalues_pos hA.1).mp (isPosDef_iff_mathlib.mp hA)

/-- Modular Hamiltonian `K_mod = -log ρ` associated with a `PosSpectralWitness w` of `ρ.mat`. -/
noncomputable def modularGenerator {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : PosSpectralWitness A) : Matrix n n ℂ :=
  w.toSpectralWitness.funcApply (fun x => -Real.log x)

theorem modularGenerator_exp_neg_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : PosSpectralWitness A) :
    NormedSpace.exp (-modularGenerator w) = A := by
  let U : (Matrix n n ℂ)ˣ := ⟨w.U, w.Uᴴ, w.unitary.2, w.unitary.1⟩
  have hConj : -modularGenerator w =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (Real.log (w.eigs i) : ℂ)) *
        ((U⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
    change -(w.U * Matrix.diagonal (fun i => ((-Real.log (w.eigs i) : ℝ) : ℂ)) * w.Uᴴ) = _
    rw [← Matrix.neg_mul, ← Matrix.mul_neg, Matrix.diagonal_neg]
    congr 1
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hConj, Matrix.exp_units_conj, Matrix.exp_diagonal]
  have hDiag : NormedSpace.exp (fun i : n => (Real.log (w.eigs i) : ℂ)) =
      fun i : n => (w.eigs i : ℂ) := by
    ext i
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Real.exp_log (w.pos i)]
  rw [hDiag]
  exact w.decomp.symm

theorem modularGenerator_exp_eq_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (w : PosSpectralWitness A) :
    NormedSpace.exp (modularGenerator w) = A⁻¹ := by
  let U : (Matrix n n ℂ)ˣ := ⟨w.U, w.Uᴴ, w.unitary.2, w.unitary.1⟩
  have hConj : modularGenerator w =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((-Real.log (w.eigs i) : ℝ) : ℂ)) *
        ((U⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := rfl
  rw [hConj, Matrix.exp_units_conj, Matrix.exp_diagonal]
  have hDiag : NormedSpace.exp (fun i : n => ((-Real.log (w.eigs i) : ℝ) : ℂ)) =
      fun i : n => ((w.eigs i)⁻¹ : ℂ) := by
    ext i
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
    push_cast
    rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log (w.pos i)]
  rw [hDiag, w.inv_eq_funcApply]
  simp only [SpectralWitness.funcApply, Complex.ofReal_inv]
  rfl

/-- **Finite-Dimensional Modular Automorphism KMS Theorem (`modular_automorphism_satisfies_kms`):**
Every full-rank faithful `DensityState n` (`IsPosDef ρ.mat`) satisfies the modular KMS condition
at inverse temperature `β = 1` under the modular flow `matrixFlow (modularGenerator (posSpectralWitnessOfPosDef hρ))`. -/
theorem modular_automorphism_satisfies_kms {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) (hρ : IsPosDef ρ.mat) :
    let K := modularGenerator (posSpectralWitnessOfPosDef hρ)
    IsKMSState (densityExpectation ρ) (matrixFlow K) 1 := by
  intro K t a b
  let w := posSpectralWitnessOfPosDef hρ
  have hcomm_b : Commute ((-1 : ℂ) • K) ((Complex.I * (t : ℂ)) • K) :=
    (Commute.refl K).smul_left _ |>.smul_right _
  have hcomm_t : Commute (-(Complex.I * (t : ℂ)) • K) ((1 : ℂ) • K) :=
    (Commute.refl K).smul_left _ |>.smul_right _
  have hexpL : NormedSpace.exp ((Complex.I * ((t : ℂ) + Complex.I * (1 : ℂ))) • K) =
      NormedSpace.exp (-K) * NormedSpace.exp ((Complex.I * (t : ℂ)) • K) := by
    have hsc : (Complex.I * ((t : ℂ) + Complex.I * (1 : ℂ))) • K =
        ((-1 : ℂ) • K) + ((Complex.I * (t : ℂ)) • K) := by
      rw [← add_smul]
      congr 1
      calc Complex.I * ((t : ℂ) + Complex.I * (1 : ℂ))
          = Complex.I * (t : ℂ) + Complex.I * Complex.I := by ring
        _ = (-1 : ℂ) + Complex.I * (t : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hsc, Matrix.exp_add_of_commute _ _ hcomm_b, neg_one_smul]
  have hexpR : NormedSpace.exp (-(Complex.I * ((t : ℂ) + Complex.I * (1 : ℂ))) • K) =
      NormedSpace.exp (-(Complex.I * (t : ℂ)) • K) * NormedSpace.exp K := by
    have hsc : -(Complex.I * ((t : ℂ) + Complex.I * (1 : ℂ))) • K =
        (-(Complex.I * (t : ℂ)) • K) + ((1 : ℂ) • K) := by
      rw [← add_smul]
      congr 1
      calc -(Complex.I * ((t : ℂ) + Complex.I * (1 : ℂ)))
          = -(Complex.I * (t : ℂ)) - Complex.I * Complex.I := by ring
        _ = -(Complex.I * (t : ℂ)) + (1 : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hsc, Matrix.exp_add_of_commute _ _ hcomm_t, one_smul]
  letI := hρ.invertible
  have hInv : ρ.mat⁻¹ * ρ.mat = 1 := Matrix.inv_mul_of_invertible ρ.mat
  change (ρ.mat * (a * matrixFlow K ((t : ℂ) + Complex.I * ((1 : ℝ) : ℂ)) b)).trace =
    (ρ.mat * (matrixFlow K (t : ℂ) b * a)).trace
  simp only [Complex.ofReal_one, matrixFlow, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hexpL, hexpR, modularGenerator_exp_neg_eq w, modularGenerator_exp_eq_inv w]
  calc (ρ.mat * (a * (ρ.mat * NormedSpace.exp ((Complex.I * (t : ℂ)) • K) * b *
        (NormedSpace.exp (-(Complex.I * (t : ℂ)) • K) * ρ.mat⁻¹)))).trace
      = ((ρ.mat * a * ρ.mat * (NormedSpace.exp ((Complex.I * (t : ℂ)) • K) * b *
          NormedSpace.exp (-(Complex.I * (t : ℂ)) • K))) * ρ.mat⁻¹).trace := by
          simp only [Matrix.mul_assoc]
    _ = (ρ.mat⁻¹ * (ρ.mat * a * ρ.mat * (NormedSpace.exp ((Complex.I * (t : ℂ)) • K) * b *
          NormedSpace.exp (-(Complex.I * (t : ℂ)) • K)))).trace :=
          Matrix.trace_mul_comm _ _
    _ = ((ρ.mat⁻¹ * ρ.mat) * a * (ρ.mat * (NormedSpace.exp ((Complex.I * (t : ℂ)) • K) * b *
          NormedSpace.exp (-(Complex.I * (t : ℂ)) • K)))).trace := by
          simp only [Matrix.mul_assoc]
    _ = (a * (ρ.mat * (NormedSpace.exp ((Complex.I * (t : ℂ)) • K) * b *
          NormedSpace.exp (-(Complex.I * (t : ℂ)) • K)))).trace := by
          rw [hInv, Matrix.one_mul]
    _ = ((ρ.mat * (NormedSpace.exp ((Complex.I * (t : ℂ)) • K) * b *
          NormedSpace.exp (-(Complex.I * (t : ℂ)) • K))) * a).trace :=
          Matrix.trace_mul_comm _ _
    _ = (ρ.mat * (NormedSpace.exp ((Complex.I * (t : ℂ)) • K) * b *
          NormedSpace.exp (-(Complex.I * (t : ℂ)) • K) * a)).trace := by
          simp only [Matrix.mul_assoc]

/-! ### Bisognano–Wichmann / Unruh Temperature Bridge & Countermodel Wall -/

/-- Unruh temperature `T_Unruh = a / (2π)` (in natural units `ℏ = c = k_B = 1`) for proper
acceleration `a : ℝ`. -/
noncomputable def unruhTemperature (a : ℝ) : ℝ :=
  a / (2 * Real.pi)

/-- Rindler inverse temperature `β_Rindler = 2π / a` for proper acceleration `a : ℝ`. -/
noncomputable def rindlerInverseTemp (a : ℝ) : ℝ :=
  2 * Real.pi / a

theorem unruhTemperature_mul_rindlerInverseTemp {a : ℝ} (ha : a ≠ 0) :
    unruhTemperature a * rindlerInverseTemp a = 1 := by
  unfold unruhTemperature rindlerInverseTemp
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity [Real.pi_pos]
  field_simp [ha, hpi]

theorem unruhTemperature_pos {a : ℝ} (ha : 0 < a) :
    0 < unruhTemperature a :=
  div_pos ha (by positivity [Real.pi_pos])

/-- **Bisognano–Wichmann / Unruh Temperature Bridge (General `C*`-Algebraic Form):**
Whenever the Rindler wedge modular generator `K_wedge : A` aligns with the Rindler boost
generator `H_boost : A` scaled by `β_Rindler = 2π / a` (`K_wedge = ((2π / a : ℝ) : ℂ) • H_boost`,
`0 < a`), any algebraic state `ω : A →ₗ[ℂ] ℂ` satisfying the `β = 1` modular KMS condition
for `cstarFlowLM K_wedge` automatically satisfies the KMS condition for the Rindler boost flow
`cstarFlowLM H_boost` at inverse temperature `β_Rindler = 2π / a` (Unruh temperature
`T_Unruh = a / (2π)`). -/
theorem bisognano_wichmann_unruh_kms_temperature {A : Type*} [CStarAlgebra A]
    (ω : A →ₗ[ℂ] ℂ) (K_wedge H_boost : A) {a : ℝ} (ha : 0 < a)
    (hBW : K_wedge = ((rindlerInverseTemp a : ℝ) : ℂ) • H_boost)
    (hModKMS : IsKMSState ω (cstarFlowLM K_wedge) 1) :
    IsKMSState ω (cstarFlowLM H_boost) (rindlerInverseTemp a) ∧
    0 < unruhTemperature a ∧
    unruhTemperature a * rindlerInverseTemp a = 1 := by
  have ha_ne : a ≠ 0 := ha.ne'
  have hScale : ∀ z : ℂ,
      cstarFlow H_boost z = cstarFlow K_wedge (((unruhTemperature a : ℝ) : ℂ) * z) := by
    intro z
    funext x
    unfold cstarFlow
    have hL : (Complex.I * z) • H_boost =
        (Complex.I * (((unruhTemperature a : ℝ) : ℂ) * z)) • K_wedge := by
      rw [hBW, smul_smul]
      congr 1
      have hMul : ((unruhTemperature a : ℝ) : ℂ) * ((rindlerInverseTemp a : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, unruhTemperature_mul_rindlerInverseTemp ha_ne, Complex.ofReal_one]
      calc Complex.I * z = Complex.I * (1 * z) := by rw [one_mul]
        _ = Complex.I * ((((unruhTemperature a : ℝ) : ℂ) *
              ((rindlerInverseTemp a : ℝ) : ℂ)) * z) := by rw [hMul]
        _ = Complex.I * (((unruhTemperature a : ℝ) : ℂ) * z) *
              ((rindlerInverseTemp a : ℝ) : ℂ) := by ring
    have hR : -(Complex.I * z) • H_boost =
        -(Complex.I * (((unruhTemperature a : ℝ) : ℂ) * z)) • K_wedge := by
      rw [neg_smul, neg_smul, hL]
    rw [hL, hR]
  refine ⟨fun t x y => ?_, unruhTemperature_pos ha, unruhTemperature_mul_rindlerInverseTemp ha_ne⟩
  change ω (x * cstarFlow H_boost ((t : ℂ) + Complex.I * (rindlerInverseTemp a : ℂ)) y) =
    ω (cstarFlow H_boost (t : ℂ) y * x)
  rw [hScale, hScale]
  have hArg1 : ((unruhTemperature a : ℝ) : ℂ) * ((t : ℂ) + Complex.I * (rindlerInverseTemp a : ℂ)) =
      (((unruhTemperature a * t : ℝ) : ℂ) + Complex.I * ((1 : ℝ) : ℂ)) := by
    have hMul : ((unruhTemperature a : ℝ) : ℂ) * ((rindlerInverseTemp a : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, unruhTemperature_mul_rindlerInverseTemp ha_ne, Complex.ofReal_one]
    calc ((unruhTemperature a : ℝ) : ℂ) * ((t : ℂ) + Complex.I * (rindlerInverseTemp a : ℂ))
        = (((unruhTemperature a : ℝ) : ℂ) * (t : ℂ)) +
            Complex.I * (((unruhTemperature a : ℝ) : ℂ) * ((rindlerInverseTemp a : ℝ) : ℂ)) := by ring
      _ = ((unruhTemperature a * t : ℝ) : ℂ) + Complex.I * ((1 : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, hMul, Complex.ofReal_one]
  have hArg2 : ((unruhTemperature a : ℝ) : ℂ) * (t : ℂ) = ((unruhTemperature a * t : ℝ) : ℂ) :=
    (Complex.ofReal_mul _ _).symm
  rw [hArg1, hArg2]
  exact hModKMS (unruhTemperature a * t) x y

/-- **Bisognano–Wichmann / Unruh Bridge (Finite / Hyperfinite Matrix Slice Form):**
Under generator alignment `K_wedge = ((2π / a : ℝ) : ℂ) • H_boost` (`0 < a`), any full-rank
`DensityState n` (`IsPosDef ρ.mat`) whose modular generator `modularGenerator` equals `K_wedge`
satisfies `IsKMSState (densityExpectation ρ) (matrixFlow H_boost) (rindlerInverseTemp a)` at
Unruh temperature `T_Unruh = a / (2π)`. -/
theorem matrix_bisognano_wichmann_unruh_kms {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) (hρ : IsPosDef ρ.mat) (H_boost : Matrix n n ℂ) {a : ℝ} (ha : 0 < a)
    (hBW : modularGenerator (posSpectralWitnessOfPosDef hρ) =
      ((rindlerInverseTemp a : ℝ) : ℂ) • H_boost) :
    IsKMSState (densityExpectation ρ) (matrixFlow H_boost) (rindlerInverseTemp a) ∧
    0 < unruhTemperature a ∧
    unruhTemperature a * rindlerInverseTemp a = 1 := by
  have hMod := modular_automorphism_satisfies_kms ρ hρ
  have ha_ne : a ≠ 0 := ha.ne'
  have hScale : ∀ z : ℂ,
      matrixFlow H_boost z =
        matrixFlow (modularGenerator (posSpectralWitnessOfPosDef hρ))
          (((unruhTemperature a : ℝ) : ℂ) * z) := by
    intro z
    apply LinearMap.ext
    intro x
    change NormedSpace.exp ((Complex.I * z) • H_boost) * x *
        NormedSpace.exp (-(Complex.I * z) • H_boost) =
      NormedSpace.exp ((Complex.I * (((unruhTemperature a : ℝ) : ℂ) * z)) •
        modularGenerator (posSpectralWitnessOfPosDef hρ)) * x *
      NormedSpace.exp (-(Complex.I * (((unruhTemperature a : ℝ) : ℂ) * z)) •
        modularGenerator (posSpectralWitnessOfPosDef hρ))
    have hL : (Complex.I * z) • H_boost =
        (Complex.I * (((unruhTemperature a : ℝ) : ℂ) * z)) •
          modularGenerator (posSpectralWitnessOfPosDef hρ) := by
      rw [hBW, smul_smul]
      congr 1
      have hMul : ((unruhTemperature a : ℝ) : ℂ) * ((rindlerInverseTemp a : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, unruhTemperature_mul_rindlerInverseTemp ha_ne, Complex.ofReal_one]
      calc Complex.I * z = Complex.I * (1 * z) := by rw [one_mul]
        _ = Complex.I * ((((unruhTemperature a : ℝ) : ℂ) *
              ((rindlerInverseTemp a : ℝ) : ℂ)) * z) := by rw [hMul]
        _ = Complex.I * (((unruhTemperature a : ℝ) : ℂ) * z) *
              ((rindlerInverseTemp a : ℝ) : ℂ) := by ring
    have hR : -(Complex.I * z) • H_boost =
        -(Complex.I * (((unruhTemperature a : ℝ) : ℂ) * z)) •
          modularGenerator (posSpectralWitnessOfPosDef hρ) := by
      rw [neg_smul, neg_smul, hL]
    rw [hL, hR]
  refine ⟨fun t x y => ?_, unruhTemperature_pos ha, unruhTemperature_mul_rindlerInverseTemp ha_ne⟩
  change densityExpectation ρ
      (x * matrixFlow H_boost ((t : ℂ) + Complex.I * (rindlerInverseTemp a : ℂ)) y) =
    densityExpectation ρ (matrixFlow H_boost (t : ℂ) y * x)
  rw [hScale, hScale]
  have hArg1 : ((unruhTemperature a : ℝ) : ℂ) * ((t : ℂ) + Complex.I * (rindlerInverseTemp a : ℂ)) =
      (((unruhTemperature a * t : ℝ) : ℂ) + Complex.I * ((1 : ℝ) : ℂ)) := by
    have hMul : ((unruhTemperature a : ℝ) : ℂ) * ((rindlerInverseTemp a : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, unruhTemperature_mul_rindlerInverseTemp ha_ne, Complex.ofReal_one]
    calc ((unruhTemperature a : ℝ) : ℂ) * ((t : ℂ) + Complex.I * (rindlerInverseTemp a : ℂ))
        = (((unruhTemperature a : ℝ) : ℂ) * (t : ℂ)) +
            Complex.I * (((unruhTemperature a : ℝ) : ℂ) * ((rindlerInverseTemp a : ℝ) : ℂ)) := by ring
      _ = ((unruhTemperature a * t : ℝ) : ℂ) + Complex.I * ((1 : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, hMul, Complex.ofReal_one]
  have hArg2 : ((unruhTemperature a : ℝ) : ℂ) * (t : ℂ) = ((unruhTemperature a * t : ℝ) : ℂ) :=
    (Complex.ofReal_mul _ _).symm
  rw [hArg1, hArg2]
  exact hMod (unruhTemperature a * t) x y

/-- Two-level Rindler boost Hamiltonian `H_boost = diag(0, 1)` on `Fin 2`. -/
def qubitRindlerBoostGen : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun i : Fin 2 => if i = 0 then (0 : ℂ) else 1)

/-- Normalized thermal Unruh–Gibbs state `ρ_R(a) = diag(1 / Z, exp(-2π / a) / Z)` on `Fin 2`. -/
noncomputable def rindlerUnruhGibbsState (a : ℝ) : DensityState (Fin 2) :=
  let β : ℝ := rindlerInverseTemp a
  let w0 : ℝ := 1 / (1 + Real.exp (-β))
  let w1 : ℝ := Real.exp (-β) / (1 + Real.exp (-β))
  let d : Fin 2 → ℝ := fun i => if i = 0 then w0 else w1
  have hden : 0 < 1 + Real.exp (-β) := by positivity [Real.exp_pos (-β)]
  { mat := Matrix.diagonal (fun i : Fin 2 => (d i : ℂ))
    psd := IsPosSemidef.diagonal fun i => by
      fin_cases i
      · change 0 ≤ (if (0 : Fin 2) = 0 then w0 else w1)
        rw [if_pos rfl]
        dsimp only [w0]
        positivity
      · change 0 ≤ (if (1 : Fin 2) = 0 then w0 else w1)
        rw [if_neg (by decide)]
        dsimp only [w1]
        positivity
    trace_one := by
      rw [Matrix.trace_diagonal, Fin.sum_univ_two]
      have h0 : d 0 = w0 := if_pos rfl
      have h1 : d 1 = w1 := if_neg (by decide)
      rw [h0, h1, ← Complex.ofReal_add]
      have hsum : w0 + w1 = 1 := by
        dsimp only [w0, w1]
        have hne : 1 + Real.exp (-β) ≠ 0 := hden.ne'
        field_simp [hne]
      rw [hsum, Complex.ofReal_one] }

/-- **Concrete Qubit Unruh–Gibbs KMS Witness (`qubit_rindler_unruh_kms_witness`):**
For every proper acceleration `a > 0`, `rindlerUnruhGibbsState a` satisfies the KMS condition
with respect to the Rindler boost flow `matrixFlow qubitRindlerBoostGen` at inverse temperature
`β_Rindler = 2π / a` (`0 < unruhTemperature a`). -/
theorem qubit_rindler_unruh_kms_witness (a : ℝ) (ha : 0 < a) :
    IsKMSState (densityExpectation (rindlerUnruhGibbsState a))
      (matrixFlow qubitRindlerBoostGen) (rindlerInverseTemp a) ∧
    0 < unruhTemperature a := by
  refine ⟨fun t x y => ?_, unruhTemperature_pos ha⟩
  let β : ℝ := rindlerInverseTemp a
  let Z : ℝ := 1 + Real.exp (-β)
  let d : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
  have hH_diag : qubitRindlerBoostGen = Matrix.diagonal (fun i : Fin 2 => (d i : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [qubitRindlerBoostGen, d]
  have hexp_eval : ∀ z : ℂ,
      NormedSpace.exp (z • qubitRindlerBoostGen) =
        Matrix.diagonal (fun i : Fin 2 => Complex.exp (z * (d i : ℂ))) := by
    intro z
    rw [hH_diag, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
    congr 1
    ext i
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Pi.smul_apply, smul_eq_mul]
  have hExpDiag : (fun i : Fin 2 => Complex.exp ((-β : ℂ) * (d i : ℂ))) =
      fun i : Fin 2 => if i = 0 then (1 : ℂ) else (Real.exp (-β) : ℂ) := by
    ext i
    fin_cases i
    · simp [d]
    · change Complex.exp ((-β : ℂ) * ((if (1 : Fin 2) = 0 then (0 : ℝ) else 1 : ℝ) : ℂ)) =
        if (1 : Fin 2) = 0 then (1 : ℂ) else (Real.exp (-β) : ℂ)
      rw [if_neg (by decide), if_neg (by decide), Complex.ofReal_one, mul_one,
        ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  have hρ_eq : (rindlerUnruhGibbsState a).mat =
      ((1 / Z : ℝ) : ℂ) • NormedSpace.exp ((-β : ℂ) • qubitRindlerBoostGen) := by
    rw [hexp_eval, hExpDiag]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [rindlerUnruhGibbsState, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      fin_cases i
      · rw [if_pos (by decide), if_pos (by decide)]
        simp [β, Z]
      · rw [if_neg (by decide), if_neg (by decide), ← Complex.ofReal_mul]
        congr 1
        dsimp only [β, Z]
        ring
    · simp only [rindlerUnruhGibbsState, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij, smul_zero]
  have hcomm_b : Commute ((-β : ℂ) • qubitRindlerBoostGen)
      ((Complex.I * (t : ℂ)) • qubitRindlerBoostGen) :=
    (Commute.refl _).smul_left _ |>.smul_right _
  have hcomm_t : Commute (-(Complex.I * (t : ℂ)) • qubitRindlerBoostGen)
      ((β : ℂ) • qubitRindlerBoostGen) :=
    (Commute.refl _).smul_left _ |>.smul_right _
  have hexpL : NormedSpace.exp ((Complex.I * ((t : ℂ) + Complex.I * (β : ℂ))) •
        qubitRindlerBoostGen) =
      NormedSpace.exp ((-β : ℂ) • qubitRindlerBoostGen) *
        NormedSpace.exp ((Complex.I * (t : ℂ)) • qubitRindlerBoostGen) := by
    have hsc : (Complex.I * ((t : ℂ) + Complex.I * (β : ℂ))) • qubitRindlerBoostGen =
        ((-β : ℂ) • qubitRindlerBoostGen) + ((Complex.I * (t : ℂ)) • qubitRindlerBoostGen) := by
      rw [← add_smul]
      congr 1
      calc Complex.I * ((t : ℂ) + Complex.I * (β : ℂ))
          = Complex.I * (t : ℂ) + (Complex.I * Complex.I) * (β : ℂ) := by ring
        _ = (-β : ℂ) + Complex.I * (t : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hsc]
    exact Matrix.exp_add_of_commute _ _ hcomm_b
  have hexpR : NormedSpace.exp (-(Complex.I * ((t : ℂ) + Complex.I * (β : ℂ))) •
        qubitRindlerBoostGen) =
      NormedSpace.exp (-(Complex.I * (t : ℂ)) • qubitRindlerBoostGen) *
        NormedSpace.exp ((β : ℂ) • qubitRindlerBoostGen) := by
    have hsc : -(Complex.I * ((t : ℂ) + Complex.I * (β : ℂ))) • qubitRindlerBoostGen =
        (-(Complex.I * (t : ℂ)) • qubitRindlerBoostGen) + ((β : ℂ) • qubitRindlerBoostGen) := by
      rw [← add_smul]
      congr 1
      calc -(Complex.I * ((t : ℂ) + Complex.I * (β : ℂ)))
          = -(Complex.I * (t : ℂ)) - (Complex.I * Complex.I) * (β : ℂ) := by ring
        _ = -(Complex.I * (t : ℂ)) + (β : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hsc]
    exact Matrix.exp_add_of_commute _ _ hcomm_t
  have hInv : NormedSpace.exp ((β : ℂ) • qubitRindlerBoostGen) *
      NormedSpace.exp ((-β : ℂ) • qubitRindlerBoostGen) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_right _),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  change ((rindlerUnruhGibbsState a).mat *
      (x * matrixFlow qubitRindlerBoostGen ((t : ℂ) + Complex.I * (β : ℂ)) y)).trace =
    ((rindlerUnruhGibbsState a).mat *
      (matrixFlow qubitRindlerBoostGen (t : ℂ) y * x)).trace
  rw [hρ_eq, Matrix.smul_mul, Matrix.trace_smul, Matrix.smul_mul, Matrix.trace_smul]
  congr 1
  simp only [matrixFlow, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hexpL, hexpR]
  let expNeg := NormedSpace.exp ((-β : ℂ) • qubitRindlerBoostGen)
  let y_t := NormedSpace.exp ((Complex.I * (t : ℂ)) • qubitRindlerBoostGen) * y *
    NormedSpace.exp (-(Complex.I * (t : ℂ)) • qubitRindlerBoostGen)
  calc (expNeg * (x * ((expNeg * NormedSpace.exp ((Complex.I * (t : ℂ)) • qubitRindlerBoostGen)) *
        y * (NormedSpace.exp (-(Complex.I * (t : ℂ)) • qubitRindlerBoostGen) *
          NormedSpace.exp ((β : ℂ) • qubitRindlerBoostGen))))).trace
      = ((expNeg * x * expNeg * y_t) * NormedSpace.exp ((β : ℂ) • qubitRindlerBoostGen)).trace := by
          simp only [y_t, Matrix.mul_assoc]
    _ = (NormedSpace.exp ((β : ℂ) • qubitRindlerBoostGen) *
          (expNeg * x * expNeg * y_t)).trace := Matrix.trace_mul_comm _ _
    _ = ((NormedSpace.exp ((β : ℂ) • qubitRindlerBoostGen) * expNeg) * x * expNeg * y_t).trace := by
          simp only [Matrix.mul_assoc]
    _ = (x * (expNeg * y_t)).trace := by
          rw [hInv, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = ((expNeg * y_t) * x).trace := Matrix.trace_mul_comm _ _
    _ = (expNeg * (y_t * x)).trace := by simp only [Matrix.mul_assoc]

/-- **Countermodel Wall — Trace-Splitting Alone Misses the Thermal Unruh Shift
(`unruh_shift_countermodel_wall_misaligned_boost`):**
Tracing out one subsystem of the maximally entangled Bell state `BellBlindness.bellPhiPlus`
produces the maximally mixed marginal `partialTraceB bellPhiPlus.mat = (1 / 2) • 1`
(corresponding to `K_wedge = 0`, infinite modular temperature, misaligned with
`(2π / a) • qubitRindlerBoostGen`). For EVERY proper acceleration `a > 0`, this trace-split
state FAILS `IsKMSState` with respect to `matrixFlow qubitRindlerBoostGen` at
`β_Rindler = 2π / a` (witnessed by raising/lowering operators `|0⟩⟨1|` and `|1⟩⟨0|`), proving
that entanglement trace-splitting alone does not yield the Unruh thermal shift without
Bisognano–Wichmann boost-to-modular generator alignment. -/
theorem unruh_shift_countermodel_wall_misaligned_boost (a : ℝ) (ha : 0 < a) :
    let ω_split : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun A => (partialTraceB bellPhiPlus.mat * A).trace
        map_add' := fun A B => by simp only [Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun c A => by
          simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply] }
    ¬ IsKMSState ω_split (matrixFlow qubitRindlerBoostGen) (rindlerInverseTemp a) := by
  intro ω_split hKMS
  let E01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
  let E10 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![1, 0]]
  have hSpec := hKMS 0 E01 E10
  simp only [Complex.ofReal_zero, zero_add] at hSpec
  have hFlow0 : matrixFlow qubitRindlerBoostGen 0 E10 = E10 := by
    simp [matrixFlow, NormedSpace.exp_zero]
  have hFlowI : matrixFlow qubitRindlerBoostGen (Complex.I * (rindlerInverseTemp a : ℂ)) E10 =
      ((Real.exp (-(rindlerInverseTemp a)) : ℝ) : ℂ) • E10 := by
    let β : ℝ := rindlerInverseTemp a
    have hH_diag : qubitRindlerBoostGen =
        Matrix.diagonal (fun i : Fin 2 => if i = 0 then (0 : ℂ) else 1) := rfl
    have hexpL : NormedSpace.exp ((Complex.I * (Complex.I * (β : ℂ))) • qubitRindlerBoostGen) =
        Matrix.diagonal (fun i : Fin 2 => if i = 0 then (1 : ℂ) else (Real.exp (-β) : ℂ)) := by
      have hsc : Complex.I * (Complex.I * (β : ℂ)) = (-β : ℂ) := by
        calc Complex.I * (Complex.I * (β : ℂ)) = (Complex.I * Complex.I) * (β : ℂ) := by ring
          _ = (-β : ℂ) := by rw [Complex.I_mul_I]; ring
      rw [hsc, hH_diag, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
      congr 1
      ext i
      fin_cases i
      · rw [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, if_pos (by decide), if_pos (by decide),
          mul_zero, NormedSpace.exp_zero]
      · rw [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, if_neg (by decide), if_neg (by decide),
          mul_one, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    have hexpR : NormedSpace.exp (-(Complex.I * (Complex.I * (β : ℂ))) • qubitRindlerBoostGen) =
        Matrix.diagonal (fun i : Fin 2 => if i = 0 then (1 : ℂ) else (Real.exp β : ℂ)) := by
      have hsc : -(Complex.I * (Complex.I * (β : ℂ))) = (β : ℂ) := by
        calc -(Complex.I * (Complex.I * (β : ℂ))) = -((Complex.I * Complex.I) * (β : ℂ)) := by ring
          _ = (β : ℂ) := by rw [Complex.I_mul_I]; ring
      rw [hsc, hH_diag, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
      congr 1
      ext i
      fin_cases i
      · rw [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, if_pos (by decide), if_pos (by decide),
          mul_zero, NormedSpace.exp_zero]
      · rw [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, if_neg (by decide), if_neg (by decide),
          mul_one, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp]
    change NormedSpace.exp ((Complex.I * (Complex.I * (β : ℂ))) • qubitRindlerBoostGen) * E10 *
        NormedSpace.exp (-(Complex.I * (Complex.I * (β : ℂ))) • qubitRindlerBoostGen) = _
    rw [hexpL, hexpR]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E10, Matrix.mul_apply, Fin.sum_univ_two, β]
  rw [hFlow0, hFlowI] at hSpec
  have hLHS : ω_split (E01 * (((Real.exp (-(rindlerInverseTemp a)) : ℝ) : ℂ) • E10)) =
      (((1 / 2 : ℝ) * Real.exp (-(rindlerInverseTemp a)) : ℝ) : ℂ) := by
    change (partialTraceB bellPhiPlus.mat *
      (E01 * (((Real.exp (-(rindlerInverseTemp a)) : ℝ) : ℂ) • E10))).trace = _
    rw [partialTraceB_bellPhiPlus]
    have hProd : E01 * E10 = Matrix.of ![![1, 0], ![0, 0]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [E01, E10, Matrix.mul_apply, Fin.sum_univ_two]
    rw [Matrix.mul_smul, hProd, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    have hTr : (Matrix.of ![![(1 : ℂ), 0], ![0, 0]]).trace = 1 := by
      simp [Matrix.trace, Fin.sum_univ_two]
    rw [hTr, mul_one, ← Complex.ofReal_mul]
  have hRHS : ω_split (E10 * E01) = ((1 / 2 : ℝ) : ℂ) := by
    change (partialTraceB bellPhiPlus.mat * (E10 * E01)).trace = _
    rw [partialTraceB_bellPhiPlus]
    have hProd : E10 * E01 = Matrix.of ![![0, 0], ![0, 1]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [E01, E10, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hProd, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    have hTr : (Matrix.of ![![(0 : ℂ), 0], ![0, 1]]).trace = 1 := by
      simp [Matrix.trace, Fin.sum_univ_two]
    rw [hTr, mul_one]
  rw [hLHS, hRHS] at hSpec
  have hRe : (1 / 2 : ℝ) * Real.exp (-(rindlerInverseTemp a)) = (1 / 2 : ℝ) :=
    Complex.ofReal_inj.mp hSpec
  have hExp1 : Real.exp (-(rindlerInverseTemp a)) = 1 := by linarith
  rw [Real.exp_eq_one_iff] at hExp1
  have hPos : 0 < rindlerInverseTemp a := div_pos (by positivity [Real.pi_pos]) ha
  linarith

end QuantumFrontierFoundations

