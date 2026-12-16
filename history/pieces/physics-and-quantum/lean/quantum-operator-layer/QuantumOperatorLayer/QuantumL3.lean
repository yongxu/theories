import OperationalSpace.Base
import OperationalSpace.Classicality
import OperationalSpace.SimplexBase
import QuantumOperatorLayer.QuantumOperatorBase
import QuantumOperatorLayer.PartialTrace
import QuantumOperatorLayer.IncompatibleObservables
import QuantumOperatorLayer.SubalgebraBoundary
import QuantumOperatorLayer.BellBlindness
import QuantumOperatorLayer.PetzRecovery
import QuantumOperatorLayer.QuantumCommutativeBridge
import QuantumOperatorLayer.PureMarginalFactorization
import ObservationalChannels.ClassicalL2

/-!
# Core Kernel II — Model B: Finite-Dimensional Quantum Operator Algebra (`OperationalSpace.Models.QuantumL3`)

Core Kernel II, 28 November 2026. Instantiates finite-dimensional complex quantum
operator algebra (`QuantumOperatorLayer`) directly as Model B of `OperationalSpace.Base` and
`OperationalSpace.Classicality` (with zero upward imports into `UniversalKernel.*`):

1. **Hermitian Real Vector Space & Base-Norm Realization (`HermMat`, `quantumBaseNormSpace`,
   `quantum_baseNorm_eq_traceNormSplit`, `quantum_isSeparated`):**
   Using Mathlib's `selfAdjoint (Matrix n n ℂ)` (carrying `AddCommGroup` and `Module ℝ`
   out of the box with zero custom instances), the positive semidefinite cone and real trace
   unit functional recover `QuantumOperatorLayer.traceNormSplit` identically and are separated.
2. **State Equivalence & Direct CPTP Trace-Distance DPI (`densityToState`, `stateToDensity`,
   `quantum_baseDist_eq_traceDist`, `krausPositiveUnitMap`, `l3_kraus_traceDist_dpi_via_baseNorm`):**
   Every CPTP `KrausChannel` lifts to an `PositiveUnitMap`, deriving quantum trace-distance
   data processing directly in two lines from `PositiveUnitMap.baseDist_dpi`.
3. **Elementary Hermitian Riesz Duality & Quantum Bipartite Composite (`rieszHerm`,
   `quantumBipartiteComposite`):**
   Constructs the exact Riesz correspondence `(HermMat n →ₗ[ℝ] ℝ) ≃ HermMat n` without spectral
   decomposition, instantiating `BipartiteComposite` with `partialTraceRightChannel`,
   `partialTraceLeftChannel`, `prodDensity`, and bilinear Kronecker pairing `rieszHerm φ ⊗ₖ rieszHerm ψ`.
4. **All Four Intrinsic Matrix-Free Tier +1 Separations on `quantumBaseNormSpace (Fin 2)`:**
   - `binaryEffectCompatible_iff_psd_table`: two effects have a joint table iff four positive
     semidefinite matrices sum to their Riesz matrices and complements (`traceForm` reads a
     matrix as a functional; `rieszHerm_unit_sub`).
   - `l3_pauli_not_joint_effect_compatible`: `¬ BinaryEffectCompatible` for `projZ0Effect`, `projXPlusEffect`
     (through the iff, the matrix statement `pauli_xz_no_joint_povm`).
   - `ludersInstrument P hP`: the Lüders measurement of any orthogonal projection family as an
     `OperationalInstrument`, with average channel `ludersChannel P hP`
     (`ludersInstrument_totalChannel_apply`) and outcome effects the projector effects
     (`ludersInstrument_branchEffect`); `pauliZLudersInstrument` is its Pauli-`Z` case.
   - `l3_pauliZ_instrument_disturbs` & `l3_pauliZ_instrument_disturbs_plusState`:
     `¬ InstrumentNonDisturbing` for `pauliZLudersInstrument`, derived via
     `incompatible_implies_instrument_disturbs` and witnessed explicitly on `plusState`.
   - `chshValue_involutionEffect` & `chshBounded_involutions`: the operational CHSH value of
     involution effects is the matrix CHSH value, so `CHSHBounded` gives `|CHSH| ≤ 2` for every
     four Hermitian involutions.
   - `l3_chsh_separable_vs_entangled`: `CHSHBounded` holds on `QuantumSeparable` yet fails on
     `fun _ => True` via `bellPhiPlus` attaining `2 * √2 > 2`.
   - `l3_no_cloning_zeroQubit_plusState`: no CPTP channel clones `|0⟩⟨0|` and `|+⟩⟨+|`, a case of
     `OperationalSpace.no_cloning_of_product_dist_expansion` with the distance expansion
     `quantum_baseDist_zeroQubit_plusState_expands`.
   - `l3_no_universal_broadcasting_via_operational_dpi`: full pure-state no-broadcasting for all
     CPTP `KrausChannel ι (Fin 2) (Fin 2 × Fin 2)`, derived directly from
     `OperationalSpace.no_broadcasting_of_dist_expansion`,
     `OperationalSpace.Quantum.pure_both_marginals_eq_prod` and the same distance expansion.
5. **Exact Commutative Downward Recovery (`diagEmbedChannel`, `l3_commutative_recovers_l2`):**
   `diagState` / `diagEmbedChannel` embeds `classicalBaseNormSpace U` isometrically into
   `quantumBaseNormSpace U` at both vector (`baseNorm`) and state (`traceDist = tvDist`) levels.

All declarations are named and non-private, use no `lemma`, `class`, `opaque`, `sorry`, `admit`,
`axiom`, `unsafe`, `native_decide`, or unnamed `instance`, contain zero disallowed market words,
and depend only on Lean's three standard axioms via Mathlib.
-/

namespace OperationalSpace.Models.QuantumL3

open scoped Matrix Kronecker BigOperators
open OperationalSpace
open QuantumOperatorLayer

/-! ## Section 1: Hermitian Real Vector Space & Quantum Base-Norm Space -/

/-- Real vector space of Hermitian `n × n` complex matrices (`selfAdjoint (Matrix n n ℂ)`). -/
abbrev HermMat (n : Type*) : Type _ :=
  selfAdjoint (Matrix n n ℂ)

theorem herm_isHermitian {n : Type*} (X : HermMat n) : IsHermitian X.1 :=
  X.2

theorem herm_smul_val {n : Type*} (r : ℝ) (X : HermMat n) :
    (r • X).1 = (r : ℂ) • X.1 := by
  ext i j
  exact Complex.real_smul

/-- Real trace functional `X ↦ (Tr X).re` on Hermitian `n × n` complex matrices. -/
noncomputable def quantumUnit (n : Type*) [Fintype n] : HermMat n →ₗ[ℝ] ℝ where
  toFun X := X.1.trace.re
  map_add' X Y := by
    change (X.1 + Y.1).trace.re = X.1.trace.re + Y.1.trace.re
    rw [Matrix.trace_add, Complex.add_re]
  map_smul' r X := by
    change (r • X).1.trace.re = r * X.1.trace.re
    rw [herm_smul_val, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- Quantum finite-dimensional base-norm space `(HermMat n, IsPosSemidef, Re ∘ Tr)`. -/
noncomputable def quantumBaseNormSpace (n : Type*) [Fintype n] [DecidableEq n] :
    BaseNormSpace (HermMat n) where
  cone X := IsPosSemidef X.1
  cone_zero := isPosSemidef_zero
  cone_add hX hY := hX.add hY
  cone_smul := fun {c X} hc hX => by
    change IsPosSemidef (c • X).1
    rw [herm_smul_val]
    exact hX.smul_nonneg hc
  generating X := by
    obtain ⟨_, P, Q, hP, hQ, hEq, _⟩ := traceNormSplit_nonempty X.2
    exact ⟨⟨P, hP.1⟩, ⟨Q, hQ.1⟩, hP, hQ, Subtype.ext hEq⟩
  trace := quantumUnit n
  trace_nonneg hX := hX.trace_nonneg

/-- **Exact Trace-Norm Identification (`quantum_baseNorm_eq_traceNormSplit`):**
On `quantumBaseNormSpace n`, the intrinsic split base-norm equals `traceNormSplit`. -/
theorem quantum_baseNorm_eq_traceNormSplit {n : Type*} [Fintype n] [DecidableEq n]
    (X : HermMat n) :
    (quantumBaseNormSpace n).baseSeminorm X = traceNormSplit X.1 := by
  unfold BaseNormSpace.baseSeminorm BaseNormSpace.splitSet traceNormSplit
  congr 1
  ext r
  constructor
  · rintro ⟨P, Q, hP, hQ, hEq, hr⟩
    exact ⟨P.1, Q.1, hP, hQ, congrArg Subtype.val hEq, hr⟩
  · rintro ⟨P, Q, hP, hQ, hEq, hr⟩
    exact ⟨⟨P, hP.1⟩, ⟨Q, hQ.1⟩, hP, hQ, Subtype.ext hEq, hr⟩

/-- `quantumBaseNormSpace n` is separated (`baseNorm X = 0 → X = 0`). -/
theorem quantum_isSeparated (n : Type*) [Fintype n] [DecidableEq n] :
    (quantumBaseNormSpace n).IsSeparated := by
  intro X hX
  rw [quantum_baseNorm_eq_traceNormSplit] at hX
  exact Subtype.ext ((traceNormSplit_eq_zero_iff X.2).mp hX)

/-! ## Section 2: Density-State Equivalence & Direct CPTP Base-Norm DPI -/

/-- Canonical embedding `DensityState n → State (quantumBaseNormSpace n)`. -/
def densityToState {n : Type*} [Fintype n] [DecidableEq n] (ρ : DensityState n) :
    State (quantumBaseNormSpace n) where
  val := ⟨ρ.mat, ρ.isHermitian⟩
  pos := ρ.psd
  unit_one := ρ.trace_re

/-- Canonical inverse `State (quantumBaseNormSpace n) → DensityState n`. -/
noncomputable def stateToDensity {n : Type*} [Fintype n] [DecidableEq n]
    (s : State (quantumBaseNormSpace n)) : DensityState n where
  mat := s.val.1
  psd := s.pos
  trace_one := by
    rw [← (herm_isHermitian s.val).trace_re_eq]
    have hre : s.val.1.trace.re = 1 := s.unit_one
    rw [hre, Complex.ofReal_one]

theorem stateToDensity_densityToState {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) :
    stateToDensity (densityToState ρ) = ρ :=
  DensityState.ext rfl

theorem densityToState_stateToDensity {n : Type*} [Fintype n] [DecidableEq n]
    (s : State (quantumBaseNormSpace n)) :
    densityToState (stateToDensity s) = s :=
  State.ext (Subtype.ext rfl)

/-- Exact metric identification: quantum `baseDist` coincides identically with `traceDist`. -/
theorem quantum_baseDist_eq_traceDist {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityState n) :
    (quantumBaseNormSpace n).baseDist (densityToState ρ).val (densityToState σ).val =
      traceDist ρ σ := by
  unfold BaseNormSpace.baseDist traceDist
  rw [quantum_baseNorm_eq_traceNormSplit]
  rfl

/-- Lift any finite-dimensional CPTP `KrausChannel` to an `PositiveUnitMap` between
quantum base-norm spaces. -/
noncomputable def krausPositiveUnitMap {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) :
    PositiveUnitMap (quantumBaseNormSpace m) (quantumBaseNormSpace n) where
  map :=
    { toFun := fun X => ⟨Φ.apply X.1, Φ.apply_isHermitian X.2⟩
      map_add' := fun X Y => Subtype.ext (Φ.apply_add X.1 Y.1)
      map_smul' := fun r X => Subtype.ext (by
        change Φ.apply (r • X).1 = (r • (⟨Φ.apply X.1, Φ.apply_isHermitian X.2⟩ : HermMat n)).1
        rw [herm_smul_val, herm_smul_val, Φ.apply_smul]) }
  maps_cone hX := Φ.apply_psd hX
  preserves_trace X := congrArg Complex.re (Φ.apply_trace X.1)

/-- On density states, `krausPositiveUnitMap Φ` agrees identically with `Φ.applyDensity`. -/
theorem krausPositiveUnitMap_applyState {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) (ρ : DensityState m) :
    (krausPositiveUnitMap Φ).applyState (densityToState ρ) =
      densityToState (Φ.applyDensity ρ) :=
  State.ext (Subtype.ext rfl)

/-- **Board Rule 9 Flagship (`l3_kraus_traceDist_dpi_via_baseNorm`):**
Quantum CPTP trace-distance data processing derived in two lines directly from the
universal base-norm DPI (`PositiveUnitMap.baseDist_dpi`). -/
theorem l3_kraus_traceDist_dpi_via_baseNorm {ι m n : Type*} [Fintype ι]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Φ : KrausChannel ι m n) (ρ σ : DensityState m) :
    traceDist (Φ.applyDensity ρ) (Φ.applyDensity σ) ≤ traceDist ρ σ := by
  rw [← quantum_baseDist_eq_traceDist, ← quantum_baseDist_eq_traceDist,
    ← krausPositiveUnitMap_applyState, ← krausPositiveUnitMap_applyState]
  exact (krausPositiveUnitMap Φ).baseDist_dpi (densityToState ρ) (densityToState σ)

/-! ## Section 3: Elementary Hermitian Riesz Duality & Quantum Bipartite Composite -/

/-- Elementary matrix unit `E_{ij}`. -/
def elemMat {n : Type*} [DecidableEq n] (i j : n) : Matrix n n ℂ :=
  Matrix.of fun a b => if a = i ∧ b = j then 1 else 0

theorem elemMat_conjTranspose {n : Type*} [DecidableEq n] (i j : n) :
    (elemMat i j)ᴴ = elemMat j i := by
  ext a b
  dsimp only [Matrix.conjTranspose_apply, elemMat, Matrix.of_apply]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd ⟨h1.2, h1.1⟩ h2
  · exact absurd ⟨h2.2, h2.1⟩ h1
  · simp

/-- Symmetric Hermitian basis matrix `(1 / 2) • (E_{ij} + E_{ji})`. -/
noncomputable def symMat {n : Type*} [DecidableEq n] (i j : n) : Matrix n n ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (elemMat i j + elemMat j i)

theorem symMat_isHermitian {n : Type*} [DecidableEq n] (i j : n) :
    IsHermitian (symMat i j) := by
  unfold IsHermitian symMat
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, elemMat_conjTranspose,
    elemMat_conjTranspose, Complex.star_def, Complex.conj_ofReal, add_comm]

theorem symMat_comm {n : Type*} [DecidableEq n] (i j : n) :
    symMat j i = symMat i j := by
  unfold symMat
  rw [add_comm]

/-- Symmetric Hermitian basis element in `HermMat n`. -/
noncomputable def symBasis {n : Type*} [DecidableEq n] (i j : n) : HermMat n :=
  ⟨symMat i j, symMat_isHermitian i j⟩

/-- Skew-symmetric Hermitian basis matrix `((1 / 2) * I) • (E_{ij} - E_{ji})`. -/
noncomputable def skewMat {n : Type*} [DecidableEq n] (i j : n) : Matrix n n ℂ :=
  (((1 / 2 : ℝ) : ℂ) * Complex.I) • (elemMat i j - elemMat j i)

theorem skewMat_isHermitian {n : Type*} [DecidableEq n] (i j : n) :
    IsHermitian (skewMat i j) := by
  unfold IsHermitian skewMat
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, elemMat_conjTranspose,
    elemMat_conjTranspose, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  ext a b
  change ((-Complex.I * ((1 / 2 : ℝ) : ℂ)) * (elemMat j i a b - elemMat i j a b)) =
    ((((1 / 2 : ℝ) : ℂ) * Complex.I) * (elemMat i j a b - elemMat j i a b))
  ring

theorem skewMat_antisymm {n : Type*} [DecidableEq n] (i j : n) :
    skewMat j i = -skewMat i j := by
  unfold skewMat
  ext a b
  change ((((1 / 2 : ℝ) : ℂ) * Complex.I) * (elemMat j i a b - elemMat i j a b)) =
    -((((1 / 2 : ℝ) : ℂ) * Complex.I) * (elemMat i j a b - elemMat j i a b))
  ring

/-- Skew-symmetric Hermitian basis element in `HermMat n`. -/
noncomputable def skewBasis {n : Type*} [DecidableEq n] (i j : n) : HermMat n :=
  ⟨skewMat i j, skewMat_isHermitian i j⟩

theorem symBasis_comm {n : Type*} [DecidableEq n] (i j : n) :
    symBasis j i = symBasis i j :=
  Subtype.ext (symMat_comm i j)

theorem skewBasis_antisymm {n : Type*} [DecidableEq n] (i j : n) :
    skewBasis j i = -skewBasis i j :=
  Subtype.ext (skewMat_antisymm i j)

/-- Exact real-linear expansion of any Hermitian matrix in `{symBasis i j, skewBasis i j}`. -/
theorem herm_eq_sum_basis {n : Type*} [Fintype n] [DecidableEq n] (X : HermMat n) :
    X = ∑ i : n, ∑ j : n, ((X.1 i j).re • symBasis i j + (X.1 i j).im • skewBasis i j) := by
  apply Subtype.ext
  ext a b
  have hval :
      (∑ i : n, ∑ j : n, ((X.1 i j).re • symBasis i j + (X.1 i j).im • skewBasis i j)).1 a b =
      ∑ i : n, ∑ j : n,
        (((X.1 i j).re : ℂ) * symMat i j a b + ((X.1 i j).im : ℂ) * skewMat i j a b) := by
    rw [AddSubgroup.val_finsetSum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [AddSubgroup.val_finsetSum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (((X.1 i j).re • symBasis i j).1 + ((X.1 i j).im • skewBasis i j).1) a b = _
    rw [Matrix.add_apply, herm_smul_val, herm_smul_val, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul]
    rfl
  rw [hval]
  have hterm : ∀ i j : n,
      ((X.1 i j).re : ℂ) * symMat i j a b + ((X.1 i j).im : ℂ) * skewMat i j a b =
        ((1 / 2 : ℝ) : ℂ) * (((X.1 i j).re : ℂ) + ((X.1 i j).im : ℂ) * Complex.I) *
          elemMat i j a b +
        ((1 / 2 : ℝ) : ℂ) * (((X.1 i j).re : ℂ) - ((X.1 i j).im : ℂ) * Complex.I) *
          elemMat j i a b := by
    intro i j
    change ((X.1 i j).re : ℂ) * (((1 / 2 : ℝ) : ℂ) * (elemMat i j a b + elemMat j i a b)) +
        ((X.1 i j).im : ℂ) * ((((1 / 2 : ℝ) : ℂ) * Complex.I) * (elemMat i j a b - elemMat j i a b)) = _
    ring
  have hsum :
      (∑ i : n, ∑ j : n,
        (((X.1 i j).re : ℂ) * symMat i j a b + ((X.1 i j).im : ℂ) * skewMat i j a b)) =
      (∑ i : n, ∑ j : n,
        ((1 / 2 : ℝ) : ℂ) * (((X.1 i j).re : ℂ) + ((X.1 i j).im : ℂ) * Complex.I) *
          elemMat i j a b) +
      (∑ i : n, ∑ j : n,
        ((1 / 2 : ℝ) : ℂ) * (((X.1 i j).re : ℂ) - ((X.1 i j).im : ℂ) * Complex.I) *
          elemMat j i a b) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hterm i j
  rw [hsum]
  have h1 :
      (∑ i : n, ∑ j : n,
        ((1 / 2 : ℝ) : ℂ) * (((X.1 i j).re : ℂ) + ((X.1 i j).im : ℂ) * Complex.I) *
          elemMat i j a b) =
      ((1 / 2 : ℝ) : ℂ) * X.1 a b := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · dsimp only [elemMat, Matrix.of_apply]
        simp only [and_self, ↓reduceIte, mul_one, Complex.re_add_im]
      · intro j _ hj
        dsimp only [elemMat, Matrix.of_apply]
        simp [Ne.symm hj]
      · intro hmem; exact absurd (Finset.mem_univ b) hmem
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      dsimp only [elemMat, Matrix.of_apply]
      simp [Ne.symm hi]
    · intro hmem; exact absurd (Finset.mem_univ a) hmem
  have h2 :
      (∑ i : n, ∑ j : n,
        ((1 / 2 : ℝ) : ℂ) * (((X.1 i j).re : ℂ) - ((X.1 i j).im : ℂ) * Complex.I) *
          elemMat j i a b) =
      ((1 / 2 : ℝ) : ℂ) * X.1 a b := by
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · dsimp only [elemMat, Matrix.of_apply]
        simp only [and_self, ↓reduceIte, mul_one]
        have hconj := (herm_isHermitian X).apply_conj a b
        have hre : (X.1 b a).re = (X.1 a b).re := by rw [hconj]; simp
        have him : (X.1 b a).im = -(X.1 a b).im := by rw [hconj]; simp
        rw [hre, him, Complex.ofReal_neg, neg_mul, sub_neg_eq_add, Complex.re_add_im]
      · intro j _ hj
        dsimp only [elemMat, Matrix.of_apply]
        simp [Ne.symm hj]
      · intro hmem; exact absurd (Finset.mem_univ a) hmem
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      dsimp only [elemMat, Matrix.of_apply]
      simp [Ne.symm hi]
    · intro hmem; exact absurd (Finset.mem_univ b) hmem
  rw [h1, h2]
  norm_num
  ring

/-- Canonical Riesz representation of any real linear functional `φ : HermMat n →ₗ[ℝ] ℝ`
as a Hermitian matrix `rieszHerm φ`. -/
noncomputable def rieszHerm {n : Type*} [DecidableEq n] (φ : HermMat n →ₗ[ℝ] ℝ) :
    Matrix n n ℂ :=
  Matrix.of fun i j => ⟨φ (symBasis i j), φ (skewBasis i j)⟩

theorem rieszHerm_isHermitian {n : Type*} [DecidableEq n] (φ : HermMat n →ₗ[ℝ] ℝ) :
    IsHermitian (rieszHerm φ) := by
  ext i j
  dsimp only [Matrix.conjTranspose_apply, rieszHerm, Matrix.of_apply]
  rw [symBasis_comm, skewBasis_antisymm, map_neg]
  exact Complex.ext rfl (by simp)

theorem rieszHerm_add {n : Type*} [DecidableEq n] (φ ψ : HermMat n →ₗ[ℝ] ℝ) :
    rieszHerm (φ + ψ) = rieszHerm φ + rieszHerm ψ := by
  ext i j
  exact Complex.ext rfl rfl

theorem rieszHerm_smul {n : Type*} [DecidableEq n] (r : ℝ) (φ : HermMat n →ₗ[ℝ] ℝ) :
    rieszHerm (r • φ) = (r : ℂ) • rieszHerm φ := by
  ext i j
  apply Complex.ext
  · change r * φ (symBasis i j) = ((r : ℂ) * ⟨φ (symBasis i j), φ (skewBasis i j)⟩).re
    simp [Complex.mul_re]
  · change r * φ (skewBasis i j) = ((r : ℂ) * ⟨φ (symBasis i j), φ (skewBasis i j)⟩).im
    simp [Complex.mul_im]

/-- **Exact Hermitian Riesz Identity (`rieszHerm_eval`):**
Every real linear functional `φ` on `HermMat n` equals `X ↦ Re Tr(rieszHerm φ * X)`. -/
theorem rieszHerm_eval {n : Type*} [Fintype n] [DecidableEq n]
    (φ : HermMat n →ₗ[ℝ] ℝ) (X : HermMat n) :
    φ X = (rieszHerm φ * X.1).trace.re := by
  have hlhs : φ X = ∑ i : n, ∑ j : n,
      ((X.1 i j).re * φ (symBasis i j) + (X.1 i j).im * φ (skewBasis i j)) := by
    conv_lhs => rw [herm_eq_sum_basis X]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hlhs]
  change ∑ i : n, ∑ j : n, ((X.1 i j).re * φ (symBasis i j) + (X.1 i j).im * φ (skewBasis i j)) =
    (∑ i : n, ∑ j : n, rieszHerm φ i j * X.1 j i).re
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hconj := (herm_isHermitian X).apply_conj i j
  have hre : (X.1 j i).re = (X.1 i j).re := by rw [hconj]; simp
  have him : (X.1 j i).im = -(X.1 i j).im := by rw [hconj]; simp
  rw [Complex.mul_re]
  change (X.1 i j).re * φ (symBasis i j) + (X.1 i j).im * φ (skewBasis i j) =
    φ (symBasis i j) * (X.1 j i).re - φ (skewBasis i j) * (X.1 j i).im
  rw [hre, him]
  ring

/-- Rank-1 outer product `|v⟩⟨v|` is always positive semidefinite (for arbitrary `v : n → ℂ`). -/
theorem vecMulVec_self_isPosSemidef {n : Type*} [Fintype n] (v : n → ℂ) :
    IsPosSemidef (Matrix.vecMulVec v (star v)) := by
  refine ⟨?_, fun w => ?_⟩
  · simp [IsHermitian, Matrix.conjTranspose_vecMulVec]
  · rw [OperationalSpace.Quantum.quadForm_vecMulVec, Matrix.star_dotProduct w v]
    change 0 ≤ ((starRingEnd ℂ) (star v ⬝ᵥ w) * (star v ⬝ᵥ w)).re
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [mul_self_nonneg (star v ⬝ᵥ w).re, mul_self_nonneg (star v ⬝ᵥ w).im]

/-- Trace against a rank-1 outer product recovers the quadratic form `⟨v, A v⟩`. -/
theorem trace_mul_vecMulVec {n : Type*} [Fintype n] (A : Matrix n n ℂ) (v : n → ℂ) :
    (A * Matrix.vecMulVec v (star v)).trace = star v ⬝ᵥ (A *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Uniqueness of Hermitian Riesz matrices: if `φ X = Re Tr(M * X)` for Hermitian `M`,
then `rieszHerm φ = M`. -/
theorem rieszHerm_eq_of_trace_re {n : Type*} [Fintype n] [DecidableEq n]
    (φ : HermMat n →ₗ[ℝ] ℝ) {M : Matrix n n ℂ} (hM : IsHermitian M)
    (hEq : ∀ X : HermMat n, φ X = (M * X.1).trace.re) :
    rieszHerm φ = M := by
  have hsub : rieszHerm φ - M = 0 := by
    apply ((rieszHerm_isHermitian φ).sub hM).eq_zero_of_quadForm_eq_zero
    intro v
    let P : Matrix n n ℂ := Matrix.vecMulVec v (star v)
    have hP : IsPosSemidef P := vecMulVec_self_isPosSemidef v
    have htr : ((rieszHerm φ - M) * P).trace = star v ⬝ᵥ ((rieszHerm φ - M) *ᵥ v) :=
      trace_mul_vecMulVec (rieszHerm φ - M) v
    rw [← htr, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    have h1 : φ ⟨P, hP.1⟩ = (rieszHerm φ * P).trace.re := rieszHerm_eval φ ⟨P, hP.1⟩
    have h2 : φ ⟨P, hP.1⟩ = (M * P).trace.re := hEq ⟨P, hP.1⟩
    linarith
  exact sub_eq_zero.mp hsub

/-- Positive linear functionals on `HermMat n` have positive semidefinite Riesz matrices. -/
theorem rieszHerm_psd_of_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {φ : HermMat n →ₗ[ℝ] ℝ} (hpos : ∀ X : HermMat n, IsPosSemidef X.1 → 0 ≤ φ X) :
    IsPosSemidef (rieszHerm φ) := by
  refine ⟨rieszHerm_isHermitian φ, fun v => ?_⟩
  let P : Matrix n n ℂ := Matrix.vecMulVec v (star v)
  have hP : IsPosSemidef P := vecMulVec_self_isPosSemidef v
  have htr : (rieszHerm φ * P).trace = star v ⬝ᵥ (rieszHerm φ *ᵥ v) :=
    trace_mul_vecMulVec (rieszHerm φ) v
  rw [← htr, ← rieszHerm_eval φ ⟨P, hP.1⟩]
  exact hpos ⟨P, hP.1⟩ hP

/-- Riesz matrix of the quantum trace unit functional is the identity matrix `1`. -/
theorem rieszHerm_quantumUnit (n : Type*) [Fintype n] [DecidableEq n] :
    rieszHerm (quantumBaseNormSpace n).trace = (1 : Matrix n n ℂ) := by
  refine rieszHerm_eq_of_trace_re (quantumBaseNormSpace n).trace isHermitian_one fun X => ?_
  rw [Matrix.one_mul]
  rfl

/-- The Riesz matrix of `unit - φ` is `1 - rieszHerm φ`. -/
theorem rieszHerm_unit_sub {n : Type*} [Fintype n] [DecidableEq n]
    (φ : HermMat n →ₗ[ℝ] ℝ) :
    rieszHerm ((quantumBaseNormSpace n).trace - φ) = 1 - rieszHerm φ :=
  rieszHerm_eq_of_trace_re _ (isHermitian_one.sub (rieszHerm_isHermitian φ)) fun X => by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, ← rieszHerm_eval,
      LinearMap.sub_apply]
    rfl

theorem kronecker_add_left_mat {m n : Type*} (A₁ A₂ : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (A₁ + A₂) ⊗ₖ B = A₁ ⊗ₖ B + A₂ ⊗ₖ B := by
  ext p q
  rcases p with ⟨i, j⟩
  rcases q with ⟨i', j'⟩
  simp only [Matrix.kronecker_apply, Matrix.add_apply]
  ring

theorem kronecker_smul_left_mat {m n : Type*} (c : ℂ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (c • A) ⊗ₖ B = c • (A ⊗ₖ B) := by
  ext p q
  rcases p with ⟨i, j⟩
  rcases q with ⟨i', j'⟩
  simp only [Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Bilinear quantum product functional `X ↦ Re Tr((rieszHerm φ ⊗ₖ rieszHerm ψ) * X)`. -/
noncomputable def quantumProdForm {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (φ : HermMat m →ₗ[ℝ] ℝ) (ψ : HermMat n →ₗ[ℝ] ℝ) : HermMat (m × n) →ₗ[ℝ] ℝ where
  toFun X := ((rieszHerm φ ⊗ₖ rieszHerm ψ) * X.1).trace.re
  map_add' X Y := by
    change ((rieszHerm φ ⊗ₖ rieszHerm ψ) * (X.1 + Y.1)).trace.re = _
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  map_smul' r X := by
    change ((rieszHerm φ ⊗ₖ rieszHerm ψ) * (r • X).1).trace.re =
      r * ((rieszHerm φ ⊗ₖ rieszHerm ψ) * X.1).trace.re
    rw [herm_smul_val, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- Canonical finite-dimensional quantum `BipartiteComposite` on `m × n`, built from
`partialTraceRightChannel`, `partialTraceLeftChannel`, `prodDensity`, and `quantumProdForm`. -/
noncomputable def quantumBipartiteComposite (m n : Type*) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] :
    BipartiteComposite (quantumBaseNormSpace m) (quantumBaseNormSpace n)
      (quantumBaseNormSpace (m × n)) where
  margLeft := krausPositiveUnitMap (OperationalSpace.Quantum.partialTraceRightChannel m n)
  margRight := krausPositiveUnitMap (OperationalSpace.Quantum.partialTraceLeftChannel m n)
  prodState s₁ s₂ :=
    densityToState (OperationalSpace.Quantum.prodDensity (stateToDensity s₁) (stateToDensity s₂))
  margLeft_prod s₁ s₂ := by
    rw [krausPositiveUnitMap_applyState,
      OperationalSpace.Quantum.partialTraceRightChannel_applyDensity,
      OperationalSpace.Quantum.partialTraceRightDensity_prod,
      densityToState_stateToDensity]
  margRight_prod s₁ s₂ := by
    rw [krausPositiveUnitMap_applyState,
      OperationalSpace.Quantum.partialTraceLeftChannel_applyDensity,
      OperationalSpace.Quantum.partialTraceLeftDensity_prod,
      densityToState_stateToDensity]
  prodForm := quantumProdForm
  prodForm_prodState φ ψ s₁ s₂ := by
    change ((rieszHerm φ ⊗ₖ rieszHerm ψ) *
        ((stateToDensity s₁).mat ⊗ₖ (stateToDensity s₂).mat)).trace.re =
      φ s₁.val * ψ s₂.val
    rw [Matrix.trace_mul_comm,
      product_state_trace_kronecker_re (stateToDensity s₁) (stateToDensity s₂)
        (rieszHerm_isHermitian φ) (rieszHerm_isHermitian ψ),
      Matrix.trace_mul_comm (stateToDensity s₁).mat (rieszHerm φ),
      Matrix.trace_mul_comm (stateToDensity s₂).mat (rieszHerm ψ)]
    change (rieszHerm φ * s₁.val.1).trace.re * (rieszHerm ψ * s₂.val.1).trace.re =
      φ s₁.val * ψ s₂.val
    rw [← rieszHerm_eval φ s₁.val, ← rieszHerm_eval ψ s₂.val]
  prodForm_add_left f₁ f₂ g x := by
    change ((rieszHerm (f₁ + f₂) ⊗ₖ rieszHerm g) * x.1).trace.re =
      ((rieszHerm f₁ ⊗ₖ rieszHerm g) * x.1).trace.re +
      ((rieszHerm f₂ ⊗ₖ rieszHerm g) * x.1).trace.re
    rw [rieszHerm_add, kronecker_add_left_mat, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  prodForm_smul_left c f g x := by
    change ((rieszHerm (c • f) ⊗ₖ rieszHerm g) * x.1).trace.re =
      c * ((rieszHerm f ⊗ₖ rieszHerm g) * x.1).trace.re
    rw [rieszHerm_smul, kronecker_smul_left_mat, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, Complex.re_ofReal_mul]
  prodForm_add_right f g₁ g₂ x := by
    change ((rieszHerm f ⊗ₖ rieszHerm (g₁ + g₂)) * x.1).trace.re =
      ((rieszHerm f ⊗ₖ rieszHerm g₁) * x.1).trace.re +
      ((rieszHerm f ⊗ₖ rieszHerm g₂) * x.1).trace.re
    rw [rieszHerm_add, kronecker_add_right_mat, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  prodForm_smul_right c f g x := by
    change ((rieszHerm f ⊗ₖ rieszHerm (c • g)) * x.1).trace.re =
      c * ((rieszHerm f ⊗ₖ rieszHerm g) * x.1).trace.re
    rw [rieszHerm_smul, kronecker_smul_right_mat, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, Complex.re_ofReal_mul]
  prodForm_unit x := by
    change ((rieszHerm (quantumBaseNormSpace m).trace ⊗ₖ
        rieszHerm (quantumBaseNormSpace n).trace) * x.1).trace.re = x.1.trace.re
    rw [rieszHerm_quantumUnit m, rieszHerm_quantumUnit n, Matrix.one_kronecker_one, Matrix.one_mul]
  prodForm_pos e₁ e₂ x hx := by
    have h1 : IsPosSemidef (rieszHerm e₁.form) :=
      rieszHerm_psd_of_nonneg fun y hy => e₁.nonneg_on_pos hy
    have h2 : IsPosSemidef (rieszHerm e₂.form) :=
      rieszHerm_psd_of_nonneg fun y hy => e₂.nonneg_on_pos hy
    exact (h1.kronecker h2).trace_mul_nonneg hx

/-! ## Section 4: All Four Intrinsic Matrix-Free Tier +1 Separations on `L3` -/

/-- The trace functional `X ↦ Re Tr (M * X)` on `HermMat n`. -/
noncomputable def traceForm {n : Type*} [Fintype n] (M : Matrix n n ℂ) :
    HermMat n →ₗ[ℝ] ℝ where
  toFun X := (M * X.1).trace.re
  map_add' X Y := by
    change (M * (X.1 + Y.1)).trace.re = (M * X.1).trace.re + (M * Y.1).trace.re
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  map_smul' r X := by
    change (M * (r • X).1).trace.re = r * (M * X.1).trace.re
    rw [herm_smul_val, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- Two trace functionals add as their matrices do. -/
theorem traceForm_add_apply {n : Type*} [Fintype n] (M N : Matrix n n ℂ) (X : HermMat n) :
    traceForm M X + traceForm N X = traceForm (M + N) X := by
  change (M * X.1).trace.re + (N * X.1).trace.re = ((M + N) * X.1).trace.re
  rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]

/-- `Re Tr ((1 - M) X) = Re Tr X - Re Tr (M X)`. -/
theorem traceForm_one_sub_apply {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
    (X : HermMat n) :
    traceForm (1 - M) X = X.1.trace.re - traceForm M X := by
  change ((1 - M) * X.1).trace.re = X.1.trace.re - (M * X.1).trace.re
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re]

/-- Build an operational `Effect (quantumBaseNormSpace n)` from any POVM matrix `0 ≤ E ≤ 1`. -/
noncomputable def effectOfMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (E : Matrix n n ℂ) (hE : IsPosSemidef E) (h1E : IsPosSemidef (1 - E)) :
    Effect (quantumBaseNormSpace n) where
  form := traceForm E
  nonneg_on_pos := fun {X} hX => hE.trace_mul_nonneg hX
  le_unit_on_pos := fun {X} hX => by
    have hnonneg : 0 ≤ ((1 - E) * X.1).trace.re := h1E.trace_mul_nonneg hX
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at hnonneg
    change (E * X.1).trace.re ≤ X.1.trace.re
    linarith

theorem rieszHerm_effectOfMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (E : Matrix n n ℂ) (hE : IsPosSemidef E) (h1E : IsPosSemidef (1 - E)) :
    rieszHerm (effectOfMatrix E hE h1E).form = E :=
  rieszHerm_eq_of_trace_re (effectOfMatrix E hE h1E).form hE.1 fun _ => rfl

/-- **Joint compatibility is a table of positive semidefinite matrices
(`binaryEffectCompatible_iff_psd_table`):** two effects on `quantumBaseNormSpace n` have a joint
table (`BinaryEffectCompatible`) iff four positive semidefinite matrices sum, along each outcome,
to their Riesz matrices and the complements. Forward by `rieszHerm` of the table's functionals;
backward by reading the matrices through `traceForm`. -/
theorem binaryEffectCompatible_iff_psd_table {n : Type*} [Fintype n] [DecidableEq n]
    (e f : Effect (quantumBaseNormSpace n)) :
    BinaryEffectCompatible (quantumBaseNormSpace n) e f ↔
      ∃ G : Bool × Bool → Matrix n n ℂ, (∀ ab, IsPosSemidef (G ab)) ∧
        G (true, true) + G (true, false) = rieszHerm e.form ∧
        G (false, true) + G (false, false) = 1 - rieszHerm e.form ∧
        G (true, true) + G (false, true) = rieszHerm f.form ∧
        G (true, false) + G (false, false) = 1 - rieszHerm f.form := by
  constructor
  · rintro ⟨g, hpos, he1, he0, hf1, hf0⟩
    refine ⟨fun ab => rieszHerm (g ab), fun ab => rieszHerm_psd_of_nonneg (hpos ab), ?_, ?_, ?_, ?_⟩
    · rw [← rieszHerm_add]
      exact congrArg rieszHerm (LinearMap.ext he1)
    · rw [← rieszHerm_add, ← rieszHerm_unit_sub]
      exact congrArg rieszHerm (LinearMap.ext he0)
    · rw [← rieszHerm_add]
      exact congrArg rieszHerm (LinearMap.ext hf1)
    · rw [← rieszHerm_add, ← rieszHerm_unit_sub]
      exact congrArg rieszHerm (LinearMap.ext hf0)
  · rintro ⟨G, hG, he1, he0, hf1, hf0⟩
    refine ⟨fun ab => traceForm (G ab), fun ab x hx => (hG ab).trace_mul_nonneg hx,
      fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
    · change traceForm (G (true, true)) x + traceForm (G (true, false)) x = e.form x
      rw [traceForm_add_apply, he1, rieszHerm_eval e.form x]
      rfl
    · change traceForm (G (false, true)) x + traceForm (G (false, false)) x =
        (quantumBaseNormSpace n).trace x - e.form x
      rw [traceForm_add_apply, he0, traceForm_one_sub_apply, rieszHerm_eval e.form x]
      rfl
    · change traceForm (G (true, true)) x + traceForm (G (false, true)) x = f.form x
      rw [traceForm_add_apply, hf1, rieszHerm_eval f.form x]
      rfl
    · change traceForm (G (true, false)) x + traceForm (G (false, false)) x =
        (quantumBaseNormSpace n).trace x - f.form x
      rw [traceForm_add_apply, hf0, traceForm_one_sub_apply, rieszHerm_eval f.form x]
      rfl

/-- `1 - |0⟩⟨0| = |1⟩⟨1|`. -/
theorem one_sub_projZ0 : (1 : Matrix (Fin 2) (Fin 2) ℂ) - projZ0 = projZ1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projZ0, projZ1]

/-- `1 - |+⟩⟨+| = |-⟩⟨-|`. -/
theorem one_sub_projXPlus : (1 : Matrix (Fin 2) (Fin 2) ℂ) - projXPlus = projXMinus := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projXPlus, projXMinus] <;> norm_num

/-- Pauli-Z `+1` projector effect `|0⟩⟨0|` on `quantumBaseNormSpace (Fin 2)`. -/
noncomputable def projZ0Effect : Effect (quantumBaseNormSpace (Fin 2)) :=
  effectOfMatrix projZ0
    (isPosSemidef_of_starProjection (pauliZProj_isOrthoProjFamily.1 true))
    (one_sub_projZ0 ▸ isPosSemidef_of_starProjection (pauliZProj_isOrthoProjFamily.1 false))

/-- Pauli-X `+1` projector effect `|+⟩⟨+|` on `quantumBaseNormSpace (Fin 2)`. -/
noncomputable def projXPlusEffect : Effect (quantumBaseNormSpace (Fin 2)) :=
  effectOfMatrix projXPlus
    (isPosSemidef_of_starProjection (pauliXProj_isOrthoProjFamily.1 true))
    (one_sub_projXPlus ▸ isPosSemidef_of_starProjection (pauliXProj_isOrthoProjFamily.1 false))

/-- **Tier +1 Break 1 (`l3_pauli_not_joint_effect_compatible`):**
The Pauli `Z` and `X` binary effects are intrinsically incompatible in `quantumBaseNormSpace (Fin 2)`:
through `binaryEffectCompatible_iff_psd_table`, the matrix statement
`QuantumOperatorLayer.pauli_xz_no_joint_povm`. -/
theorem l3_pauli_not_joint_effect_compatible :
    ¬ BinaryEffectCompatible (quantumBaseNormSpace (Fin 2)) projZ0Effect projXPlusEffect := by
  have hZ : rieszHerm projZ0Effect.form = projZ0 := rieszHerm_effectOfMatrix _ _ _
  have hX : rieszHerm projXPlusEffect.form = projXPlus := rieszHerm_effectOfMatrix _ _ _
  rw [binaryEffectCompatible_iff_psd_table, hZ, hX, one_sub_projZ0, one_sub_projXPlus]
  exact pauli_xz_no_joint_povm

/-- Projective Lüders measurement of an orthogonal projection family `P`, packaged as an
`OperationalInstrument` with branches `X ↦ P k * X * (P k)ᴴ`. -/
noncomputable def ludersInstrument {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
    (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P) :
    OperationalInstrument (quantumBaseNormSpace n) κ where
  branch k :=
    { toFun := fun X => ⟨P k * X.1 * (P k)ᴴ, (herm_isHermitian X).conj_right (P k)⟩
      map_add' := fun X Y => Subtype.ext (by
        change P k * (X.1 + Y.1) * (P k)ᴴ = P k * X.1 * (P k)ᴴ + P k * Y.1 * (P k)ᴴ
        rw [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun r X => Subtype.ext (by
        change P k * (r • X).1 * (P k)ᴴ =
          (r • (⟨P k * X.1 * (P k)ᴴ, (herm_isHermitian X).conj_right (P k)⟩ : HermMat n)).1
        rw [herm_smul_val, herm_smul_val, Matrix.mul_smul, Matrix.smul_mul]) }
  maps_pos k := fun {_} hX => hX.conj_right (P k)
  sum_preserves_unit X := by
    change ∑ k : κ, (P k * X.1 * (P k)ᴴ).trace.re = X.1.trace.re
    rw [← Complex.re_sum, ← Matrix.trace_sum]
    exact congrArg Complex.re ((ludersChannel P hP).apply_trace X.1)

/-- The average channel of `ludersInstrument P hP` is `ludersChannel P hP`. -/
theorem ludersInstrument_totalChannel_apply {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
    (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P) (X : HermMat n) :
    ((ludersInstrument P hP).totalChannel.map X).1 = (ludersChannel P hP).apply X.1 := by
  change ((∑ k : κ, (ludersInstrument P hP).branch k) X).1 = _
  rw [LinearMap.sum_apply, AddSubgroup.val_finsetSum]
  rfl

/-- The outcome-`k` effect of `ludersInstrument P hP` is the projector effect of `P k`. -/
theorem ludersInstrument_branchEffect {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]
    (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P) (k : κ) :
    (ludersInstrument P hP).branchEffect k =
      effectOfMatrix (P k) (isPosSemidef_of_starProjection (hP.1 k))
        (isPosSemidef_of_starProjection (hP.1 k).one_sub) := by
  apply Effect.ext
  ext X
  change (P k * X.1 * (P k)ᴴ).trace.re = (P k * X.1).trace.re
  have hPk : IsStarProjection (P k) := hP.1 k
  have htr : (P k * X.1 * (P k)ᴴ).trace = (P k * X.1).trace := by
    calc
      (P k * X.1 * (P k)ᴴ).trace = (P k * (X.1 * (P k)ᴴ)).trace := by rw [Matrix.mul_assoc]
      _ = (X.1 * (P k)ᴴ * P k).trace := Matrix.trace_mul_comm _ _
      _ = (X.1 * ((P k)ᴴ * P k)).trace := by rw [Matrix.mul_assoc]
      _ = (X.1 * P k).trace := by
            rw [(isHermitian_of_starProjection hPk).eq, hPk.isIdempotentElem]
      _ = (P k * X.1).trace := Matrix.trace_mul_comm _ _
  rw [htr]

/-- Pauli-Z projective Lüders measurement packaged as a binary `OperationalInstrument`. -/
noncomputable abbrev pauliZLudersInstrument :
    OperationalInstrument (quantumBaseNormSpace (Fin 2)) Bool :=
  ludersInstrument pauliZProj pauliZProj_isOrthoProjFamily

/-- **Tier +1 Break 2 (`l3_pauliZ_instrument_disturbs`):**
`pauliZLudersInstrument` cannot be non-disturbing — derived in two lines directly from
`l3_pauli_not_joint_effect_compatible` via `OperationalSpace.incompatible_implies_instrument_disturbs`. -/
theorem l3_pauliZ_instrument_disturbs :
    ¬ InstrumentNonDisturbing (quantumBaseNormSpace (Fin 2)) pauliZLudersInstrument := by
  refine incompatible_implies_instrument_disturbs (f := projXPlusEffect) ?_
  rw [ludersInstrument_branchEffect pauliZProj pauliZProj_isOrthoProjFamily true]
  exact l3_pauli_not_joint_effect_compatible

/-- Explicit Pauli-`X` disturbance witness on `plusState`, connecting directly to
`QuantumOperatorLayer.pauli_luders_disturbs_x`. -/
theorem l3_pauliZ_instrument_disturbs_plusState :
    projXPlusEffect.eval (densityToState plusState) = 1 ∧
    projXPlusEffect.eval
      (pauliZLudersInstrument.totalChannel.applyState (densityToState plusState)) = (1 / 2 : ℝ) ∧
    projXPlusEffect.eval
      (pauliZLudersInstrument.totalChannel.applyState (densityToState plusState)) ≠
      projXPlusEffect.eval (densityToState plusState) := by
  have hXeq : projXPlus = ((1 / 2 : ℝ) : ℂ) • (1 + pauliX) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [projXPlus, pauliX]
  have h1 : projXPlusEffect.eval (densityToState plusState) = 1 := by
    change (projXPlus * plusState.mat).trace.re = 1
    rw [hXeq, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_smul,
      Matrix.trace_add, plusState.trace_one, pauli_luders_disturbs_x.1, smul_eq_mul]
    norm_num
  have h2 : projXPlusEffect.eval
      (pauliZLudersInstrument.totalChannel.applyState (densityToState plusState)) =
      (1 / 2 : ℝ) := by
    change (projXPlus * (pauliZLudersInstrument.totalChannel.map (densityToState plusState).val).1).trace.re =
      (1 / 2 : ℝ)
    rw [ludersInstrument_totalChannel_apply]
    change (projXPlus * (ludersChannel pauliZProj pauliZProj_isOrthoProjFamily).apply
      plusState.mat).trace.re = (1 / 2 : ℝ)
    rw [hXeq, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_smul,
      Matrix.trace_add,
      (ludersChannel pauliZProj pauliZProj_isOrthoProjFamily).apply_trace plusState.mat,
      plusState.trace_one, pauli_luders_disturbs_x.2.1, add_zero, smul_eq_mul, mul_one,
      Complex.ofReal_re]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

/-- Separability predicate on `State (quantumBaseNormSpace (m × n))` lifted from
`QuantumOperatorLayer.IsSeparable`. -/
def QuantumSeparable {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (s : State (quantumBaseNormSpace (m × n))) : Prop :=
  IsSeparable (stateToDensity s)

/-- Equivalence between `QuantumSeparable` and matrix-free `OperationalSpace.IsSeparableState`. -/
theorem quantumSeparable_iff_isSeparableState {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (s : State (quantumBaseNormSpace (m × n))) :
    QuantumSeparable s ↔ IsSeparableState (quantumBipartiteComposite m n) s := by
  constructor
  · rintro ⟨Λ, hFin, w, σA, σB, hmat⟩
    letI : Fintype Λ := hFin
    let e : Λ ≃ Fin (Fintype.card Λ) := Fintype.equivFin Λ
    refine ⟨Fintype.card Λ, fun i => w.w (e.symm i),
      fun i => densityToState (σA (e.symm i)), fun i => densityToState (σB (e.symm i)),
      fun i => w.nonneg (e.symm i), ?_, ?_⟩
    · rw [Equiv.sum_comp e.symm w.w]
      exact w.sum_eq_one
    · apply Subtype.ext
      change (stateToDensity s).mat = _
      rw [hmat, AddSubgroup.val_finsetSum]
      symm
      calc
        ∑ i : Fin (Fintype.card Λ),
            (w.w (e.symm i) • ((quantumBipartiteComposite m n).prodState
              (densityToState (σA (e.symm i))) (densityToState (σB (e.symm i)))).val).1
            = ∑ i : Fin (Fintype.card Λ),
                (w.w (e.symm i) : ℂ) • ((σA (e.symm i)).mat ⊗ₖ (σB (e.symm i)).mat) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [herm_smul_val]
              rfl
        _ = ∑ l : Λ, (w.w l : ℂ) • ((σA l).mat ⊗ₖ (σB l).mat) :=
              Equiv.sum_comp e.symm (fun l => (w.w l : ℂ) • ((σA l).mat ⊗ₖ (σB l).mat))
  · rintro ⟨k, w, s₁, s₂, hw, hsum, hs⟩
    let wd : ObservationalFidelity.FinDist (Fin k) :=
      { w := w
        nonneg := hw
        sum_eq_one := hsum }
    refine ⟨Fin k, inferInstance, wd, fun i => stateToDensity (s₁ i),
      fun i => stateToDensity (s₂ i), ?_⟩
    change s.val.1 = _
    rw [hs, AddSubgroup.val_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [herm_smul_val]
    rfl

/-- Operational binary effect `(1 / 2) • (1 + M)` associated with any Hermitian involution `M`
(`Mᴴ = M`, `M * M = 1`), whose signed observable `signedForm` has exact Riesz matrix `M`. -/
noncomputable def involutionEffect {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : IsHermitian M ∧ M * M = 1) :
    Effect (quantumBaseNormSpace n) :=
  effectOfMatrix (((1 / 2 : ℝ) : ℂ) • (1 + M))
    ((IsPosSemidef.one_add_of_one_sub_sq hM.1
      (by rw [hM.2, sub_self]; exact isPosSemidef_zero)).smul_nonneg (by norm_num))
    (by
      have hsub : (1 : Matrix n n ℂ) - ((1 / 2 : ℝ) : ℂ) • (1 + M) =
          ((1 / 2 : ℝ) : ℂ) • (1 - M) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        push_cast
        ring
      rw [hsub]
      exact (IsPosSemidef.one_sub_of_one_sub_sq hM.1
        (by rw [hM.2, sub_self]; exact isPosSemidef_zero)).smul_nonneg (by norm_num))

theorem rieszHerm_involutionEffect_signedForm {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : IsHermitian M ∧ M * M = 1) :
    rieszHerm (involutionEffect M hM).signedForm = M := by
  refine rieszHerm_eq_of_trace_re (involutionEffect M hM).signedForm hM.1 fun X => ?_
  rw [Effect.signedForm_apply]
  change 2 * ((((1 / 2 : ℝ) : ℂ) • (1 + M)) * X.1).trace.re - X.1.trace.re = (M * X.1).trace.re
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_add,
    smul_eq_mul, Complex.re_ofReal_mul, Complex.add_re]
  ring

/-- The operational CHSH value of the involution effects of `A₀ A₁` and `B₀ B₁` on a density
state `ρ` is the matrix CHSH value `Re Tr (ρ * chshOp A₀ A₁ B₀ B₁)`. -/
theorem chshValue_involutionEffect {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A₀ A₁ : Matrix m m ℂ} {B₀ B₁ : Matrix n n ℂ}
    (hA₀ : IsHermitian A₀ ∧ A₀ * A₀ = 1) (hA₁ : IsHermitian A₁ ∧ A₁ * A₁ = 1)
    (hB₀ : IsHermitian B₀ ∧ B₀ * B₀ = 1) (hB₁ : IsHermitian B₁ ∧ B₁ * B₁ = 1)
    (ρ : DensityState (m × n)) :
    (quantumBipartiteComposite m n).chshValue (involutionEffect A₀ hA₀) (involutionEffect A₁ hA₁)
        (involutionEffect B₀ hB₀) (involutionEffect B₁ hB₁) (densityToState ρ) =
      (ρ.mat * chshOp A₀ A₁ B₀ B₁).trace.re := by
  change ((rieszHerm (involutionEffect A₀ hA₀).signedForm ⊗ₖ
        rieszHerm (involutionEffect B₀ hB₀).signedForm) * ρ.mat).trace.re +
      ((rieszHerm (involutionEffect A₀ hA₀).signedForm ⊗ₖ
        rieszHerm (involutionEffect B₁ hB₁).signedForm) * ρ.mat).trace.re +
      ((rieszHerm (involutionEffect A₁ hA₁).signedForm ⊗ₖ
        rieszHerm (involutionEffect B₀ hB₀).signedForm) * ρ.mat).trace.re -
      ((rieszHerm (involutionEffect A₁ hA₁).signedForm ⊗ₖ
        rieszHerm (involutionEffect B₁ hB₁).signedForm) * ρ.mat).trace.re =
    (ρ.mat * chshOp A₀ A₁ B₀ B₁).trace.re
  rw [rieszHerm_involutionEffect_signedForm A₀ hA₀, rieszHerm_involutionEffect_signedForm A₁ hA₁,
    rieszHerm_involutionEffect_signedForm B₀ hB₀, rieszHerm_involutionEffect_signedForm B₁ hB₁,
    Matrix.trace_mul_comm ρ.mat (chshOp A₀ A₁ B₀ B₁)]
  dsimp only [chshOp]
  rw [Matrix.sub_mul, Matrix.add_mul, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_add, Complex.sub_re, Complex.add_re, Complex.add_re]

/-- **`CHSHBounded` gives the matrix bound for every four involutions
(`chshBounded_involutions`):** if every density state in `S` is `CHSHBounded` in
`quantumBipartiteComposite m n`, then `|Re Tr (ρ * chshOp A₀ A₁ B₀ B₁)| ≤ 2` for every `ρ` in `S`
and all Hermitian involutions `A₀ A₁ B₀ B₁` (their involution effects in
`chshValue_involutionEffect`). -/
theorem chshBounded_involutions {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (S : DensityState (m × n) → Prop)
    (h : CHSHBounded (quantumBipartiteComposite m n) (fun s => S (stateToDensity s)))
    {A₀ A₁ : Matrix m m ℂ} {B₀ B₁ : Matrix n n ℂ}
    (hA₀ : IsHermitian A₀ ∧ A₀ * A₀ = 1) (hA₁ : IsHermitian A₁ ∧ A₁ * A₁ = 1)
    (hB₀ : IsHermitian B₀ ∧ B₀ * B₀ = 1) (hB₁ : IsHermitian B₁ ∧ B₁ * B₁ = 1)
    {ρ : DensityState (m × n)} (hρ : S ρ) :
    |(ρ.mat * chshOp A₀ A₁ B₀ B₁).trace.re| ≤ 2 := by
  have hbound := h (densityToState ρ) hρ
    (involutionEffect A₀ hA₀) (involutionEffect A₁ hA₁)
    (involutionEffect B₀ hB₀) (involutionEffect B₁ hB₁)
  rwa [chshValue_involutionEffect] at hbound

/-- **Tier +1 Break 3 (`l3_chsh_separable_vs_entangled`):**
On `quantumBipartiteComposite (Fin 2) (Fin 2)`, `CHSHBounded` holds across all separable states
`QuantumSeparable`, yet fails globally (`¬ CHSHBounded ... (fun _ => True)`) because `bellPhiPlus`
reaches the CHSH value `2 * √2 > 2` with the standard CHSH observables (through
`chshBounded_involutions`); every model is bounded by `4` (`OperationalSpace.chsh_le_four`); the
quantum upper bound `2 * √2` is not proved. -/
theorem l3_chsh_separable_vs_entangled :
    CHSHBounded (quantumBipartiteComposite (Fin 2) (Fin 2)) QuantumSeparable ∧
    ¬ CHSHBounded (quantumBipartiteComposite (Fin 2) (Fin 2)) (fun _ => True) := by
  constructor
  · intro s hs a₀ a₁ b₀ b₁
    exact chsh_le_two_of_separable (quantumBipartiteComposite (Fin 2) (Fin 2)) s
      ((quantumSeparable_iff_isSeparableState s).mp hs) a₀ a₁ b₀ b₁
  · intro hAll
    have hle : (bellPhiPlus.mat * bellChshOp).trace.re ≤ 2 :=
      (abs_le.mp (chshBounded_involutions (fun _ => True) hAll chshA₀_involution chshA₁_involution
        chshB₀_involution chshB₁_involution (ρ := bellPhiPlus) trivial)).2
    linarith [bell_chsh_eq_two_sqrt_two.2]

/-- Every pure quantum state `|ψ⟩⟨ψ|` satisfies `UniqueProductMarginal` in
`quantumBipartiteComposite n n`, lifted directly from `PureMarginalFactorization.pure_both_marginals_eq_prod`. -/
theorem pure_uniqueProductMarginal {n : Type*} [Fintype n] [DecidableEq n]
    (ψ : n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    UniqueProductMarginal (quantumBipartiteComposite n n)
      (densityToState (DensityState.pure ψ hψ)) := by
  intro ρ hL hR
  have hR' : OperationalSpace.Quantum.partialTraceRightDensity (stateToDensity ρ) =
      DensityState.pure ψ hψ := by
    have h1 : densityToState (OperationalSpace.Quantum.partialTraceRightDensity (stateToDensity ρ)) =
        densityToState (DensityState.pure ψ hψ) := by
      rw [← OperationalSpace.Quantum.partialTraceRightChannel_applyDensity,
        ← krausPositiveUnitMap_applyState, densityToState_stateToDensity]
      exact hL
    exact (stateToDensity_densityToState _).symm.trans
      ((congrArg stateToDensity h1).trans (stateToDensity_densityToState _))
  have hL' : OperationalSpace.Quantum.partialTraceLeftDensity (stateToDensity ρ) =
      DensityState.pure ψ hψ := by
    have h1 : densityToState (OperationalSpace.Quantum.partialTraceLeftDensity (stateToDensity ρ)) =
        densityToState (DensityState.pure ψ hψ) := by
      rw [← OperationalSpace.Quantum.partialTraceLeftChannel_applyDensity,
        ← krausPositiveUnitMap_applyState, densityToState_stateToDensity]
      exact hR
    exact (stateToDensity_densityToState _).symm.trans
      ((congrArg stateToDensity h1).trans (stateToDensity_densityToState _))
  have hprod : stateToDensity ρ =
      OperationalSpace.Quantum.prodDensity (DensityState.pure ψ hψ) (DensityState.pure ψ hψ) :=
    OperationalSpace.Quantum.pure_both_marginals_eq_prod (stateToDensity ρ) ψ hψ ψ hψ hR' hL'
  rw [← densityToState_stateToDensity ρ, hprod]
  apply State.ext
  apply Subtype.ext
  change (OperationalSpace.Quantum.prodDensity (DensityState.pure ψ hψ)
      (DensityState.pure ψ hψ)).mat =
    (OperationalSpace.Quantum.prodDensity
      (stateToDensity (densityToState (DensityState.pure ψ hψ)))
      (stateToDensity (densityToState (DensityState.pure ψ hψ)))).mat
  rw [stateToDensity_densityToState]

/-- The product of two lifted density states in `quantumBipartiteComposite` is the lifted
Kronecker product. -/
theorem quantumBipartiteComposite_prodState_densityToState {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (ρ : DensityState m) (σ : DensityState n) :
    (quantumBipartiteComposite m n).prodState (densityToState ρ) (densityToState σ) =
      densityToState (OperationalSpace.Quantum.prodDensity ρ σ) :=
  State.ext (Subtype.ext rfl)

/-- Cloning expands the distance of `|0⟩⟨0|` and `|+⟩⟨+|`: their base distance (`≤ 3/4`) is
strictly below that of `|00⟩⟨00|` and `|++⟩⟨++|` (`≥ 6/7`). -/
theorem quantum_baseDist_zeroQubit_plusState_expands :
    (quantumBaseNormSpace (Fin 2)).baseDist
        (densityToState OperationalSpace.Quantum.zeroQubit).val (densityToState plusState).val <
      (quantumBaseNormSpace (Fin 2 × Fin 2)).baseDist
        ((quantumBipartiteComposite (Fin 2) (Fin 2)).prodState
          (densityToState OperationalSpace.Quantum.zeroQubit)
          (densityToState OperationalSpace.Quantum.zeroQubit)).val
        ((quantumBipartiteComposite (Fin 2) (Fin 2)).prodState
          (densityToState plusState) (densityToState plusState)).val := by
  rw [quantum_baseDist_eq_traceDist, quantumBipartiteComposite_prodState_densityToState,
    quantumBipartiteComposite_prodState_densityToState, quantum_baseDist_eq_traceDist]
  linarith [OperationalSpace.Quantum.traceDist_zeroQubit_plusState_le,
    OperationalSpace.Quantum.traceDist_prod_zeroQubit_plusState_ge]

/-- **No cloning of `|0⟩⟨0|` and `|+⟩⟨+|` (`l3_no_cloning_zeroQubit_plusState`):**
No CPTP `KrausChannel ι (Fin 2) (Fin 2 × Fin 2)` clones both states: a case of
`OperationalSpace.no_cloning_of_product_dist_expansion` with
`quantum_baseDist_zeroQubit_plusState_expands`. -/
theorem l3_no_cloning_zeroQubit_plusState {ι : Type*} [Fintype ι]
    (Φ : KrausChannel ι (Fin 2) (Fin 2 × Fin 2)) :
    ¬ (Φ.applyDensity OperationalSpace.Quantum.zeroQubit =
        OperationalSpace.Quantum.prodDensity OperationalSpace.Quantum.zeroQubit
          OperationalSpace.Quantum.zeroQubit ∧
       Φ.applyDensity plusState = OperationalSpace.Quantum.prodDensity plusState plusState) := by
  rintro ⟨h0, h1⟩
  refine no_cloning_of_product_dist_expansion (quantumBipartiteComposite (Fin 2) (Fin 2))
    (krausPositiveUnitMap Φ) quantum_baseDist_zeroQubit_plusState_expands ⟨?_, ?_⟩
  · rw [krausPositiveUnitMap_applyState, h0, quantumBipartiteComposite_prodState_densityToState]
  · rw [krausPositiveUnitMap_applyState, h1, quantumBipartiteComposite_prodState_densityToState]

/-- **Tier +1 Break 4 (`l3_no_universal_broadcasting_via_operational_dpi`):**
Full Barnum pure-state no-broadcasting for every CPTP `KrausChannel ι (Fin 2) (Fin 2 × Fin 2)`,
derived directly from the 5-line universal base-norm DPI (`OperationalSpace.no_broadcasting_of_dist_expansion`),
`PureMarginalFactorization.pure_both_marginals_eq_prod` and
`quantum_baseDist_zeroQubit_plusState_expands`. -/
theorem l3_no_universal_broadcasting_via_operational_dpi {ι : Type*} [Fintype ι]
    (Φ : KrausChannel ι (Fin 2) (Fin 2 × Fin 2)) :
    ¬ Broadcasts (quantumBipartiteComposite (Fin 2) (Fin 2)) (fun _ => True)
      (krausPositiveUnitMap Φ) :=
  no_broadcasting_of_dist_expansion (quantumBipartiteComposite (Fin 2) (Fin 2))
    (fun _ => True) (krausPositiveUnitMap Φ) trivial trivial
    (pure_uniqueProductMarginal ket0 ket0_norm)
    (pure_uniqueProductMarginal plusVec plusVec_norm)
    quantum_baseDist_zeroQubit_plusState_expands

/-! ## Section 5: Exact Commutative Downward Recovery (`L3` → `L2`) -/

/-- Canonical diagonal operational channel embedding `classicalBaseNormSpace U` into
`quantumBaseNormSpace U`. -/
noncomputable def diagEmbedChannel (U : Type*) [Fintype U] [DecidableEq U] :
    PositiveUnitMap (Models.ClassicalL2.classicalBaseNormSpace U) (quantumBaseNormSpace U) where
  map :=
    { toFun := fun f => ⟨Matrix.diagonal (fun u => (f u : ℂ)), isHermitian_diagonal_real f⟩
      map_add' := fun f g => Subtype.ext (by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.diagonal_apply_ne _ hij])
      map_smul' := fun r f => Subtype.ext (by
        rw [herm_smul_val]
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.diagonal_apply_ne _ hij]) }
  maps_cone hf := IsPosSemidef.diagonal hf
  preserves_trace f := by
    change (Matrix.diagonal (fun u => (f u : ℂ))).trace.re = ∑ u : U, f u
    rw [Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ => Complex.ofReal_re (f u)

theorem diagEmbedChannel_applyState {U : Type*} [Fintype U] [DecidableEq U]
    (p : ObservationalFidelity.FinDist U) :
    (diagEmbedChannel U).applyState (Models.ClassicalL2.finDistToState p) =
      densityToState (diagState p) :=
  State.ext (Subtype.ext rfl)

/-- **Exact Commutative Downward Recovery (`l3_commutative_recovers_l2`):**
`diagEmbedChannel` / `diagState` embeds `classicalBaseNormSpace U` isometrically into
`quantumBaseNormSpace U` at both the vector `baseNorm` level and the state `traceDist = tvDist`
level. -/
theorem l3_commutative_recovers_l2 {U : Type*} [Fintype U] [DecidableEq U] :
    (∀ f : U → ℝ,
      (quantumBaseNormSpace U).baseSeminorm ((diagEmbedChannel U).map f) =
        (Models.ClassicalL2.classicalBaseNormSpace U).baseSeminorm f) ∧
    (∀ p q : ObservationalFidelity.FinDist U,
      (quantumBaseNormSpace U).baseDist
        ((diagEmbedChannel U).applyState (Models.ClassicalL2.finDistToState p)).val
        ((diagEmbedChannel U).applyState (Models.ClassicalL2.finDistToState q)).val =
      (Models.ClassicalL2.classicalBaseNormSpace U).baseDist
        (Models.ClassicalL2.finDistToState p).val
        (Models.ClassicalL2.finDistToState q).val) ∧
    (∀ p q : ObservationalFidelity.FinDist U,
      traceDist (diagState p) (diagState q) = ObservationalFidelity.tvDist p q) := by
  refine ⟨?_, ?_, diagState_traceDist_eq_tvDist⟩
  · intro f
    rw [quantum_baseNorm_eq_traceNormSplit, Models.ClassicalL2.classical_baseSeminorm_eq_l1]
    let w : SpectralWitness (Matrix.diagonal (fun u : U => (f u : ℂ))) :=
      { U := 1
        unitary := isUnitary_one
        eigs := f
        decomp := by rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] }
    exact spectral_traceNormSplit w
  · intro p q
    rw [diagEmbedChannel_applyState, diagEmbedChannel_applyState,
      quantum_baseDist_eq_traceDist, Models.ClassicalL2.classical_baseDist_eq_tvDist]
    exact diagState_traceDist_eq_tvDist p q

/-- Compatibility alias for `binaryEffectCompatible_iff_psd_table`. -/
theorem jointEffectCompatible_iff_psd_table {n : Type*} [Fintype n] [DecidableEq n]
    (e f : Effect (quantumBaseNormSpace n)) :
    BinaryEffectCompatible (quantumBaseNormSpace n) e f ↔
      ∃ G : Bool × Bool → Matrix n n ℂ,
        (∀ ab, IsPosSemidef (G ab)) ∧
        G (true, true) + G (true, false) = rieszHerm e.form ∧
        G (false, true) + G (false, false) = 1 - rieszHerm e.form ∧
        G (true, true) + G (false, true) = rieszHerm f.form ∧
        G (true, false) + G (false, false) = 1 - rieszHerm f.form :=
  binaryEffectCompatible_iff_psd_table e f

/-- **Joint POVM table is binary effect compatibility** (moved from `UniversalKernel`). -/
theorem jointPOVMCompatiblePair_iff_jointEffectCompatible {n : Type*} [Fintype n] [DecidableEq n]
    {E F : Matrix n n ℂ} (hE : IsPosSemidef E) (h1E : IsPosSemidef (1 - E))
    (hF : IsPosSemidef F) (h1F : IsPosSemidef (1 - F)) :
    JointPOVMCompatiblePair E (1 - E) F (1 - F) ↔
      BinaryEffectCompatible (quantumBaseNormSpace n)
        (effectOfMatrix E hE h1E) (effectOfMatrix F hF h1F) := by
  rw [binaryEffectCompatible_iff_psd_table, rieszHerm_effectOfMatrix, rieszHerm_effectOfMatrix]
  rfl

/-- **Projective non-disturbance gives instrument non-disturbance** (moved from `UniversalKernel`). -/
theorem instrumentNonDisturbing_of_projectiveNonDisturbing {n κ : Type*} [Fintype n]
    [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P) (h : ProjectiveNonDisturbing P hP) :
    InstrumentNonDisturbing (quantumBaseNormSpace n) (ludersInstrument P hP) := by
  intro e s
  change e.form ((ludersInstrument P hP).totalChannel.map s.val) = e.form s.val
  rw [rieszHerm_eval e.form, rieszHerm_eval e.form s.val, ludersInstrument_totalChannel_apply]
  exact congrArg Complex.re (h _ (rieszHerm_isHermitian e.form) (stateToDensity s))

/-- **Tier +1 Separation 2 (`l3_pauliZ_not_nondisturbing`):** moved from `UniversalKernel`. -/
theorem l3_pauliZ_not_nondisturbing :
    ¬ ProjectiveNonDisturbing pauliZProj pauliZProj_isOrthoProjFamily := fun h =>
  l3_pauliZ_instrument_disturbs (instrumentNonDisturbing_of_projectiveNonDisturbing _ _ h)

end OperationalSpace.Models.QuantumL3
