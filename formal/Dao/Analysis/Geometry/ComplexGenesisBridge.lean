import Dao.Core.Number.ComplexAlgebra
import Dao.Analysis.Geometry.ComplexNecessity
import Dao.Analysis.Geometry.RenouNetwork

/-!
# Unified Bridge: Quadratic Extensions, Split Chirality & Multi-System Composition (`Dao.Analysis.Geometry.ComplexGenesisBridge`)

Proof-term-linked Rank-1 bridge connecting the Rank-0 algebraic foundation
(`Dao.Core.Number.ComplexAlgebra`) with the Rank-1 finite-dimensional matrix geometry modules
(`Dao.Analysis.Geometry.ComplexNecessity` and `Dao.Analysis.Geometry.RenouNetwork`).

## Core Discovery

On a single two-dimensional real block, the quarter-turn generator `J = realRotGen` satisfies
`J² = -1` and realizes the Rank-0 complex branch (`α = -1`) of `Quad ℝ` via
`ComplexAlgebra.complexUniversalProperty`, matching `ComplexNecessity.realifyMat` on `1 × 1`
complex matrices.

When two local complex structures `J_A = J ⊗ₖ I` and `J_B = I ⊗ₖ J` are composed by standard
real Kronecker product, each factor still squares to `-1` and the two factors commute, so their
joint relative-chirality operator `J_A * J_B = J ⊗ₖ J = realSigmaYTensorSigmaY` satisfies
`(J_A * J_B)² = (-1) * (-1) = +1`. Thus tensoring two local complex structures jumps from the
Rank-0 complex integral domain (`α = -1`) to the Rank-0 split-complex zero-divisor algebra
(`α = +1`), realized via `ComplexAlgebra.splitUniversalProperty`.

Under this canonical lift, the scaled Rank-0 null-cone zero-divisor factors `(1/2, 1/2)` and
`(1/2, -1/2)` from `ComplexAlgebra.splitHasNullConeZeroDivisors` map identically to the global
two-rebit orthogonal idempotent projectors `realBlindPOVMPlus` and `realBlindPOVMMinus`, whose
trace-normalized states `realBlindStatePlus` and `realBlindStateMinus` are the `+1` and `-1`
eigen-sectors of `J ⊗ₖ J` (product-blind yet globally separated with `baseDist = 1`).
Over `ℂ`, a shared global `i` yields `(i I) ⊗ₖ (i I) = -I`, collapsing the relative chirality
freedom; complex local tomography holds and `RenouNetwork.renouComplexStrictlyBeatsEveryRealNetwork`
holds across all finite-dimensional real independent-source network models.

## Honest Scope, Assumptions & Boundaries (`DE-30`)

- **Finite-dimensional matrix models only:** All matrix results live on finite index types over
  `ℝ` and `ℂ`; no infinite-dimensional Hilbert spaces, C*-algebras, or field theories are claimed.
- **Standard tensor-product composition premise:** The two-rebit blindness, split-complex jump,
  and Renou network separation all rely on the standard Kronecker-product composition rule.
  Alternative real formulations with modified composition rules (e.g., Barrios Hita et al., 2025,
  arXiv:2503.17307) change the premise and are not ruled out here.
- **Single-system sufficiency preserved:** On a single system, `realRotGen` reproduces complex
  arithmetic via `complexUniversalProperty`, matching `singleSystemRealReproducesComplex`.
- **No new physics claim:** Connects standard algebraic facts (quadratic extensions, split-complex
  idempotents, real/complex local tomography, Renou et al. 2021) by explicit Lean proof terms.
- **Tier:** `Horizon` mathematical substrate (`Dao.Analysis.Geometry`, Rank 1), domain-free and
  carrying no downstream normative or empirical claim.
- **Axioms:** Standard Mathlib axioms `[propext, Classical.choice, Quot.sound]` only; zero
  `sorry`, zero custom `axiom`.
-/

namespace Dao.Analysis.Geometry.ComplexGenesisBridge

open scoped Matrix Kronecker
open Dao.Core.WenSemantics.DifferentialRing
open Dao.Core.Number.ComplexAlgebra
open Dao.Analysis.Geometry.BaseNorm
open Dao.Analysis.Geometry.ComplexNecessity
open Dao.Analysis.Geometry.RenouNetwork

noncomputable section

/-! ## §0. Classical `ℝ` as Rank-0 `CommRingData` and `OrderedRingData` -/

/-- The classical real field `ℝ` packaged as a Rank-0 `CommRingData`. -/
def realCommRingData : CommRingData ℝ where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (-·)
  mul := (· * ·)
  addAssoc := add_assoc
  addComm := add_comm
  zeroAdd := zero_add
  addLeftNeg := neg_add_cancel
  mulAssoc := mul_assoc
  mulComm := mul_comm
  oneMul := one_mul
  leftDistrib := mul_add

/-- The classical real field `ℝ` packaged as a Rank-0 `OrderedRingData`. -/
def realOrderedRingData : OrderedRingData ℝ where
  ring := realCommRingData
  oneNeZero := one_ne_zero
  lt := (· < ·)
  ltIrrefl := lt_irrefl
  ltTrans := fun h₁ h₂ => lt_trans h₁ h₂
  ltTrichotomy := lt_trichotomy
  addLtAddLeft := fun c {_ _} h => by
    change c + _ < c + _
    linarith
  mulPos := fun h₁ h₂ => mul_pos h₁ h₂

/-! ## §1. Single-System Complexification via Rank-0 `complexUniversalProperty` -/

/-- The 2D real rotation subalgebra `{ a • 1 + b • realRotGen | a, b ∈ ℝ } ⊆ M₂(ℝ)`. -/
def realRotSubmodule : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) where
  carrier := { M | ∃ a b : ℝ, M = a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • realRotGen }
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a + c, b + d, ?_⟩
    simp only [add_smul]
    abel
  smul_mem' := by
    rintro r _ ⟨a, b, rfl⟩
    refine ⟨r * a, r * b, ?_⟩
    simp only [smul_add, smul_smul]

/-- Carrier type for the commutative 2D real rotation subalgebra. -/
abbrev RealRotSubalg := ↥realRotSubmodule

private theorem realRotLinearCombMul (a b c d : ℝ) :
    (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • realRotGen) *
    (c • (1 : Matrix (Fin 2) (Fin 2) ℝ) + d • realRotGen) =
    (a * c - b * d) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (a * d + b * c) • realRotGen := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    realRotGen_sq, smul_neg]
  ext i j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem realRotLinearCombExt {a b c d : ℝ}
    (h : a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • realRotGen =
         c • (1 : Matrix (Fin 2) (Fin 2) ℝ) + d • realRotGen) :
    a = c ∧ b = d := by
  have h00 := congrFun (congrFun h 0) 0
  have h10 := congrFun (congrFun h 1) 0
  simp [realRotGen] at h00 h10
  exact ⟨h00, h10⟩

/-- Multiplication on `RealRotSubalg`, closed via `realRotGen_sq`. -/
def realRotMul (x y : RealRotSubalg) : RealRotSubalg :=
  ⟨x.val * y.val, by
    obtain ⟨a, b, ha⟩ := x.property
    obtain ⟨c, d, hc⟩ := y.property
    rw [ha, hc, realRotLinearCombMul]
    exact ⟨a * c - b * d, a * d + b * c, rfl⟩⟩

/-- Rank-0 `CommRingData` structure on the 2D real rotation subalgebra `RealRotSubalg`. -/
def realRotSubalgRing : CommRingData RealRotSubalg where
  zero := 0
  one := ⟨1, ⟨1, 0, by simp⟩⟩
  add := (· + ·)
  neg := (-·)
  mul := realRotMul
  addAssoc := add_assoc
  addComm := add_comm
  zeroAdd := zero_add
  addLeftNeg := neg_add_cancel
  mulAssoc := fun x y z => Subtype.ext (Matrix.mul_assoc x.val y.val z.val)
  mulComm := fun x y => Subtype.ext <| by
    obtain ⟨a, b, ha⟩ := x.property
    obtain ⟨c, d, hc⟩ := y.property
    change x.val * y.val = y.val * x.val
    rw [ha, hc, realRotLinearCombMul, realRotLinearCombMul]
    congr 1 <;> congr 1 <;> ring
  oneMul := fun x => Subtype.ext (Matrix.one_mul x.val)
  leftDistrib := fun x y z => Subtype.ext (Matrix.mul_add x.val y.val z.val)

/-- The canonical quarter-turn generator `realRotGen` viewed inside `RealRotSubalg`. -/
def realRotGenElem : RealRotSubalg := ⟨realRotGen, ⟨0, 1, by simp⟩⟩

theorem realRotGenElemSq :
    realRotSubalgRing.mul realRotGenElem realRotGenElem =
      realRotSubalgRing.neg realRotSubalgRing.one :=
  Subtype.ext realRotGen_sq

/-- Canonical scalar embedding `r ↦ r • 1` into `RealRotSubalg`. -/
def realEmbedRot : RingHom realCommRingData realRotSubalgRing where
  toFun r := ⟨r • 1, ⟨r, 0, by simp⟩⟩
  mapZero := Subtype.ext (zero_smul ℝ _)
  mapOne := Subtype.ext (one_smul ℝ _)
  mapAdd a b := Subtype.ext (add_smul a b _)
  mapNeg a := Subtype.ext (neg_smul a _)
  mapMul a b := Subtype.ext <| by
    change (a * b) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = (a • 1) * (b • 1)
    simp [smul_smul, mul_comm]

/-- **§1a:** `realRotGen` realizes the Rank-0 universal property `complexUniversalProperty`
of `Quad ℝ` at `α = -1` inside `RealRotSubalg`. -/
theorem realRotGenRealizesComplexUniversalProperty :
    ∃ lift : RingHom (quadCommRing realCommRingData (realCommRingData.neg realCommRingData.one))
        realRotSubalgRing,
      (∀ r : ℝ, lift.toFun (quadEmbed realCommRingData r) = realEmbedRot.toFun r) ∧
      lift.toFun (quadAxis realCommRingData) = realRotGenElem ∧
      (∀ g : RingHom (quadCommRing realCommRingData (realCommRingData.neg realCommRingData.one))
          realRotSubalgRing,
        (∀ r : ℝ, g.toFun (quadEmbed realCommRingData r) = realEmbedRot.toFun r) →
        g.toFun (quadAxis realCommRingData) = realRotGenElem →
        ∀ z : Quad ℝ, g.toFun z = lift.toFun z) :=
  complexUniversalProperty realCommRingData realRotSubalgRing realEmbedRot
    realRotGenElem realRotGenElemSq

/-- The canonical ring homomorphism from `Quad ℝ` (`α = -1`) to `RealRotSubalg`
selected from `realRotGenRealizesComplexUniversalProperty`. -/
def realRotLift :
    RingHom (quadCommRing realCommRingData (realCommRingData.neg realCommRingData.one))
      realRotSubalgRing :=
  realRotGenRealizesComplexUniversalProperty.choose

private theorem realRotLiftSpec :
    (∀ r : ℝ, realRotLift.toFun (quadEmbed realCommRingData r) = realEmbedRot.toFun r) ∧
    realRotLift.toFun (quadAxis realCommRingData) = realRotGenElem ∧
    (∀ g : RingHom (quadCommRing realCommRingData (realCommRingData.neg realCommRingData.one))
        realRotSubalgRing,
      (∀ r : ℝ, g.toFun (quadEmbed realCommRingData r) = realEmbedRot.toFun r) →
      g.toFun (quadAxis realCommRingData) = realRotGenElem →
      ∀ z : Quad ℝ, g.toFun z = realRotLift.toFun z) :=
  realRotGenRealizesComplexUniversalProperty.choose_spec

theorem realRotLiftEval (z : Quad ℝ) :
    (realRotLift.toFun z).val = z.re • (1 : Matrix (Fin 2) (Fin 2) ℝ) + z.im • realRotGen := by
  let explicitLift :
      RingHom (quadCommRing realCommRingData (realCommRingData.neg realCommRingData.one))
        realRotSubalgRing :=
    { toFun := fun w => ⟨w.re • (1 : Matrix (Fin 2) (Fin 2) ℝ) + w.im • realRotGen,
        ⟨w.re, w.im, rfl⟩⟩
      mapZero := Subtype.ext (by
        change (0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (0 : ℝ) • realRotGen = 0
        simp)
      mapOne := Subtype.ext (by
        change (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (0 : ℝ) • realRotGen = 1
        simp)
      mapAdd := fun a b => Subtype.ext <| by
        change (a.re + b.re) • 1 + (a.im + b.im) • realRotGen =
          (a.re • 1 + a.im • realRotGen) + (b.re • 1 + b.im • realRotGen)
        simp only [add_smul]; abel
      mapNeg := fun a => Subtype.ext <| by
        change (-a.re) • 1 + (-a.im) • realRotGen = -(a.re • 1 + a.im • realRotGen)
        simp only [neg_smul]; abel
      mapMul := fun a b => Subtype.ext <| by
        change (a.re * b.re + (-1) * (a.im * b.im)) • 1 + (a.re * b.im + a.im * b.re) • realRotGen =
          (a.re • 1 + a.im • realRotGen) * (b.re • 1 + b.im • realRotGen)
        rw [realRotLinearCombMul]
        congr 1; congr 1; ring }
  have hEq := realRotLiftSpec.2.2 explicitLift
    (fun r => Subtype.ext (by simp [explicitLift, quadEmbed, realEmbedRot, realCommRingData]))
    (Subtype.ext (by simp [explicitLift, quadAxis, realRotGenElem, realCommRingData])) z
  exact (congrArg Subtype.val hEq).symm

/-- **§1b:** The universal-property lift `realRotLift : Quad ℝ → RealRotSubalg` is bijective. -/
theorem realRotLiftBijective : Function.Bijective realRotLift.toFun := by
  constructor
  · intro z w h
    have hv := congrArg Subtype.val h
    rw [realRotLiftEval z, realRotLiftEval w] at hv
    obtain ⟨hr, hi⟩ := realRotLinearCombExt hv
    exact Quad.ext hr hi
  · intro x
    obtain ⟨a, b, hx⟩ := x.property
    refine ⟨⟨a, b⟩, Subtype.ext ?_⟩
    rw [realRotLiftEval, hx]

/-- **§1c:** The universal-property lift agrees identically with `ComplexNecessity.realifyMat`
on `1 × 1` complex matrices. -/
theorem realRotLiftMatchesRealifyMat (z : Quad ℝ) (a b : Fin 2) :
    (realRotLift.toFun z).val a b =
      realifyMat (!![⟨z.re, z.im⟩] : Matrix (Fin 1) (Fin 1) ℂ) (0, a) (0, b) := by
  rw [realRotLiftEval]
  fin_cases a <;> fin_cases b <;> simp [realRotGen, realifyMat]

/-- **§1d:** Instantiating `ComplexAlgebra.noOrderedRingOnComplex`: neither `Quad ℝ` (`α = -1`)
nor its isomorphic image `RealRotSubalg` admits a compatible `OrderedRingData`. -/
theorem noCompatibleOrderOnRealRotSubalg :
    (¬ ∃ ordC : OrderedRingData (Quad ℝ),
        ordC.ring = quadCommRing realCommRingData (realCommRingData.neg realCommRingData.one)) ∧
    (¬ ∃ ordR : OrderedRingData RealRotSubalg, ordR.ring = realRotSubalgRing) := by
  have hNoQuad := noOrderedRingOnComplex realCommRingData
  refine ⟨hNoQuad, fun ⟨ordR, hRing⟩ => hNoQuad ?_⟩
  let qc := quadCommRing realCommRingData (realCommRingData.neg realCommRingData.one)
  have hInj : Function.Injective realRotLift.toFun := realRotLiftBijective.1
  refine ⟨{
    ring := qc
    oneNeZero := fun h10 => ordR.oneNeZero <| by
      have h := congrArg realRotLift.toFun h10
      rw [realRotLift.mapOne, realRotLift.mapZero] at h
      rw [hRing]
      exact h
    lt := fun z w => ordR.lt (realRotLift.toFun z) (realRotLift.toFun w)
    ltIrrefl := fun z => ordR.ltIrrefl (realRotLift.toFun z)
    ltTrans := fun h₁ h₂ => ordR.ltTrans h₁ h₂
    ltTrichotomy := fun z w =>
      match ordR.ltTrichotomy (realRotLift.toFun z) (realRotLift.toFun w) with
      | .inl h => .inl h
      | .inr (.inl h) => .inr (.inl (hInj h))
      | .inr (.inr h) => .inr (.inr h)
    addLtAddLeft := fun c {z w} h => by
      have hAdd := ordR.addLtAddLeft (realRotLift.toFun c) h
      rw [hRing, ← realRotLift.mapAdd, ← realRotLift.mapAdd] at hAdd
      exact hAdd
    mulPos := fun {z w} hz hw => by
      have hz' : ordR.lt ordR.ring.zero (realRotLift.toFun z) := by
        rw [hRing, ← realRotLift.mapZero]; exact hz
      have hw' : ordR.lt ordR.ring.zero (realRotLift.toFun w) := by
        rw [hRing, ← realRotLift.mapZero]; exact hw
      have hMul := ordR.mulPos hz' hw'
      rw [hRing, ← realRotLift.mapZero, ← realRotLift.mapMul] at hMul
      exact hMul
  }, rfl⟩

/-! ## §2. Two-Rebit Relative Chirality Tensor = Rank-0 Split-Complex Branch (`α = +1`) -/

/-- Local complex structure on the first rebit: `J_A = J ⊗ₖ I`. -/
def localChiralityA : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  realRotGen ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Local complex structure on the second rebit: `J_B = I ⊗ₖ J`. -/
def localChiralityB : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ realRotGen

theorem localChiralityASq :
    localChiralityA * localChiralityA = -(1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) := by
  unfold localChiralityA
  rw [← Matrix.mul_kronecker_mul, realRotGen_sq, Matrix.one_mul]
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp

theorem localChiralityBSq :
    localChiralityB * localChiralityB = -(1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) := by
  unfold localChiralityB
  rw [← Matrix.mul_kronecker_mul, realRotGen_sq, Matrix.one_mul]
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp

theorem localChiralityComm :
    localChiralityA * localChiralityB = localChiralityB * localChiralityA := by
  unfold localChiralityA localChiralityB
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp

theorem localChiralityProdEq :
    localChiralityA * localChiralityB = realSigmaYTensorSigmaY := by
  unfold localChiralityA localChiralityB realSigmaYTensorSigmaY
  rw [← Matrix.mul_kronecker_mul]
  simp

/-- **§2a:** Tensoring two commuting local complex structures (`J_A² = -1`, `J_B² = -1`)
produces a split involution (`(J_A * J_B)² = +1`), jumping from `α = -1` to `α = +1`. -/
theorem tensorOfTwoComplexStructuresIsSplitInvolution :
    localChiralityA * localChiralityA = -1 ∧
    localChiralityB * localChiralityB = -1 ∧
    localChiralityA * localChiralityB = localChiralityB * localChiralityA ∧
    localChiralityA * localChiralityB = realSigmaYTensorSigmaY ∧
    (localChiralityA * localChiralityB) * (localChiralityA * localChiralityB) = 1 :=
  ⟨localChiralityASq, localChiralityBSq, localChiralityComm, localChiralityProdEq,
    by rw [localChiralityProdEq, realSigmaYTensorSigmaY_sq]⟩

/-- The 2D real split-complex subalgebra `{ a • 1 + b • (J ⊗ₖ J) | a, b ∈ ℝ } ⊆ M₄(ℝ)`. -/
def realSplitSubmodule : Submodule ℝ (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) where
  carrier := { M | ∃ a b : ℝ,
    M = a • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) + b • realSigmaYTensorSigmaY }
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a + c, b + d, ?_⟩
    simp only [add_smul]; abel
  smul_mem' := by
    rintro r _ ⟨a, b, rfl⟩
    refine ⟨r * a, r * b, ?_⟩
    simp only [smul_add, smul_smul]

/-- Carrier type for the commutative 2D real split-complex subalgebra. -/
abbrev RealSplitSubalg := ↥realSplitSubmodule

private theorem realSplitLinearCombMul (a b c d : ℝ) :
    (a • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) + b • realSigmaYTensorSigmaY) *
    (c • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) + d • realSigmaYTensorSigmaY) =
    (a * c + b * d) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) +
    (a * d + b * c) • realSigmaYTensorSigmaY := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    realSigmaYTensorSigmaY_sq]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem realSplitLinearCombExt {a b c d : ℝ}
    (h : a • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) + b • realSigmaYTensorSigmaY =
         c • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) + d • realSigmaYTensorSigmaY) :
    a = c ∧ b = d := by
  have h00 := congrFun (congrFun h (0, 0)) (0, 0)
  have h01 := congrFun (congrFun h (0, 0)) (1, 1)
  simp [realSigmaYTensorSigmaY, realRotGen] at h00 h01
  exact ⟨h00, h01⟩

/-- Multiplication on `RealSplitSubalg`, closed via `realSigmaYTensorSigmaY_sq`. -/
def realSplitMul (x y : RealSplitSubalg) : RealSplitSubalg :=
  ⟨x.val * y.val, by
    obtain ⟨a, b, ha⟩ := x.property
    obtain ⟨c, d, hc⟩ := y.property
    rw [ha, hc, realSplitLinearCombMul]
    exact ⟨a * c + b * d, a * d + b * c, rfl⟩⟩

/-- Rank-0 `CommRingData` structure on the 2D real split-complex subalgebra `RealSplitSubalg`. -/
def realSplitSubalgRing : CommRingData RealSplitSubalg where
  zero := 0
  one := ⟨1, ⟨1, 0, by simp⟩⟩
  add := (· + ·)
  neg := (-·)
  mul := realSplitMul
  addAssoc := add_assoc
  addComm := add_comm
  zeroAdd := zero_add
  addLeftNeg := neg_add_cancel
  mulAssoc := fun x y z => Subtype.ext (Matrix.mul_assoc x.val y.val z.val)
  mulComm := fun x y => Subtype.ext <| by
    obtain ⟨a, b, ha⟩ := x.property
    obtain ⟨c, d, hc⟩ := y.property
    change x.val * y.val = y.val * x.val
    rw [ha, hc, realSplitLinearCombMul, realSplitLinearCombMul]
    congr 1 <;> congr 1 <;> ring
  oneMul := fun x => Subtype.ext (Matrix.one_mul x.val)
  leftDistrib := fun x y z => Subtype.ext (Matrix.mul_add x.val y.val z.val)

/-- The relative chirality operator `J ⊗ₖ J = realSigmaYTensorSigmaY` inside `RealSplitSubalg`. -/
def realSplitGenElem : RealSplitSubalg := ⟨realSigmaYTensorSigmaY, ⟨0, 1, by simp⟩⟩

theorem realSplitGenElemSq :
    realSplitSubalgRing.mul realSplitGenElem realSplitGenElem = realSplitSubalgRing.one :=
  Subtype.ext realSigmaYTensorSigmaY_sq

/-- Canonical scalar embedding `r ↦ r • 1` into `RealSplitSubalg`. -/
def realEmbedSplit : RingHom realCommRingData realSplitSubalgRing where
  toFun r := ⟨r • 1, ⟨r, 0, by simp⟩⟩
  mapZero := Subtype.ext (zero_smul ℝ _)
  mapOne := Subtype.ext (one_smul ℝ _)
  mapAdd a b := Subtype.ext (add_smul a b _)
  mapNeg a := Subtype.ext (neg_smul a _)
  mapMul a b := Subtype.ext <| by
    change (a * b) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) = (a • 1) * (b • 1)
    simp [smul_smul, mul_comm]

/-- **§2b:** Relative chirality `J ⊗ₖ J` realizes the Rank-0 split-complex universal property
`splitUniversalProperty` of `Quad ℝ` at `α = +1` inside `RealSplitSubalg`. -/
theorem relativeChiralityRealizesSplitUniversalProperty :
    ∃ lift : RingHom (quadCommRing realCommRingData realCommRingData.one) realSplitSubalgRing,
      (∀ r : ℝ, lift.toFun (quadEmbed realCommRingData r) = realEmbedSplit.toFun r) ∧
      lift.toFun (quadAxis realCommRingData) = realSplitGenElem ∧
      (∀ g : RingHom (quadCommRing realCommRingData realCommRingData.one) realSplitSubalgRing,
        (∀ r : ℝ, g.toFun (quadEmbed realCommRingData r) = realEmbedSplit.toFun r) →
        g.toFun (quadAxis realCommRingData) = realSplitGenElem →
        ∀ z : Quad ℝ, g.toFun z = lift.toFun z) :=
  splitUniversalProperty realCommRingData realSplitSubalgRing realEmbedSplit
    realSplitGenElem realSplitGenElemSq

/-- The canonical ring homomorphism from split-complex `Quad ℝ` (`α = +1`) to `RealSplitSubalg`
selected from `relativeChiralityRealizesSplitUniversalProperty`. -/
def realSplitLift :
    RingHom (quadCommRing realCommRingData realCommRingData.one) realSplitSubalgRing :=
  relativeChiralityRealizesSplitUniversalProperty.choose

private theorem realSplitLiftSpec :
    (∀ r : ℝ, realSplitLift.toFun (quadEmbed realCommRingData r) = realEmbedSplit.toFun r) ∧
    realSplitLift.toFun (quadAxis realCommRingData) = realSplitGenElem ∧
    (∀ g : RingHom (quadCommRing realCommRingData realCommRingData.one) realSplitSubalgRing,
      (∀ r : ℝ, g.toFun (quadEmbed realCommRingData r) = realEmbedSplit.toFun r) →
      g.toFun (quadAxis realCommRingData) = realSplitGenElem →
      ∀ z : Quad ℝ, g.toFun z = realSplitLift.toFun z) :=
  relativeChiralityRealizesSplitUniversalProperty.choose_spec

theorem realSplitLiftEval (z : Quad ℝ) :
    (realSplitLift.toFun z).val =
      z.re • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) + z.im • realSigmaYTensorSigmaY := by
  let explicitLift :
      RingHom (quadCommRing realCommRingData realCommRingData.one) realSplitSubalgRing :=
    { toFun := fun w => ⟨w.re • 1 + w.im • realSigmaYTensorSigmaY, ⟨w.re, w.im, rfl⟩⟩
      mapZero := Subtype.ext (by
        change (0 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) +
          (0 : ℝ) • realSigmaYTensorSigmaY = 0
        simp)
      mapOne := Subtype.ext (by
        change (1 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) +
          (0 : ℝ) • realSigmaYTensorSigmaY = 1
        simp)
      mapAdd := fun a b => Subtype.ext <| by
        change (a.re + b.re) • 1 + (a.im + b.im) • realSigmaYTensorSigmaY =
          (a.re • 1 + a.im • realSigmaYTensorSigmaY) + (b.re • 1 + b.im • realSigmaYTensorSigmaY)
        simp only [add_smul]; abel
      mapNeg := fun a => Subtype.ext <| by
        change (-a.re) • 1 + (-a.im) • realSigmaYTensorSigmaY =
          -(a.re • 1 + a.im • realSigmaYTensorSigmaY)
        simp only [neg_smul]; abel
      mapMul := fun a b => Subtype.ext <| by
        change (a.re * b.re + 1 * (a.im * b.im)) • 1 +
            (a.re * b.im + a.im * b.re) • realSigmaYTensorSigmaY =
          (a.re • 1 + a.im • realSigmaYTensorSigmaY) * (b.re • 1 + b.im • realSigmaYTensorSigmaY)
        rw [realSplitLinearCombMul, one_mul] }
  have hEq := realSplitLiftSpec.2.2 explicitLift
    (fun r => Subtype.ext (by simp [explicitLift, quadEmbed, realEmbedSplit, realCommRingData]))
    (Subtype.ext (by simp [explicitLift, quadAxis, realSplitGenElem, realCommRingData])) z
  exact (congrArg Subtype.val hEq).symm

/-- **§2c:** The universal-property lift `realSplitLift : Quad ℝ → RealSplitSubalg` is bijective. -/
theorem realSplitLiftBijective : Function.Bijective realSplitLift.toFun := by
  constructor
  · intro z w h
    have hv := congrArg Subtype.val h
    rw [realSplitLiftEval z, realSplitLiftEval w] at hv
    obtain ⟨hr, hi⟩ := realSplitLinearCombExt hv
    exact Quad.ext hr hi
  · intro x
    obtain ⟨a, b, hx⟩ := x.property
    refine ⟨⟨a, b⟩, Subtype.ext ?_⟩
    rw [realSplitLiftEval, hx]

/-! ## §3. Rank-0 Split Zero Divisors = Rank-1 Blind POVM & Chiral Sectors -/

/-- **§3a:** Under `realSplitLift`, the canonical Rank-0 split-complex null-cone zero-divisor
factors `(1, 1)` and `(1, -1)` (from `ComplexAlgebra.splitHasNullConeZeroDivisors`) scaled by `1/2`
map identically to `realBlindPOVMPlus` and `realBlindPOVMMinus`, yielding orthogonal idempotent
projectors summing to `1`. -/
theorem splitZeroDivisorsMapToRealBlindPOVM :
    let p : Quad ℝ := ⟨realCommRingData.one, realCommRingData.one⟩
    let m : Quad ℝ := ⟨realCommRingData.one, realCommRingData.neg realCommRingData.one⟩
    let pHalf := quadScale realCommRingData (1 / 2 : ℝ) p
    let mHalf := quadScale realCommRingData (1 / 2 : ℝ) m
    quadMul realCommRingData realCommRingData.one p m = quadZero realCommRingData ∧
    (realSplitLift.toFun pHalf).val = realBlindPOVMPlus ∧
    (realSplitLift.toFun mHalf).val = realBlindPOVMMinus ∧
    realBlindPOVMPlus * realBlindPOVMMinus = 0 ∧
    realBlindPOVMPlus * realBlindPOVMPlus = realBlindPOVMPlus ∧
    realBlindPOVMMinus * realBlindPOVMMinus = realBlindPOVMMinus ∧
    realBlindPOVMPlus + realBlindPOVMMinus = 1 := by
  have hNull := splitHasNullConeZeroDivisors realCommRingData realOrderedRingData.oneNeZero
  let p : Quad ℝ := ⟨realCommRingData.one, realCommRingData.one⟩
  let m : Quad ℝ := ⟨realCommRingData.one, realCommRingData.neg realCommRingData.one⟩
  let pHalf := quadScale realCommRingData (1 / 2 : ℝ) p
  let mHalf := quadScale realCommRingData (1 / 2 : ℝ) m
  have hpMap : (realSplitLift.toFun pHalf).val = realBlindPOVMPlus := by
    rw [realSplitLiftEval]
    change ((1 / 2 : ℝ) * 1) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) +
        ((1 / 2 : ℝ) * 1) • realSigmaYTensorSigmaY = (1 / 2 : ℝ) • (1 + realSigmaYTensorSigmaY)
    simp [smul_add]
  have hmMap : (realSplitLift.toFun mHalf).val = realBlindPOVMMinus := by
    rw [realSplitLiftEval]
    change ((1 / 2 : ℝ) * 1) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) +
        ((1 / 2 : ℝ) * (-1)) • realSigmaYTensorSigmaY = (1 / 2 : ℝ) • (1 - realSigmaYTensorSigmaY)
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hOrth : realBlindPOVMPlus * realBlindPOVMMinus = 0 := by
    have hPM : quadMul realCommRingData realCommRingData.one p m = quadZero realCommRingData :=
      hNull.2.2.1
    have hLift := congrArg (fun z => (realSplitLift.toFun z).val) hPM
    dsimp only at hLift
    change (realSplitLift.toFun ((quadCommRing realCommRingData realCommRingData.one).mul p m)).val =
      (realSplitLift.toFun (quadCommRing realCommRingData realCommRingData.one).zero).val at hLift
    rw [realSplitLift.mapMul, realSplitLift.mapZero] at hLift
    change (realSplitLift.toFun p).val * (realSplitLift.toFun m).val = 0 at hLift
    rw [← hpMap, ← hmMap, realSplitLiftEval pHalf, realSplitLiftEval mHalf]
    rw [realSplitLiftEval p, realSplitLiftEval m] at hLift
    have hpS : ((1 / 2 : ℝ) * 1) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) +
        ((1 / 2 : ℝ) * 1) • realSigmaYTensorSigmaY =
        (1 / 2 : ℝ) • ((1 : ℝ) • 1 + (1 : ℝ) • realSigmaYTensorSigmaY) := by
      simp [smul_add]
    have hmS : ((1 / 2 : ℝ) * 1) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) +
        ((1 / 2 : ℝ) * (-1)) • realSigmaYTensorSigmaY =
        (1 / 2 : ℝ) • ((1 : ℝ) • 1 + (-1 : ℝ) • realSigmaYTensorSigmaY) := by
      simp [smul_add]
    change (((1 / 2 : ℝ) * 1) • 1 + ((1 / 2 : ℝ) * 1) • realSigmaYTensorSigmaY) *
        (((1 / 2 : ℝ) * 1) • 1 + ((1 / 2 : ℝ) * (-1)) • realSigmaYTensorSigmaY) = 0
    rw [hpS, hmS, smul_mul_assoc, mul_smul_comm]
    have hLift' : ((1 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) +
          (1 : ℝ) • realSigmaYTensorSigmaY) *
        ((1 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) +
          (-1 : ℝ) • realSigmaYTensorSigmaY) = 0 := by
      simpa only [p, m, realCommRingData] using hLift
    rw [hLift', smul_zero, smul_zero]
  have hIdemP : realBlindPOVMPlus * realBlindPOVMPlus = realBlindPOVMPlus := by
    have hMul := congrArg (realBlindPOVMPlus * ·) realBlindPOVM_sum
    dsimp only at hMul
    rw [Matrix.mul_add, Matrix.mul_one, hOrth, add_zero] at hMul
    exact hMul
  have hIdemM : realBlindPOVMMinus * realBlindPOVMMinus = realBlindPOVMMinus := by
    have hMul := congrArg (· * realBlindPOVMMinus) realBlindPOVM_sum
    dsimp only at hMul
    rw [Matrix.add_mul, Matrix.one_mul, hOrth, zero_add] at hMul
    exact hMul
  exact ⟨hNull.2.2.1, hpMap, hmMap, hOrth, hIdemP, hIdemM, realBlindPOVM_sum⟩

/-- **§3b:** The locally product-blind real states `realBlindStatePlus` and `realBlindStateMinus`
are exactly the trace-normalized `+1` and `-1` eigen-sectors of `realSigmaYTensorSigmaY = J ⊗ₖ J`. -/
theorem blindStatesAreRelativeChiralitySectors :
    realBlindStatePlus = (1 / 2 : ℝ) • realBlindPOVMPlus ∧
    realBlindStateMinus = (1 / 2 : ℝ) • realBlindPOVMMinus ∧
    realSigmaYTensorSigmaY * realBlindStatePlus = realBlindStatePlus ∧
    realSigmaYTensorSigmaY * realBlindStateMinus = -realBlindStateMinus := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [realBlindStatePlus, realBlindPOVMPlus, Matrix.smul_apply, smul_eq_mul]
    ring
  · ext i j
    simp only [realBlindStateMinus, realBlindPOVMMinus, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [realBlindStatePlus, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
      realSigmaYTensorSigmaY_sq, add_comm]
  · simp only [realBlindStateMinus, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one,
      realSigmaYTensorSigmaY_sq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
    ring

/-! ## §4. Shared Global `i` Collapses Relative Chirality & Unified Synthesis -/

/-- **§4a:** Over `ℂ`, sharing a global imaginary unit `i` yields `(i I) ⊗ₖ (i I) = -I`,
collapsing the two-factor relative chirality into a trivial global sign. -/
theorem complexSharedICollapsesRelativeChirality :
    ((Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ
     (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))) =
    -(1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Complex.I_mul_I,
    Matrix.one_kronecker_one, neg_one_smul]

/-- **Flagship Unified Synthesis:** proof-term-linked synthesis from Rank-0 quadratic algebra
(`ComplexAlgebra`) through single-system real simulation (`ComplexNecessity`), the split-complex
relative-chirality jump (`α = -1 ⊗ -1 → +1`), null-cone orthogonal idempotents matching
`realBlindPOVMPlus`/`Minus`, global complex collapse, local tomography, and the Renou et al. (2021)
independent-source network separation (`RenouNetwork`). -/
theorem route2ToRoute3UnifiedSynthesis :
    -- (a) Rank-0 sign uniqueness over classical ℝ
    (¬ IsDomain (quadCommRing realOrderedRingData.ring realOrderedRingData.ring.zero) ∧
     ¬ IsDomain (quadCommRing realOrderedRingData.ring realOrderedRingData.ring.one) ∧
     IsDomain (quadCommRing realOrderedRingData.ring
       (realOrderedRingData.ring.neg realOrderedRingData.ring.one))) ∧
    -- (b) Single-system realization of complexUniversalProperty + exact real simulation of ℂ
    ((∃ lift : RingHom (quadCommRing realCommRingData (realCommRingData.neg realCommRingData.one))
          realRotSubalgRing,
        (∀ r : ℝ, lift.toFun (quadEmbed realCommRingData r) = realEmbedRot.toFun r) ∧
        lift.toFun (quadAxis realCommRingData) = realRotGenElem ∧
        (∀ g : RingHom (quadCommRing realCommRingData (realCommRingData.neg realCommRingData.one))
            realRotSubalgRing,
          (∀ r : ℝ, g.toFun (quadEmbed realCommRingData r) = realEmbedRot.toFun r) →
          g.toFun (quadAxis realCommRingData) = realRotGenElem →
          ∀ z : Quad ℝ, g.toFun z = lift.toFun z)) ∧
     (∀ (n : Type) [Fintype n] [DecidableEq n]
        (ρ : Dao.Analysis.Geometry.QuantumRelativeEntropy.DensityState n)
        (U E : Matrix n n ℂ),
        (realifyMat E * (realifyMat U * ((1 / 2 : ℝ) • realifyMat ρ.mat) * (realifyMat U)ᵀ)).trace =
          (E * (U * ρ.mat * Uᴴ)).trace.re)) ∧
    -- (c) Two-rebit split-complex jump, orthogonal zero-divisor projectors & product-blind separation
    (((localChiralityA * localChiralityB) * (localChiralityA * localChiralityB) = 1) ∧
     (∃ lift : RingHom (quadCommRing realCommRingData realCommRingData.one) realSplitSubalgRing,
        (∀ r : ℝ, lift.toFun (quadEmbed realCommRingData r) = realEmbedSplit.toFun r) ∧
        lift.toFun (quadAxis realCommRingData) = realSplitGenElem ∧
        (∀ g : RingHom (quadCommRing realCommRingData realCommRingData.one)
            realSplitSubalgRing,
          (∀ r : ℝ, g.toFun (quadEmbed realCommRingData r) = realEmbedSplit.toFun r) →
          g.toFun (quadAxis realCommRingData) = realSplitGenElem →
          ∀ z : Quad ℝ, g.toFun z = lift.toFun z)) ∧
     (realBlindPOVMPlus * realBlindPOVMMinus = 0 ∧
      realBlindPOVMPlus * realBlindPOVMPlus = realBlindPOVMPlus ∧
      realBlindPOVMMinus * realBlindPOVMMinus = realBlindPOVMMinus ∧
      realBlindPOVMPlus + realBlindPOVMMinus = 1) ∧
     (∀ A B : Matrix (Fin 2) (Fin 2) ℝ, Aᵀ = A → Bᵀ = B →
       ((A ⊗ₖ B) * realBlindStatePlus).trace = ((A ⊗ₖ B) * realBlindStateMinus).trace) ∧
     ((RealIsPosSemidef realBlindPOVMPlus ∧ RealIsPosSemidef realBlindPOVMMinus ∧
        realBlindPOVMPlus + realBlindPOVMMinus = 1) ∧
      (realQuantumBaseNormSpace (Fin 2 × Fin 2)).IsOrderUnitInterval realBlindEffectPlus ∧
      (realBlindEffectPlus realBlindStatePlusState.val = 1 ∧
        realBlindEffectPlus realBlindStateMinusState.val = 0) ∧
      (realQuantumBaseNormSpace (Fin 2 × Fin 2)).baseDist
        realBlindStatePlusState.val realBlindStateMinusState.val = 1)) ∧
    -- (d) Shared global i collapses relative chirality, complex local tomography & Renou separation
    (((Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ
       (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))) =
       -(1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ∧
     (∀ (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
        (X Y : HermMat (m × n)),
        (∀ (A : HermMat m) (B : HermMat n),
          ((A.val ⊗ₖ B.val) * X.val).trace.re = ((A.val ⊗ₖ B.val) * Y.val).trace.re) →
        X = Y) ∧
     (∀ (a u v c : Type) [Fintype a] [Fintype u] [Fintype v] [Fintype c]
        [DecidableEq a] [DecidableEq u] [DecidableEq v] [DecidableEq c]
        (m : RealNetworkModel a u v c),
        renouScore m < renouScore renouComplexWitness)) := by
  have hSplit := splitZeroDivisorsMapToRealBlindPOVM
  refine ⟨complexUniqueDomainAmongThreeSigns realOrderedRingData,
    ⟨realRotGenRealizesComplexUniversalProperty,
      fun _ _ _ ρ U E => singleSystemRealReproducesComplex ρ U E⟩,
    ⟨tensorOfTwoComplexStructuresIsSplitInvolution.2.2.2.2,
      relativeChiralityRealizesSplitUniversalProperty,
      ⟨hSplit.2.2.2.1, hSplit.2.2.2.2.1, hSplit.2.2.2.2.2.1, hSplit.2.2.2.2.2.2⟩,
      realBlindStatesProductBlind,
      realBlindStatesPovmAndBaseDistOne⟩,
    ⟨complexSharedICollapsesRelativeChirality,
      fun _ _ _ _ _ _ X Y h => complexLocalTomographyHolds X Y h,
      fun _ _ _ _ _ _ _ _ _ _ _ _ m => renouComplexStrictlyBeatsEveryRealNetwork m⟩⟩

end

end Dao.Analysis.Geometry.ComplexGenesisBridge
