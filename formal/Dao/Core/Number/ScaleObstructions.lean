import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Dissipation.OrderedScale
import Dao.Core.Dissipation.QuasiMetric
import Dao.Core.Structure.OrderAndCycles
import Dao.Core.Dissipation.ReservePool
import Dao.Core.Structure.GroupFactorization
import Dao.Core.Structure.ZiOperator
import Dao.Core.Kernel.Boundaries

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Obstructions to Number, Scale, Groupification and Commensurability

**Main theorem.** `grothEmbedInjectiveIffEqCancel`: the canonical embedding `v ↦ (v, zero)` into the Grothendieck relation `grothEq` is injective if and only if the scale satisfies right equality cancellation `RightEqCancellative`.

**Main theorem.** `threeComparisonsRefuteAdditiveScale`: three pairwise comparisons suffice to refute any commutative, associative, pairwise-additive irreflexive comparison relation without assuming cancellation, subtraction, asymmetry, or totality.

Constructive (`Init`-only) formalization of where numeric aggregation, ordered scales,
Grothendieck groupification, and commensurable exchange rates collapse or erase essential
distinctions. Reuses `Dao.Core.Kernel.Arithmetic`, `Dao.Core.Kernel.Observation`, `Dao.Core.Dissipation.OrderedScale`,
`Dao.Core.Dissipation.QuasiMetric`, `Dao.Core.Structure.OrderAndCycles`,
`Dao.Core.Dissipation.ReservePool`, `Dao.Core.Structure.GroupFactorization`,
`Dao.Core.Structure.ZiOperator`, and
`Dao.Core.Kernel.Boundaries` directly (no `Quot`, no `funext`, no `.injEq`, no `omega`, no `simp`).

## Honest Scope & Boundaries

- **Proved here:**
  1. **Local orbit non-repetition & finite dichotomy (§1):** Without `Interchange` or
     associativity, any non-zero element `v` of an antisymmetric, nonnegative `OrderedScale` whose
     right translation `x ↦ M.add x v` is injective generates a strictly non-repeating orbit
     `iterMap (fun x => M.add x v) n M.zero`. Over any list-exhaustive finite carrier (without
     `DecidableEq`), equality-cancellation + antisymmetry + nonnegativity collapses the entire
     scale to `{zero}`. Three witnesses reusing `GroupFactorization.lv3SatScale` and
     `GroupFactorization.boolXorGroup` show each hypothesis is strictly required (separately from
     `GroupFactorization.scaleAddNotDeterminedByOrderWitness`, which shows order does not determine
     addition).
  2. **Grothendieck stabilization & universal group hom loss (§2):** Without forming a `Quot`
     type, the stabilization relation `grothEq` is an equivalence under `Interchange`; the canonical
     embedding `v ↦ (v, zero)` is injective iff `RightEqCancellative` (explicitly distinguished
     from order-cancellation `OrderedScale.RightCancellative`); idempotents and scales with an
     absorbing element collapse to `zero` in `grothEq` and are sent to `G.one` by every additive
     hom into any (not necessarily commutative) `GroupFactorization.GroupStruct`.
  3. **Three examples of information loss (§3):** All routed through
     `Observation.agreeRefutesClosedCert`: (a) non-cancellative algebraic groupification loss
     (`lv3SatScale`), (b) history-to-net-balance loss (`1 → 0 → 1` vs `1 → 2 → 1`, explicitly
     contrasted with the injectivity of `Int.ofNat`), and (c) shared-source sum loss (two
     2-component configurations with opposite survival under single-source outage).
  4. **Commensurability calibration, cancellation-free refutation & price/wallet gaps (§4):**
     `calibratedTradeLinearIff` restores all preconditions of the archived `Trade.lean`
     (`total`, `trans`, `background`, `second`, `0 < p`, and exact tie) — note that `R` is a
     total *preorder* (not necessarily antisymmetric) and `Nat × Nat` presupposes repeatable
     counting units. `threeComparisonsRefuteAdditiveScale` strengthens Trade.conflict by dropping
     cancellation, subtraction, asymmetry, and totality (requiring only commutativity,
     associativity, pairwise additivity, and irreflexivity). `pseudoCommensurabilityDeletionIndistinguishable`
     exposes how deleting a single request category from a visible price table hides a `420`
     cross-difference and destroys unified pricing. `integerWalletOrderVsExactPriceGap` exhibits a
     1-unit cross-difference admitting no exact unified price decomposition while still admitting a
     safe total preorder on integer-unit wallets (whereas doubling to half-units breaks every total
     safe order).
  5. **Ordinal comparisons (§5):** A sum of two scores is bounded by another on every
     compatible numbering exactly when the terms can be matched. No common unit is inferred.
- **Assumed, not proved:** That any empirical resource ledger, pricing report, or preference
  system satisfies `CalibratedPreorder`, `ExactCalibration`, exact additivity, or honest listing
  of all request categories.
- **Relation to existing theorems:** Order-cancellation (`OrderedScale.RightCancellative`) is kept
  distinct from equality-cancellation (`RightEqCancellative`). The brief bridge at the end of §4
  connects directly to `OrderAndCycles.totalSafeIffNested`,
  `ZiOperator.ziArchimedeanUniformStepExhausts`, and `ZiOperator.zenoDyadicDrawInfiniteRunWitness`.
-/

namespace Dao.Core.Number.ScaleObstructions

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Observation
open Dao.Core.Dissipation.OrderedScale
open Dao.Core.Dissipation.QuasiMetric
open Dao.Core.Structure.OrderAndCycles
open Dao.Core.Dissipation.ReservePool
open Dao.Core.Structure.GroupFactorization
open Dao.Core.Structure.ZiOperator

universe u v

/-! ## 1. Local Non-Repeating Orbit & Finite `OrderedScale` Dichotomy -/

/-- Equality-cancellation on the right: `a + c = b + c → a = b`.
Distinct from order-cancellation `Dao.Core.Dissipation.OrderedScale.RightCancellative` (`a + c ≤ b + c → a ≤ b`). -/
def RightEqCancellative {V : Type u} (M : OrderedScale V) : Prop :=
  ∀ a b c : V, M.add a c = M.add b c → a = b

/-- Antisymmetry of an `OrderedScale`'s preorder (`a ≤ b ∧ b ≤ a → a = b`). -/
def OrderAntisymm {V : Type u} (M : OrderedScale V) : Prop :=
  ∀ a b : V, M.le a b → M.le b a → a = b

/-- Order-cancellation (`OrderedScale.RightCancellative`) plus antisymmetry implies
equality-cancellation (`RightEqCancellative`). -/
theorem rightEqCancelOfOrderCancel {V : Type u} (M : OrderedScale V)
    (hCancel : RightCancellative M) (hAnti : OrderAntisymm M) :
    RightEqCancellative M :=
  fun a b _ hEq =>
    hAnti a b (hCancel (M.leOfEq hEq)) (hCancel (M.leOfEq hEq.symm))

/-- The right-translation orbit `0, 0+v, (0+v)+v, ...` defined via `QuasiMetric.iterMap`. -/
def rightOrbit {V : Type u} (M : OrderedScale V) (v : V) (n : Nat) : V :=
  iterMap (fun x => M.add x v) n M.zero

theorem rightOrbitZero {V : Type u} (M : OrderedScale V) (v : V) :
    rightOrbit M v 0 = M.zero :=
  rfl

theorem rightOrbitSucc {V : Type u} (M : OrderedScale V) (v : V) (n : Nat) :
    rightOrbit M v (n + 1) = M.add (rightOrbit M v n) v :=
  iterMapSuccApply (fun x => M.add x v) n M.zero

theorem rightOrbitOne {V : Type u} (M : OrderedScale V) (v : V) :
    rightOrbit M v 1 = v :=
  (rightOrbitSucc M v 0).trans (M.zeroAdd v)

private theorem rightOrbitStepLe {V : Type u} (M : OrderedScale V)
    (hNonneg : ∀ x : V, M.le M.zero x) (v : V) (n : Nat) :
    M.le (rightOrbit M v n) (rightOrbit M v (n + 1)) :=
  M.leTrans (M.leOfEq (M.addZero (rightOrbit M v n)).symm)
    (M.leTrans (M.addLeAdd (M.leRefl (rightOrbit M v n)) (hNonneg v))
      (M.leOfEq (rightOrbitSucc M v n).symm))

private theorem rightOrbitMono {V : Type u} (M : OrderedScale V)
    (hNonneg : ∀ x : V, M.le M.zero x) (v : V) :
    ∀ {i j : Nat}, i ≤ j → M.le (rightOrbit M v i) (rightOrbit M v j)
  | _, _, .refl => M.leRefl _
  | _, _, .step hLe => M.leTrans (rightOrbitMono M hNonneg v hLe) (rightOrbitStepLe M hNonneg v _)

/-- Constructive core of the orbit obstruction: if `rightOrbit M v i = rightOrbit M v j` for some
`i < j` and right-translation by `v` is injective, then `v = M.zero` directly (zero `DecidableEq`,
zero double-negation elimination, zero `Interchange`, zero associativity). -/
private theorem orbitEqImpliesZero {V : Type u} (M : OrderedScale V)
    (hAnti : OrderAntisymm M) (hNonneg : ∀ x : V, M.le M.zero x)
    {v : V} (hRightInj : ∀ x y : V, M.add x v = M.add y v → x = y) :
    ∀ {i j : Nat}, i < j → rightOrbit M v i = rightOrbit M v j → v = M.zero
  | 0, k + 1, _, hEq =>
    have hLeZero : M.le v M.zero :=
      M.leTrans (M.leOfEq (rightOrbitOne M v).symm)
        (M.leTrans (rightOrbitMono M hNonneg v (Nat.succ_le_succ (Nat.zero_le k)))
          (M.leOfEq hEq.symm))
    hAnti v M.zero hLeZero (hNonneg v)
  | i + 1, k + 1, hLt, hEq =>
    have hStepEq : M.add (rightOrbit M v i) v = M.add (rightOrbit M v k) v :=
      (rightOrbitSucc M v i).symm.trans (hEq.trans (rightOrbitSucc M v k))
    orbitEqImpliesZero M hAnti hNonneg hRightInj
      (Nat.lt_of_succ_lt_succ hLt) (hRightInj _ _ hStepEq)

/-- **Local Non-Repeating Orbit Theorem (P2 obstruction, `0` axioms):**
For ANY `OrderedScale V` (NO `Interchange`, NO associativity required) with `OrderAntisymm` and
`∀ x, M.le M.zero x`, any non-zero `v` whose right-translation `x ↦ M.add x v` is injective
generates a strictly non-repeating orbit. -/
@[pillar P2 obstruction]
theorem nonZeroNonnegCancelOrbitNoRepeat {V : Type u} (M : OrderedScale V)
    (hAnti : OrderAntisymm M) (hNonneg : ∀ x : V, M.le M.zero x)
    {v : V} (hNe : v ≠ M.zero) (hRightInj : ∀ x y : V, M.add x v = M.add y v → x = y) :
    ∀ i j : Nat, i < j → rightOrbit M v i ≠ rightOrbit M v j :=
  fun _ _ hLt hEq => hNe (orbitEqImpliesZero M hAnti hNonneg hRightInj hLt hEq)

/-- **Finite Cancellative Ordered-Scale Collapse (P2 obstruction, `0` axioms, zero `DecidableEq`):**
If `V` is covered by a finite list `all`, then any antisymmetric, right-equality-cancellative,
nonnegative `OrderedScale V` collapses to the trivial one-point scale `∀ v, v = M.zero`. -/
@[pillar P2 obstruction]
theorem finiteCancellativeOrderedScaleTrivial {V : Type u} (M : OrderedScale V)
    (all : List V) (hMem : ∀ x : V, x ∈ all)
    (hAnti : OrderAntisymm M) (hCancel : RightEqCancellative M)
    (hNonneg : ∀ v : V, M.le M.zero v) :
    ∀ v : V, v = M.zero :=
  fun v =>
    match revisitsWithin all (rightOrbit M v) (fun n _ => hMem (rightOrbit M v n)) with
    | ⟨_, _, hLt, _, hEq⟩ =>
      orbitEqImpliesZero M hAnti hNonneg (fun x y h => hCancel x y v h) hLt hEq

/-! ### Three Prerequisite-Sharpness Witnesses (Reusing `GroupFactorization` Carriers)

Note: Separately from these three sharpness witnesses,
`GroupFactorization.scaleAddNotDeterminedByOrderWitness` shows that order (`不逾`) does not
determine addition (`益`). -/

/-- Exhaustive list of `Lv3`. -/
def lv3All : List Lv3 := [.z, .o, .t]

theorem lv3AllMem (x : Lv3) : x ∈ lv3All := by
  cases x
  · exact .head _
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.head _))

/-- Exhaustive list of `Bool`. -/
def boolAll : List Bool := [false, true]

theorem boolAllMem (b : Bool) : b ∈ boolAll := by
  cases b
  · exact .head _
  · exact .tail _ (.head _)

private theorem lv3LeAntisymm : OrderAntisymm lv3SatScale := by
  intro a b h1 h2
  cases a <;> cases b <;>
    first | rfl | exact Bool.noConfusion h1 | exact Bool.noConfusion h2

private theorem lv3ZeroLe (v : Lv3) : lv3SatScale.le lv3SatScale.zero v := by
  cases v <;> rfl

/-- **Sharpness Witness 1 (Drop `RightEqCancellative`):**
`GroupFactorization.lv3SatScale` is finite, non-trivial, antisymmetric, and nonnegative, yet fails
`RightEqCancellative`. -/
theorem dropCancelWitnessLv3Sat :
    (∀ x : Lv3, x ∈ lv3All) ∧
    (Lv3.o ≠ lv3SatScale.zero) ∧
    OrderAntisymm lv3SatScale ∧
    (∀ v : Lv3, lv3SatScale.le lv3SatScale.zero v) ∧
    ¬ RightEqCancellative lv3SatScale :=
  ⟨lv3AllMem,
   fun h => Lv3.noConfusion h,
   lv3LeAntisymm,
   lv3ZeroLe,
   fun hC => Lv3.noConfusion (hC .o .z .t rfl)⟩

/-- `Bool` with `GroupFactorization.boolXorGroup` addition and discrete order `Eq`. -/
def boolXorEqScale : OrderedScale Bool where
  zero := boolXorGroup.one
  add := boolXorGroup.mul
  le := Eq
  leRefl _ := rfl
  leTrans h1 h2 := h1.trans h2
  zeroAdd := boolXorGroup.oneMul
  addZero := boolXorGroup.mulOne
  addLeAdd h1 h2 :=
    (congrArg (fun x => boolXorGroup.mul x _) h1).trans
      (congrArg (boolXorGroup.mul _) h2)

/-- Right cancellation helper for any `GroupStruct` (not necessarily commutative). -/
private theorem groupMulRightCancel {G : Type u} (grp : GroupStruct G) {a b c : G}
    (h : grp.mul a c = grp.mul b c) : a = b :=
  calc a = grp.mul a grp.one := (grp.mulOne a).symm
    _ = grp.mul a (grp.mul c (grp.inv c)) := congrArg (grp.mul a) (grp.mulInv c).symm
    _ = grp.mul (grp.mul a c) (grp.inv c) := (grp.mulAssoc a c (grp.inv c)).symm
    _ = grp.mul (grp.mul b c) (grp.inv c) := congrArg (fun k => grp.mul k (grp.inv c)) h
    _ = grp.mul b (grp.mul c (grp.inv c)) := grp.mulAssoc b c (grp.inv c)
    _ = grp.mul b grp.one := congrArg (grp.mul b) (grp.mulInv c)
    _ = b := grp.mulOne b

/-- **Sharpness Witness 2 (Drop `∀ v, M.le M.zero v`):**
`boolXorEqScale` (reusing `GroupFactorization.boolXorGroup` with `le := Eq`) is finite,
non-trivial, antisymmetric, and right-equality-cancellative, yet fails nonnegativity. -/
theorem dropNonnegWitnessBoolXorEq :
    (∀ b : Bool, b ∈ boolAll) ∧
    (true ≠ boolXorEqScale.zero) ∧
    OrderAntisymm boolXorEqScale ∧
    RightEqCancellative boolXorEqScale ∧
    ¬ (∀ v : Bool, boolXorEqScale.le boolXorEqScale.zero v) :=
  ⟨boolAllMem,
   fun h => Bool.noConfusion h,
   fun _ _ h _ => h,
   fun _ _ _ h => groupMulRightCancel boolXorGroup h,
   fun h => Bool.noConfusion (h true : false = true)⟩

/-- `Bool` with `GroupFactorization.boolXorGroup` addition and indiscrete preorder `fun _ _ => True`. -/
def boolXorTopScale : OrderedScale Bool where
  zero := boolXorGroup.one
  add := boolXorGroup.mul
  le _ _ := True
  leRefl _ := trivial
  leTrans _ _ := trivial
  zeroAdd := boolXorGroup.oneMul
  addZero := boolXorGroup.mulOne
  addLeAdd _ _ := trivial

/-- **Sharpness Witness 3 (Drop `OrderAntisymm`):**
`boolXorTopScale` (reusing `GroupFactorization.boolXorGroup` with `le := fun _ _ => True`) is
finite, non-trivial, nonnegative, and right-equality-cancellative, yet fails antisymmetry. -/
theorem dropAntisymmWitnessBoolXorTop :
    (∀ b : Bool, b ∈ boolAll) ∧
    (true ≠ boolXorTopScale.zero) ∧
    (∀ v : Bool, boolXorTopScale.le boolXorTopScale.zero v) ∧
    RightEqCancellative boolXorTopScale ∧
    ¬ OrderAntisymm boolXorTopScale :=
  ⟨boolAllMem,
   fun h => Bool.noConfusion h,
   fun _ => trivial,
   fun _ _ _ h => groupMulRightCancel boolXorGroup h,
   fun h => Bool.noConfusion (h false true trivial trivial)⟩

/-! ## 2. Grothendieck Stabilization & Universal Groupification Loss Laws (Zero `Quot`) -/

/-- Grothendieck stabilization equivalence relation on formal pairs `(p, n) ∈ V × V` without
forming any quotient type (zero `Quot.sound`). -/
def grothEq {V : Type u} (M : OrderedScale V) (p₁ n₁ p₂ n₂ : V) : Prop :=
  ∃ k : V, M.add (M.add p₁ n₂) k = M.add (M.add p₂ n₁) k

/-- Canonical embedding `v ↦ (v, 0)` into formal difference pairs. -/
def grothEmbed {V : Type u} (M : OrderedScale V) (v : V) : V × V :=
  (v, M.zero)

theorem grothEqRefl {V : Type u} (M : OrderedScale V) (p n : V) :
    grothEq M p n p n :=
  ⟨M.zero, rfl⟩

theorem grothEqSymm {V : Type u} (M : OrderedScale V) {p₁ n₁ p₂ n₂ : V}
    (h : grothEq M p₁ n₁ p₂ n₂) : grothEq M p₂ n₂ p₁ n₁ :=
  match h with
  | ⟨k, hk⟩ => ⟨k, hk.symm⟩

private theorem grothTransLhs {V : Type u} (M : OrderedScale V) (hI : Interchange M)
    (p₁ _n₁ p₂ n₂ _p₃ n₃ k₁ k₂ : V) :
    M.add (M.add p₁ n₃) (M.add (M.add n₂ p₂) (M.add k₁ k₂)) =
    M.add (M.add (M.add p₁ n₂) k₁) (M.add (M.add p₂ n₃) k₂) :=
  let hAssoc := M.addAssocOfInterchange hI
  let hComm := M.addCommOfInterchange hI
  let hLeft := M.addLeftCommOfInterchange hI
  calc M.add (M.add p₁ n₃) (M.add (M.add n₂ p₂) (M.add k₁ k₂))
      = M.add (M.add p₁ (M.add n₂ p₂)) (M.add n₃ (M.add k₁ k₂)) := hI p₁ n₃ (M.add n₂ p₂) (M.add k₁ k₂)
    _ = M.add (M.add (M.add p₁ n₂) p₂) (M.add n₃ (M.add k₁ k₂)) :=
          congrArg (fun t => M.add t (M.add n₃ (M.add k₁ k₂))) (hAssoc p₁ n₂ p₂).symm
    _ = M.add (M.add (M.add p₁ n₂) p₂) (M.add (M.add n₃ k₁) k₂) :=
          congrArg (M.add (M.add (M.add p₁ n₂) p₂)) (hAssoc n₃ k₁ k₂).symm
    _ = M.add (M.add (M.add p₁ n₂) (M.add n₃ k₁)) (M.add p₂ k₂) :=
          hI (M.add p₁ n₂) p₂ (M.add n₃ k₁) k₂
    _ = M.add (M.add (M.add p₁ n₂) (M.add k₁ n₃)) (M.add p₂ k₂) :=
          congrArg (fun t => M.add (M.add (M.add p₁ n₂) t) (M.add p₂ k₂)) (hComm n₃ k₁)
    _ = M.add (M.add (M.add (M.add p₁ n₂) k₁) n₃) (M.add p₂ k₂) :=
          congrArg (fun t => M.add t (M.add p₂ k₂)) (hAssoc (M.add p₁ n₂) k₁ n₃).symm
    _ = M.add (M.add (M.add p₁ n₂) k₁) (M.add n₃ (M.add p₂ k₂)) :=
          hAssoc (M.add (M.add p₁ n₂) k₁) n₃ (M.add p₂ k₂)
    _ = M.add (M.add (M.add p₁ n₂) k₁) (M.add p₂ (M.add n₃ k₂)) :=
          congrArg (M.add (M.add (M.add p₁ n₂) k₁)) (hLeft n₃ p₂ k₂)
    _ = M.add (M.add (M.add p₁ n₂) k₁) (M.add (M.add p₂ n₃) k₂) :=
          congrArg (M.add (M.add (M.add p₁ n₂) k₁)) (hAssoc p₂ n₃ k₂).symm

private theorem grothTransRhs {V : Type u} (M : OrderedScale V) (hI : Interchange M)
    (_p₁ n₁ p₂ n₂ p₃ _n₃ k₁ k₂ : V) :
    M.add (M.add (M.add p₂ n₁) k₁) (M.add (M.add p₃ n₂) k₂) =
    M.add (M.add p₃ n₁) (M.add (M.add n₂ p₂) (M.add k₁ k₂)) :=
  let hAssoc := M.addAssocOfInterchange hI
  let hComm := M.addCommOfInterchange hI
  calc M.add (M.add (M.add p₂ n₁) k₁) (M.add (M.add p₃ n₂) k₂)
      = M.add (M.add (M.add p₂ n₁) (M.add p₃ n₂)) (M.add k₁ k₂) :=
          hI (M.add p₂ n₁) k₁ (M.add p₃ n₂) k₂
    _ = M.add (M.add (M.add p₂ p₃) (M.add n₁ n₂)) (M.add k₁ k₂) :=
          congrArg (fun t => M.add t (M.add k₁ k₂)) (hI p₂ n₁ p₃ n₂)
    _ = M.add (M.add (M.add p₃ p₂) (M.add n₁ n₂)) (M.add k₁ k₂) :=
          congrArg (fun t => M.add (M.add t (M.add n₁ n₂)) (M.add k₁ k₂)) (hComm p₂ p₃)
    _ = M.add (M.add (M.add p₃ n₁) (M.add p₂ n₂)) (M.add k₁ k₂) :=
          congrArg (fun t => M.add t (M.add k₁ k₂)) (hI p₃ p₂ n₁ n₂)
    _ = M.add (M.add (M.add p₃ n₁) (M.add n₂ p₂)) (M.add k₁ k₂) :=
          congrArg (fun t => M.add (M.add (M.add p₃ n₁) t) (M.add k₁ k₂)) (hComm p₂ n₂)
    _ = M.add (M.add p₃ n₁) (M.add (M.add n₂ p₂) (M.add k₁ k₂)) :=
          hAssoc (M.add p₃ n₁) (M.add n₂ p₂) (M.add k₁ k₂)

theorem grothEqTrans {V : Type u} (M : OrderedScale V) (hI : Interchange M)
    {p₁ n₁ p₂ n₂ p₃ n₃ : V}
    (h1 : grothEq M p₁ n₁ p₂ n₂) (h2 : grothEq M p₂ n₂ p₃ n₃) :
    grothEq M p₁ n₁ p₃ n₃ :=
  match h1, h2 with
  | ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩ =>
    ⟨M.add (M.add n₂ p₂) (M.add k₁ k₂),
     (grothTransLhs M hI p₁ n₁ p₂ n₂ p₃ n₃ k₁ k₂).trans
       ((congrArg (fun t => M.add t (M.add (M.add p₂ n₃) k₂)) hk₁).trans
         ((congrArg (M.add (M.add (M.add p₂ n₁) k₁)) hk₂).trans
           (grothTransRhs M hI p₁ n₁ p₂ n₂ p₃ n₃ k₁ k₂)))⟩

theorem grothEmbedEqIff {V : Type u} (M : OrderedScale V) (a b : V) :
    grothEq M a M.zero b M.zero ↔ ∃ k : V, M.add a k = M.add b k :=
  ⟨fun ⟨k, hk⟩ =>
     ⟨k, (congrArg (fun t => M.add t k) (M.addZero a).symm).trans
       (hk.trans (congrArg (fun t => M.add t k) (M.addZero b)))⟩,
   fun ⟨k, hk⟩ =>
     ⟨k, (congrArg (fun t => M.add t k) (M.addZero a)).trans
       (hk.trans (congrArg (fun t => M.add t k) (M.addZero b).symm))⟩⟩

/-- **Exact Characterization of Grothendieck Embedding Injectivity (`0` axioms):**
`grothEmbed` is injective up to `grothEq` iff `M` satisfies equality-cancellation
(`RightEqCancellative`). -/
theorem grothEmbedInjectiveIffEqCancel {V : Type u} (M : OrderedScale V) :
    (∀ a b : V, grothEq M a M.zero b M.zero → a = b) ↔ RightEqCancellative M :=
  ⟨fun hInj a b c hEq => hInj a b ((grothEmbedEqIff M a b).mpr ⟨c, hEq⟩),
   fun hCancel a b hG =>
     match (grothEmbedEqIff M a b).mp hG with
     | ⟨k, hk⟩ => hCancel a b k hk⟩

/-- Every idempotent element (`a + a = a`) collapses to `zero` under Grothendieck stabilization. -/
theorem idempotentCollapsesToZeroInGroth {V : Type u} (M : OrderedScale V) {a : V}
    (hIdem : M.add a a = a) : grothEq M a M.zero M.zero M.zero :=
  ⟨a,
   calc M.add (M.add a M.zero) a = M.add a a := congrArg (fun t => M.add t a) (M.addZero a)
     _ = a := hIdem
     _ = M.add M.zero a := (M.zeroAdd a).symm
     _ = M.add (M.add M.zero M.zero) a := congrArg (fun t => M.add t a) (M.zeroAdd M.zero).symm⟩

/-- Every element of a scale with a right-absorbing element collapses to `zero` under Grothendieck
stabilization. -/
theorem absorbingCollapsesAllGroth {V : Type u} (M : OrderedScale V)
    (hAbs : ∃ top : V, ∀ x : V, M.add x top = top) (a : V) :
    grothEq M a M.zero M.zero M.zero :=
  match hAbs with
  | ⟨top, hTop⟩ => ⟨top, (hTop (M.add a M.zero)).trans (hTop (M.add M.zero M.zero)).symm⟩

/-- **Universal Group-Hom Obstruction (`0` axioms, NO commutativity assumed on `G`):**
Any additive map `h : V → H` from an `OrderedScale V` into any `GroupFactorization.GroupStruct H`
identifies every pair equated by adding a common term `k`. -/
@[pillar P1 obstruction]
theorem groupHomCollapsesGrothEq {V : Type u} {H : Type v}
    (M : OrderedScale V) (G : GroupStruct H) (h : V → H)
    (_hZero : h M.zero = G.one)
    (hAdd : ∀ x y : V, h (M.add x y) = G.mul (h x) (h y))
    {a b k : V} (hEq : M.add a k = M.add b k) : h a = h b :=
  groupMulRightCancel G ((hAdd a k).symm.trans ((congrArg h hEq).trans (hAdd b k)))

/-- For any (not necessarily commutative) `GroupStruct` target, an additive hom sends every
`grothEq`-related pair to equal group cross-products `h p₁ * h n₂ = h p₂ * h n₁`. -/
theorem groupHomCollapsesGrothPair {V : Type u} {H : Type v}
    (M : OrderedScale V) (G : GroupStruct H) (h : V → H)
    (hZero : h M.zero = G.one)
    (hAdd : ∀ x y : V, h (M.add x y) = G.mul (h x) (h y))
    {p₁ n₁ p₂ n₂ : V} (hG : grothEq M p₁ n₁ p₂ n₂) :
    G.mul (h p₁) (h n₂) = G.mul (h p₂) (h n₁) :=
  match hG with
  | ⟨_, hk⟩ =>
    (hAdd p₁ n₂).symm.trans
      ((groupHomCollapsesGrothEq M G h hZero hAdd hk).trans (hAdd p₂ n₁))

/-- Any additive hom into any `GroupStruct` sends every idempotent element to `G.one`. -/
theorem groupHomSendsIdempotentToOne {V : Type u} {H : Type v}
    (M : OrderedScale V) (G : GroupStruct H) (h : V → H)
    (hZero : h M.zero = G.one)
    (hAdd : ∀ x y : V, h (M.add x y) = G.mul (h x) (h y))
    {a : V} (hIdem : M.add a a = a) : h a = G.one :=
  (groupHomCollapsesGrothEq M G h hZero hAdd
    (hIdem.trans (M.zeroAdd a).symm)).trans hZero

/-- Any additive hom into any `GroupStruct` collapses every element of a scale with a
right-absorbing element to `G.one`. -/
theorem groupHomCollapsesAbsorbingToOne {V : Type u} {H : Type v}
    (M : OrderedScale V) (G : GroupStruct H) (h : V → H)
    (hZero : h M.zero = G.one)
    (hAdd : ∀ x y : V, h (M.add x y) = G.mul (h x) (h y))
    (hAbs : ∃ top : V, ∀ x : V, M.add x top = top) (a : V) : h a = G.one :=
  match hAbs with
  | ⟨_, hTop⟩ =>
    (groupHomCollapsesGrothEq M G h hZero hAdd
      ((hTop a).trans (hTop M.zero).symm)).trans hZero

/-- **Corollary on `GroupFactorization.lv3MaxScale`:** every element is idempotent, so every
group hom collapses all of `Lv3` to `G.one`. -/
theorem lv3MaxScaleGroupHomTrivial {H : Type v} (G : GroupStruct H) (h : Lv3 → H)
    (hZero : h lv3MaxScale.zero = G.one)
    (hAdd : ∀ x y : Lv3, h (lv3MaxScale.add x y) = G.mul (h x) (h y)) :
    ∀ a : Lv3, h a = G.one := by
  intro a
  cases a
  · exact groupHomSendsIdempotentToOne lv3MaxScale G h hZero hAdd rfl
  · exact groupHomSendsIdempotentToOne lv3MaxScale G h hZero hAdd rfl
  · exact groupHomSendsIdempotentToOne lv3MaxScale G h hZero hAdd rfl

/-- **Corollary on `GroupFactorization.lv3SatScale`:** `.t` is absorbing, so every group hom
collapses all of `Lv3` to `G.one`. -/
theorem lv3SatScaleGroupHomTrivial {H : Type v} (G : GroupStruct H) (h : Lv3 → H)
    (hZero : h lv3SatScale.zero = G.one)
    (hAdd : ∀ x y : Lv3, h (lv3SatScale.add x y) = G.mul (h x) (h y)) :
    ∀ a : Lv3, h a = G.one :=
  groupHomCollapsesAbsorbingToOne lv3SatScale G h hZero hAdd
    ⟨.t, fun x => by cases x <;> rfl⟩

/-! ## 3. Three Examples of Information Loss -/

/-- **Loss Mechanism 1 — Algebraic Groupification Loss (P1 obstruction, `0` axioms):**
Every additive hom from `GroupFactorization.lv3SatScale` into any `GroupStruct` merges `.z` and
`.o`; via `Observation.agreeRefutesClosedCert`, no `h`-fiber-closed certificate can be both sound
and complete for distinguishing `.z` from `.o`. -/
@[pillar P1 obstruction]
theorem nonCancelGroupHomSplitsScale {H : Type v} (G : GroupStruct H) (h : Lv3 → H)
    (hZero : h lv3SatScale.zero = G.one)
    (hAdd : ∀ x y : Lv3, h (lv3SatScale.add x y) = G.mul (h x) (h y))
    (cert : Lv3 → Prop) (hClosed : Closed (fun x y => h x = h y) cert) :
    h .z = h .o ∧
    ¬ ((∀ x : Lv3, x = .z → cert x) ∧ (∀ x : Lv3, cert x → x = .z)) :=
  have hTriv := lv3SatScaleGroupHomTrivial G h hZero hAdd
  have hSame : h .z = h .o := (hTriv .z).trans (hTriv .o).symm
  ⟨hSame,
   (agreeRefutesClosedCert (Agree := fun x y : Lv3 => h x = h y) (PropU := fun x => x = .z)
     (u₁ := .z) (u₂ := .o) hSame rfl (fun hc => Lv3.noConfusion hc) cert hClosed).2.2⟩

/-- Explicit 2-step resource trajectory recording start, intermediate, and final reserves. -/
structure ResourcePath where
  s0 : Nat
  s1 : Nat
  s2 : Nat

/-- Breach path `1 → 0 → 1`: starts and ends at `1`, dips below floor `1` at step 1. -/
def pathBreach : ResourcePath := ⟨1, 0, 1⟩

/-- Safe path `1 → 2 → 1`: starts and ends at `1`, stays `≥ 1` at every step. -/
def pathSafe : ResourcePath := ⟨1, 2, 1⟩

/-- Net-balance summary `(start, end, end - start)` discarding the intermediate state. -/
def netSummary (p : ResourcePath) : Nat × Nat × Int :=
  (p.s0, p.s2, Int.ofNat p.s2 - Int.ofNat p.s0)

/-- Floor safety across all three states of a 2-step trajectory. -/
def staysAboveFloor (floor : Nat) (p : ResourcePath) : Prop :=
  floor ≤ p.s0 ∧ floor ≤ p.s1 ∧ floor ≤ p.s2

/-- Explicit contrast: the embedding `Nat → Int` itself is injective (loses zero distinctions). -/
theorem natToIntInjective (a b : Nat) (h : Int.ofNat a = Int.ofNat b) : a = b :=
  Int.ofNat.inj h

/-- **Loss Mechanism 2 — History-to-Net-Balance Loss (P1 obstruction, `0` axioms):**
Although `Int.ofNat : Nat → Int` is injective, compressing a 2-step trajectory `(s₀ → s₁ → s₂)` to
`(s₀, s₂, s₂ - s₀)` merges `pathSafe = (1 → 2 → 1)` and `pathBreach = (1 → 0 → 1)`, refuting every
net-balance-only floor-safety certificate via `Observation.agreeRefutesClosedCert`. -/
@[pillar P1 obstruction]
theorem netBalanceHidesIntermediateFloorBreach
    (cert : ResourcePath → Prop)
    (hClosed : Closed (fun p q => netSummary p = netSummary q) cert) :
    netSummary pathSafe = netSummary pathBreach ∧
    staysAboveFloor 1 pathSafe ∧
    ¬ staysAboveFloor 1 pathBreach ∧
    ¬ ((∀ p, staysAboveFloor 1 p → cert p) ∧ (∀ p, cert p → staysAboveFloor 1 p)) :=
  have hSame : netSummary pathSafe = netSummary pathBreach := rfl
  have hYes : staysAboveFloor 1 pathSafe := ⟨Nat.le_refl 1, Nat.le_succ 1, Nat.le_refl 1⟩
  have hNo : ¬ staysAboveFloor 1 pathBreach := fun ⟨_, hMid, _⟩ => Nat.not_succ_le_zero 0 hMid
  ⟨hSame, hYes, hNo,
   (agreeRefutesClosedCert (Agree := fun p q => netSummary p = netSummary q)
     (PropU := staysAboveFloor 1) (u₁ := pathSafe) (u₂ := pathBreach)
     hSame hYes hNo cert hClosed).2.2⟩

/-- Two-component configuration tagged by each component's dependency source (`Bool`). -/
structure TwoCompConfig where
  src1 : Bool
  src2 : Bool

/-- Independent configuration: two components backed by distinct sources. -/
def independentConfig : TwoCompConfig := ⟨false, true⟩

/-- Shared-source configuration: two components backed by the same source `false`. -/
def sharedConfig : TwoCompConfig := ⟨false, false⟩

/-- Scalar component count (always `2`). -/
def compCount (_ : TwoCompConfig) : Nat := 2

/-- At least one component survives when source `down` fails. -/
def survivesOutage (down : Bool) (c : TwoCompConfig) : Prop :=
  c.src1 ≠ down ∨ c.src2 ≠ down

/-- **Loss Mechanism 3 — Shared-Source Sum Loss (P1 obstruction, `0` axioms):**
`independentConfig` and `sharedConfig` share identical component count `2`, yet have opposite
survival under single-source outage (`down = false`), refuting every count-only survival
certificate via `Observation.agreeRefutesClosedCert`. -/
@[pillar P1 obstruction]
theorem sharedSourceSumSplitsSurvival
    (cert : TwoCompConfig → Prop)
    (hClosed : Closed (fun c d => compCount c = compCount d) cert) :
    compCount independentConfig = compCount sharedConfig ∧
    survivesOutage false independentConfig ∧
    ¬ survivesOutage false sharedConfig ∧
    ¬ ((∀ c, survivesOutage false c → cert c) ∧ (∀ c, cert c → survivesOutage false c)) :=
  have hSame : compCount independentConfig = compCount sharedConfig := rfl
  have hYes : survivesOutage false independentConfig := Or.inr (fun h => Bool.noConfusion h)
  have hNo : ¬ survivesOutage false sharedConfig := fun h =>
    match h with
    | .inl h1 => h1 rfl
    | .inr h2 => h2 rfl
  ⟨hSame, hYes, hNo,
   (agreeRefutesClosedCert (Agree := fun c d => compCount c = compCount d)
     (PropU := survivesOutage false) (u₁ := independentConfig) (u₂ := sharedConfig)
     hSame hYes hNo cert hClosed).2.2⟩

/-! ## 4. Commensurability Calibration, Cancellation-Free Refutation & Price/Wallet Gaps -/

/-- Pair of repeatable counting units (zero external numeraire assumed). -/
abbrev Pair := Nat × Nat

/-- Componentwise bundle addition. -/
def addPair (x y : Pair) : Pair := (x.1 + y.1, x.2 + y.2)

/-- Scalar repetition of a bundle. -/
def scalePair (n : Nat) (x : Pair) : Pair := (n * x.1, n * x.2)

/-- Calibrated linear units `q * x.1 + p * x.2`. -/
def linearUnits (p q : Nat) (x : Pair) : Nat := q * x.1 + p * x.2

/-- Total preorder on `Nat × Nat` invariant under background additions and calibrated to the
standard order on the second coordinate (`R` is a total *preorder*, not assumed antisymmetric). -/
structure CalibratedPreorder (R : Pair → Pair → Prop) : Prop where
  total : ∀ x y : Pair, R x y ∨ R y x
  trans : ∀ {x y z : Pair}, R x y → R y z → R x z
  background : ∀ x y z : Pair, R x y ↔ R (addPair x z) (addPair y z)
  second : ∀ a b : Nat, R (0, a) (0, b) ↔ a ≤ b

/-- Exact indifference calibration between `p` units of the first coordinate and `q` units of the
second coordinate. -/
def ExactCalibration (R : Pair → Pair → Prop) (p q : Nat) : Prop :=
  R (p, 0) (0, q) ∧ R (0, q) (p, 0)

private theorem pairEq {a b c d : Nat} (h1 : a = c) (h2 : b = d) : (a, b) = (c, d) :=
  (congrArg (fun t => (t, b)) h1).trans (congrArg (fun t => (c, t)) h2)

private theorem addPairComm (x y : Pair) : addPair x y = addPair y x :=
  pairEq (Nat.add_comm x.1 y.1) (Nat.add_comm x.2 y.2)

private theorem backgroundLeft {R : Pair → Pair → Prop} (s : CalibratedPreorder R)
    (x y z : Pair) : R x y ↔ R (addPair z x) (addPair z y) :=
  (s.background x y z).trans
    ⟨fun h => Eq.subst (motive := fun w => R w (addPair z y)) (addPairComm x z)
       (Eq.subst (motive := fun w => R (addPair x z) w) (addPairComm y z) h),
     fun h => Eq.subst (motive := fun w => R w (addPair y z)) (addPairComm z x)
       (Eq.subst (motive := fun w => R (addPair z x) w) (addPairComm z y) h)⟩

private theorem scalePairZero (x : Pair) : scalePair 0 x = (0, 0) :=
  pairEq (Nat.zero_mul x.1) (Nat.zero_mul x.2)

private theorem scalePairOne (x : Pair) : scalePair 1 x = x :=
  pairEq (Nat.one_mul x.1) (Nat.one_mul x.2)

private theorem scalePairSucc (n : Nat) (x : Pair) :
    scalePair (n + 1) x = addPair (scalePair n x) x :=
  pairEq (Nat.succ_mul n x.1) (Nat.succ_mul n x.2)

private theorem repeatLe {R : Pair → Pair → Prop} (s : CalibratedPreorder R)
    {x y : Pair} (h : R x y) : ∀ n : Nat, R (scalePair n x) (scalePair n y)
  | 0 =>
    Eq.subst (motive := fun w => R w (scalePair 0 y)) (scalePairZero x).symm
      (Eq.subst (motive := fun w => R (0, 0) w) (scalePairZero y).symm
        ((s.second 0 0).mpr (Nat.le_refl 0)))
  | n + 1 =>
    have ih := repeatLe s h n
    have step1 : R (addPair (scalePair n x) x) (addPair (scalePair n y) x) :=
      (s.background (scalePair n x) (scalePair n y) x).mp ih
    have step2 : R (addPair (scalePair n y) x) (addPair (scalePair n y) y) :=
      (backgroundLeft s x y (scalePair n y)).mp h
    Eq.subst (motive := fun w => R w (scalePair (n + 1) y)) (scalePairSucc n x).symm
      (Eq.subst (motive := fun w => R (addPair (scalePair n x) x) w) (scalePairSucc n y).symm
        (s.trans step1 step2))

private theorem repeatIff {R : Pair → Pair → Prop} (s : CalibratedPreorder R)
    {x y : Pair} : ∀ (n : Nat), 0 < n → (R (scalePair n x) (scalePair n y) ↔ R x y)
  | 0, hn => absurd hn (Nat.lt_irrefl 0)
  | 1, _ =>
    ⟨fun h => Eq.subst (motive := fun w => R w y) (scalePairOne x)
       (Eq.subst (motive := fun w => R (scalePair 1 x) w) (scalePairOne y) h),
     fun h => repeatLe s h 1⟩
  | n + 2, _ =>
    ⟨fun h =>
      match s.total x y with
      | .inl hxy => hxy
      | .inr hyx =>
        have hSucc : R (addPair (scalePair (n + 1) x) x) (addPair (scalePair (n + 1) y) y) :=
          Eq.subst (motive := fun w => R w (addPair (scalePair (n + 1) y) y))
            (scalePairSucc (n + 1) x)
            (Eq.subst (motive := fun w => R (scalePair (n + 2) x) w)
              (scalePairSucc (n + 1) y) h)
        have hStep : R (addPair (scalePair (n + 1) y) y) (addPair (scalePair (n + 1) y) x) :=
          (backgroundLeft s y x (scalePair (n + 1) y)).mp hyx
        have hCancel : R (scalePair (n + 1) x) (scalePair (n + 1) y) :=
          (s.background (scalePair (n + 1) x) (scalePair (n + 1) y) x).mpr
            (s.trans hSucc hStep)
        (repeatIff s (n + 1) (Nat.succ_pos n)).mp hCancel,
     fun h => repeatLe s h (n + 2)⟩

private theorem convertBundle {R : Pair → Pair → Prop} (s : CalibratedPreorder R)
    {p q : Nat} (tie : ExactCalibration R p q) (x : Pair) :
    R (scalePair p x) (0, linearUnits p q x) ∧ R (0, linearUnits p q x) (scalePair p x) :=
  have hL : addPair (scalePair x.1 (p, 0)) (0, p * x.2) = scalePair p x :=
    pairEq
      ((Nat.add_zero (x.1 * p)).trans ((Nat.mul_comm x.1 p).trans rfl))
      ((congrArg (· + p * x.2) (Nat.mul_zero x.1)).trans (Nat.zero_add (p * x.2)))
  have hR : addPair (scalePair x.1 (0, q)) (0, p * x.2) = (0, linearUnits p q x) :=
    pairEq
      ((congrArg (· + 0) (Nat.mul_zero x.1)).trans (Nat.zero_add 0))
      (congrArg (· + p * x.2) (Nat.mul_comm x.1 q))
  have fwd : R (addPair (scalePair x.1 (p, 0)) (0, p * x.2))
               (addPair (scalePair x.1 (0, q)) (0, p * x.2)) :=
    (s.background (scalePair x.1 (p, 0)) (scalePair x.1 (0, q)) (0, p * x.2)).mp
      (repeatLe s tie.1 x.1)
  have bwd : R (addPair (scalePair x.1 (0, q)) (0, p * x.2))
               (addPair (scalePair x.1 (p, 0)) (0, p * x.2)) :=
    (s.background (scalePair x.1 (0, q)) (scalePair x.1 (p, 0)) (0, p * x.2)).mp
      (repeatLe s tie.2 x.1)
  ⟨Eq.subst (motive := fun w => R w (0, linearUnits p q x)) hL
     (Eq.subst (motive := fun w => R (addPair (scalePair x.1 (p, 0)) (0, p * x.2)) w) hR fwd),
   Eq.subst (motive := fun w => R (0, linearUnits p q x) w) hL
     (Eq.subst (motive := fun w => R w (addPair (scalePair x.1 (p, 0)) (0, p * x.2))) hR bwd)⟩

private theorem linearUnitsAddPair (p q : Nat) (x z : Pair) :
    linearUnits p q (addPair x z) = linearUnits p q x + linearUnits p q z :=
  calc q * (x.1 + z.1) + p * (x.2 + z.2)
      = (q * x.1 + q * z.1) + (p * x.2 + p * z.2) :=
          addCongr (mulAddNat q x.1 z.1) (mulAddNat p x.2 z.2)
    _ = q * x.1 + (q * z.1 + (p * x.2 + p * z.2)) := Nat.add_assoc _ _ _
    _ = q * x.1 + (p * x.2 + (q * z.1 + p * z.2)) :=
          congrArg (q * x.1 + ·) (Nat.add_left_comm (q * z.1) (p * x.2) (p * z.2))
    _ = (q * x.1 + p * x.2) + (q * z.1 + p * z.2) := (Nat.add_assoc _ _ _).symm

/-- **Calibrated Linear Commensurability Theorem (P2/P3 construction, `0` axioms, zero `omega`/`simp`):**
On `Nat × Nat` (repeatable counting units) with `0 < p`, a relation `R` is a calibrated total
preorder (`total`, `trans`, `background`, `second`) with exact tie `(p, 0) ~ (0, q)` iff `R` is
represented by the linear score `q * x.1 + p * x.2`. -/
@[pillar P2 construction]
theorem calibratedTradeLinearIff {R : Pair → Pair → Prop} {p q : Nat} (hp : 0 < p) :
    CalibratedPreorder R ∧ ExactCalibration R p q ↔
      ∀ x y : Pair, R x y ↔ linearUnits p q x ≤ linearUnits p q y := by
  constructor
  · intro ⟨s, tie⟩ x y
    have hx := convertBundle s tie x
    have hy := convertBundle s tie y
    constructor
    · intro hxy
      have hScaled := (repeatIff s p hp).mpr hxy
      exact (s.second (linearUnits p q x) (linearUnits p q y)).mp
        (s.trans hx.2 (s.trans hScaled hy.1))
    · intro hLe
      have hMid := (s.second (linearUnits p q x) (linearUnits p q y)).mpr hLe
      exact (repeatIff s p hp).mp (s.trans hx.1 (s.trans hMid hy.2))
  · intro h
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro x y
      match Nat.le_total (linearUnits p q x) (linearUnits p q y) with
      | .inl hxy => exact Or.inl ((h x y).mpr hxy)
      | .inr hyx => exact Or.inr ((h y x).mpr hyx)
    · intro x y z hxy hyz
      exact (h x z).mpr (Nat.le_trans ((h x y).mp hxy) ((h y z).mp hyz))
    · intro x y z
      have hx := linearUnitsAddPair p q x z
      have hy := linearUnitsAddPair p q y z
      constructor
      · intro hxy
        exact (h (addPair x z) (addPair y z)).mpr
          (Eq.subst (motive := fun w => w ≤ linearUnits p q (addPair y z)) hx.symm
            (Eq.subst (motive := fun w => linearUnits p q x + linearUnits p q z ≤ w) hy.symm
              (Nat.add_le_add_right ((h x y).mp hxy) (linearUnits p q z))))
      · intro hxyz
        have hAdd : linearUnits p q x + linearUnits p q z ≤
            linearUnits p q y + linearUnits p q z :=
          Eq.subst (motive := fun w => w ≤ linearUnits p q y + linearUnits p q z) hx
            (Eq.subst (motive := fun w => linearUnits p q (addPair x z) ≤ w) hy
              ((h (addPair x z) (addPair y z)).mp hxyz))
        exact (h x y).mpr (leOfAddLeAddRight (linearUnits p q z) hAdd)
    · intro a b
      have ha : linearUnits p q (0, a) = p * a :=
        (congrArg (· + p * a) (Nat.mul_zero q)).trans (Nat.zero_add (p * a))
      have hb : linearUnits p q (0, b) = p * b :=
        (congrArg (· + p * b) (Nat.mul_zero q)).trans (Nat.zero_add (p * b))
      constructor
      · intro hab
        have hMul : p * a ≤ p * b :=
          Eq.subst (motive := fun w => w ≤ p * b) ha
            (Eq.subst (motive := fun w => linearUnits p q (0, a) ≤ w) hb ((h (0, a) (0, b)).mp hab))
        exact Nat.le_of_mul_le_mul_left hMul hp
      · intro hLe
        exact (h (0, a) (0, b)).mpr
          (Eq.subst (motive := fun w => w ≤ linearUnits p q (0, b)) ha.symm
            (Eq.subst (motive := fun w => p * a ≤ w) hb.symm (Nat.mul_le_mul_left p hLe)))
    · have hp0 : linearUnits p q (p, 0) = q * p :=
        (congrArg (q * p + ·) (Nat.mul_zero p)).trans (Nat.add_zero (q * p))
      have h0q : linearUnits p q (0, q) = p * q :=
        (congrArg (· + p * q) (Nat.mul_zero q)).trans (Nat.zero_add (p * q))
      have hEq : linearUnits p q (p, 0) = linearUnits p q (0, q) :=
        hp0.trans ((Nat.mul_comm q p).trans h0q.symm)
      exact ⟨(h (p, 0) (0, q)).mpr (Nat.le_of_eq hEq),
             (h (0, q) (p, 0)).mpr (Nat.le_of_eq hEq.symm)⟩

/-- Trivial everywhere-true preorder on `Nat × Nat`. -/
def trivialPairRel (_ _ : Pair) : Prop := True

/-- **Sharpness Witness for `second`:** `trivialPairRel` satisfies `total`, `trans`,
`background`, and `ExactCalibration _ 1 1`, yet fails `second` and fails linear representation. -/
theorem trivialPreorderNeedsSecond :
    (∀ x y : Pair, trivialPairRel x y ∨ trivialPairRel y x) ∧
    (∀ x y z : Pair, trivialPairRel x y → trivialPairRel y z → trivialPairRel x z) ∧
    (∀ x y z : Pair, trivialPairRel x y ↔ trivialPairRel (addPair x z) (addPair y z)) ∧
    ExactCalibration trivialPairRel 1 1 ∧
    ¬ (∀ a b : Nat, trivialPairRel (0, a) (0, b) ↔ a ≤ b) ∧
    ¬ (∀ x y : Pair, trivialPairRel x y ↔ linearUnits 1 1 x ≤ linearUnits 1 1 y) :=
  ⟨fun _ _ => Or.inl trivial,
   fun _ _ _ _ _ => trivial,
   fun _ _ _ => Iff.rfl,
   ⟨trivial, trivial⟩,
   fun h => Nat.not_succ_le_zero 0 ((h 1 0).mp trivial),
   fun h => Nat.not_succ_le_zero 0 ((h (0, 1) (0, 0)).mp trivial)⟩

private theorem addLeftCommOf {V : Type u} (add : V → V → V)
    (assoc : ∀ x y z : V, add (add x y) z = add x (add y z))
    (comm : ∀ x y : V, add x y = add y x)
    (a b c : V) : add a (add b c) = add b (add a c) :=
  calc add a (add b c)
      = add (add a b) c := (assoc a b c).symm
    _ = add (add b a) c := congrArg (fun t => add t c) (comm a b)
    _ = add b (add a c) := assoc b a c

private theorem addInterchangeOf {V : Type u} (add : V → V → V)
    (assoc : ∀ x y z : V, add (add x y) z = add x (add y z))
    (comm : ∀ x y : V, add x y = add y x)
    (a b c d : V) : add (add a b) (add c d) = add (add a c) (add b d) :=
  calc add (add a b) (add c d)
      = add a (add b (add c d)) := assoc a b (add c d)
    _ = add a (add c (add b d)) := congrArg (add a) (addLeftCommOf add assoc comm b c d)
    _ = add (add a c) (add b d) := (assoc a c (add b d)).symm

private theorem sixTermLhsEq {V : Type u} (add : V → V → V)
    (assoc : ∀ x y z : V, add (add x y) z = add x (add y z))
    (comm : ∀ x y : V, add x y = add y x)
    (f0 f1 f2 g0 g1 g2 : V) :
    add (add (add f0 g1) (add f1 g2)) (add f2 g0) =
    add (add (add f0 f1) f2) (add (add g0 g1) g2) :=
  let hI := addInterchangeOf add assoc comm
  calc add (add (add f0 g1) (add f1 g2)) (add f2 g0)
      = add (add (add f0 f1) (add g1 g2)) (add f2 g0) :=
          congrArg (fun t => add t (add f2 g0)) (hI f0 g1 f1 g2)
    _ = add (add (add f0 f1) f2) (add (add g1 g2) g0) :=
          hI (add f0 f1) (add g1 g2) f2 g0
    _ = add (add (add f0 f1) f2) (add g0 (add g1 g2)) :=
          congrArg (add (add (add f0 f1) f2)) (comm (add g1 g2) g0)
    _ = add (add (add f0 f1) f2) (add (add g0 g1) g2) :=
          congrArg (add (add (add f0 f1) f2)) (assoc g0 g1 g2).symm

private theorem sixTermRhsEq {V : Type u} (add : V → V → V)
    (assoc : ∀ x y z : V, add (add x y) z = add x (add y z))
    (comm : ∀ x y : V, add x y = add y x)
    (f0 f1 f2 g0 g1 g2 : V) :
    add (add (add f1 g0) (add f2 g1)) (add f0 g2) =
    add (add (add f0 f1) f2) (add (add g0 g1) g2) :=
  let hI := addInterchangeOf add assoc comm
  calc add (add (add f1 g0) (add f2 g1)) (add f0 g2)
      = add (add (add f1 f2) (add g0 g1)) (add f0 g2) :=
          congrArg (fun t => add t (add f0 g2)) (hI f1 g0 f2 g1)
    _ = add (add (add f1 f2) f0) (add (add g0 g1) g2) :=
          hI (add f1 f2) (add g0 g1) f0 g2
    _ = add (add f0 (add f1 f2)) (add (add g0 g1) g2) :=
          congrArg (fun t => add t (add (add g0 g1) g2)) (comm (add f1 f2) f0)
    _ = add (add (add f0 f1) f2) (add (add g0 g1) g2) :=
          congrArg (fun t => add t (add (add g0 g1) g2)) (assoc f0 f1 f2).symm

/-- **Cancellation-Free 3-Comparison Refutation of Additive Separation (P1 obstruction, `0` axioms):**
Strengthens the archived `Trade.conflict` by dropping cancellation, subtraction, asymmetry, and
totality. Adding the three strict comparisons `(1,0) > (0,1)`, `(2,1) > (1,2)`, `(0,2) > (2,0)`
produces identical 6-term sums on both sides, contradicting `irrefl`. -/
@[pillar P1 obstruction]
theorem threeComparisonsRefuteAdditiveScale {V : Type u}
    (add : V → V → V) (lt : V → V → Prop)
    (assoc : ∀ x y z : V, add (add x y) z = add x (add y z))
    (comm : ∀ x y : V, add x y = add y x)
    (increase : ∀ a b c d : V, lt a b → lt c d → lt (add a c) (add b d))
    (irrefl : ∀ a : V, ¬ lt a a)
    (f g : Nat → V)
    (first : lt (add (f 0) (g 1)) (add (f 1) (g 0)))
    (second : lt (add (f 1) (g 2)) (add (f 2) (g 1)))
    (third : lt (add (f 2) (g 0)) (add (f 0) (g 2))) : False :=
  have hSum := increase _ _ _ _ (increase _ _ _ _ first second) third
  have hL := sixTermLhsEq add assoc comm (f 0) (f 1) (f 2) (g 0) (g 1) (g 2)
  have hR := sixTermRhsEq add assoc comm (f 0) (f 1) (f 2) (g 0) (g 1) (g 2)
  have hSelf : lt (add (add (add (f 0) (f 1)) (f 2)) (add (add (g 0) (g 1)) (g 2)))
                  (add (add (add (f 0) (f 1)) (f 2)) (add (add (g 0) (g 1)) (g 2))) :=
    Eq.subst (motive := fun w => lt w _) hL
      (Eq.subst (motive := fun w => lt _ w) hR hSum)
  irrefl _ hSelf

/-- Monotone non-additive synergy score on `Nat × Nat` (bonus `+3` when `a = 0` and `b ≥ 2`). -/
def synergyScore (x : Pair) : Nat :=
  4 * x.1 + 3 * x.2 + (if Nat.beq x.1 0 && Nat.ble 2 x.2 then 3 else 0)

private theorem synergyBonusLeThree (a b : Nat) :
    (if Nat.beq a 0 && Nat.ble 2 b then 3 else 0) ≤ 3 := by
  cases Nat.beq a 0 && Nat.ble 2 b
  · exact Nat.zero_le 3
  · exact Nat.le_refl 3

private theorem synergyBonusStepRight (a b : Nat) :
    (if Nat.beq a 0 && Nat.ble 2 b then 3 else 0) ≤
    (if Nat.beq a 0 && Nat.ble 2 (b + 1) then 3 else 0) := by
  cases ha : Nat.beq a 0
  · exact Nat.le_refl 0
  · cases hb : Nat.ble 2 b
    · exact Nat.zero_le _
    · have hb1 : Nat.ble 2 (b + 1) = true :=
        (natBleTrueIff 2 (b + 1)).mpr (Nat.le_succ_of_le ((natBleTrueIff 2 b).mp hb))
      exact Eq.subst (motive := fun t => 3 ≤ (if t then 3 else 0)) hb1.symm (Nat.le_refl 3)

theorem synergyScoreIncreasing (a b : Nat) :
    synergyScore (a, b) < synergyScore (a + 1, b) ∧
    synergyScore (a, b) < synergyScore (a, b + 1) := by
  constructor
  · have hBonus := synergyBonusLeThree a b
    have h4 : 4 * (a + 1) = 4 * a + 4 := Nat.mul_succ 4 a
    have hBase : 4 * a + 3 * b + 3 < (4 * a + 4) + 3 * b := by
      have h1 : 4 * a + 3 * b + 3 < 4 * a + 3 * b + 4 :=
        Nat.add_lt_add_left (Nat.lt_succ_self 3) (4 * a + 3 * b)
      have hEq : 4 * a + 3 * b + 4 = (4 * a + 4) + 3 * b :=
        (Nat.add_assoc (4 * a) (3 * b) 4).trans
          ((congrArg (4 * a + ·) (Nat.add_comm (3 * b) 4)).trans
            (Nat.add_assoc (4 * a) 4 (3 * b)).symm)
      exact Eq.subst (motive := fun w => 4 * a + 3 * b + 3 < w) hEq h1
    have hL : synergyScore (a, b) ≤ 4 * a + 3 * b + 3 :=
      Nat.add_le_add_left hBonus (4 * a + 3 * b)
    have hR : (4 * a + 4) + 3 * b ≤ synergyScore (a + 1, b) :=
      Eq.subst (motive := fun w => w + 3 * b ≤ synergyScore (a + 1, b)) h4.symm
        (Nat.le_add_right _ _)
    exact Nat.lt_of_le_of_lt hL (Nat.lt_of_lt_of_le hBase hR)
  · have hBonus := synergyBonusStepRight a b
    have h3 : 3 * (b + 1) = 3 * b + 3 := Nat.mul_succ 3 b
    have hStrict : 4 * a + 3 * b < 4 * a + (3 * b + 3) :=
      Nat.add_lt_add_left (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 2)) (4 * a)
    have hRhsEq : 4 * a + (3 * b + 3) = 4 * a + 3 * (b + 1) :=
      congrArg (4 * a + ·) h3.symm
    exact Nat.add_lt_add_of_lt_of_le
      (Eq.subst (motive := fun w => 4 * a + 3 * b < w) hRhsEq hStrict) hBonus

theorem synergyScoreComparisons :
    synergyScore (0, 1) < synergyScore (1, 0) ∧
    synergyScore (1, 2) < synergyScore (2, 1) ∧
    synergyScore (2, 0) < synergyScore (0, 2) :=
  ⟨Nat.lt_succ_self 3, Nat.lt_succ_self 10, Nat.lt_succ_self 8⟩

/-- The three comparisons of `synergyScore` refute every additive decomposition `f a + g b`. -/
theorem synergyScoreRefutesAdditiveNat :
    ¬ ∃ f g : Nat → Nat, ∀ a b : Nat, synergyScore (a, b) = f a + g b :=
  fun ⟨f, g, h⟩ =>
    threeComparisonsRefuteAdditiveScale Nat.add Nat.lt Nat.add_assoc Nat.add_comm
      (fun _ _ _ _ h1 h2 => Nat.add_lt_add h1 h2) Nat.lt_irrefl f g
      (Eq.subst (motive := fun w => w < f 1 + g 0) (h 0 1)
        (Eq.subst (motive := fun w => synergyScore (0, 1) < w) (h 1 0) synergyScoreComparisons.1))
      (Eq.subst (motive := fun w => w < f 2 + g 1) (h 1 2)
        (Eq.subst (motive := fun w => synergyScore (1, 2) < w) (h 2 1) synergyScoreComparisons.2.1))
      (Eq.subst (motive := fun w => w < f 0 + g 2) (h 2 0)
        (Eq.subst (motive := fun w => synergyScore (2, 0) < w) (h 0 2) synergyScoreComparisons.2.2))

/-! ### Pseudo-Commensurability by Deleting an Unlisted Request Category -/

/-- Request categories in a scheduling/rebooking cost world. -/
inductive RequestKind where
  | routine
  | lateRebooking

/-- Visible price report (same options, prices, and metadata tag). -/
structure VisiblePriceTable where
  optA : Nat
  optB : Nat
  tag : Nat

/-- Full cost world carrying the visible table, the true cost function, and the count of unlisted
requests omitted from the visible report. -/
structure LedgerWorld where
  table : VisiblePriceTable
  cost : Bool → RequestKind → Nat
  unlistedCount : Nat

/-- Visible report projection (omits `lateRebooking` costs and `unlistedCount`). -/
def visibleReport (w : LedgerWorld) : VisiblePriceTable := w.table

/-- Augmented report exposing the single `unlistedCount` field. -/
def rosterReport (w : LedgerWorld) : VisiblePriceTable × Nat := (w.table, w.unlistedCount)

/-- True unified-price decomposition on the full world: `cost x r = p x + b r`. -/
def HasUnifiedPrice (w : LedgerWorld) : Prop :=
  ∃ p : Bool → Int, ∃ b : RequestKind → Int, ∀ x r, (w.cost x r : Int) = p x + b r

/-- World A: early notification eliminates late-rebooking surcharge, so the full world has a
unified price difference `80` (`p false = 0, p true = 80, b routine = 100, b lateRebooking = 180`). -/
def worldEarlyNotice : LedgerWorld where
  table := ⟨100, 180, 0⟩
  cost
    | false, .routine => 100
    | true, .routine => 180
    | false, .lateRebooking => 180
    | true, .lateRebooking => 260
  unlistedCount := 0

/-- World B: identical visible report, but an unlisted late-rebooking request carries a `500`
surcharge on option `true` (`680` vs `180`), yielding cross-difference `420 ≠ 0`. -/
def worldLateHidden : LedgerWorld where
  table := ⟨100, 180, 0⟩
  cost
    | false, .routine => 100
    | true, .routine => 180
    | false, .lateRebooking => 180
    | true, .lateRebooking => 680
  unlistedCount := 1

private theorem intFourCrossEq (p₁ p₂ b₁ b₂ : Int) :
    (p₁ + b₁) + (p₂ + b₂) = (p₁ + b₂) + (p₂ + b₁) :=
  let hLeft : ∀ a b c : Int, a + (b + c) = b + (a + c) := fun a b c =>
    (intAddAssoc a b c).symm.trans
      ((congrArg (· + c) (intAddComm a b)).trans (intAddAssoc b a c))
  calc (p₁ + b₁) + (p₂ + b₂)
      = p₁ + (b₁ + (p₂ + b₂)) := intAddAssoc _ _ _
    _ = p₁ + (p₂ + (b₁ + b₂)) := congrArg (p₁ + ·) (hLeft b₁ p₂ b₂)
    _ = p₁ + (p₂ + (b₂ + b₁)) := congrArg (fun t => p₁ + (p₂ + t)) (intAddComm b₁ b₂)
    _ = p₁ + (b₂ + (p₂ + b₁)) := congrArg (p₁ + ·) (hLeft p₂ b₂ b₁)
    _ = (p₁ + b₂) + (p₂ + b₁) := (intAddAssoc _ _ _).symm

private theorem unifiedPriceCrossEq {w : LedgerWorld} (h : HasUnifiedPrice w) :
    (w.cost false .routine : Int) + (w.cost true .lateRebooking : Int) =
    (w.cost false .lateRebooking : Int) + (w.cost true .routine : Int) :=
  match h with
  | ⟨p, b, hpb⟩ =>
    calc (w.cost false .routine : Int) + (w.cost true .lateRebooking : Int)
        = (p false + b .routine) + (p true + b .lateRebooking) :=
            (congrArg (· + (w.cost true .lateRebooking : Int)) (hpb false .routine)).trans
              (congrArg ((p false + b .routine) + ·) (hpb true .lateRebooking))
      _ = (p false + b .lateRebooking) + (p true + b .routine) :=
            intFourCrossEq (p false) (p true) (b .routine) (b .lateRebooking)
      _ = (w.cost false .lateRebooking : Int) + (w.cost true .routine : Int) :=
            (congrArg (· + (p true + b .routine)) (hpb false .lateRebooking).symm).trans
              (congrArg ((w.cost false .lateRebooking : Int) + ·) (hpb true .routine).symm)

/-- **Pseudo-Commensurability by Deletion (P1 obstruction, `0` axioms):**
`worldEarlyNotice` and `worldLateHidden` produce identical `visibleReport` tables, yet
`worldEarlyNotice` admits a unified price (`diff = 80`) while `worldLateHidden` has a `420`
cross-difference and admits no unified price. No report-only auditor can be both sound and
complete (`Observation.agreeRefutesClosedCert`), while adding the single `unlistedCount` field
(`rosterReport`) separates the two worlds. -/
@[pillar P1 obstruction]
theorem pseudoCommensurabilityDeletionIndistinguishable
    (auditor : LedgerWorld → Prop)
    (hClosed : Closed (fun w₁ w₂ => visibleReport w₁ = visibleReport w₂) auditor) :
    visibleReport worldEarlyNotice = visibleReport worldLateHidden ∧
    HasUnifiedPrice worldEarlyNotice ∧
    (worldLateHidden.cost false .routine + worldLateHidden.cost true .lateRebooking =
      worldLateHidden.cost false .lateRebooking + worldLateHidden.cost true .routine + 420) ∧
    ¬ HasUnifiedPrice worldLateHidden ∧
    ¬ ((∀ w, HasUnifiedPrice w → auditor w) ∧ (∀ w, auditor w → HasUnifiedPrice w)) ∧
    rosterReport worldEarlyNotice ≠ rosterReport worldLateHidden :=
  have hYes : HasUnifiedPrice worldEarlyNotice :=
    ⟨fun x => if x then 80 else 0,
     fun r => match r with | .routine => 100 | .lateRebooking => 180,
     fun x r => by cases x <;> cases r <;> rfl⟩
  have hNo : ¬ HasUnifiedPrice worldLateHidden := fun hU =>
    have hCross : (780 : Int) = (360 : Int) := unifiedPriceCrossEq hU
    have hNat : 780 = 360 := Int.ofNat.inj hCross
    succNeZero 419 (addLeftCancel (k := 360) (hNat : 360 + 420 = 360 + 0))
  ⟨rfl,
   hYes,
   rfl,
   hNo,
   (agreeRefutesClosedCert
     (Agree := fun w₁ w₂ => visibleReport w₁ = visibleReport w₂)
     (PropU := HasUnifiedPrice)
     (u₁ := worldEarlyNotice) (u₂ := worldLateHidden)
     rfl hYes hNo auditor hClosed).2.2,
   fun h => Nat.noConfusion (congrArg Prod.snd h : 0 = 1)⟩

/-! ### Integer-Wallet Order vs Exact Unified Price Gap -/

/-- Minimal 1-unit non-separable cost table: `k(false, false) = 1`, all others `0`. -/
def gapCost : Bool → Bool → Nat
  | false, false => 1
  | false, true => 0
  | true, false => 0
  | true, true => 0

/-- Reserve-keeping test for a state `(position, wallet)` against request `(kind, floor)`. -/
def keepsCost (k : Bool → Bool → Nat) (req : Bool × Nat) (st : Bool × Nat) : Prop :=
  k st.1 req.1 + req.2 ≤ st.2

private theorem gapCostCrossLeOne (x y c d : Bool) :
    gapCost x c + gapCost y d ≤ gapCost x d + gapCost y c + 1 := by
  cases x <;> cases y <;> cases c <;> cases d <;>
    first | exact Nat.le_refl _ | exact Nat.zero_le _ | exact Nat.le_succ _

private theorem gapCostDomFwd (m n : Nat) (h : m ≤ n) :
    ContextDominates (keepsCost gapCost) (false, m) (true, n) := by
  intro ⟨c, r⟩ hOk
  have hStep : gapCost true c ≤ gapCost false c := by
    cases c
    · exact Nat.zero_le 1
    · exact Nat.le_refl 0
  exact Nat.le_trans (Nat.add_le_add_right hStep r) (Nat.le_trans hOk h)

private theorem gapCostDomBwd (m n : Nat) (h : n + 1 ≤ m) :
    ContextDominates (keepsCost gapCost) (true, n) (false, m) :=
  fun ⟨c, r⟩ hOk =>
    match c with
    | false =>
      have hr : r ≤ n := Eq.subst (motive := fun w => w ≤ n) (Nat.zero_add r) hOk
      Nat.le_trans (Nat.add_comm 1 r ▸ Nat.add_le_add_right hr 1) h
    | true =>
      Nat.le_trans hOk (Nat.le_trans (Nat.le_succ n) h)

private theorem gapCostNested : NestedProfiles (keepsCost gapCost) := by
  intro ⟨x, m⟩ ⟨y, n⟩
  cases x <;> cases y
  · match Nat.le_total m n with
    | .inl h => exact Or.inl (fun ⟨c, r⟩ hOk => Nat.le_trans hOk h)
    | .inr h => exact Or.inr (fun ⟨c, r⟩ hOk => Nat.le_trans hOk h)
  · match Nat.le_total m n with
    | .inl h => exact Or.inl (gapCostDomFwd m n h)
    | .inr h =>
      match Nat.eq_or_lt_of_le h with
      | .inl hEq => exact Or.inl (gapCostDomFwd m n (Nat.le_of_eq hEq.symm))
      | .inr hLt => exact Or.inr (gapCostDomBwd m n hLt)
  · match Nat.le_total n m with
    | .inl h => exact Or.inr (gapCostDomFwd n m h)
    | .inr h =>
      match Nat.eq_or_lt_of_le h with
      | .inl hEq => exact Or.inr (gapCostDomFwd n m (Nat.le_of_eq hEq.symm))
      | .inr hLt => exact Or.inl (gapCostDomBwd n m hLt)
  · match Nat.le_total m n with
    | .inl h => exact Or.inl (fun ⟨c, r⟩ hOk => Nat.le_trans hOk h)
    | .inr h => exact Or.inr (fun ⟨c, r⟩ hOk => Nat.le_trans hOk h)

/-- **Integer-Wallet Order vs Exact Price Gap (P2/P3 construction, `0` axioms):**
`gapCost` has a 1-unit cross-difference (`1 = 0 + 1`), admits NO exact unified price decomposition
`p(x) + b(c)`, yet STILL admits a safe total preorder on integer-unit wallets (via
`OrderAndCycles.totalSafeIffNested`). Doubling `gapCost` to half-units breaks every safe total order
(via `OrderAndCycles.totalRefutesCrossedRelations`). -/
@[pillar P3 construction]
theorem integerWalletOrderVsExactPriceGap :
    (gapCost false false + gapCost true true = gapCost false true + gapCost true false + 1) ∧
    (∀ x y c d : Bool, gapCost x c + gapCost y d ≤ gapCost x d + gapCost y c + 1) ∧
    (¬ ∃ p : Bool → Int, ∃ b : Bool → Int, ∀ x c : Bool, (gapCost x c : Int) = p x + b c) ∧
    (∃ P : TotalPreorder (Bool × Nat), SafeOrder (keepsCost gapCost) P.le) ∧
    (∀ le : Bool × Nat → Bool × Nat → Prop,
      (∀ s t, le s t ∨ le t s) →
      ¬ SafeOrder (keepsCost (fun x c => 2 * gapCost x c)) le) :=
  ⟨rfl,
   gapCostCrossLeOne,
   fun ⟨p, b, hpb⟩ =>
     have hCross : (1 : Int) = (0 : Int) :=
       calc (1 : Int) = (gapCost false false : Int) + (gapCost true true : Int) := rfl
         _ = (p false + b false) + (p true + b true) :=
               (congrArg (· + (gapCost true true : Int)) (hpb false false)).trans
                 (congrArg ((p false + b false) + ·) (hpb true true))
         _ = (p false + b true) + (p true + b false) :=
               intFourCrossEq (p false) (p true) (b false) (b true)
         _ = (gapCost false true : Int) + (gapCost true false : Int) :=
               (congrArg (· + (p true + b false)) (hpb false true).symm).trans
                 (congrArg ((gapCost false true : Int) + ·) (hpb true false).symm)
         _ = (0 : Int) := rfl
     Nat.noConfusion (Int.ofNat.inj hCross),
   (totalSafeIffNested (keepsCost gapCost)).mpr gapCostNested,
   fun le hTotal =>
     totalRefutesCrossedRelations
       (keepsCost (fun x c => 2 * gapCost x c)) le hTotal
       (c := (true, 2)) (d := (false, 1)) (a := (false, 2)) (b := (true, 1))
       (Nat.le_refl 2)
       (Nat.not_succ_le_self 1)
       (Nat.le_refl 1)
       (Nat.not_succ_le_self 2)⟩

/-! ### Brief Cross-References to `OrderAndCycles` and `ZiOperator`

- Safe total preorders characterize nested contextual profiles exactly via
  `Dao.Core.Structure.OrderAndCycles.totalSafeIffNested` (used directly in `integerWalletOrderVsExactPriceGap`).
- Exhaustion under a uniform minimum draw `δ` on general `OrderedScale`s is established in
  `Dao.Core.Structure.ZiOperator.ziArchimedeanUniformStepExhausts`; dropping the uniform lower bound permits
  eternal strictly-positive decay (`Dao.Core.Structure.ZiOperator.zenoDyadicDrawInfiniteRunWitness`). -/

/-! ## 5. What can be compared without choosing a numerical scale? -/

namespace Ordinal

variable {X : Type u} (p : Preorder X) (strict : X → X → Prop)

/-- The supplied preorder includes the weak comparisons and their consequences.
`strict` marks those comparisons which must retain a strict gap. Neither
comparability of every pair nor a fixed size of any gap is assumed. -/
def Fits (f : X → Nat) : Prop :=
  ∀ x y, p.le x y → f x ≤ f y ∧ (strict x y → f x < f y)

variable {p strict} {r : X → Nat}

private theorem shift (hr : Fits p strict r) (v : X → Nat)
    (up : ∀ x y, p.le x y → v x ≤ v y) :
    Fits p strict (fun x => r x + v x) :=
  fun x y h => ⟨Nat.add_le_add (hr x y h).1 (up x y h),
    fun s => Nat.add_lt_add_of_lt_of_le ((hr x y h).2 s) (up x y h)⟩

variable [DecidableRel p.le]

/-- Raise the entire upper set of the first term beyond the old right side. -/
private theorem leftMatch (hr : Fits p strict r) {a b c d : X}
    (all : ∀ f, Fits p strict f → f a + f b ≤ f c + f d) :
    p.le a c ∨ p.le a d := by
  by_cases ac : p.le a c
  · exact .inl ac
  by_cases ad : p.le a d
  · exact .inr ad
  let k := (r c + r d).succ
  let v := fun x => if p.le a x then k else 0
  have up : ∀ x y, p.le x y → v x ≤ v y := by
    intro x y h
    unfold v
    by_cases ax : p.le a x
    · rw [if_pos ax, if_pos (p.trans ax h)]
      exact Nat.le_refl _
    · rw [if_neg ax]
      exact Nat.zero_le _
  have bad := all _ (shift hr v up)
  change r a + v a + (r b + v b) ≤ r c + v c + (r d + v d) at bad
  have va : v a = k := if_pos (p.refl a)
  have vc : v c = 0 := if_neg ac
  have vd : v d = 0 := if_neg ad
  rw [va, vc, vd] at bad
  exact False.elim (Nat.not_succ_le_self (r c + r d)
    (Nat.le_trans (Nat.le_add_left k (r a))
      (Nat.le_trans (Nat.le_add_right _ _) bad)))

/-- Two positions have equal scores under every admissible numbering
exactly for mutual comparison. This identifies a tie in the supplied
preorder, not identity of the two underlying events. -/
theorem tieIff (hr : Fits p strict r) (a b : X) :
    (∀ f, Fits p strict f → f a = f b) ↔ p.le a b ∧ p.le b a := by
  have weak : ∀ x y, (∀ f, Fits p strict f → f x = f y) → p.le x y := by
    intro x y same
    have all : ∀ f, Fits p strict f → f x + f x ≤ f y + f y := by
      intro f hf
      rw [same f hf]
      exact Nat.le_refl _
    exact (leftMatch hr all).elim id id
  exact ⟨fun same => ⟨weak a b same, weak b a (fun f hf => (same f hf).symm)⟩,
    fun h f hf => Nat.le_antisymm (hf a b h.1).1 (hf b a h.2).1⟩

/-- If neither term can use the last slot, raise both terms, but at most
one on the right. Cancel one copy of the shift. -/
private theorem rightMatch (hr : Fits p strict r) {a b c d : X}
    (all : ∀ f, Fits p strict f → f a + f b ≤ f c + f d) :
    p.le a d ∨ p.le b d := by
  by_cases ad : p.le a d
  · exact .inl ad
  by_cases bd : p.le b d
  · exact .inr bd
  let k := (r c + r d).succ
  let v := fun x => if p.le x d then 0 else k
  have bound : ∀ x, v x ≤ k := by
    intro x
    unfold v
    split
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  have up : ∀ x y, p.le x y → v x ≤ v y := by
    intro x y h
    by_cases yd : p.le y d
    · have vx : v x = 0 := if_pos (p.trans h yd)
      rw [vx]
      exact Nat.zero_le _
    · have vy : v y = k := if_neg yd
      rw [vy]
      exact bound x
  have bad := all _ (shift hr v up)
  change r a + v a + (r b + v b) ≤ r c + v c + (r d + v d) at bad
  have va : v a = k := if_neg ad
  have vb : v b = k := if_neg bd
  have vd : v d = 0 := if_pos (p.refl d)
  rw [va, vb, vd] at bad
  have bad' : r a + k + (r b + k) ≤ r c + k + r d :=
    Nat.le_trans bad (Nat.add_le_add (Nat.add_le_add_left (bound c) _) (Nat.le_refl _))
  rw [← Nat.add_assoc, Nat.add_right_comm (r c)] at bad'
  exact False.elim (Nat.not_succ_le_self (r c + r d)
    (Nat.le_trans (Nat.le_add_left k (r a))
      (Nat.le_trans (Nat.le_add_right _ _) (leOfAddLeAddRight k bad'))))

/-- The witness `hr` rules out vacuous agreement when the comparisons conflict.
Both sums use one numbering, universally quantified over all admissible ones. -/
theorem pairIff (hr : Fits p strict r) (a b c d : X) :
    (∀ f, Fits p strict f → f a + f b ≤ f c + f d) ↔
    (p.le a c ∧ p.le b d) ∨ (p.le a d ∧ p.le b c) := by
  constructor
  · intro all
    have swapL : ∀ f, Fits p strict f → f b + f a ≤ f c + f d :=
      fun f hf => (Nat.add_comm (f a) (f b)) ▸ all f hf
    have swapR : ∀ f, Fits p strict f → f a + f b ≤ f d + f c :=
      fun f hf => (Nat.add_comm (f c) (f d)) ▸ all f hf
    by_cases ac : p.le a c
    · by_cases bd : p.le b d
      · exact .inl ⟨ac, bd⟩
      · exact .inr ⟨(rightMatch hr all).resolve_right bd,
          (leftMatch hr swapL).resolve_right bd⟩
    · exact .inr ⟨(leftMatch hr all).resolve_left ac,
        (rightMatch hr swapR).resolve_left ac⟩
  · intro m f hf
    cases m with
    | inl h => exact Nat.add_le_add (hf _ _ h.1).1 (hf _ _ h.2).1
    | inr h =>
      rw [Nat.add_comm (f c)]
      exact Nat.add_le_add (hf _ _ h.1).1 (hf _ _ h.2).1

/-- Compare drops from h₁ to l₁ and h₂ to l₂ without subtracting on Nat.
If both are non-increases, the first weakly exceeds the second on all
scales iff it encloses the second or the second is forced to be zero. -/
theorem dropIff (hr : Fits p strict r) {h₁ l₁ h₂ l₂ : X} (down : p.le l₁ h₁) :
    (∀ f, Fits p strict f → f h₂ + f l₁ ≤ f h₁ + f l₂) ↔
    (p.le h₂ h₁ ∧ p.le l₁ l₂) ∨ p.le h₂ l₂ :=
  (pairIff hr h₂ l₁ h₁ l₂).trans
    ⟨fun h => h.elim Or.inl (fun s => .inr s.1),
     fun h => h.elim Or.inl (fun s => .inr ⟨s, down⟩)⟩

end Ordinal

end Dao.Core.Number.ScaleObstructions
