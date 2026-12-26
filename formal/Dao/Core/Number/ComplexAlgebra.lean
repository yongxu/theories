import Dao.Core.Meta
import Dao.Core.Number.NumberGenesis
import Dao.Core.Number.NumberArithmetic
import Dao.Core.Number.StockInitiality
import Dao.Core.Number.ScaleObstructions
import Dao.Core.WenSemantics.DifferentialRing
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Boundaries

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Algebraic Foundation and Fundamental Obstructions of Complex Structure

**Main theorem.** `complexUniqueDomainAmongThreeSigns`: among the three quadratic extensions `α ∈ {0, +1, -1}` over an ordered commutative ring, only `α = -1` (the complex case) yields an integral domain.

**Main theorem.** `noOrderedRingOnComplex`: no `OrderedRingData` structure can have `quadCommRing rc (-1)` as its underlying commutative ring.

## Honest Scope, Assumptions & Boundaries

This module gives a constructive (`Init`-only, without Mathlib, `Quot`, `funext`, `.injEq`, `sorry`, or `omega`) Lean 4
formalization of the algebraic construction of signed integers, quadratic extensions, Gaussian
rationals, and the three fundamental obstructions/costs of complex structure ("从理生复数"):

- **§1 (Canonical Signed Integers `Signed A` over any `InitialUnfolding A`).**
  Normal-form signed integers (`zero | pos pred | neg pred`, zero `Quot`) equipped with
  `signedCommRing`, constructive strict order `signedLt`, `OrderedRingData`,
  `signedOrderedRing`, `signedNoZeroDivisors`, `signedDecEq`, `noHalfInversionOnSigned`
  (no square root of `-1` and no additive operator `J` with `J ∘ J = -id`), and the exact
  Grothendieck bridge `signedEquivGrothEq` into `ScaleObstructions.grothEq`.

- **§2 (Universal 2D Quadratic Extension `Quad R` with parameter `α : R`).**
  Constructs `quadCommRing rc α` and proves the three-way trichotomy for `α ∈ {0, +1, -1}`:
  - `α = 0`: exact ring isomorphism with `DifferentialRing.DualNumber R`, nilpotent zero divisor
    `axis² = 0`, and collapse of `axis` under every ring hom into an integral domain.
  - `α = +1` (and any square `α = s * s`): explicit null-cone zero divisors.
  - `α = -1` (and any `α` with `0 < -α` over an `OrderedRingData R`): `conj`, `normSq`,
    Brahmagupta–Fibonacci `normSqMul`, `normSqPosOfNeZero`, and integral-domain property.
  - Flagship `complexUniqueDomainAmongThreeSigns` & `complexUniqueDomainAmongThreeSignsIff`.
  - Universal property `quadUniversalProperty` for arbitrary `α : R` (pointwise uniqueness, zero
    `funext`), with corollaries `complexUniversalProperty` (`α = -1`), `splitUniversalProperty`
    (`α = +1`), and `dualUniversalProperty` (`α = 0`).

- **§3 (Constructive Gaussian Rational Field `GaussFrac A`).**
  Represents `num / (denPred + 1)` with `num : Quad (Signed A)` and `denPred : A` (zero `Quot`),
  proves cross-multiplication `fracEq` is an `Equivalence`, defines `fracAdd`, `fracNeg`,
  `fracMul`, and total `fracInv` (explicitly falling back to `fracZero` when `normSq = 0`),
  proves all congruence lemmas, commutative-ring laws modulo `fracEq`, and multiplicative
  inverses `fracMulInvRight` / `fracMulInvLeft`. Instantiates end-to-end on
  `StockInitiality.canonicalStockInitial`.

- **§4 (Three Fundamental Obstructions / Costs of Complex Structure).**
  1. **Order Impossibility + Sharpness:** `noOrderedRingWithSqrtNegOne`, `noOrderedRingOnComplex`,
     sharpness witness `signedOrderedRing`, and `lexOrderCompatibleWithAddWitness` showing that
     multiplicative positivity (not total additive order) is what fails.
  2. **Conjugation Rigidity & Chirality Blindness:** `conjIsRingAut`, `conjFixesReal`, `conjNeId`,
     `complexRealFixingAutDichotomy` (over any integral domain with `1 + 1 ≠ 0` for any injective
     real-fixing ring endomorphism, hence every ring automorphism — note the injectivity hypothesis
     is genuinely necessary in domains like `Z/5Z` where `√-1` already lies in the base ring),
     `conjugationRefutesRealClosedCert` (via `Observation.agreeRefutesClosedCert`), and
     `chiralityChoiceNotEntailedByRealDynamics` (via `Boundaries.ParamIndep.notEntails`).
  3. **Scalar Magnitude vs Phase Interference:** `normReadoutBlindToInterference` (via
     `Observation.agreeRefutesClosedCert`) showing `(1, 1)`, `(1, -1)`, and `(1, i)` share
     component norms `(1, 1)` yet have pairwise distinct sum norms `4`, `0`, `2`.

**Zero `Nat` / `Int` / `Rat` / `List` / `Fin` / `sizeOf` discipline:**
All handwritten definitions, theorem statements, and proof terms in this module avoid `Nat`, `Int`,
`Rat`, `List`, `Fin`, `sizeOf`, and numeric literals. Note honestly that (a) imported modules
(`Dao.Core.Meta`, `Observation`, `Boundaries`, `ScaleObstructions`, and `NumberGenesis` §5)
contain `Nat`/`List`/`Int` in their own unrelated sections, and (b) `genSizeOf`/`genSizeOfSpec`
remain at Lean defaults (`true`), so compiler-generated `SizeOf` declarations exist for data
inductives, and `collectAxioms` does not exclude those.

**Assumed / Not Proved:**
- No continuum completion (`ℚ → ℝ` or `ℝ → ℂ`) and no Fundamental Theorem of Algebra / algebraic
  closure are formalized here.
- Magnitude vs. phase interference is purely algebraic (over `Quad (Signed A)`); no physical
  quantum-mechanics claims (Born rule, measurement dynamics, entanglement) are made.
- **Open (`Q14`):** How discrete unit boundaries, persistent invertible removal, and tag-blind
  observation policies arise dynamically under noise and finite resources remains open.
-/

namespace Dao.Core.Number.ComplexAlgebra

open Dao.Core.Number.NumberGenesis
open Dao.Core.Number.NumberGenesis.InitialUnfolding
open Dao.Core.Number.NumberArithmetic
open Dao.Core.Number.StockInitiality
open Dao.Core.Number.ScaleObstructions
open Dao.Core.WenSemantics.DifferentialRing
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Boundaries

universe u v w

/-! ## §0. Generic Constructive Helpers & `CommRingData` / `OrderedRingData` Infrastructure -/

private theorem congr2 {α : Type u} {β : Type v} {γ : Type w}
    (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    f a₁ b₁ = f a₂ b₂ :=
  match ha, hb with
  | rfl, rfl => rfl

private theorem falseNeTrue : false ≠ true :=
  fun h => Eq.subst (motive := fun b => Bool.casesOn b False True) h.symm trivial

private theorem trueNeFalse : true ≠ false :=
  fun h => falseNeTrue h.symm

/-! ### Derived Commutative Ring Lemmas & Morphisms -/

theorem crAddRightCancel {R : Type u} (rc : CommRingData R) {a b c : R}
    (h : rc.add a c = rc.add b c) : a = b :=
  rc.addLeftCancel ((rc.addComm c a).trans (h.trans (rc.addComm b c)))

theorem crAddLeftComm {R : Type u} (rc : CommRingData R) (a b c : R) :
    rc.add a (rc.add b c) = rc.add b (rc.add a c) :=
  (rc.addAssoc a b c).symm.trans
    ((congrArg (fun z => rc.add z c) (rc.addComm a b)).trans (rc.addAssoc b a c))

theorem crAddInterchange {R : Type u} (rc : CommRingData R) (a b c d : R) :
    rc.add (rc.add a b) (rc.add c d) = rc.add (rc.add a c) (rc.add b d) :=
  (rc.addAssoc a b (rc.add c d)).trans
    ((congrArg (rc.add a) (crAddLeftComm rc b c d)).trans
      (rc.addAssoc a c (rc.add b d)).symm)

theorem crMulLeftComm {R : Type u} (rc : CommRingData R) (a b c : R) :
    rc.mul a (rc.mul b c) = rc.mul b (rc.mul a c) :=
  (rc.mulAssoc a b c).symm.trans
    ((congrArg (fun z => rc.mul z c) (rc.mulComm a b)).trans (rc.mulAssoc b a c))

theorem crMulInterchange {R : Type u} (rc : CommRingData R) (a b c d : R) :
    rc.mul (rc.mul a b) (rc.mul c d) = rc.mul (rc.mul a c) (rc.mul b d) :=
  (rc.mulAssoc a b (rc.mul c d)).trans
    ((congrArg (rc.mul a) (crMulLeftComm rc b c d)).trans
      (rc.mulAssoc a c (rc.mul b d)).symm)

theorem crNegUnique {R : Type u} (rc : CommRingData R) {a b : R}
    (h : rc.add a b = rc.zero) : b = rc.neg a :=
  rc.addLeftCancel (h.trans (rc.addRightNeg a).symm)

theorem crNegZero {R : Type u} (rc : CommRingData R) :
    rc.neg rc.zero = rc.zero :=
  (crNegUnique rc (rc.zeroAdd rc.zero)).symm

theorem crNegNeg {R : Type u} (rc : CommRingData R) (a : R) :
    rc.neg (rc.neg a) = a :=
  (crNegUnique rc (rc.addLeftNeg a)).symm

theorem crNegAdd {R : Type u} (rc : CommRingData R) (a b : R) :
    rc.neg (rc.add a b) = rc.add (rc.neg a) (rc.neg b) :=
  (crNegUnique rc <|
    (crAddInterchange rc a b (rc.neg a) (rc.neg b)).trans
      ((congr2 rc.add (rc.addRightNeg a) (rc.addRightNeg b)).trans (rc.zeroAdd rc.zero))).symm

theorem crMulNeg {R : Type u} (rc : CommRingData R) (a b : R) :
    rc.mul a (rc.neg b) = rc.neg (rc.mul a b) :=
  (rc.mulComm a (rc.neg b)).trans ((rc.negMul b a).trans (congrArg rc.neg (rc.mulComm b a)))

theorem crNegMulNeg {R : Type u} (rc : CommRingData R) (a b : R) :
    rc.mul (rc.neg a) (rc.neg b) = rc.mul a b :=
  (rc.negMul a (rc.neg b)).trans ((congrArg rc.neg (crMulNeg rc a b)).trans (crNegNeg rc (rc.mul a b)))

theorem crNegOneMul {R : Type u} (rc : CommRingData R) (a : R) :
    rc.mul (rc.neg rc.one) a = rc.neg a :=
  (rc.negMul rc.one a).trans (congrArg rc.neg (rc.oneMul a))

theorem crMulNegOne {R : Type u} (rc : CommRingData R) (a : R) :
    rc.mul a (rc.neg rc.one) = rc.neg a :=
  (rc.mulComm a (rc.neg rc.one)).trans (crNegOneMul rc a)

theorem crSubEqZeroIff {R : Type u} (rc : CommRingData R) (a b : R) :
    rc.sub a b = rc.zero ↔ a = b :=
  ⟨fun h =>
    have h1 : rc.add (rc.add a (rc.neg b)) b = rc.add rc.zero b := congrArg (fun z => rc.add z b) h
    have hL : rc.add (rc.add a (rc.neg b)) b = a :=
      (rc.addAssoc a (rc.neg b) b).trans ((congrArg (rc.add a) (rc.addLeftNeg b)).trans (rc.addZero a))
    hL.symm.trans (h1.trans (rc.zeroAdd b)),
   fun h => (congrArg (fun z => rc.add z (rc.neg b)) h).trans (rc.addRightNeg b)⟩

/-- Integral domain predicate over a constructive `CommRingData`. -/
def IsDomain {R : Type u} (rc : CommRingData R) : Prop :=
  rc.one ≠ rc.zero ∧ ∀ a b : R, rc.mul a b = rc.zero → a = rc.zero ∨ b = rc.zero

/-- Witness that a commutative ring has nonzero zero divisors. -/
def HasZeroDivisors {R : Type u} (rc : CommRingData R) : Prop :=
  ∃ a b : R, a ≠ rc.zero ∧ b ≠ rc.zero ∧ rc.mul a b = rc.zero

theorem notDomainOfZeroDivisors {R : Type u} {rc : CommRingData R}
    (h : HasZeroDivisors rc) : ¬ IsDomain rc :=
  fun hDom =>
    match h with
    | ⟨a, b, ha, hb, hMul⟩ =>
      match hDom.2 a b hMul with
      | .inl hA => ha hA
      | .inr hB => hb hB

theorem domainMulLeftCancel {R : Type u} {rc : CommRingData R} (hDom : IsDomain rc)
    {a b c : R} (hc : c ≠ rc.zero) (h : rc.mul c a = rc.mul c b) : a = b :=
  have hSub : rc.mul c (rc.sub a b) = rc.zero :=
    (rc.leftDistrib c a (rc.neg b)).trans
      ((congrArg (rc.add (rc.mul c a)) (crMulNeg rc c b)).trans ((crSubEqZeroIff rc _ _).mpr h))
  match hDom.2 c (rc.sub a b) hSub with
  | .inl hC => False.elim (hc hC)
  | .inr hAB => (crSubEqZeroIff rc a b).mp hAB

theorem domainMulRightCancel {R : Type u} {rc : CommRingData R} (hDom : IsDomain rc)
    {a b c : R} (hc : c ≠ rc.zero) (h : rc.mul a c = rc.mul b c) : a = b :=
  domainMulLeftCancel hDom hc ((rc.mulComm c a).trans (h.trans (rc.mulComm b c)))

/-- Explicit `Init`-only ring homomorphism between two `CommRingData` structures. -/
structure RingHom {R : Type u} {S : Type v} (rc : CommRingData R) (sc : CommRingData S) where
  toFun : R → S
  mapZero : toFun rc.zero = sc.zero
  mapOne : toFun rc.one = sc.one
  mapAdd : ∀ a b, toFun (rc.add a b) = sc.add (toFun a) (toFun b)
  mapNeg : ∀ a, toFun (rc.neg a) = sc.neg (toFun a)
  mapMul : ∀ a b, toFun (rc.mul a b) = sc.mul (toFun a) (toFun b)

/-- Constructive strictly ordered commutative ring record (zero `Classical.choice`, zero `propext`). -/
structure OrderedRingData (R : Type u) where
  ring : CommRingData R
  oneNeZero : ring.one ≠ ring.zero
  lt : R → R → Prop
  ltIrrefl : ∀ a, ¬ lt a a
  ltTrans : ∀ {a b c}, lt a b → lt b c → lt a c
  ltTrichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  addLtAddLeft : ∀ c {a b}, lt a b → lt (ring.add c a) (ring.add c b)
  mulPos : ∀ {a b}, lt ring.zero a → lt ring.zero b → lt ring.zero (ring.mul a b)

theorem ordAddLtAddRight {R : Type u} (ord : OrderedRingData R) (c : R) {a b : R}
    (h : ord.lt a b) : ord.lt (ord.ring.add a c) (ord.ring.add b c) :=
  Eq.subst (motive := fun x => ord.lt x (ord.ring.add b c)) (ord.ring.addComm c a) <|
    Eq.subst (motive := fun y => ord.lt (ord.ring.add c a) y) (ord.ring.addComm c b) <|
      ord.addLtAddLeft c h

theorem ordZeroLtNegOfLtZero {R : Type u} (ord : OrderedRingData R) {a : R}
    (h : ord.lt a ord.ring.zero) : ord.lt ord.ring.zero (ord.ring.neg a) :=
  have h1 := ord.addLtAddLeft (ord.ring.neg a) h
  Eq.subst (motive := fun x => ord.lt x (ord.ring.neg a)) (ord.ring.addLeftNeg a) <|
    Eq.subst (motive := fun y => ord.lt (ord.ring.add (ord.ring.neg a) a) y)
      (ord.ring.addZero (ord.ring.neg a)) h1

theorem ordLtZeroOfZeroLtNeg {R : Type u} (ord : OrderedRingData R) {a : R}
    (h : ord.lt ord.ring.zero (ord.ring.neg a)) : ord.lt a ord.ring.zero :=
  have h1 := ord.addLtAddLeft a h
  Eq.subst (motive := fun x => ord.lt x ord.ring.zero) (ord.ring.addZero a) <|
    Eq.subst (motive := fun y => ord.lt (ord.ring.add a ord.ring.zero) y)
      (ord.ring.addRightNeg a) h1

theorem ordZeroLtSqOfNeZero {R : Type u} (ord : OrderedRingData R) {a : R}
    (ha : a ≠ ord.ring.zero) : ord.lt ord.ring.zero (ord.ring.mul a a) :=
  match ord.ltTrichotomy a ord.ring.zero with
  | .inl hNeg =>
    have hPos : ord.lt ord.ring.zero (ord.ring.neg a) := ordZeroLtNegOfLtZero ord hNeg
    Eq.subst (motive := ord.lt ord.ring.zero) (crNegMulNeg ord.ring a a) (ord.mulPos hPos hPos)
  | .inr (.inl h0) => False.elim (ha h0)
  | .inr (.inr hPos) => ord.mulPos hPos hPos

theorem ordZeroLtOne {R : Type u} (ord : OrderedRingData R) :
    ord.lt ord.ring.zero ord.ring.one :=
  Eq.subst (motive := ord.lt ord.ring.zero) (ord.ring.oneMul ord.ring.one)
    (ordZeroLtSqOfNeZero ord ord.oneNeZero)

theorem ordAddPos {R : Type u} (ord : OrderedRingData R) {a b : R}
    (ha : ord.lt ord.ring.zero a) (hb : ord.lt ord.ring.zero b) :
    ord.lt ord.ring.zero (ord.ring.add a b) :=
  ord.ltTrans ha
    (Eq.subst (motive := fun x => ord.lt x (ord.ring.add a b)) (ord.ring.addZero a)
      (ord.addLtAddLeft a hb))

theorem ordZeroLtAddOfPosNonneg {R : Type u} (ord : OrderedRingData R) {a b : R}
    (ha : ord.lt ord.ring.zero a) (hb : ord.lt ord.ring.zero b ∨ b = ord.ring.zero) :
    ord.lt ord.ring.zero (ord.ring.add a b) :=
  match hb with
  | .inl hPos => ordAddPos ord ha hPos
  | .inr h0 =>
    Eq.subst (motive := ord.lt ord.ring.zero)
      ((congrArg (ord.ring.add a) h0).trans (ord.ring.addZero a)).symm ha

theorem ordSqNonneg {R : Type u} (ord : OrderedRingData R) (a : R) :
    ord.lt ord.ring.zero (ord.ring.mul a a) ∨ ord.ring.mul a a = ord.ring.zero :=
  match ord.ltTrichotomy a ord.ring.zero with
  | .inl hNeg =>
    have hPos := ordZeroLtNegOfLtZero ord hNeg
    .inl (Eq.subst (motive := ord.lt ord.ring.zero) (crNegMulNeg ord.ring a a) (ord.mulPos hPos hPos))
  | .inr (.inl h0) =>
    .inr ((congrArg (fun x => ord.ring.mul x a) h0).trans (ord.ring.zeroMul a))
  | .inr (.inr hPos) => .inl (ord.mulPos hPos hPos)

theorem ordTwoNeZero {R : Type u} (ord : OrderedRingData R) :
    ord.ring.add ord.ring.one ord.ring.one ≠ ord.ring.zero :=
  fun hEq =>
    ord.ltIrrefl ord.ring.zero
      (Eq.subst (motive := ord.lt ord.ring.zero) hEq
        (ordAddPos ord (ordZeroLtOne ord) (ordZeroLtOne ord)))

theorem ordIsDomain {R : Type u} (ord : OrderedRingData R) : IsDomain ord.ring :=
  ⟨ord.oneNeZero, fun a b hMul =>
    match ord.ltTrichotomy a ord.ring.zero, ord.ltTrichotomy b ord.ring.zero with
    | .inr (.inl ha), _ => .inl ha
    | _, .inr (.inl hb) => .inr hb
    | .inr (.inr ha), .inr (.inr hb) =>
      False.elim (ord.ltIrrefl ord.ring.zero
        (Eq.subst (motive := ord.lt ord.ring.zero) hMul (ord.mulPos ha hb)))
    | .inl ha, .inl hb =>
      have hPos := ord.mulPos (ordZeroLtNegOfLtZero ord ha) (ordZeroLtNegOfLtZero ord hb)
      False.elim (ord.ltIrrefl ord.ring.zero
        (Eq.subst (motive := ord.lt ord.ring.zero)
          ((crNegMulNeg ord.ring a b).trans hMul) hPos))
    | .inl ha, .inr (.inr hb) =>
      have hPos := ord.mulPos (ordZeroLtNegOfLtZero ord ha) hb
      False.elim (ord.ltIrrefl ord.ring.zero
        (Eq.subst (motive := ord.lt ord.ring.zero)
          ((ord.ring.negMul a b).trans ((congrArg ord.ring.neg hMul).trans (crNegZero ord.ring))) hPos))
    | .inr (.inr ha), .inl hb =>
      have hPos := ord.mulPos ha (ordZeroLtNegOfLtZero ord hb)
      False.elim (ord.ltIrrefl ord.ring.zero
        (Eq.subst (motive := ord.lt ord.ring.zero)
          ((crMulNeg ord.ring a b).trans ((congrArg ord.ring.neg hMul).trans (crNegZero ord.ring))) hPos))⟩

/-! ## §1. Canonical Signed Integers `Signed A` over any `InitialUnfolding A` -/

/-- Canonical normal-form signed integers over any Lawvere `InitialUnfolding A`:
`pos p` represents `+(step p)` and `neg p` represents `-(step p)` (unique normal form, zero `Quot`). -/
inductive Signed (A : Type u) : Type u where
  | zero : Signed A
  | pos (pred : A) : Signed A
  | neg (pred : A) : Signed A

private def signedIsZeroProp {A : Type u} : Signed A → Prop
  | .zero => True
  | .pos _ => False
  | .neg _ => False

private def signedIsPosProp {A : Type u} : Signed A → Prop
  | .zero => False
  | .pos _ => True
  | .neg _ => False

private def signedIsNegProp {A : Type u} : Signed A → Prop
  | .zero => False
  | .pos _ => False
  | .neg _ => True

theorem signedZeroNePos {A : Type u} (p : A) : Signed.zero ≠ Signed.pos p :=
  fun h => Eq.subst (motive := signedIsZeroProp) h trivial

theorem signedZeroNeNeg {A : Type u} (p : A) : Signed.zero ≠ Signed.neg p :=
  fun h => Eq.subst (motive := signedIsZeroProp) h trivial

theorem signedPosNeZero {A : Type u} (p : A) : Signed.pos p ≠ Signed.zero :=
  fun h => signedZeroNePos p h.symm

theorem signedNegNeZero {A : Type u} (p : A) : Signed.neg p ≠ Signed.zero :=
  fun h => signedZeroNeNeg p h.symm

theorem signedPosNeNeg {A : Type u} (p q : A) : Signed.pos p ≠ Signed.neg q :=
  fun h => Eq.subst (motive := signedIsPosProp) h trivial

theorem signedNegNePos {A : Type u} (p q : A) : Signed.neg p ≠ Signed.pos q :=
  fun h => signedPosNeNeg q p h.symm

theorem signedPosInj {A : Type u} {p q : A} (h : Signed.pos p = Signed.pos q) : p = q :=
  let unwrap : Signed A → A
    | .zero => p
    | .pos a => a
    | .neg _ => p
  congrArg unwrap h

theorem signedNegInj {A : Type u} {p q : A} (h : Signed.neg p = Signed.neg q) : p = q :=
  let unwrap : Signed A → A
    | .zero => p
    | .pos _ => p
    | .neg a => a
  congrArg unwrap h

/-- Zero in `Signed A`. -/
def signedZero {A : Type u} : Signed A := .zero

/-- Unit `+1` in `Signed A`. -/
def signedOne {A : Type u} (N : InitialUnfolding A) : Signed A := .pos N.zero

/-- Two `+2` in `Signed A`. -/
def signedTwo {A : Type u} (N : InitialUnfolding A) : Signed A := .pos N.one

/-- Exact negation in `Signed A`. -/
def signedNeg {A : Type u} : Signed A → Signed A
  | .zero => .zero
  | .pos p => .neg p
  | .neg p => .pos p

theorem signedNegInvol {A : Type u} (x : Signed A) : signedNeg (signedNeg x) = x :=
  match x with
  | .zero => rfl
  | .pos _ => rfl
  | .neg _ => rfl

/-- Embed an unsigned count `a : A` into `Signed A`. -/
def signedOfInitial {A : Type u} (N : InitialUnfolding A) (a : A) : Signed A :=
  match N.predOpt a with
  | none => .zero
  | some p => .pos p

/-- Embed `-a` into `Signed A`. -/
def signedNegOfInitial {A : Type u} (N : InitialUnfolding A) (a : A) : Signed A :=
  signedNeg (signedOfInitial N a)

/-- Positive part of a `Signed A` element. -/
def posPart {A : Type u} (N : InitialUnfolding A) : Signed A → A
  | .zero => N.zero
  | .pos p => N.step p
  | .neg _ => N.zero

/-- Negative part of a `Signed A` element. -/
def negPart {A : Type u} (N : InitialUnfolding A) : Signed A → A
  | .zero => N.zero
  | .pos _ => N.zero
  | .neg p => N.step p

/-- Canonical signed difference `p - n` in `Signed A`. -/
def signedDiff {A : Type u} (N : InitialUnfolding A) (p n : A) : Signed A :=
  match leDec N n p with
  | true => signedOfInitial N (sub N p n)
  | false => signedNegOfInitial N (sub N n p)

private theorem predOptNoneEqZero' {A : Type u} (N : InitialUnfolding A) {a : A}
    (h : N.predOpt a = none) : a = N.zero :=
  (N.reconstructPredOpt a).symm.trans (congrArg N.reconstruct h)

private theorem predOptSomeEqStep' {A : Type u} (N : InitialUnfolding A) {a p : A}
    (h : N.predOpt a = some p) : a = N.step p :=
  (N.reconstructPredOpt a).symm.trans (congrArg N.reconstruct h)

theorem signedOfInitialZero {A : Type u} (N : InitialUnfolding A) :
    signedOfInitial N N.zero = .zero :=
  congrArg (fun o => match o with | none => Signed.zero | some p => Signed.pos p) N.predOptZero

theorem signedOfInitialStep {A : Type u} (N : InitialUnfolding A) (p : A) :
    signedOfInitial N (N.step p) = .pos p :=
  congrArg (fun o => match o with | none => Signed.zero | some q => Signed.pos q) (N.predOptStep p)

theorem posPartOfInitial {A : Type u} (N : InitialUnfolding A) (a : A) :
    posPart N (signedOfInitial N a) = a :=
  match N.casesDecomp a with
  | .inl h0 =>
    Eq.subst (motive := fun w => posPart N (signedOfInitial N w) = w) h0.symm
      (congrArg (posPart N) (signedOfInitialZero N))
  | .inr ⟨p, hp⟩ =>
    Eq.subst (motive := fun w => posPart N (signedOfInitial N w) = w) hp.symm
      (congrArg (posPart N) (signedOfInitialStep N p))

theorem negPartOfInitial {A : Type u} (N : InitialUnfolding A) (a : A) :
    negPart N (signedOfInitial N a) = N.zero :=
  match N.casesDecomp a with
  | .inl h0 =>
    Eq.subst (motive := fun w => negPart N (signedOfInitial N w) = N.zero) h0.symm
      (congrArg (negPart N) (signedOfInitialZero N))
  | .inr ⟨p, hp⟩ =>
    Eq.subst (motive := fun w => negPart N (signedOfInitial N w) = N.zero) hp.symm
      (congrArg (negPart N) (signedOfInitialStep N p))

theorem posPartNeg {A : Type u} (N : InitialUnfolding A) (x : Signed A) :
    posPart N (signedNeg x) = negPart N x :=
  match x with
  | .zero => rfl
  | .pos _ => rfl
  | .neg _ => rfl

theorem negPartNeg {A : Type u} (N : InitialUnfolding A) (x : Signed A) :
    negPart N (signedNeg x) = posPart N x :=
  match x with
  | .zero => rfl
  | .pos _ => rfl
  | .neg _ => rfl

theorem signedOfInitialInj {A : Type u} (N : InitialUnfolding A) {a b : A}
    (h : signedOfInitial N a = signedOfInitial N b) : a = b :=
  (posPartOfInitial N a).symm.trans ((congrArg (posPart N) h).trans (posPartOfInitial N b))

theorem signedNegOfInitialInj {A : Type u} (N : InitialUnfolding A) {a b : A}
    (h : signedNegOfInitial N a = signedNegOfInitial N b) : a = b :=
  signedOfInitialInj N ((signedNegInvol _).symm.trans ((congrArg signedNeg h).trans (signedNegInvol _)))

theorem signedOfInitialEqNegOfInitial {A : Type u} (N : InitialUnfolding A) {a b : A}
    (h : signedOfInitial N a = signedNegOfInitial N b) : a = N.zero ∧ b = N.zero :=
  have ha : a = N.zero :=
    (posPartOfInitial N a).symm.trans
      ((congrArg (posPart N) h).trans ((posPartNeg N (signedOfInitial N b)).trans (negPartOfInitial N b)))
  have hb : b = N.zero :=
    (posPartOfInitial N b).symm.trans
      ((negPartNeg N (signedOfInitial N b)).symm.trans
        ((congrArg (negPart N) h.symm).trans (negPartOfInitial N a)))
  ⟨ha, hb⟩

/-- Fundamental balance equation: `posPart (p - n) + n = negPart (p - n) + p`. -/
theorem signedDiffPartsBal {A : Type u} (N : InitialUnfolding A) (p n : A) :
    N.add (posPart N (signedDiff N p n)) n = N.add (negPart N (signedDiff N p n)) p :=
  match hDec : leDec N n p with
  | true =>
    have hLe : N.le n p := (leDecTrueIff N n p).mp hDec
    have hBr : signedDiff N p n = signedOfInitial N (sub N p n) :=
      congrArg (fun b => match b with
        | true => signedOfInitial N (sub N p n)
        | false => signedNegOfInitial N (sub N n p)) hDec
    Eq.subst (motive := fun x => N.add (posPart N x) n = N.add (negPart N x) p) hBr.symm <|
      calc N.add (posPart N (signedOfInitial N (sub N p n))) n
          = N.add (sub N p n) n := congrArg (fun w => N.add w n) (posPartOfInitial N (sub N p n))
        _ = p := subAddCancelOfLe N hLe
        _ = N.add N.zero p := (N.addZeroLeft p).symm
        _ = N.add (negPart N (signedOfInitial N (sub N p n))) p :=
            congrArg (fun w => N.add w p) (negPartOfInitial N (sub N p n)).symm
  | false =>
    have hNotLe : ¬ N.le n p := fun h => trueNeFalse (((leDecTrueIff N n p).mpr h).symm.trans hDec)
    have hLe : N.le p n :=
      match leTotal N p n with
      | .inl h => h
      | .inr h => False.elim (hNotLe h)
    have hBr : signedDiff N p n = signedNegOfInitial N (sub N n p) :=
      congrArg (fun b => match b with
        | true => signedOfInitial N (sub N p n)
        | false => signedNegOfInitial N (sub N n p)) hDec
    Eq.subst (motive := fun x => N.add (posPart N x) n = N.add (negPart N x) p) hBr.symm <|
      calc N.add (posPart N (signedNegOfInitial N (sub N n p))) n
          = N.add N.zero n :=
            congrArg (fun w => N.add w n)
              ((posPartNeg N (signedOfInitial N (sub N n p))).trans (negPartOfInitial N (sub N n p)))
        _ = n := N.addZeroLeft n
        _ = N.add (sub N n p) p := (subAddCancelOfLe N hLe).symm
        _ = N.add (negPart N (signedNegOfInitial N (sub N n p))) p :=
            congrArg (fun w => N.add w p)
              ((negPartNeg N (signedOfInitial N (sub N n p))).trans (posPartOfInitial N (sub N n p))).symm

private theorem natAddInterchange {A : Type u} (N : InitialUnfolding A) (a b c d : A) :
    N.add (N.add a b) (N.add c d) = N.add (N.add a c) (N.add b d) :=
  N.toOrderedScaleInterchange a b c d

private theorem natAddLeftComm {A : Type u} (N : InitialUnfolding A) (a b c : A) :
    N.add a (N.add b c) = N.add b (N.add a c) :=
  N.toOrderedScale.addLeftCommOfInterchange N.toOrderedScaleInterchange a b c

private theorem natMulAddLeft {A : Type u} (N : InitialUnfolding A) (a b c : A) :
    N.mul (N.add a b) c = N.add (N.mul a c) (N.mul b c) :=
  (N.mulComm (N.add a b) c).trans
    ((N.mulAddRight c a b).trans (congr2 N.add (N.mulComm c a) (N.mulComm c b)))

private theorem natMulLeftComm {A : Type u} (N : InitialUnfolding A) (a b c : A) :
    N.mul a (N.mul b c) = N.mul b (N.mul a c) :=
  (N.mulAssoc a b c).symm.trans
    ((congrArg (fun w => N.mul w c) (N.mulComm a b)).trans (N.mulAssoc b a c))

private theorem natMulInterchange {A : Type u} (N : InitialUnfolding A) (a b c d : A) :
    N.mul (N.mul a b) (N.mul c d) = N.mul (N.mul a c) (N.mul b d) :=
  (N.mulAssoc a b (N.mul c d)).trans
    ((congrArg (N.mul a) (natMulLeftComm N b c d)).trans (N.mulAssoc a c (N.mul b d)).symm)

theorem signedDiffParts {A : Type u} (N : InitialUnfolding A) (x : Signed A) :
    signedDiff N (posPart N x) (negPart N x) = x :=
  match x with
  | .zero =>
    have hLe : leDec N N.zero N.zero = true := (leDecTrueIff N N.zero N.zero).mpr (N.leRefl N.zero)
    (congrArg (fun b => match b with
      | true => signedOfInitial N (sub N N.zero N.zero)
      | false => signedNegOfInitial N (sub N N.zero N.zero)) hLe).trans
      ((congrArg (signedOfInitial N) (subZeroRight N N.zero)).trans (signedOfInitialZero N))
  | .pos p =>
    have hLe : leDec N N.zero (N.step p) = true := (leDecTrueIff N N.zero (N.step p)).mpr (zeroLe N (N.step p))
    (congrArg (fun b => match b with
      | true => signedOfInitial N (sub N (N.step p) N.zero)
      | false => signedNegOfInitial N (sub N N.zero (N.step p))) hLe).trans
      ((congrArg (signedOfInitial N) (subZeroRight N (N.step p))).trans (signedOfInitialStep N p))
  | .neg p =>
    have hNotLe : ¬ N.le (N.step p) N.zero := notLeOfLt N (zeroLtOfNeZero N (N.stepNeZero p))
    have hLe : leDec N (N.step p) N.zero = false :=
      match hD : leDec N (N.step p) N.zero with
      | true => False.elim (hNotLe ((leDecTrueIff N (N.step p) N.zero).mp hD))
      | false => rfl
    (congrArg (fun b => match b with
      | true => signedOfInitial N (sub N N.zero (N.step p))
      | false => signedNegOfInitial N (sub N (N.step p) N.zero)) hLe).trans
      ((congrArg (signedNegOfInitial N) (subZeroRight N (N.step p))).trans
        (congrArg signedNeg (signedOfInitialStep N p)))

/-- Exact cross-equality characterization of `signedDiff`. -/
theorem signedDiffEqIff {A : Type u} (N : InitialUnfolding A) (p₁ n₁ p₂ n₂ : A) :
    signedDiff N p₁ n₁ = signedDiff N p₂ n₂ ↔ N.add p₁ n₂ = N.add p₂ n₁ :=
  ⟨fun h =>
    let x := signedDiff N p₁ n₁
    have h1 : N.add (posPart N x) n₁ = N.add (negPart N x) p₁ := signedDiffPartsBal N p₁ n₁
    have h2 : N.add (posPart N x) n₂ = N.add (negPart N x) p₂ :=
      Eq.subst (motive := fun y => N.add (posPart N y) n₂ = N.add (negPart N y) p₂) h.symm
        (signedDiffPartsBal N p₂ n₂)
    have hCancel : N.add (N.add p₁ n₂) (N.add (negPart N x) (posPart N x)) =
        N.add (N.add p₂ n₁) (N.add (negPart N x) (posPart N x)) :=
      calc N.add (N.add p₁ n₂) (N.add (negPart N x) (posPart N x))
          = N.add (N.add p₁ (negPart N x)) (N.add n₂ (posPart N x)) :=
              natAddInterchange N p₁ n₂ (negPart N x) (posPart N x)
        _ = N.add (N.add (negPart N x) p₁) (N.add (posPart N x) n₂) :=
              congr2 N.add (N.addComm p₁ (negPart N x)) (N.addComm n₂ (posPart N x))
        _ = N.add (N.add (posPart N x) n₁) (N.add (negPart N x) p₂) :=
              congr2 N.add h1.symm h2
        _ = N.add (N.add n₁ (posPart N x)) (N.add p₂ (negPart N x)) :=
              congr2 N.add (N.addComm (posPart N x) n₁) (N.addComm (negPart N x) p₂)
        _ = N.add (N.add n₁ p₂) (N.add (posPart N x) (negPart N x)) :=
              natAddInterchange N n₁ (posPart N x) p₂ (negPart N x)
        _ = N.add (N.add p₂ n₁) (N.add (negPart N x) (posPart N x)) :=
              congr2 N.add (N.addComm n₁ p₂) (N.addComm (posPart N x) (negPart N x))
    N.addEqRightCancel hCancel,
   fun hEq =>
    match h1 : leDec N n₁ p₁, h2 : leDec N n₂ p₂ with
    | true, true =>
      have hLe1 : N.le n₁ p₁ := (leDecTrueIff N n₁ p₁).mp h1
      have hLe2 : N.le n₂ p₂ := (leDecTrueIff N n₂ p₂).mp h2
      have hSubEq : N.add (sub N p₁ n₁) (N.add n₁ n₂) = N.add (sub N p₂ n₂) (N.add n₁ n₂) :=
        calc N.add (sub N p₁ n₁) (N.add n₁ n₂)
            = N.add (N.add (sub N p₁ n₁) n₁) n₂ := (N.addAssoc _ _ _).symm
          _ = N.add p₁ n₂ := congrArg (fun w => N.add w n₂) (subAddCancelOfLe N hLe1)
          _ = N.add p₂ n₁ := hEq
          _ = N.add (N.add (sub N p₂ n₂) n₂) n₁ := congrArg (fun w => N.add w n₁) (subAddCancelOfLe N hLe2).symm
          _ = N.add (sub N p₂ n₂) (N.add n₂ n₁) := N.addAssoc _ _ _
          _ = N.add (sub N p₂ n₂) (N.add n₁ n₂) := congrArg (N.add (sub N p₂ n₂)) (N.addComm n₂ n₁)
      have hDiff : sub N p₁ n₁ = sub N p₂ n₂ := N.addEqRightCancel hSubEq
      (congrArg (fun b => match b with
        | true => signedOfInitial N (sub N p₁ n₁)
        | false => signedNegOfInitial N (sub N n₁ p₁)) h1).trans
        ((congrArg (signedOfInitial N) hDiff).trans
          (congrArg (fun b => match b with
            | true => signedOfInitial N (sub N p₂ n₂)
            | false => signedNegOfInitial N (sub N n₂ p₂)) h2).symm)
    | false, false =>
      have hNLe1 : ¬ N.le n₁ p₁ := fun h => trueNeFalse (((leDecTrueIff N n₁ p₁).mpr h).symm.trans h1)
      have hNLe2 : ¬ N.le n₂ p₂ := fun h => trueNeFalse (((leDecTrueIff N n₂ p₂).mpr h).symm.trans h2)
      have hLe1 : N.le p₁ n₁ := match leTotal N p₁ n₁ with | .inl h => h | .inr h => False.elim (hNLe1 h)
      have hLe2 : N.le p₂ n₂ := match leTotal N p₂ n₂ with | .inl h => h | .inr h => False.elim (hNLe2 h)
      have hSubEq : N.add (sub N n₁ p₁) (N.add p₁ p₂) = N.add (sub N n₂ p₂) (N.add p₁ p₂) :=
        calc N.add (sub N n₁ p₁) (N.add p₁ p₂)
            = N.add (N.add (sub N n₁ p₁) p₁) p₂ := (N.addAssoc _ _ _).symm
          _ = N.add n₁ p₂ := congrArg (fun w => N.add w p₂) (subAddCancelOfLe N hLe1)
          _ = N.add p₂ n₁ := N.addComm n₁ p₂
          _ = N.add p₁ n₂ := hEq.symm
          _ = N.add n₂ p₁ := N.addComm p₁ n₂
          _ = N.add (N.add (sub N n₂ p₂) p₂) p₁ := congrArg (fun w => N.add w p₁) (subAddCancelOfLe N hLe2).symm
          _ = N.add (sub N n₂ p₂) (N.add p₂ p₁) := N.addAssoc _ _ _
          _ = N.add (sub N n₂ p₂) (N.add p₁ p₂) := congrArg (N.add (sub N n₂ p₂)) (N.addComm p₂ p₁)
      have hDiff : sub N n₁ p₁ = sub N n₂ p₂ := N.addEqRightCancel hSubEq
      (congrArg (fun b => match b with
        | true => signedOfInitial N (sub N p₁ n₁)
        | false => signedNegOfInitial N (sub N n₁ p₁)) h1).trans
        ((congrArg (signedNegOfInitial N) hDiff).trans
          (congrArg (fun b => match b with
            | true => signedOfInitial N (sub N p₂ n₂)
            | false => signedNegOfInitial N (sub N n₂ p₂)) h2).symm)
    | true, false =>
      have hLe1 : N.le n₁ p₁ := (leDecTrueIff N n₁ p₁).mp h1
      have hNLe2 : ¬ N.le n₂ p₂ := fun h => trueNeFalse (((leDecTrueIff N n₂ p₂).mpr h).symm.trans h2)
      have hLeSum : N.le (N.add n₁ n₂) (N.add p₁ n₂) := N.addLeAdd hLe1 (N.leRefl n₂)
      have hLeSum' : N.le (N.add n₁ n₂) (N.add n₁ p₂) :=
        Eq.subst (motive := N.le (N.add n₁ n₂)) (hEq.trans (N.addComm p₂ n₁)) hLeSum
      False.elim (hNLe2 (addLeCancelLeft N hLeSum'))
    | false, true =>
      have hNLe1 : ¬ N.le n₁ p₁ := fun h => trueNeFalse (((leDecTrueIff N n₁ p₁).mpr h).symm.trans h1)
      have hLe2 : N.le n₂ p₂ := (leDecTrueIff N n₂ p₂).mp h2
      have hLeSum : N.le (N.add n₂ n₁) (N.add p₂ n₁) := N.addLeAdd hLe2 (N.leRefl n₁)
      have hLeSum' : N.le (N.add n₂ n₁) (N.add n₂ p₁) :=
        Eq.subst (motive := N.le (N.add n₂ n₁)) (hEq.symm.trans (N.addComm p₁ n₂)) hLeSum
      False.elim (hNLe1 (addLeCancelLeft N hLeSum'))⟩

/-- Addition on `Signed A`. -/
def signedAdd {A : Type u} (N : InitialUnfolding A) (x y : Signed A) : Signed A :=
  signedDiff N (N.add (posPart N x) (posPart N y)) (N.add (negPart N x) (negPart N y))

/-- Subtraction on `Signed A`. -/
def signedSub {A : Type u} (N : InitialUnfolding A) (x y : Signed A) : Signed A :=
  signedAdd N x (signedNeg y)

/-- Multiplication on `Signed A`. -/
def signedMul {A : Type u} (N : InitialUnfolding A) (x y : Signed A) : Signed A :=
  signedDiff N
    (N.add (N.mul (posPart N x) (posPart N y)) (N.mul (negPart N x) (negPart N y)))
    (N.add (N.mul (posPart N x) (negPart N y)) (N.mul (negPart N x) (posPart N y)))

/-- Predecessor of `(step a) * (step b)` in `A`: `a * b + a + b`. -/
def posMulPred {A : Type u} (N : InitialUnfolding A) (a b : A) : A :=
  N.add (N.add (N.mul a b) a) b

theorem stepPosMulPred {A : Type u} (N : InitialUnfolding A) (a b : A) :
    N.step (posMulPred N a b) = N.mul (N.step a) (N.step b) :=
  calc N.step (N.add (N.add (N.mul a b) a) b)
      = N.add (N.add (N.mul a b) a) (N.step b) := (N.addStepRight _ _).symm
    _ = N.add (N.mul a b) (N.add a (N.step b)) := N.addAssoc _ _ _
    _ = N.add (N.mul a b) (N.add (N.step b) a) := congrArg (N.add (N.mul a b)) (N.addComm a (N.step b))
    _ = N.add (N.step b) (N.add (N.mul a b) a) := natAddLeftComm N _ _ _
    _ = N.add (N.step b) (N.add a (N.mul a b)) := congrArg (N.add (N.step b)) (N.addComm (N.mul a b) a)
    _ = N.add (N.step b) (N.mul a (N.step b)) := congrArg (N.add (N.step b)) (N.mulStepRight a b).symm
    _ = N.mul (N.step a) (N.step b) := (N.mulStepLeft a (N.step b)).symm

theorem signedNegDiff {A : Type u} (N : InitialUnfolding A) (p n : A) :
    signedNeg (signedDiff N p n) = signedDiff N n p :=
  (signedDiffParts N (signedNeg (signedDiff N p n))).symm.trans <|
    (congr2 (signedDiff N) (posPartNeg N _) (negPartNeg N _)).trans <|
      (signedDiffEqIff N _ _ n p).mpr ((signedDiffPartsBal N p n).symm.trans (N.addComm _ _))

theorem signedAddDiff {A : Type u} (N : InitialUnfolding A) (p₁ n₁ p₂ n₂ : A) :
    signedAdd N (signedDiff N p₁ n₁) (signedDiff N p₂ n₂) =
      signedDiff N (N.add p₁ p₂) (N.add n₁ n₂) :=
  let x := signedDiff N p₁ n₁
  let y := signedDiff N p₂ n₂
  (signedDiffEqIff N _ _ _ _).mpr <|
    calc N.add (N.add (posPart N x) (posPart N y)) (N.add n₁ n₂)
        = N.add (N.add (posPart N x) n₁) (N.add (posPart N y) n₂) := natAddInterchange N _ _ _ _
      _ = N.add (N.add (negPart N x) p₁) (N.add (negPart N y) p₂) :=
          congr2 N.add (signedDiffPartsBal N p₁ n₁) (signedDiffPartsBal N p₂ n₂)
      _ = N.add (N.add (negPart N x) (negPart N y)) (N.add p₁ p₂) := natAddInterchange N _ _ _ _
      _ = N.add (N.add p₁ p₂) (N.add (negPart N x) (negPart N y)) := N.addComm _ _

theorem signedMulDiff {A : Type u} (N : InitialUnfolding A) (p₁ n₁ p₂ n₂ : A) :
    signedMul N (signedDiff N p₁ n₁) (signedDiff N p₂ n₂) =
      signedDiff N
        (N.add (N.mul p₁ p₂) (N.mul n₁ n₂))
        (N.add (N.mul p₁ n₂) (N.mul n₁ p₂)) :=
  have stepL : ∀ (px nx py ny p n : A),
      N.add px n = N.add nx p →
      signedDiff N
        (N.add (N.mul px py) (N.mul nx ny))
        (N.add (N.mul px ny) (N.mul nx py)) =
      signedDiff N
        (N.add (N.mul p py) (N.mul n ny))
        (N.add (N.mul p ny) (N.mul n py)) :=
    fun px nx py ny p n hBal =>
      (signedDiffEqIff N _ _ _ _).mpr <|
        have hPy : N.mul (N.add px n) py = N.mul (N.add nx p) py := congrArg (fun w => N.mul w py) hBal
        have hNy : N.mul (N.add nx p) ny = N.mul (N.add px n) ny := congrArg (fun w => N.mul w ny) hBal.symm
        calc N.add (N.add (N.mul px py) (N.mul nx ny)) (N.add (N.mul p ny) (N.mul n py))
            = N.add (N.add (N.mul px py) (N.mul nx ny)) (N.add (N.mul n py) (N.mul p ny)) :=
                congrArg (N.add _) (N.addComm (N.mul p ny) (N.mul n py))
          _ = N.add (N.add (N.mul px py) (N.mul n py)) (N.add (N.mul nx ny) (N.mul p ny)) :=
                natAddInterchange N _ _ _ _
          _ = N.add (N.mul (N.add px n) py) (N.mul (N.add nx p) ny) :=
                congr2 N.add (natMulAddLeft N px n py).symm (natMulAddLeft N nx p ny).symm
          _ = N.add (N.mul (N.add nx p) py) (N.mul (N.add px n) ny) := congr2 N.add hPy hNy
          _ = N.add (N.add (N.mul nx py) (N.mul p py)) (N.add (N.mul px ny) (N.mul n ny)) :=
                congr2 N.add (natMulAddLeft N nx p py) (natMulAddLeft N px n ny)
          _ = N.add (N.add (N.mul p py) (N.mul n ny)) (N.add (N.mul px ny) (N.mul nx py)) :=
                calc N.add (N.add (N.mul nx py) (N.mul p py)) (N.add (N.mul px ny) (N.mul n ny))
                    = N.add (N.add (N.mul p py) (N.mul nx py)) (N.add (N.mul n ny) (N.mul px ny)) :=
                        congr2 N.add (N.addComm _ _) (N.addComm _ _)
                  _ = N.add (N.add (N.mul p py) (N.mul n ny)) (N.add (N.mul nx py) (N.mul px ny)) :=
                        natAddInterchange N _ _ _ _
                  _ = N.add (N.add (N.mul p py) (N.mul n ny)) (N.add (N.mul px ny) (N.mul nx py)) :=
                        congrArg (N.add _) (N.addComm _ _)
  have stepR : ∀ (p n py ny p' n' : A),
      N.add py n' = N.add ny p' →
      signedDiff N
        (N.add (N.mul p py) (N.mul n ny))
        (N.add (N.mul p ny) (N.mul n py)) =
      signedDiff N
        (N.add (N.mul p p') (N.mul n n'))
        (N.add (N.mul p n') (N.mul n p')) :=
    fun p n py ny p' n' hBal =>
      (signedDiffEqIff N _ _ _ _).mpr <|
        have hP : N.mul p (N.add py n') = N.mul p (N.add ny p') := congrArg (N.mul p) hBal
        have hN : N.mul n (N.add ny p') = N.mul n (N.add py n') := congrArg (N.mul n) hBal.symm
        calc N.add (N.add (N.mul p py) (N.mul n ny)) (N.add (N.mul p n') (N.mul n p'))
            = N.add (N.add (N.mul p py) (N.mul p n')) (N.add (N.mul n ny) (N.mul n p')) :=
                natAddInterchange N _ _ _ _
          _ = N.add (N.mul p (N.add py n')) (N.mul n (N.add ny p')) :=
                congr2 N.add (N.mulAddRight p py n').symm (N.mulAddRight n ny p').symm
          _ = N.add (N.mul p (N.add ny p')) (N.mul n (N.add py n')) := congr2 N.add hP hN
          _ = N.add (N.add (N.mul p ny) (N.mul p p')) (N.add (N.mul n py) (N.mul n n')) :=
                congr2 N.add (N.mulAddRight p ny p') (N.mulAddRight n py n')
          _ = N.add (N.add (N.mul p p') (N.mul n n')) (N.add (N.mul p ny) (N.mul n py)) :=
                (congr2 N.add (N.addComm _ _) (N.addComm _ _)).trans
                  (natAddInterchange N _ _ _ _)
  (stepL _ _ _ _ p₁ n₁ (signedDiffPartsBal N p₁ n₁)).trans
    (stepR p₁ n₁ _ _ p₂ n₂ (signedDiffPartsBal N p₂ n₂))

theorem signedAddAssoc {A : Type u} (N : InitialUnfolding A) (x y z : Signed A) :
    signedAdd N (signedAdd N x y) z = signedAdd N x (signedAdd N y z) :=
  let h := fun w => signedDiffParts N w
  calc signedAdd N (signedAdd N x y) z
      = signedAdd N (signedAdd N (signedDiff N (posPart N x) (negPart N x))
          (signedDiff N (posPart N y) (negPart N y)))
          (signedDiff N (posPart N z) (negPart N z)) := by
          rw [h x, h y, h z]
    _ = signedDiff N (N.add (N.add (posPart N x) (posPart N y)) (posPart N z))
          (N.add (N.add (negPart N x) (negPart N y)) (negPart N z)) := by
          rw [signedAddDiff, signedAddDiff]
    _ = signedDiff N (N.add (posPart N x) (N.add (posPart N y) (posPart N z)))
          (N.add (negPart N x) (N.add (negPart N y) (negPart N z))) :=
          congr2 (signedDiff N) (N.addAssoc _ _ _) (N.addAssoc _ _ _)
    _ = signedAdd N (signedDiff N (posPart N x) (negPart N x))
          (signedAdd N (signedDiff N (posPart N y) (negPart N y))
            (signedDiff N (posPart N z) (negPart N z))) := by
          rw [signedAddDiff, signedAddDiff]
    _ = signedAdd N x (signedAdd N y z) := by
          rw [h x, h y, h z]

theorem signedAddComm {A : Type u} (N : InitialUnfolding A) (x y : Signed A) :
    signedAdd N x y = signedAdd N y x :=
  congr2 (signedDiff N) (N.addComm _ _) (N.addComm _ _)

theorem signedZeroAdd {A : Type u} (N : InitialUnfolding A) (x : Signed A) :
    signedAdd N .zero x = x :=
  (congr2 (signedDiff N) (N.addZeroLeft _) (N.addZeroLeft _)).trans (signedDiffParts N x)

theorem signedAddLeftNeg {A : Type u} (N : InitialUnfolding A) (x : Signed A) :
    signedAdd N (signedNeg x) x = .zero :=
  have hEq : N.add (N.add (posPart N (signedNeg x)) (posPart N x)) N.zero =
      N.add N.zero (N.add (negPart N (signedNeg x)) (negPart N x)) :=
    calc N.add (N.add (posPart N (signedNeg x)) (posPart N x)) N.zero
        = N.add (negPart N x) (posPart N x) :=
            (N.addZeroRight _).trans (congrArg (fun w => N.add w (posPart N x)) (posPartNeg N x))
      _ = N.add (posPart N x) (negPart N x) := N.addComm _ _
      _ = N.add N.zero (N.add (negPart N (signedNeg x)) (negPart N x)) :=
            (N.addZeroLeft _).symm.trans
              (congrArg (fun w => N.add N.zero (N.add w (negPart N x))) (negPartNeg N x).symm)
  ((signedDiffEqIff N _ _ N.zero N.zero).mpr hEq).trans
    ((signedDiffParts N .zero).symm ▸ rfl)

theorem signedMulComm {A : Type u} (N : InitialUnfolding A) (x y : Signed A) :
    signedMul N x y = signedMul N y x :=
  congr2 (signedDiff N)
    (congr2 N.add (N.mulComm _ _) (N.mulComm _ _))
    ((congr2 N.add (N.mulComm _ _) (N.mulComm _ _)).trans (N.addComm _ _))

theorem signedOneMul {A : Type u} (N : InitialUnfolding A) (x : Signed A) :
    signedMul N (signedOne N) x = x :=
  have hp : N.add (N.mul N.one (posPart N x)) (N.mul N.zero (negPart N x)) = posPart N x :=
    (congr2 N.add (N.mulOneLeft _) (N.mulZeroLeft _)).trans (N.addZeroRight _)
  have hn : N.add (N.mul N.one (negPart N x)) (N.mul N.zero (posPart N x)) = negPart N x :=
    (congr2 N.add (N.mulOneLeft _) (N.mulZeroLeft _)).trans (N.addZeroRight _)
  (congr2 (signedDiff N) hp hn).trans (signedDiffParts N x)

theorem signedMulAssoc {A : Type u} (N : InitialUnfolding A) (x y z : Signed A) :
    signedMul N (signedMul N x y) z = signedMul N x (signedMul N y z) :=
  let px := posPart N x; let nx := negPart N x
  let py := posPart N y; let ny := negPart N y
  let pz := posPart N z; let nz := negPart N z
  have expandL :
      N.add (N.mul (N.add (N.mul px py) (N.mul nx ny)) pz)
            (N.mul (N.add (N.mul px ny) (N.mul nx py)) nz) =
      N.add (N.add (N.mul px (N.mul py pz)) (N.mul px (N.mul ny nz)))
            (N.add (N.mul nx (N.mul py nz)) (N.mul nx (N.mul ny pz))) :=
    calc _
        = N.add (N.add (N.mul (N.mul px py) pz) (N.mul (N.mul nx ny) pz))
                (N.add (N.mul (N.mul px ny) nz) (N.mul (N.mul nx py) nz)) :=
            congr2 N.add (natMulAddLeft N _ _ _) (natMulAddLeft N _ _ _)
      _ = N.add (N.add (N.mul px (N.mul py pz)) (N.mul nx (N.mul ny pz)))
                (N.add (N.mul px (N.mul ny nz)) (N.mul nx (N.mul py nz))) :=
            congr2 N.add
              (congr2 N.add (N.mulAssoc _ _ _) (N.mulAssoc _ _ _))
              (congr2 N.add (N.mulAssoc _ _ _) (N.mulAssoc _ _ _))
      _ = N.add (N.add (N.mul px (N.mul py pz)) (N.mul px (N.mul ny nz)))
                (N.add (N.mul nx (N.mul ny pz)) (N.mul nx (N.mul py nz))) :=
            natAddInterchange N _ _ _ _
      _ = _ := congrArg (N.add _) (N.addComm _ _)
  have expandR :
      N.add (N.mul (N.add (N.mul px py) (N.mul nx ny)) nz)
            (N.mul (N.add (N.mul px ny) (N.mul nx py)) pz) =
      N.add (N.add (N.mul px (N.mul py nz)) (N.mul px (N.mul ny pz)))
            (N.add (N.mul nx (N.mul py pz)) (N.mul nx (N.mul ny nz))) :=
    calc _
        = N.add (N.add (N.mul (N.mul px py) nz) (N.mul (N.mul nx ny) nz))
                (N.add (N.mul (N.mul px ny) pz) (N.mul (N.mul nx py) pz)) :=
            congr2 N.add (natMulAddLeft N _ _ _) (natMulAddLeft N _ _ _)
      _ = N.add (N.add (N.mul px (N.mul py nz)) (N.mul nx (N.mul ny nz)))
                (N.add (N.mul px (N.mul ny pz)) (N.mul nx (N.mul py pz))) :=
            congr2 N.add
              (congr2 N.add (N.mulAssoc _ _ _) (N.mulAssoc _ _ _))
              (congr2 N.add (N.mulAssoc _ _ _) (N.mulAssoc _ _ _))
      _ = N.add (N.add (N.mul px (N.mul py nz)) (N.mul px (N.mul ny pz)))
                (N.add (N.mul nx (N.mul ny nz)) (N.mul nx (N.mul py pz))) :=
            natAddInterchange N _ _ _ _
      _ = _ := congrArg (N.add _) (N.addComm _ _)
  have foldP :
      N.add (N.mul px (N.add (N.mul py pz) (N.mul ny nz)))
            (N.mul nx (N.add (N.mul py nz) (N.mul ny pz))) =
      N.add (N.add (N.mul px (N.mul py pz)) (N.mul px (N.mul ny nz)))
            (N.add (N.mul nx (N.mul py nz)) (N.mul nx (N.mul ny pz))) :=
    congr2 N.add (N.mulAddRight _ _ _) (N.mulAddRight _ _ _)
  have foldN :
      N.add (N.mul px (N.add (N.mul py nz) (N.mul ny pz)))
            (N.mul nx (N.add (N.mul py pz) (N.mul ny nz))) =
      N.add (N.add (N.mul px (N.mul py nz)) (N.mul px (N.mul ny pz)))
            (N.add (N.mul nx (N.mul py pz)) (N.mul nx (N.mul ny nz))) :=
    congr2 N.add (N.mulAddRight _ _ _) (N.mulAddRight _ _ _)
  have lhsEq : signedMul N (signedMul N x y) z =
      signedDiff N
        (N.add (N.add (N.mul px (N.mul py pz)) (N.mul px (N.mul ny nz)))
               (N.add (N.mul nx (N.mul py nz)) (N.mul nx (N.mul ny pz))))
        (N.add (N.add (N.mul px (N.mul py nz)) (N.mul px (N.mul ny pz)))
               (N.add (N.mul nx (N.mul py pz)) (N.mul nx (N.mul ny nz)))) :=
    calc signedMul N (signedMul N x y) z
        = signedMul N (signedDiff N (N.add (N.mul px py) (N.mul nx ny)) (N.add (N.mul px ny) (N.mul nx py)))
            (signedDiff N pz nz) := congrArg (signedMul N _) (signedDiffParts N z).symm
      _ = signedDiff N
            (N.add (N.mul (N.add (N.mul px py) (N.mul nx ny)) pz)
                   (N.mul (N.add (N.mul px ny) (N.mul nx py)) nz))
            (N.add (N.mul (N.add (N.mul px py) (N.mul nx ny)) nz)
                   (N.mul (N.add (N.mul px ny) (N.mul nx py)) pz)) := signedMulDiff N _ _ _ _
      _ = _ := congr2 (signedDiff N) expandL expandR
  have rhsEq : signedMul N x (signedMul N y z) =
      signedDiff N
        (N.add (N.add (N.mul px (N.mul py pz)) (N.mul px (N.mul ny nz)))
               (N.add (N.mul nx (N.mul py nz)) (N.mul nx (N.mul ny pz))))
        (N.add (N.add (N.mul px (N.mul py nz)) (N.mul px (N.mul ny pz)))
               (N.add (N.mul nx (N.mul py pz)) (N.mul nx (N.mul ny nz)))) :=
    calc signedMul N x (signedMul N y z)
        = signedMul N (signedDiff N px nx)
            (signedDiff N (N.add (N.mul py pz) (N.mul ny nz)) (N.add (N.mul py nz) (N.mul ny pz))) :=
            congrArg (fun w => signedMul N w _) (signedDiffParts N x).symm
      _ = signedDiff N
            (N.add (N.mul px (N.add (N.mul py pz) (N.mul ny nz)))
                   (N.mul nx (N.add (N.mul py nz) (N.mul ny pz))))
            (N.add (N.mul px (N.add (N.mul py nz) (N.mul ny pz)))
                   (N.mul nx (N.add (N.mul py pz) (N.mul ny nz)))) := signedMulDiff N _ _ _ _
      _ = _ := congr2 (signedDiff N) foldP foldN
  lhsEq.trans rhsEq.symm

theorem signedLeftDistrib {A : Type u} (N : InitialUnfolding A) (x y z : Signed A) :
    signedMul N x (signedAdd N y z) = signedAdd N (signedMul N x y) (signedMul N x z) :=
  let px := posPart N x; let nx := negPart N x
  let py := posPart N y; let ny := negPart N y
  let pz := posPart N z; let nz := negPart N z
  have lhsEq : signedMul N x (signedAdd N y z) =
      signedDiff N
        (N.add (N.add (N.mul px py) (N.mul nx ny)) (N.add (N.mul px pz) (N.mul nx nz)))
        (N.add (N.add (N.mul px ny) (N.mul nx py)) (N.add (N.mul px nz) (N.mul nx pz))) :=
    calc signedMul N x (signedAdd N y z)
        = signedMul N (signedDiff N px nx) (signedDiff N (N.add py pz) (N.add ny nz)) :=
            congrArg (fun w => signedMul N w _) (signedDiffParts N x).symm
      _ = signedDiff N
            (N.add (N.mul px (N.add py pz)) (N.mul nx (N.add ny nz)))
            (N.add (N.mul px (N.add ny nz)) (N.mul nx (N.add py pz))) := signedMulDiff N _ _ _ _
      _ = signedDiff N
            (N.add (N.add (N.mul px py) (N.mul px pz)) (N.add (N.mul nx ny) (N.mul nx nz)))
            (N.add (N.add (N.mul px ny) (N.mul px nz)) (N.add (N.mul nx py) (N.mul nx pz))) :=
            congr2 (signedDiff N)
              (congr2 N.add (N.mulAddRight _ _ _) (N.mulAddRight _ _ _))
              (congr2 N.add (N.mulAddRight _ _ _) (N.mulAddRight _ _ _))
      _ = _ := congr2 (signedDiff N) (natAddInterchange N _ _ _ _) (natAddInterchange N _ _ _ _)
  lhsEq.trans (signedAddDiff N _ _ _ _).symm

/-- Canonical constructive commutative ring on `Signed A`. -/
def signedCommRing {A : Type u} (N : InitialUnfolding A) : CommRingData (Signed A) where
  zero := .zero
  one := signedOne N
  add := signedAdd N
  neg := signedNeg
  mul := signedMul N
  addAssoc := signedAddAssoc N
  addComm := signedAddComm N
  zeroAdd := signedZeroAdd N
  addLeftNeg := signedAddLeftNeg N
  mulAssoc := signedMulAssoc N
  mulComm := signedMulComm N
  oneMul := signedOneMul N
  leftDistrib := signedLeftDistrib N

/-- Exact multiplication rules on `Signed A` constructors. -/
theorem signedMulPosPos {A : Type u} (N : InitialUnfolding A) (a b : A) :
    signedMul N (.pos a) (.pos b) = .pos (posMulPred N a b) :=
  have hp : N.add (N.mul (N.step a) (N.step b)) (N.mul N.zero N.zero) = N.step (posMulPred N a b) :=
    (congrArg (N.add _) (N.mulZeroLeft N.zero)).trans ((N.addZeroRight _).trans (stepPosMulPred N a b).symm)
  have hn : N.add (N.mul (N.step a) N.zero) (N.mul N.zero (N.step b)) = N.zero :=
    (congr2 N.add (N.mulZeroRight _) (N.mulZeroLeft _)).trans (N.addZeroRight N.zero)
  (congr2 (signedDiff N) hp hn).trans (signedDiffParts N (.pos (posMulPred N a b)))

theorem signedMulPosNeg {A : Type u} (N : InitialUnfolding A) (a b : A) :
    signedMul N (.pos a) (.neg b) = .neg (posMulPred N a b) :=
  have h := signedMulPosPos N a b
  have hNeg : signedMul N (.pos a) (signedNeg (.pos b)) = signedNeg (signedMul N (.pos a) (.pos b)) :=
    crMulNeg (signedCommRing N) (.pos a) (.pos b)
  hNeg.trans (congrArg signedNeg h)

theorem signedMulNegPos {A : Type u} (N : InitialUnfolding A) (a b : A) :
    signedMul N (.neg a) (.pos b) = .neg (posMulPred N a b) :=
  (signedMulComm N (.neg a) (.pos b)).trans <|
    (signedMulPosNeg N b a).trans <|
      congrArg Signed.neg <|
        calc posMulPred N b a
            = N.add (N.add (N.mul a b) b) a :=
                congrArg (fun w => N.add (N.add w b) a) (N.mulComm b a)
          _ = N.add (N.mul a b) (N.add b a) := N.addAssoc _ _ _
          _ = N.add (N.mul a b) (N.add a b) := congrArg (N.add _) (N.addComm b a)
          _ = posMulPred N a b := (N.addAssoc _ _ _).symm

theorem signedMulNegNeg {A : Type u} (N : InitialUnfolding A) (a b : A) :
    signedMul N (.neg a) (.neg b) = .pos (posMulPred N a b) :=
  (crNegMulNeg (signedCommRing N) (.pos a) (.pos b)).trans (signedMulPosPos N a b)

/-- Strict order on `Signed A`: `x < y ↔ x⁺ + y⁻ < y⁺ + x⁻`. -/
def signedLt {A : Type u} (N : InitialUnfolding A) (x y : Signed A) : Prop :=
  lt N (N.add (posPart N x) (negPart N y)) (N.add (posPart N y) (negPart N x))

private theorem ltAddCancelRight {A : Type u} (N : InitialUnfolding A) {a b c : A}
    (h : lt N (N.add a c) (N.add b c)) : lt N a b :=
  addLeCancelRight N (c := c)
    (Eq.subst (motive := fun w => N.le w (N.add b c)) (N.addStepLeft a c).symm h)

theorem signedLtDiffIff {A : Type u} (N : InitialUnfolding A) (p₁ n₁ p₂ n₂ : A) :
    signedLt N (signedDiff N p₁ n₁) (signedDiff N p₂ n₂) ↔ lt N (N.add p₁ n₂) (N.add p₂ n₁) :=
  let x := signedDiff N p₁ n₁
  let y := signedDiff N p₂ n₂
  have hBal1 := signedDiffPartsBal N p₁ n₁
  have hBal2 := signedDiffPartsBal N p₂ n₂
  have hL : N.add (N.add (posPart N x) (negPart N y)) (N.add n₁ p₂) =
      N.add (N.add p₁ n₂) (N.add (negPart N x) (posPart N y)) :=
    calc N.add (N.add (posPart N x) (negPart N y)) (N.add n₁ p₂)
        = N.add (N.add (posPart N x) n₁) (N.add (negPart N y) p₂) := natAddInterchange N _ _ _ _
      _ = N.add (N.add (negPart N x) p₁) (N.add (posPart N y) n₂) := congr2 N.add hBal1 hBal2.symm
      _ = N.add (N.add (negPart N x) (posPart N y)) (N.add p₁ n₂) := natAddInterchange N _ _ _ _
      _ = N.add (N.add p₁ n₂) (N.add (negPart N x) (posPart N y)) := N.addComm _ _
  have hR : N.add (N.add (posPart N y) (negPart N x)) (N.add n₁ p₂) =
      N.add (N.add p₂ n₁) (N.add (negPart N x) (posPart N y)) :=
    calc N.add (N.add (posPart N y) (negPart N x)) (N.add n₁ p₂)
        = N.add (N.add (negPart N x) (posPart N y)) (N.add p₂ n₁) :=
            congr2 N.add (N.addComm _ _) (N.addComm _ _)
      _ = N.add (N.add p₂ n₁) (N.add (negPart N x) (posPart N y)) := N.addComm _ _
  ⟨fun h =>
    have h1 := addLtAddRight N (N.add n₁ p₂) h
    have h2 : lt N (N.add (N.add p₁ n₂) (N.add (negPart N x) (posPart N y)))
                   (N.add (N.add p₂ n₁) (N.add (negPart N x) (posPart N y))) :=
      Eq.subst (motive := fun w => lt N w _) hL (Eq.subst (motive := lt N _) hR h1)
    ltAddCancelRight N h2,
   fun h =>
    have h1 := addLtAddRight N (N.add (negPart N x) (posPart N y)) h
    have h2 : lt N (N.add (N.add (posPart N x) (negPart N y)) (N.add n₁ p₂))
                   (N.add (N.add (posPart N y) (negPart N x)) (N.add n₁ p₂)) :=
      Eq.subst (motive := fun w => lt N w _) hL.symm (Eq.subst (motive := lt N _) hR.symm h1)
    ltAddCancelRight N h2⟩

theorem signedLtIrrefl {A : Type u} (N : InitialUnfolding A) (x : Signed A) :
    ¬ signedLt N x x :=
  ltIrrefl N _

theorem signedLtTrans {A : Type u} (N : InitialUnfolding A) {x y z : Signed A}
    (h1 : signedLt N x y) (h2 : signedLt N y z) : signedLt N x z :=
  let px := posPart N x; let nx := negPart N x
  let py := posPart N y; let ny := negPart N y
  let pz := posPart N z; let nz := negPart N z
  have hSum : lt N (N.add (N.add px ny) (N.add py nz)) (N.add (N.add py nx) (N.add pz ny)) :=
    ltTrans N (addLtAddRight N (N.add py nz) h1) (addLtAddLeft N (N.add py nx) h2)
  have hRearrL : N.add (N.add px ny) (N.add py nz) = N.add (N.add px nz) (N.add py ny) :=
    calc N.add (N.add px ny) (N.add py nz)
        = N.add (N.add px py) (N.add ny nz) := natAddInterchange N px ny py nz
      _ = N.add (N.add px py) (N.add nz ny) := congrArg (N.add _) (N.addComm ny nz)
      _ = N.add (N.add px nz) (N.add py ny) := natAddInterchange N px py nz ny
  have hRearrR : N.add (N.add py nx) (N.add pz ny) = N.add (N.add pz nx) (N.add py ny) :=
    calc N.add (N.add py nx) (N.add pz ny)
        = N.add (N.add py pz) (N.add nx ny) := natAddInterchange N py nx pz ny
      _ = N.add (N.add pz py) (N.add ny nx) := congr2 N.add (N.addComm py pz) (N.addComm nx ny)
      _ = N.add (N.add pz ny) (N.add py nx) := natAddInterchange N pz py ny nx
      _ = N.add (N.add pz ny) (N.add nx py) := congrArg (N.add _) (N.addComm py nx)
      _ = N.add (N.add pz nx) (N.add ny py) := natAddInterchange N pz ny nx py
      _ = N.add (N.add pz nx) (N.add py ny) := congrArg (N.add _) (N.addComm ny py)
  have hLt' : lt N (N.add (N.add px nz) (N.add py ny)) (N.add (N.add pz nx) (N.add py ny)) :=
    Eq.subst (motive := fun w => lt N w _) hRearrL (Eq.subst (motive := lt N _) hRearrR hSum)
  ltAddCancelRight N hLt'

theorem signedLtTrichotomy {A : Type u} (N : InitialUnfolding A) (x y : Signed A) :
    signedLt N x y ∨ x = y ∨ signedLt N y x :=
  match ltTrichotomy N (N.add (posPart N x) (negPart N y)) (N.add (posPart N y) (negPart N x)) with
  | .inl hLt => .inl hLt
  | .inr (.inl hEq) =>
    .inr (.inl ((signedDiffParts N x).symm.trans
      (((signedDiffEqIff N _ _ _ _).mpr hEq).trans (signedDiffParts N y))))
  | .inr (.inr hGt) => .inr (.inr hGt)

theorem signedAddLtAddLeft {A : Type u} (N : InitialUnfolding A) (c : Signed A) {x y : Signed A}
    (h : signedLt N x y) : signedLt N (signedAdd N c x) (signedAdd N c y) :=
  let pc := posPart N c; let nc := negPart N c
  let px := posPart N x; let nx := negPart N x
  let py := posPart N y; let ny := negPart N y
  have hRearrL : N.add (N.add pc px) (N.add nc ny) = N.add (N.add pc nc) (N.add px ny) :=
    natAddInterchange N pc px nc ny
  have hRearrR : N.add (N.add pc py) (N.add nc nx) = N.add (N.add pc nc) (N.add py nx) :=
    natAddInterchange N pc py nc nx
  have hLtInitial : lt N (N.add (N.add pc px) (N.add nc ny)) (N.add (N.add pc py) (N.add nc nx)) :=
    Eq.subst (motive := fun w => lt N w _) hRearrL.symm
      (Eq.subst (motive := lt N _) hRearrR.symm (addLtAddLeft N (N.add pc nc) h))
  have hDiff : signedLt N (signedDiff N (N.add pc px) (N.add nc nx))
      (signedDiff N (N.add pc py) (N.add nc ny)) :=
    (signedLtDiffIff N (N.add pc px) (N.add nc nx) (N.add pc py) (N.add nc ny)).mpr hLtInitial
  hDiff

theorem signedZeroLtPos {A : Type u} (N : InitialUnfolding A) (p : A) :
    signedLt N .zero (.pos p) :=
  Eq.subst (motive := fun w => lt N w _) (N.addZeroLeft N.zero).symm <|
    Eq.subst (motive := lt N N.zero) (N.addZeroRight (N.step p)).symm <|
      zeroLtOfNeZero N (N.stepNeZero p)

theorem signedPosOfZeroLt {A : Type u} (N : InitialUnfolding A) {x : Signed A}
    (h : signedLt N .zero x) : ∃ p : A, x = .pos p :=
  match x, h with
  | .zero, h => False.elim (signedLtIrrefl N .zero h)
  | .pos p, _ => ⟨p, rfl⟩
  | .neg p, h =>
    have hLt : lt N (N.step p) N.zero :=
      Eq.subst (motive := fun w => lt N w _) (N.addZeroLeft (N.step p)) <|
        Eq.subst (motive := lt N _) (N.addZeroLeft N.zero) h
    False.elim (notLtZero N (N.step p) hLt)

theorem signedMulPos {A : Type u} (N : InitialUnfolding A) {x y : Signed A}
    (hx : signedLt N .zero x) (hy : signedLt N .zero y) :
    signedLt N .zero (signedMul N x y) :=
  match signedPosOfZeroLt N hx, signedPosOfZeroLt N hy with
  | ⟨a, ha⟩, ⟨b, hb⟩ =>
    have hEq : signedMul N x y = .pos (posMulPred N a b) :=
      (congr2 (signedMul N) ha hb).trans (signedMulPosPos N a b)
    Eq.subst (motive := signedLt N .zero) hEq.symm (signedZeroLtPos N (posMulPred N a b))

theorem signedOneNeZero {A : Type u} (N : InitialUnfolding A) :
    signedOne N ≠ .zero :=
  signedPosNeZero N.zero

/-- Canonical constructive `OrderedRingData` on `Signed A`. -/
def signedOrderedRing {A : Type u} (N : InitialUnfolding A) : OrderedRingData (Signed A) where
  ring := signedCommRing N
  oneNeZero := signedOneNeZero N
  lt := signedLt N
  ltIrrefl := signedLtIrrefl N
  ltTrans := signedLtTrans N
  ltTrichotomy := signedLtTrichotomy N
  addLtAddLeft := signedAddLtAddLeft N
  mulPos := signedMulPos N

theorem signedNoZeroDivisors {A : Type u} (N : InitialUnfolding A) :
    IsDomain (signedCommRing N) :=
  ordIsDomain (signedOrderedRing N)

theorem signedTwoNeZero {A : Type u} (N : InitialUnfolding A) :
    signedAdd N (signedOne N) (signedOne N) ≠ .zero :=
  ordTwoNeZero (signedOrderedRing N)

/-- Computable boolean equality on `Signed A` (zero `Classical.decEq`). -/
def signedDecEq {A : Type u} (N : InitialUnfolding A) : Signed A → Signed A → Bool
  | .zero, .zero => true
  | .pos a, .pos b => decEq N a b
  | .neg a, .neg b => decEq N a b
  | _, _ => false

theorem signedDecEqTrueIff {A : Type u} (N : InitialUnfolding A) (x y : Signed A) :
    signedDecEq N x y = true ↔ x = y :=
  match x, y with
  | .zero, .zero => ⟨fun _ => rfl, fun _ => rfl⟩
  | .zero, .pos p => ⟨fun h => False.elim (falseNeTrue h), fun h => False.elim (signedZeroNePos p h)⟩
  | .zero, .neg p => ⟨fun h => False.elim (falseNeTrue h), fun h => False.elim (signedZeroNeNeg p h)⟩
  | .pos p, .zero => ⟨fun h => False.elim (falseNeTrue h), fun h => False.elim (signedPosNeZero p h)⟩
  | .neg p, .zero => ⟨fun h => False.elim (falseNeTrue h), fun h => False.elim (signedNegNeZero p h)⟩
  | .pos p, .neg q => ⟨fun h => False.elim (falseNeTrue h), fun h => False.elim (signedPosNeNeg p q h)⟩
  | .neg p, .pos q => ⟨fun h => False.elim (falseNeTrue h), fun h => False.elim (signedNegNePos p q h)⟩
  | .pos a, .pos b =>
    ⟨fun h => congrArg Signed.pos ((decEqTrueIff N a b).mp h),
     fun h => (decEqTrueIff N a b).mpr (signedPosInj h)⟩
  | .neg a, .neg b =>
    ⟨fun h => congrArg Signed.neg ((decEqTrueIff N a b).mp h),
     fun h => (decEqTrueIff N a b).mpr (signedNegInj h)⟩

/-- Every additive endomorphism of `Signed A` is multiplication by `J (signedOne N)`. -/
theorem signedAdditiveHomEqMulOne {A : Type u} (N : InitialUnfolding A)
    (J : Signed A → Signed A)
    (hAdd : ∀ x y, J (signedAdd N x y) = signedAdd N (J x) (J y)) :
    ∀ x : Signed A, J x = signedMul N x (J (signedOne N)) :=
  let rc := signedCommRing N
  have hZero : J .zero = .zero :=
    (rc.addLeftCancel
      ((rc.addZero (J .zero)).trans
        ((congrArg J (rc.zeroAdd .zero)).symm.trans (hAdd .zero .zero)))).symm
  have hNeg : ∀ x, J (signedNeg x) = signedNeg (J x) := fun x =>
    crNegUnique rc
      ((hAdd x (signedNeg x)).symm.trans
        ((congrArg J (rc.addRightNeg x)).trans hZero))
  have hAddOne : ∀ a : A, signedAdd N (signedOfInitial N a) (signedOne N) = signedOfInitial N (N.step a) :=
    fun a =>
      have hL : signedDiff N a N.zero = signedOfInitial N a := by
        have hLe : leDec N N.zero a = true := (leDecTrueIff N N.zero a).mpr (zeroLe N a)
        exact (congrArg (fun b => match b with
          | true => signedOfInitial N (sub N a N.zero)
          | false => signedNegOfInitial N (sub N N.zero a)) hLe).trans
          (congrArg (signedOfInitial N) (subZeroRight N a))
      have hStep : N.add a N.one = N.step a :=
        (N.addStepRight a N.zero).trans (congrArg N.step (N.addZeroRight a))
      calc signedAdd N (signedOfInitial N a) (signedOne N)
          = signedAdd N (signedDiff N a N.zero) (signedDiff N N.one N.zero) := by
              rw [hL]; exact congrArg (signedAdd N (signedOfInitial N a)) (signedDiffParts N (signedOne N)).symm
        _ = signedDiff N (N.add a N.one) (N.add N.zero N.zero) := signedAddDiff N a N.zero N.one N.zero
        _ = signedDiff N (N.step a) N.zero := congr2 (signedDiff N) hStep (N.addZeroRight N.zero)
        _ = signedOfInitial N (N.step a) := by
              have hLe : leDec N N.zero (N.step a) = true := (leDecTrueIff N N.zero (N.step a)).mpr (zeroLe N (N.step a))
              exact (congrArg (fun b => match b with
                | true => signedOfInitial N (sub N (N.step a) N.zero)
                | false => signedNegOfInitial N (sub N N.zero (N.step a))) hLe).trans
                (congrArg (signedOfInitial N) (subZeroRight N (N.step a)))
  have hOfInitial : ∀ a : A, J (signedOfInitial N a) = signedMul N (signedOfInitial N a) (J (signedOne N)) :=
    N.induct (fun a => J (signedOfInitial N a) = signedMul N (signedOfInitial N a) (J (signedOne N)))
      ((congrArg J (signedOfInitialZero N)).trans
        (hZero.trans
          ((rc.zeroMul (J (signedOne N))).symm.trans
            (congrArg (fun w => signedMul N w (J (signedOne N))) (signedOfInitialZero N).symm))))
      (fun a ih =>
        calc J (signedOfInitial N (N.step a))
            = J (signedAdd N (signedOfInitial N a) (signedOne N)) := congrArg J (hAddOne a).symm
          _ = signedAdd N (J (signedOfInitial N a)) (J (signedOne N)) := hAdd _ _
          _ = signedAdd N (signedMul N (signedOfInitial N a) (J (signedOne N)))
                (signedMul N (signedOne N) (J (signedOne N))) :=
                congr2 (signedAdd N) ih (rc.oneMul (J (signedOne N))).symm
          _ = signedMul N (signedAdd N (signedOfInitial N a) (signedOne N)) (J (signedOne N)) :=
                (rc.rightDistrib _ _ _).symm
          _ = signedMul N (signedOfInitial N (N.step a)) (J (signedOne N)) :=
                congrArg (fun w => signedMul N w (J (signedOne N))) (hAddOne a))
  fun x =>
    match x with
    | .zero => hZero.trans (rc.zeroMul (J (signedOne N))).symm
    | .pos p => Eq.subst (motive := fun w => J w = signedMul N w (J (signedOne N)))
        (signedOfInitialStep N p) (hOfInitial (N.step p))
    | .neg p =>
      calc J (.neg p)
          = J (signedNeg (.pos p)) := rfl
        _ = signedNeg (J (.pos p)) := hNeg (.pos p)
        _ = signedNeg (signedMul N (.pos p) (J (signedOne N))) :=
              congrArg signedNeg
                (Eq.subst (motive := fun w => J w = signedMul N w (J (signedOne N)))
                  (signedOfInitialStep N p) (hOfInitial (N.step p)))
        _ = signedMul N (signedNeg (.pos p)) (J (signedOne N)) := (rc.negMul (.pos p) _).symm

/-- **Cost 0 — No Square Root of `-1` on `Signed A`:**
neither an element `k : Signed A` satisfies `k² = -1`, nor an additive operator `J : Signed A → Signed A`
satisfies `J (J x) = -x` for all `x`. -/
theorem noHalfInversionOnSigned {A : Type u} (N : InitialUnfolding A) :
    (¬ ∃ k : Signed A, signedMul N k k = signedNeg (signedOne N)) ∧
    (¬ ∃ J : Signed A → Signed A,
        (∀ x y, J (signedAdd N x y) = signedAdd N (J x) (J y)) ∧
        (∀ x, J (J x) = signedNeg x)) :=
  let ord := signedOrderedRing N
  have hNoElem : ¬ ∃ k : Signed A, signedMul N k k = signedNeg (signedOne N) :=
    fun ⟨k, hk⟩ =>
      have hkNe : k ≠ .zero := fun h0 =>
        have hEq : signedOne N = .zero :=
          (crNegNeg ord.ring (signedOne N)).symm.trans
            ((congrArg signedNeg (hk.symm.trans ((congrArg (fun w => signedMul N w k) h0).trans (ord.ring.zeroMul k)))).trans
              (crNegZero ord.ring))
        signedOneNeZero N hEq
      have hPos : signedLt N .zero (signedMul N k k) := ordZeroLtSqOfNeZero ord hkNe
      have hNegPos : signedLt N .zero (signedNeg (signedOne N)) :=
        Eq.subst (motive := signedLt N .zero) hk hPos
      have hOneNeg : signedLt N (signedOne N) .zero := ordLtZeroOfZeroLtNeg ord hNegPos
      ord.ltIrrefl .zero (ord.ltTrans (ordZeroLtOne ord) hOneNeg)
  ⟨hNoElem, fun ⟨J, hAdd, hSq⟩ =>
    have hMul := signedAdditiveHomEqMulOne N J hAdd
    hNoElem ⟨J (signedOne N), (hMul (J (signedOne N))).symm.trans (hSq (signedOne N))⟩⟩

/-- Grothendieck bridge: map `Signed A` to `(p, n) ∈ A × A`. -/
def toGrothPair {A : Type u} (N : InitialUnfolding A) (x : Signed A) : A × A :=
  (posPart N x, negPart N x)

/-- Grothendieck bridge: map `(p, n) ∈ A × A` to `Signed A`. -/
def ofGrothPair {A : Type u} (N : InitialUnfolding A) (p : A × A) : Signed A :=
  signedDiff N p.1 p.2

/-- Exact equivalence between `Signed A` and `ScaleObstructions.grothEq N.toOrderedScale`. -/
theorem signedEquivGrothEq {A : Type u} (N : InitialUnfolding A) :
    (∀ x : Signed A, ofGrothPair N (toGrothPair N x) = x) ∧
    (∀ p : A × A, grothEq N.toOrderedScale (toGrothPair N (ofGrothPair N p)).1
        (toGrothPair N (ofGrothPair N p)).2 p.1 p.2) ∧
    (∀ p q : A × A, ofGrothPair N p = ofGrothPair N q ↔
        grothEq N.toOrderedScale p.1 p.2 q.1 q.2) ∧
    (∀ x y : Signed A, x = y ↔
        grothEq N.toOrderedScale (toGrothPair N x).1 (toGrothPair N x).2
          (toGrothPair N y).1 (toGrothPair N y).2) :=
  have hDiffGroth : ∀ p₁ n₁ p₂ n₂ : A,
      signedDiff N p₁ n₁ = signedDiff N p₂ n₂ ↔ grothEq N.toOrderedScale p₁ n₁ p₂ n₂ :=
    fun p₁ n₁ p₂ n₂ =>
      (signedDiffEqIff N p₁ n₁ p₂ n₂).trans
        ⟨fun h => ⟨N.zero, (N.addZeroRight _).trans (h.trans (N.addZeroRight _).symm)⟩,
         fun ⟨_, hk⟩ => N.addEqRightCancel hk⟩
  ⟨signedDiffParts N,
   fun p => ⟨N.zero, (N.addZeroRight _).trans ((signedDiffPartsBal N p.1 p.2).trans ((N.addComm _ _).trans (N.addZeroRight _).symm))⟩,
   fun p q => hDiffGroth p.1 p.2 q.1 q.2,
   fun x y =>
     ⟨fun h =>
       Eq.subst (motive := fun z => grothEq N.toOrderedScale (posPart N x) (negPart N x) (posPart N z) (negPart N z)) h
         (grothEqRefl N.toOrderedScale (posPart N x) (negPart N x)),
      fun hG =>
        (signedDiffParts N x).symm.trans
          (((hDiffGroth _ _ _ _).mpr hG).trans (signedDiffParts N y))⟩⟩

/-! ## §2. Universal 2D Quadratic Extension `Quad R` with Parameter `α : R` -/

/-- Two-dimensional carrier `(re, im)` for the quadratic extension `R[j]/(j² = α)`. -/
structure Quad (R : Type u) : Type u where
  re : R
  im : R

def Quad.ext {R : Type u} {z w : Quad R} (hr : z.re = w.re) (hi : z.im = w.im) : z = w :=
  match z, w with
  | ⟨_, _⟩, ⟨_, _⟩ => congr2 Quad.mk hr hi

def quadZero {R : Type u} (rc : CommRingData R) : Quad R := ⟨rc.zero, rc.zero⟩
def quadOne {R : Type u} (rc : CommRingData R) : Quad R := ⟨rc.one, rc.zero⟩
def quadAxis {R : Type u} (rc : CommRingData R) : Quad R := ⟨rc.zero, rc.one⟩
def quadEmbed {R : Type u} (rc : CommRingData R) (r : R) : Quad R := ⟨r, rc.zero⟩
def quadAdd {R : Type u} (rc : CommRingData R) (z w : Quad R) : Quad R :=
  ⟨rc.add z.re w.re, rc.add z.im w.im⟩
def quadNeg {R : Type u} (rc : CommRingData R) (z : Quad R) : Quad R :=
  ⟨rc.neg z.re, rc.neg z.im⟩
def quadScale {R : Type u} (rc : CommRingData R) (s : R) (z : Quad R) : Quad R :=
  ⟨rc.mul s z.re, rc.mul s z.im⟩
def quadMul {R : Type u} (rc : CommRingData R) (α : R) (z w : Quad R) : Quad R :=
  ⟨rc.add (rc.mul z.re w.re) (rc.mul α (rc.mul z.im w.im)),
   rc.add (rc.mul z.re w.im) (rc.mul z.im w.re)⟩

theorem quadAxisNeZero {R : Type u} (rc : CommRingData R) (h1 : rc.one ≠ rc.zero) :
    quadAxis rc ≠ quadZero rc :=
  fun h => h1 (congrArg Quad.im h)

theorem quadOneNeZero {R : Type u} (rc : CommRingData R) (h1 : rc.one ≠ rc.zero) :
    quadOne rc ≠ quadZero rc :=
  fun h => h1 (congrArg Quad.re h)

theorem quadMulAxisSq {R : Type u} (rc : CommRingData R) (α : R) :
    quadMul rc α (quadAxis rc) (quadAxis rc) = ⟨α, rc.zero⟩ :=
  Quad.ext
    ((congr2 rc.add (rc.zeroMul rc.zero)
      (congrArg (rc.mul α) (rc.oneMul rc.one) |>.trans (rc.mulOne α))).trans (rc.zeroAdd α))
    ((congr2 rc.add (rc.zeroMul rc.one) (rc.mulZero rc.one)).trans (rc.zeroAdd rc.zero))

theorem quadMulEmbed {R : Type u} (rc : CommRingData R) (α : R) (s : R) (z : Quad R) :
    quadMul rc α (quadEmbed rc s) z = quadScale rc s z :=
  Quad.ext
    ((congrArg (rc.add (rc.mul s z.re)) ((congrArg (rc.mul α) (rc.zeroMul z.im)).trans (rc.mulZero α))).trans
      (rc.addZero (rc.mul s z.re)))
    ((congrArg (rc.add (rc.mul s z.im)) (rc.zeroMul z.re)).trans (rc.addZero (rc.mul s z.im)))

private theorem quadAddAssoc {R : Type u} (rc : CommRingData R) (a b c : Quad R) :
    quadAdd rc (quadAdd rc a b) c = quadAdd rc a (quadAdd rc b c) :=
  Quad.ext (rc.addAssoc a.re b.re c.re) (rc.addAssoc a.im b.im c.im)

private theorem quadAddComm {R : Type u} (rc : CommRingData R) (a b : Quad R) :
    quadAdd rc a b = quadAdd rc b a :=
  Quad.ext (rc.addComm a.re b.re) (rc.addComm a.im b.im)

private theorem quadZeroAdd {R : Type u} (rc : CommRingData R) (a : Quad R) :
    quadAdd rc (quadZero rc) a = a :=
  Quad.ext (rc.zeroAdd a.re) (rc.zeroAdd a.im)

private theorem quadAddLeftNeg {R : Type u} (rc : CommRingData R) (a : Quad R) :
    quadAdd rc (quadNeg rc a) a = quadZero rc :=
  Quad.ext (rc.addLeftNeg a.re) (rc.addLeftNeg a.im)

private theorem quadMulComm {R : Type u} (rc : CommRingData R) (α : R) (a b : Quad R) :
    quadMul rc α a b = quadMul rc α b a :=
  Quad.ext
    (congr2 rc.add (rc.mulComm a.re b.re) (congrArg (rc.mul α) (rc.mulComm a.im b.im)))
    ((congr2 rc.add (rc.mulComm a.re b.im) (rc.mulComm a.im b.re)).trans (rc.addComm _ _))

private theorem quadOneMul {R : Type u} (rc : CommRingData R) (α : R) (a : Quad R) :
    quadMul rc α (quadOne rc) a = a :=
  (quadMulEmbed rc α rc.one a).trans (Quad.ext (rc.oneMul a.re) (rc.oneMul a.im))

private theorem quadMulAssoc {R : Type u} (rc : CommRingData R) (α : R) (a b c : Quad R) :
    quadMul rc α (quadMul rc α a b) c = quadMul rc α a (quadMul rc α b c) :=
  let ar := a.re; let ai := a.im
  let br := b.re; let bi := b.im
  let cr := c.re; let ci := c.im
  have hRe :
      rc.add (rc.mul (rc.add (rc.mul ar br) (rc.mul α (rc.mul ai bi))) cr)
             (rc.mul α (rc.mul (rc.add (rc.mul ar bi) (rc.mul ai br)) ci)) =
      rc.add (rc.mul ar (rc.add (rc.mul br cr) (rc.mul α (rc.mul bi ci))))
             (rc.mul α (rc.mul ai (rc.add (rc.mul br ci) (rc.mul bi cr)))) :=
    have lhs :
        rc.add (rc.mul (rc.add (rc.mul ar br) (rc.mul α (rc.mul ai bi))) cr)
               (rc.mul α (rc.mul (rc.add (rc.mul ar bi) (rc.mul ai br)) ci)) =
        rc.add (rc.add (rc.mul ar (rc.mul br cr)) (rc.mul α (rc.mul ar (rc.mul bi ci))))
               (rc.add (rc.mul α (rc.mul ai (rc.mul br ci))) (rc.mul α (rc.mul ai (rc.mul bi cr)))) :=
      calc _
          = rc.add (rc.add (rc.mul (rc.mul ar br) cr) (rc.mul (rc.mul α (rc.mul ai bi)) cr))
                   (rc.mul α (rc.add (rc.mul (rc.mul ar bi) ci) (rc.mul (rc.mul ai br) ci))) :=
              congr2 rc.add (rc.rightDistrib _ _ _) (congrArg (rc.mul α) (rc.rightDistrib _ _ _))
        _ = rc.add (rc.add (rc.mul ar (rc.mul br cr)) (rc.mul α (rc.mul ai (rc.mul bi cr))))
                   (rc.add (rc.mul α (rc.mul ar (rc.mul bi ci))) (rc.mul α (rc.mul ai (rc.mul br ci)))) :=
              congr2 rc.add
                (congr2 rc.add (rc.mulAssoc ar br cr)
                  ((rc.mulAssoc α (rc.mul ai bi) cr).trans (congrArg (rc.mul α) (rc.mulAssoc ai bi cr))))
                ((rc.leftDistrib α _ _).trans
                  (congr2 rc.add (congrArg (rc.mul α) (rc.mulAssoc ar bi ci))
                    (congrArg (rc.mul α) (rc.mulAssoc ai br ci))))
        _ = rc.add (rc.add (rc.mul ar (rc.mul br cr)) (rc.mul α (rc.mul ar (rc.mul bi ci))))
                   (rc.add (rc.mul α (rc.mul ai (rc.mul bi cr))) (rc.mul α (rc.mul ai (rc.mul br ci)))) :=
              crAddInterchange rc _ _ _ _
        _ = _ := congrArg (rc.add _) (rc.addComm _ _)
    have rhs :
        rc.add (rc.mul ar (rc.add (rc.mul br cr) (rc.mul α (rc.mul bi ci))))
               (rc.mul α (rc.mul ai (rc.add (rc.mul br ci) (rc.mul bi cr)))) =
        rc.add (rc.add (rc.mul ar (rc.mul br cr)) (rc.mul α (rc.mul ar (rc.mul bi ci))))
               (rc.add (rc.mul α (rc.mul ai (rc.mul br ci))) (rc.mul α (rc.mul ai (rc.mul bi cr)))) :=
      congr2 rc.add
        ((rc.leftDistrib ar _ _).trans (congrArg (rc.add _) (crMulLeftComm rc ar α (rc.mul bi ci))))
        ((congrArg (rc.mul α) (rc.leftDistrib ai _ _)).trans (rc.leftDistrib α _ _))
    lhs.trans rhs.symm
  have hIm :
      rc.add (rc.mul (rc.add (rc.mul ar br) (rc.mul α (rc.mul ai bi))) ci)
             (rc.mul (rc.add (rc.mul ar bi) (rc.mul ai br)) cr) =
      rc.add (rc.mul ar (rc.add (rc.mul br ci) (rc.mul bi cr)))
             (rc.mul ai (rc.add (rc.mul br cr) (rc.mul α (rc.mul bi ci)))) :=
    have lhs :
        rc.add (rc.mul (rc.add (rc.mul ar br) (rc.mul α (rc.mul ai bi))) ci)
               (rc.mul (rc.add (rc.mul ar bi) (rc.mul ai br)) cr) =
        rc.add (rc.add (rc.mul ar (rc.mul br ci)) (rc.mul ar (rc.mul bi cr)))
               (rc.add (rc.mul ai (rc.mul br cr)) (rc.mul α (rc.mul ai (rc.mul bi ci)))) :=
      calc _
          = rc.add (rc.add (rc.mul (rc.mul ar br) ci) (rc.mul (rc.mul α (rc.mul ai bi)) ci))
                   (rc.add (rc.mul (rc.mul ar bi) cr) (rc.mul (rc.mul ai br) cr)) :=
              congr2 rc.add (rc.rightDistrib _ _ _) (rc.rightDistrib _ _ _)
        _ = rc.add (rc.add (rc.mul ar (rc.mul br ci)) (rc.mul α (rc.mul ai (rc.mul bi ci))))
                   (rc.add (rc.mul ar (rc.mul bi cr)) (rc.mul ai (rc.mul br cr))) :=
              congr2 rc.add
                (congr2 rc.add (rc.mulAssoc ar br ci)
                  ((rc.mulAssoc α (rc.mul ai bi) ci).trans (congrArg (rc.mul α) (rc.mulAssoc ai bi ci))))
                (congr2 rc.add (rc.mulAssoc ar bi cr) (rc.mulAssoc ai br cr))
        _ = rc.add (rc.add (rc.mul ar (rc.mul br ci)) (rc.mul ar (rc.mul bi cr)))
                   (rc.add (rc.mul α (rc.mul ai (rc.mul bi ci))) (rc.mul ai (rc.mul br cr))) :=
              crAddInterchange rc _ _ _ _
        _ = _ := congrArg (rc.add _) (rc.addComm _ _)
    have rhs :
        rc.add (rc.mul ar (rc.add (rc.mul br ci) (rc.mul bi cr)))
               (rc.mul ai (rc.add (rc.mul br cr) (rc.mul α (rc.mul bi ci)))) =
        rc.add (rc.add (rc.mul ar (rc.mul br ci)) (rc.mul ar (rc.mul bi cr)))
               (rc.add (rc.mul ai (rc.mul br cr)) (rc.mul α (rc.mul ai (rc.mul bi ci)))) :=
      congr2 rc.add (rc.leftDistrib ar _ _)
        ((rc.leftDistrib ai _ _).trans (congrArg (rc.add _) (crMulLeftComm rc ai α (rc.mul bi ci))))
    lhs.trans rhs.symm
  Quad.ext hRe hIm

private theorem quadLeftDistrib {R : Type u} (rc : CommRingData R) (α : R) (a b c : Quad R) :
    quadMul rc α a (quadAdd rc b c) = quadAdd rc (quadMul rc α a b) (quadMul rc α a c) :=
  Quad.ext
    (calc rc.add (rc.mul a.re (rc.add b.re c.re)) (rc.mul α (rc.mul a.im (rc.add b.im c.im)))
        = rc.add (rc.add (rc.mul a.re b.re) (rc.mul a.re c.re))
                 (rc.add (rc.mul α (rc.mul a.im b.im)) (rc.mul α (rc.mul a.im c.im))) :=
            congr2 rc.add (rc.leftDistrib _ _ _)
              ((congrArg (rc.mul α) (rc.leftDistrib _ _ _)).trans (rc.leftDistrib _ _ _))
      _ = _ := crAddInterchange rc _ _ _ _)
    (calc rc.add (rc.mul a.re (rc.add b.im c.im)) (rc.mul a.im (rc.add b.re c.re))
        = rc.add (rc.add (rc.mul a.re b.im) (rc.mul a.re c.im))
                 (rc.add (rc.mul a.im b.re) (rc.mul a.im c.re)) :=
            congr2 rc.add (rc.leftDistrib _ _ _) (rc.leftDistrib _ _ _)
      _ = _ := crAddInterchange rc _ _ _ _)

/-- Constructive commutative ring `R[j]/(j² = α)` over any `CommRingData R` and `α : R`. -/
def quadCommRing {R : Type u} (rc : CommRingData R) (α : R) : CommRingData (Quad R) where
  zero := quadZero rc
  one := quadOne rc
  add := quadAdd rc
  neg := quadNeg rc
  mul := quadMul rc α
  addAssoc := quadAddAssoc rc
  addComm := quadAddComm rc
  zeroAdd := quadZeroAdd rc
  addLeftNeg := quadAddLeftNeg rc
  mulAssoc := quadMulAssoc rc α
  mulComm := quadMulComm rc α
  oneMul := quadOneMul rc α
  leftDistrib := quadLeftDistrib rc α

/-! ### Branch 1: `α = 0` (Dual Numbers, Nilpotent Zero Divisor) -/

def quadZeroToDual {R : Type u} (z : Quad R) : DualNumber R := ⟨z.re, z.im⟩
def dualToQuadZero {R : Type u} (d : DualNumber R) : Quad R := ⟨d.val, d.eps⟩

theorem quadZeroDualIso {R : Type u} (rc : CommRingData R) :
    (∀ z : Quad R, dualToQuadZero (quadZeroToDual z) = z) ∧
    (∀ d : DualNumber R, quadZeroToDual (dualToQuadZero d) = d) ∧
    (quadZeroToDual (quadZero rc) = ⟨rc.zero, rc.zero⟩) ∧
    (quadZeroToDual (quadOne rc) = ⟨rc.one, rc.zero⟩) ∧
    (∀ a b, quadZeroToDual (quadAdd rc a b) = dualAdd rc (quadZeroToDual a) (quadZeroToDual b)) ∧
    (∀ a, quadZeroToDual (quadNeg rc a) = dualNeg rc (quadZeroToDual a)) ∧
    (∀ a b, quadZeroToDual (quadMul rc rc.zero a b) = dualMul rc (quadZeroToDual a) (quadZeroToDual b)) :=
  ⟨fun _ => rfl,
   fun _ => rfl,
   rfl,
   rfl,
   fun _ _ => rfl,
   fun _ => rfl,
   fun a b =>
     DualNumber.ext
       ((congrArg (rc.add (rc.mul a.re b.re)) (rc.zeroMul (rc.mul a.im b.im))).trans
         (rc.addZero (rc.mul a.re b.re)))
       (rc.addComm (rc.mul a.re b.im) (rc.mul a.im b.re))⟩

theorem dualHasNilpotentZeroDivisor {R : Type u} (rc : CommRingData R) (h1 : rc.one ≠ rc.zero) :
    quadAxis rc ≠ quadZero rc ∧
    quadMul rc rc.zero (quadAxis rc) (quadAxis rc) = quadZero rc ∧
    HasZeroDivisors (quadCommRing rc rc.zero) :=
  have hNe := quadAxisNeZero rc h1
  have hSq := quadMulAxisSq rc rc.zero
  ⟨hNe, hSq, ⟨quadAxis rc, quadAxis rc, hNe, hNe, hSq⟩⟩

theorem dualHomIntoDomainCollapsesAxis {R : Type u} {S : Type v}
    (rc : CommRingData R) (sc : CommRingData S) (hDom : IsDomain sc)
    (f : RingHom (quadCommRing rc rc.zero) sc) :
    f.toFun (quadAxis rc) = sc.zero :=
  have hSq : sc.mul (f.toFun (quadAxis rc)) (f.toFun (quadAxis rc)) = sc.zero :=
    (f.mapMul (quadAxis rc) (quadAxis rc)).symm.trans
      ((congrArg f.toFun (quadMulAxisSq rc rc.zero)).trans f.mapZero)
  match hDom.2 _ _ hSq with
  | .inl h => h
  | .inr h => h

/-! ### Branch 2: `α = +1` (and any square `α = s * s`, Null-Cone Zero Divisors) -/

theorem squareAlphaHasZeroDivisors {R : Type u} (rc : CommRingData R) (h1 : rc.one ≠ rc.zero)
    (s : R) :
    HasZeroDivisors (quadCommRing rc (rc.mul s s)) :=
  let u : Quad R := ⟨s, rc.one⟩
  let v : Quad R := ⟨s, rc.neg rc.one⟩
  have hu : u ≠ quadZero rc := fun h => h1 (congrArg Quad.im h)
  have hv : v ≠ quadZero rc := fun h =>
    h1 ((crNegNeg rc rc.one).symm.trans
      ((congrArg rc.neg (congrArg Quad.im h)).trans (crNegZero rc)))
  have hMul : quadMul rc (rc.mul s s) u v = quadZero rc :=
    Quad.ext
      ((congrArg (rc.add (rc.mul s s))
        (congrArg (rc.mul (rc.mul s s)) (rc.oneMul (rc.neg rc.one)) |>.trans
          (crMulNegOne rc (rc.mul s s)))).trans (rc.addRightNeg (rc.mul s s)))
      ((congr2 rc.add (crMulNegOne rc s) (rc.oneMul s)).trans (rc.addLeftNeg s))
  ⟨u, v, hu, hv, hMul⟩

theorem splitHasNullConeZeroDivisors {R : Type u} (rc : CommRingData R) (h1 : rc.one ≠ rc.zero) :
    let p : Quad R := ⟨rc.one, rc.one⟩
    let m : Quad R := ⟨rc.one, rc.neg rc.one⟩
    p ≠ quadZero rc ∧
    m ≠ quadZero rc ∧
    quadMul rc rc.one p m = quadZero rc ∧
    HasZeroDivisors (quadCommRing rc rc.one) :=
  let p : Quad R := ⟨rc.one, rc.one⟩
  let m : Quad R := ⟨rc.one, rc.neg rc.one⟩
  have hp : p ≠ quadZero rc := fun h => h1 (congrArg Quad.re h)
  have hm : m ≠ quadZero rc := fun h => h1 (congrArg Quad.re h)
  have hMul : quadMul rc rc.one p m = quadZero rc :=
    Quad.ext
      ((congr2 rc.add (rc.oneMul rc.one)
        ((rc.oneMul (rc.mul rc.one (rc.neg rc.one))).trans (rc.oneMul (rc.neg rc.one)))).trans
        (rc.addRightNeg rc.one))
      ((congr2 rc.add (rc.oneMul (rc.neg rc.one)) (rc.oneMul rc.one)).trans (rc.addLeftNeg rc.one))
  ⟨hp, hm, hMul, ⟨p, m, hp, hm, hMul⟩⟩

/-! ### Branch 3: `α = -1` (Complex Numbers) & General Negative `α` -/

/-- Complex conjugation `(a, b) ↦ (a, -b)`. -/
def conj {R : Type u} (rc : CommRingData R) (z : Quad R) : Quad R :=
  ⟨z.re, rc.neg z.im⟩

/-- General quadratic norm `N_α(a, b) = a² + (-α) b²`. -/
def quadNorm {R : Type u} (rc : CommRingData R) (α : R) (z : Quad R) : R :=
  rc.add (rc.mul z.re z.re) (rc.mul (rc.neg α) (rc.mul z.im z.im))

/-- Complex squared norm `|z|² = z.re² + z.im²`. -/
def normSq {R : Type u} (rc : CommRingData R) (z : Quad R) : R :=
  rc.add (rc.mul z.re z.re) (rc.mul z.im z.im)

theorem conjInvol {R : Type u} (rc : CommRingData R) (z : Quad R) :
    conj rc (conj rc z) = z :=
  Quad.ext rfl (crNegNeg rc z.im)

theorem conjAdd {R : Type u} (rc : CommRingData R) (z w : Quad R) :
    conj rc (quadAdd rc z w) = quadAdd rc (conj rc z) (conj rc w) :=
  Quad.ext rfl (crNegAdd rc z.im w.im)

theorem conjNeg {R : Type u} (rc : CommRingData R) (z : Quad R) :
    conj rc (quadNeg rc z) = quadNeg rc (conj rc z) :=
  Quad.ext rfl rfl

theorem conjMul {R : Type u} (rc : CommRingData R) (α : R) (z w : Quad R) :
    conj rc (quadMul rc α z w) = quadMul rc α (conj rc z) (conj rc w) :=
  Quad.ext
    (congrArg (rc.add (rc.mul z.re w.re))
      (congrArg (rc.mul α) (crNegMulNeg rc z.im w.im)).symm)
    ((crNegAdd rc (rc.mul z.re w.im) (rc.mul z.im w.re)).trans
      (congr2 rc.add (crMulNeg rc z.re w.im).symm (rc.negMul z.im w.re).symm))

theorem mulConjEqQuadNorm {R : Type u} (rc : CommRingData R) (α : R) (z : Quad R) :
    quadMul rc α z (conj rc z) = quadEmbed rc (quadNorm rc α z) :=
  Quad.ext
    (congrArg (rc.add (rc.mul z.re z.re))
      ((congrArg (rc.mul α) (crMulNeg rc z.im z.im)).trans
        ((crMulNeg rc α (rc.mul z.im z.im)).trans (rc.negMul α (rc.mul z.im z.im)).symm)))
    ((congrArg (rc.add (rc.mul z.re (rc.neg z.im))) (rc.mulComm z.im z.re)).trans
      ((congrArg (fun w => rc.add w (rc.mul z.re z.im)) (crMulNeg rc z.re z.im)).trans
        (rc.addLeftNeg (rc.mul z.re z.im))))

theorem mulConjEqNormSq {R : Type u} (rc : CommRingData R) (z : Quad R) :
    quadMul rc (rc.neg rc.one) z (conj rc z) = quadEmbed rc (normSq rc z) :=
  (mulConjEqQuadNorm rc (rc.neg rc.one) z).trans
    (congrArg (quadEmbed rc)
      (congrArg (rc.add (rc.mul z.re z.re))
        ((congrArg (fun w => rc.mul w (rc.mul z.im z.im)) (crNegNeg rc rc.one)).trans
          (rc.oneMul (rc.mul z.im z.im)))))

theorem quadNormMul {R : Type u} (rc : CommRingData R) (α : R) (z w : Quad R) :
    quadNorm rc α (quadMul rc α z w) = rc.mul (quadNorm rc α z) (quadNorm rc α w) :=
  let qr := quadCommRing rc α
  have h : quadEmbed rc (quadNorm rc α (quadMul rc α z w)) =
      quadEmbed rc (rc.mul (quadNorm rc α z) (quadNorm rc α w)) :=
    calc quadEmbed rc (quadNorm rc α (quadMul rc α z w))
        = quadMul rc α (quadMul rc α z w) (conj rc (quadMul rc α z w)) := (mulConjEqQuadNorm rc α _).symm
      _ = quadMul rc α (quadMul rc α z w) (quadMul rc α (conj rc z) (conj rc w)) :=
            congrArg (quadMul rc α _) (conjMul rc α z w)
      _ = quadMul rc α (quadMul rc α z (conj rc z)) (quadMul rc α w (conj rc w)) :=
            crMulInterchange qr z w (conj rc z) (conj rc w)
      _ = quadMul rc α (quadEmbed rc (quadNorm rc α z)) (quadEmbed rc (quadNorm rc α w)) :=
            congr2 (quadMul rc α) (mulConjEqQuadNorm rc α z) (mulConjEqQuadNorm rc α w)
      _ = quadEmbed rc (rc.mul (quadNorm rc α z) (quadNorm rc α w)) :=
            (quadMulEmbed rc α _ _).trans (Quad.ext rfl (rc.mulZero _))
  congrArg Quad.re h

/-- **Brahmagupta–Fibonacci Identity:** `|z * w|² = |z|² * |w|²`. -/
theorem normSqMul {R : Type u} (rc : CommRingData R) (z w : Quad R) :
    normSq rc (quadMul rc (rc.neg rc.one) z w) = rc.mul (normSq rc z) (normSq rc w) :=
  have hEq : ∀ u : Quad R, quadNorm rc (rc.neg rc.one) u = normSq rc u := fun u =>
    congrArg (rc.add (rc.mul u.re u.re))
      ((congrArg (fun k => rc.mul k (rc.mul u.im u.im)) (crNegNeg rc rc.one)).trans
        (rc.oneMul (rc.mul u.im u.im)))
  (hEq _).symm.trans ((quadNormMul rc (rc.neg rc.one) z w).trans (congr2 rc.mul (hEq z) (hEq w)))

theorem normSqPosOfNeZero {R : Type u} (ord : OrderedRingData R) {z : Quad R}
    (hz : z ≠ quadZero ord.ring) : ord.lt ord.ring.zero (normSq ord.ring z) :=
  match ord.ltTrichotomy z.re ord.ring.zero, ord.ltTrichotomy z.im ord.ring.zero with
  | .inr (.inl hr), .inr (.inl hi) => False.elim (hz (Quad.ext hr hi))
  | .inl hr, _ =>
    ordZeroLtAddOfPosNonneg ord
      (ordZeroLtSqOfNeZero ord (fun h0 => ord.ltIrrefl _ (Eq.subst (motive := fun x => ord.lt x _) h0 hr)))
      (ordSqNonneg ord z.im)
  | .inr (.inr hr), _ =>
    ordZeroLtAddOfPosNonneg ord
      (ord.mulPos hr hr)
      (ordSqNonneg ord z.im)
  | .inr (.inl _), .inl hi =>
    Eq.subst (motive := ord.lt ord.ring.zero) (ord.ring.addComm _ _)
      (ordZeroLtAddOfPosNonneg ord
        (ordZeroLtSqOfNeZero ord (fun h0 => ord.ltIrrefl _ (Eq.subst (motive := fun x => ord.lt x _) h0 hi)))
        (ordSqNonneg ord z.re))
  | .inr (.inl _), .inr (.inr hi) =>
    Eq.subst (motive := ord.lt ord.ring.zero) (ord.ring.addComm _ _)
      (ordZeroLtAddOfPosNonneg ord
        (ord.mulPos hi hi)
        (ordSqNonneg ord z.re))

theorem negPosAlphaNoZeroDivisors {R : Type u} (ord : OrderedRingData R) {α : R}
    (hPos : ord.lt ord.ring.zero (ord.ring.neg α)) :
    IsDomain (quadCommRing ord.ring α) :=
  have hNormPos : ∀ z : Quad R, z ≠ quadZero ord.ring → ord.lt ord.ring.zero (quadNorm ord.ring α z) :=
    fun z hz =>
      have hTerm2 : ord.lt ord.ring.zero (ord.ring.mul (ord.ring.neg α) (ord.ring.mul z.im z.im)) ∨
          ord.ring.mul (ord.ring.neg α) (ord.ring.mul z.im z.im) = ord.ring.zero :=
        match ordSqNonneg ord z.im with
        | .inl hSq => .inl (ord.mulPos hPos hSq)
        | .inr h0 => .inr ((congrArg (ord.ring.mul (ord.ring.neg α)) h0).trans (ord.ring.mulZero _))
      match ord.ltTrichotomy z.re ord.ring.zero, ord.ltTrichotomy z.im ord.ring.zero with
      | .inr (.inl hr), .inr (.inl hi) => False.elim (hz (Quad.ext hr hi))
      | .inl hr, _ =>
        ordZeroLtAddOfPosNonneg ord
          (ordZeroLtSqOfNeZero ord (fun h0 => ord.ltIrrefl _ (Eq.subst (motive := fun x => ord.lt x _) h0 hr)))
          hTerm2
      | .inr (.inr hr), _ => ordZeroLtAddOfPosNonneg ord (ord.mulPos hr hr) hTerm2
      | .inr (.inl _), .inl hi =>
        Eq.subst (motive := ord.lt ord.ring.zero) (ord.ring.addComm _ _)
          (ordZeroLtAddOfPosNonneg ord
            (ord.mulPos hPos (ordZeroLtSqOfNeZero ord (fun h0 => ord.ltIrrefl _ (Eq.subst (motive := fun x => ord.lt x _) h0 hi))))
            (ordSqNonneg ord z.re))
      | .inr (.inl _), .inr (.inr hi) =>
        Eq.subst (motive := ord.lt ord.ring.zero) (ord.ring.addComm _ _)
          (ordZeroLtAddOfPosNonneg ord (ord.mulPos hPos (ord.mulPos hi hi)) (ordSqNonneg ord z.re))
  ⟨quadOneNeZero ord.ring ord.oneNeZero, fun z w hMul =>
    have hNorm0 : ord.ring.mul (quadNorm ord.ring α z) (quadNorm ord.ring α w) = ord.ring.zero :=
      (quadNormMul ord.ring α z w).symm.trans
        ((congrArg (quadNorm ord.ring α) hMul).trans
          ((congr2 ord.ring.add (ord.ring.zeroMul _)
            ((congrArg (ord.ring.mul _) (ord.ring.zeroMul _)).trans (ord.ring.mulZero _))).trans
            (ord.ring.zeroAdd _)))
    match (ordIsDomain ord).2 _ _ hNorm0 with
    | .inl hzN =>
      match ord.ltTrichotomy z.re ord.ring.zero, ord.ltTrichotomy z.im ord.ring.zero with
      | .inr (.inl hr), .inr (.inl hi) => .inl (Quad.ext hr hi)
      | .inl hr, _ =>
        False.elim (ord.ltIrrefl ord.ring.zero
          (Eq.subst (motive := ord.lt ord.ring.zero) hzN
            (hNormPos z (fun h0 => ord.ltIrrefl ord.ring.zero
              (Eq.subst (motive := fun x => ord.lt x ord.ring.zero) (congrArg Quad.re h0) hr)))))
      | .inr (.inr hr), _ =>
        False.elim (ord.ltIrrefl ord.ring.zero
          (Eq.subst (motive := ord.lt ord.ring.zero) hzN
            (hNormPos z (fun h0 => ord.ltIrrefl ord.ring.zero
              (Eq.subst (motive := ord.lt ord.ring.zero) (congrArg Quad.re h0) hr)))))
      | .inr (.inl _), .inl hi =>
        False.elim (ord.ltIrrefl ord.ring.zero
          (Eq.subst (motive := ord.lt ord.ring.zero) hzN
            (hNormPos z (fun h0 => ord.ltIrrefl ord.ring.zero
              (Eq.subst (motive := fun x => ord.lt x ord.ring.zero) (congrArg Quad.im h0) hi)))))
      | .inr (.inl _), .inr (.inr hi) =>
        False.elim (ord.ltIrrefl ord.ring.zero
          (Eq.subst (motive := ord.lt ord.ring.zero) hzN
            (hNormPos z (fun h0 => ord.ltIrrefl ord.ring.zero
              (Eq.subst (motive := ord.lt ord.ring.zero) (congrArg Quad.im h0) hi)))))
    | .inr hwN =>
      match ord.ltTrichotomy w.re ord.ring.zero, ord.ltTrichotomy w.im ord.ring.zero with
      | .inr (.inl hr), .inr (.inl hi) => .inr (Quad.ext hr hi)
      | .inl hr, _ =>
        False.elim (ord.ltIrrefl ord.ring.zero
          (Eq.subst (motive := ord.lt ord.ring.zero) hwN
            (hNormPos w (fun h0 => ord.ltIrrefl ord.ring.zero
              (Eq.subst (motive := fun x => ord.lt x ord.ring.zero) (congrArg Quad.re h0) hr)))))
      | .inr (.inr hr), _ =>
        False.elim (ord.ltIrrefl ord.ring.zero
          (Eq.subst (motive := ord.lt ord.ring.zero) hwN
            (hNormPos w (fun h0 => ord.ltIrrefl ord.ring.zero
              (Eq.subst (motive := ord.lt ord.ring.zero) (congrArg Quad.re h0) hr)))))
      | .inr (.inl _), .inl hi =>
        False.elim (ord.ltIrrefl ord.ring.zero
          (Eq.subst (motive := ord.lt ord.ring.zero) hwN
            (hNormPos w (fun h0 => ord.ltIrrefl ord.ring.zero
              (Eq.subst (motive := fun x => ord.lt x ord.ring.zero) (congrArg Quad.im h0) hi)))))
      | .inr (.inl _), .inr (.inr hi) =>
        False.elim (ord.ltIrrefl ord.ring.zero
          (Eq.subst (motive := ord.lt ord.ring.zero) hwN
            (hNormPos w (fun h0 => ord.ltIrrefl ord.ring.zero
              (Eq.subst (motive := ord.lt ord.ring.zero) (congrArg Quad.im h0) hi)))))⟩

theorem complexNoZeroDivisors {R : Type u} (ord : OrderedRingData R) :
    IsDomain (quadCommRing ord.ring (ord.ring.neg ord.ring.one)) :=
  negPosAlphaNoZeroDivisors ord
    (Eq.subst (motive := ord.lt ord.ring.zero) (crNegNeg ord.ring ord.ring.one).symm (ordZeroLtOne ord))

/-- **Flagship (§2):** Among the three canonical signs `α ∈ {0, +1, -1}` over any
`OrderedRingData R`, only `α = -1` (complex numbers) yields an integral domain. -/
theorem complexUniqueDomainAmongThreeSigns {R : Type u} (ord : OrderedRingData R) :
    ¬ IsDomain (quadCommRing ord.ring ord.ring.zero) ∧
    ¬ IsDomain (quadCommRing ord.ring ord.ring.one) ∧
    IsDomain (quadCommRing ord.ring (ord.ring.neg ord.ring.one)) :=
  ⟨notDomainOfZeroDivisors (dualHasNilpotentZeroDivisor ord.ring ord.oneNeZero).2.2,
   notDomainOfZeroDivisors (splitHasNullConeZeroDivisors ord.ring ord.oneNeZero).2.2.2,
   complexNoZeroDivisors ord⟩

theorem complexUniqueDomainAmongThreeSignsIff {R : Type u} (ord : OrderedRingData R)
    {α : R} (hSign : α = ord.ring.zero ∨ α = ord.ring.one ∨ α = ord.ring.neg ord.ring.one) :
    IsDomain (quadCommRing ord.ring α) ↔ α = ord.ring.neg ord.ring.one :=
  have hTri := complexUniqueDomainAmongThreeSigns ord
  ⟨fun hDom =>
    match hSign with
    | .inl h0 => False.elim (hTri.1 (Eq.subst (motive := fun a => IsDomain (quadCommRing ord.ring a)) h0 hDom))
    | .inr (.inl h1) => False.elim (hTri.2.1 (Eq.subst (motive := fun a => IsDomain (quadCommRing ord.ring a)) h1 hDom))
    | .inr (.inr hm1) => hm1,
   fun h => Eq.subst (motive := fun a => IsDomain (quadCommRing ord.ring a)) h.symm hTri.2.2⟩

/-- **Universal Property of Quadratic Extension (`R[j]/(j² = α)`):**
for any `α : R`, commutative ring `S`, ring hom `f : R → S`, and `u : S` with `u² = f(α)`, there
exists a unique (pointwise) ring hom `lift : Quad R → S` extending `f` with `lift j = u`. -/
theorem quadUniversalProperty {R : Type u} {S : Type v}
    (rc : CommRingData R) (α : R) (sc : CommRingData S) (f : RingHom rc sc)
    (u : S) (hu : sc.mul u u = f.toFun α) :
    ∃ lift : RingHom (quadCommRing rc α) sc,
      (∀ r : R, lift.toFun (quadEmbed rc r) = f.toFun r) ∧
      lift.toFun (quadAxis rc) = u ∧
      (∀ g : RingHom (quadCommRing rc α) sc,
        (∀ r : R, g.toFun (quadEmbed rc r) = f.toFun r) →
        g.toFun (quadAxis rc) = u →
        ∀ z : Quad R, g.toFun z = lift.toFun z) :=
  let liftFn : Quad R → S := fun z => sc.add (f.toFun z.re) (sc.mul (f.toFun z.im) u)
  let lift : RingHom (quadCommRing rc α) sc :=
    { toFun := liftFn
      mapZero :=
        (congr2 sc.add f.mapZero ((congrArg (fun w => sc.mul w u) f.mapZero).trans (sc.zeroMul u))).trans
          (sc.zeroAdd sc.zero)
      mapOne :=
        (congr2 sc.add f.mapOne ((congrArg (fun w => sc.mul w u) f.mapZero).trans (sc.zeroMul u))).trans
          (sc.addZero sc.one)
      mapAdd := fun a b =>
        calc sc.add (f.toFun (rc.add a.re b.re)) (sc.mul (f.toFun (rc.add a.im b.im)) u)
            = sc.add (sc.add (f.toFun a.re) (f.toFun b.re))
                     (sc.add (sc.mul (f.toFun a.im) u) (sc.mul (f.toFun b.im) u)) :=
                congr2 sc.add (f.mapAdd _ _)
                  ((congrArg (fun w => sc.mul w u) (f.mapAdd _ _)).trans (sc.rightDistrib _ _ u))
          _ = sc.add (liftFn a) (liftFn b) := crAddInterchange sc _ _ _ _
      mapNeg := fun a =>
        (congr2 sc.add (f.mapNeg a.re)
          ((congrArg (fun w => sc.mul w u) (f.mapNeg a.im)).trans (sc.negMul _ u))).trans
          (crNegAdd sc _ _).symm
      mapMul := fun a b =>
        let ar := f.toFun a.re; let ai := f.toFun a.im
        let br := f.toFun b.re; let bi := f.toFun b.im
        have hRe : f.toFun (rc.add (rc.mul a.re b.re) (rc.mul α (rc.mul a.im b.im))) =
            sc.add (sc.mul ar br) (sc.mul (sc.mul ai u) (sc.mul bi u)) :=
          calc f.toFun (rc.add (rc.mul a.re b.re) (rc.mul α (rc.mul a.im b.im)))
              = sc.add (sc.mul ar br) (sc.mul (f.toFun α) (sc.mul ai bi)) :=
                  (f.mapAdd _ _).trans
                    (congr2 sc.add (f.mapMul _ _)
                      ((f.mapMul _ _).trans (congrArg (sc.mul (f.toFun α)) (f.mapMul _ _))))
            _ = sc.add (sc.mul ar br) (sc.mul (sc.mul ai bi) (f.toFun α)) :=
                  congrArg (sc.add _) (sc.mulComm (f.toFun α) (sc.mul ai bi))
            _ = sc.add (sc.mul ar br) (sc.mul (sc.mul ai bi) (sc.mul u u)) :=
                  congrArg (fun w => sc.add (sc.mul ar br) (sc.mul (sc.mul ai bi) w)) hu.symm
            _ = sc.add (sc.mul ar br) (sc.mul (sc.mul ai u) (sc.mul bi u)) :=
                  congrArg (sc.add _) (crMulInterchange sc ai bi u u)
        have hIm : sc.mul (f.toFun (rc.add (rc.mul a.re b.im) (rc.mul a.im b.re))) u =
            sc.add (sc.mul ar (sc.mul bi u)) (sc.mul (sc.mul ai u) br) :=
          calc sc.mul (f.toFun (rc.add (rc.mul a.re b.im) (rc.mul a.im b.re))) u
              = sc.add (sc.mul (sc.mul ar bi) u) (sc.mul (sc.mul ai br) u) :=
                  (congrArg (fun w => sc.mul w u)
                    ((f.mapAdd _ _).trans (congr2 sc.add (f.mapMul _ _) (f.mapMul _ _)))).trans
                    (sc.rightDistrib _ _ u)
            _ = sc.add (sc.mul ar (sc.mul bi u)) (sc.mul (sc.mul ai u) br) :=
                  congr2 sc.add (sc.mulAssoc ar bi u)
                    ((sc.mulAssoc ai br u).trans
                      ((congrArg (sc.mul ai) (sc.mulComm br u)).trans (sc.mulAssoc ai u br).symm))
        calc liftFn (quadMul rc α a b)
            = sc.add (sc.add (sc.mul ar br) (sc.mul (sc.mul ai u) (sc.mul bi u)))
                     (sc.add (sc.mul ar (sc.mul bi u)) (sc.mul (sc.mul ai u) br)) :=
                congr2 sc.add hRe hIm
          _ = sc.add (sc.add (sc.mul ar br) (sc.mul ar (sc.mul bi u)))
                     (sc.add (sc.mul (sc.mul ai u) br) (sc.mul (sc.mul ai u) (sc.mul bi u))) :=
                (crAddInterchange sc _ _ _ _).trans
                  (congrArg (sc.add _) (sc.addComm _ _))
          _ = sc.mul (liftFn a) (liftFn b) :=
                (congr2 sc.add (sc.leftDistrib ar br (sc.mul bi u)).symm
                  (sc.leftDistrib (sc.mul ai u) br (sc.mul bi u)).symm).trans
                  (sc.rightDistrib ar (sc.mul ai u) (liftFn b)).symm }
  ⟨lift,
   fun r => (congrArg (sc.add (f.toFun r))
     ((congrArg (fun w => sc.mul w u) f.mapZero).trans (sc.zeroMul u))).trans (sc.addZero _),
   (congr2 sc.add f.mapZero
     ((congrArg (fun w => sc.mul w u) f.mapOne).trans (sc.oneMul u))).trans (sc.zeroAdd u),
   fun g hReal hAxis z =>
     have hDecomp : z = quadAdd rc (quadEmbed rc z.re)
         (quadMul rc α (quadEmbed rc z.im) (quadAxis rc)) :=
       Quad.ext
         ((congrArg (rc.add z.re)
           (congr2 rc.add (rc.mulZero z.im)
             ((congrArg (rc.mul α) (rc.zeroMul rc.one)).trans (rc.mulZero α)))).trans
           ((congrArg (rc.add z.re) (rc.zeroAdd rc.zero)).trans (rc.addZero z.re))).symm
         ((congrArg (rc.add rc.zero)
           ((congrArg (rc.add (rc.mul z.im rc.one)) (rc.zeroMul rc.zero)).trans
             ((rc.addZero (rc.mul z.im rc.one)).trans (rc.mulOne z.im)))).trans
           (rc.zeroAdd z.im)).symm
     calc g.toFun z
         = g.toFun (quadAdd rc (quadEmbed rc z.re)
             (quadMul rc α (quadEmbed rc z.im) (quadAxis rc))) := congrArg g.toFun hDecomp
       _ = sc.add (g.toFun (quadEmbed rc z.re))
             (sc.mul (g.toFun (quadEmbed rc z.im)) (g.toFun (quadAxis rc))) :=
             (g.mapAdd _ _).trans (congrArg (sc.add _) (g.mapMul _ _))
       _ = liftFn z := congr2 sc.add (hReal z.re) (congr2 sc.mul (hReal z.im) hAxis)⟩

/-- **Universal Property of Complex Extension (`R[i]`, `α = -1`):**
corollary of `quadUniversalProperty` for `u² = -1`. -/
theorem complexUniversalProperty {R : Type u} {S : Type v}
    (rc : CommRingData R) (sc : CommRingData S) (f : RingHom rc sc)
    (u : S) (hu : sc.mul u u = sc.neg sc.one) :
    ∃ lift : RingHom (quadCommRing rc (rc.neg rc.one)) sc,
      (∀ r : R, lift.toFun (quadEmbed rc r) = f.toFun r) ∧
      lift.toFun (quadAxis rc) = u ∧
      (∀ g : RingHom (quadCommRing rc (rc.neg rc.one)) sc,
        (∀ r : R, g.toFun (quadEmbed rc r) = f.toFun r) →
        g.toFun (quadAxis rc) = u →
        ∀ z : Quad R, g.toFun z = lift.toFun z) :=
  quadUniversalProperty rc (rc.neg rc.one) sc f u
    (hu.trans ((congrArg sc.neg f.mapOne.symm).trans (f.mapNeg rc.one).symm))

/-- **Universal Property of Split-Complex Extension (`R[j]`, `α = +1`):**
corollary of `quadUniversalProperty` for `u² = 1`. -/
theorem splitUniversalProperty {R : Type u} {S : Type v}
    (rc : CommRingData R) (sc : CommRingData S) (f : RingHom rc sc)
    (u : S) (hu : sc.mul u u = sc.one) :
    ∃ lift : RingHom (quadCommRing rc rc.one) sc,
      (∀ r : R, lift.toFun (quadEmbed rc r) = f.toFun r) ∧
      lift.toFun (quadAxis rc) = u ∧
      (∀ g : RingHom (quadCommRing rc rc.one) sc,
        (∀ r : R, g.toFun (quadEmbed rc r) = f.toFun r) →
        g.toFun (quadAxis rc) = u →
        ∀ z : Quad R, g.toFun z = lift.toFun z) :=
  quadUniversalProperty rc rc.one sc f u (hu.trans f.mapOne.symm)

/-- **Universal Property of Dual Numbers (`R[ε]`, `α = 0`):**
corollary of `quadUniversalProperty` for `u² = 0`. -/
theorem dualUniversalProperty {R : Type u} {S : Type v}
    (rc : CommRingData R) (sc : CommRingData S) (f : RingHom rc sc)
    (u : S) (hu : sc.mul u u = sc.zero) :
    ∃ lift : RingHom (quadCommRing rc rc.zero) sc,
      (∀ r : R, lift.toFun (quadEmbed rc r) = f.toFun r) ∧
      lift.toFun (quadAxis rc) = u ∧
      (∀ g : RingHom (quadCommRing rc rc.zero) sc,
        (∀ r : R, g.toFun (quadEmbed rc r) = f.toFun r) →
        g.toFun (quadAxis rc) = u →
        ∀ z : Quad R, g.toFun z = lift.toFun z) :=
  quadUniversalProperty rc rc.zero sc f u (hu.trans f.mapZero.symm)

/-! ## §3. Constructive Gaussian Rational Field `GaussFrac A` (`ℚ(i)`) -/

/-- Formal Gaussian rational `num / (denPred + 1)` over any `InitialUnfolding A` (zero `Quot`). -/
structure GaussFrac (A : Type u) : Type u where
  num : Quad (Signed A)
  denPred : A

private abbrev ziRing {A : Type u} (N : InitialUnfolding A) : CommRingData (Quad (Signed A)) :=
  quadCommRing (signedCommRing N) (signedNeg (signedOne N))

private theorem ziIsDomain {A : Type u} (N : InitialUnfolding A) : IsDomain (ziRing N) :=
  complexNoZeroDivisors (signedOrderedRing N)

private def fracDen {A : Type u} (x : GaussFrac A) : Signed A := .pos x.denPred

private def fracDenQ {A : Type u} (N : InitialUnfolding A) (x : GaussFrac A) : Quad (Signed A) :=
  quadEmbed (signedCommRing N) (fracDen x)

private theorem fracDenNeZero {A : Type u} (x : GaussFrac A) : fracDen x ≠ .zero :=
  signedPosNeZero x.denPred

private theorem fracDenQNeZero {A : Type u} (N : InitialUnfolding A) (x : GaussFrac A) :
    fracDenQ N x ≠ quadZero (signedCommRing N) :=
  fun h => fracDenNeZero x (congrArg Quad.re h)

private theorem ziMulEmbed {A : Type u} (N : InitialUnfolding A) (s : Signed A) (z : Quad (Signed A)) :
    (ziRing N).mul (quadEmbed (signedCommRing N) s) z = quadScale (signedCommRing N) s z :=
  quadMulEmbed (signedCommRing N) (signedNeg (signedOne N)) s z

private theorem ziEmbedMul {A : Type u} (N : InitialUnfolding A) (s t : Signed A) :
    (ziRing N).mul (quadEmbed (signedCommRing N) s) (quadEmbed (signedCommRing N) t) =
      quadEmbed (signedCommRing N) (signedMul N s t) :=
  (ziMulEmbed N s (quadEmbed (signedCommRing N) t)).trans
    (Quad.ext rfl (signedCommRing N |>.mulZero s))

private theorem ziScaleEqMul {A : Type u} (N : InitialUnfolding A) (s : Signed A) (z : Quad (Signed A)) :
    quadScale (signedCommRing N) s z = (ziRing N).mul z (quadEmbed (signedCommRing N) s) :=
  (ziMulEmbed N s z).symm.trans ((ziRing N).mulComm _ _)

/-- Cross-multiplication equivalence relation on `GaussFrac A`. -/
def fracEq {A : Type u} (N : InitialUnfolding A) (x y : GaussFrac A) : Prop :=
  (ziRing N).mul x.num (fracDenQ N y) = (ziRing N).mul y.num (fracDenQ N x)

theorem fracEqRefl {A : Type u} (N : InitialUnfolding A) (x : GaussFrac A) : fracEq N x x := rfl

theorem fracEqSymm {A : Type u} (N : InitialUnfolding A) {x y : GaussFrac A}
    (h : fracEq N x y) : fracEq N y x := h.symm

theorem fracEqTrans {A : Type u} (N : InitialUnfolding A) {x y z : GaussFrac A}
    (h1 : fracEq N x y) (h2 : fracEq N y z) : fracEq N x z :=
  let zr := ziRing N
  have hMul : zr.mul (zr.mul x.num (fracDenQ N z)) (fracDenQ N y) =
      zr.mul (zr.mul z.num (fracDenQ N x)) (fracDenQ N y) :=
    calc zr.mul (zr.mul x.num (fracDenQ N z)) (fracDenQ N y)
        = zr.mul (zr.mul x.num (fracDenQ N y)) (fracDenQ N z) :=
            (zr.mulAssoc _ _ _).trans ((congrArg (zr.mul x.num) (zr.mulComm _ _)).trans (zr.mulAssoc _ _ _).symm)
      _ = zr.mul (zr.mul y.num (fracDenQ N x)) (fracDenQ N z) := congrArg (fun w => zr.mul w _) h1
      _ = zr.mul (zr.mul y.num (fracDenQ N z)) (fracDenQ N x) :=
            (zr.mulAssoc _ _ _).trans ((congrArg (zr.mul y.num) (zr.mulComm _ _)).trans (zr.mulAssoc _ _ _).symm)
      _ = zr.mul (zr.mul z.num (fracDenQ N y)) (fracDenQ N x) := congrArg (fun w => zr.mul w _) h2
      _ = zr.mul (zr.mul z.num (fracDenQ N x)) (fracDenQ N y) :=
            (zr.mulAssoc _ _ _).trans ((congrArg (zr.mul z.num) (zr.mulComm _ _)).trans (zr.mulAssoc _ _ _).symm)
  domainMulRightCancel (ziIsDomain N) (fracDenQNeZero N y) hMul

theorem fracEqEquiv {A : Type u} (N : InitialUnfolding A) : Equivalence (fracEq N) :=
  ⟨fracEqRefl N, fun h => fracEqSymm N h, fun h1 h2 => fracEqTrans N h1 h2⟩

def fracZero {A : Type u} (N : InitialUnfolding A) : GaussFrac A :=
  ⟨quadZero (signedCommRing N), N.zero⟩

def fracOne {A : Type u} (N : InitialUnfolding A) : GaussFrac A :=
  ⟨quadOne (signedCommRing N), N.zero⟩

def fracI {A : Type u} (N : InitialUnfolding A) : GaussFrac A :=
  ⟨quadAxis (signedCommRing N), N.zero⟩

def fracAdd {A : Type u} (N : InitialUnfolding A) (x y : GaussFrac A) : GaussFrac A :=
  ⟨(ziRing N).add ((ziRing N).mul x.num (fracDenQ N y)) ((ziRing N).mul y.num (fracDenQ N x)),
   posMulPred N x.denPred y.denPred⟩

def fracNeg {A : Type u} (N : InitialUnfolding A) (x : GaussFrac A) : GaussFrac A :=
  ⟨(ziRing N).neg x.num, x.denPred⟩

def fracMul {A : Type u} (N : InitialUnfolding A) (x y : GaussFrac A) : GaussFrac A :=
  ⟨(ziRing N).mul x.num y.num, posMulPred N x.denPred y.denPred⟩

/-- Constructive total multiplicative inverse in `GaussFrac A`:
for `x.num ≠ 0`, `normSq x.num = .pos m` constructively yields `(fracDen x * conj x.num) / (m + 1)`.
**Total fallback at zero:** when `fracEq N x (fracZero N)` (i.e. `normSq x.num = .zero`), returns `fracZero N`. -/
def fracInv {A : Type u} (N : InitialUnfolding A) (x : GaussFrac A) : GaussFrac A :=
  match normSq (signedCommRing N) x.num with
  | .pos m => ⟨(ziRing N).mul (conj (signedCommRing N) x.num) (fracDenQ N x), m⟩
  | .zero => fracZero N
  | .neg _ => fracZero N

private theorem fracDenQAdd {A : Type u} (N : InitialUnfolding A) (x y : GaussFrac A) :
    fracDenQ N (fracAdd N x y) = (ziRing N).mul (fracDenQ N x) (fracDenQ N y) :=
  (congrArg (quadEmbed (signedCommRing N)) (signedMulPosPos N x.denPred y.denPred).symm).trans
    (ziEmbedMul N (fracDen x) (fracDen y)).symm

private theorem fracDenQMul {A : Type u} (N : InitialUnfolding A) (x y : GaussFrac A) :
    fracDenQ N (fracMul N x y) = (ziRing N).mul (fracDenQ N x) (fracDenQ N y) :=
  fracDenQAdd N x y

theorem fracEqZeroIffNumZero {A : Type u} (N : InitialUnfolding A) (x : GaussFrac A) :
    fracEq N x (fracZero N) ↔ x.num = quadZero (signedCommRing N) :=
  let zr := ziRing N
  have h1 : zr.mul x.num (fracDenQ N (fracZero N)) = x.num := zr.mulOne x.num
  have h2 : zr.mul (fracZero N).num (fracDenQ N x) = zr.zero := zr.zeroMul (fracDenQ N x)
  ⟨fun h => h1.symm.trans (h.trans h2), fun h => h1.trans (h.trans h2.symm)⟩

theorem fracAddCongr {A : Type u} (N : InitialUnfolding A) {x₁ x₂ y₁ y₂ : GaussFrac A}
    (hx : fracEq N x₁ x₂) (hy : fracEq N y₁ y₂) :
    fracEq N (fracAdd N x₁ y₁) (fracAdd N x₂ y₂) :=
  let zr := ziRing N
  let dx₁ := fracDenQ N x₁; let dx₂ := fracDenQ N x₂
  let dy₁ := fracDenQ N y₁; let dy₂ := fracDenQ N y₂
  have t1 : zr.mul (zr.mul x₁.num dy₁) (zr.mul dx₂ dy₂) =
      zr.mul (zr.mul x₂.num dy₂) (zr.mul dx₁ dy₁) :=
    calc zr.mul (zr.mul x₁.num dy₁) (zr.mul dx₂ dy₂)
        = zr.mul (zr.mul x₁.num dx₂) (zr.mul dy₁ dy₂) := crMulInterchange zr x₁.num dy₁ dx₂ dy₂
      _ = zr.mul (zr.mul x₂.num dx₁) (zr.mul dy₁ dy₂) := congrArg (fun w => zr.mul w (zr.mul dy₁ dy₂)) hx
      _ = zr.mul (zr.mul x₂.num dx₁) (zr.mul dy₂ dy₁) := congrArg (zr.mul (zr.mul x₂.num dx₁)) (zr.mulComm dy₁ dy₂)
      _ = zr.mul (zr.mul x₂.num dy₂) (zr.mul dx₁ dy₁) := crMulInterchange zr x₂.num dx₁ dy₂ dy₁
  have t2 : zr.mul (zr.mul y₁.num dx₁) (zr.mul dx₂ dy₂) =
      zr.mul (zr.mul y₂.num dx₂) (zr.mul dx₁ dy₁) :=
    calc zr.mul (zr.mul y₁.num dx₁) (zr.mul dx₂ dy₂)
        = zr.mul (zr.mul y₁.num dx₁) (zr.mul dy₂ dx₂) := congrArg (zr.mul (zr.mul y₁.num dx₁)) (zr.mulComm dx₂ dy₂)
      _ = zr.mul (zr.mul y₁.num dy₂) (zr.mul dx₁ dx₂) := crMulInterchange zr y₁.num dx₁ dy₂ dx₂
      _ = zr.mul (zr.mul y₂.num dy₁) (zr.mul dx₁ dx₂) := congrArg (fun w => zr.mul w (zr.mul dx₁ dx₂)) hy
      _ = zr.mul (zr.mul y₂.num dy₁) (zr.mul dx₂ dx₁) := congrArg (zr.mul (zr.mul y₂.num dy₁)) (zr.mulComm dx₁ dx₂)
      _ = zr.mul (zr.mul y₂.num dx₂) (zr.mul dy₁ dx₁) := crMulInterchange zr y₂.num dy₁ dx₂ dx₁
      _ = zr.mul (zr.mul y₂.num dx₂) (zr.mul dx₁ dy₁) := congrArg (zr.mul (zr.mul y₂.num dx₂)) (zr.mulComm dy₁ dx₁)
  calc zr.mul (fracAdd N x₁ y₁).num (fracDenQ N (fracAdd N x₂ y₂))
      = zr.mul (zr.add (zr.mul x₁.num dy₁) (zr.mul y₁.num dx₁)) (zr.mul dx₂ dy₂) :=
          congrArg (zr.mul (fracAdd N x₁ y₁).num) (fracDenQAdd N x₂ y₂)
    _ = zr.add (zr.mul (zr.mul x₁.num dy₁) (zr.mul dx₂ dy₂))
               (zr.mul (zr.mul y₁.num dx₁) (zr.mul dx₂ dy₂)) := zr.rightDistrib _ _ _
    _ = zr.add (zr.mul (zr.mul x₂.num dy₂) (zr.mul dx₁ dy₁))
               (zr.mul (zr.mul y₂.num dx₂) (zr.mul dx₁ dy₁)) := congr2 zr.add t1 t2
    _ = zr.mul (zr.add (zr.mul x₂.num dy₂) (zr.mul y₂.num dx₂)) (zr.mul dx₁ dy₁) :=
          (zr.rightDistrib _ _ _).symm
    _ = zr.mul (fracAdd N x₂ y₂).num (fracDenQ N (fracAdd N x₁ y₁)) :=
          congrArg (zr.mul (fracAdd N x₂ y₂).num) (fracDenQAdd N x₁ y₁).symm

theorem fracNegCongr {A : Type u} (N : InitialUnfolding A) {x y : GaussFrac A}
    (h : fracEq N x y) : fracEq N (fracNeg N x) (fracNeg N y) :=
  let zr := ziRing N
  ((zr.negMul x.num (fracDenQ N y)).trans (congrArg zr.neg h)).trans (zr.negMul y.num (fracDenQ N x)).symm

theorem fracMulCongr {A : Type u} (N : InitialUnfolding A) {x₁ x₂ y₁ y₂ : GaussFrac A}
    (hx : fracEq N x₁ x₂) (hy : fracEq N y₁ y₂) :
    fracEq N (fracMul N x₁ y₁) (fracMul N x₂ y₂) :=
  let zr := ziRing N
  calc zr.mul (zr.mul x₁.num y₁.num) (fracDenQ N (fracMul N x₂ y₂))
      = zr.mul (zr.mul x₁.num y₁.num) (zr.mul (fracDenQ N x₂) (fracDenQ N y₂)) :=
          congrArg (zr.mul _) (fracDenQMul N x₂ y₂)
    _ = zr.mul (zr.mul x₁.num (fracDenQ N x₂)) (zr.mul y₁.num (fracDenQ N y₂)) :=
          crMulInterchange zr _ _ _ _
    _ = zr.mul (zr.mul x₂.num (fracDenQ N x₁)) (zr.mul y₂.num (fracDenQ N y₁)) :=
          congr2 zr.mul hx hy
    _ = zr.mul (zr.mul x₂.num y₂.num) (zr.mul (fracDenQ N x₁) (fracDenQ N y₁)) :=
          crMulInterchange zr _ _ _ _
    _ = zr.mul (zr.mul x₂.num y₂.num) (fracDenQ N (fracMul N x₁ y₁)) :=
          congrArg (zr.mul _) (fracDenQMul N x₁ y₁).symm

theorem fracMulInvRight {A : Type u} (N : InitialUnfolding A) {x : GaussFrac A}
    (hx : ¬ fracEq N x (fracZero N)) :
    fracEq N (fracMul N x (fracInv N x)) (fracOne N) :=
  let rc := signedCommRing N
  let zr := ziRing N
  have hNumNe : x.num ≠ quadZero rc := fun h0 => hx ((fracEqZeroIffNumZero N x).mpr h0)
  have hPos : signedLt N .zero (normSq rc x.num) := normSqPosOfNeZero (signedOrderedRing N) hNumNe
  match hN : normSq rc x.num, hPos with
  | .pos m, _ =>
    have hInv : fracInv N x = ⟨zr.mul (conj rc x.num) (fracDenQ N x), m⟩ :=
      congrArg (fun s => match s with
        | .pos k => (⟨zr.mul (conj rc x.num) (fracDenQ N x), k⟩ : GaussFrac A)
        | .zero => fracZero N
        | .neg _ => fracZero N) hN
    have hDenEq : fracDenQ N (fracMul N x (fracInv N x)) =
        zr.mul (fracDenQ N x) (quadEmbed rc (.pos m)) :=
      (fracDenQMul N x (fracInv N x)).trans (congrArg (zr.mul (fracDenQ N x)) (congrArg (fracDenQ N) hInv))
    have hNumEq : (fracMul N x (fracInv N x)).num =
        zr.mul (fracDenQ N x) (quadEmbed rc (.pos m)) :=
      calc zr.mul x.num (fracInv N x).num
          = zr.mul x.num (zr.mul (conj rc x.num) (fracDenQ N x)) := congrArg (zr.mul x.num) (congrArg GaussFrac.num hInv)
        _ = zr.mul (zr.mul x.num (conj rc x.num)) (fracDenQ N x) := (zr.mulAssoc _ _ _).symm
        _ = zr.mul (quadEmbed rc (normSq rc x.num)) (fracDenQ N x) :=
              congrArg (fun w => zr.mul w _) (mulConjEqNormSq rc x.num)
        _ = zr.mul (quadEmbed rc (.pos m)) (fracDenQ N x) :=
              congrArg (fun w => zr.mul (quadEmbed rc w) _) hN
        _ = zr.mul (fracDenQ N x) (quadEmbed rc (.pos m)) := zr.mulComm _ _
    (zr.mulOne _).trans (hNumEq.trans (hDenEq.symm.trans (zr.oneMul _).symm))
  | .zero, hp => False.elim (signedLtIrrefl N .zero hp)
  | .neg p, hp =>
    have hBad : lt N (N.step p) N.zero :=
      Eq.subst (motive := fun w => lt N w _) (N.addZeroLeft (N.step p))
        (Eq.subst (motive := lt N _) (N.addZeroLeft N.zero) hp)
    False.elim (notLtZero N (N.step p) hBad)

/-- Constructive commutative ring record modulo an explicit `Equivalence eqv` (zero `Quot`). -/
structure SetoidCommRing (Q : Type u) (eqv : Q → Q → Prop) where
  equiv : Equivalence eqv
  zero : Q
  one : Q
  add : Q → Q → Q
  neg : Q → Q
  mul : Q → Q → Q
  addCongr : ∀ {a₁ a₂ b₁ b₂}, eqv a₁ a₂ → eqv b₁ b₂ → eqv (add a₁ b₁) (add a₂ b₂)
  negCongr : ∀ {a b}, eqv a b → eqv (neg a) (neg b)
  mulCongr : ∀ {a₁ a₂ b₁ b₂}, eqv a₁ a₂ → eqv b₁ b₂ → eqv (mul a₁ b₁) (mul a₂ b₂)
  addAssoc : ∀ a b c, eqv (add (add a b) c) (add a (add b c))
  addComm : ∀ a b, eqv (add a b) (add b a)
  zeroAdd : ∀ a, eqv (add zero a) a
  addLeftNeg : ∀ a, eqv (add (neg a) a) zero
  mulAssoc : ∀ a b c, eqv (mul (mul a b) c) (mul a (mul b c))
  mulComm : ∀ a b, eqv (mul a b) (mul b a)
  oneMul : ∀ a, eqv (mul one a) a
  leftDistrib : ∀ a b c, eqv (mul a (add b c)) (add (mul a b) (mul a c))

theorem fracAddAssoc {A : Type u} (N : InitialUnfolding A) (x y z : GaussFrac A) :
    fracEq N (fracAdd N (fracAdd N x y) z) (fracAdd N x (fracAdd N y z)) :=
  let zr := ziRing N
  let dx := fracDenQ N x; let dy := fracDenQ N y; let dz := fracDenQ N z
  have hDenL : fracDenQ N (fracAdd N (fracAdd N x y) z) = zr.mul (zr.mul dx dy) dz :=
    (fracDenQAdd N _ _).trans (congrArg (fun w => zr.mul w dz) (fracDenQAdd N x y))
  have hDenR : fracDenQ N (fracAdd N x (fracAdd N y z)) = zr.mul dx (zr.mul dy dz) :=
    (fracDenQAdd N _ _).trans (congrArg (zr.mul dx) (fracDenQAdd N y z))
  have hNumL : (fracAdd N (fracAdd N x y) z).num =
      zr.add (zr.add (zr.mul x.num (zr.mul dy dz)) (zr.mul y.num (zr.mul dx dz)))
             (zr.mul z.num (zr.mul dx dy)) :=
    calc zr.add (zr.mul (zr.add (zr.mul x.num dy) (zr.mul y.num dx)) dz)
                (zr.mul z.num (fracDenQ N (fracAdd N x y)))
        = zr.add (zr.add (zr.mul (zr.mul x.num dy) dz) (zr.mul (zr.mul y.num dx) dz))
                 (zr.mul z.num (zr.mul dx dy)) :=
            congr2 zr.add (zr.rightDistrib _ _ dz) (congrArg (zr.mul z.num) (fracDenQAdd N x y))
      _ = _ := congrArg (fun w => zr.add w _) (congr2 zr.add (zr.mulAssoc _ _ _) (zr.mulAssoc _ _ _))
  have hNumR : (fracAdd N x (fracAdd N y z)).num =
      zr.add (zr.add (zr.mul x.num (zr.mul dy dz)) (zr.mul y.num (zr.mul dx dz)))
             (zr.mul z.num (zr.mul dx dy)) :=
    calc zr.add (zr.mul x.num (fracDenQ N (fracAdd N y z)))
                (zr.mul (zr.add (zr.mul y.num dz) (zr.mul z.num dy)) dx)
        = zr.add (zr.mul x.num (zr.mul dy dz))
                 (zr.add (zr.mul (zr.mul y.num dz) dx) (zr.mul (zr.mul z.num dy) dx)) :=
            congr2 zr.add (congrArg (zr.mul x.num) (fracDenQAdd N y z)) (zr.rightDistrib _ _ dx)
      _ = zr.add (zr.mul x.num (zr.mul dy dz))
                 (zr.add (zr.mul y.num (zr.mul dx dz)) (zr.mul z.num (zr.mul dx dy))) :=
            congrArg (zr.add _)
              (congr2 zr.add
                ((zr.mulAssoc _ _ _).trans (congrArg (zr.mul y.num) (zr.mulComm dz dx)))
                ((zr.mulAssoc _ _ _).trans (congrArg (zr.mul z.num) (zr.mulComm dy dx))))
      _ = _ := (zr.addAssoc _ _ _).symm
  congr2 zr.mul (hNumL.trans hNumR.symm) (hDenR.trans ((zr.mulAssoc dx dy dz).symm.trans hDenL.symm))

theorem fracAddComm {A : Type u} (N : InitialUnfolding A) (x y : GaussFrac A) :
    fracEq N (fracAdd N x y) (fracAdd N y x) :=
  let zr := ziRing N
  congr2 zr.mul (zr.addComm _ _)
    ((fracDenQAdd N y x).trans ((zr.mulComm _ _).trans (fracDenQAdd N x y).symm))

theorem fracZeroAdd {A : Type u} (N : InitialUnfolding A) (x : GaussFrac A) :
    fracEq N (fracAdd N (fracZero N) x) x :=
  let zr := ziRing N
  have hNum : (fracAdd N (fracZero N) x).num = x.num :=
    (congr2 zr.add (zr.zeroMul _) (zr.mulOne _)).trans (zr.zeroAdd _)
  have hDen : fracDenQ N (fracAdd N (fracZero N) x) = fracDenQ N x :=
    (fracDenQAdd N (fracZero N) x).trans (zr.oneMul _)
  congr2 zr.mul hNum hDen.symm

theorem fracAddLeftNeg {A : Type u} (N : InitialUnfolding A) (x : GaussFrac A) :
    fracEq N (fracAdd N (fracNeg N x) x) (fracZero N) :=
  let zr := ziRing N
  have hNum : (fracAdd N (fracNeg N x) x).num = zr.zero :=
    (congrArg (fun w => zr.add w (zr.mul x.num (fracDenQ N x))) (zr.negMul x.num (fracDenQ N x))).trans
      (zr.addLeftNeg _)
  (zr.mulOne _).trans (hNum.trans (zr.zeroMul _).symm)

theorem fracMulAssoc {A : Type u} (N : InitialUnfolding A) (x y z : GaussFrac A) :
    fracEq N (fracMul N (fracMul N x y) z) (fracMul N x (fracMul N y z)) :=
  let zr := ziRing N
  have hDenL : fracDenQ N (fracMul N (fracMul N x y) z) =
      zr.mul (zr.mul (fracDenQ N x) (fracDenQ N y)) (fracDenQ N z) :=
    (fracDenQMul N _ _).trans (congrArg (fun w => zr.mul w _) (fracDenQMul N x y))
  have hDenR : fracDenQ N (fracMul N x (fracMul N y z)) =
      zr.mul (fracDenQ N x) (zr.mul (fracDenQ N y) (fracDenQ N z)) :=
    (fracDenQMul N _ _).trans (congrArg (zr.mul _) (fracDenQMul N y z))
  congr2 zr.mul (zr.mulAssoc _ _ _) (hDenR.trans ((zr.mulAssoc _ _ _).symm.trans hDenL.symm))

theorem fracMulComm {A : Type u} (N : InitialUnfolding A) (x y : GaussFrac A) :
    fracEq N (fracMul N x y) (fracMul N y x) :=
  let zr := ziRing N
  congr2 zr.mul (zr.mulComm _ _)
    ((fracDenQMul N y x).trans ((zr.mulComm _ _).trans (fracDenQMul N x y).symm))

theorem fracOneMul {A : Type u} (N : InitialUnfolding A) (x : GaussFrac A) :
    fracEq N (fracMul N (fracOne N) x) x :=
  let zr := ziRing N
  congr2 zr.mul (zr.oneMul _) ((fracDenQMul N (fracOne N) x).trans (zr.oneMul _)).symm

theorem fracInvCongr {A : Type u} (N : InitialUnfolding A) {x y : GaussFrac A}
    (h : fracEq N x y) : fracEq N (fracInv N x) (fracInv N y) :=
  let zr := ziRing N
  match hX0 : normSq (signedCommRing N) x.num with
  | .zero =>
    have hxNum : x.num = quadZero (signedCommRing N) :=
      match x.num, hX0 with
      | ⟨a, b⟩, hSq =>
        have ha0 : a = .zero :=
          match (signedOrderedRing N).ltTrichotomy a .zero with
          | .inr (.inl h0) => h0
          | .inl hn => False.elim ((signedOrderedRing N).ltIrrefl .zero
              (Eq.subst (motive := signedLt N .zero) hSq
                (ordZeroLtAddOfPosNonneg (signedOrderedRing N)
                  (ordZeroLtSqOfNeZero (signedOrderedRing N) (fun h0 => (signedOrderedRing N).ltIrrefl _ (Eq.subst (motive := fun w => signedLt N w _) h0 hn)))
                  (ordSqNonneg (signedOrderedRing N) b))))
          | .inr (.inr hp) => False.elim ((signedOrderedRing N).ltIrrefl .zero
              (Eq.subst (motive := signedLt N .zero) hSq
                (ordZeroLtAddOfPosNonneg (signedOrderedRing N)
                  ((signedOrderedRing N).mulPos hp hp)
                  (ordSqNonneg (signedOrderedRing N) b))))
        have hb0 : b = .zero :=
          match (signedOrderedRing N).ltTrichotomy b .zero with
          | .inr (.inl h0) => h0
          | .inl hn => False.elim ((signedOrderedRing N).ltIrrefl .zero
              (Eq.subst (motive := signedLt N .zero) (((signedCommRing N).addComm _ _).trans hSq)
                (ordZeroLtAddOfPosNonneg (signedOrderedRing N)
                  (ordZeroLtSqOfNeZero (signedOrderedRing N) (fun h0 => (signedOrderedRing N).ltIrrefl _ (Eq.subst (motive := fun w => signedLt N w _) h0 hn)))
                  (ordSqNonneg (signedOrderedRing N) a))))
          | .inr (.inr hp) => False.elim ((signedOrderedRing N).ltIrrefl .zero
              (Eq.subst (motive := signedLt N .zero) (((signedCommRing N).addComm _ _).trans hSq)
                (ordZeroLtAddOfPosNonneg (signedOrderedRing N)
                  ((signedOrderedRing N).mulPos hp hp)
                  (ordSqNonneg (signedOrderedRing N) a))))
        Quad.ext ha0 hb0
    have hxZ : fracEq N x (fracZero N) := (fracEqZeroIffNumZero N x).mpr hxNum
    have hyZ : fracEq N y (fracZero N) := fracEqTrans N (fracEqSymm N h) hxZ
    have hYNum : y.num = quadZero (signedCommRing N) := (fracEqZeroIffNumZero N y).mp hyZ
    have hY0 : normSq (signedCommRing N) y.num = .zero :=
      (congrArg (normSq (signedCommRing N)) hYNum).trans
        ((congr2 (signedAdd N) (signedCommRing N |>.zeroMul _) (signedCommRing N |>.zeroMul _)).trans
          (signedZeroAdd N .zero))
    have hInvX : fracInv N x = fracZero N :=
      congrArg (fun s => match s with
        | .pos k => (⟨zr.mul (conj (signedCommRing N) x.num) (fracDenQ N x), k⟩ : GaussFrac A)
        | .zero => fracZero N
        | .neg _ => fracZero N) hX0
    have hInvY : fracInv N y = fracZero N :=
      congrArg (fun s => match s with
        | .pos k => (⟨zr.mul (conj (signedCommRing N) y.num) (fracDenQ N y), k⟩ : GaussFrac A)
        | .zero => fracZero N
        | .neg _ => fracZero N) hY0
    Eq.subst (motive := fun w => fracEq N w (fracInv N y)) hInvX.symm
      (Eq.subst (motive := fracEq N (fracZero N)) hInvY.symm (fracEqRefl N (fracZero N)))
  | .neg p =>
    have hxNe : x.num ≠ quadZero (signedCommRing N) := fun h0 =>
      have hZ : normSq (signedCommRing N) x.num = .zero :=
        (congrArg (normSq (signedCommRing N)) h0).trans
          ((congr2 (signedAdd N) (signedCommRing N |>.zeroMul _) (signedCommRing N |>.zeroMul _)).trans
            (signedZeroAdd N .zero))
      signedNegNeZero p (hX0.symm.trans hZ)
    have hPos : signedLt N .zero (.neg p) :=
      Eq.subst (motive := signedLt N .zero) hX0 (normSqPosOfNeZero (signedOrderedRing N) hxNe)
    False.elim (notLtZero N (N.step p)
      (Eq.subst (motive := fun w => lt N w _) (N.addZeroLeft (N.step p))
        (Eq.subst (motive := lt N _) (N.addZeroLeft N.zero) hPos)))
  | .pos _ =>
    have hxNotZ : ¬ fracEq N x (fracZero N) := fun h0 =>
      have hNum0 := (fracEqZeroIffNumZero N x).mp h0
      have hZ : normSq (signedCommRing N) x.num = .zero :=
        (congrArg (normSq (signedCommRing N)) hNum0).trans
          ((congr2 (signedAdd N) (signedCommRing N |>.zeroMul _) (signedCommRing N |>.zeroMul _)).trans
            (signedZeroAdd N .zero))
      signedPosNeZero _ (hX0.symm.trans hZ)
    have hyNotZ : ¬ fracEq N y (fracZero N) := fun h0 => hxNotZ (fracEqTrans N h h0)
    have hEqX : fracEq N (fracMul N x (fracInv N x)) (fracOne N) := fracMulInvRight N hxNotZ
    have hEqY : fracEq N (fracMul N x (fracInv N y)) (fracOne N) :=
      fracEqTrans N (fracMulCongr N h (fracEqRefl N (fracInv N y))) (fracMulInvRight N hyNotZ)
    have hCancel : fracEq N (fracMul N (fracInv N x) (fracMul N x (fracInv N x)))
        (fracMul N (fracInv N x) (fracMul N x (fracInv N y))) :=
      fracMulCongr N (fracEqRefl N (fracInv N x)) (fracEqTrans N hEqX (fracEqSymm N hEqY))
    have hAssocL : ∀ u : GaussFrac A,
        fracEq N (fracMul N (fracInv N x) (fracMul N x u)) u := fun u =>
      fracEqTrans N (fracEqSymm N (fracMulAssoc N (fracInv N x) x u))
        (fracEqTrans N (fracMulCongr N (fracEqTrans N (fracMulComm N (fracInv N x) x) hEqX) (fracEqRefl N u))
          (fracOneMul N u))
    fracEqTrans N (fracEqSymm N (hAssocL (fracInv N x))) (fracEqTrans N hCancel (hAssocL (fracInv N y)))

theorem fracLeftDistrib {A : Type u} (N : InitialUnfolding A) (x y z : GaussFrac A) :
    fracEq N (fracMul N x (fracAdd N y z)) (fracAdd N (fracMul N x y) (fracMul N x z)) :=
  let zr := ziRing N
  let dx := fracDenQ N x; let dy := fracDenQ N y; let dz := fracDenQ N z
  have hL : (fracMul N x (fracAdd N y z)).num =
      zr.add (zr.mul (zr.mul x.num y.num) dz) (zr.mul (zr.mul x.num z.num) dy) :=
    (zr.leftDistrib _ _ _).trans
      (congr2 zr.add (zr.mulAssoc _ _ _).symm (zr.mulAssoc _ _ _).symm)
  have hDL : fracDenQ N (fracMul N x (fracAdd N y z)) = zr.mul dx (zr.mul dy dz) :=
    (fracDenQMul N _ _).trans (congrArg (zr.mul dx) (fracDenQAdd N y z))
  have hR : (fracAdd N (fracMul N x y) (fracMul N x z)).num =
      zr.mul (zr.add (zr.mul (zr.mul x.num y.num) dz) (zr.mul (zr.mul x.num z.num) dy)) dx :=
    calc zr.add (zr.mul (zr.mul x.num y.num) (fracDenQ N (fracMul N x z)))
                (zr.mul (zr.mul x.num z.num) (fracDenQ N (fracMul N x y)))
        = zr.add (zr.mul (zr.mul x.num y.num) (zr.mul dz dx))
                 (zr.mul (zr.mul x.num z.num) (zr.mul dy dx)) :=
            congr2 zr.add
              (congrArg (zr.mul _) ((fracDenQMul N x z).trans (zr.mulComm dx dz)))
              (congrArg (zr.mul _) ((fracDenQMul N x y).trans (zr.mulComm dx dy)))
      _ = zr.add (zr.mul (zr.mul (zr.mul x.num y.num) dz) dx)
                 (zr.mul (zr.mul (zr.mul x.num z.num) dy) dx) :=
            congr2 zr.add (zr.mulAssoc _ _ _).symm (zr.mulAssoc _ _ _).symm
      _ = _ := (zr.rightDistrib _ _ dx).symm
  have hDR : fracDenQ N (fracAdd N (fracMul N x y) (fracMul N x z)) =
      zr.mul (zr.mul dx (zr.mul dy dz)) dx :=
    calc fracDenQ N (fracAdd N (fracMul N x y) (fracMul N x z))
        = zr.mul (zr.mul dx dy) (zr.mul dx dz) :=
            (fracDenQAdd N _ _).trans (congr2 zr.mul (fracDenQMul N x y) (fracDenQMul N x z))
      _ = zr.mul (zr.mul dx dx) (zr.mul dy dz) := crMulInterchange zr dx dy dx dz
      _ = zr.mul (zr.mul dx (zr.mul dy dz)) dx :=
            (zr.mulAssoc dx dx _).trans ((congrArg (zr.mul dx) (zr.mulComm dx _)).trans (zr.mulAssoc dx _ dx).symm)
  calc zr.mul (fracMul N x (fracAdd N y z)).num (fracDenQ N (fracAdd N (fracMul N x y) (fracMul N x z)))
      = zr.mul (zr.add (zr.mul (zr.mul x.num y.num) dz) (zr.mul (zr.mul x.num z.num) dy))
               (zr.mul (zr.mul dx (zr.mul dy dz)) dx) := congr2 zr.mul hL hDR
    _ = zr.mul (zr.mul (zr.add (zr.mul (zr.mul x.num y.num) dz) (zr.mul (zr.mul x.num z.num) dy)) dx)
               (zr.mul dx (zr.mul dy dz)) :=
          (congrArg (zr.mul _) (zr.mulComm _ dx)).trans (zr.mulAssoc _ _ _).symm
    _ = zr.mul (fracAdd N (fracMul N x y) (fracMul N x z)).num (fracDenQ N (fracMul N x (fracAdd N y z))) :=
          congr2 zr.mul hR.symm hDL.symm

theorem fracMulInvLeft {A : Type u} (N : InitialUnfolding A) {x : GaussFrac A}
    (hx : ¬ fracEq N x (fracZero N)) :
    fracEq N (fracMul N (fracInv N x) x) (fracOne N) :=
  fracEqTrans N (fracMulComm N (fracInv N x) x) (fracMulInvRight N hx)

theorem fracOneNotZero {A : Type u} (N : InitialUnfolding A) :
    ¬ fracEq N (fracOne N) (fracZero N) :=
  fun h => quadOneNeZero (signedCommRing N) (signedOneNeZero N) ((fracEqZeroIffNumZero N (fracOne N)).mp h)

/-- Full constructive commutative-ring structure on `GaussFrac A` modulo `fracEq N`. -/
def gaussFracRing {A : Type u} (N : InitialUnfolding A) :
    SetoidCommRing (GaussFrac A) (fracEq N) where
  equiv := fracEqEquiv N
  zero := fracZero N
  one := fracOne N
  add := fracAdd N
  neg := fracNeg N
  mul := fracMul N
  addCongr := fracAddCongr N
  negCongr := fracNegCongr N
  mulCongr := fracMulCongr N
  addAssoc := fracAddAssoc N
  addComm := fracAddComm N
  zeroAdd := fracZeroAdd N
  addLeftNeg := fracAddLeftNeg N
  mulAssoc := fracMulAssoc N
  mulComm := fracMulComm N
  oneMul := fracOneMul N
  leftDistrib := fracLeftDistrib N

/-- End-to-end instantiation of `Signed`, `Quad`, and `GaussFrac` on `StockInitiality.canonicalStockInitial`. -/
def canonicalStockSignedCommRing : CommRingData (Signed CanonicalStock) :=
  signedCommRing canonicalStockInitial

def canonicalStockSignedOrderedRing : OrderedRingData (Signed CanonicalStock) :=
  signedOrderedRing canonicalStockInitial

theorem canonicalStockComplexDomain :
    IsDomain (quadCommRing canonicalStockSignedCommRing
      (canonicalStockSignedCommRing.neg canonicalStockSignedCommRing.one)) :=
  complexNoZeroDivisors canonicalStockSignedOrderedRing

def canonicalStockGaussRing :
    SetoidCommRing (GaussFrac CanonicalStock) (fracEq canonicalStockInitial) :=
  gaussFracRing canonicalStockInitial

theorem canonicalStockGaussFieldInv {x : GaussFrac CanonicalStock}
    (hx : ¬ fracEq canonicalStockInitial x (fracZero canonicalStockInitial)) :
    fracEq canonicalStockInitial (fracMul canonicalStockInitial x (fracInv canonicalStockInitial x))
      (fracOne canonicalStockInitial) :=
  fracMulInvRight canonicalStockInitial hx

/-! ## §4. Three Fundamental Obstructions / Costs of Complex Structure -/

/-! ### Cost 1: Total Order Impossibility + Sharpness -/

/-- No `OrderedRingData R` contains a square root of `-1`. -/
theorem noOrderedRingWithSqrtNegOne {R : Type u} (ord : OrderedRingData R) :
    ¬ ∃ u : R, ord.ring.mul u u = ord.ring.neg ord.ring.one :=
  fun ⟨u, hu⟩ =>
    have huNe : u ≠ ord.ring.zero := fun h0 =>
      ord.oneNeZero
        ((crNegNeg ord.ring ord.ring.one).symm.trans
          ((congrArg ord.ring.neg
            (hu.symm.trans ((congrArg (fun w => ord.ring.mul w u) h0).trans (ord.ring.zeroMul u)))).trans
            (crNegZero ord.ring)))
    have hPos : ord.lt ord.ring.zero (ord.ring.neg ord.ring.one) :=
      Eq.subst (motive := ord.lt ord.ring.zero) hu (ordZeroLtSqOfNeZero ord huNe)
    ord.ltIrrefl ord.ring.zero (ord.ltTrans (ordZeroLtOne ord) (ordLtZeroOfZeroLtNeg ord hPos))

/-- **Cost 1 (Order Impossibility):** No `OrderedRingData` structure can live on `Quad R`
with complex multiplication (`α = -1`) over any nontrivial commutative ring `R`. -/
theorem noOrderedRingOnComplex {R : Type u} (rc : CommRingData R) :
    ¬ ∃ ordC : OrderedRingData (Quad R), ordC.ring = quadCommRing rc (rc.neg rc.one) :=
  fun ⟨ordC, hRing⟩ =>
    have hSq : ordC.ring.mul (quadAxis rc) (quadAxis rc) = ordC.ring.neg ordC.ring.one :=
      Eq.subst (motive := fun r => r.mul (quadAxis rc) (quadAxis rc) = r.neg r.one) hRing.symm
        (show (quadCommRing rc (rc.neg rc.one)).mul (quadAxis rc) (quadAxis rc) =
            (quadCommRing rc (rc.neg rc.one)).neg (quadCommRing rc (rc.neg rc.one)).one from
          (quadMulAxisSq rc (rc.neg rc.one)).trans (Quad.ext rfl (crNegZero rc).symm))
    noOrderedRingWithSqrtNegOne ordC ⟨quadAxis rc, hSq⟩

/-- Lexicographic strict order on `Quad (Signed A)` (sharpness witness for Cost 1). -/
def quadLexLt {A : Type u} (N : InitialUnfolding A) (z w : Quad (Signed A)) : Prop :=
  signedLt N z.re w.re ∨ (z.re = w.re ∧ signedLt N z.im w.im)

/-- **Cost 1 Sharpness Witness 2:** Lexicographic order on `Quad (Signed A)` is a strict total
order compatible with addition and has `0 < 1` and `0 < i`, yet breaks multiplicative positivity
precisely because `i * i = -1 < 0`. -/
theorem lexOrderCompatibleWithAddWitness {A : Type u} (N : InitialUnfolding A) :
    let rc := signedCommRing N
    let z0 := quadZero rc
    let z1 := quadOne rc
    let zi := quadAxis rc
    (∀ z, ¬ quadLexLt N z z) ∧
    (∀ {a b c}, quadLexLt N a b → quadLexLt N b c → quadLexLt N a c) ∧
    (∀ a b, quadLexLt N a b ∨ a = b ∨ quadLexLt N b a) ∧
    (∀ c {a b}, quadLexLt N a b → quadLexLt N (quadAdd rc c a) (quadAdd rc c b)) ∧
    quadLexLt N z0 z1 ∧
    quadLexLt N z0 zi ∧
    ¬ quadLexLt N z0 (quadMul rc (rc.neg rc.one) zi zi) :=
  let rc := signedCommRing N
  let ord := signedOrderedRing N
  ⟨fun z h =>
    match h with
    | .inl hr => signedLtIrrefl N z.re hr
    | .inr ⟨_, hi⟩ => signedLtIrrefl N z.im hi,
   fun {_ _ _} h1 h2 =>
    match h1, h2 with
    | .inl h1r, .inl h2r => .inl (signedLtTrans N h1r h2r)
    | .inl h1r, .inr ⟨hEq, _⟩ => .inl (Eq.subst (motive := signedLt N _) hEq h1r)
    | .inr ⟨hEq, _⟩, .inl h2r => .inl (Eq.subst (motive := fun w => signedLt N w _) hEq.symm h2r)
    | .inr ⟨hEq1, h1i⟩, .inr ⟨hEq2, h2i⟩ => .inr ⟨hEq1.trans hEq2, signedLtTrans N h1i h2i⟩,
   fun a b =>
    match signedLtTrichotomy N a.re b.re with
    | .inl hr => .inl (.inl hr)
    | .inr (.inr hr) => .inr (.inr (.inl hr))
    | .inr (.inl hEq) =>
      match signedLtTrichotomy N a.im b.im with
      | .inl hi => .inl (.inr ⟨hEq, hi⟩)
      | .inr (.inl hEqI) => .inr (.inl (Quad.ext hEq hEqI))
      | .inr (.inr hi) => .inr (.inr (.inr ⟨hEq.symm, hi⟩)),
   fun c {_ _} h =>
    match h with
    | .inl hr => .inl (signedAddLtAddLeft N c.re hr)
    | .inr ⟨hEq, hi⟩ => .inr ⟨congrArg (signedAdd N c.re) hEq, signedAddLtAddLeft N c.im hi⟩,
   .inl (ordZeroLtOne ord),
   .inr ⟨rfl, ordZeroLtOne ord⟩,
   fun h =>
    have hSq : quadMul rc (rc.neg rc.one) (quadAxis rc) (quadAxis rc) = ⟨rc.neg rc.one, rc.zero⟩ :=
      quadMulAxisSq rc (rc.neg rc.one)
    have h' : quadLexLt N (quadZero rc) ⟨rc.neg rc.one, rc.zero⟩ :=
      Eq.subst (motive := quadLexLt N (quadZero rc)) hSq h
    match h' with
    | .inl hPos => ord.ltIrrefl .zero (ord.ltTrans (ordZeroLtOne ord) (ordLtZeroOfZeroLtNeg ord hPos))
    | .inr ⟨hEq, _⟩ =>
      ord.oneNeZero
        ((crNegNeg rc rc.one).symm.trans ((congrArg rc.neg hEq.symm).trans (crNegZero rc)))⟩

/-! ### Cost 2: Conjugation Rigidity & Chirality Blindness -/

/-- Conjugation bundled as a ring endomorphism of `Quad R` at `α = -1`. -/
def conjHom {R : Type u} (rc : CommRingData R) :
    RingHom (quadCommRing rc (rc.neg rc.one)) (quadCommRing rc (rc.neg rc.one)) where
  toFun := conj rc
  mapZero := Quad.ext rfl (crNegZero rc)
  mapOne := Quad.ext rfl (crNegZero rc)
  mapAdd := conjAdd rc
  mapNeg := conjNeg rc
  mapMul := conjMul rc (rc.neg rc.one)

/-- Conjugation is an involutive ring automorphism of `Quad R` (`α = -1`). -/
theorem conjIsRingAut {R : Type u} (rc : CommRingData R) :
    (∀ z, (conjHom rc).toFun ((conjHom rc).toFun z) = z) ∧
    (∀ z w, (conjHom rc).toFun z = (conjHom rc).toFun w → z = w) :=
  ⟨conjInvol rc, fun z w h => (conjInvol rc z).symm.trans ((congrArg (conj rc) h).trans (conjInvol rc w))⟩

theorem conjFixesReal {R : Type u} (rc : CommRingData R) (r : R) :
    conj rc (quadEmbed rc r) = quadEmbed rc r :=
  Quad.ext rfl (crNegZero rc)

theorem conjNeId {R : Type u} (rc : CommRingData R) (hTwo : rc.add rc.one rc.one ≠ rc.zero) :
    conj rc (quadAxis rc) ≠ quadAxis rc :=
  fun h =>
    have hNegEq : rc.neg rc.one = rc.one := congrArg Quad.im h
    hTwo ((congrArg (fun w => rc.add w rc.one) hNegEq.symm).trans (rc.addLeftNeg rc.one))

/-- **Cost 2 (Rigidity Dichotomy):** Every injective real-fixing ring endomorphism (in particular
every real-fixing ring automorphism) of `Quad R` (`α = -1`) over an integral domain `R` with
`1 + 1 ≠ 0` is either the identity or complex conjugation. (Injectivity rules out domains like
`ℤ/5ℤ` where `√-1` already lies in `R` and yields non-injective real-fixing endomorphisms.) -/
theorem complexRealFixingAutDichotomy {R : Type u} (rc : CommRingData R)
    (hDom : IsDomain rc) (hTwo : rc.add rc.one rc.one ≠ rc.zero)
    (f : RingHom (quadCommRing rc (rc.neg rc.one)) (quadCommRing rc (rc.neg rc.one)))
    (hFix : ∀ r : R, f.toFun (quadEmbed rc r) = quadEmbed rc r)
    (hInj : ∀ z w : Quad R, f.toFun z = f.toFun w → z = w) :
    (∀ z : Quad R, f.toFun z = z) ∨ (∀ z : Quad R, f.toFun z = conj rc z) :=
  let w := f.toFun (quadAxis rc)
  let a := w.re; let b := w.im
  have hSq : quadMul rc (rc.neg rc.one) w w = ⟨rc.neg rc.one, rc.zero⟩ :=
    (f.mapMul (quadAxis rc) (quadAxis rc)).symm.trans
      ((congrArg f.toFun (quadMulAxisSq rc (rc.neg rc.one))).trans
        ((hFix (rc.neg rc.one))))
  have hReEq : rc.add (rc.mul a a) (rc.mul (rc.neg rc.one) (rc.mul b b)) = rc.neg rc.one :=
    congrArg Quad.re hSq
  have hImEq : rc.mul (rc.add rc.one rc.one) (rc.mul a b) = rc.zero :=
    calc rc.mul (rc.add rc.one rc.one) (rc.mul a b)
        = rc.add (rc.mul rc.one (rc.mul a b)) (rc.mul rc.one (rc.mul a b)) := rc.rightDistrib _ _ _
      _ = rc.add (rc.mul a b) (rc.mul b a) := congr2 rc.add (rc.oneMul _) ((rc.oneMul _).trans (rc.mulComm a b))
      _ = rc.zero := congrArg Quad.im hSq
  have hAB : a = rc.zero ∨ b = rc.zero :=
    match hDom.2 _ _ hImEq with
    | .inl h2 => False.elim (hTwo h2)
    | .inr h => hDom.2 a b h
  have hLiftEval : ∀ z : Quad R,
      f.toFun z = quadAdd rc (quadEmbed rc z.re)
        (quadMul rc (rc.neg rc.one) (quadEmbed rc z.im) w) := fun z =>
    have hDecomp : z = quadAdd rc (quadEmbed rc z.re)
        (quadMul rc (rc.neg rc.one) (quadEmbed rc z.im) (quadAxis rc)) :=
      Quad.ext
        ((congrArg (rc.add z.re)
          (congr2 rc.add (rc.mulZero z.im)
            ((congrArg (rc.mul (rc.neg rc.one)) (rc.zeroMul rc.one)).trans (rc.mulZero _)))).trans
          ((congrArg (rc.add z.re) (rc.zeroAdd rc.zero)).trans (rc.addZero z.re))).symm
        ((congrArg (rc.add rc.zero)
          ((congrArg (rc.add (rc.mul z.im rc.one)) (rc.zeroMul rc.zero)).trans
            ((rc.addZero _).trans (rc.mulOne z.im)))).trans
          (rc.zeroAdd z.im)).symm
    (congrArg f.toFun hDecomp).trans
      ((f.mapAdd _ _).trans
        (congr2 (quadAdd rc) (hFix z.re)
          ((f.mapMul _ _).trans (congrArg (fun k => quadMul rc (rc.neg rc.one) k w) (hFix z.im)))))
  match hAB with
  | .inr hb =>
    have hwEmbed : w = quadEmbed rc a := Quad.ext rfl hb
    have hBad : quadAxis rc = quadEmbed rc a := hInj _ _ (hwEmbed.trans (hFix a).symm)
    False.elim (hDom.1 (congrArg Quad.im hBad))
  | .inl ha =>
    have hbSq : rc.mul b b = rc.one :=
      have h1 : rc.neg (rc.mul b b) = rc.neg rc.one :=
        (rc.zeroAdd _).symm.trans
          ((congr2 rc.add ((congrArg (fun k => rc.mul k a) ha).trans (rc.zeroMul a)).symm
            (crNegOneMul rc (rc.mul b b)).symm).trans hReEq)
      (crNegNeg rc (rc.mul b b)).symm.trans ((congrArg rc.neg h1).trans (crNegNeg rc rc.one))
    have hFac : rc.mul (rc.sub b rc.one) (rc.add b rc.one) = rc.zero :=
      calc rc.mul (rc.add b (rc.neg rc.one)) (rc.add b rc.one)
          = rc.add (rc.mul b (rc.add b rc.one)) (rc.mul (rc.neg rc.one) (rc.add b rc.one)) :=
              rc.rightDistrib _ _ _
        _ = rc.add (rc.add (rc.mul b b) (rc.mul b rc.one))
                   (rc.add (rc.mul (rc.neg rc.one) b) (rc.mul (rc.neg rc.one) rc.one)) :=
              congr2 rc.add (rc.leftDistrib _ _ _) (rc.leftDistrib _ _ _)
        _ = rc.add (rc.add (rc.mul b b) b) (rc.add (rc.neg b) (rc.neg rc.one)) :=
              congr2 rc.add (congrArg (rc.add _) (rc.mulOne b))
                (congr2 rc.add (crNegOneMul rc b) (crNegOneMul rc rc.one))
        _ = rc.add (rc.add (rc.mul b b) (rc.neg rc.one)) (rc.add b (rc.neg b)) :=
              (congrArg (rc.add (rc.add (rc.mul b b) b)) (rc.addComm (rc.neg b) (rc.neg rc.one))).trans
                (crAddInterchange rc (rc.mul b b) b (rc.neg rc.one) (rc.neg b))
        _ = rc.zero :=
              (congr2 rc.add ((crSubEqZeroIff rc _ _).mpr hbSq) (rc.addRightNeg b)).trans (rc.zeroAdd rc.zero)
    match hDom.2 _ _ hFac with
    | .inl hMinus =>
      have hb1 : b = rc.one := (crSubEqZeroIff rc b rc.one).mp hMinus
      have hwI : w = quadAxis rc := Quad.ext ha hb1
      .inl fun z =>
        (hLiftEval z).trans <|
          (congrArg (fun k => quadAdd rc (quadEmbed rc z.re)
            (quadMul rc (rc.neg rc.one) (quadEmbed rc z.im) k)) hwI).trans
            (Quad.ext
              ((congrArg (rc.add z.re)
                (congr2 rc.add (rc.mulZero z.im)
                  ((congrArg (rc.mul (rc.neg rc.one)) (rc.zeroMul rc.one)).trans (rc.mulZero _)))).trans
                ((congrArg (rc.add z.re) (rc.zeroAdd rc.zero)).trans (rc.addZero z.re)))
              ((congrArg (rc.add rc.zero)
                ((congrArg (rc.add (rc.mul z.im rc.one)) (rc.zeroMul rc.zero)).trans
                  ((rc.addZero _).trans (rc.mulOne z.im)))).trans
                (rc.zeroAdd z.im)))
    | .inr hPlus =>
      have hbNeg1 : b = rc.neg rc.one := crNegUnique rc ((rc.addComm rc.one b).trans hPlus)
      have hwNegI : w = conj rc (quadAxis rc) := Quad.ext ha hbNeg1
      .inr fun z =>
        (hLiftEval z).trans <|
          (congrArg (fun k => quadAdd rc (quadEmbed rc z.re)
            (quadMul rc (rc.neg rc.one) (quadEmbed rc z.im) k)) hwNegI).trans
            (Quad.ext
              ((congrArg (rc.add z.re)
                (congr2 rc.add (rc.mulZero z.im)
                  ((congrArg (rc.mul (rc.neg rc.one)) (rc.zeroMul (rc.neg rc.one))).trans (rc.mulZero _)))).trans
                ((congrArg (rc.add z.re) (rc.zeroAdd rc.zero)).trans (rc.addZero z.re)))
              ((congrArg (rc.add rc.zero)
                ((congrArg (rc.add (rc.mul z.im (rc.neg rc.one))) (rc.zeroMul rc.zero)).trans
                  ((rc.addZero _).trans (crMulNegOne rc z.im)))).trans
                (rc.zeroAdd (rc.neg z.im))))

/-- Real-invariant observable `(z.re, normSq z)` shared by every conjugate pair. -/
def realInvObs {R : Type u} (rc : CommRingData R) (z : Quad R) : R × R :=
  (z.re, normSq rc z)

/-- **Cost 2 (Indistinguishability Bus):** `i` and `-i` share identical real-invariant observables
`(z.re, normSq z)`, so via `Observation.agreeRefutesClosedCert` no closed certificate can
distinguish positive chirality `im = +1` from negative chirality `im = -1`. -/
theorem conjugationRefutesRealClosedCert {R : Type u} (rc : CommRingData R)
    (hTwo : rc.add rc.one rc.one ≠ rc.zero)
    (cert : Quad R → Prop)
    (hClosed : Closed (fun z w => realInvObs rc z = realInvObs rc w) cert) :
    realInvObs rc (quadAxis rc) = realInvObs rc (conj rc (quadAxis rc)) ∧
    (quadAxis rc).im = rc.one ∧
    (conj rc (quadAxis rc)).im ≠ rc.one ∧
    ¬ ((∀ z, z.im = rc.one → cert z) ∧ (∀ z, cert z → z.im = rc.one)) :=
  have hSame : realInvObs rc (quadAxis rc) = realInvObs rc (conj rc (quadAxis rc)) :=
    congrArg (fun k => (rc.zero, rc.add (rc.mul rc.zero rc.zero) k))
      (crNegMulNeg rc rc.one rc.one).symm
  have hNo : (conj rc (quadAxis rc)).im ≠ rc.one :=
    fun h => conjNeId rc hTwo (Quad.ext rfl h)
  ⟨hSame, rfl, hNo,
   (agreeRefutesClosedCert (Agree := fun z w => realInvObs rc z = realInvObs rc w)
     (PropU := fun z => z.im = rc.one) (u₁ := quadAxis rc) (u₂ := conj rc (quadAxis rc))
     hSame rfl hNo cert hClosed).2.2⟩

/-- **Cost 2 (Evaluative / Chirality Non-Entailment via `Boundaries.ParamIndep`):**
the defining real equation `z² = -1` holds identically for both chiralities `true ↦ i` and
`false ↦ -i`, so via `Boundaries.ParamIndep.notEntails` it cannot entail picking `i` over `-i`. -/
theorem chiralityChoiceNotEntailedByRealDynamics {R : Type u} (rc : CommRingData R) :
    let rootVal : Bool → Quad R := fun b =>
      match b with | true => quadAxis rc | false => conj rc (quadAxis rc)
    let law : Unit → Bool → Prop := fun _ b =>
      quadMul rc (rc.neg rc.one) (rootVal b) (rootVal b) = quadNeg rc (quadOne rc)
    let target : Bool → Prop := fun b => b = true
    ParamIndep law ∧
    law () true ∧
    law () false ∧
    ¬ (∀ d v, law d v → target v) :=
  let rootVal : Bool → Quad R := fun b =>
    match b with | true => quadAxis rc | false => conj rc (quadAxis rc)
  let law : Unit → Bool → Prop := fun _ b =>
    quadMul rc (rc.neg rc.one) (rootVal b) (rootVal b) = quadNeg rc (quadOne rc)
  have hTrue : law () true :=
    (quadMulAxisSq rc (rc.neg rc.one)).trans (Quad.ext rfl (crNegZero rc).symm)
  have hFalse : law () false :=
    (conjMul rc (rc.neg rc.one) (quadAxis rc) (quadAxis rc)).symm.trans
      ((congrArg (conj rc) (quadMulAxisSq rc (rc.neg rc.one))).trans
        (Quad.ext rfl rfl))
  have hIndep : ParamIndep law := fun _ v v' hv =>
    match v, v' with
    | true, true => hv
    | false, false => hv
    | true, false => hFalse
    | false, true => hTrue
  ⟨hIndep, hTrue, hFalse,
   fun hEntails => hIndep.notEntails hEntails (d := ()) (v := true) (v₀ := false) falseNeTrue hTrue⟩

/-! ### Cost 3: Scalar Magnitude vs Phase Interference -/

/-- Pair of component squared norms `(normSq p.1, normSq p.2)`. -/
def compNorms {A : Type u} (N : InitialUnfolding A)
    (p : Quad (Signed A) × Quad (Signed A)) : Signed A × Signed A :=
  (normSq (signedCommRing N) p.1, normSq (signedCommRing N) p.2)

/-- Squared norm of the coherent sum `normSq (p.1 + p.2)`. -/
def sumNormSq {A : Type u} (N : InitialUnfolding A)
    (p : Quad (Signed A) × Quad (Signed A)) : Signed A :=
  normSq (signedCommRing N) (quadAdd (signedCommRing N) p.1 p.2)

/-- **Cost 3 (Scalar Magnitude Blindness to Phase Interference):**
in `Quad (Signed A)`, the three pairs `(1, 1)`, `(1, -1)`, and `(1, i)` share identical component
norms `(1, 1)`, yet their coherent sums have pairwise distinct squared norms `4`, `0`, and `2`.
Via `Observation.agreeRefutesClosedCert`, no certificate factoring through component norms alone
can separate constructive (`normSq = 4`) from destructive (`normSq = 0`) interference. -/
theorem normReadoutBlindToInterference {A : Type u} (N : InitialUnfolding A)
    (cert : Quad (Signed A) × Quad (Signed A) → Prop)
    (hClosed : Closed (fun p q => compNorms N p = compNorms N q) cert) :
    let rc := signedCommRing N
    let pPlus  : Quad (Signed A) × Quad (Signed A) := (quadOne rc, quadOne rc)
    let pMinus : Quad (Signed A) × Quad (Signed A) := (quadOne rc, quadNeg rc (quadOne rc))
    let pOrth  : Quad (Signed A) × Quad (Signed A) := (quadOne rc, quadAxis rc)
    let twoS := signedAdd N (signedOne N) (signedOne N)
    let fourS := signedAdd N twoS twoS
    compNorms N pPlus = (signedOne N, signedOne N) ∧
    compNorms N pMinus = (signedOne N, signedOne N) ∧
    compNorms N pOrth = (signedOne N, signedOne N) ∧
    sumNormSq N pPlus = fourS ∧
    sumNormSq N pMinus = .zero ∧
    sumNormSq N pOrth = twoS ∧
    fourS ≠ .zero ∧
    fourS ≠ twoS ∧
    twoS ≠ .zero ∧
    ¬ ((∀ p, sumNormSq N p = fourS → cert p) ∧ (∀ p, cert p → sumNormSq N p = fourS)) :=
  let rc := signedCommRing N
  let ord := signedOrderedRing N
  let pPlus  : Quad (Signed A) × Quad (Signed A) := (quadOne rc, quadOne rc)
  let pMinus : Quad (Signed A) × Quad (Signed A) := (quadOne rc, quadNeg rc (quadOne rc))
  let pOrth  : Quad (Signed A) × Quad (Signed A) := (quadOne rc, quadAxis rc)
  let twoS := signedAdd N (signedOne N) (signedOne N)
  let fourS := signedAdd N twoS twoS
  have hN1 : normSq rc (quadOne rc) = signedOne N :=
    (congr2 rc.add (rc.oneMul rc.one) (rc.zeroMul rc.zero)).trans (rc.addZero rc.one)
  have hNm1 : normSq rc (quadNeg rc (quadOne rc)) = signedOne N :=
    (congr2 rc.add (crNegMulNeg rc rc.one rc.one |>.trans (rc.oneMul rc.one))
      ((congrArg (fun k => rc.mul k (rc.neg rc.zero)) (crNegZero rc)).trans (rc.zeroMul _))).trans
      (rc.addZero rc.one)
  have hNi : normSq rc (quadAxis rc) = signedOne N :=
    (congr2 rc.add (rc.zeroMul rc.zero) (rc.oneMul rc.one)).trans (rc.zeroAdd rc.one)
  have hCNPlus : compNorms N pPlus = (signedOne N, signedOne N) := congr2 Prod.mk hN1 hN1
  have hCNMinus : compNorms N pMinus = (signedOne N, signedOne N) := congr2 Prod.mk hN1 hNm1
  have hCNOrth : compNorms N pOrth = (signedOne N, signedOne N) := congr2 Prod.mk hN1 hNi
  have hSPlus : sumNormSq N pPlus = fourS :=
    have hSum : quadAdd rc (quadOne rc) (quadOne rc) = ⟨twoS, rc.zero⟩ :=
      Quad.ext rfl (rc.zeroAdd rc.zero)
    have hSq2 : rc.mul twoS twoS = fourS :=
      (rc.leftDistrib twoS rc.one rc.one).trans (congr2 rc.add (rc.mulOne twoS) (rc.mulOne twoS))
    (congrArg (normSq rc) hSum).trans
      ((congr2 rc.add hSq2 (rc.zeroMul rc.zero)).trans (rc.addZero fourS))
  have hSMinus : sumNormSq N pMinus = .zero :=
    have hSum : quadAdd rc (quadOne rc) (quadNeg rc (quadOne rc)) = quadZero rc :=
      Quad.ext (rc.addRightNeg rc.one) ((congrArg (rc.add rc.zero) (crNegZero rc)).trans (rc.zeroAdd rc.zero))
    (congrArg (normSq rc) hSum).trans
      ((congr2 rc.add (rc.zeroMul rc.zero) (rc.zeroMul rc.zero)).trans (rc.zeroAdd rc.zero))
  have hSOrth : sumNormSq N pOrth = twoS :=
    have hSum : quadAdd rc (quadOne rc) (quadAxis rc) = ⟨rc.one, rc.one⟩ :=
      Quad.ext (rc.addZero rc.one) (rc.zeroAdd rc.one)
    (congrArg (normSq rc) hSum).trans (congr2 rc.add (rc.oneMul rc.one) (rc.oneMul rc.one))
  have hTwoPos : signedLt N .zero twoS := ordAddPos ord (ordZeroLtOne ord) (ordZeroLtOne ord)
  have hTwoNeZero : twoS ≠ .zero := signedTwoNeZero N
  have hFourPos : signedLt N .zero fourS := ordAddPos ord hTwoPos hTwoPos
  have hFourNeZero : fourS ≠ .zero := fun h0 => ord.ltIrrefl .zero (Eq.subst (motive := signedLt N .zero) h0 hFourPos)
  have hFourNeTwo : fourS ≠ twoS := fun hEq =>
    hTwoNeZero (crAddRightCancel rc (hEq.trans (rc.zeroAdd twoS).symm))
  have hAgree : compNorms N pPlus = compNorms N pMinus := hCNPlus.trans hCNMinus.symm
  have hNo : sumNormSq N pMinus ≠ fourS := fun h => hFourNeZero (h.symm.trans hSMinus)
  ⟨hCNPlus, hCNMinus, hCNOrth, hSPlus, hSMinus, hSOrth, hFourNeZero, hFourNeTwo, hTwoNeZero,
   (agreeRefutesClosedCert (Agree := fun p q => compNorms N p = compNorms N q)
     (PropU := fun p => sumNormSq N p = fourS) (u₁ := pPlus) (u₂ := pMinus)
     hAgree hSPlus hNo cert hClosed).2.2⟩

end Dao.Core.Number.ComplexAlgebra
