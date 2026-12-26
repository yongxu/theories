import Dao.Core.Meta
import Dao.Core.Number.NumberGenesis

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Constructive Elementary Arithmetic on Initial Unfoldings

**Main theorem.** `initialPositiveFloor`: when `floor` is strictly positive, staying at or above `floor` after saturating subtraction `sub N reserve draw` holds exactly when `floor + draw ≤ reserve`.

**Main theorem.** `divModSpec`: for any nonzero divisor `b`, `divMod N a b` satisfies `a = b * q + r` with `r < b`.

**Main theorem.** `pairUnpair`: Cantor pairing `pair` is a left inverse to diagonal decoding `unpair` across every element of `InitialUnfolding`.

## Honest Scope, Assumptions & Boundaries

This module develops constructive (`Init`-only, without `funext`) elementary arithmetic over *any* Lawvere natural-number object
`N : InitialUnfolding A` (`A : Type u`), extending `Dao.Core.Number.NumberGenesis` §2 without depending
on `StockInitiality` or any concrete carrier:

- **§1 (Strict Order, Trichotomy, Decidable Order & Decidable Equality).**
  Defines `lt N a b := N.le (N.step a) b`, proves irreflexivity, transitivity, compatibility with
  `N.le`, `leTotal`, and `ltTrichotomy`. Defines computable boolean `isZeroB`, `leDec`, and `decEq`
  via `N.fold` into `ULift.{u} Bool` / `A → ULift.{u} Bool` (zero `Classical.decEq`), proves exact
  reflection `leDecTrueIff` and `decEqTrueIff`, and exposes constructive `Decidable` helpers.

- **§2 (Saturating Subtraction & Native `positiveFloor`).**
  Defines `predSat` and `sub N a b := N.fold a (predSat N) b`, proves `subZeroRight`, `zeroSub`,
  `subStepStep`, `subEqZeroOfLe`, `addSubCancel`, and `subAddCancelOfLe`. Proves
  `initialPositiveFloor` (`lt N N.zero floor → (N.le floor (sub N reserve draw) ↔ N.le (N.add floor draw) reserve)`)
  and `initialZeroFloorVacuity` (showing `0 < floor` is non-omissible, paired with the concrete
  separation `initialZeroFloorSeparates`).

- **§3 (Well-Founded Strict Order `ltAcc` & Single-Outer-`fold` Euclidean `divMod`).**
  Proves `ltAcc : ∀ a : A, Acc (lt N) a` purely via `N.induct` (zero `Nat`). Defines total
  Euclidean `divMod` using a single outer `N.fold` over `A × A` (zero `WellFounded.fix`; its step
  function invokes `decEq`, which itself uses `N.fold`):
  **division-by-zero total fallback is explicitly `divMod N a N.zero = (N.zero, a)`** (`divModZero`).
  For `b ≠ N.zero`, proves existence/bounds `divModSpec` and uniqueness `divModUnique`.

- **§4 (Native Cantor Pairing Bijection `pair` / `unpair`).**
  Defines triangular numbers `tri` via a single outer `N.fold` over `A × A` (step function invokes
  `N.add`), Cantor pairing `pair N (x, y) := N.add (tri N (N.add x y)) y`, and diagonal inverse
  `unpair` via `N.fold` with `diagStep` (zero `Nat`, zero division). Proves `pairDiagStep`,
  `pairUnpair`, `pairInj`, and `unpairPair`.

**Zero `Nat` / `List` / `Fin` / `sizeOf` discipline (handwritten code vs transitive/generated):**
All handwritten definitions, propositions, and proof implementations in this module contain zero
`Nat`, `List`, `Fin`, or `sizeOf` references. Note honestly that (a) *imported* modules
(`Dao.Core.Meta` and `Dao.Core.Number.NumberGenesis` §5) transitively reference
`Nat`/`List` in their own unrelated sections, and (b) `genSizeOf` / `genSizeOfSpec` remain at Lean
`v4.30.0-rc2` defaults (`true`), so compiler-generated `Nat`-valued `SizeOf` declarations exist
for any data inductives; `collectAxioms` does not exclude those.
- Division by zero is a total convention `(N.zero, a)` rather than a partial operation; callers
  invoking `divModSpec` or `divModUnique` must supply `b ≠ N.zero`.
- This module presupposes an `InitialUnfolding A` structure (characterizing counting up to unique
  pointwise isomorphism); it does not explain the physical or causal origin of `zero`, `step`,
  or `fold`.
-/

namespace Dao.Core.Number.NumberArithmetic

open Dao.Core.Number.NumberGenesis
open Dao.Core.Number.NumberGenesis.InitialUnfolding

universe u

/-! ## §0. Small `Bool` & Additive Helpers -/

private theorem falseNeTrue : false ≠ true :=
  fun h => Eq.subst (motive := fun b => Bool.casesOn b False True) h.symm trivial

private theorem trueNeFalse : true ≠ false :=
  fun h => falseNeTrue h.symm

theorem zeroLe {A : Type u} (N : InitialUnfolding A) (a : A) : N.le N.zero a :=
  ⟨a, N.addZeroLeft a⟩

theorem leStepRight {A : Type u} (N : InitialUnfolding A) {a b : A} (h : N.le a b) :
    N.le a (N.step b) :=
  match h with
  | ⟨k, hk⟩ => ⟨N.step k, (N.addStepRight a k).trans (congrArg N.step hk)⟩

theorem stepLeStepOfLe {A : Type u} (N : InitialUnfolding A) {a b : A} (h : N.le a b) :
    N.le (N.step a) (N.step b) :=
  match h with
  | ⟨k, hk⟩ => ⟨k, (N.addStepLeft a k).trans (congrArg N.step hk)⟩

theorem leOfStepLeStep {A : Type u} (N : InitialUnfolding A) {a b : A}
    (h : N.le (N.step a) (N.step b)) : N.le a b :=
  match h with
  | ⟨k, hk⟩ => ⟨k, N.stepInj ((N.addStepLeft a k).symm.trans hk)⟩

theorem addLeSelfLeft {A : Type u} (N : InitialUnfolding A) (a b : A) :
    N.le a (N.add a b) :=
  ⟨b, rfl⟩

theorem addLeSelfRight {A : Type u} (N : InitialUnfolding A) (a b : A) :
    N.le b (N.add a b) :=
  ⟨a, N.addComm b a⟩

theorem mulLeMulLeft {A : Type u} (N : InitialUnfolding A) (c : A) {a b : A}
    (h : N.le a b) : N.le (N.mul c a) (N.mul c b) :=
  match h with
  | ⟨k, hk⟩ => ⟨N.mul c k, (N.mulAddRight c a k).symm.trans (congrArg (N.mul c) hk)⟩

theorem mulLeMulRight {A : Type u} (N : InitialUnfolding A) {a b : A} (c : A)
    (h : N.le a b) : N.le (N.mul a c) (N.mul b c) :=
  Eq.subst (motive := fun x => N.le x (N.mul b c)) (N.mulComm c a) <|
    Eq.subst (motive := fun y => N.le (N.mul c a) y) (N.mulComm c b) <|
      mulLeMulLeft N c h

theorem addLeCancelRight {A : Type u} (N : InitialUnfolding A) {a b c : A}
    (h : N.le (N.add a c) (N.add b c)) : N.le a b :=
  N.toOrderedScaleRightCancellative h

theorem addLeCancelLeft {A : Type u} (N : InitialUnfolding A) {a b c : A}
    (h : N.le (N.add c a) (N.add c b)) : N.le a b :=
  addLeCancelRight N <|
    Eq.subst (motive := fun x => N.le x (N.add b c)) (N.addComm c a) <|
      Eq.subst (motive := fun y => N.le (N.add c a) y) (N.addComm c b) h

private theorem predOptNoneEqZero {A : Type u} (N : InitialUnfolding A) {x : A}
    (h : N.predOpt x = none) : x = N.zero :=
  (N.reconstructPredOpt x).symm.trans (congrArg N.reconstruct h)

private theorem predOptSomeEqStep {A : Type u} (N : InitialUnfolding A) {x p : A}
    (h : N.predOpt x = some p) : x = N.step p :=
  (N.reconstructPredOpt x).symm.trans (congrArg N.reconstruct h)

/-! ## §1. Strict Order, Trichotomy, Decidable Order & Decidable Equality -/

/-- Strict order on an `InitialUnfolding` carrier: `a < b ↔ step a ≤ b`. -/
def lt {A : Type u} (N : InitialUnfolding A) (a b : A) : Prop :=
  N.le (N.step a) b

theorem leOfLt {A : Type u} (N : InitialUnfolding A) {a b : A} (h : lt N a b) : N.le a b :=
  match h with
  | ⟨k, hk⟩ => ⟨N.step k, (N.addStepRight a k).trans ((N.addStepLeft a k).symm.trans hk)⟩

theorem ltStepSelf {A : Type u} (N : InitialUnfolding A) (a : A) : lt N a (N.step a) :=
  N.leRefl (N.step a)

theorem notLtZero {A : Type u} (N : InitialUnfolding A) (a : A) : ¬ lt N a N.zero :=
  fun ⟨k, hk⟩ =>
    N.stepNeZero (N.add a k) ((N.addStepLeft a k).symm.trans hk)

theorem ltIrrefl {A : Type u} (N : InitialUnfolding A) (a : A) : ¬ lt N a a :=
  fun ⟨k, hk⟩ =>
    have hEq : N.add a (N.step k) = N.add a N.zero :=
      (N.addStepRight a k).trans
        ((N.addStepLeft a k).symm.trans (hk.trans (N.addZeroRight a).symm))
    N.stepNeZero k (N.addEqLeftCancel hEq)

theorem ltOfLtOfLe {A : Type u} (N : InitialUnfolding A) {a b c : A}
    (h₁ : lt N a b) (h₂ : N.le b c) : lt N a c :=
  N.leTrans h₁ h₂

theorem ltOfLeOfLt {A : Type u} (N : InitialUnfolding A) {a b c : A}
    (h₁ : N.le a b) (h₂ : lt N b c) : lt N a c :=
  N.leTrans (stepLeStepOfLe N h₁) h₂

theorem ltTrans {A : Type u} (N : InitialUnfolding A) {a b c : A}
    (h₁ : lt N a b) (h₂ : lt N b c) : lt N a c :=
  ltOfLtOfLe N h₁ (leOfLt N h₂)

theorem notLeOfLt {A : Type u} (N : InitialUnfolding A) {a b : A} (h : lt N a b) :
    ¬ N.le b a :=
  fun hba => ltIrrefl N a (ltOfLtOfLe N h hba)

theorem ltOrEqOfLe {A : Type u} (N : InitialUnfolding A) {a b : A} (h : N.le a b) :
    lt N a b ∨ a = b :=
  match h with
  | ⟨k, hk⟩ =>
    match N.casesDecomp k with
    | .inl hk0 =>
      .inr ((N.addZeroRight a).symm.trans ((congrArg (N.add a) hk0.symm).trans hk))
    | .inr ⟨k', hk'⟩ =>
      .inl ⟨k',
        (N.addStepLeft a k').trans
          ((N.addStepRight a k').symm.trans ((congrArg (N.add a) hk'.symm).trans hk))⟩

theorem leOfLtOrEq {A : Type u} (N : InitialUnfolding A) {a b : A}
    (h : lt N a b ∨ a = b) : N.le a b :=
  match h with
  | .inl hLt => leOfLt N hLt
  | .inr hEq => Eq.subst (motive := N.le a) hEq (N.leRefl a)

theorem ltStepIffLtOrEq {A : Type u} (N : InitialUnfolding A) (a b : A) :
    lt N a (N.step b) ↔ lt N a b ∨ a = b :=
  ⟨fun h => ltOrEqOfLe N (leOfStepLeStep N h),
   fun h => stepLeStepOfLe N (leOfLtOrEq N h)⟩

theorem leOrLt {A : Type u} (N : InitialUnfolding A) : ∀ a b : A, N.le a b ∨ lt N b a :=
  N.induct (fun a => ∀ b : A, N.le a b ∨ lt N b a)
    (fun b => .inl (zeroLe N b))
    (fun a ih b =>
      match ih b with
      | .inl hLe =>
        match ltOrEqOfLe N hLe with
        | .inl hLt => .inl hLt
        | .inr hEq => .inr (Eq.subst (motive := fun x => lt N x (N.step a)) hEq (ltStepSelf N a))
      | .inr hLt => .inr (ltOfLtOfLe N hLt (leOfLt N (ltStepSelf N a))))

theorem leTotal {A : Type u} (N : InitialUnfolding A) (a b : A) :
    N.le a b ∨ N.le b a :=
  match leOrLt N a b with
  | .inl h => .inl h
  | .inr h => .inr (leOfLt N h)

theorem ltTrichotomy {A : Type u} (N : InitialUnfolding A) (a b : A) :
    lt N a b ∨ a = b ∨ lt N b a :=
  match leOrLt N a b with
  | .inl hLe =>
    match ltOrEqOfLe N hLe with
    | .inl hLt => .inl hLt
    | .inr hEq => .inr (.inl hEq)
  | .inr hGt => .inr (.inr hGt)

theorem leIffNotLt {A : Type u} (N : InitialUnfolding A) (a b : A) :
    N.le a b ↔ ¬ lt N b a :=
  ⟨fun hLe hLt => notLeOfLt N hLt hLe,
   fun hNotLt =>
     match leOrLt N a b with
     | .inl hLe => hLe
     | .inr hLt => False.elim (hNotLt hLt)⟩

theorem ltIffNotLe {A : Type u} (N : InitialUnfolding A) (a b : A) :
    lt N a b ↔ ¬ N.le b a :=
  ⟨fun hLt => notLeOfLt N hLt,
   fun hNotLe =>
     match leOrLt N b a with
     | .inl hLe => False.elim (hNotLe hLe)
     | .inr hLt => hLt⟩

theorem zeroLtOfNeZero {A : Type u} (N : InitialUnfolding A) {a : A} (h : a ≠ N.zero) :
    lt N N.zero a :=
  match N.casesDecomp a with
  | .inl h0 => False.elim (h h0)
  | .inr ⟨p, hp⟩ => ⟨p, (N.addStepLeft N.zero p).trans ((congrArg N.step (N.addZeroLeft p)).trans hp.symm)⟩

theorem neZeroOfZeroLt {A : Type u} (N : InitialUnfolding A) {a : A} (h : lt N N.zero a) :
    a ≠ N.zero :=
  fun h0 => notLtZero N N.zero (Eq.subst (motive := lt N N.zero) h0 h)

theorem addLtAddLeft {A : Type u} (N : InitialUnfolding A) (c : A) {a b : A}
    (h : lt N a b) : lt N (N.add c a) (N.add c b) :=
  match h with
  | ⟨k, hk⟩ =>
    ⟨k,
      calc N.add (N.step (N.add c a)) k
          = N.step (N.add (N.add c a) k) := N.addStepLeft (N.add c a) k
        _ = N.step (N.add c (N.add a k)) := congrArg N.step (N.addAssoc c a k)
        _ = N.add c (N.step (N.add a k)) := (N.addStepRight c (N.add a k)).symm
        _ = N.add c (N.add (N.step a) k) := congrArg (N.add c) (N.addStepLeft a k).symm
        _ = N.add c b := congrArg (N.add c) hk⟩

theorem addLtAddRight {A : Type u} (N : InitialUnfolding A) {a b : A} (c : A)
    (h : lt N a b) : lt N (N.add a c) (N.add b c) :=
  Eq.subst (motive := fun x => lt N x (N.add b c)) (N.addComm c a) <|
    Eq.subst (motive := fun y => lt N (N.add c a) y) (N.addComm c b) <|
      addLtAddLeft N c h

/-- Computable boolean zero-test via `N.fold` into `ULift.{u} Bool`. -/
def isZeroU {A : Type u} (N : InitialUnfolding A) (a : A) : ULift.{u} Bool :=
  N.fold (ULift.up true) (fun _ => ULift.up false) a

def isZeroB {A : Type u} (N : InitialUnfolding A) (a : A) : Bool :=
  (isZeroU N a).down

theorem isZeroBZero {A : Type u} (N : InitialUnfolding A) : isZeroB N N.zero = true :=
  congrArg ULift.down (N.foldZero (ULift.up true) (fun _ => ULift.up false))

theorem isZeroBStep {A : Type u} (N : InitialUnfolding A) (a : A) :
    isZeroB N (N.step a) = false :=
  congrArg ULift.down (N.foldStep (ULift.up true) (fun _ => ULift.up false) a)

theorem isZeroBTrueIff {A : Type u} (N : InitialUnfolding A) (a : A) :
    isZeroB N a = true ↔ a = N.zero :=
  ⟨fun h =>
    match N.casesDecomp a with
    | .inl h0 => h0
    | .inr ⟨p, hp⟩ =>
      False.elim (falseNeTrue ((isZeroBStep N p).symm.trans ((congrArg (isZeroB N) hp.symm).trans h))),
   fun h => (congrArg (isZeroB N) h).trans (isZeroBZero N)⟩

/-- Computable boolean `≤` via `N.fold` into `A → ULift.{u} Bool` (zero `Classical.decEq`). -/
def leDecU {A : Type u} (N : InitialUnfolding A) : A → A → ULift.{u} Bool :=
  N.fold
    (fun x => ULift.up (isZeroB N x))
    (fun f x =>
      match N.predOpt x with
      | none => ULift.up true
      | some p => f p)

def leDec {A : Type u} (N : InitialUnfolding A) (a b : A) : Bool :=
  (leDecU N b a).down

private theorem leDecZeroRight {A : Type u} (N : InitialUnfolding A) (a : A) :
    leDec N a N.zero = isZeroB N a :=
  congrArg (fun f => (f a).down)
    (N.foldZero
      (fun x : A => ULift.up (isZeroB N x))
      (fun f x =>
        match N.predOpt x with
        | none => ULift.up true
        | some p => f p))

private theorem leDecStepRightRaw {A : Type u} (N : InitialUnfolding A) (a b : A) :
    leDec N a (N.step b) =
      match N.predOpt a with
      | none => true
      | some p => leDec N p b :=
  have hStep :=
    congrArg (fun f => (f a).down)
      (N.foldStep
        (fun x : A => ULift.up (isZeroB N x))
        (fun f x =>
          match N.predOpt x with
          | none => ULift.up true
          | some p => f p)
        b)
  have hMatch :
      (match N.predOpt a with | none => ULift.up true | some p => leDecU N b p).down =
      match N.predOpt a with | none => true | some p => leDec N p b :=
    match N.predOpt a with
    | none => rfl
    | some _ => rfl
  hStep.trans hMatch

theorem leDecTrueIff {A : Type u} (N : InitialUnfolding A) :
    ∀ a b : A, leDec N a b = true ↔ N.le a b :=
  fun a b =>
    (N.induct (fun y => ∀ x : A, leDec N x y = true ↔ N.le x y)
      (fun x =>
        ⟨fun h =>
          have hx : x = N.zero := (isZeroBTrueIff N x).mp ((leDecZeroRight N x).symm.trans h)
          Eq.subst (motive := fun w => N.le w N.zero) hx.symm (N.leRefl N.zero),
         fun h =>
          have hx : x = N.zero := N.leAntisymm h (zeroLe N x)
          (leDecZeroRight N x).trans ((isZeroBTrueIff N x).mpr hx)⟩)
      (fun y ih x =>
        match hPred : N.predOpt x with
        | none =>
          have hx : x = N.zero := predOptNoneEqZero N hPred
          ⟨fun _ => Eq.subst (motive := fun w => N.le w (N.step y)) hx.symm (zeroLe N (N.step y)),
           fun _ => (leDecStepRightRaw N x y).trans
             (congrArg (fun o => match o with | none => true | some p => leDec N p y) hPred)⟩
        | some p =>
          have hx : x = N.step p := predOptSomeEqStep N hPred
          have hRaw : leDec N x (N.step y) = leDec N p y :=
            (leDecStepRightRaw N x y).trans
              (congrArg (fun o => match o with | none => true | some q => leDec N q y) hPred)
          ⟨fun h =>
            have hLePY : N.le p y := (ih p).mp (hRaw.symm.trans h)
            Eq.subst (motive := fun w => N.le w (N.step y)) hx.symm (stepLeStepOfLe N hLePY),
           fun h =>
            have hLeSP : N.le (N.step p) (N.step y) :=
              Eq.subst (motive := fun w => N.le w (N.step y)) hx h
            hRaw.trans ((ih p).mpr (leOfStepLeStep N hLeSP))⟩)
      b) a

/-- Computable boolean equality via `N.fold` into `A → ULift.{u} Bool` (zero `Classical.decEq`). -/
def decEqU {A : Type u} (N : InitialUnfolding A) : A → A → ULift.{u} Bool :=
  N.fold
    (fun x => ULift.up (isZeroB N x))
    (fun f x =>
      match N.predOpt x with
      | none => ULift.up false
      | some p => f p)

def decEq {A : Type u} (N : InitialUnfolding A) (a b : A) : Bool :=
  (decEqU N b a).down

private theorem decEqZeroRight {A : Type u} (N : InitialUnfolding A) (a : A) :
    decEq N a N.zero = isZeroB N a :=
  congrArg (fun f => (f a).down)
    (N.foldZero
      (fun x : A => ULift.up (isZeroB N x))
      (fun f x =>
        match N.predOpt x with
        | none => ULift.up false
        | some p => f p))

private theorem decEqStepRightRaw {A : Type u} (N : InitialUnfolding A) (a b : A) :
    decEq N a (N.step b) =
      match N.predOpt a with
      | none => false
      | some p => decEq N p b :=
  have hStep :=
    congrArg (fun f => (f a).down)
      (N.foldStep
        (fun x : A => ULift.up (isZeroB N x))
        (fun f x =>
          match N.predOpt x with
          | none => ULift.up false
          | some p => f p)
        b)
  have hMatch :
      (match N.predOpt a with | none => ULift.up false | some p => decEqU N b p).down =
      match N.predOpt a with | none => false | some p => decEq N p b :=
    match N.predOpt a with
    | none => rfl
    | some _ => rfl
  hStep.trans hMatch

theorem decEqTrueIff {A : Type u} (N : InitialUnfolding A) :
    ∀ a b : A, decEq N a b = true ↔ a = b :=
  fun a b =>
    (N.induct (fun y => ∀ x : A, decEq N x y = true ↔ x = y)
      (fun x =>
        ⟨fun h => (isZeroBTrueIff N x).mp ((decEqZeroRight N x).symm.trans h),
         fun h => (decEqZeroRight N x).trans ((isZeroBTrueIff N x).mpr h)⟩)
      (fun y ih x =>
        match hPred : N.predOpt x with
        | none =>
          have hx : x = N.zero := predOptNoneEqZero N hPred
          have hRaw : decEq N x (N.step y) = false :=
            (decEqStepRightRaw N x y).trans
              (congrArg (fun o => match o with | none => false | some q => decEq N q y) hPred)
          ⟨fun h => False.elim (falseNeTrue (hRaw.symm.trans h)),
           fun h => False.elim (N.stepNeZero y (h.symm.trans hx))⟩
        | some p =>
          have hx : x = N.step p := predOptSomeEqStep N hPred
          have hRaw : decEq N x (N.step y) = decEq N p y :=
            (decEqStepRightRaw N x y).trans
              (congrArg (fun o => match o with | none => false | some q => decEq N q y) hPred)
          ⟨fun h => hx.trans (congrArg N.step ((ih p).mp (hRaw.symm.trans h))),
           fun h => hRaw.trans ((ih p).mpr (N.stepInj (hx.symm.trans h)))⟩)
      b) a

theorem decEqRefl {A : Type u} (N : InitialUnfolding A) (a : A) : decEq N a a = true :=
  (decEqTrueIff N a a).mpr rfl

theorem decEqFalseOfNe {A : Type u} (N : InitialUnfolding A) {a b : A} (h : a ≠ b) :
    decEq N a b = false :=
  match hDec : decEq N a b with
  | true => False.elim (h ((decEqTrueIff N a b).mp hDec))
  | false => rfl

theorem neOfDecEqFalse {A : Type u} (N : InitialUnfolding A) {a b : A} (h : decEq N a b = false) :
    a ≠ b :=
  fun hEq => trueNeFalse (((decEqTrueIff N a b).mpr hEq).symm.trans h)

/-- Constructive `Decidable (N.le a b)` backed by `leDec`. -/
def leDecidable {A : Type u} (N : InitialUnfolding A) (a b : A) : Decidable (N.le a b) :=
  match h : leDec N a b with
  | true => isTrue ((leDecTrueIff N a b).mp h)
  | false => isFalse (fun hLe => trueNeFalse (((leDecTrueIff N a b).mpr hLe).symm.trans h))

/-- Constructive `Decidable (a = b)` backed by `decEq`. -/
def eqDecidable {A : Type u} (N : InitialUnfolding A) (a b : A) : Decidable (a = b) :=
  match h : decEq N a b with
  | true => isTrue ((decEqTrueIff N a b).mp h)
  | false => isFalse (neOfDecEqFalse N h)

/-- Constructive `Decidable (lt N a b)` backed by `leDec`. -/
def ltDecidable {A : Type u} (N : InitialUnfolding A) (a b : A) : Decidable (lt N a b) :=
  leDecidable N (N.step a) b

/-! ## §2. Saturating Subtraction & Native `positiveFloor` -/

/-- Saturating predecessor returning `N.zero` at `N.zero`. -/
def predSat {A : Type u} (N : InitialUnfolding A) (x : A) : A :=
  match N.predOpt x with
  | none => N.zero
  | some p => p

theorem predSatZero {A : Type u} (N : InitialUnfolding A) : predSat N N.zero = N.zero :=
  congrArg (fun o => match o with | none => N.zero | some p => p) N.predOptZero

theorem predSatStep {A : Type u} (N : InitialUnfolding A) (x : A) :
    predSat N (N.step x) = x :=
  congrArg (fun o => match o with | none => N.zero | some p => p) (N.predOptStep x)

/-- Saturating subtraction via `N.fold`. -/
def sub {A : Type u} (N : InitialUnfolding A) (a b : A) : A :=
  N.fold a (predSat N) b

theorem subZeroRight {A : Type u} (N : InitialUnfolding A) (a : A) : sub N a N.zero = a :=
  N.foldZero a (predSat N)

theorem subStepRight {A : Type u} (N : InitialUnfolding A) (a b : A) :
    sub N a (N.step b) = predSat N (sub N a b) :=
  N.foldStep a (predSat N) b

theorem zeroSub {A : Type u} (N : InitialUnfolding A) : ∀ b : A, sub N N.zero b = N.zero :=
  N.induct (fun b => sub N N.zero b = N.zero)
    (subZeroRight N N.zero)
    (fun b ih => (subStepRight N N.zero b).trans ((congrArg (predSat N) ih).trans (predSatZero N)))

private theorem predSatSubComm {A : Type u} (N : InitialUnfolding A) (a : A) :
    ∀ b : A, predSat N (sub N a b) = sub N (predSat N a) b :=
  N.induct (fun b => predSat N (sub N a b) = sub N (predSat N a) b)
    (congrArg (predSat N) (subZeroRight N a) |>.trans (subZeroRight N (predSat N a)).symm)
    (fun b ih =>
      calc predSat N (sub N a (N.step b))
          = predSat N (predSat N (sub N a b)) := congrArg (predSat N) (subStepRight N a b)
        _ = predSat N (sub N (predSat N a) b) := congrArg (predSat N) ih
        _ = sub N (predSat N a) (N.step b) := (subStepRight N (predSat N a) b).symm)

theorem subStepStep {A : Type u} (N : InitialUnfolding A) (a b : A) :
    sub N (N.step a) (N.step b) = sub N a b :=
  calc sub N (N.step a) (N.step b)
      = predSat N (sub N (N.step a) b) := subStepRight N (N.step a) b
    _ = sub N (predSat N (N.step a)) b := predSatSubComm N (N.step a) b
    _ = sub N a b := congrArg (fun w => sub N w b) (predSatStep N a)

theorem subEqZeroOfLe {A : Type u} (N : InitialUnfolding A) :
    ∀ {a b : A}, N.le a b → sub N a b = N.zero :=
  fun {a b} =>
    (N.induct (fun x => ∀ y : A, N.le x y → sub N x y = N.zero)
      (fun y _ => zeroSub N y)
      (fun x ih y hLe =>
        match N.casesDecomp y with
        | .inl hy0 =>
          False.elim (notLtZero N x (Eq.subst (motive := lt N x) hy0 hLe))
        | .inr ⟨y', hy'⟩ =>
          have hLe' : N.le x y' :=
            leOfStepLeStep N (Eq.subst (motive := N.le (N.step x)) hy' hLe)
          calc sub N (N.step x) y
              = sub N (N.step x) (N.step y') := congrArg (sub N (N.step x)) hy'
            _ = sub N x y' := subStepStep N x y'
            _ = N.zero := ih y' hLe')
      a) b

theorem addSubCancel {A : Type u} (N : InitialUnfolding A) (a : A) :
    ∀ c : A, sub N (N.add a c) c = a :=
  N.induct (fun c => sub N (N.add a c) c = a)
    ((subZeroRight N (N.add a N.zero)).trans (N.addZeroRight a))
    (fun c ih =>
      calc sub N (N.add a (N.step c)) (N.step c)
          = sub N (N.step (N.add a c)) (N.step c) :=
            congrArg (fun w => sub N w (N.step c)) (N.addStepRight a c)
        _ = sub N (N.add a c) c := subStepStep N (N.add a c) c
        _ = a := ih)

theorem subAddCancelOfLe {A : Type u} (N : InitialUnfolding A) {a c : A}
    (h : N.le c a) : N.add (sub N a c) c = a :=
  match h with
  | ⟨k, hk⟩ =>
    have hEq : N.add k c = a := (N.addComm k c).trans hk
    have hSub : sub N a c = k :=
      (congrArg (fun w => sub N w c) hEq.symm).trans (addSubCancel N k c)
    (congrArg (fun w => N.add w c) hSub).trans hEq

/-- Native positive-floor inequality characterization on any `InitialUnfolding`. -/
theorem initialPositiveFloor {A : Type u} (N : InitialUnfolding A)
    {floor reserve draw : A} (hPos : lt N N.zero floor) :
    N.le floor (sub N reserve draw) ↔ N.le (N.add floor draw) reserve :=
  ⟨fun h =>
    have hDrawLe : N.le draw reserve :=
      match leOrLt N draw reserve with
      | .inl hLe => hLe
      | .inr hLt =>
        have hSub0 : sub N reserve draw = N.zero := subEqZeroOfLe N (leOfLt N hLt)
        have hFloor0 : N.le floor N.zero := Eq.subst (motive := N.le floor) hSub0 h
        False.elim (notLeOfLt N hPos hFloor0)
    Eq.subst (motive := N.le (N.add floor draw)) (subAddCancelOfLe N hDrawLe)
      (N.addLeAdd h (N.leRefl draw)),
   fun h =>
    have hDrawLe : N.le draw reserve := N.leTrans (addLeSelfRight N floor draw) h
    have hRearr : N.le (N.add floor draw) (N.add (sub N reserve draw) draw) :=
      Eq.subst (motive := N.le (N.add floor draw)) (subAddCancelOfLe N hDrawLe).symm h
    addLeCancelRight N hRearr⟩

/-- Zero-floor vacuity: `0 ≤ 0 - draw` always holds, showing `lt N N.zero floor` is non-omissible. -/
theorem initialZeroFloorVacuity {A : Type u} (N : InitialUnfolding A) (draw : A) :
    N.le N.zero (sub N N.zero draw) :=
  zeroLe N (sub N N.zero draw)

/-- Witness that dropping `lt N N.zero floor` breaks the `positiveFloor` equivalence at `draw = one`. -/
theorem initialZeroFloorSeparates {A : Type u} (N : InitialUnfolding A) :
    N.le N.zero (sub N N.zero N.one) ∧ ¬ N.le (N.add N.zero N.one) N.zero :=
  ⟨initialZeroFloorVacuity N N.one,
   fun h => notLtZero N N.zero (Eq.subst (motive := fun w => N.le w N.zero) (N.addZeroLeft N.one) h)⟩

/-! ## §3. Well-Founded Strict Order (`ltAcc`) & Single-`fold` Euclidean `divMod` -/

/-- Accessibility of every element under `lt N`, proved purely via `N.induct` (zero `Nat`). -/
theorem ltAcc {A : Type u} (N : InitialUnfolding A) : ∀ a : A, Acc (lt N) a :=
  let strong : ∀ n : A, ∀ a : A, N.le a n → Acc (lt N) a :=
    N.induct
      (fun n => ∀ a : A, N.le a n → Acc (lt N) a)
      (fun a ha =>
        have hEq : a = N.zero := N.leAntisymm ha (zeroLe N a)
        Eq.subst (motive := Acc (lt N)) hEq.symm
          (Acc.intro N.zero fun b hb => False.elim (notLtZero N b hb)))
      (fun _ ih a ha =>
        Acc.intro a fun b hb =>
          ih b (leOfStepLeStep N (ltOfLtOfLe N hb ha)))
  fun a => strong a a (N.leRefl a)

/-- One step of the single-outer-`fold` Euclidean division counter `(quotient, remainder)`.
The step invokes `decEq`, which itself uses `N.fold`. -/
def divModStep {A : Type u} (N : InitialUnfolding A) (b : A) (p : A × A) : A × A :=
  match decEq N (N.step p.2) b with
  | true => (N.step p.1, N.zero)
  | false => (p.1, N.step p.2)

/-- Single-outer-`fold` Euclidean division loop (valid when `b ≠ N.zero`). -/
def divModLoop {A : Type u} (N : InitialUnfolding A) (a b : A) : A × A :=
  N.fold (N.zero, N.zero) (divModStep N b) a

/-- Total Euclidean division returning `(quotient, remainder)`.
**Explicit total convention for division by zero:** `divMod N a N.zero = (N.zero, a)`. -/
def divMod {A : Type u} (N : InitialUnfolding A) (a b : A) : A × A :=
  match decEq N b N.zero with
  | true => (N.zero, a)
  | false => divModLoop N a b

theorem divModZero {A : Type u} (N : InitialUnfolding A) (a : A) :
    divMod N a N.zero = (N.zero, a) :=
  congrArg (fun x => match x with | true => (N.zero, a) | false => divModLoop N a N.zero)
    (decEqRefl N N.zero)

private theorem divModOfNeZero {A : Type u} (N : InitialUnfolding A) (a : A) {b : A}
    (hb : b ≠ N.zero) : divMod N a b = divModLoop N a b :=
  congrArg (fun x => match x with | true => (N.zero, a) | false => divModLoop N a b)
    (decEqFalseOfNe N hb)

private theorem divModLoopSpec {A : Type u} (N : InitialUnfolding A) {b : A} (hb : b ≠ N.zero) :
    ∀ a : A,
      a = N.add (N.mul b (divModLoop N a b).1) (divModLoop N a b).2 ∧
      lt N (divModLoop N a b).2 b :=
  N.induct
    (fun a =>
      a = N.add (N.mul b (divModLoop N a b).1) (divModLoop N a b).2 ∧
      lt N (divModLoop N a b).2 b)
    (have h0 : divModLoop N N.zero b = (N.zero, N.zero) :=
       N.foldZero (N.zero, N.zero) (divModStep N b)
     have hEq : N.zero = N.add (N.mul b N.zero) N.zero :=
       ((congrArg (fun w => N.add w N.zero) (N.mulZeroRight b)).trans (N.addZeroRight N.zero)).symm
     ⟨Eq.subst (motive := fun p => N.zero = N.add (N.mul b p.1) p.2) h0.symm hEq,
      Eq.subst (motive := fun p => lt N p.2 b) h0.symm (zeroLtOfNeZero N hb)⟩)
    (fun a ih =>
      let p := divModLoop N a b
      have hStep : divModLoop N (N.step a) b = divModStep N b p :=
        N.foldStep (N.zero, N.zero) (divModStep N b) a
      have hMain :
          N.step a = N.add (N.mul b (divModStep N b p).1) (divModStep N b p).2 ∧
          lt N (divModStep N b p).2 b :=
        match hDec : decEq N (N.step p.2) b with
        | true =>
          have hEqB : N.step p.2 = b := (decEqTrueIff N (N.step p.2) b).mp hDec
          have hBranch : divModStep N b p = (N.step p.1, N.zero) :=
            congrArg (fun x => match x with | true => (N.step p.1, N.zero) | false => (p.1, N.step p.2)) hDec
          have hArith : N.step a = N.add (N.mul b (N.step p.1)) N.zero :=
            calc N.step a
                = N.step (N.add (N.mul b p.1) p.2) := congrArg N.step ih.1
              _ = N.add (N.mul b p.1) (N.step p.2) := (N.addStepRight (N.mul b p.1) p.2).symm
              _ = N.add (N.mul b p.1) b := congrArg (N.add (N.mul b p.1)) hEqB
              _ = N.add b (N.mul b p.1) := N.addComm (N.mul b p.1) b
              _ = N.mul b (N.step p.1) := (N.mulStepRight b p.1).symm
              _ = N.add (N.mul b (N.step p.1)) N.zero := (N.addZeroRight (N.mul b (N.step p.1))).symm
          ⟨Eq.subst (motive := fun q => N.step a = N.add (N.mul b q.1) q.2) hBranch.symm hArith,
           Eq.subst (motive := fun q => lt N q.2 b) hBranch.symm (zeroLtOfNeZero N hb)⟩
        | false =>
          have hNeB : N.step p.2 ≠ b := neOfDecEqFalse N hDec
          have hBranch : divModStep N b p = (p.1, N.step p.2) :=
            congrArg (fun x => match x with | true => (N.step p.1, N.zero) | false => (p.1, N.step p.2)) hDec
          have hArith : N.step a = N.add (N.mul b p.1) (N.step p.2) :=
            (congrArg N.step ih.1).trans (N.addStepRight (N.mul b p.1) p.2).symm
          have hLt' : lt N (N.step p.2) b :=
            match ltOrEqOfLe N ih.2 with
            | .inl hLt => hLt
            | .inr hEq => False.elim (hNeB hEq)
          ⟨Eq.subst (motive := fun q => N.step a = N.add (N.mul b q.1) q.2) hBranch.symm hArith,
           Eq.subst (motive := fun q => lt N q.2 b) hBranch.symm hLt'⟩
      ⟨Eq.subst (motive := fun q => N.step a = N.add (N.mul b q.1) q.2) hStep.symm hMain.1,
       Eq.subst (motive := fun q => lt N q.2 b) hStep.symm hMain.2⟩)

/-- Euclidean division specification for any nonzero divisor `b ≠ N.zero`. -/
theorem divModSpec {A : Type u} (N : InitialUnfolding A) (a : A) {b : A} (hb : b ≠ N.zero) :
    a = N.add (N.mul b (divMod N a b).1) (divMod N a b).2 ∧
    lt N (divMod N a b).2 b :=
  have hEq : divMod N a b = divModLoop N a b := divModOfNeZero N a hb
  have hSpec := divModLoopSpec N hb a
  ⟨Eq.subst (motive := fun q => a = N.add (N.mul b q.1) q.2) hEq.symm hSpec.1,
   Eq.subst (motive := fun q => lt N q.2 b) hEq.symm hSpec.2⟩

private theorem divModPairUnique {A : Type u} (N : InitialUnfolding A)
    {a b q₁ r₁ q₂ r₂ : A}
    (hEq₁ : a = N.add (N.mul b q₁) r₁) (hLt₁ : lt N r₁ b)
    (hEq₂ : a = N.add (N.mul b q₂) r₂) (hLt₂ : lt N r₂ b) :
    q₁ = q₂ ∧ r₁ = r₂ :=
  have notQuotLt : ∀ {u ru v rv : A},
      a = N.add (N.mul b u) ru → lt N ru b →
      a = N.add (N.mul b v) rv → lt N u v → False :=
    fun {u ru v rv} hU hRu hV hUV =>
      have h1 : N.le (N.step a) (N.mul b (N.step u)) :=
        N.leTrans
          (N.toOrderedScale.leOfEq ((congrArg N.step hU).trans (N.addStepRight (N.mul b u) ru).symm))
          (N.leTrans (N.addLeAdd (N.leRefl (N.mul b u)) hRu)
            (N.toOrderedScale.leOfEq ((N.addComm (N.mul b u) b).trans (N.mulStepRight b u).symm)))
      have h2 : N.le (N.mul b (N.step u)) a :=
        N.leTrans (mulLeMulLeft N b hUV)
          (N.leTrans (addLeSelfLeft N (N.mul b v) rv) (N.toOrderedScale.leOfEq hV.symm))
      ltIrrefl N a (N.leTrans h1 h2)
  have hQ : q₁ = q₂ :=
    match ltTrichotomy N q₁ q₂ with
    | .inl hLt => False.elim (notQuotLt hEq₁ hLt₁ hEq₂ hLt)
    | .inr (.inl hEq) => hEq
    | .inr (.inr hGt) => False.elim (notQuotLt hEq₂ hLt₂ hEq₁ hGt)
  have hR : r₁ = r₂ :=
    N.addEqLeftCancel (Eq.subst (motive := fun w => N.add (N.mul b w) r₁ = N.add (N.mul b q₂) r₂) hQ
      (hEq₁.symm.trans hEq₂))
  ⟨hQ, hR⟩

/-- Uniqueness of Euclidean quotient and remainder for any nonzero divisor `b ≠ N.zero`. -/
theorem divModUnique {A : Type u} (N : InitialUnfolding A) (a : A) {b q r : A}
    (hb : b ≠ N.zero) (hEq : a = N.add (N.mul b q) r) (hLt : lt N r b) :
    q = (divMod N a b).1 ∧ r = (divMod N a b).2 :=
  have hSpec := divModSpec N a hb
  divModPairUnique N hEq hLt hSpec.1 hSpec.2

/-! ## §4. Native Cantor Pairing Bijection (`pair`, `unpair`) -/

/-- State step accumulating `(index, tri index)` in a single outer `N.fold` (step calls `N.add`). -/
private def triState {A : Type u} (N : InitialUnfolding A) (n : A) : A × A :=
  N.fold (N.zero, N.zero) (fun p => (N.step p.1, N.add p.2 (N.step p.1))) n

private theorem triStateFst {A : Type u} (N : InitialUnfolding A) :
    ∀ n : A, (triState N n).1 = n :=
  N.induct (fun n => (triState N n).1 = n)
    (congrArg Prod.fst (N.foldZero (N.zero, N.zero) (fun p => (N.step p.1, N.add p.2 (N.step p.1)))))
    (fun n ih =>
      (congrArg Prod.fst
        (N.foldStep (N.zero, N.zero) (fun p => (N.step p.1, N.add p.2 (N.step p.1))) n)).trans
        (congrArg N.step ih))

/-- Triangular numbers `tri N n = 0 + 1 + ⋯ + n` via a single `N.fold` (zero `Nat`, zero division). -/
def tri {A : Type u} (N : InitialUnfolding A) (n : A) : A :=
  (triState N n).2

theorem triZero {A : Type u} (N : InitialUnfolding A) : tri N N.zero = N.zero :=
  congrArg Prod.snd (N.foldZero (N.zero, N.zero) (fun p => (N.step p.1, N.add p.2 (N.step p.1))))

theorem triStep {A : Type u} (N : InitialUnfolding A) (n : A) :
    tri N (N.step n) = N.add (tri N n) (N.step n) :=
  (congrArg Prod.snd
    (N.foldStep (N.zero, N.zero) (fun p => (N.step p.1, N.add p.2 (N.step p.1))) n)).trans
    (congrArg (fun w => N.add (tri N n) (N.step w)) (triStateFst N n))

theorem triMono {A : Type u} (N : InitialUnfolding A) {a b : A} (h : N.le a b) :
    N.le (tri N a) (tri N b) :=
  match h with
  | ⟨k, hk⟩ =>
    Eq.subst (motive := fun w => N.le (tri N a) (tri N w)) hk <|
      N.induct (fun m => N.le (tri N a) (tri N (N.add a m)))
        (Eq.subst (motive := fun w => N.le (tri N a) (tri N w)) (N.addZeroRight a).symm
          (N.leRefl (tri N a)))
        (fun m ih =>
          N.leTrans ih
            (Eq.subst (motive := fun w => N.le (tri N (N.add a m)) (tri N w))
              (N.addStepRight a m).symm
              (Eq.subst (motive := N.le (tri N (N.add a m)))
                (triStep N (N.add a m)).symm
                (addLeSelfLeft N (tri N (N.add a m)) (N.step (N.add a m))))))
        k

/-- Native Cantor pairing function `pair N (x, y) = tri (x + y) + y`. -/
def pair {A : Type u} (N : InitialUnfolding A) (p : A × A) : A :=
  N.add (tri N (N.add p.1 p.2)) p.2

theorem pairZero {A : Type u} (N : InitialUnfolding A) :
    pair N (N.zero, N.zero) = N.zero :=
  (congrArg (fun w => N.add (tri N w) N.zero) (N.addZeroRight N.zero)).trans
    ((congrArg (fun w => N.add w N.zero) (triZero N)).trans (N.addZeroRight N.zero))

/-- One diagonal step enumerating `A × A` in Cantor order. -/
def diagStep {A : Type u} (N : InitialUnfolding A) (p : A × A) : A × A :=
  match N.predOpt p.1 with
  | none => (N.step p.2, N.zero)
  | some x' => (x', N.step p.2)

/-- `pair` intertwines `diagStep` with `N.step`. -/
theorem pairDiagStep {A : Type u} (N : InitialUnfolding A) (p : A × A) :
    pair N (diagStep N p) = N.step (pair N p) :=
  match hPred : N.predOpt p.1 with
  | none =>
    have hx : p.1 = N.zero := predOptNoneEqZero N hPred
    have hStep : diagStep N p = (N.step p.2, N.zero) :=
      congrArg (fun o => match o with | none => (N.step p.2, N.zero) | some x' => (x', N.step p.2)) hPred
    calc pair N (diagStep N p)
        = pair N (N.step p.2, N.zero) := congrArg (pair N) hStep
      _ = N.add (tri N (N.add (N.step p.2) N.zero)) N.zero := rfl
      _ = tri N (N.step p.2) :=
          (N.addZeroRight (tri N (N.add (N.step p.2) N.zero))).trans
            (congrArg (tri N) (N.addZeroRight (N.step p.2)))
      _ = N.add (tri N p.2) (N.step p.2) := triStep N p.2
      _ = N.step (N.add (tri N p.2) p.2) := N.addStepRight (tri N p.2) p.2
      _ = N.step (N.add (tri N (N.add N.zero p.2)) p.2) :=
          congrArg (fun w => N.step (N.add (tri N w) p.2)) (N.addZeroLeft p.2).symm
      _ = N.step (pair N p) :=
          congrArg (fun w => N.step (N.add (tri N (N.add w p.2)) p.2)) hx.symm
  | some x' =>
    have hx : p.1 = N.step x' := predOptSomeEqStep N hPred
    have hStep : diagStep N p = (x', N.step p.2) :=
      congrArg (fun o => match o with | none => (N.step p.2, N.zero) | some q => (q, N.step p.2)) hPred
    have hSum : N.add x' (N.step p.2) = N.add p.1 p.2 :=
      calc N.add x' (N.step p.2)
          = N.step (N.add x' p.2) := N.addStepRight x' p.2
        _ = N.add (N.step x') p.2 := (N.addStepLeft x' p.2).symm
        _ = N.add p.1 p.2 := congrArg (fun w => N.add w p.2) hx.symm
    calc pair N (diagStep N p)
        = pair N (x', N.step p.2) := congrArg (pair N) hStep
      _ = N.add (tri N (N.add x' (N.step p.2))) (N.step p.2) := rfl
      _ = N.add (tri N (N.add p.1 p.2)) (N.step p.2) :=
          congrArg (fun w => N.add (tri N w) (N.step p.2)) hSum
      _ = N.step (N.add (tri N (N.add p.1 p.2)) p.2) :=
          N.addStepRight (tri N (N.add p.1 p.2)) p.2
      _ = N.step (pair N p) := rfl

/-- Native Cantor unpairing via `N.fold` over `diagStep` (zero `Nat`, zero division). -/
def unpair {A : Type u} (N : InitialUnfolding A) (z : A) : A × A :=
  N.fold (N.zero, N.zero) (diagStep N) z

theorem unpairZero {A : Type u} (N : InitialUnfolding A) :
    unpair N N.zero = (N.zero, N.zero) :=
  N.foldZero (N.zero, N.zero) (diagStep N)

theorem unpairStep {A : Type u} (N : InitialUnfolding A) (z : A) :
    unpair N (N.step z) = diagStep N (unpair N z) :=
  N.foldStep (N.zero, N.zero) (diagStep N) z

/-- Right inverse of Cantor pairing: `pair N (unpair N z) = z`. -/
theorem pairUnpair {A : Type u} (N : InitialUnfolding A) :
    ∀ z : A, pair N (unpair N z) = z :=
  N.induct (fun z => pair N (unpair N z) = z)
    ((congrArg (pair N) (unpairZero N)).trans (pairZero N))
    (fun z ih =>
      calc pair N (unpair N (N.step z))
          = pair N (diagStep N (unpair N z)) := congrArg (pair N) (unpairStep N z)
        _ = N.step (pair N (unpair N z)) := pairDiagStep N (unpair N z)
        _ = N.step z := congrArg N.step ih)

private theorem pairLtTriStepSum {A : Type u} (N : InitialUnfolding A) (p : A × A) :
    lt N (pair N p) (tri N (N.step (N.add p.1 p.2))) :=
  have hYLe : N.le p.2 (N.add p.1 p.2) := addLeSelfRight N p.1 p.2
  have hYLt : lt N p.2 (N.step (N.add p.1 p.2)) := stepLeStepOfLe N hYLe
  Eq.subst (motive := lt N (pair N p)) (triStep N (N.add p.1 p.2)).symm
    (addLtAddLeft N (tri N (N.add p.1 p.2)) hYLt)

/-- Injectivity of Cantor pairing `pair N`. -/
theorem pairInj {A : Type u} (N : InitialUnfolding A) {p q : A × A}
    (h : pair N p = pair N q) : p = q :=
  let sp := N.add p.1 p.2
  let sq := N.add q.1 q.2
  have notSumLt : ∀ {u v : A × A}, pair N u = pair N v →
      lt N (N.add u.1 u.2) (N.add v.1 v.2) → False :=
    fun {u v} hEq hLt =>
      have h1 : N.le (tri N (N.step (N.add u.1 u.2))) (pair N u) :=
        N.leTrans (triMono N hLt)
          (N.leTrans (addLeSelfLeft N (tri N (N.add v.1 v.2)) v.2)
            (N.toOrderedScale.leOfEq hEq.symm))
      notLeOfLt N (pairLtTriStepSum N u) h1
  have hSum : sp = sq :=
    match ltTrichotomy N sp sq with
    | .inl hLt => False.elim (notSumLt h hLt)
    | .inr (.inl hEq) => hEq
    | .inr (.inr hGt) => False.elim (notSumLt h.symm hGt)
  have hY : p.2 = q.2 :=
    N.addEqLeftCancel
      (Eq.subst (motive := fun w => N.add (tri N w) p.2 = N.add (tri N sq) q.2) hSum h)
  have hX : p.1 = q.1 :=
    N.addEqRightCancel
      (Eq.subst (motive := fun w => N.add p.1 w = N.add q.1 q.2) hY hSum)
  (congrArg (fun x => (x, p.2)) hX).trans (congrArg (fun y => (q.1, y)) hY)

/-- Left inverse of Cantor pairing: `unpair N (pair N p) = p`. -/
theorem unpairPair {A : Type u} (N : InitialUnfolding A) (p : A × A) :
    unpair N (pair N p) = p :=
  pairInj N (pairUnpair N (pair N p))

end Dao.Core.Number.NumberArithmetic
