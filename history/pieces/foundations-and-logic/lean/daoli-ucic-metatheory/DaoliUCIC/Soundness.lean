import DaoliUCIC.LevelAlgebra
import DaoliUCIC.TaintLattice
import DaoliUCIC.Syntax
import DaoliUCIC.Typing

set_option warningAsError true
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace DaoliUCIC

/-- A carrier with explicit observational equivalence. -/
structure SemSetoid.{u} where
  Car : Type u
  Eqv : Car → Car → Prop
  refl : ∀ x, Eqv x x
  symm : ∀ {x y}, Eqv x y → Eqv y x
  trans : ∀ {x y z}, Eqv x y → Eqv y z → Eqv x z

abbrev Setoid0 := SemSetoid.{0}
abbrev Setoid1 := SemSetoid.{1}

def PropSetoid : Setoid0 :=
  ⟨Prop, Iff, fun _ => Iff.rfl, Iff.symm, Iff.trans⟩

def proofSetoid (P : Prop) : Setoid0 :=
  ⟨PLift P, fun _ _ => True, fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩

def discreteSetoid (A : Type u) : SemSetoid.{u} := ⟨A, Eq, Eq.refl, Eq.symm, Eq.trans⟩

structure SemIso (A B : SemSetoid.{u}) where
  f : A.Car → B.Car
  g : B.Car → A.Car
  mapF : ∀ {x y}, A.Eqv x y → B.Eqv (f x) (f y)
  mapG : ∀ {x y}, B.Eqv x y → A.Eqv (g x) (g y)
  leftInv : ∀ x, A.Eqv (g (f x)) x
  rightInv : ∀ y, B.Eqv (f (g y)) y

def SemIso.ident (A : SemSetoid) : SemIso A A :=
  ⟨id, id, id, id, A.refl, A.refl⟩

def SemIso.inverse {A B : SemSetoid} (i : SemIso A B) : SemIso B A :=
  ⟨i.g, i.f, i.mapG, i.mapF, i.rightInv, i.leftInv⟩

def SemIso.compose {A B C : SemSetoid} (i : SemIso A B) (j : SemIso B C) : SemIso A C :=
  ⟨j.f ∘ i.f, i.g ∘ j.g, fun h => j.mapF (i.mapF h), fun h => i.mapG (j.mapG h),
   fun x => A.trans (i.mapG (j.leftInv (i.f x))) (i.leftInv x),
   fun z => C.trans (j.mapF (i.rightInv (j.g z))) (j.rightInv z)⟩

def setoidUniverse : SemSetoid.{u+1} where
  Car := SemSetoid.{u}
  Eqv A B := Nonempty (SemIso A B)
  refl A := ⟨.ident A⟩
  symm := fun ⟨i⟩ => ⟨i.inverse⟩
  trans := fun ⟨i⟩ ⟨j⟩ => ⟨i.compose j⟩

abbrev Setoid0Setoid : Setoid1 := setoidUniverse

/-- An extensional dependent family. Transport respects the fiber equivalence,
identity, and composition. All three laws are pointwise. -/
structure SemFamily (A : SemSetoid.{u}) where
  fiber : A.Car → SemSetoid.{v}
  transport : ∀ {x y}, A.Eqv x y → (fiber x).Car → (fiber y).Car
  mapEqv : ∀ {x y} (h : A.Eqv x y) {a b}, (fiber x).Eqv a b →
    (fiber y).Eqv (transport h a) (transport h b)
  identity : ∀ x a, (fiber x).Eqv (transport (A.refl x) a) a
  comp : ∀ {x y z} (h : A.Eqv x y) (k : A.Eqv y z) a,
    (fiber z).Eqv (transport (A.trans h k) a) (transport k (transport h a))

def SemFamily.across {A : SemSetoid} (B : SemFamily A) {x y} (h : A.Eqv x y)
    (a : (B.fiber x).Car) (b : (B.fiber y).Car) := (B.fiber y).Eqv (B.transport h a) b

def setoidPi {A : SemSetoid} (B : SemFamily A) : SemSetoid where
  Car := { f : ∀ x, (B.fiber x).Car // ∀ x y (h : A.Eqv x y), B.across h (f x) (f y) }
  Eqv f g := ∀ x, (B.fiber x).Eqv (f.val x) (g.val x)
  refl f x := (B.fiber x).refl (f.val x)
  symm h x := (B.fiber x).symm (h x)
  trans h k x := (B.fiber x).trans (h x) (k x)

abbrev SetoidFun0 {A : Setoid0} (B : SemFamily.{0,0} A) : Setoid0 := setoidPi B
abbrev SetoidFun1 {A : Setoid1} (B : SemFamily.{1,1} A) : Setoid1 := setoidPi B

theorem setoidPi_beta {A : SemSetoid} {B : SemFamily A} (f : ∀ x, (B.fiber x).Car)
    (h : ∀ x y (e : A.Eqv x y), B.across e (f x) (f y)) (x : A.Car) :
    (B.fiber x).Eqv ((⟨f, h⟩ : (setoidPi B).Car).val x) (f x) := (B.fiber x).refl _

theorem setoidPi_eta {A : SemSetoid} {B : SemFamily A} (f : (setoidPi B).Car) :
    (setoidPi B).Eqv f ⟨fun x => f.val x, f.property⟩ := (setoidPi B).refl f

/-- Fiberwise isomorphisms that preserve the section condition in each
direction induce an isomorphism of dependent function setoids. -/
def setoidPi_congr {A : SemSetoid} {B C : SemFamily A}
    (i : ∀ x, SemIso (B.fiber x) (C.fiber x))
    (forward : ∀ x y (h : A.Eqv x y) a b, B.across h a b → C.across h ((i x).f a) ((i y).f b))
    (backward : ∀ x y (h : A.Eqv x y) a b, C.across h a b → B.across h ((i x).g a) ((i y).g b)) :
    SemIso (setoidPi B) (setoidPi C) where
  f f := ⟨fun x => (i x).f (f.val x), fun x y h => forward x y h _ _ (f.property x y h)⟩
  g g := ⟨fun x => (i x).g (g.val x), fun x y h => backward x y h _ _ (g.property x y h)⟩
  mapF h x := (i x).mapF (h x)
  mapG h x := (i x).mapG (h x)
  leftInv f x := (i x).leftInv (f.val x)
  rightInv g x := (i x).rightInv (g.val x)

def propPi (A : SemSetoid.{u}) (B : A.Car → Prop) : Prop := ∀ x, B x

/-- The proposed universe equivalence has a concrete cost for large Eq elimination.
Transport in the decoding family would choose an inhabitant of every inhabited
small carrier. Equip the carrier with the total equivalence relation. -/
def setoidUniverse_transport_yields_choice
    (transport : ∀ A B : Setoid0, Setoid0Setoid.Eqv A B → A.Car → B.Car) :
    ∀ X : Type, Nonempty X → X := by
  intro X inhabitedX
  let B : Setoid0 := ⟨X, fun _ _ => True, fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  let A := discreteSetoid Unit
  have equiv : Setoid0Setoid.Eqv A B := by
    obtain ⟨x⟩ := inhabitedX
    exact ⟨⟨fun _ => x, fun _ => (), fun _ => trivial, fun _ => rfl,
      fun _ => rfl, fun _ => trivial⟩⟩
  exact transport A B equiv ()

/-- Even decoding up to setoid isomorphism suffices for the same reduction. -/
def decodingFamily_yields_choice (D : SemFamily.{1,0} Setoid0Setoid)
    (decode : ∀ A, SemIso (D.fiber A) A) : ∀ X : Type, Nonempty X → X :=
  setoidUniverse_transport_yields_choice fun A B h a =>
    (decode B).f (D.transport h ((decode A).g a))

private def boolFlip : SemIso (discreteSetoid Bool) (discreteSetoid Bool) :=
  ⟨Bool.not, Bool.not, congrArg Bool.not, congrArg Bool.not,
    fun x => by cases x <;> rfl, fun x => by cases x <;> rfl⟩

/-- A proof-irrelevant witness of isomorphism cannot act on elements by its
underlying isomorphism. Identity and negation give the same witness at Bool. -/
theorem no_iso_induced_transport
    (move : ∀ A B : Setoid0, Setoid0Setoid.Eqv A B → A.Car → B.Car)
    (acts : ∀ (A B : Setoid0) (i : SemIso A B) (a : A.Car),
      B.Eqv (move A B ⟨i⟩ a) (i.f a)) : False := by
  let B := discreteSetoid Bool
  have idAction : move B B ⟨SemIso.ident B⟩ true = true := acts B B (.ident B) true
  have flipAction : move B B ⟨boolFlip⟩ true = false := acts B B boolFlip true
  exact Bool.noConfusion (idAction.symm.trans flipAction)

namespace SpecChecker

deriving instance DecidableEq for RoleSlot, Stratum, TaintEffect, Term

structure Inferred (env : Env) (ctx : Ctx) (e : Term) where
  ty : Term
  eff : TaintEffect
  typed : HasType env ctx e ty eff

/-- Ascribe a type by structural equality or by the exact level algebra when
both types are sorts. In the latter case the expected sort fixes the universe
of the conversion witness. -/
def ascribe {env ctx e} (r : Inferred env ctx e) (expected : Term) :
    Option (PLift (HasType env ctx e expected r.eff)) :=
  if h : r.ty = expected then some ⟨h ▸ r.typed⟩ else
    match r, expected with
    | ⟨.sort l, eff, ht⟩, .sort k =>
      if eq : levelEq k l then
        if bound : TaintEffect.cleanS1.leTaint eff then
          some ⟨.conv ht (.symm (.sortEq eq)) .sort bound bound⟩
        else none
      else none
    | _, _ => none

private def checkWF (e : TaintEffect) : Option (PLift (EffectWF e)) :=
  if h : e.forbidReadingU && e.validate 0 then some ⟨and_true.mp h⟩ else none

private def certifyOption {α : Type} (o : Option α) : Option {a // o = some a} :=
  match o with
  | none => none
  | some a => some ⟨a, rfl⟩

/-- Syntax-directed inference. Conversion search is incomplete. Every returned
type and effect is certified by the corresponding declarative rule. -/
def infer (fuel : Nat) (env : Env) (ctx : Ctx) (e : Term) : Option (Inferred env ctx e) :=
  match fuel with
  | 0 => none
  | n + 1 => match e with
    | .sort _ => some ⟨_, _, .sort⟩
    | .var i => do
      let ⟨entry, h⟩ ← certifyOption (Ctx.lookup ctx i)
      let wf ← checkWF entry.eff
      return ⟨_, _, .var h wf.down.1 wf.down.2⟩
    | .const cid ls es => do
      let ⟨d, hd⟩ ← certifyOption (env.lookup cid)
      if hv : d.declaredEff.validate d.effParams then
        if hl : ls.length = d.levelParams then
          if he : es.length = d.effParams then
            if hls : ls.all (Level.inScope 0) then
              if hes : es.all (fun a => a.forbidReadingU && a.validate 0) then
                let ⟨ty, ht⟩ ← certifyOption (d.ty.instLevelsAndEffs ls es)
                let ⟨base, hb⟩ ← certifyOption (d.declaredEff.substEffVars es)
                let ⟨total, hj⟩ ← certifyOption (joinEffects (base :: es))
                return ⟨ty, total, .const hd hv hl he (all_true.mp hls)
                  (fun a ha => and_true.mp (all_true.mp hes a ha)) ht hb hj⟩
              else none
            else none
          else none
        else none
      else none
    | .pi _ de le a b => do
      let ⟨.sort _, ea, ha⟩ ← infer n env ctx a | none
      let ⟨.sort _, eb, hb⟩ ← infer n env (⟨a, de, none⟩ :: ctx) b | none
      let wd ← checkWF de
      let wl ← checkWF le
      let ⟨eff, hj⟩ ← certifyOption (joinEffects [ea, eb, de, le])
      return ⟨_, eff, .pi ha hb wd.down wl.down hj⟩
    | .lam _ de ce a b => do
      let ⟨.sort _, ea, ha⟩ ← infer n env ctx a | none
      let body ← infer n env (⟨a, de, none⟩ :: ctx) b
      let wd ← checkWF de
      let wc ← checkWF ce
      let ⟨cap, hc⟩ ← certifyOption (outerCaptureEff ctx b)
      if hcap : cap.leTaint ce then
        if he : body.eff.leTaint ce then
          let ⟨eff, hj⟩ ← certifyOption (joinEffects [ea, de, ce])
          return ⟨_, eff, .lam ha body.typed wd.down wc.down hc hcap he hj⟩
        else none
      else none
    | .app f a => do
      let ⟨.pi _ de le dom _, ef, hf⟩ ← infer n env ctx f | none
      let arg ← infer n env ctx a
      let typedArg ← ascribe arg dom
      if he : arg.eff.leTaint de then
        let ⟨eff, hj⟩ ← certifyOption (joinEffects [ef, arg.eff, le])
        return ⟨_, eff, .app hf typedArg.down he hj⟩
      else none
    | .letIn a v b => do
      let ⟨.sort _, ea, ha⟩ ← infer n env ctx a | none
      let val ← infer n env ctx v
      let typedVal ← ascribe val a
      let ⟨pre, hp⟩ ← certifyOption (ea.join val.eff)
      let body ← infer n env (⟨a, pre, some v⟩ :: ctx) b
      let ⟨eff, hj⟩ ← certifyOption (pre.join body.eff)
      return ⟨_, eff, .letIn ha typedVal.down hp body.typed hj⟩

end SpecChecker

def checkClosedTerm (fuel : Nat) (env : Env) (e expectedTy : Term)
    (expectedEff : TaintEffect) : Bool :=
  (scanTerm env [] 0 0 e).isSome && (scanTerm env [] 0 0 expectedTy).isSome &&
    expectedEff.forbidReadingU && expectedEff.validate 0 &&
    match SpecChecker.infer fuel env [] e with
    | none => false
    | some r => (SpecChecker.ascribe r expectedTy).isSome && r.eff.leTaint expectedEff

theorem checkClosedTerm_sound {fuel env e expectedTy expectedEff}
    (accepted : checkClosedTerm fuel env e expectedTy expectedEff = true) :
    ∃ eff, HasType env [] e expectedTy eff ∧ eff.leTaint expectedEff = true := by
  unfold checkClosedTerm at accepted
  have inferred := (and_true.mp accepted).2
  cases h : SpecChecker.infer fuel env [] e with
  | none => rw [h] at inferred; cases inferred
  | some r =>
    rw [h] at inferred
    have parts := and_true.mp inferred
    exact ⟨r.eff, ((SpecChecker.ascribe r expectedTy).get parts.1).down, parts.2⟩

namespace VerifiedEnv

def initial : Env := ⟨[], {}⟩
def withEmpty : Env := StandardInductives.emptySpec.extend initial

private theorem nil_of_length_zero {α : Type} {xs : List α} (h : xs.length = 0) :
    xs = [] := by cases xs <;> first | rfl | cases h

private theorem singleton_of_length_one {α : Type} {xs : List α} (h : xs.length = 1) :
    ∃ a, xs = [a] := by
  cases xs with
  | nil => cases h
  | cons a as =>
    have eq := nil_of_length_zero (Nat.succ.inj h)
    cases eq
    exact ⟨a, rfl⟩

private theorem inferredType {n env ctx e}
    (accepted : (SpecChecker.infer n env ctx e).isSome = true) :
    HasType env ctx e ((SpecChecker.infer n env ctx e).get accepted).ty
      ((SpecChecker.infer n env ctx e).get accepted).eff :=
  ((SpecChecker.infer n env ctx e).get accepted).typed

theorem emptyFormation : InductiveWF initial StandardInductives.emptySpec := by
  constructor
  · rfl
  · rfl
  · exact ⟨rfl, rfl, trivial⟩
  · exact ⟨rfl, rfl, _, rfl, rfl⟩
  · refine ⟨.succ .zero, ?_⟩
    intro ls es hl he _ _
    cases nil_of_length_zero hl
    cases nil_of_length_zero he
    exact ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, .sort, rfl⟩
  · trivial
  · exact ⟨rfl, rfl, _, rfl, rfl⟩
  · refine ⟨.imax (.imax .zero (.succ (.param 0))) (.imax .zero (.param 0)), ?_⟩
    intro ls es hl he _ _
    obtain ⟨u, rfl⟩ := singleton_of_length_one hl
    cases nil_of_length_zero he
    refine ⟨_, _, _, _, .cleanS1, rfl, rfl, rfl, rfl, ?_, rfl⟩
    exact inferredType (n := 8) rfl

theorem withEmpty_wf : EnvWF withEmpty := .inductive (.empty {}) emptyFormation

def propId : Term := .lamClean .prop (.lamClean (.var 0) (.var 0))
def propIdTy : Term := .piClean .prop (.piClean (.var 0) (.var 1))

theorem propId_checked : checkClosedTerm 4 withEmpty propId propIdTy .cleanS1 = true := rfl

theorem propId_typed : HasType withEmpty [] propId propIdTy .cleanS1 :=
  inferredType (n := 4) rfl

/-- Give the canonical schemas disjoint blocks of constant IDs. All de Bruijn
indices and universe/effect parameters stay local to their original schema. -/
private def rebaseTerm (k : Nat) : Term → Term
  | .const i ls es => .const (k + i) ls es
  | .sort u => .sort u
  | .var i => .var i
  | .pi r d l a b => .pi r d l (rebaseTerm k a) (rebaseTerm k b)
  | .lam r d l a b => .lam r d l (rebaseTerm k a) (rebaseTerm k b)
  | .app f a => .app (rebaseTerm k f) (rebaseTerm k a)
  | .letIn a v b => .letIn (rebaseTerm k a) (rebaseTerm k v) (rebaseTerm k b)

private def rebase (k : Nat) (s : InductiveSpec) : InductiveSpec :=
  let binder := fun (b : BinderInfo) => { b with dom := rebaseTerm k b.dom }
  let recursive := fun (r : RecFieldInfo) =>
    { r with binders := r.binders.map binder, targetIndices := r.targetIndices.map (rebaseTerm k) }
  let ctor := fun (c : ConstId × CtorInfo) => (k + c.1,
    { c.2 with
      indId := k + c.2.indId
      fields := c.2.fields.map binder
      recFields := c.2.recFields.map recursive
      retIndices := c.2.retIndices.map (rebaseTerm k) })
  { s with
    id := k + s.id
    recId := k + s.recId
    params := s.params.map binder
    indices := s.indices.map binder
    ctors := s.ctors.map ctor }

def unitBlock := rebase 2 StandardInductives.unitSpec
def withUnit := unitBlock.extend withEmpty
def boolBlock := rebase 5 StandardInductives.boolSpec
def withBool := boolBlock.extend withUnit
def natBlock := rebase 9 StandardInductives.natSpec
def withNat := natBlock.extend withBool
def orBlock := rebase 13 StandardInductives.orSpec
def withOr := orBlock.extend withNat
def eqBlock := rebase 17 StandardInductives.eqSpec
def withEq := eqBlock.extend withOr
def accBlock := rebase 20 StandardInductives.accSpec
def standard := accBlock.extend withEq

/-- Extract the syntactic universe expression inferred for a declaration type.
The formation proofs below check every closed instance against that expression. -/
private def inferredLevel (env : Env) (ty : Term) : Level :=
  match SpecChecker.infer 32 env [] ty with
  | some ⟨.sort l, _, _⟩ => l
  | _ => .zero

private theorem monoSchema {env ctx t T}
    (hc : Term.mapOption (instantiateEntry [] []) ctx = some ctx)
    (ht : t.instLevelsAndEffs [] [] = some t) (hT : T.instLevelsAndEffs [] [] = some T)
    (typed : HasType env ctx t T .cleanS1) :
    SchemaTyped env ctx 0 0 t T .cleanS1 := by
  intro ls es hl he _ _
  cases nil_of_length_zero hl
  cases nil_of_length_zero he
  exact ⟨_, _, _, _, _, hc, ht, hT, rfl, typed, rfl⟩

private theorem iotaHead {env t v} (h : IotaStep env t v) :
    ∃ id ls es, t.unfoldApps.1 = Term.const id ls es := by
  cases h
  rw [Term.unfoldApps_mkApps]
  exact ⟨_, _, _, rfl⟩

private theorem normalVar {env ctx i e}
    (lookup : Ctx.lookup ctx i = some e) (noVal : e.val = none) :
    Normal env ctx (.var i) := by
  constructor
  intro _ step
  cases step with
  | localDelta found val =>
    cases Option.some.inj (lookup.symm.trans found)
    rw [noVal] at val
    cases val
  | iota h =>
    obtain ⟨_, _, _, eq⟩ := iotaHead h
    cases eq

private theorem allAbsentNil (id : ConstId) : ∀ t, t ∈ ([] : List Term) →
    t.mentionsConst id = false := fun _ h => nomatch h

private theorem cleanScan {env ctx n t} (h : scanTerm env ctx n 0 t = some .cleanS1) :
    ScanBound env ctx n 0 t .cleanS1 := ⟨_, h, rfl⟩

private theorem oneRecSchema {env t u}
    (h : ∀ l, l.inScope 0 = true →
      ∃ t', t.instLevelsAndEffs [l] [] = some t' ∧
        HasType env [] t' (.sort (u.subst [l])) .cleanS1)
    (scope : u.inScope 1 = true) :
    SchemaTyped env [] 1 0 t (.sort u) .cleanS1 := by
  intro ls es hl he hls _
  obtain ⟨l, rfl⟩ := singleton_of_length_one hl
  cases nil_of_length_zero he
  obtain ⟨t', ht, ty⟩ := h l (hls l (.head _))
  refine ⟨[], t', _, _, .cleanS1, rfl, ht, ?_, rfl, ty, rfl⟩
  change (if u.inScope 1 then some _ else none) = _
  rw [scope]
  rfl

local macro "monoTyped" : tactic =>
  `(tactic| exact monoSchema rfl rfl rfl (inferredType (n := 32) rfl))

local macro "emptyFields" : tactic =>
  `(tactic| exact ⟨rfl, rfl, rfl, rfl, allAbsentNil _, .nil,
    by monoTyped, rfl, rfl, cleanScan rfl⟩)

local macro "monoFormation" : tactic =>
  `(tactic| (
    constructor
    case single => rfl
    case resultScope => rfl
    case fresh => repeat first | exact True.intro | exact rfl | constructor
    case indScanned => exact ⟨rfl, rfl, cleanScan rfl⟩
    case indTyped => exact ⟨_, monoSchema rfl rfl rfl (inferredType (n := 32) rfl)⟩
    case recScanned => exact ⟨rfl, rfl, cleanScan rfl⟩))

local macro "polyRecTyped" spec:ident env:ident : tactic =>
  `(tactic| (
    refine ⟨inferredLevel (($spec).ctorEnv $env) ($spec).recDecl.ty, oneRecSchema ?_ rfl⟩
    intro l _
    exact ⟨_, rfl, inferredType (n := 32) rfl⟩))

theorem unitFormation : InductiveWF withEmpty unitBlock := by
  monoFormation
  · exact ⟨by emptyFields, trivial⟩
  · polyRecTyped unitBlock withEmpty

theorem boolFormation : InductiveWF withUnit boolBlock := by
  monoFormation
  · exact ⟨by emptyFields, by emptyFields, trivial⟩
  · polyRecTyped boolBlock withUnit

set_option maxHeartbeats 1600000 in
theorem natFormation : InductiveWF withBool natBlock := by
  monoFormation
  · refine ⟨by emptyFields, ?_, trivial⟩
    refine ⟨rfl, rfl, rfl, rfl, allAbsentNil _, ?_, by monoTyped, rfl, rfl, cleanScan rfl⟩
    apply CtorFieldsWF.recursive (lvl := .succ .zero)
    · monoTyped
    · exact cleanScan rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact fun _ => rfl
    · exact .target (allAbsentNil _)
    · exact .nil
  · polyRecTyped natBlock withBool

local macro "orCtor" : tactic =>
  `(tactic| (
    refine ⟨rfl, rfl, rfl, rfl, allAbsentNil _, ?_, by monoTyped, rfl, rfl, cleanScan rfl⟩
    refine CtorFieldsWF.ordinary (lvl := .zero) ?_ (cleanScan rfl) rfl rfl rfl rfl
      (fun _ => rfl) ?_ .nil
    · monoTyped
    · exact ⟨_, .refl, normalVar rfl rfl, rfl⟩))

set_option maxHeartbeats 1000000 in
theorem orFormation : InductiveWF withNat orBlock := by
  monoFormation
  · exact ⟨by orCtor, by orCtor, trivial⟩
  · exact ⟨_, monoSchema rfl rfl rfl (inferredType (n := 32) rfl)⟩

theorem withOr_wf : EnvWF withOr :=
  .inductive (.inductive (.inductive (.inductive withEmpty_wf unitFormation)
    boolFormation) natFormation) orFormation

/-- Synthesize a candidate while leaving guards as proof obligations. This
lets formation certificates quantify over a symbolic, closed universe argument.
Only the HasType constructors below establish that a candidate is valid. -/
private def sortOf : Term → Level
  | .sort l => l
  | _ => .zero

private def candidate (env : Env) (ctx : Ctx) : Term → Term
  | .sort l => .sort (.succ l)
  | .var i => match Ctx.lookup ctx i with
    | some e => e.ty.shift (i + 1) 0
    | none => .prop
  | .const i ls es => match env.lookup i with
    | some d => (d.ty.instLevelsAndEffs ls es).getD .prop
    | none => .prop
  | .pi _ de _ a b => .sort (.imax (sortOf (candidate env ctx a))
      (sortOf (candidate env (⟨a, de, none⟩ :: ctx) b)))
  | .lam r de ce a b => .pi r de ce a (candidate env (⟨a, de, none⟩ :: ctx) b)
  | .app f a => match candidate env ctx f with
    | .pi _ _ _ _ b => b.substTop a
    | _ => .prop
  | .letIn a v b => (candidate env (⟨a, .cleanS1, some v⟩ :: ctx) b).substTop v

private def asPi : Term → RoleSlot × Term × Term
  | .pi r _ _ a b => (r, a, b)
  | _ => (.any, .prop, .prop)

private theorem certifyApp {env ctx f a}
    (hf : HasType env ctx f (.pi (asPi (candidate env ctx f)).1 .cleanS1 .cleanS1
      (asPi (candidate env ctx f)).2.1 (asPi (candidate env ctx f)).2.2) .cleanS1)
    (ha : HasType env ctx a (asPi (candidate env ctx f)).2.1 .cleanS1) :
    HasType env ctx (.app f a) ((asPi (candidate env ctx f)).2.2.substTop a) .cleanS1 :=
  .app hf ha rfl rfl

private theorem certifyPi {env ctx r a b}
    (ha : HasType env ctx a (.sort (sortOf (candidate env ctx a))) .cleanS1)
    (hb : HasType env (⟨a, .cleanS1, none⟩ :: ctx) b
      (.sort (sortOf (candidate env (⟨a, .cleanS1, none⟩ :: ctx) b))) .cleanS1) :
    HasType env ctx (.pi r .cleanS1 .cleanS1 a b)
      (.sort (.imax (sortOf (candidate env ctx a))
        (sortOf (candidate env (⟨a, .cleanS1, none⟩ :: ctx) b)))) .cleanS1 :=
  .pi ha hb ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ rfl

private theorem scopeNil : ∀ l, l ∈ ([] : List Level) → l.inScope 0 = true := fun _ h => nomatch h

private theorem scopeOne {l : Level} (h : l.inScope 0 = true) :
    ∀ k, k ∈ [l] → k.inScope 0 = true := by
  intro _ m
  cases m with
  | head => exact h
  | tail _ hm => cases hm

private def lookupLocal (ctx : Ctx) (i : Nat) :=
  (Ctx.lookup ctx i).getD ⟨.prop, .cleanS1, none⟩

private theorem certifyVar {env ctx i}
    (found : Ctx.lookup ctx i = some (lookupLocal ctx i))
    (wf : EffectWF (lookupLocal ctx i).eff) :
    HasType env ctx (.var i) ((lookupLocal ctx i).ty.shift (i + 1) 0) (lookupLocal ctx i).eff :=
  .var found wf.1 wf.2

private def lookupDecl (env : Env) (i : Nat) :=
  (env.lookup i).getD ⟨0, 0, 0, .cleanS1, .prop, .thm .prop⟩

private theorem certifyConst {env ctx i ls}
    (found : env.lookup i = some (lookupDecl env i))
    (valid : (lookupDecl env i).declaredEff.validate (lookupDecl env i).effParams = true)
    (nl : ls.length = (lookupDecl env i).levelParams) (ne : 0 = (lookupDecl env i).effParams)
    (sc : ∀ l, l ∈ ls → l.inScope 0 = true)
    (inst : (lookupDecl env i).ty.instLevelsAndEffs ls [] =
      some (((lookupDecl env i).ty.instLevelsAndEffs ls []).getD .prop))
    (ef : (lookupDecl env i).declaredEff.substEffVars [] = some .cleanS1) :
    HasType env ctx (.const i ls []) (((lookupDecl env i).ty.instLevelsAndEffs ls []).getD .prop)
      .cleanS1 :=
  .const found valid nl ne sc (fun _ h => nomatch h) inst ef rfl

local macro "certifySyntax" : tactic =>
  `(tactic| repeat first
    | exact HasType.sort
    | exact certifyVar rfl ⟨rfl, rfl⟩
    | exact certifyConst rfl rfl rfl rfl scopeNil rfl rfl
    | exact certifyConst rfl rfl rfl rfl (scopeOne (by assumption)) rfl rfl
    | apply certifyPi
    | apply certifyApp)

private theorem schemaOne {env ctx t T}
    (h : ∀ l : Level, l.inScope 0 = true →
      ∃ ctx' t' T', Term.mapOption (instantiateEntry [l] []) ctx = some ctx' ∧
        t.instLevelsAndEffs [l] [] = some t' ∧ T.instLevelsAndEffs [l] [] = some T' ∧
        HasType env ctx' t' T' .cleanS1) :
    SchemaTyped env ctx 1 0 t T .cleanS1 := by
  intro ls es hl he hls _
  obtain ⟨l, rfl⟩ := singleton_of_length_one hl
  cases nil_of_length_zero he
  obtain ⟨ctx', t', T', hc, ht, hT, typed⟩ := h l (hls l (.head _))
  exact ⟨_, _, _, _, _, hc, ht, hT, rfl, typed, rfl⟩

private theorem schemaTwo {env t u}
    (h : ∀ l v : Level, l.inScope 0 = true → v.inScope 0 = true →
      ∃ t' T', t.instLevelsAndEffs [l,v] [] = some t' ∧
        (Term.sort u).instLevelsAndEffs [l,v] [] = some T' ∧ HasType env [] t' T' .cleanS1) :
    SchemaTyped env [] 2 0 t (.sort u) .cleanS1 := by
  intro ls es hl he hls _
  cases nil_of_length_zero he
  cases ls with
  | nil => cases hl
  | cons l ls =>
    obtain ⟨v, rfl⟩ := singleton_of_length_one (Nat.succ.inj hl)
    obtain ⟨t', T', ht, hT, typed⟩ := h l v (hls l (.head _)) (hls v (.tail _ (.head _)))
    exact ⟨[], _, _, _, _, rfl, ht, hT, rfl, typed, rfl⟩

local macro "polyTyped" : tactic =>
  `(tactic| (
    apply schemaOne
    intro l hl
    refine ⟨_, _, _, rfl, rfl, rfl, ?_⟩
    certifySyntax))

local macro "indexedFormation" spec:ident env:ident : tactic =>
  `(tactic| (
    constructor
    case single => rfl
    case resultScope => rfl
    case fresh => repeat first | exact True.intro | exact rfl | constructor
    case indScanned => exact ⟨rfl, rfl, cleanScan rfl⟩
    case indTyped =>
      refine ⟨sortOf (candidate $env [] ($spec).indDecl.ty), ?_⟩
      polyTyped
    case recScanned => exact ⟨rfl, rfl, cleanScan rfl⟩))

local macro "indexedRec" spec:ident env:ident : tactic =>
  `(tactic| (
    refine ⟨sortOf (candidate (($spec).ctorEnv $env) [] ($spec).recDecl.ty), schemaTwo ?_⟩
    intro l v hl hv
    refine ⟨_, _, rfl, rfl, ?_⟩
    certifySyntax))

private theorem absentVar {env ctx i e id}
    (lookup : Ctx.lookup ctx i = some e) (hv : e.val = none) :
    NormalAbsent env ctx id (.var i) := ⟨_, .refl, normalVar lookup hv, rfl⟩

private theorem noMentionCons {id : ConstId} {t : Term} {ts : List Term} (h : t.mentionsConst id = false)
    (hs : ∀ x, x ∈ ts → x.mentionsConst id = false) :
    ∀ x, x ∈ t :: ts → x.mentionsConst id = false := by
  intro _ m
  cases m with
  | head => exact h
  | tail _ mem => exact hs _ mem

set_option maxHeartbeats 2400000 in
theorem eqFormation : InductiveWF withOr eqBlock := by
  indexedFormation eqBlock withOr
  · refine ⟨?_, trivial⟩
    refine ⟨rfl, rfl, rfl, rfl, noMentionCons rfl (noMentionCons rfl (allAbsentNil _)),
      ?_, by polyTyped, rfl, rfl, cleanScan rfl⟩
    refine CtorFieldsWF.ordinary (lvl := .param 0) ?_ (cleanScan rfl) rfl rfl rfl rfl
      (fun h => nomatch h) (absentVar rfl rfl) .nil
    polyTyped
  · indexedRec eqBlock withOr

private theorem normalAppVar {env ctx i args a} (h : Normal env ctx ((Term.var i).mkApps args))
    (ha : Normal env ctx a) : Normal env ctx (.app ((Term.var i).mkApps args) a) := by
  have head := congrArg Prod.fst (Term.unfoldApps_mkApps (.var i) args)
  change ((Term.var i).mkApps args).unfoldApps.1 = Term.var i at head
  generalize eq : (Term.var i).mkApps args = f at *
  constructor
  intro t step
  cases step with
  | beta => cases head
  | appFn s => obtain ⟨hn⟩ := h; exact hn _ s
  | appArg s => obtain ⟨hn⟩ := ha; exact hn _ s
  | iota s =>
    obtain ⟨_, _, _, hc⟩ := iotaHead s
    exact Term.noConfusion (head.symm.trans hc)

set_option maxHeartbeats 4000000 in
theorem accFormation : InductiveWF withEq accBlock := by
  indexedFormation accBlock withEq
  · refine ⟨?_, trivial⟩
    refine ⟨rfl, rfl, rfl, rfl, noMentionCons rfl (allAbsentNil _),
      ?_, by polyTyped, rfl, rfl, cleanScan rfl⟩
    refine CtorFieldsWF.ordinary (lvl := .param 0) ?_ (cleanScan rfl) rfl rfl rfl rfl
      (fun h => nomatch h) (absentVar rfl rfl) ?_
    · polyTyped
    · refine CtorFieldsWF.recursive
        (lvl := .imax (.param 0) (.imax .zero .zero)) ?_ (cleanScan rfl) rfl rfl rfl rfl
        (fun h => nomatch h) ?_ .nil
      · polyTyped
      · apply RecursivePositive.pi (absentVar rfl rfl)
        apply RecursivePositive.pi
        · refine ⟨_, .refl, ?_, rfl⟩
          exact normalAppVar (i := 2) (args := [.var 0])
            (normalAppVar (i := 2) (args := []) (normalVar rfl rfl) (normalVar rfl rfl))
            (normalVar rfl rfl)
        · exact .target (noMentionCons rfl (allAbsentNil _))
  · indexedRec accBlock withEq

theorem standard_wf : EnvWF standard :=
  .inductive (.inductive withOr_wf eqFormation) accFormation

def natZero := Term.constSimple 10
def natSucc := Term.constSimple 11
def equalityAtNat := (Term.const 17 [.succ .zero] []).mkApps [.constSimple 9, natZero, natZero]
def reflAtNat := (Term.const 18 [.succ .zero] []).mkApps [.constSimple 9, natZero]

theorem reflAtNat_typed : HasType standard [] reflAtNat equalityAtNat .cleanS1 :=
  inferredType (n := 7) rfl

theorem natRec_typed : HasType standard [] (.const 12 [.succ .zero] [])
    ((natBlock.recDecl.ty.instLevelsAndEffs [.succ .zero] []).getD .prop) .cleanS1 :=
  inferredType (n := 1) rfl

theorem accRec_typed : HasType standard [] (.const 22 [.succ .zero, .succ .zero] [])
    ((accBlock.recDecl.ty.instLevelsAndEffs [.succ .zero, .succ .zero] []).getD .prop) .cleanS1 :=
  inferredType (n := 1) rfl

def idDecl : Decl := ⟨24, 0, 0, .cleanS1, propIdTy, .def_ propId true⟩
def withId := standard.addDecl idDecl
def reflDecl : Decl := ⟨25, 0, 0, .cleanS1, equalityAtNat, .thm reflAtNat⟩

theorem withId_wf : EnvWF withId := by
  apply EnvWF.def_ (val := propId) (transparent := true) standard_wf rfl rfl
  · exact ⟨rfl, rfl, cleanScan rfl⟩
  · exact cleanScan rfl
  · exact ⟨_, monoSchema rfl rfl rfl (inferredType (n := 5) rfl)⟩
  · monoTyped

theorem withTheorem_wf : EnvWF (withId.addDecl reflDecl) := by
  apply EnvWF.thm (proof := reflAtNat) withId_wf rfl rfl
  · exact ⟨rfl, rfl, cleanScan rfl⟩
  · exact cleanScan rfl
  · monoTyped
  · monoTyped

theorem id_delta : DefEq withId [] (.constSimple 24) propId propIdTy .cleanS1 :=
  .delta (decl := idDecl) rfl rfl rfl (inferredType (n := 1) rfl)
    (inferredType (n := 4) rfl) ⟨⟨rfl, rfl⟩, all_true.mp rfl⟩

theorem propIdTy_checked_as_prop :
    checkClosedTerm 4 standard propIdTy .prop .cleanS1 = true := rfl

/-- A closed derivation at the fixed type Type 0 can visit any universe
even in the empty environment. A finite semantic tower needs a bound on
derivations, including their intermediate types. -/
theorem highUniverseLet (u : Level) :
    HasType initial [] (.letIn (.sort (.succ u)) (.sort u) .prop) .type0 .cleanS1 :=
  .letIn .sort .sort rfl .sort rfl

namespace UniverseTransport

abbrev one := Level.succ .zero
abbrev two := Level.succ one
abbrev eqAt (a b : Term) := (Term.const 17 [two] []).mkApps [.type0, a, b]
abbrev recursor := Term.app (.const 19 [two, one] []) .type0
abbrev arrow := Term.piClean (.var 2) (.var 2)
abbrev proofLam := Term.lam .domain .cleanS1 .cleanS1 (eqAt (.var 1) (.var 0)) arrow
def motive := Term.lamClean .type0 (.lamClean .type0 proofLam)
abbrev motiveTy := Term.piClean .type0 (.piClean .type0
  (.pi .domain .cleanS1 .cleanS1 (eqAt (.var 1) (.var 0)) .type0))
abbrev baseCtx : Ctx := [⟨.type0, .cleanS1, none⟩]
abbrev a := Term.var 0
abbrev reflA := (Term.const 18 [two] []).mkApps [.type0, a]
abbrev atRefl := motive.mkApps [a, a, reflA]
abbrev idAtA := Term.lamClean a (.var 0)
abbrev minor := Term.lamClean .type0 idAtA

local macro "certifyAt" ctx:term "," e:term : term =>
  `(((SpecChecker.infer 16 standard $ctx $e).get (by rfl)).typed)

local macro "ascribeAt" ctx:term "," e:term "," ty:term : term =>
  `(((SpecChecker.ascribe ((SpecChecker.infer 16 standard $ctx $e).get (by rfl)) $ty).get
    (by rfl)).down)

local macro "cleanBounds" : term => `(⟨⟨rfl,rfl⟩, DaoliUCIC.all_true.mp rfl⟩)

private theorem motiveTyped : HasType standard [] motive motiveTy .cleanS1 := by
  let c : Ctx := ⟨.type0, .cleanS1, none⟩ :: baseCtx
  let d : Ctx := ⟨eqAt (.var 1) (.var 0), .cleanS1, none⟩ :: c
  have inner : HasType standard c proofLam
      (.pi .domain .cleanS1 .cleanS1 (eqAt (.var 1) (.var 0)) .type0) .cleanS1 :=
    .lam (certifyAt c, (eqAt (.var 1) (.var 0))) (ascribeAt d, arrow, Term.type0)
      ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ rfl rfl rfl rfl
  exact .lam .sort (.lam .sort inner ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ rfl rfl rfl rfl)
    ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ rfl rfl rfl rfl

private theorem atRefl_beta :
    DefEq standard baseCtx atRefl (.piClean a (.var 1)) .type0 .cleanS1 := by
  let first := (Term.lamClean .type0 proofLam).substTop a
  let second := (proofLam.bind (Term.upSub (Term.replace 0 a))).substTop a
  have h₁ := DefEq.beta (eff := .cleanS1) (certifyAt baseCtx, (.app motive a))
    (certifyAt baseCtx, first) cleanBounds
  have c₂ := DefEq.appCong (eff := .cleanS1) h₁ (.refl (certifyAt baseCtx, a))
    (certifyAt baseCtx, (motive.mkApps [a,a]))
    (certifyAt baseCtx, (.app first a)) cleanBounds
  have h₂ := DefEq.beta (eff := .cleanS1) (certifyAt baseCtx, (.app first a))
    (certifyAt baseCtx, second) cleanBounds
  have c₃ := DefEq.appCong (eff := .cleanS1) (.trans c₂ h₂ (eff := .cleanS1) rfl)
    (.refl (certifyAt baseCtx, reflA)) (ascribeAt baseCtx, atRefl, Term.type0)
    (ascribeAt baseCtx, (.app second reflA), Term.type0) cleanBounds
  exact .trans c₃ (.beta (eff := .cleanS1) (ascribeAt baseCtx, (.app second reflA), Term.type0)
    (ascribeAt baseCtx, (.piClean a (.var 1)), Term.type0) cleanBounds) (by rfl)

/-- Eq.rec.{2,1} Type₀ (λ A B _, A → B) (λ A x, x).
This is the closed object term whose interpretation transports elements
along the proposed equivalence on the universe of small setoids. -/
def castTerm := recursor.mkApps [motive, minor]
def castTy := Term.piClean .type0 (.piClean .type0
  (.pi .elim .cleanS1 .cleanS1 (eqAt (.var 1) (.var 0))
    (motive.mkApps [.var 2, .var 1, .var 0])))

theorem castTerm_typed : HasType standard [] castTerm castTy .cleanS1 := by
  have minorTyped : HasType standard [] minor (.piClean .type0 atRefl) .cleanS1 :=
    .lam .sort (.conv (certifyAt baseCtx, idAtA) (.symm atRefl_beta)
      (ascribeAt baseCtx, atRefl, Term.type0) rfl rfl)
      ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ rfl rfl rfl rfl
  exact .app (.app (certifyAt [], recursor) motiveTyped rfl rfl) minorTyped rfl rfl

/-- Necessary consequence of soundness on the concrete standard environment
and the proposed meaning of this one function type. This version even allows
the semantic interpretation to assert only existence of a function. -/
theorem cast_soundness_requires_small_choice (SemHasType : Term → Term → Prop)
    (sound : ∀ e T eff, HasType standard [] e T eff → SemHasType e T)
    (decodeCast : SemHasType castTerm castTy →
      Nonempty (∀ A B : Setoid0, Setoid0Setoid.Eqv A B → A.Car → B.Car)) :
    Nonempty (∀ X : Type, Nonempty X → X) := by
  obtain ⟨transport⟩ := decodeCast (sound _ _ _ castTerm_typed)
  exact ⟨setoidUniverse_transport_yields_choice transport⟩

end UniverseTransport

end VerifiedEnv

end DaoliUCIC
