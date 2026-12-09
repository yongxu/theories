import Init

set_option autoImplicit false
set_option genInjectivity false

namespace TaintPreservation

inductive Stratum where
  | S1 | S2 | S3 | U
  deriving BEq

/-- Finite lists represent sets of offer IDs and effect-parameter IDs separately.
    Membership and subset ignore ordering and repetition. -/
structure TaintEffect where
  stratum : Stratum
  offers : List Nat
  effVars : List Nat

def cleanS1 : TaintEffect := ⟨.S1, [], []⟩

def rank : Stratum → Nat
  | .S1 => 1 | .S2 => 2 | .S3 => 3 | .U => 255

def le_taint (a b : TaintEffect) : Prop :=
  if a.stratum == .U then b.stratum = .U else
  if b.stratum == .U then False else
    rank a.stratum ≤ rank b.stratum ∧ (∀ v, v ∈ a.offers → v ∈ b.offers) ∧
      (∀ v, v ∈ a.effVars → v ∈ b.effVars)

private theorem le_self (a : TaintEffect) : le_taint a a := by
  cases a with
  | mk s os vs =>
    cases s <;> first | rfl | exact ⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩

private def unionIds (xs ys : List Nat) : List Nat :=
  ys.foldl (fun s v => if s.contains v then s else v :: s) xs

/-- U is an error sentinel during total effect analysis. The typing pass rejects
    each U annotation before any lowered result can be returned. -/
def join (a b : TaintEffect) : TaintEffect :=
  if a.stratum == .U || b.stratum == .U then ⟨.U, [], []⟩ else
    let offers := unionIds a.offers b.offers
    let s := if rank b.stratum ≤ rank a.stratum then a.stratum else b.stratum
    ⟨if s == .S1 && !offers.isEmpty then .S2 else s, offers, unionIds a.effVars b.effVars⟩

inductive Ty where
  | nat | proof | arrow (dom cod : Ty)

private def sameTy : Ty → Ty → Bool
  | .nat => fun t => match t with | .nat => true | .proof => false | .arrow _ _ => false
  | .proof => fun t => match t with | .nat => false | .proof => true | .arrow _ _ => false
  | .arrow d c => fun t => match t with
    | .nat => false | .proof => false
    | .arrow d' c' => sameTy d d' && sameTy c c'
  termination_by structural a => a

instance : BEq Ty := ⟨sameTy⟩

structure Binder where
  ty : Ty
  typeEff : TaintEffect

abbrev Scope := List (Nat × Binder)

def lookup : Scope → Nat → Option Binder
  | [], _ => none
  | (n,b) :: more, x => if n == x then some b else lookup more x

private def varEff (Γ : Scope) (x : Nat) : TaintEffect :=
  match lookup Γ x with
  | some b => b.typeEff
  | none => cleanS1

private def admitted (e : TaintEffect) : Bool :=
  !(e.stratum == .U) && (!(e.stratum == .S1) || e.offers.isEmpty)

private def captureEff (Γ : Scope) : List Nat → TaintEffect
  | [] => cleanS1
  | x :: xs => join (varEff Γ x) (captureEff Γ xs)

/-- The environment conversion pays the capture effect when making the closure.
    Its body addresses the capture slots using their original names and types. -/
private def slots (Γ : Scope) : List Nat → Scope
  | [] => []
  | x :: xs =>
    match lookup Γ x with
    | none => slots Γ xs
    | some b => (x, ⟨b.ty, cleanS1⟩) :: slots Γ xs

inductive Expr where
  | lit (n : Nat)
  | proof (effect : TaintEffect)
  | var (name : Nat)
  | letE (name : Nat) (binder : Binder) (value body : Expr)
  | lam (param : Nat) (binder : Binder) (captures : List Nat) (body : Expr)
  | app (dom : Ty) (fn arg : Expr)

private def localBinder (b : Binder) (v : TaintEffect) : Binder :=
  ⟨b.ty, join b.typeEff v⟩

/-- Structural analysis before erasure. Binder type effects are supplied by
    the normalized, type-annotated source language of this pass. -/
def expr_eff (Γ : Scope) : Expr → TaintEffect
  | .lit _ => cleanS1
  | .proof eff => eff
  | .var x => varEff Γ x
  | .letE x b v body =>
    let bound := localBinder b (expr_eff Γ v)
    join bound.typeEff (expr_eff ((x, bound) :: Γ) body)
  | .lam x b cap body =>
    join (captureEff Γ cap) (join b.typeEff (expr_eff ((x,b) :: slots Γ cap) body))
  | .app _ f a => join (expr_eff Γ f) (expr_eff Γ a)

private def checkedVar (Γ : Scope) (n : Nat) : Option Ty := do
  let b ← lookup Γ n
  if admitted b.typeEff then some b.ty else none

/-- Syntax-directed typing is independent of runtime code or lowering success. -/
def infer (Γ : Scope) : Expr → Option Ty
  | .lit _ => some .nat
  | .proof eff => if admitted eff then some .proof else none
  | .var x => checkedVar Γ x
  | .letE x b v body => do
    let t ← infer Γ v
    if admitted b.typeEff && t == b.ty then
      infer ((x, localBinder b (expr_eff Γ v)) :: Γ) body
    else none
  | .lam x b cap body => do
    if admitted b.typeEff && cap.all (fun y => (checkedVar Γ y).isSome) then
      let t ← infer ((x,b) :: slots Γ cap) body
      some (.arrow b.ty t)
    else none
  | .app dom f a => do
    let ft ← infer Γ f
    match ft with
    | .nat | .proof => none
    | .arrow param result =>
      let atype ← infer Γ a
      if param == dom && atype == dom then some result else none


def WellTypedLowerable (Γ : Scope) (e : Expr) : Prop := ∃ t, infer Γ e = some t

inductive Atom where
  | lit (n : Nat)
  | source (name : Nat)
  | erased

/-- Calls take only temporary registers. A temp binder introduces register 0
    and shifts preceding temporaries by one in its continuation. Source names
    occupy a separate lexical environment. Each ANF node records its effect. -/
inductive AnfExpr where
  | atom (a : Atom) (eff : TaintEffect)
  | bindTemp (value cont : AnfExpr) (eff : TaintEffect)
  | bindSource (name : Nat) (value cont : AnfExpr) (eff : TaintEffect)
  | call (callee : Nat) (arg : Option Nat) (eff : TaintEffect)
  | closure (param : Option Nat) (captures : List Nat) (body : AnfExpr) (eff : TaintEffect)

def anf_eff : AnfExpr → TaintEffect
  | .atom _ eff | .bindTemp _ _ eff | .bindSource _ _ _ eff
  | .call _ _ eff | .closure _ _ _ eff => eff

private def annotate (e : AnfExpr) (eff : TaintEffect) : AnfExpr :=
  match e with
  | .atom a _ => .atom a eff
  | .bindTemp v c _ => .bindTemp v c eff
  | .bindSource x v c _ => .bindSource x v c eff
  | .call f a _ => .call f a eff
  | .closure x cap body _ => .closure x cap body eff

private theorem eff_annotate (e : AnfExpr) (eff : TaintEffect) :
    anf_eff (annotate e eff) = eff := by cases e <;> rfl

inductive Lowering where
  | checked | dropCapture | dropDeadLet | dropPropArg
  deriving BEq

private def lowerLet (mode : Lowering) (x : Nat) (b : Binder)
    (v body : AnfExpr) : AnfExpr :=
  let bound := localBinder b (anf_eff v)
  let eff := join bound.typeEff (anf_eff body)
  if b.ty == .proof then
    annotate body (if mode == .dropDeadLet then join b.typeEff (anf_eff body) else eff)
  else .bindSource x v body eff

private def lowerApp (mode : Lowering) (dom : Ty) (f a : AnfExpr) : AnfExpr :=
  let eff := join (anf_eff f) (anf_eff a)
  if dom == .proof then
    let charged := if mode == .dropPropArg then anf_eff f else eff
    .bindTemp f (.call 0 none charged) charged
  else .bindTemp f (.bindTemp a (.call 1 (some 0) eff) eff) eff

private def lowerTree (mode : Lowering) (Γ : Scope) : Expr → AnfExpr
  | .lit n => .atom (.lit n) cleanS1
  | .proof eff => .atom .erased eff
  | .var x =>
    let a := if (checkedVar Γ x) == some .proof then .erased else Atom.source x
    .atom a (varEff Γ x)
  | .letE x b v body =>
    let v' := lowerTree mode Γ v
    let bound := localBinder b (anf_eff v')
    lowerLet mode x b v' (lowerTree mode ((x,bound) :: Γ) body)
  | .lam x b cap body =>
    let code := lowerTree mode ((x,b) :: slots Γ cap) body
    let eff := join b.typeEff (anf_eff code)
    let runtimeParam := if b.ty == .proof then none else some x
    let runtimeCap := cap.filter (fun y => (checkedVar Γ y) != some .proof)
    .closure runtimeParam runtimeCap code
      (if mode == .dropCapture then eff else join (captureEff Γ cap) eff)
  | .app dom f a => lowerApp mode dom (lowerTree mode Γ f) (lowerTree mode Γ a)

inductive Error where
  | illTyped

def lowerWith (mode : Lowering) (Γ : Scope) (e : Expr) : Except Error AnfExpr :=
  match infer Γ e with
  | none => .error .illTyped
  | some _ => .ok (lowerTree mode Γ e)

def lower_all := lowerWith .checked

private theorem eff_let (x : Nat) (b : Binder) (v c : AnfExpr) :
    anf_eff (lowerLet .checked x b v c) = join (localBinder b (anf_eff v)).typeEff (anf_eff c) := by
  unfold lowerLet
  split
  · exact eff_annotate _ _
  · rfl

private theorem eff_app (dom : Ty) (f a : AnfExpr) :
    anf_eff (lowerApp .checked dom f a) = join (anf_eff f) (anf_eff a) := by
  unfold lowerApp
  split <;> rfl

private theorem effects_agree (Γ : Scope) (e : Expr) :
    anf_eff (lowerTree .checked Γ e) = expr_eff Γ e := by
  induction e generalizing Γ with
  | lit | var | proof => rfl
  | letE x b v body iv ib =>
    change anf_eff (lowerLet _ _ _ _ _) = _
    rw [eff_let, ib, iv]
    rfl
  | lam x b cap body ih =>
    change join _ (join _ (anf_eff (lowerTree _ _ _))) = _
    rw [ih]
    rfl
  | app dom f a hf ha =>
    change anf_eff (lowerApp _ _ _ _) = _
    rw [eff_app, hf, ha]
    rfl

theorem taint_preserved_across_erasure_and_lowering (Γ : Scope) (e : Expr)
    (typed : WellTypedLowerable Γ e) :
    ∃ a, lower_all Γ e = .ok a ∧ le_taint (expr_eff Γ e) (anf_eff a) := by
  obtain ⟨t, ht⟩ := typed
  refine ⟨lowerTree .checked Γ e, ?_, ?_⟩
  · unfold lower_all lowerWith
    rw [ht]
  · rw [effects_agree]
    exact le_self _

theorem «污点降维不失» (Γ : Scope) (e : Expr) (typed : WellTypedLowerable Γ e) :
    ∃ a, lower_all Γ e = .ok a ∧ le_taint (expr_eff Γ e) (anf_eff a) :=
  taint_preserved_across_erasure_and_lowering Γ e typed

theorem clean_s1_preserved_across_lowering (Γ : Scope) (e : Expr) (a : AnfExpr)
    (typed : WellTypedLowerable Γ e) (clean : expr_eff Γ e = cleanS1)
    (h : lower_all Γ e = .ok a) : anf_eff a = cleanS1 := by
  obtain ⟨t, ht⟩ := typed
  unfold lower_all lowerWith at h
  rw [ht] at h
  cases h
  exact (effects_agree Γ e).trans clean

-- Offer 7 has the same role as the fixture's symbolic V.
def V : TaintEffect := ⟨.S2, [7], []⟩
def natParam : Binder := ⟨.nat, cleanS1⟩
def proofParam : Binder := ⟨.proof, cleanS1⟩
def captureScope : Scope := [(3, ⟨.nat, V⟩)]
def captureExpr := Expr.lam 0 natParam [3] (.var 3)
def deadExpr := Expr.letE 0 proofParam (.proof V) (.lit 0)
def argumentExpr := Expr.app .proof (.lam 0 proofParam [] (.lit 0)) (.proof V)

def DropsOffer (mode : Lowering) (Γ : Scope) (e : Expr) : Prop :=
  WellTypedLowerable Γ e ∧ expr_eff Γ e = V ∧ ∃ a,
    lowerWith mode Γ e = .ok a ∧ anf_eff a = cleanS1 ∧ ¬ le_taint (expr_eff Γ e) (anf_eff a)

private theorem missing_offer : ¬ le_taint V cleanS1 :=
  fun h => List.not_mem_nil (h.2.1 7 (.head []))

theorem refute_mutant_closure_capture_drop : DropsOffer .dropCapture captureScope captureExpr :=
  ⟨⟨.arrow .nat .nat, rfl⟩, rfl, _, rfl, rfl, missing_offer⟩

theorem refute_mutant_dead_let_drop : DropsOffer .dropDeadLet [] deadExpr :=
  ⟨⟨.nat, rfl⟩, rfl, _, rfl, rfl, missing_offer⟩

theorem refute_mutant_erased_prop_arg_drop : DropsOffer .dropPropArg [] argumentExpr :=
  ⟨⟨.nat, rfl⟩, rfl, _, rfl, rfl, missing_offer⟩

end TaintPreservation
