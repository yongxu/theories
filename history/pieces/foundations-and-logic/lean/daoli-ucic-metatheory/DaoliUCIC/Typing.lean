import DaoliUCIC.LevelAlgebra
import DaoliUCIC.TaintLattice
import DaoliUCIC.Syntax

set_option genInjectivity false

/-! PRC5 Wave 2. Effects are explicit in typing AND conversion.
A reduction is operational; conversion additionally types both endpoints and bounds
every witness. Declaration admission checks the unreduced source, including dead code. -/
namespace DaoliUCIC

def checkEffect (n : Nat) (e : TaintEffect) : Option TaintEffect :=
  if e.forbidReadingU && e.validate n then some e else none

theorem checkEffect_valid {n : Nat} {e r : TaintEffect} (h : checkEffect n e = some r) :
    r.forbidReadingU = true ∧ r.validate n = true := by
  unfold checkEffect at h
  split at h
  · rename_i hg; cases Option.some.inj h; exact and_true.mp hg
  · cases h

def joinEffects : List TaintEffect → Option TaintEffect
  | [] => some .cleanS1
  | e :: es => do
    let tail ← joinEffects es
    e.join tail

def scanCore (env : Env) (ctx : Ctx) (nl ne : Nat) : Term → Option TaintEffect
  | .sort l => if l.inScope nl then some .cleanS1 else none
  | .var i => do
    let entry ← Ctx.lookup ctx i
    checkEffect ne entry.eff
  | .const id ls es => do
    let d ← env.lookup id
    if (ls.length == d.levelParams) && (es.length == d.effParams) &&
        ls.all (Level.inScope nl) &&
        es.all (fun e => e.forbidReadingU && e.validate ne) &&
        d.declaredEff.validate d.effParams then do
      let base ← d.declaredEff.substEffVars es
      joinEffects (base :: es)
    else none
  | .pi _ de le a b => do
    let _ ← checkEffect ne de
    let _ ← checkEffect ne le
    let ea ← scanCore env ctx nl ne a
    let eb ← scanCore env (⟨a, de, none⟩ :: ctx) nl ne b
    joinEffects [ea, eb, de, le]
  | .lam _ de ce a b => do
    let _ ← checkEffect ne de
    let _ ← checkEffect ne ce
    let ea ← scanCore env ctx nl ne a
    let eb ← scanCore env (⟨a, de, none⟩ :: ctx) nl ne b
    joinEffects [ea, eb, de, ce]
  | .app f a => do
    let ef ← scanCore env ctx nl ne f
    let ea ← scanCore env ctx nl ne a
    joinEffects [ef, ea]
  | .letIn a v b => do
    let ea ← scanCore env ctx nl ne a
    let ev ← scanCore env ctx nl ne v
    let preEff ← ea.join ev
    let eb ← scanCore env (⟨a, preEff, some v⟩ :: ctx) nl ne b
    joinEffects [preEff, eb]

def scanTerm (env : Env) (ctx : Ctx) (levelParams effParams : Nat) (t : Term) :
    Option TaintEffect := do
  let e ← scanCore env ctx levelParams effParams t
  checkEffect effParams e

theorem scanTerm_valid {env : Env} {ctx : Ctx} {nl ne : Nat} {t : Term} {e : TaintEffect}
    (h : scanTerm env ctx nl ne t = some e) : e.validate ne = true := by
  unfold scanTerm at h
  cases hs : scanCore env ctx nl ne t with
  | none => rw [hs] at h; cases h
  | some x => rw [hs] at h; exact (checkEffect_valid h).2

theorem scanTerm_nonU {env : Env} {ctx : Ctx} {nl ne : Nat} {t : Term} {e : TaintEffect}
    (h : scanTerm env ctx nl ne t = some e) : e.stratum ≠ .U := by
  unfold scanTerm at h
  cases hs : scanCore env ctx nl ne t with
  | none => rw [hs] at h; cases h
  | some x => rw [hs] at h; exact TaintEffect.forbidReadingU_iff.mp (checkEffect_valid h).1

theorem bool_or_left {a b : Bool} (h : a = true) : (a || b) = true := by rw [h]; rfl
theorem bool_or_right {a b : Bool} (h : b = true) : (a || b) = true := by
  rw [h]; cases a <;> rfl

def Env.AgreeOn (env other : Env) (t : Term) : Prop :=
  ∀ id, t.mentionsConst id = true → env.lookup id = other.lookup id

theorem option_bind_congr {α β : Type} (x : Option α) (f g : α → Option β)
    (h : ∀ a, f a = g a) : x.bind f = x.bind g := by
  cases x with | none => rfl | some a => exact h a

theorem scanCore_env_agree (t : Term) (env other : Env) (ctx : Ctx) (nl ne : Nat)
    (h : env.AgreeOn other t) : scanCore env ctx nl ne t = scanCore other ctx nl ne t := by
  induction t generalizing ctx with
  | sort | var => rfl
  | const id ls es =>
    have hh := h id (show (id == id) = true from decide_eq_true rfl)
    unfold scanCore; rw [hh]
  | pi r de le a b ha hb | lam r de le a b ha hb =>
    have h₁ : env.AgreeOn other a := fun id hi => h id (bool_or_left hi)
    have h₂ : env.AgreeOn other b := fun id hi => h id (bool_or_right hi)
    simp only [scanCore]
    rw [ha ctx h₁, hb _ h₂]
  | app f a hf ha =>
    simp only [scanCore]
    rw [hf ctx (fun id hi => h id (bool_or_left hi)),
      ha ctx (fun id hi => h id (bool_or_right hi))]
  | letIn a v b ha hv hb =>
    simp only [scanCore]
    rw [ha ctx (fun id hi => h id (bool_or_left (bool_or_left hi))),
      hv ctx (fun id hi => h id (bool_or_left (bool_or_right hi)))]
    have hh : ∀ c, scanCore env c nl ne b = scanCore other c nl ne b :=
      fun c => hb c (fun id hi => h id (bool_or_right hi))
    apply option_bind_congr
    intro ea
    apply option_bind_congr
    intro ev
    apply option_bind_congr
    intro preEff
    rw [hh]

theorem scanTerm_env_agree (t : Term) (env other : Env) (ctx : Ctx) (nl ne : Nat)
    (h : env.AgreeOn other t) : scanTerm env ctx nl ne t = scanTerm other ctx nl ne t := by
  unfold scanTerm; rw [scanCore_env_agree t env other ctx nl ne h]

def captureVars (ctx : Ctx) : List Nat → Option TaintEffect
  | [] => some .cleanS1
  | i :: is => do
    let entry ← Ctx.lookup ctx i
    let _ ← checkEffect 0 entry.eff
    let tail ← captureVars ctx is
    entry.eff.join tail

/-- The body's variable zero is the lambda parameter; only outer variables capture. -/
def outerCaptureEff (ctx : Ctx) (body : Term) : Option TaintEffect := do
  let e ← captureVars ctx (body.freeVarsAt 1)
  checkEffect 0 e

theorem outerCaptureEff_nonU {ctx : Ctx} {body : Term} {e : TaintEffect}
    (h : outerCaptureEff ctx body = some e) : e.stratum ≠ .U := by
  unfold outerCaptureEff at h
  cases hs : captureVars ctx (body.freeVarsAt 1) with
  | none => rw [hs] at h; cases h
  | some x => rw [hs] at h; exact TaintEffect.forbidReadingU_iff.mp (checkEffect_valid h).1

theorem captureVars_ge_var {ctx : Ctx} {xs : List Nat} {e : TaintEffect}
    (h : captureVars ctx xs = some e) {i : Nat} (hm : i ∈ xs) {entry : LocalEntry}
    (hi : Ctx.lookup ctx i = some entry) : entry.eff.leTaint e = true := by
  induction xs generalizing e with
  | nil => cases hm
  | cons j js ih =>
    cases hj : Ctx.lookup ctx j with
    | none => rw [captureVars, hj] at h; cases h
    | some head =>
      rw [captureVars, hj] at h
      change (checkEffect 0 head.eff >>= fun _ =>
        captureVars ctx js >>= fun tail => head.eff.join tail) = some e at h
      cases hc : checkEffect 0 head.eff with
      | none => rw [hc] at h; cases h
      | some checked =>
        rw [hc] at h
        change (captureVars ctx js >>= fun tail => head.eff.join tail) = some e at h
        cases ht : captureVars ctx js with
        | none => rw [ht] at h; cases h
        | some tail =>
          rw [ht] at h
          change head.eff.join tail = some e at h
          cases hm with
          | head =>
            cases Option.some.inj (hj.symm.trans hi)
            exact TaintEffect.join_le_left h
          | tail _ hm => exact TaintEffect.leTaint_trans (ih ht hm) (TaintEffect.join_le_right h)

theorem outerCaptureEff_ge_var {ctx : Ctx} {body : Term} {e : TaintEffect}
    (h : outerCaptureEff ctx body = some e) {i : Nat} (hm : i ∈ body.freeVarsAt 1)
    {entry : LocalEntry} (hi : Ctx.lookup ctx i = some entry) : entry.eff.leTaint e = true := by
  unfold outerCaptureEff at h
  cases hs : captureVars ctx (body.freeVarsAt 1) with
  | none => rw [hs] at h; cases h
  | some x =>
    rw [hs] at h
    change checkEffect 0 x = some e at h
    unfold checkEffect at h
    split at h
    · cases Option.some.inj h; exact captureVars_ge_var hs hm hi
    · cases h

def lookupItem {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => lookupItem xs i

/-- Simultaneous instantiation; values are in de Bruijn (innermost-first) order. -/
def instantiateVars (values : List Term) (i : Nat) : Term :=
  match lookupItem values i with
  | some t => t
  | none => .var (i - values.length)

def binderVars (n : Nat) : List Term :=
  (List.range n).reverse.map Term.var

/-- Higher-order recursive IHs retain each recorded latent effect as capture effect.
The field's inner telescope is traversed with the correct increasing binder depth. -/
def mkRecIHAt (recHead field : Term) (values indices : List Term) (depth : Nat) :
    List BinderInfo → Term
  | [] =>
    (recHead.shift depth 0).mkApps
      ((indices.map (Term.bind (Term.atDepth (instantiateVars values) depth))) ++
        [(field.shift depth 0).mkApps (binderVars depth)])
  | b :: bs =>
    .lam b.role b.domEff b.latentEff
      (b.dom.bind (Term.atDepth (instantiateVars values) depth))
      (mkRecIHAt recHead field values indices (depth + 1) bs)

def mkRecIH (recHead : Term) (params fields : List Term) (rf : RecFieldInfo) : Option Term := do
  let field ← lookupItem fields rf.fieldIdx
  pure (mkRecIHAt recHead field (params ++ fields.take rf.fieldIdx).reverse rf.targetIndices 0 rf.binders)

def instantiateBinder (ls : List Level) (es : List TaintEffect) (b : BinderInfo) :
    Option BinderInfo := do
  let dom ← b.dom.instLevelsAndEffs ls es
  let de ← b.domEff.substEffVars es
  let le ← b.latentEff.substEffVars es
  pure ⟨b.role, de, le, dom⟩

def instantiateRecField (ls : List Level) (es : List TaintEffect) (rf : RecFieldInfo) :
    Option RecFieldInfo := do
  let bs ← Term.mapOption (instantiateBinder ls es) rf.binders
  let indices ← Term.mapOption (Term.instLevelsAndEffs ls es) rf.targetIndices
  pure ⟨rf.fieldIdx, bs, indices⟩

/-- An iota witness records exactly the two declarations whose metadata is consulted. -/
inductive IotaStep (env : Env) : Term → Term → Prop where
  | intro {rd cd : Decl} {ri : RecInfo} {ci : CtorInfo}
      {ls cls : List Level} {es : List TaintEffect}
      {rfs : List RecFieldInfo}
      {params minors indices fields ihs : List Term} {motive minor : Term} :
      env.lookup rd.id = some rd → rd.kind = .recursor ri →
      env.lookup cd.id = some cd → cd.kind = .ctor ci →
      cls = ls.take cd.levelParams →
      Term.mapOption (instantiateRecField cls es) ci.recFields = some rfs →
      ci.indId = ri.indId → lookupItem ri.ctorIds ci.ctorIdx = some cd.id →
      params.length = ri.numParams → ci.numParams = ri.numParams →
      minors.length = ri.numMinors → indices.length = ri.numIndices →
      fields.length = ci.fields.length → lookupItem minors ci.ctorIdx = some minor →
      Term.mapOption
        (mkRecIH ((Term.const rd.id ls es).mkApps (params ++ [motive] ++ minors)) params fields)
        rfs = some ihs →
      IotaStep env
        ((Term.const rd.id ls es).mkApps
          (params ++ [motive] ++ minors ++ indices ++
            [(Term.const cd.id cls es).mkApps (params ++ fields)]))
        (minor.mkApps (fields ++ ihs))

inductive Step (env : Env) : Ctx → Term → Term → Prop where
  | beta : Step env ctx (.app (.lam r de ce dom body) arg) (body.substTop arg)
  | zeta : Step env ctx (.letIn dom val body) (body.substTop val)
  | localDelta : Ctx.lookup ctx i = some entry → entry.val = some val →
      Step env ctx (.var i) (val.shift (i + 1) 0)
  | delta : env.lookup cid = some decl → decl.kind = .def_ val true →
      val.instLevelsAndEffs ls es = some result →
      Step env ctx (.const cid ls es) result
  | iota : IotaStep env source target → Step env ctx source target
  | piDom : Step env ctx a a' → Step env ctx (.pi r de le a b) (.pi r de le a' b)
  | piCod : Step env (⟨a, de, none⟩ :: ctx) b b' →
      Step env ctx (.pi r de le a b) (.pi r de le a b')
  | lamDom : Step env ctx a a' → Step env ctx (.lam r de ce a b) (.lam r de ce a' b)
  | lamBody : Step env (⟨a, de, none⟩ :: ctx) b b' →
      Step env ctx (.lam r de ce a b) (.lam r de ce a b')
  | appFn : Step env ctx f f' → Step env ctx (.app f a) (.app f' a)
  | appArg : Step env ctx a a' → Step env ctx (.app f a) (.app f a')
  | letDom : Step env ctx a a' → Step env ctx (.letIn a v b) (.letIn a' v b)
  | letVal : Step env ctx v v' → Step env ctx (.letIn a v b) (.letIn a v' b)
  | letBody : Step env (⟨a, e, some v⟩ :: ctx) b b' →
      Step env ctx (.letIn a v b) (.letIn a v b')

inductive Reduces (env : Env) (ctx : Ctx) : Term → Term → Prop where
  | refl : Reduces env ctx t t
  | tail : Reduces env ctx t u → Step env ctx u v → Reduces env ctx t v

def EffectWF (e : TaintEffect) : Prop :=
  e.forbidReadingU = true ∧ e.validate 0 = true

/-- Every recursive premise of conversion is bounded by the conclusion's effect. -/
def EffectsBound (upper : TaintEffect) (effects : List TaintEffect) : Prop :=
  EffectWF upper ∧ ∀ e, e ∈ effects → e.leTaint upper = true

def LevelsEq : List Level → List Level → Prop
  | [], [] => True
  | l :: ls, r :: rs => levelEq l r = true ∧ LevelsEq ls rs
  | [], _ :: _ => False
  | _ :: _, [] => False

mutual
inductive HasType (env : Env) : Ctx → Term → Term → TaintEffect → Prop where
  | sort : HasType env ctx (.sort l) (.sort (.succ l)) .cleanS1
  | var : Ctx.lookup ctx i = some entry →
      entry.eff.forbidReadingU = true → entry.eff.validate 0 = true →
      HasType env ctx (.var i) (entry.ty.shift (i + 1) 0) entry.eff
  | const : env.lookup cid = some decl →
      decl.declaredEff.validate decl.effParams = true →
      ls.length = decl.levelParams → es.length = decl.effParams →
      (∀ l, l ∈ ls → l.inScope 0 = true) →
      (∀ e, e ∈ es → EffectWF e) →
      decl.ty.instLevelsAndEffs ls es = some instTy →
      decl.declaredEff.substEffVars es = some baseEff →
      joinEffects (baseEff :: es) = some totalEff →
      HasType env ctx (.const cid ls es) instTy totalEff
  | pi : HasType env ctx dom (.sort u₁) e₁ →
      HasType env (⟨dom, de, none⟩ :: ctx) cod (.sort u₂) e₂ →
      EffectWF de → EffectWF le →
      joinEffects [e₁, e₂, de, le] = some eff →
      HasType env ctx (.pi r de le dom cod) (.sort (.imax u₁ u₂)) eff
  | lam : HasType env ctx dom (.sort u) e₁ →
      HasType env (⟨dom, de, none⟩ :: ctx) body cod e₂ →
      EffectWF de → EffectWF ce →
      outerCaptureEff ctx body = some cap → cap.leTaint ce = true → e₂.leTaint ce = true →
      joinEffects [e₁, de, ce] = some eff →
      HasType env ctx (.lam r de ce dom body) (.pi r de ce dom cod) eff
  | app : HasType env ctx fn (.pi r de le dom cod) ef →
      HasType env ctx arg dom ea → ea.leTaint de = true →
      joinEffects [ef, ea, le] = some eff →
      HasType env ctx (.app fn arg) (cod.substTop arg) eff
  | letIn : HasType env ctx dom (.sort u) ed →
      HasType env ctx val dom ev → ed.join ev = some preEff →
      HasType env (⟨dom, preEff, some val⟩ :: ctx) body cod eb →
      preEff.join eb = some eff →
      HasType env ctx (.letIn dom val body) (cod.substTop val) eff
  | conv : HasType env ctx e T₁ eff →
      DefEq env ctx T₁ T₂ (.sort u) eConv →
      HasType env ctx T₂ (.sort u) eT₂ →
      eConv.leTaint eff = true → eT₂.leTaint eff = true →
      HasType env ctx e T₂ eff

inductive DefEq (env : Env) : Ctx → Term → Term → Term → TaintEffect → Prop where
  | refl : HasType env ctx t T eff → DefEq env ctx t t T eff
  | symm : DefEq env ctx a b T eff → DefEq env ctx b a T eff
  | trans : DefEq env ctx a b T ea → DefEq env ctx b c T eb →
      ea.join eb = some eff → DefEq env ctx a c T eff
  | sortEq : levelEq l₁ l₂ = true →
      DefEq env ctx (.sort l₁) (.sort l₂) (.sort (.succ l₁)) .cleanS1
  | piCong :
      DefEq env ctx a a' (.sort u₁) ed →
      DefEq env (⟨a, de, none⟩ :: ctx) b b' (.sort u₂) ec →
      HasType env ctx (.pi r de le a b) T e₁ →
      HasType env ctx (.pi r de le a' b') T e₂ →
      EffectsBound eff [ed, ec, e₁, e₂] →
      DefEq env ctx (.pi r de le a b) (.pi r de le a' b') T eff
  | lamCong :
      DefEq env ctx a a' (.sort u) ed →
      DefEq env (⟨a, de, none⟩ :: ctx) b b' cod eb →
      HasType env ctx (.lam r de ce a b) T e₁ →
      HasType env ctx (.lam r de ce a' b') T e₂ →
      EffectsBound eff [ed, eb, e₁, e₂] →
      DefEq env ctx (.lam r de ce a b) (.lam r de ce a' b') T eff
  | appCong :
      DefEq env ctx f f' (.pi r de le dom cod) ef →
      DefEq env ctx a a' dom ea →
      HasType env ctx (.app f a) T e₁ → HasType env ctx (.app f' a') T e₂ →
      EffectsBound eff [ef, ea, e₁, e₂] →
      DefEq env ctx (.app f a) (.app f' a') T eff
  | constCong : LevelsEq ls ls' →
      HasType env ctx (.const cid ls es) T e₁ →
      HasType env ctx (.const cid ls' es) T e₂ →
      EffectsBound eff [e₁, e₂] →
      DefEq env ctx (.const cid ls es) (.const cid ls' es) T eff
  | beta :
      HasType env ctx (.app (.lam r de ce dom body) arg) T e₁ →
      HasType env ctx (body.substTop arg) T e₂ →
      EffectsBound eff [e₁, e₂] →
      DefEq env ctx (.app (.lam r de ce dom body) arg) (body.substTop arg) T eff
  | zeta :
      HasType env ctx (.letIn dom val body) T e₁ →
      HasType env ctx (body.substTop val) T e₂ →
      EffectsBound eff [e₁, e₂] →
      DefEq env ctx (.letIn dom val body) (body.substTop val) T eff
  | localDelta :
      Ctx.lookup ctx i = some entry → entry.val = some val →
      HasType env ctx (.var i) T e₁ → HasType env ctx (val.shift (i + 1) 0) T e₂ →
      EffectsBound eff [e₁, e₂] →
      DefEq env ctx (.var i) (val.shift (i + 1) 0) T eff
  | delta :
      env.lookup cid = some decl → decl.kind = .def_ val true →
      val.instLevelsAndEffs ls es = some result →
      HasType env ctx (.const cid ls es) T e₁ → HasType env ctx result T e₂ →
      EffectsBound eff [e₁, e₂] →
      DefEq env ctx (.const cid ls es) result T eff
  | iota {rd cd : Decl} {ri : RecInfo} {ci : CtorInfo}
      {ls cls : List Level} {es : List TaintEffect}
      {rfs : List RecFieldInfo}
      {params minors indices fields ihs : List Term} {motive minor : Term} :
      env.lookup rd.id = some rd → rd.kind = .recursor ri →
      env.lookup cd.id = some cd → cd.kind = .ctor ci →
      cls = ls.take cd.levelParams →
      Term.mapOption (instantiateRecField cls es) ci.recFields = some rfs →
      ci.indId = ri.indId → lookupItem ri.ctorIds ci.ctorIdx = some cd.id →
      params.length = ri.numParams → ci.numParams = ri.numParams →
      minors.length = ri.numMinors → indices.length = ri.numIndices →
      fields.length = ci.fields.length → lookupItem minors ci.ctorIdx = some minor →
      Term.mapOption
        (mkRecIH ((Term.const rd.id ls es).mkApps (params ++ [motive] ++ minors)) params fields)
        rfs = some ihs →
      HasType env ctx (.const rd.id ls es) rTy er →
      HasType env ctx (.const cd.id cls es) cTy ec →
      HasType env ctx
        ((Term.const rd.id ls es).mkApps
          (params ++ [motive] ++ minors ++ indices ++
            [(Term.const cd.id cls es).mkApps (params ++ fields)])) T e₁ →
      HasType env ctx (minor.mkApps (fields ++ ihs)) T e₂ →
      EffectsBound eff [er, ec, e₁, e₂] →
      DefEq env ctx
        ((Term.const rd.id ls es).mkApps
          (params ++ [motive] ++ minors ++ indices ++
            [(Term.const cd.id cls es).mkApps (params ++ fields)]))
        (minor.mkApps (fields ++ ihs)) T eff
  | eta :
      HasType env ctx f (.pi r de le dom cod) ef →
      HasType env ctx (.lam r de le dom (.app (f.shift 1 0) (.var 0)))
        (.pi r de le dom cod) el →
      EffectsBound eff [ef, el] →
      DefEq env ctx f (.lam r de le dom (.app (f.shift 1 0) (.var 0)))
        (.pi r de le dom cod) eff
  | proofIrrel :
      HasType env ctx P (.sort .zero) eP →
      HasType env ctx t₁ P e₁ → HasType env ctx t₂ P e₂ →
      EffectsBound eff [eP, e₁, e₂] →
      DefEq env ctx t₁ t₂ P eff
end

/-- Only a bare returned index counts; occurrence under an application does not. -/
def hasBareIndex (i : Nat) : List Term → Bool
  | [] => false
  | t :: ts =>
    (match t with
    | .var j => i == j
    | .sort _ | .const _ _ _ | .pi _ _ _ _ _ | .lam _ _ _ _ _
    | .app _ _ | .letIn _ _ _ => false) || hasBareIndex i ts

def fieldsAreIndices (nf : Nat) (indices : List Term) (r : Nat) :
    List BinderInfo → List Bool → Bool
  | [], [] => true
  | _ :: fs, isProp :: ps =>
    (isProp || hasBareIndex (nf - 1 - r) indices) && fieldsAreIndices nf indices (r + 1) fs ps
  | [], _ :: _ => false
  | _ :: _, [] => false

def allowsLargeElimSpec (resLevel : Level) (ctors : List CtorInfo)
    (fieldIsProp : List (List Bool)) : Bool :=
  if !(levelCanBeZero resLevel) then true else
    match ctors with
    | [] => true
    | c :: cs => match cs with
      | _ :: _ => false
      | [] => match fieldIsProp with
        | [] => false
        | ps :: pss => match pss with
          | [] => fieldsAreIndices c.fields.length c.retIndices 0 c.fields ps
          | _ :: _ => false

namespace StandardInductives

def field (dom : Term) : BinderInfo := ⟨.any, .cleanS1, .cleanS1, dom⟩
def ctor (fields : List BinderInfo) (indices : List Term := []) : CtorInfo :=
  ⟨0, 0, 0, fields, [], indices⟩

def emptyCtors : List CtorInfo := []
def unitCtors : List CtorInfo := [ctor []]
def boolCtors : List CtorInfo := [ctor [], { ctor [] with ctorIdx := 1 }]
def natCtors : List CtorInfo :=
  [ctor [], { ctor [field (.constSimple 0)] with ctorIdx := 1, recFields := [⟨0, [], []⟩] }]
def orCtors : List CtorInfo :=
  [{ ctor [field (.var 1)] with numParams := 2 },
   { ctor [field (.var 0)] with ctorIdx := 1, numParams := 2 }]
def eqCtors : List CtorInfo :=
  [{ ctor [field (.var 0)] [.var 0, .var 0] with numParams := 1 }]
def accY : BinderInfo := field (.var 2)
def accEdge : BinderInfo := field (.app (.app (.var 2) (.var 0)) (.var 1))
def accTarget : Term := (Term.const 0 [.param 0] []).mkApps [.var 4, .var 3, .var 1]
def accCtors : List CtorInfo :=
  [{ ctor [field (.var 1), field (.piClean accY.dom (.piClean accEdge.dom accTarget))]
      [.var 1] with numParams := 2, recFields := [⟨1, [accY, accEdge], [.var 1]⟩] }]
def wrappedIndexCtors : List CtorInfo :=
  [ctor [field (.constSimple 1)] [.app (.constSimple 2) (.var 0)]]
def polySort0Ctors : List CtorInfo := [ctor [field .prop]]

theorem empty_large : allowsLargeElimSpec .zero emptyCtors [] = true := rfl
theorem unit_large : allowsLargeElimSpec (.succ .zero) unitCtors [[]] = true := rfl
theorem bool_large : allowsLargeElimSpec (.succ .zero) boolCtors [[], []] = true := rfl
theorem nat_large : allowsLargeElimSpec (.succ .zero) natCtors [[], [false]] = true := rfl
theorem or_small : allowsLargeElimSpec .zero orCtors [[true], [true]] = false := rfl
theorem wrappedIndex_small :
    allowsLargeElimSpec .zero wrappedIndexCtors [[false]] = false := rfl
theorem polySort0_small :
    allowsLargeElimSpec (.param 0) polySort0Ctors [[false]] = false := rfl
theorem eq_large : allowsLargeElimSpec .zero eqCtors [[false]] = true := rfl
theorem acc_large : allowsLargeElimSpec .zero accCtors [[false, true]] = true := rfl

end StandardInductives

def identityLevels (n : Nat) : List Level := (List.range n).map Level.param
def identityEffects (n : Nat) : List TaintEffect :=
  (List.range n).map (TaintEffect.effVar .S1)

/-- Parameters in declaration order, beneath depth additional local binders. -/
def paramVars (count depth : Nat) : List Term :=
  (List.range count).map (fun i => .var (depth + (count - 1 - i)))

def telescope : List BinderInfo → Term → Term
  | [], result => result
  | b :: bs, result => .pi b.role b.domEff b.latentEff b.dom (telescope bs result)

def telescopeCtx (ctx : Ctx) : List BinderInfo → Ctx
  | [] => ctx
  | b :: bs => telescopeCtx (⟨b.dom, b.domEff, none⟩ :: ctx) bs

def shiftBinders (gap depth : Nat) : List BinderInfo → List BinderInfo
  | [] => []
  | b :: bs => { b with dom := b.dom.shift gap depth } :: shiftBinders gap (depth + 1) bs

/-- Complete formation data. Stored declarations are generated from this schema,
so an arbitrary well-typed proposition cannot be smuggled in as a recursor type. -/
structure InductiveSpec where
  id : ConstId
  recId : ConstId
  levelParams : Nat
  effParams : Nat
  declaredEff : TaintEffect
  params : List BinderInfo
  indices : List BinderInfo
  resultLevel : Level
  ctors : List (ConstId × CtorInfo)
  fieldIsProp : List (List Bool)
  mutualCount : Nat

def InductiveSpec.large (s : InductiveSpec) : Bool :=
  allowsLargeElimSpec s.resultLevel (s.ctors.map Prod.snd) s.fieldIsProp

def InductiveSpec.info (s : InductiveSpec) : InductiveInfo :=
  ⟨s.params.length, s.indices.length, s.resultLevel, s.large, s.ctors.map Prod.fst, s.recId⟩

def InductiveSpec.head (s : InductiveSpec) : Term :=
  .const s.id (identityLevels s.levelParams) (identityEffects s.effParams)

def InductiveSpec.indDecl (s : InductiveSpec) : Decl :=
  ⟨s.id, s.levelParams, s.effParams, s.declaredEff,
    telescope s.params (telescope s.indices (.sort s.resultLevel)), .inductive s.info⟩

def InductiveSpec.ctorDecl (s : InductiveSpec) (c : ConstId × CtorInfo) : Decl :=
  ⟨c.1, s.levelParams, s.effParams, s.declaredEff,
    telescope s.params (telescope c.2.fields
      (s.head.mkApps (paramVars s.params.length c.2.fields.length ++ c.2.retIndices))),
    .ctor c.2⟩

/-- An IH type translated from the recursive field's local telescope into the minor. -/
def recIHType (_s : InductiveSpec) (ci : CtorInfo) (minorIdx ihIdx : Nat)
    (rf : RecFieldInfo) : Term :=
  let nf := ci.fields.length
  let gap := minorIdx + 1
  let extra := nf - rf.fieldIdx + ihIdx
  let nb := rf.binders.length
  let bs := shiftBinders extra 0 (shiftBinders gap rf.fieldIdx rf.binders)
  let indices := rf.targetIndices.map
    (fun t => (t.shift gap (rf.fieldIdx + nb)).shift extra nb)
  let major := (Term.var (nb + ihIdx + (nf - 1 - rf.fieldIdx))).mkApps (binderVars nb)
  telescope bs ((Term.var (nb + nf + ihIdx + minorIdx)).mkApps (indices ++ [major]))

def minorIHBinders (s : InductiveSpec) (ci : CtorInfo) (minorIdx ihIdx : Nat) :
    List RecFieldInfo → List BinderInfo
  | [] => []
  | rf :: rfs =>
    ⟨.proof, s.declaredEff, s.declaredEff, recIHType s ci minorIdx ihIdx rf⟩ ::
      minorIHBinders s ci minorIdx (ihIdx + 1) rfs

def minorType (s : InductiveSpec) (minorIdx : Nat) (c : ConstId × CtorInfo) : Term :=
  let ci := c.2
  let nf := ci.fields.length
  let nh := ci.recFields.length
  let fields := shiftBinders (minorIdx + 1) 0 ci.fields
  let ihs := minorIHBinders s ci minorIdx 0 ci.recFields
  let ret := ci.retIndices.map (fun t => (t.shift (minorIdx + 1) nf).shift nh 0)
  let major := (Term.const c.1 (identityLevels s.levelParams) (identityEffects s.effParams)).mkApps
    (paramVars s.params.length (nf + nh + minorIdx + 1) ++ paramVars nf nh)
  telescope fields (telescope ihs
    ((Term.var (nf + nh + minorIdx)).mkApps (ret ++ [major])))

def minorBinders (s : InductiveSpec) (k : Nat) :
    List (ConstId × CtorInfo) → List BinderInfo
  | [] => []
  | c :: cs => ⟨.elim, s.declaredEff, s.declaredEff, minorType s k c⟩ ::
      minorBinders s (k + 1) cs

def InductiveSpec.recursorType (s : InductiveSpec) : Term :=
  let outLevel := if s.large then Level.param s.levelParams else .zero
  let np := s.params.length
  let ni := s.indices.length
  let nc := s.ctors.length
  let motive := telescope s.indices
    (.pi .domain s.declaredEff s.declaredEff
      (s.head.mkApps (paramVars np ni ++ paramVars ni 0)) (.sort outLevel))
  let major := s.head.mkApps (paramVars np (ni + nc + 1) ++ paramVars ni 0)
  let result := (Term.var (ni + nc + 1)).mkApps (paramVars ni 1 ++ [.var 0])
  telescope s.params
    (.pi .motive s.declaredEff s.declaredEff motive
      (telescope (minorBinders s 0 s.ctors)
        (telescope (shiftBinders (nc + 1) 0 s.indices)
          (.pi .elim s.declaredEff s.declaredEff major result))))

def InductiveSpec.recDecl (s : InductiveSpec) : Decl :=
  ⟨s.recId, s.levelParams + (if s.large then 1 else 0), s.effParams, s.declaredEff,
    s.recursorType, .recursor
      ⟨s.id, s.params.length, s.indices.length, s.ctors.length, s.large, s.ctors.map Prod.fst⟩⟩

def addDecls (env : Env) : List Decl → Env
  | [] => env
  | d :: ds => addDecls (env.addDecl d) ds

def InductiveSpec.ctorEnv (s : InductiveSpec) (env : Env) : Env :=
  addDecls (env.addDecl s.indDecl) (s.ctors.map s.ctorDecl)

def InductiveSpec.extend (s : InductiveSpec) (env : Env) : Env :=
  (s.ctorEnv env).addDecl s.recDecl

namespace StandardInductives

/-- Canonical schemas use logical ID zero, consecutive constructor IDs, and then
the recursor ID. They are formation inputs; EnvWF requires the certificates above. -/
def numberCtors (np k : Nat) : List CtorInfo → List (ConstId × CtorInfo)
  | [] => []
  | c :: cs => (k + 1, { c with indId := 0, ctorIdx := k, numParams := np }) ::
      numberCtors np (k + 1) cs

def schema (nl : Nat) (params indices : List BinderInfo) (res : Level)
    (ctors : List CtorInfo) (flags : List (List Bool)) : InductiveSpec :=
  ⟨0, ctors.length + 1, nl, 0, .cleanS1, params, indices, res,
    numberCtors params.length 0 ctors, flags, 1⟩

def emptySpec : InductiveSpec := schema 0 [] [] .zero emptyCtors []
def unitSpec : InductiveSpec := schema 0 [] [] (.succ .zero) unitCtors [[]]
def boolSpec : InductiveSpec := schema 0 [] [] (.succ .zero) boolCtors [[], []]
def natSpec : InductiveSpec := schema 0 [] [] (.succ .zero) natCtors [[], [false]]
def orSpec : InductiveSpec := schema 0 [field .prop, field .prop] [] .zero
  orCtors [[true], [true]]
def eqSpec : InductiveSpec := schema 1 [field (.sort (.param 0))]
  [field (.var 0), field (.var 1)] .zero eqCtors [[false]]
def accSpec : InductiveSpec := schema 1
  [field (.sort (.param 0)), field (.piClean (.var 0) (.piClean (.var 1) .prop))]
  [field (.var 1)] .zero accCtors [[false, true]]

end StandardInductives

def instantiateEntry (ls : List Level) (es : List TaintEffect) (entry : LocalEntry) :
    Option LocalEntry := do
  let ty ← entry.ty.instLevelsAndEffs ls es
  let eff ← entry.eff.substEffVars es
  let val ← match entry.val with
    | none => some none
    | some t => (t.instLevelsAndEffs ls es).map some
  pure ⟨ty, eff, val⟩

/-- Polymorphic checking means all closed, valid instances are typed. It does not
pretend that a symbolic effect variable is a closed effect accepted by HasType.var. -/
def SchemaTyped (env : Env) (ctx : Ctx) (nl ne : Nat) (t T : Term)
    (upper : TaintEffect) : Prop :=
  ∀ ls es, ls.length = nl → es.length = ne →
    (∀ l, l ∈ ls → l.inScope 0 = true) → (∀ e, e ∈ es → EffectWF e) →
    ∃ ctx' t' T' upper' eff,
      Term.mapOption (instantiateEntry ls es) ctx = some ctx' ∧
      t.instLevelsAndEffs ls es = some t' ∧ T.instLevelsAndEffs ls es = some T' ∧
      upper.substEffVars es = some upper' ∧
      HasType env ctx' t' T' eff ∧ eff.leTaint upper' = true

def ScanBound (env : Env) (ctx : Ctx) (nl ne : Nat) (t : Term) (upper : TaintEffect) : Prop :=
  ∃ eff, scanTerm env ctx nl ne t = some eff ∧ eff.leTaint upper = true

/-- Absence is tested on a reached normal form. The normal-form witness excludes
hidden reducible negative occurrences; preceding declarations cannot reference
the fresh inductive. -/
inductive Normal (env : Env) (ctx : Ctx) (t : Term) : Prop where
  | intro : (∀ u, Step env ctx t u → False) → Normal env ctx t

def NormalAbsent (env : Env) (ctx : Ctx) (ind : ConstId) (t : Term) : Prop :=
  ∃ nf, Reduces env ctx t nf ∧ Normal env ctx nf ∧ nf.mentionsConst ind = false

/-- Strict positivity exposes only a direct uniform recursive head, possibly
under Pi binders with nonrecursive domains. No nested or mutual heads exist here. -/
inductive RecursivePositive (env : Env) (s : InductiveSpec) :
    Ctx → Nat → Term → List BinderInfo → List Term → Prop where
  | target :
      (∀ t, t ∈ indices → t.mentionsConst s.id = false) →
      RecursivePositive env s ctx depth
        (s.head.mkApps (paramVars s.params.length depth ++ indices)) [] indices
  | pi :
      NormalAbsent env ctx s.id dom →
      RecursivePositive env s (⟨dom, de, none⟩ :: ctx) (depth + 1) cod bs indices →
      RecursivePositive env s ctx depth (.pi r de le dom cod)
        (⟨r, de, le, dom⟩ :: bs) indices
  | normalize :
      Reduces env ctx t nf → Normal env ctx nf →
      RecursivePositive env s ctx depth nf bs indices →
      RecursivePositive env s ctx depth t bs indices

/-- The flags and recursive-field records are outputs, not unchecked assertions. -/
inductive CtorFieldsWF (env : Env) (s : InductiveSpec) :
    Ctx → Nat → List BinderInfo → List RecFieldInfo → List Bool → Prop where
  | nil : CtorFieldsWF env s ctx depth [] [] []
  | ordinary :
      SchemaTyped env ctx s.levelParams s.effParams b.dom (.sort lvl) s.declaredEff →
      ScanBound env ctx s.levelParams s.effParams b.dom s.declaredEff →
      b.domEff.forbidReadingU = true → b.domEff.validate s.effParams = true →
      b.latentEff.forbidReadingU = true → b.latentEff.validate s.effParams = true →
      (levelAlwaysZero s.resultLevel = false → levelLeq lvl s.resultLevel = true) →
      NormalAbsent env ctx s.id b.dom →
      CtorFieldsWF env s (⟨b.dom, b.domEff, none⟩ :: ctx) (depth + 1) fs rfs flags →
      CtorFieldsWF env s ctx depth (b :: fs) rfs (levelAlwaysZero lvl :: flags)
  | recursive :
      SchemaTyped env ctx s.levelParams s.effParams b.dom (.sort lvl) s.declaredEff →
      ScanBound env ctx s.levelParams s.effParams b.dom s.declaredEff →
      b.domEff.forbidReadingU = true → b.domEff.validate s.effParams = true →
      b.latentEff.forbidReadingU = true → b.latentEff.validate s.effParams = true →
      (levelAlwaysZero s.resultLevel = false → levelLeq lvl s.resultLevel = true) →
      RecursivePositive env s ctx depth b.dom bs indices →
      CtorFieldsWF env s (⟨b.dom, b.domEff, none⟩ :: ctx) (depth + 1) fs rfs flags →
      CtorFieldsWF env s ctx depth (b :: fs)
        (⟨depth, bs, indices⟩ :: rfs) (levelAlwaysZero lvl :: flags)

def FreshDecls (env : Env) : List Decl → Prop
  | [] => True
  | d :: ds => env.lookup d.id = none ∧ FreshDecls (env.addDecl d) ds

def DeclScanned (env : Env) (d : Decl) : Prop :=
  d.declaredEff.forbidReadingU = true ∧ d.declaredEff.validate d.effParams = true ∧
  ScanBound env [] d.levelParams d.effParams d.ty d.declaredEff

def CtorFormation (env : Env) (s : InductiveSpec) (k : Nat)
    (c : ConstId × CtorInfo) (flags : List Bool) : Prop :=
  c.2.indId = s.id ∧ c.2.ctorIdx = k ∧ c.2.numParams = s.params.length ∧
  c.2.retIndices.length = s.indices.length ∧
  (∀ t, t ∈ c.2.retIndices → t.mentionsConst s.id = false) ∧
  CtorFieldsWF (env.addDecl s.indDecl) s (telescopeCtx [] s.params) 0
    c.2.fields c.2.recFields flags ∧
  SchemaTyped (env.addDecl s.indDecl) (telescopeCtx (telescopeCtx [] s.params) c.2.fields)
    s.levelParams s.effParams
    (s.head.mkApps (paramVars s.params.length c.2.fields.length ++ c.2.retIndices))
    (.sort s.resultLevel) s.declaredEff ∧
  DeclScanned (env.addDecl s.indDecl) (s.ctorDecl c)

def AllCtorsFormation (env : Env) (s : InductiveSpec) (k : Nat) :
    List (ConstId × CtorInfo) → List (List Bool) → Prop
  | [], [] => True
  | c :: cs, f :: fs => CtorFormation env s k c f ∧ AllCtorsFormation env s (k + 1) cs fs
  | [], _ :: _ => False
  | _ :: _, [] => False

/-- A block is atomic: ordinary dependencies are on the preceding environment;
only the checked uniform self-reference is permitted inside its constructors. -/
structure InductiveWF (env : Env) (s : InductiveSpec) : Prop where
  single : s.mutualCount = 1
  resultScope : s.resultLevel.inScope s.levelParams = true
  fresh : FreshDecls env (s.indDecl :: s.ctors.map s.ctorDecl ++ [s.recDecl])
  indScanned : DeclScanned env s.indDecl
  indTyped : ∃ u, SchemaTyped env [] s.levelParams s.effParams
    s.indDecl.ty (.sort u) s.declaredEff
  constructors : AllCtorsFormation env s 0 s.ctors s.fieldIsProp
  recScanned : DeclScanned (s.ctorEnv env) s.recDecl
  recTyped : ∃ u, SchemaTyped (s.ctorEnv env) [] s.recDecl.levelParams s.effParams
    s.recDecl.ty (.sort u) s.declaredEff

theorem InductiveWF.reject_mutual {env : Env} {s : InductiveSpec}
    (h : InductiveWF env s) : s.mutualCount ≠ 1 → False :=
  fun hn => hn h.single

theorem uniform_effect_identity (s : InductiveSpec) :
    s.head = .const s.id (identityLevels s.levelParams) (identityEffects s.effParams) := rfl

theorem box_field_universe_rejected :
    levelAlwaysZero (.succ .zero) = false ∧
    levelLeq (.succ (.succ .zero)) (.succ .zero) = false := ⟨rfl, rfl⟩

inductive EnvWF : Env → Prop where
  | empty (metadata : MetadataTable) : EnvWF ⟨[], metadata⟩
  | def_ : EnvWF env → env.lookup d.id = none →
      d.kind = .def_ val transparent → DeclScanned env d →
      ScanBound env [] d.levelParams d.effParams val d.declaredEff →
      (∃ u, SchemaTyped env [] d.levelParams d.effParams d.ty (.sort u) d.declaredEff) →
      SchemaTyped env [] d.levelParams d.effParams val d.ty d.declaredEff →
      EnvWF (env.addDecl d)
  | thm : EnvWF env → env.lookup d.id = none →
      d.kind = .thm proof → DeclScanned env d →
      ScanBound env [] d.levelParams d.effParams proof d.declaredEff →
      SchemaTyped env [] d.levelParams d.effParams d.ty (.sort .zero) d.declaredEff →
      SchemaTyped env [] d.levelParams d.effParams proof d.ty d.declaredEff →
      EnvWF (env.addDecl d)
  | inductive : EnvWF env → InductiveWF env spec → EnvWF (spec.extend env)

/-- Admission contains no partial, offer, or reading constructor. Totality is a
boundary condition on inputs; logical DeclKind has no partial payload to erase. -/
inductive acceptsDeclInput (env : Env) : DeclInput → Prop where
  | def_ : d.kind = .def_ val transparent → EnvWF env → EnvWF (env.addDecl d) →
      acceptsDeclInput env (.def_ d val transparent .total)
  | thm : d.kind = .thm proof → EnvWF env → EnvWF (env.addDecl d) →
      acceptsDeclInput env (.thm d proof .total)
  | inductive : EnvWF env → InductiveWF env s →
      acceptsDeclInput env
        (.inductive s.indDecl s.info (s.ctors.map s.ctorDecl) s.recDecl s.mutualCount)

theorem reject_partial_def (env : Env) (d : Decl) (val : Term) (transparent : Bool) :
    ¬ acceptsDeclInput env (.def_ d val transparent .partial_) := by intro h; cases h

theorem reject_partial_thm (env : Env) (d : Decl) (proof : Term) :
    ¬ acceptsDeclInput env (.thm d proof .partial_) := by intro h; cases h

theorem reject_offer_in_logical_env (env : Env) (offer : OfferMeta) :
    ¬ acceptsDeclInput env (.offer offer) := by intro h; cases h

theorem reject_reading_in_logical_env (env : Env) (reading : ReadingMeta) :
    ¬ acceptsDeclInput env (.reading reading) := by intro h; cases h

end DaoliUCIC
