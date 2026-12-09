-- Scope data supplied by the name/role resolver for the tri-surface fragment.
-- This module is appended to the closed SurfaceMachine declarations.
namespace SurfaceMachine
noncomputable section

inductive EntryMode where | ordinary | productive
inductive BinderName where | v0 | v1
inductive Voice where | agent | patient
inductive Role where | live | summary
inductive Scale where | n | m

structure ScopeRules where
  binder : BinderName
  ordinaryVoices : List Voice
  productiveVoices : List Voice
  secondRole : Role
  groupIff : Bool
  writtenScale : Option Scale

def voices (ctx : ScopeRules) : EntryMode → List Voice :=
  EntryMode.rec ctx.ordinaryVoices ctx.productiveVoices

def PR1 (ctx : ScopeRules) : Prop := ctx.binder = .v1
def PR2 (ctx : ScopeRules) (m : EntryMode) : Prop := voices ctx m = [.agent]
def PR3 (ctx : ScopeRules) : Prop := ctx.secondRole = .summary
def PR4 (ctx : ScopeRules) : Prop := ctx.groupIff = true
def PR5 (ctx : ScopeRules) : Prop := ctx.writtenScale = some .n

def fresh : BinderName → Bool := BinderName.rec false true
def onlyAgent : List Voice → Bool :=
  List.rec false (fun v tail _ => Voice.rec (List.rec true (fun _ _ _ => false) tail) false v)
def roleOK : Role → Bool := Role.rec false true
def scaleOK : Option Scale → Bool := Option.rec false (fun s => Scale.rec true false s)

def andFlag (a b : Bool) : Bool := Bool.rec false b a

def flags (a b c d e : Bool) : Bool := andFlag (andFlag (andFlag (andFlag a b) c) d) e

def scopeOK (ctx : ScopeRules) (mode : EntryMode) : Bool :=
  flags (fresh ctx.binder) (onlyAgent (voices ctx mode)) (roleOK ctx.secondRole)
    ctx.groupIff (scaleOK ctx.writtenScale)

theorem allFive (a b c d e : Bool) :
    a = true → b = true → c = true → d = true → e = true →
    flags a b c d e = true :=
  by
    intro ha hb hc hd he
    subst a
    subst b
    subst c
    subst d
    subst e
    rfl

theorem scopeOK_of (r : ScopeRules) (m : EntryMode) :
    PR1 r → PR2 r m → PR3 r → PR4 r → PR5 r → scopeOK r m = true :=
  fun a b c d e => allFive _ _ _ _ _
    (congrArg fresh a) (congrArg onlyAgent b) (congrArg roleOK c) d (congrArg scaleOK e)

def canonicalScope : ScopeRules := ⟨.v1, [.agent], [.agent], .summary, true, some .n⟩

end
end SurfaceMachine
