-- Appended after the trie machine, scope rules, and exact UTF-8 spelling table.
namespace SurfaceMachine
noncomputable section

structure Scope where
  rules : ScopeRules
  dialect : Surface → Dictionary

inductive Ty where | prop | number

def typeFits : Option Ty → Bool := Option.rec true (Ty.rec true false)

def inScope (e : Expr) : Bool → Bool :=
  Expr.rec (fun a => Atom.rec (fun _ => true) (fun _ => true) (fun b => b)
      (fun _ => true) (fun _ => true) (fun _ => true) a)
    (fun u _ valid => Unary.rec valid (fun _ => valid true) u)
    (fun _ _ left right b => andFlag (left b) (right b)) e

-- The grammar has no redundant grouping node. All its values are normal
-- forms; the nearest bound variable is checked against its binder below.
inductive WithinDepth : Nat → Expr → Prop where
  | leaf (remaining : Nat) (a : Atom) : WithinDepth (Nat.succ remaining) (.leaf a)
  | unary (remaining : Nat) (u : Unary) (a : Expr) : WithinDepth remaining a →
      WithinDepth (Nat.succ remaining) (.unary u a)
  | iff (remaining : Nat) (a b : Expr) : WithinDepth remaining a → WithinDepth remaining b →
      WithinDepth (Nat.succ remaining) (.iff a b)

def plus (a b : Nat) : Nat := Nat.rec b (fun _ n => Nat.succ n) a

def tokenCount : Expr → Nat :=
  Expr.rec (Atom.rec 1 1 1 10 10 8)
    (fun u _ n => plus (Unary.rec 3 7 u) n)
    (fun _ _ a b => plus 3 (plus a b))

def bitCount : Bits → Nat := Bits.rec 0 (fun _ => Nat.succ) (fun _ => Nat.succ)

def twoPower (n : Nat) : Nat := Nat.rec 1 (fun _ x => plus x x) n

def Legal (g : ScopeRules) (m : EntryMode) : Prop :=
  PR1 g ∧ PR2 g m ∧ PR3 g ∧ PR4 g ∧ PR5 g

def Limits (g : Scope) (e : Expr) : Prop :=
  WithinDepth (twoPower 8) e ∧ Nat.le (tokenCount e) (twoPower 16) ∧
    ∀ s, Nat.le (bitCount (outputBits s (g.dialect s) e)) (twoPower 23)

-- Per-terminal prefix-code specification. No whole-expression print or
-- parse judgment occurs here. The three actual tables have checked routes.
def ExactVocabulary (g : Scope) : Prop :=
  ∀ s u, dictionaryWord (g.dialect s) u = physicalSpelling s u

def CanonicalRepresentable (g : Scope) (m : EntryMode) (ty : Option Ty) (e : Expr) : Prop :=
  Legal g.rules m ∧ (typeFits ty = true ∧ inScope e false = true) ∧ Limits g e ∧ ExactVocabulary g

def guardResult {A : Type} (b : Bool) (r : Result A) : Result A :=
  Bool.rec Result.error r b
theorem guard_true {A : Type} (b : Bool) (r : Result A) (h : b = true) :
    guardResult b r = r := h ▸ rfl

def checked (ty : Option Ty) : Result Expr → Result Expr :=
  Result.rec (fun e => guardResult (typeFits ty) (guardResult (inScope e false) (.ok e))) .error

def print_S (s : Surface) (g : Scope) (m : EntryMode) (e : Expr) : Result Bits :=
  guardResult (scopeOK g.rules m) (.ok (outputBits s (g.dialect s) e))

def parse_S (s : Surface) (g : Scope) (m : EntryMode) (ty : Option Ty)
    (f : Fuel) (bits : Bits) : Result Expr :=
  guardResult (scopeOK g.rules m) (checked ty (parser (g.dialect s) f bits))

theorem tri_surface_roundtrip_total (s : Surface) (g : Scope) (m : EntryMode)
    (ty : Option Ty) (e : Expr) (h : CanonicalRepresentable g m ty e) :
    ∃ bits, print_S s g m e = .ok bits ∧ parse_S s g m ty (fuel_bound bits) bits = .ok e :=
  let b := outputBits s (g.dialect s) e
  let ok := scopeOK_of g.rules m h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2.1 h.1.2.2.2.2
  ⟨b, guard_true _ _ ok, Eq.trans (guard_true _ _ ok)
    (Eq.trans (congrArg (checked ty) (read_output s (g.dialect s) e))
      (Eq.trans (guard_true _ _ h.2.1.1) (guard_true _ _ h.2.1.2)))⟩

end
end SurfaceMachine
