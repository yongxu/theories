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

-- Per-terminal prefix-code specification. No whole-expression print or
-- parse judgment occurs here. The three actual tables have checked routes.
def ExactVocabulary (g : Scope) : Prop :=
  ∀ s u, dictionaryWord (g.dialect s) u = physicalSpelling s u

def guardResult {A : Type} (b : Bool) (r : Result A) : Result A :=
  Bool.rec Result.error r b
theorem guard_true {A : Type} (b : Bool) (r : Result A) (h : b = true) :
    guardResult b r = r := h ▸ rfl

theorem both_yes (a b : Bool) (ha : a = true) (hb : b = true) : andFlag a b = true := by
  rw [ha, hb]
  rfl

def fitsNat : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ step => Nat.rec false (fun n _ => step n))

theorem fits_of_le (n m : Nat) (h : n ≤ m) : fitsNat n m = true := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ m => exact ih _ (Nat.le_of_succ_le_succ h)

def depthFits : Expr → Nat → Bool :=
  Expr.rec (fun _ => Nat.rec false (fun _ _ => true))
    (fun _ _ f => Nat.rec false (fun n _ => f n))
    (fun _ _ l r => Nat.rec false (fun n _ => andFlag (l n) (r n)))

theorem depthFits_of {n : Nat} {e : Expr} (h : WithinDepth n e) : depthFits e n = true := by
  induction h with
  | leaf => rfl
  | unary _ _ _ _ ih => exact ih
  | iff _ _ _ _ _ l r => exact both_yes _ _ l r

def sameBits : Bits → Bits → Bool :=
  Bits.rec (motive := fun _ => Bits → Bool)
    (Bits.rec true (fun _ _ => false) (fun _ _ => false))
    (fun _ rest => Bits.rec false (fun r _ => rest r) (fun _ _ => false))
    (fun _ rest => Bits.rec false (fun _ _ => false) (fun r _ => rest r))

theorem sameBits_refl (b : Bits) : sameBits b b = true :=
  Bits.rec (motive := fun b => sameBits b b = true) rfl (fun _ ih => ih) (fun _ ih => ih) b

def terminals : List UnitText :=
  [.atom .p, .atom .globalV0, .atom .localVar, .atom .agent, .atom .exactSummary, .atom .leN,
   .start .math .neg, .start .math .quant, .start .zh .neg, .start .zh .quant,
   .start .ascii .neg, .start .ascii .quant, .openIff, .iffOp .math, .iffOp .zh, .iffOp .ascii, .close, .bad]

def every (p : UnitText → Bool) : List UnitText → Bool :=
  List.rec true (fun u _ rest => andFlag (p u) rest)

theorem every_of (p : UnitText → Bool) (h : ∀ u, p u = true) (xs : List UnitText) : every p xs = true :=
  List.rec (motive := fun xs => every p xs = true) rfl
    (fun u _ ih => both_yes _ _ (h u) ih) xs

def vocabOK (g : Scope) (s : Surface) :=
  every (fun u => sameBits (dictionaryWord (g.dialect s) u) (physicalSpelling s u)) terminals

theorem vocabOK_of (g : Scope) (s : Surface) (h : ExactVocabulary g) : vocabOK g s = true :=
  every_of _ (fun u => (h s u).symm ▸ sameBits_refl (physicalSpelling s u)) terminals

def treeOK (e : Expr) := andFlag (depthFits e (twoPower 8)) (fitsNat (tokenCount e) (twoPower 16))
def bitsOK (b : Bits) := fitsNat (bitCount b) (twoPower 23)

def Limits (g : Scope) (e : Expr) : Prop :=
  depthFits e (twoPower 8) = true ∧ fitsNat (tokenCount e) (twoPower 16) = true ∧
    ∀ s, bitsOK (outputBits s (g.dialect s) e) = true

def CanonicalRepresentable (g : Scope) (m : EntryMode) (ty : Option Ty) (e : Expr) : Prop :=
  Legal g.rules m ∧ (typeFits ty = true ∧ inScope e false = true) ∧ Limits g e ∧ ExactVocabulary g

theorem treeOK_of (g : Scope) (e : Expr) (h : Limits g e) : treeOK e = true := by
  unfold treeOK
  rw [h.1, h.2.1]
  rfl

def checked (ty : Option Ty) : Result Expr → Result Expr :=
  Result.rec (fun e => guardResult (treeOK e) (guardResult (typeFits ty) (guardResult (inScope e false) (.ok e)))) .error

def print_S (s : Surface) (g : Scope) (m : EntryMode) (e : Expr) : Result Bits :=
  let b := outputBits s (g.dialect s) e
  guardResult (scopeOK g.rules m) (guardResult (vocabOK g s)
    (guardResult (treeOK e) (guardResult (bitsOK b) (.ok b))))

def parse_S (s : Surface) (g : Scope) (m : EntryMode) (ty : Option Ty)
    (f : Fuel) (bits : Bits) : Result Expr :=
  guardResult (scopeOK g.rules m) (guardResult (vocabOK g s)
    (guardResult (bitsOK bits) (checked ty (parser (g.dialect s) f bits))))

-- Negative controls exercise the public entry points independently of the round trip.
example (g : Scope) (s : Surface) (m : EntryMode) (e : Expr) (bad : vocabOK g s = false) :
    print_S s g m e = .error := by
  unfold print_S
  rw [bad]
  cases scopeOK g.rules m <;> rfl

example (g : Scope) (s : Surface) (m : EntryMode) (t : Option Ty) (f : Fuel) (b : Bits)
    (bad : bitsOK b = false) : parse_S s g m t f b = .error := by
  unfold parse_S
  rw [bad]
  cases scopeOK g.rules m <;> cases vocabOK g s <;> rfl

example (g : Scope) (s : Surface) (m : EntryMode) (e : Expr) (bad : treeOK e = false) :
    print_S s g m e = .error := by
  unfold print_S
  rw [bad]
  cases scopeOK g.rules m <;> cases vocabOK g s <;> rfl

example (g : Scope) (s : Surface) (m : EntryMode) (t : Option Ty) (f : Fuel) (b : Bits)
    (bad : vocabOK g s = false) : parse_S s g m t f b = .error := by
  unfold parse_S
  rw [bad]
  cases scopeOK g.rules m <;> rfl

theorem print_ok (s : Surface) (g : Scope) (m : EntryMode) (e : Expr)
    (scope : scopeOK g.rules m = true) (lim : Limits g e) (vocab : ExactVocabulary g) :
    print_S s g m e = .ok (outputBits s (g.dialect s) e) := by
  unfold print_S
  rw [guard_true _ _ scope, guard_true _ _ (vocabOK_of _ _ vocab),
      guard_true _ _ (treeOK_of _ _ lim), guard_true _ _ (lim.2.2 s)]

theorem parse_ok (s : Surface) (g : Scope) (m : EntryMode) (ty : Option Ty) (e : Expr)
    (scope : scopeOK g.rules m = true) (lim : Limits g e) (vocab : ExactVocabulary g)
    (tf : typeFits ty = true) (closed : inScope e false = true) :
    let b := outputBits s (g.dialect s) e
    parse_S s g m ty (fuel_bound b) b = .ok e := by
  dsimp only
  unfold parse_S
  rw [guard_true _ _ scope, guard_true _ _ (vocabOK_of _ _ vocab),
      guard_true _ _ (lim.2.2 s), read_output]
  exact Eq.trans (guard_true _ _ (treeOK_of _ _ lim))
    (Eq.trans (guard_true _ _ tf) (guard_true _ _ closed))

theorem tri_surface_roundtrip_total (s : Surface) (g : Scope) (m : EntryMode)
    (ty : Option Ty) (e : Expr) (h : CanonicalRepresentable g m ty e) :
    ∃ bits, print_S s g m e = .ok bits ∧ parse_S s g m ty (fuel_bound bits) bits = .ok e :=
  let ok := scopeOK_of g.rules m h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2.1 h.1.2.2.2.2
  ⟨_, print_ok s g m e ok h.2.2.1 h.2.2.2, parse_ok s g m ty e ok h.2.2.1 h.2.2.2 h.2.1.1 h.2.1.2⟩

end
end SurfaceMachine
