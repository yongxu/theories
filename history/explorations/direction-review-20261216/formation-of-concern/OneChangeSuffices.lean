import SkippingActions
import Mathlib.Data.Fintype.Card

/-! Necessary and sufficient, from the *same* starting state. No
monotonicity in surplus material. The only optional changes allowed
are effects of actions that would otherwise leave the state alone.
All other actions need not be monotone, reversible or independent. -/
set_option autoImplicit false
namespace Concern.Arrangements.Optional
open Function
variable {S A : Type*}

/-- Any deterministic rule for whether to exercise the extra effect. -/
def use (base extra : S → A → S) (r : S → A → Bool) (s : S) (a : A) :=
  if r s a then extra s a else base s a

/-- Every action in this script changes the state under the base law. -/
def moves (base : S → A → S) (s : S) : List A → Prop
  | [] => True
  | a::l => base s a ≠ s ∧ moves base (base s a) l

theorem shorten (base : S → A → S) (s : S) (l : List A) :
    ∃ k, List.Sublist k l ∧ moves base s k ∧ follow base s k = follow base s l := by
  induction l generalizing s with
  | nil => exact ⟨[],.slnil,trivial,rfl⟩
  | cons a l ih =>
    by_cases same : base s a = s
    · obtain ⟨k,sub,go,eq⟩ := ih s
      exact ⟨k,.cons _ sub,go,by rw [eq,follow,same]⟩
    · obtain ⟨k,sub,go,eq⟩ := ih (base s a)
      exact ⟨a::k,.cons_cons _ sub,⟨same,go⟩,eq⟩

variable {base extra : S → A → S}

theorem unchanged (idle : ∀ s a, extra s a ≠ base s a → base s a = s)
    (r : S → A → Bool) {s : S} {l : List A} (ok : moves base s l) :
    follow (use base extra r) s l = follow base s l := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    have eq : extra s a = base s a := by
      by_contra diff
      exact ok.1 (idle s a diff)
    rw [follow,follow, use,eq,ite_self]
    exact ih ok.2

/-- One script for all the rules. R compares the desired end state
on the left to a substitute on the right. -/
def uniform (base extra : S → A → S) (R : S → S → Prop) :=
  ∀ s (r : S → A → Bool) (l : List A), ∃ k : List A, k.length ≤ l.length ∧
    ∀ t : S → A → Bool, R (follow (use base extra r) s l) (follow (use base extra t) s k)

/-- Only test a single optional change followed by a sequence of
non-idle *base* actions. No quantification over alternative policies. -/
def oneChange (base extra : S → A → S) (R : S → S → Prop) :=
  ∀ s a, extra s a ≠ base s a → ∀ l, moves base (extra s a) l →
    ∃ k : List A, k.length ≤ l.length + 1 ∧ R (follow base (extra s a) l) (follow base s k)

theorem uniform_iff (idle : ∀ s a, extra s a ≠ base s a → base s a = s)
    (R : S → S → Prop) (refl : ∀ s, R s s)
    (tr : ∀ s t u, R s t → R t u → R s u) :
    uniform base extra R ↔ oneChange base extra R := by
  let yes : S → A → Bool := fun _ _ => true
  let no : S → A → Bool := fun _ _ => false
  constructor
  · intro all s a _ l move
    obtain ⟨k,cost,ok⟩ := all s yes (a::l)
    have hit : use base extra yes s a = extra s a := rfl
    have none : use base extra no = base := rfl
    have res := ok no
    rw [follow,hit,unchanged idle yes move,none] at res
    exact ⟨k,cost,res⟩
  · intro one s r l
    have transfer (s : S) (l : List A) :
        ∃ k : List A, k.length ≤ l.length ∧
          R (follow (use base extra r) s l) (follow base s k) := by
      induction l generalizing s with
      | nil => exact ⟨[],le_rfl,refl s⟩
      | cons a l ih =>
        rw [follow]
        obtain ⟨k,cost,ok⟩ := ih (use base extra r s a)
        by_cases eq : use base extra r s a = base s a
        · rw [eq] at ok ⊢
          exact ⟨a::k,Nat.succ_le_succ cost,ok⟩
        have diff : extra s a ≠ base s a := fun e => eq (by simp [use,e])
        have act : use base extra r s a = extra s a := by
          unfold use at *
          split <;> simp_all
        rw [act] at ok ⊢
        obtain ⟨sub,hsub,proper,same⟩ := shorten base (extra s a) k
        obtain ⟨m,cheap,later⟩ := one s a diff sub proper
        rw [same] at later
        exact ⟨m,cheap.trans (Nat.succ_le_succ (hsub.length_le.trans cost)),tr _ _ _ ok later⟩
    obtain ⟨k,cost,ok⟩ := transfer s l
    obtain ⟨sub,hsub,proper,same⟩ := shorten base s k
    exact ⟨sub,hsub.length_le.trans cost,fun t => by rw [unchanged idle t proper,same]; exact ok⟩

/-- For finitely many kinds of material, the productive suffix in the
test has bounded length whenever base steps never lose material. -/
theorem length_bound {X : Type*} [Fintype X]
    {grow : Finset X → A → Finset X} (inc : ∀ s a, s ⊆ grow s a)
    {s : Finset X} {l : List A} (h : moves grow s l) :
    s.card + l.length ≤ Fintype.card X := by
  induction l generalizing s with
  | nil => simpa using s.card_le_univ
  | cons a l ih =>
    have strict := Finset.card_lt_card
      (show s ⊂ grow s a from ⟨inc _ _, fun sub => h.1 (Finset.Subset.antisymm sub (inc _ _))⟩)
    have rest := ih h.2
    rw [List.length_cons]
    omega

end Concern.Arrangements.Optional
