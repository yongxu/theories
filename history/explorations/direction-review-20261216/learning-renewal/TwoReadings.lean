import Dao.Core.Continuation

/-!
The very same finite word can be read as a history from one start or
used as an operation after a different history. In both roles we test the
questions after every finite continuation, including the empty one.
The carrier and the operations are given. No parser or learner is assumed.
-/
namespace TwoReadings

open Dao.Core.Continuation

variable {S A C : Type} (step : S → A → S) (ask : C → S → Prop) (s : S)

/-- Compare what is left by two histories. -/
def asRecord (u v : List A) : Prop := Same step ask (u.foldl step s) (v.foldl step s)

/-- Compare the same words as operations at *every reachable* starting point. -/
def asRule (u v : List A) : Prop := ∀ p : List A, asRecord step ask s (p ++ u) (p ++ v)

/-- Can the distinctions made for histories be used unchanged for operations? -/
def reusable : Prop := ∀ u v, asRecord step ask s u v → asRule step ask s u v

/-- Use the very same test on words as states. The question now includes a
continuation, and a step adds one earlier action. This keeps the two contexts
independent of one another and does not add unreachable starting states. -/
theorem sameOnWords (u v : List A) :
    asRule step ask s u v ↔ Same (fun (w : List A) a => a :: w)
      (fun k w => after step ask k (w.foldl step s)) u v := by
  constructor
  · refine sameOfClosed (asRule step ask s) (fun _ _ e => e []) ?_ u v
    intro x y e a p
    simpa only [List.append_assoc, List.singleton_append] using e (p ++ [a])
  · intro e p
    have aux : Same (fun (w : List A) b => b :: w)
        (fun k w => after step ask k (w.foldl step s)) (p ++ u) (p ++ v) := by
      induction p with
      | nil => exact e
      | cons b p ih => exact sameStep ih b
    exact fun k => aux ([], k)

private theorem follow {x y : S} (h : Same step ask x y) (w : List A) :
    Same step ask (w.foldl step x) (w.foldl step y) := by
  induction w generalizing x y with
  | nil => exact h
  | cons a w ih => exact ih (sameStep h a)

private theorem append {u v : List A} (h : asRecord step ask s u v) (w : List A) :
    asRecord step ask s (u ++ w) (v ++ w) := by
  unfold asRecord
  rw [List.foldl_append, List.foldl_append]
  exact follow step ask h w

/-- It suffices to prepend one action, at *every* pair of equivalent histories. -/
theorem reusableIff :
    reusable step ask s ↔
      ∀ u v, asRecord step ask s u v → ∀ a, asRecord step ask s (a :: u) (a :: v) := by
  refine ⟨fun h u v e a => h u v e [a], ?_⟩
  intro h u v e p
  induction p with
  | nil => exact e
  | cons a p ih => exact h _ _ ih a

/-- Names can themselves be composed, in the order in which the words run.
The equality of names must match R exactly. No choice of physical representation or
algorithm for recognizing equivalence is implied. -/
def composable {A : Type} (R : List A → List A → Prop) : Prop :=
  ∃ (N : Type) (name : List A → N) (join : N → N → N),
    (∀ u v, name u = name v ↔ R u v) ∧
    (∀ u v, join (name u) (name v) = name (u ++ v))

private theorem nameBy {A : Type} {R : List A → List A → Prop} (equiv : Equivalence R)
    (congr : ∀ u v x y, R u x → R v y → R (u ++ v) (x ++ y)) : composable R := by
  let E : Setoid (List A) := ⟨R, equiv⟩
  let name := Quotient.mk E
  let join := Quotient.lift₂ (s₁ := E) (s₂ := E) (fun u v => name (u ++ v))
    (fun u v x y h k => Quotient.sound (congr u v x y h k))
  exact ⟨Quotient E, name, join, fun _ _ => ⟨Quotient.exact, fun h => Quotient.sound (s := E) h⟩,
    fun _ _ => rfl⟩

/-- Two history names determine the name of their concatenation precisely
when a word can be used from either side of the join. -/
theorem composeIff : composable (asRecord step ask s) ↔ reusable step ask s := by
  constructor
  · rintro ⟨N, name, join, eq, act⟩ u v h p
    apply (eq _ _).mp
    rw [← act, ← act, (eq _ _).mpr h]
  · intro h
    refine nameBy ⟨fun _ _ => Iff.rfl, fun e k => (e k).symm,
      fun e f k => (e k).trans (f k)⟩ ?_
    intro u v x y a b k
    exact (append step ask s a v k).trans (h v y b x k)

/-- Retaining exactly the distinctions of use gives a composable name,
even when the history names alone fail. -/
theorem ruleNames : composable (asRule step ask s) := by
  refine nameBy ⟨fun _ _ _ => Iff.rfl, fun e p k => (e p k).symm,
    fun e f p k => (e p k).trans (f p k)⟩ ?_
  intro u v x y a b p
  rw [← List.append_assoc, ← List.append_assoc]
  exact fun k => (append step ask s (a p) v k).trans (b (p ++ x) k)

/-- Any composable naming that still answers today's questions must
distinguish all operations distinguished by some pair of contexts. -/
theorem needed {N : Type} (name : List A → N) (join : N → N → N)
    (act : ∀ u v, join (name u) (name v) = name (u ++ v))
    (read : ∀ u v, name u = name v → ∀ c, ask c (u.foldl step s) ↔ ask c (v.foldl step s))
    (u v : List A) (h : name u = name v) : asRule step ask s u v := by
  rintro p ⟨w, c⟩
  have e : name ((p ++ u) ++ w) = name ((p ++ v) ++ w) := by
    simp only [← act, h]
  simpa only [List.foldl_append] using read _ _ e c

/-- One name is both a possible input and, by right composition, an
operation on the same names. The empty history distinguishes different
operators. The claim is only about names actually produced by words. -/
theorem nameIffAction {A N : Type} (name : List A → N) (join : N → N → N)
    (act : ∀ u v, join (name u) (name v) = name (u ++ v)) (u v : List A) :
    name u = name v ↔ ∀ p, join (name p) (name u) = join (name p) (name v) := by
  refine ⟨fun h p => congrArg (join (name p)) h, fun h => ?_⟩
  simpa only [act, List.nil_append] using h []

/-- A sufficient condition for reusing history names. Swaps need only preserve answers
on the invariant part, including under subsequent actions. -/
theorem reusableOfSwapOn (P : S → Prop) (hs : P s) (closed : ∀ t a, P t → P (step t a))
    (h : ∀ t a b, P t → Same step ask (step (step t a) b) (step (step t b) a)) :
    reusable step ask s := by
  have slide (t : S) (ht : P t) (a : A) (w : List A) :
      Same step ask (w.foldl step (step t a)) (step (w.foldl step t) a) := by
    induction w generalizing t with
    | nil => exact fun _ => Iff.rfl
    | cons b w ih =>
      exact fun k => (follow step ask (h t a b ht) w k).trans
        (ih (step t b) (closed t b ht) k)
  apply (reusableIff step ask s).mpr
  exact fun u v e a k => (slide s hs a u k).trans
    ((sameStep e a k).trans (slide s hs a v k).symm)

#print axioms sameOnWords
#print axioms reusableIff
#print axioms composeIff
#print axioms ruleNames
#print axioms needed
#print axioms nameIffAction
#print axioms reusableOfSwapOn

end TwoReadings
