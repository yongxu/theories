import Dao.Core.Kernel.Observation

/-!
# Reading a Boolean answer from a finite list of cases

**Main theorem.** `extendIff`: adding a new case to a list with a valid reader still admits a valid reader if and only if the old reader already agrees on the new case or its observation was previously unseen.

The list fixes the scope of the result. Different cases may have the same
record, even when the records contain every available observation.
-/

set_option genInjectivity false

namespace Dao.Core.Kernel.FiniteReading

open Dao.Core.Kernel.Observation
universe u v w
variable {S : Type u} {O : Type v}

/-- A listed case carries its own membership even in the negative result. -/
abbrev Row (xs : List S) := {s // s ∈ xs}

-- List.mem_attach depends on propext and Quot.sound. Prove coverage directly.
private theorem covered (xs : List S) (s : Row xs) : s ∈ xs.attach := by
  have lift (l : List S) (p : S → Prop) (inc : ∀ x, x ∈ l → p x)
      (x : S) (h : x ∈ l) : (⟨x, inc x h⟩ : Subtype p) ∈ l.attachWith p inc := by
    induction l with
    | nil => cases h
    | cons a l ih =>
      cases h with
      | head => exact .head _
      | tail _ m => exact .tail _ (ih (fun z hz => inc z (.tail _ hz)) m)
  exact lift xs _ (fun _ h => h) s.val s.property

/-- A reader returns no answer if this observation was absent. -/
private def read [DecidableEq O] (see : S → O) (q : S → Bool) (z : O) : List S → Option Bool :=
  List.findSome? (fun x => if see x = z then some (q x) else none)

private theorem replay [DecidableEq O] (see : S → O) (q : S → Bool) (z : O) (b : Bool)
    (xs : List S) (hit : ∃ s, s ∈ xs ∧ see s = z)
    (same : ∀ s, s ∈ xs → see s = z → q s = b) : read see q z xs = some b := by
  induction xs with
  | nil =>
    obtain ⟨_, h, _⟩ := hit
    cases h
  | cons a xs ih =>
    rw [read, List.findSome?_cons]
    by_cases h : see a = z
    · rw [if_pos h]
      exact congrArg some (same a (.head _) h)
    · rw [if_neg h]
      apply ih _ (fun s hs => same s (.tail _ hs))
      obtain ⟨s, m, e⟩ := hit
      cases m with
      | head => exact False.elim (h e)
      | tail _ hs => exact ⟨s, hs, e⟩

private theorem unknown [DecidableEq O] (see : S → O) (q : S → Bool) (z : O)
    (xs : List S) (miss : ∀ s, s ∈ xs → see s ≠ z) : read see q z xs = none := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [read, List.findSome?_cons, if_neg (miss a (.head _))]
    exact ih (fun s hs => miss s (.tail _ hs))

/-- Both witnesses belong to the list. A successful reader abstains on unseen records. -/
inductive Answer (xs : List S) (see : S → O) (q : S → Bool) where
  | split (a b : Row xs) (indist : see a = see b) (yes : q a = true) (no : q b ≠ true)
  | rule (f : O → Option Bool) (ok : ∀ s : Row xs, f (see s) = some (q s))
      (outside : ∀ z, (∀ s : Row xs, see s ≠ z) → f z = none)

/-- Search for a conflict first. Without one, all matches give the same answer. -/
def solve [DecidableEq O] (xs : List S) (see : S → O) (q : S → Bool) : Answer xs see q :=
  match findFiberWitness (fun s : Row xs => see s) (fun s => q s = true)
      (fun _ => inferInstance) (fun _ _ => inferInstance) xs.attach xs.attach with
  | .inl ⟨(a, b), he, ht, hf⟩ => .split a b he ht hf
  | .inr ⟨keep⟩ => .rule (fun z => read see q z xs) (by
      intro s
      apply replay see q (see s) (q s) xs ⟨s.val, s.property, rfl⟩
      intro t mem e
      let r : Row xs := ⟨t, mem⟩
      have a : q t = true → q s = true := fun h => keep r (covered _ r) h s (covered _ s) e
      have b : q s = true → q t = true := fun h => keep s (covered _ s) h r (covered _ r) e.symm
      revert a b
      cases q t <;> cases q s
      · exact fun _ _ => rfl
      · exact fun _ h => h rfl
      · exact fun h _ => (h rfl).symm
      · exact fun _ _ => rfl)
      (fun z h => unknown see q z xs (fun s m => h ⟨s, m⟩))

/-- Keep every old case and add one. If the installed reader fails on it,
another reader can work exactly when the record was previously unseen.
The installed reader may have guessed on unseen records. -/
theorem extendIff [DecidableEq O] {xs : List S} {see : S → O} {q : S → Bool}
    {old : O → Option Bool} (ok : ∀ s : Row xs, old (see s) = some (q s)) (t : S) :
    (∃ f : O → Option Bool, ∀ s : Row (t :: xs), f (see s) = some (q s)) ↔
    old (see t) = some (q t) ∨ ∀ s : Row xs, see s ≠ see t := by
  constructor
  · rintro ⟨f, correct⟩
    by_cases right : old (see t) = some (q t)
    · exact .inl right
    · right
      intro s same
      apply right
      calc
        old (see t) = old (see s) := congrArg old same.symm
        _ = some (q s) := ok s
        _ = f (see s) := (correct ⟨s, .tail _ s.property⟩).symm
        _ = f (see t) := congrArg f same
        _ = some (q t) := correct ⟨t, .head _⟩
  · rintro (right | fresh)
    · refine ⟨old, ?_⟩
      rintro ⟨s, hs⟩
      cases hs with
      | head => exact right
      | tail _ mem => exact ok ⟨s, mem⟩
    · refine ⟨fun z => if z = see t then some (q t) else old z, ?_⟩
      rintro ⟨s, hs⟩
      cases hs with
      | head => exact if_pos rfl
      | tail _ mem => exact (if_neg (fresh ⟨s, mem⟩)).trans (ok ⟨s, mem⟩)

/-- The same two rows constrain every proposed extra message. -/
theorem mustSeparate {M : Type w} {xs : List S} {see : S → O} {q : S → Bool} {a b : Row xs}
    (indist : see a = see b) (yes : q a = true) (no : q b ≠ true)
    (msg : S → M) (d : O × M → Bool) (ok : ∀ s : Row xs, d (see s, msg s) = q s) :
    msg a ≠ msg b := by
  intro e
  have eq : (see a, msg a) = (see b, msg b) := Prod.ext indist e
  exact no ((ok b).symm.trans ((congrArg d eq.symm).trans ((ok a).trans yes)))

/-- A proposed message suffices iff it separates every conflict. The Boolean
default in the proof is irrelevant on listed records. Use `solve` to retain
the distinction between a negative answer and an unseen record. -/
theorem extraIff {M : Type w} [DecidableEq M] [DecidableEq O] (xs : List S)
    (see : S → O) (q : S → Bool) (msg : S → M) :
    (∃ d : O × M → Bool, ∀ s : Row xs, d (see s, msg s) = q s) ↔
    ∀ a b : Row xs, see a = see b → q a = true → q b ≠ true → msg a ≠ msg b := by
  constructor
  · rintro ⟨d, ok⟩ a b e t f
    exact mustSeparate (see := see) (q := q) (a := a) (b := b) e t f msg d ok
  · intro sep
    cases solve xs (fun s => (see s, msg s)) q with
    | split a b e ht hf =>
      exact False.elim (sep a b (congrArg Prod.fst e) ht hf (congrArg Prod.snd e))
    | rule f h _ =>
      exact ⟨fun z => (f z).getD false, fun s => congrArg (fun x => x.getD false) (h s)⟩

end Dao.Core.Kernel.FiniteReading
