/-!
Finite experiments. The alphabet is public and exhaustive. Neither an ordering
without repeats nor a nonempty alphabet is needed. Elementary list facts are
proved directly to keep the dependency audit free of logical axioms.
-/
namespace Seed

variable {A B : Type}

theorem assoc (x y z : List A) : (x ++ y) ++ z = x ++ (y ++ z) := by
  induction x with
  | nil => rfl
  | cons a x h => exact congrArg (a :: ·) h

theorem appNil (x : List A) : x ++ [] = x := by
  induction x with
  | nil => rfl
  | cons a x h => exact congrArg (a :: ·) h

theorem len (x y : List A) : (x ++ y).length = x.length + y.length := by
  induction x with
  | nil => exact (Nat.zero_add _).symm
  | cons a x h => exact (congrArg Nat.succ h).trans (Nat.succ_add ..).symm

theorem fold {S : Type} (step : S → A → S) (s : S) (x y : List A) :
    (x ++ y).foldl step s = y.foldl step (x.foldl step s) := by
  induction x generalizing s with
  | nil => rfl
  | cons a x h => exact h (step s a)

theorem snocInduct (P : List A → Prop) (start : P [])
    (step : ∀ x a, P x → P (x ++ [a])) (w : List A) : P w := by
  have aux (x u : List A) (h : P x) : P (x ++ u) := by
    induction u generalizing x with
    | nil => rw [appNil]; exact h
    | cons a u ih => exact assoc x [a] u ▸ ih (x ++ [a]) (step x a h)
  exact aux [] w start

theorem memCons {x y : A} {l : List A} : x ∈ y :: l ↔ x = y ∨ x ∈ l := by
  constructor
  · intro h
    cases h with
    | head => exact .inl rfl
    | tail _ t => exact .inr t
  · rintro (rfl | h)
    · exact .head _
    · exact .tail _ h

theorem memApp {a : A} {x y : List A} : a ∈ x ++ y ↔ a ∈ x ∨ a ∈ y := by
  induction x with
  | nil =>
    refine ⟨fun h => .inr h, ?_⟩
    rintro (h | h)
    · cases h
    · exact h
  | cons b x ih =>
    refine ⟨fun h => ?_, ?_⟩
    · rcases memCons.mp h with rfl | t
      · exact .inl (.head _)
      · rcases ih.mp t with z | z
        · exact .inl (.tail _ z)
        · exact .inr z
    · rintro (h | h)
      · rcases memCons.mp h with rfl | t
        · exact .head _
        · exact .tail _ (ih.mpr (.inl t))
      · exact .tail _ (ih.mpr (.inr h))

theorem memMap {y : B} {l : List A} {f : A → B} :
    y ∈ l.map f ↔ ∃ x, x ∈ l ∧ f x = y := by
  induction l with
  | nil =>
    refine ⟨fun h => (by cases h), ?_⟩
    rintro ⟨_, h, _⟩
    cases h
  | cons a l ih =>
    constructor
    · intro h
      rcases memCons.mp h with e | t
      · exact ⟨a, .head _, e.symm⟩
      · obtain ⟨x, m, r⟩ := ih.mp t
        exact ⟨x, .tail _ m, r⟩
    · rintro ⟨x, m, rfl⟩
      rcases memCons.mp m with rfl | t
      · exact .head _
      · exact .tail _ (ih.mpr ⟨x, t, rfl⟩)

theorem memFlat {y : B} {l : List A} {f : A → List B} :
    y ∈ l.flatMap f ↔ ∃ x, x ∈ l ∧ y ∈ f x := by
  induction l with
  | nil =>
    refine ⟨fun h => (by cases h), ?_⟩
    rintro ⟨_, h, _⟩
    cases h
  | cons a l ih =>
    constructor
    · intro h
      rcases (memApp (x := f a) (y := l.flatMap f)).mp h with m | t
      · exact ⟨a, .head _, m⟩
      · obtain ⟨x, mx, m⟩ := ih.mp t
        exact ⟨x, .tail _ mx, m⟩
    · rintro ⟨x, m, r⟩
      apply (memApp (x := f a) (y := l.flatMap f)).mpr
      rcases memCons.mp m with rfl | t
      · exact .inl r
      · exact .inr (ih.mpr ⟨x, t, r⟩)

/-- Return a witness, not just a yes/no verdict. -/
def search (P : A → Prop) [DecidablePred P] : List A → Option A
  | [] => none
  | x :: l => if P x then some x else search P l

theorem found {P : A → Prop} [DecidablePred P] {l : List A} {x : A}
    (e : search P l = some x) : x ∈ l ∧ P x := by
  induction l with
  | nil => cases e
  | cons a l ih =>
    rw [search] at e
    by_cases h : P a
    · rw [if_pos h] at e
      cases e
      exact ⟨.head _, h⟩
    · rw [if_neg h] at e
      exact ⟨.tail _ (ih e).1, (ih e).2⟩

theorem missed {P : A → Prop} [DecidablePred P] {l : List A}
    (e : search P l = none) (x : A) (m : x ∈ l) : ¬P x := by
  induction l with
  | nil => cases m
  | cons a l ih =>
    rw [search] at e
    by_cases h : P a
    · rw [if_pos h] at e
      cases e
    · rw [if_neg h] at e
      rcases memCons.mp m with rfl | t
      · exact h
      · exact ih e t

theorem searchEq (P Q : A → Prop) [DecidablePred P] [DecidablePred Q]
    (l : List A) (e : ∀ a, a ∈ l → (P a ↔ Q a)) :
    search P l = search Q l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [search, search]
    have ha := e a (.head _)
    by_cases h : P a
    · rw [if_pos h, if_pos (ha.mp h)]
    · rw [if_neg h, if_neg (fun q => h (ha.mpr q))]
      exact ih (fun b m => e b (.tail _ m))

structure Alphabet (A : Type) where
  letters : List A
  covers : ∀ a, a ∈ letters

/-- All words of length at most n, including the empty experiment. -/
def words (abc : Alphabet A) : Nat → List (List A)
  | 0 => [[]]
  | n+1 => [] :: abc.letters.flatMap (fun a => (words abc n).map (a :: ·))

theorem listed (abc : Alphabet A) (n : Nat) (w : List A) :
    w ∈ words abc n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => exact ⟨fun _ => Nat.le_refl _, fun _ => .head _⟩
    | cons a w =>
      constructor
      · intro m
        rcases memCons.mp m with h | h <;> cases h
      · intro h; cases h
  | succ n ih =>
    cases w with
    | nil => exact ⟨fun _ => Nat.zero_le _, fun _ => .head _⟩
    | cons a w =>
      rw [words]
      constructor
      · intro m
        rcases memCons.mp m with h | t
        · cases h
        obtain ⟨b, _, r⟩ := memFlat.mp t
        obtain ⟨v, mv, e⟩ := memMap.mp r
        cases e
        exact Nat.succ_le_succ ((ih _).mp mv)
      · intro h
        exact .tail _ (memFlat.mpr ⟨a, abc.covers a,
          memMap.mpr ⟨w, (ih w).mpr (Nat.le_of_succ_le_succ h), rfl⟩⟩)

def tests (abc : Alphabet A) : Nat → List (List A)
  | 0 => []
  | n + 1 => words abc n

theorem tested (abc : Alphabet A) (n : Nat) (w : List A) :
    w ∈ tests abc n ↔ w.length < n := by
  cases n with
  | zero => exact ⟨fun h => (by cases h), fun h => by cases h⟩
  | succ n =>
    exact ⟨fun m => Nat.succ_le_succ ((listed abc n w).mp m),
      fun h => (listed abc n w).mpr (Nat.le_of_succ_le_succ h)⟩

end Seed
