import SeedHandoff

/-!
A single run, no reset. At each node the learner can only choose the next
word. The interpreter appends that word permanently before giving one answer.
The target is the law AT THE END, not the law at the lost starting point.
-/
namespace Seed

variable {A O R X : Type}

/-- The syntax makes restarting or inspecting the hidden source unavailable. -/
inductive Session (A O R : Type) where
  | finish (r : R)
  | probe (w : List A) (next : O → Session A O R)

def Session.run (f : List A → O) (s : List A) : Session A O R → List A × R
  | .finish result => (s,result)
  | .probe w next => run f (s ++ w) (next (f (s ++ w)))

/-- Per-experiment depth and number of trials. -/
def Session.Bounded (d : Nat) : Nat → Session A O R → Prop
  | _, .finish _ => True
  | 0, .probe _ _ => False
  | i+1, .probe w next => w.length ≤ d ∧ ∀ o, Bounded d i (next o)

theorem Session.extendsStart (f : List A → O) (s : List A) (c : Session A O R) :
    ∃ w, (c.run f s).1 = s ++ w := by
  induction c generalizing s with
  | finish _ => exact ⟨[], (appNil _).symm⟩
  | probe p next ih =>
    obtain ⟨w,e⟩ := ih (f (s ++ p)) (s ++ p)
    exact ⟨p ++ w, e.trans (assoc s p w)⟩

theorem Session.cost {d n : Nat} {c : Session A O R} (h : Bounded d n c)
    (f : List A → O) (s : List A) :
    (c.run f s).1.length ≤ s.length + d*n := by
  induction c generalizing s n with
  | finish _ => exact Nat.le_add_right _ _
  | probe p next ih =>
    cases n with
    | zero => exact False.elim h
    | succ n =>
      have b := ih _ (h.2 (f (s ++ p))) (s ++ p)
      rw [len, Nat.add_assoc, Nat.add_comm p.length] at b
      exact Nat.le_trans b (Nat.add_le_add_left (Nat.add_le_add_left h.1 (d*n)) _)

/-- Exhaustive finite hypotheses about the table. Most need not be valid
worlds. No possible transition functions are provided. -/
def colourings (colours : Alphabet O) : List (List A) → List (List (List A × O))
  | [] => [[]]
  | p :: l => colours.letters.flatMap fun o =>
    (colourings colours l).map (fun table => (p,o) :: table)

theorem colouring (colours : Alphabet O) (f : List A → O) (l : List (List A)) :
    l.map (fun p => (p,f p)) ∈ colourings colours l := by
  induction l with
  | nil => exact .head _
  | cons p l ih =>
    exact memFlat.mpr ⟨f p,colours.covers _,memMap.mpr ⟨_,ih,rfl⟩⟩

def hypotheses (abc : Alphabet A) (colours : Alphabet O) (k : Nat) (initial : O) :=
  (colourings colours (words abc (k+k))).map fun rows => Book.mk initial rows

theorem includesTruth (abc : Alphabet A) (colours : Alphabet O) (k : Nat) (f : List A → O) :
    record abc k f ∈ hypotheses abc colours k (f []) :=
  memMap.mpr ⟨_, colouring colours f _, rfl⟩

/-- Remove inconsistent predictions while keeping every consistent one. -/
def keep (P : X → Prop) [DecidablePred P] : List X → List X
  | [] => []
  | x :: xs => if P x then x :: keep P xs else keep P xs

theorem kept {P : X → Prop} [DecidablePred P] {x : X} {l : List X}
    (m : x ∈ l) (h : P x) : x ∈ keep P l := by
  induction l with
  | nil => cases m
  | cons y l ih =>
    rw [keep]
    rcases memCons.mp m with rfl | t
    · rw [if_pos h]; exact .head _
    · by_cases hy : P y
      · rw [if_pos hy]; exact .tail _ (ih t)
      · rw [if_neg hy]; exact ih t

theorem notMore (P : X → Prop) [DecidablePred P] (l : List X) :
    (keep P l).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons y l ih =>
    rw [keep]
    by_cases hy : P y
    · rw [if_pos hy]; exact Nat.succ_le_succ ih
    · rw [if_neg hy]; exact Nat.le_succ_of_le ih

theorem fewer {P : X → Prop} [DecidablePred P] {x : X} {l : List X}
    (m : x ∈ l) (h : ¬ P x) : (keep P l).length < l.length := by
  induction l with
  | nil => cases m
  | cons y l ih =>
    rw [keep]
    by_cases hy : P y
    · rw [if_pos hy]
      rcases memCons.mp m with rfl | t
      · exact False.elim (h hy)
      · exact Nat.succ_lt_succ (ih t)
    · rw [if_neg hy]
      exact Nat.lt_succ_of_le (notMore P l)

end Seed
