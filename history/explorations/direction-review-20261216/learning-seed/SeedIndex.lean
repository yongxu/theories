import SeedLearner
import SeedCapacity

/-! Compute the number of distinguishable continuations, not just a sufficient bound. -/
namespace Seed

variable {A O X : Type} {abc : Alphabet A} {k : Nat} {f g : List A → O}

theorem Cap.agreeWith (cap : Cap f k) (e : ∀ w, g w = f w) : Cap g k := by
  intro l dist
  exact cap l (dist.imp (fun ne same => ne (fun u =>
    (e _).trans ((same u).trans (e _).symm))))

theorem capCongr (e : ∀ w, f w = g w) : Cap f k ↔ Cap g k :=
  ⟨fun h => h.agreeWith (fun w => (e w).symm),fun h => h.agreeWith e⟩

def thin (P : X → X → Prop) [DecidableRel P] : List X → List X
  | [] => []
  | x :: xs =>
    let rest := thin P xs
    if ∃ y, y ∈ rest ∧ P x y then rest else x :: rest

private theorem thinSpec (P : X → X → Prop) [DecidableRel P] (self : ∀ x, P x x)
    (l : List X) :
    (thin P l).Pairwise (fun x y => ¬ P x y) ∧ ∀ x, x ∈ l → ∃ y, y ∈ thin P l ∧ P x y := by
  induction l with
  | nil => exact ⟨.nil, fun _ m => by cases m⟩
  | cons a l ih =>
    rw [thin]
    by_cases h : ∃ y, y ∈ thin P l ∧ P a y
    · rw [if_pos h]
      refine ⟨ih.1, ?_⟩
      intro x m
      rcases memCons.mp m with rfl | t
      · exact h
      · exact ih.2 _ t
    · rw [if_neg h]
      refine ⟨.cons (fun y m e => h ⟨y,m,e⟩) ih.1,?_⟩
      intro x m
      rcases memCons.mp m with rfl | t
      · exact ⟨_,.head _,self _⟩
      · obtain ⟨y,my,e⟩ := ih.2 x t
        exact ⟨y,.tail _ my,e⟩

variable [DecidableEq O]

def basis (abc : Alphabet A) (k : Nat) (f : List A → O) :=
  thin (Agree abc f k) (words abc k)

def index (abc : Alphabet A) (k : Nat) (f : List A → O) := (basis abc k f).length

def representative (abc : Alphabet A) (k : Nat) (f : List A → O) (x : List A) :=
  (search (Agree abc f k x) (basis abc k f)).getD []

theorem basisApart (abc : Alphabet A) (k : Nat) (f : List A → O) :
    (basis abc k f).Pairwise (fun x y => ¬ Agree abc f k x y) :=
  (thinSpec (Agree abc f k) (fun _ _ _ => rfl) (words abc k)).1

theorem basisUnique {x y : List A} (mx : x ∈ basis abc k f) (my : y ∈ basis abc k f)
    (e : Same f x y) : x = y :=
  uniqueIn (basisApart abc k f) mx my (e.agree abc k)

theorem represents (abc : Alphabet A) (cap : Cap f (k+1)) (x : List A) :
    representative abc k f x ∈ basis abc k f ∧ Same f x (representative abc k f x) := by
  unfold representative
  cases e : search (Agree abc f k x) (basis abc k f) with
  | some y => exact ⟨(found e).1,(exactTests cap).mp (found e).2⟩
  | none =>
    obtain ⟨p,b,eq⟩ := reaches abc cap x
    have cover := (thinSpec (Agree abc f k) (fun _ _ _ => rfl) (words abc k)).2
    obtain ⟨y,m,h⟩ := cover p ((listed abc k p).mpr b)
    exact False.elim (missed e y m ((eq.agree abc k).trans h))

/-- Necessary and sufficient for any proposed capacity, not just k+1. -/
theorem measured (abc : Alphabet A) (cap : Cap f (k+1)) (n : Nat) :
    Cap f n ↔ index abc k f ≤ n := by
  constructor
  · intro h
    exact h _ ((basisApart abc k f).imp (fun ne eq => ne (eq.agree abc k)))
  · intro h
    have a := capBy f (representative abc k f) (basis abc k f)
      (fun x => (represents abc cap x).1) (fun x y e => by
        have left := (represents abc cap x).2
        rw [e] at left
        exact left.trans (represents abc cap y).2.symm)
    exact a.larger h

theorem sizeBound (abc : Alphabet A) (cap : Cap f (k+1)) : (basis abc k f).length ≤ k+1 :=
  (measured abc cap _).mp cap

end Seed
