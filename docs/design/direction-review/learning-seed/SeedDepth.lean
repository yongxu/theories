import SeedWords

/-!
A world here is a repeatable answer to each word from a fixed start.
Only the *bound* on its residual behaviours is supplied. No list of states,
transition table, equivalence oracle or designated distinguishing tests.
-/
namespace Seed

variable {A O : Type} {x y z : List A} {f : List A → O}
  {abc : Alphabet A} {k j : Nat}

def Same (f : List A → O) (x y : List A) : Prop := ∀ u, f (x ++ u) = f (y ++ u)

theorem Same.refl (f : List A → O) (x : List A) : Same f x x := fun _ => rfl
theorem Same.symm (h : Same f x y) : Same f y x := fun u => (h u).symm
theorem Same.trans (h : Same f x y) (g : Same f y z) : Same f x z :=
  fun u => (h u).trans (g u)
theorem Same.now (h : Same f x y) : f x = f y := by
  have e := h []
  rw [appNil, appNil] at e
  exact e
theorem Same.after (h : Same f x y) (w : List A) : Same f (x ++ w) (y ++ w) := by
  intro u
  rw [assoc, assoc]
  exact h (w ++ u)

/-- A semantic condition on the reachable part, with no chosen representation. -/
def Cap (f : List A → O) (n : Nat) : Prop :=
  ∀ l : List (List A), l.Pairwise (fun x y => ¬ Same f x y) → l.length ≤ n

/-- Agreement on probes strictly shorter than k. Level zero is indiscrete. -/
def Agree (abc : Alphabet A) (f : List A → O) (k : Nat) (x y : List A) : Prop :=
  ∀ u, u ∈ tests abc k → f (x ++ u) = f (y ++ u)

instance agreeDec [DecidableEq O] (abc : Alphabet A) (f : List A → O)
    (k : Nat) (x y : List A) : Decidable (Agree abc f k x y) :=
  List.decidableBAll (fun u => f (x ++ u) = f (y ++ u)) _

theorem Same.agree (h : Same f x y) (abc : Alphabet A) (k : Nat) : Agree abc f k x y :=
  fun u _ => h u
theorem Agree.symm (h : Agree abc f k x y) : Agree abc f k y x :=
  fun u m => (h u m).symm
theorem Agree.trans (h : Agree abc f k x y) (g : Agree abc f k y z) :
    Agree abc f k x z := fun u m => (h u m).trans (g u m)
theorem Agree.short (h : Agree abc f k x y) (u : List A) (b : u.length < k) :
    f (x ++ u) = f (y ++ u) := h u ((tested abc k u).mpr b)
theorem Agree.drop (h : Agree abc f (k+1) x y) : Agree abc f k x y :=
  fun u m => h.short u (Nat.lt_succ_of_lt ((tested abc k u).mp m))
theorem Agree.next (h : Agree abc f (k+1) x y) (a : A) :
    Agree abc f k (x ++ [a]) (y ++ [a]) := by
  intro u m
  rw [assoc, assoc]
  exact h.short (a :: u) (Nat.succ_lt_succ ((tested abc k u).mp m))

private theorem oneMore (h : Agree abc f (k+1) x y)
    (step : ∀ a, Agree abc f (k+1) (x ++ [a]) (y ++ [a])) :
    Agree abc f (k+2) x y := by
  intro u m
  have lenU := (tested abc (k+2) u).mp m
  cases u with
  | nil => exact h.short [] (Nat.zero_lt_succ k)
  | cons a u =>
    have e := (step a).short u (Nat.lt_of_succ_lt_succ lenU)
    rw [assoc, assoc] at e
    exact e

/-- At most one member of a previously separated list can agree with x. -/
theorem uniqueIn {l : List (List A)}
    (dist : l.Pairwise (fun u v => ¬ Agree abc f k u v))
    {p q : List A} (mp : p ∈ l) (mq : q ∈ l) (e : Agree abc f k p q) : p = q := by
  induction l with
  | nil => cases mp
  | cons a l ih =>
    obtain ⟨ne, d⟩ := List.pairwise_cons.mp dist
    rcases memCons.mp mp with rfl | p'
    · rcases memCons.mp mq with rfl | q'
      · rfl
      · exact False.elim (ne q q' e)
    · rcases memCons.mp mq with rfl | q'
      · exact False.elim (ne p p' e.symm)
      · exact ih d p' q'

variable [DecidableEq O]

private theorem addOne {l : List (List A)}
    (dist : l.Pairwise (fun u v => ¬ Agree abc f k u v))
    (h : Agree abc f k x y) (apart : ¬ Agree abc f (k+1) x y) :
    ∃ z, (z :: l).Pairwise (fun u v => ¬ Agree abc f (k+1) u v) := by
  have finer : l.Pairwise (fun u v => ¬ Agree abc f (k+1) u v) :=
    dist.imp (fun no yes => no yes.drop)
  cases e : search (Agree abc f (k+1) x) l with
  | none => exact ⟨x, .cons (missed e) finer⟩
  | some p =>
    obtain ⟨mp, xp⟩ := found e
    refine ⟨y, .cons ?_ finer⟩
    intro q mq yq
    have pq := uniqueIn dist mp mq (xp.drop.symm.trans (h.trans yq.drop))
    cases pq
    exact apart (xp.trans yq.symm)

/-- Each strict refinement has cost at least one new class at every
preceding level. The witnesses are actual histories. -/
private theorem rich (h : Agree abc f k x y) (apart : ¬ Agree abc f (k+1) x y) :
    ∃ l, l.length = k+2 ∧ List.Pairwise (fun u v => ¬ Agree abc f (k+1) u v) l := by
  induction k generalizing x y with
  | zero =>
    refine ⟨[x,y], rfl, .cons ?_ (.cons (fun _ m => by cases m) .nil)⟩
    intro z m
    rcases memCons.mp m with rfl | t
    · exact apart
    · cases t
  | succ k ih =>
    cases e : search (fun a => ¬ Agree abc f (k+1) (x ++ [a]) (y ++ [a])) abc.letters with
    | none =>
      exact False.elim (apart (oneMore h (fun a =>
        Decidable.of_not_not (missed e a (abc.covers a)))))
    | some a =>
      obtain ⟨l, size, dist⟩ := ih (h.next a) (found e).2
      obtain ⟨z, d⟩ := addOne dist h apart
      exact ⟨z :: l, congrArg Nat.succ size, d⟩

theorem stabilize (cap : Cap f (k+1)) (h : Agree abc f k x y) :
    Agree abc f (k+1) x y := by
  apply Decidable.of_not_not
  intro no
  obtain ⟨l, size, dist⟩ := rich h no
  have b := cap l (dist.imp (fun ne e => ne (e.agree abc _)))
  rw [size] at b
  exact Nat.not_succ_le_self _ b

/-- No need to guess a period. Agreement on words of length < k suffices. -/
theorem exactTests (cap : Cap f (k+1)) : Agree abc f k x y ↔ Same f x y := by
  refine ⟨?_, fun h => h.agree abc k⟩
  intro h u
  induction u generalizing x y with
  | nil => exact (stabilize cap h).short [] (Nat.zero_lt_succ _)
  | cons a u ih =>
    have e := ih ((stabilize cap h).next a)
    rw [assoc, assoc] at e
    exact e

/-- If a history has no representative at radius j, one can witness failure
already one step outside that radius. -/
private theorem frontier (abc : Alphabet A) (cap : Cap f (k+1)) (j : Nat)
    (x : List A) (missing : ∀ y, y.length ≤ j → ¬ Same f x y) :
    ∃ z, z.length ≤ j+1 ∧ ∀ y, y.length ≤ j → ¬ Same f z y := by
  induction x using snocInduct with
  | start => exact False.elim (missing [] (Nat.zero_le _) (Same.refl f []))
  | step p a ih =>
    cases e : search (Agree abc f k p) (words abc j) with
    | none =>
      exact ih (fun y small eq => missed e y ((listed abc j y).mpr small) (eq.agree abc k))
    | some r =>
      obtain ⟨m,h⟩ := found e
      refine ⟨r ++ [a], ?_, fun y b eq =>
        missing y b ((((exactTests cap).mp h).after [a]).trans eq)⟩
      rw [len]
      exact Nat.succ_le_succ ((listed abc j r).mp m)

private theorem manyShort (abc : Alphabet A) (cap : Cap f (k+1))
    (x : List A) (missing : ∀ y, y.length ≤ k → ¬ Same f x y)
    (j : Nat) (b : j ≤ k+1) :
    ∃ l : List (List A), l.length = j+1 ∧ (∀ p, p ∈ l → p.length ≤ j) ∧
      l.Pairwise (fun p q => ¬ Same f p q) := by
  induction j with
  | zero =>
    refine ⟨[[]], rfl, ?_, .cons (fun _ h => by cases h) .nil⟩
    intro p h
    rcases memCons.mp h with rfl | t
    · exact Nat.zero_le _
    · cases t
  | succ j ih =>
    obtain ⟨l, size, short, dist⟩ := ih (Nat.le_of_succ_le b)
    obtain ⟨z, small, new⟩ := frontier abc cap j x
      (fun y h => missing y (Nat.le_trans h (Nat.le_of_succ_le_succ b)))
    refine ⟨z :: l, congrArg Nat.succ size, ?_, .cons (fun y h => new y (short y h)) dist⟩
    intro p h
    rcases memCons.mp h with rfl | t
    · exact small
    · exact Nat.le_succ_of_le (short p t)

/-- Every reachable behaviour has a short representative. -/
theorem reaches (abc : Alphabet A) (cap : Cap f (k+1)) (x : List A) :
    ∃ y, y.length ≤ k ∧ Same f x y := by
  cases e : search (Agree abc f k x) (words abc k) with
  | some y =>
    obtain ⟨m,h⟩ := found e
    exact ⟨y, (listed abc k y).mp m, (exactTests cap).mp h⟩
  | none =>
    have miss : ∀ y, y.length ≤ k → ¬ Same f x y :=
      fun y b eq => missed e y ((listed abc k y).mpr b) (eq.agree abc k)
    obtain ⟨l, size, _, dist⟩ := manyShort abc cap x miss (k+1) (Nat.le_refl _)
    have b := cap l dist
    rw [size] at b
    exact False.elim (Nat.not_succ_le_self _ b)

end Seed
