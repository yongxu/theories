import SeedSession

/-!
At each turn pick any short experiment on which two surviving books disagree.
At least one is then lost for good. On agreement re-record the *current*
short answers and learn from those, because a surviving book may be spurious
on long words. This construction gives an existence bound, not efficiency.
-/
namespace Seed

variable {A O : Type} [DecidableEq A] [DecidableEq O]
  {abc : Alphabet A} {k : Nat} {f : List A → O}
  {s w : List A} {b : Book A O} {l : List (Book A O)}

def conflict (abc : Alphabet A) (k : Nat) (s : List A) (b : Book A O) (l : List (Book A O)) :=
  search (fun w => ∃ c, c ∈ l ∧ b.predict abc k (s ++ w) ≠ c.predict abc k (s ++ w))
    (words abc (k+k))

def surviving (abc : Alphabet A) (k : Nat) (p : List A) (l : List (Book A O)) (o : O) :=
  keep (fun c => c.predict abc k p = o) l

theorem eliminated (e : conflict abc k s b l = some w) (o : O) :
    (surviving abc k (s ++ w) (b :: l) o).length ≤ l.length := by
  obtain ⟨_,c,m,ne⟩ := found e
  apply Nat.le_of_lt_succ
  change (keep (fun t : Book A O => t.predict abc k (s ++ w) = o) (b :: l)).length < (b :: l).length
  by_cases h : b.predict abc k (s ++ w) = o
  · exact fewer (.tail b m) (fun h' => ne (h.trans h'.symm))
  · exact fewer (.head _) h

theorem unanimity (e : conflict abc k s b l = none)
    (cap : Cap f (k+1)) (truth : record abc k f ∈ b :: l) :
    Fits k (fromWord f s) (b.shift abc k s) := by
  intro w h
  have r := recorded abc k (fun u => b.predict abc k (s ++ u)) w h
  refine r.trans ?_
  change b.predict abc k (s ++ w) = f (s ++ w)
  have accurate := predict abc cap (recorded abc k f) (s ++ w)
  rcases memCons.mp truth with t | t
  · rw [t] at accurate
    exact accurate
  · apply Eq.trans _ accurate
    exact Decidable.of_not_not (fun ne => missed e w ((listed abc _ w).mpr h)
      ⟨_,t,ne⟩)

/-- The default handles unreachable transcripts with no surviving candidate. -/
def interview (abc : Alphabet A) (k : Nat) (defaultBook : Book A O) :
    Nat → List A → List (Book A O) → Session A O (Book A O)
  | 0, _, _ => .finish defaultBook
  | _+1, _, [] => .finish defaultBook
  | fuel+1, s, b :: l =>
    match conflict abc k s b l with
    | none => .finish (b.shift abc k s)
    | some w => .probe w fun o => interview abc k defaultBook fuel (s ++ w)
        (surviving abc k (s ++ w) (b :: l) o)

theorem interviewBound (abc : Alphabet A) (k : Nat) (d : Book A O)
    (fuel : Nat) (s : List A) (l : List (Book A O)) :
    Session.Bounded (k+k) fuel (interview abc k d fuel s l) := by
  induction fuel generalizing s l with
  | zero => exact True.intro
  | succ n ih =>
    cases l with
    | nil => exact True.intro
    | cons b l =>
      rw [interview]
      cases e : conflict abc k s b l with
      | none => exact True.intro
      | some w => exact ⟨(listed abc _ _).mp (found e).1,fun _ => ih _ _⟩

theorem interviewCorrect (abc : Alphabet A) (cap : Cap f (k+1)) (d : Book A O)
    (fuel : Nat) (s : List A) (l : List (Book A O))
    (time : l.length ≤ fuel) (truth : record abc k f ∈ l) :
    let t := (interview abc k d fuel s l).run f s
    Fits k (fromWord f t.1) t.2 := by
  induction fuel generalizing s l with
  | zero =>
    cases l with
    | nil => cases truth
    | cons _ _ => cases time
  | succ n ih =>
    cases l with
    | nil => cases truth
    | cons b l =>
      rw [interview]
      cases e : conflict abc k s b l with
      | none => exact unanimity e cap truth
      | some w =>
        have bound := Nat.le_trans (eliminated e (f (s ++ w))) (Nat.le_of_succ_le_succ time)
        have alive : record abc k f ∈ surviving abc k (s ++ w) (b :: l) (f (s ++ w)) :=
          kept truth (predict abc cap (recorded abc k f) _)
        exact ih (s ++ w) _ bound alive

def starting (abc : Alphabet A) (colours : Alphabet O) (k : Nat) (o : O) :=
  keep (fun b => b.read [] = o) (hypotheses abc colours k o)

theorem startsTrue (abc : Alphabet A) (colours : Alphabet O) (k : Nat) (f : List A → O) :
    record abc k f ∈ starting abc colours k (f []) :=
  kept (includesTruth abc colours k f) (recorded abc k f [] (Nat.zero_le _))

/-- First read the current value, then ask the selected experiments on this
single trajectory. The tree depends only on the two alphabets and k. -/
def learn (abc : Alphabet A) (colours : Alphabet O) (k : Nat) :
    Session A O (Book A O) :=
  .probe [] fun o =>
    interview abc k ⟨o,[]⟩ (colourings colours (words abc (k+k))).length []
      (starting abc colours k o)

def trials (abc : Alphabet A) (colours : Alphabet O) (k : Nat) :=
  (colourings colours (words abc (k+k))).length + 1

theorem mapSize {X Y : Type} (g : X → Y) (l : List X) :
    (l.map g).length = l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem learnBound (abc : Alphabet A) (colours : Alphabet O) (k : Nat) :
    Session.Bounded (k+k) (trials abc colours k) (learn abc colours k) := by
  refine ⟨Nat.zero_le _,fun o => ?_⟩
  exact interviewBound abc k (Book.mk o []) (colourings colours (words abc (k+k))).length
    [] (starting abc colours k o)

theorem learned (abc : Alphabet A) (colours : Alphabet O) (cap : Cap f (k+1)) :
    let t := (learn abc colours k).run f []
    Fits k (fromWord f t.1) t.2 := by
  have h : (starting abc colours k (f [])).length ≤ (hypotheses abc colours k (f [])).length :=
    notMore _ _
  unfold hypotheses at h
  rw [mapSize] at h
  exact interviewCorrect abc cap ⟨f [],[]⟩ _ [] _ h (startsTrue abc colours k f)

/-- From no records to all future predictions. At the reached point, handoff
works at every horizon exactly if any strategy could sustain these trials. -/
theorem oneLife (abc : Alphabet A) (colours : Alphabet O) (cap : Cap f (k+1)) :
    let t := (learn abc colours k).run f []
    t.1.length ≤ (k+k) * trials abc colours k ∧
    (∀ w, t.2.predict abc k w = f (t.1 ++ w)) ∧
    ((∀ n, Works k f t.1 t.2 n) ↔ ∀ n, Can f t.1 n) := by
  let t := (learn abc colours k).run f []
  have fit : Fits k (fromWord f t.1) t.2 := learned abc colours cap
  have bound := Session.cost (learnBound abc colours k) f []
  change t.1.length ≤ 0 + _ at bound
  rw [Nat.zero_add] at bound
  exact ⟨bound,startRead abc cap fit,(handoffIff abc cap fit).trans
    ((threshold abc cap t.1).1.trans (threshold abc cap t.1).2)⟩

theorem survivesLearning (abc : Alphabet A) (colours : Alphabet O) (cap : Cap f (k+1))
    (stable : ∀ p, Opportunity f p) :
    let t := (learn abc colours k).run f []
    ∀ n, Works k f t.1 t.2 n :=
  generations cap (learned abc colours cap) (stable _)

end Seed
