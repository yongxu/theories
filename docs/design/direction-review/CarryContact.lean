import LearnContact

/-!
# From two consecutive readings to an update rule

The very same fitting procedure now has a sixth input: the first reader's
forecast, before an interval elapses. During an interval we observe whether
its first tick is a contact; all remaining ticks are quiet. Neither the phase
nor the duration is supplied to the rule. There are no intervening repairs.
-/
namespace CarryContact
open Dao.Core.LocalRegeneration EncounterTrace EncounterRenewal LearnContact
open LearnContact.Pin

abbrev GapStep := Bool × Nat
def travel (s : State) (g : GapStep) := evolve (move s g.1) g.2
def frame (f : Bool) (s : State) (z : Bool) (g : GapStep) :=
  panel f s g.1 (travel s g) z

/-- The first reader forecasts after a quiet tick. A real contact at the
end of the next two ticks labels the example. -/
def exampleAt (f : Bool) (s : State) (a : Bool) : Receipt :=
  let start := step s
  let gap := (a,1)
  (frame f start (boot f s false) gap, right (hit (travel start gap)))

def seed := fresh false
def records (f : Bool) :=
  [exampleAt f seed false, exampleAt f (hit (step seed)) false, exampleAt f seed true]

def recurrence (f : Bool) : Rule := [[(event,f),(prior,true)]]
def memory (f : Bool) := (learn (records f)).getD []

private theorem sample {s : State} {k : Level} {p : Bool}
    (h : Same s (line k p)) (a f : Bool) :
    exampleAt f s a =
      ((right (line k (!p)),line k (!p) 3,a ^^ f,right (line (update k a) (!p)),
        line (update k a) (!p) 3,right (line (bump k) p)),
       right (line (bump (update k a)) p)) := by
  have u : Same (step s) (line k (!p)) := closed h false
  have v : Same (travel (step s) (a,1)) (line (update k a) (!p)) := by
    have m := closed (closed u a) false
    rw [Bool.not_not] at m
    exact m
  have y := closed u true
  have z := closed v true
  rw [Bool.not_not] at y z
  unfold exampleAt
  dsimp only
  rw [bootIff (s := s) ⟨_,_,h⟩]
  change (frame f (step s) (right (hit (step s))) (a,1),_) = _
  change Same (hit (step s)) (line (bump k) p) at y
  change Same (hit (travel (step s) (a,1))) (line (bump (update k a)) p) at z
  unfold frame panel right
  rw [u 1,u 2,u 3,v 1,v 2,v 3,y 1,y 2,z 1,z 2]

theorem receipts (f : Bool) :
    records f = [((true,false,f,true,false,true),true),
                 ((true,false,f,true,false,false),false),
                 ((true,false,!f,true,false,true),false)] := by
  have s : Same seed (line .new false) := fun _ => rfl
  have t : Same (hit (step seed)) (line .marked false) := closed (closed s false) true
  unfold records
  rw [sample s, sample t, sample s]
  cases f <;> rfl

theorem installed (f : Bool) : learn (records f) = some (recurrence f) := by
  rw [receipts]
  cases f <;> rfl

theorem memEq (f : Bool) : memory f = recurrence f := by
  unfold memory
  rw [installed]
  rfl

theorem updateRule (f : Bool) (s : State) (z : Bool) (g : GapStep) :
    predict (memory f) (frame f s z g) = (z && !g.1) := by
  rw [memEq]
  rcases g with ⟨a,n⟩
  cases a <;> cases f <;> cases z <;> rfl

theorem quiet {s : State} {k : Level} {p : Bool} (u : Same s (line k p)) (n : Nat) :
    ∃ q, Same (evolve s n) (line k q) := by
  induction n with
  | zero => exact ⟨p,u⟩
  | succ n ih =>
    obtain ⟨q,h⟩ := ih
    exact ⟨!q,closed h false⟩

def good (x : State × Bool) := onLine x.1 ∧ x.2 = right (hit x.1)
def beginAt (f : Bool) (s : State) (a : Bool) := (move s a, boot f s a)
def carry (f : Bool) (x : State × Bool) (g : GapStep) :=
  (travel x.1 g, predict (memory f) (frame f x.1 x.2 g))

theorem starts {s : State} (u : onLine s) (f a : Bool) : good (beginAt f s a) :=
  ⟨onward u a,bootIff u a f⟩

theorem preserves {x : State × Bool} (u : good x) (f : Bool) (g : GapStep) :
    good (carry f x g) := by
  obtain ⟨⟨k,p,h⟩,ans⟩ := u
  obtain ⟨q,j⟩ := quiet (closed h g.1) g.2
  change Same (travel x.1 g) _ at j
  refine ⟨⟨_,_,j⟩,?_⟩
  change predict (memory f) (frame f x.1 x.2 g) = right (hit (travel x.1 g))
  rw [updateRule, ans]
  have old : Same (hit x.1) _ := closed h true
  have later : Same (hit (travel x.1 g)) _ := closed j true
  unfold right
  rw [old 1,old 2,later 1,later 2]
  rcases g with ⟨a,n⟩
  cases a <;> cases k <;> cases p <;> cases q <;> rfl

theorem allRuns {x : State × Bool} (u : good x) (f : Bool) (w : List GapStep) :
    good (w.foldl (carry f) x) := by
  induction w generalizing x with
  | nil => exact u
  | cons g w ih => exact ih (preserves u f g)

-- Compare histories using the pair of available answers, not a stage label.
def summary (x : State × Bool) := (right x.1, x.2)
private theorem readAt {s : State} {k : Level} {p : Bool} (h : Same s (line k p)) :
    right s = !isSpent k := by
  unfold right
  rw [h 1,h 2]
  cases k <;> cases p <;> rfl

theorem sufficient {x y : State × Bool} (hx : good x) (hy : good y) :
    summary x = summary y ↔ Dao.Core.Continuation.Same move ask x.1 y.1 := by
  obtain ⟨⟨k,p,s⟩,z⟩ := hx
  obtain ⟨⟨l,q,t⟩,v⟩ := hy
  refine Iff.trans ?_ (threeClasses s t).symm
  unfold summary
  rw [z,v,readAt s,readAt t]
  have S : right (hit x.1) = !isSpent (bump k) := readAt (closed s true)
  have T : right (hit y.1) = !isSpent (bump l) := readAt (closed t true)
  rw [S,T]
  cases k <;> cases l <;> constructor <;> intro h <;> first | rfl | contradiction

/-- Pairs are computed from observations and fitted rules. The benchmark
uses every finite word of waits and contacts; no class labels are read. -/
def result (f p : Bool) (past : List Bool) (a : Bool) (later : List GapStep) :=
  later.foldl (carry f) (beginAt f (past.foldl move (fresh p)) a)

theorem exactSummary {f g p q a b : Bool} {u v : List Bool} {w z : List GapStep} :
    summary (result f p u a w) = summary (result g q v b z) ↔
      Dao.Core.Continuation.Same move ask (result f p u a w).1 (result g q v b z).1 :=
  sufficient (allRuns (starts (reached p u) f a) f w) (allRuns (starts (reached q v) g b) g z)

#print axioms receipts
#print axioms installed
#print axioms updateRule
#print axioms allRuns
#print axioms sufficient
#print axioms exactSummary
end CarryContact
