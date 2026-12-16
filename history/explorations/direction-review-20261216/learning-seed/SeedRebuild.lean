import SeedSwitch

/-!
A single run with no period or period bound in the state. The reader
consumes one bit per step, forgetting its record on each replacement.
Physical tick, two copies, visible coincidence, manufacturing, memory
and the objective of full distinguishability are still supplies.
-/
namespace Seed.Interval
open Counter Coupling

/-- The generation number is only a monitor. The environment supplies
one bit and moves the device forward unless replaced. -/
structure Run where
  number : Nat
  source : Signal
  memory : Option Nat

/-- A reader has not yet seen a flash, or remembers only the intervening
number of dark readings. Selection is offline. A failed build stalls. -/
def step (order : List Switch) (r : Run) : Run :=
  if r.source [] then
    match r.memory with
    | none => ⟨r.number, fromWord r.source [()], some 0⟩
    | some k =>
      match choose order k with
      | none => r
      | some t => ⟨r.number+1,build k t,none⟩
  else ⟨r.number,fromWord r.source [()],r.memory.map Nat.succ⟩

def run (order : List Switch) (r : Run) : Nat → Run
  | 0 => r
  | t+1 => run order (step order r) t

def advance (f : Signal) : Nat → Signal
  | 0 => f
  | n+1 => advance (fromWord f [()]) n

theorem advanceRead (f : Signal) (n : Nat) (w : List Unit) :
    advance f n w = f (wait n ++ w) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => exact ih (fromWord f [()])

theorem advanceMarked {f : Signal} (h : Marked f) (d : Nat) : Marked (advance f d) := by
  induction d generalizing f with
  | zero => exact h
  | succ d ih => exact ih (h.later [()])

theorem resume (order : List Switch) (r : Run) (m n : Nat) :
    run order r (m+n) = run order (run order r m) n := by
  induction m generalizing r with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add]; exact ih (step order r)

variable {f : Signal} {d k : Nat}

theorem approach (seen : first f d = true) (order : List Switch) (j : Nat) (m : Option Nat) :
    run order ⟨j,f,m⟩ d = ⟨j,advance f d,m.map (· + d)⟩ ∧ advance f d [] = true := by
  induction d generalizing f m with
  | zero => cases m <;> exact ⟨rfl,seen⟩
  | succ d ih =>
    rw [first] at seen
    cases x : f [] <;> rw [x] at seen
    · obtain ⟨steps,light⟩ := ih (f := fromWord f [()]) seen (m.map Nat.succ)
      refine ⟨?_,light⟩
      have one : step order ⟨j,f,m⟩ = ⟨j,fromWord f [()],m.map Nat.succ⟩ := by
        unfold step
        dsimp only
        rw [if_neg (fun h => Bool.false_ne_true (x.symm.trans h))]
      rw [run,one,steps]
      cases m with
      | none => rfl
      | some a =>
        change Run.mk _ _ (some (a+1+d)) = Run.mk _ _ (some (a+(d+1)))
        rw [Nat.succ_add]
        rfl
    · cases seen

/-- Replacing the source from two readings of true can happen even
when the inference that motivated the replacement is false. -/
theorem construct (order : Alphabet Switch)
    (arrive : first f d = true) (again : first (fromWord (advance f d) [()]) k = true) (j : Nat) :
    ∃ t, choose order.letters k = some t ∧
      run order.letters ⟨j,f,none⟩ (d+(k+2)) = ⟨j+1,build k t,none⟩ ∧
      Pattern (build k t) (top k) := by
  obtain ⟨t,choice,ok⟩ := create order k
  obtain ⟨past,on⟩ := approach arrive order.letters j none
  obtain ⟨middle,lit⟩ := approach again order.letters j (some 0)
  refine ⟨t,choice,?_,ok⟩
  rw [resume,past,run]
  have one : step order.letters ⟨j,advance f d,none⟩ =
      ⟨j,fromWord (advance f d) [()],some 0⟩ := by
    unfold step
    dsimp only
    rw [if_pos on]
  change run _ (step _ ⟨j,advance f d,none⟩) (k+1) = _
  rw [one,resume _ _ k 1,middle,run,run]
  unfold step
  dsimp only
  rw [if_pos lit]
  change (match choose order.letters (0+k) with
    | none => _
    | some u => Run.mk (j+1) (build (0+k) u) none) = _
  rw [Nat.zero_add,choice]

theorem waitAdd (m n : Nat) : wait (m+n) = wait m ++ wait n := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add,wait,ih]; rfl

/-- Two actual sightings suffice, without a common bound on their times.
Only the adequacy of interpreting that evidence uses the landmark law.
Ages d and k occur in the theorem about the run, never in its initial state. -/
theorem replace (order : Alphabet Switch) (mark : Marked f)
    (arrive : first f d = true) (again : first (fromWord (advance f d) [()]) k = true) (j : Nat) :
    ∃ t, choose order.letters k = some t ∧
      run order.letters ⟨j,f,none⟩ (d+(k+2)) = ⟨j+1,build k t,none⟩ ∧
      (∀ w, build k t w = (wire t).join (advance f (d+(k+1))) w) ∧
      Pattern (build k t) (top k) := by
  obtain ⟨t,choice,action,ok⟩ := construct order arrive again j
  have on := (approach arrive order.letters j none).2
  refine ⟨t,choice,action,?_,ok⟩
  intro w
  rw [matchesReached (advanceMarked mark d) on again]
  apply Wiring.sameSource
  intro x
  unfold fromWord
  rw [advanceRead,advanceRead,waitAdd d (k+1),assoc]

/-- The number of readings counts only observations of the current
source. It excludes evaluation on the internal predictor and construction. -/
def time (k : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => time k m + (rank k m + 2)

theorem repeated (order : Alphabet Switch) (q : Pattern f k) (j m : Nat) :
    ∃ g, run order.letters ⟨j,f,none⟩ (time k m) = ⟨j+m,g,none⟩ ∧
      Pattern g (rank k m) := by
  induction m with
  | zero => exact ⟨f,rfl,q⟩
  | succ m ih =>
    obtain ⟨g,arrived,h⟩ := ih
    obtain ⟨t,_,next,_,ok⟩ := replace (d := 0) order h.marked
      h.next.1 h.next.2 (j+m)
    rw [Nat.zero_add] at next
    refine ⟨_,?_,ok⟩
    rw [time,resume,arrived]
    exact next

/-- From a first, possibly delayed pair of flashes, all later devices
supply the next learner with the landmark property. No supplied period,
initial phase, hidden history, trigger table or upper bound is needed. -/
theorem succession (order : Alphabet Switch) (mark : Marked f)
    (arrive : first f d = true) (again : first (fromWord (advance f d) [()]) k = true)
    (large : 2 ≤ k) (m : Nat) :
    ∃ g, run order.letters ⟨0,f,none⟩ (d+time k m) = ⟨m,g,none⟩ ∧ Marked g ∧
      Cap g (rank k m+1) ∧ ¬ Cap g (rank k m) ∧ ¬ Cap g (k+m) ∧
      (∀ x, Opportunity g x) := by
  obtain ⟨past,on⟩ := approach arrive order.letters 0 none
  have q := identify (advanceMarked mark d) on again
  obtain ⟨g,arrived,pat⟩ := repeated order q 0 m
  have big := diverges large m
  have exactSize := pat.cyclic.exact
  refine ⟨g,?_,pat.marked,exactSize.1,exactSize.2,
    fun small => exactSize.2 (small.larger big),
    pat.cyclic.live (Nat.le_trans large (Nat.le_trans (Nat.le_add_right _ _) big))⟩
  rw [resume,past]
  rw [Nat.zero_add] at arrived
  exact arrived

end Seed.Interval
