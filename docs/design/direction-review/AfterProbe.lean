import CueOrder
import SwitchCost

/-!
# A successful probe can consume the chance to settle again

The work anywhere before the probe can include failed starts and repairs.
The probe changes only two leads for one tick. There is no reset of time,
or of the common independent source, during the repair that follows.
-/

namespace AfterProbe

open EncounterTrace WornPaths TwoPassages Restart TrialTimes SharedCue
open LocalPeriod (History)
open RouteMemory (exchanged)
open SwitchCost
open CueOrder (fits Again Law)

variable {x : History} {b p : Bool} {u v : Device} {c : Cue} {t : Nat}

private theorem future (h : SetBoth (run u c t) p) {s : Nat} (d : t ≤ s) :
    ∃ q, SetBoth (run u c s) q := by
  induction d with
  | refl => exact ⟨p,h⟩
  | @step s _ ih =>
    obtain ⟨q,e⟩ := ih
    rw [run,passing e.1]
    exact ⟨!q,stable e _⟩

private theorem before (h : Ready u b) (e : SetBoth (run u c t) p)
    {s : Nat} (q : Ready (run u c s) b) : s < t := by
  apply Nat.lt_of_not_ge
  intro d
  obtain ⟨r,a⟩ := future e d
  exact (effect h c s r (c s)).mpr a (RouteMemory.early q _ _)

/-- A real trial succeeded strictly before the changed output. -/
theorem prior (h : Ready u b) (e : SetBoth (run u c t) p) :
    ∃ i, trial b c i < t ∧ Matches b c (trial b c i) := by
  have find (n : Nat) : (∃ i, trial b c i < t ∧ Matches b c (trial b c i)) ∨
      Ready (run u c (trial b c n)) b := by
    induction n with
    | zero => exact .inr h
    | succ n ih =>
      rcases ih with yes|ready
      · exact .inl yes
      by_cases f : Matches b c (trial b c n)
      · exact .inl ⟨n,before h e ready,f⟩
      · exact .inr (failed ready f).2
  rcases find t with yes|ready
  · exact yes
  · exact False.elim (Nat.not_lt_of_ge (TrialTimes.late _ _ _) (before h e ready))

theorem phase (h : Ready u b) (e : SetBoth (run u c t) p) :
    p = advance b t := by
  let v := run u c t
  let a := advance b t
  have f : Frame v a (gatesAt v a) := ⟨RouteMemory.supplied h c t,rfl⟩
  have live := (reads f).symm.trans (reads e.1)
  rw [live] at f
  have r := (outlets e.1).2.symm.trans (outlets f).2
  exact r

private theorem plus (q : Bool) (s n : Nat) :
    advance q (s+n) = advance (advance q s) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,advance,ih,advance]

private theorem tail (v : Device) (y : History) (s a n : Nat) :
    run v (signal y s) (a+n) = run (run v (signal y s) a) (signal y (s+a)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ,run,ih,run]
    unfold signal
    rw [Nat.add_assoc]

private theorem later (s a : Nat) (e : Settles v (signal x s)) :
    Settles (run v (signal x s) a) (signal x (s+a)) := by
  obtain ⟨T,d⟩ := e
  refine ⟨T,fun n z => ?_⟩
  unfold onAt
  rw [← tail]
  exact d _ (Nat.le_trans z (Nat.le_add_left _ _))

private theorem convert (s n : Nat) (q : Bool) :
    Matches q (signal x s) n ↔ CueOrder.pair x (s+n) q := by
  unfold Matches signal CueOrder.pair
  rw [Nat.add_succ]

/-- The earlier work fixes the phase even when maintenance takes
an odd number of ticks. No particular restart time is prescribed. -/
theorem next (s : Nat) (h : Ready v (advance b s)) (e : Settles v (signal x s)) :
    ∃ n, s ≤ n ∧ fits x b n := by
  obtain ⟨i,z⟩ := (TrialTimes.exact h _).mp e
  obtain ⟨k,r⟩ := evenStart (advance b s) (signal x s) i
  rw [r] at z
  refine ⟨s+2*k,Nat.le_add_right _ _,?_⟩
  unfold fits
  rw [plus,advanceEven]
  exact (convert _ _ _).mp z

/-- Time and choice of site may depend on the entire run. In this
definition an exchange counts only when the actual next device changes. -/
def Probe (x : History) (u : Device) (t : Nat) (p : Bool) :=
    let c := signal x 0
    let v := run u c t
    let y := exchanged v p (c t)
    y ≠ GateRepair.tick v (c t) ∧ Settles y (signal x (t+1))

def Tested (x : History) (b : Bool) :=
  ∃ u t p, Ready u b ∧ Probe x u t p

theorem opportunity (h : Ready u b) (q : Probe x u t p) : ∃ n, t < n ∧ fits x b n := by
  obtain ⟨e,d⟩ := q
  let c := signal x 0
  let v := run u c t
  have a : SetBoth v p := (effect h c t p (c t)).mp e
  have back := (cost a (c t) (signal x (t+1))).1
  have align : advance p (lost v+1) = advance b (t+1+lost v) := by
    rw [phase h a,← plus,Nat.add_comm (lost v),Nat.add_assoc]
  rw [align] at back
  obtain ⟨n,l,f⟩ := next (b := b) (t+1+lost v) back (later (t+1) (lost v) d)
  exact ⟨n,Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _) l),f⟩

theorem twice (q : Tested x b) : Again x b := by
  obtain ⟨u,t,p,h,test⟩ := q
  obtain ⟨n,l,f⟩ := opportunity h test
  let c := signal x 0
  let v := run u c t
  have a : SetBoth v p := (effect h c t p (c t)).mp test.1
  obtain ⟨i,z,g⟩ := prior h a
  obtain ⟨k,j⟩ := evenStart b c i
  rw [j] at z g
  have good := (convert (x := x) 0 (2*k) b).mp g
  rw [Nat.zero_add] at good
  exact ⟨k,n,good,Nat.lt_trans z l,f⟩

/-- Trigger on the third consecutive issue, at the active side. This
uses only the public events, with no start side or date for the observer. -/
def Trigger (u : Device) (c : Cue) (t : Nat) (p : Bool) :=
  RouteMemory.memory RouteMemory.counter u c t = .twice ∧
  RouteMemory.event (run u c t) = some p

theorem visible (h : Ready u b) (c : Cue) (t : Nat) (p : Bool) :
    Trigger u c t p ↔ SetBoth (run u c t) p := by
  constructor
  · rintro ⟨k,r⟩
    unfold RouteMemory.event at r
    split at r
    · rename_i a
      obtain ⟨q,d⟩ := RouteMemory.atWork h c t a
      rw [k] at d
      have v : SetBoth (run u c t) q := d
      have z : q = p := (outlets v.1).2.symm.trans (Option.some.inj r)
      exact z ▸ v
    · contradiction
  · intro e
    have a : onAt u c t = true := reads e.1
    obtain ⟨q,d⟩ := RouteMemory.atWork h c t a
    have diff := (effect h c t p (c t)).mpr e
    refine ⟨?_,?_⟩
    · cases k : RouteMemory.memory RouteMemory.counter u c t <;> rw [k] at d
      · exact False.elim (diff (RouteMemory.early (m := none) (b := q) (a := true) d _ _))
      · exact False.elim (diff (RouteMemory.early (m := some q) (b := q) (a := true) d _ _))
    · rw [RouteMemory.event,reads e.1,(outlets e.1).2]
      rfl

/-- Even complete common cues do not identify an effective intervention.
The same date and side cannot work on both initial phases. -/
theorem blind {v : Device} (l : Ready u false) (r : Ready v true) (w : Cue)
    (t : Nat) (q : Bool) (a : Trigger u w t q) (d : Trigger v w t q) : False := by
  have e := (phase l ((visible l w t q).mp a)).symm.trans (phase r ((visible r w t q).mp d))
  have opposite (n : Nat) : advance false n ≠ advance true n := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [advance,advance]
      revert ih
      cases advance false n <;> cases advance true n <;> decide
  exact opposite t e

def First (x : History) (u : Device) (t : Nat) (p : Bool) :=
  Trigger u (signal x 0) t p ∧
  (∀ j, j < t → ∀ q, ¬ Trigger u (signal x 0) j q) ∧
  Probe x u t p

private theorem notYet (h : Ready u b) (r : Ready (run u c t) b)
    {j : Nat} (s : j < t+2) (q : Bool) : ¬ Trigger u c j q := by
  intro a
  have m := (visible h c j q).mp a
  have e : j = t+1 := Nat.le_antisymm (Nat.le_of_lt_succ s) (before h m r)
  subst j
  exact (effect h c (t+1) q (c (t+1))).mpr m (RouteMemory.early (first r (c t)).1 _ _)

private theorem recover {s : Nat} {d : Bool}
    (back : Ready (run v (signal x s) 5) d)
    (yes : CueOrder.pair x (s+5) d) : Settles v (signal x s) := by
  exact success back ((convert _ _ _).mpr yes)

/-- A matching trial and a matching restart exactly eight ticks later
suffice. At the first effective opportunity the changed gate really is
used. This lemma applies equally after earlier failed trials. -/
theorem eight (h : Ready u b) (r : Ready (run u (signal x 0) t) b)
    (yes : CueOrder.pair x t b) (again : CueOrder.pair x (t+8) b) :
    First x u (t+2) b := by
  let w := signal x 0
  have good : Matches b w t := by
    apply (convert _ _ _).mpr
    rw [Nat.zero_add]
    exact yes
  obtain ⟨a,j⟩ := earliest r good
  refine ⟨(visible h w (t+2) b).mpr a,fun _ s => notYet h r s,(effect h w (t+2) b _).mpr a,?_⟩
  have e := (cost a (w (t+2)) (signal x (t+3))).1
  rw [j] at e
  have id : advance b (5+1) = b := advanceEven b 3
  rw [id] at e
  exact recover (s := t+3) e again

theorem obstruction (h : Law x) (a : Tested x false) (b : Tested x true) : False :=
  CueOrder.impossible h (twice a) (twice b)

/-- A finite passive readout cannot keep the option of a successful
late test open in both phases, even allowing new initial devices, full
foreknowledge, and unrelated dates for the two tests. -/
def Late (x : History) :=
  ∀ (b : Bool) (s : Nat), ∃ (u : Device) (t : Nat) (p : Bool),
    Ready u b ∧ s ≤ t ∧ Probe x u t p

private theorem loss {i j : Nat} (a : fits x b i) (e : fits x (!b) j) (d : i ≤ j) :
    LocalPeriod.changes x i + 2 ≤ LocalPeriod.changes x j := by
  have off (n : Nat) : advance (!b) n = !(advance b n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [advance,ih,advance]
  obtain ⟨k,rfl⟩ := SharedCue.gap d
  unfold fits at e
  rw [off,plus] at e
  exact switchCost k a e

theorem finite (v : Dao.Core.LocalRegeneration.State) (is : List Int)
    (f : List Bool → Bool) : ¬ Late (readout v is f) := by
  intro late
  let y := readout v is f
  have find (q : Bool) (s : Nat) : ∃ n, s ≤ n ∧ fits y q n := by
    obtain ⟨w,j,r,h,e,d⟩ := late q s
    obtain ⟨n,l,g⟩ := opportunity h d
    exact ⟨n,Nat.le_trans e (Nat.le_of_lt l),g⟩
  have many (k : Nat) : ∃ b n, fits y b n ∧ k+k ≤ LocalPeriod.changes y n := by
    induction k with
    | zero =>
      obtain ⟨n,_,g⟩ := find false 0
      exact ⟨false,n,g,Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨q,i,e,r⟩ := ih
      obtain ⟨j,m,g⟩ := find (!q) i
      refine ⟨!q,j,g,?_⟩
      rw [Nat.succ_add,Nat.add_succ]
      exact Nat.le_trans (Nat.add_le_add_right r 2) (loss e g m)
  obtain ⟨_,n,_,le⟩ := many (3*is.length+1)
  exact Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans le (windowChanges v is f n)))

#print axioms opportunity
#print axioms finite
#print axioms prior
#print axioms phase
#print axioms next
#print axioms twice
#print axioms visible
#print axioms blind
#print axioms eight
#print axioms obstruction

end AfterProbe
