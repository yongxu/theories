import RouteMemory

/-!
# Cost of using the diagnostic intervention

The only intervention here is a single exchange of the two path leads
at one switch, with no other signal changed. Repairs follow the original
procedure, including the choice of which physical path to restore. A path
hit twice needs two separate deposits even though its worn bit is just one.
-/

namespace SwitchCost

open Dao.Core.LocalRegeneration (State Same step)
open FixedContact EncounterTrace EncounterRenewal WornPaths GateRepair TwoPassages Restart

private inductive Site (s : State) : Nat → Prop
  | zero {p : Bool} : Same s (fresh p) → Site s 0
  | one {p : Bool} : Same s (once p) → Site s 1
  | two {p : Bool} : Same s (twice p) → Site s 2

variable {s : State} {p : Paths} {v u : Device} {b : Bool} {n t : Nat}

private theorem clean (h : Known s false) : Site s 0 := by
  obtain ⟨k,q,e,z⟩ := h
  cases k
  · exact .zero e
  · exact False.elim (Bool.noConfusion z)
  · exact False.elim (Bool.noConfusion z)

private theorem debt (h : Known s true) : Site s ((register s).toNat+1) := by
  obtain ⟨k,q,e,z⟩ := h
  cases k
  · exact False.elim (Bool.noConfusion z)
  · rw [(oneWrite (m := false) (p := q) e).1]
    exact .one e
  · rw [(oneWrite (m := true) (p := q) e).1]
    exact .two e

private theorem clear (h : Site s 0) : Known s false := by
  cases h with | @zero q e => exact ⟨.new,q,e,rfl⟩

private theorem owing (h : Site s (n+1)) : worn s = true := by
  have lemmaFor {m : Nat} (e : Site s m) (d : m = n+1) : worn s = true := by
    cases e with
    | zero => contradiction
    | @one q e => exact flag ⟨.marked,q,e,rfl⟩
    | @two q e => exact flag ⟨.spent,q,e,rfl⟩
  exact lemmaFor h rfl

private theorem idle (h : Site s n) : Site (step s) n := by
  cases h with
  | @zero q e => exact .zero (e.step.trans (cycles q).1)
  | @one q e => exact .one (e.step.trans (cycles q).2.1)
  | @two q e => exact .two (e.step.trans (cycles q).2.2)

private theorem payOne (h : Site s (n+1)) : Site (deposit s true) n := by
  have lemmaFor {m : Nat} (e : Site s m) (d : m = n+1) : Site (deposit s true) n := by
    cases e with
    | zero => contradiction
    | @one q e =>
      have z : Same (renew s) (fresh q) := ((oneWrite (m := false) (p := q) e).2.2 _).mpr rfl
      rw [← Nat.succ.inj d]
      exact idle (.zero z)
    | @two q e =>
      have z : Same (renew s) (once q) := ((oneWrite (m := true) (p := q) e).2.2 _).mpr rfl
      rw [← Nat.succ.inj d]
      exact idle (.one z)
  exact lemmaFor h rfl

private theorem newHit (h : Site s 0) : Site (hit s) 1 := by
  cases h with
  | @zero q e => exact .one ((e.remove _).step.trans (strikes q).1)

private def Bill (p : Paths) (n : Nat) :=
  ∃ i j, Site p.1 i ∧ Site p.2 j ∧ i+j = n

private theorem unmarked (h : Bill p 0) : Memory p none := by
  obtain ⟨i,j,l,r,z⟩ := h
  cases j with
  | zero =>
    change i = 0 at z
    rw [z] at l
    exact ⟨clear l,clear r⟩
  | succ => contradiction

private theorem rest (h : Bill p n) : Bill (step p.1,step p.2) n := by
  obtain ⟨i,j,l,r,z⟩ := h
  exact ⟨i,j,idle l,idle r,z⟩

private theorem reduced (h : Bill p (n+1)) :
    pending p = true ∧ Bill (pay p true) n := by
  obtain ⟨i,j,l,r,z⟩ := h
  unfold pending pay
  cases i with
  | zero =>
    rw [Nat.zero_add] at z
    subst j
    rw [flag (clear l),owing r]
    exact ⟨rfl,0,n,idle l,payOne r,Nat.zero_add _⟩
  | succ i =>
    rw [Nat.succ_add] at z
    rw [owing l]
    exact ⟨rfl,i,j,payOne l,idle r,Nat.succ.inj z⟩

private def Due (v : Device) (n : Nat) :=
  ∃ i j, Bill v.l i ∧ Bill v.r j ∧ i+j = n

private def Down (v : Device) (b : Bool) (n : Nat) :=
  Supply v b ∧ v.gates = (false,false) ∧ Due v n

private theorem finish (h : Down v b 0) : Ready (service v) (!b) := by
  obtain ⟨g,e,i,j,l,r,z⟩ := h
  cases j with
  | zero =>
    change i = 0 at z
    rw [z] at l
    exact primed ⟨g,e,unmarked l,unmarked r⟩
  | succ => contradiction

private theorem zeroCost (h : Bill p 0) : Bill (pay p true) 0 := by
  have u := unmarked h
  unfold pay
  rw [flag u.1,flag u.2]
  exact rest h

private theorem paying (h : Down v b (n+1)) : Down (service v) (!b) n := by
  obtain ⟨_,lit,next⟩ := funded h.1
  obtain ⟨i,j,l,r,z⟩ := h.2.2
  refine ⟨next,?_⟩
  unfold service
  dsimp only
  rw [lit]
  cases i with
  | zero =>
    rw [Nat.zero_add] at z
    subst j
    rw [(free (unmarked l) true).1,(reduced r).1]
    exact ⟨rfl,0,n,zeroCost l,(reduced r).2,Nat.zero_add _⟩
  | succ i =>
    rw [Nat.succ_add] at z
    rw [(reduced l).1]
    exact ⟨rfl,i,j,(reduced l).2,rest r,Nat.succ.inj z⟩

/-- Every service tick, including the last one that arms the gate,
takes exactly one light. The supply itself remains on its orbit. -/
def Financed (v : Device) :=
  v.gates = (false,false) ∧ ∃ p, Supply v p ∧ pickup v.work = (!p,p) ∧ Supply (service v) (!p)

private theorem schedule {c : Cue} (h : Down (run v c t) b n) :
    Ready (run v c (t+(n+1))) (advance b (n+1)) ∧
    ∀ i, i < n+1 → Financed (run v c (t+i)) := by
  induction n generalizing t b with
  | zero =>
    have y := funded h.1
    constructor
    · rw [run,GateRepair.tick,h.2.1]
      exact finish h
    · intro i e
      cases i
      · exact ⟨h.2.1,b,h.1,y.1,y.2.2⟩
      · exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ e))
  | succ n ih =>
    have z : Down (run v c (t+1)) (!b) n := by
      rw [run,GateRepair.tick,h.2.1]
      exact paying h
    obtain ⟨endAt,all⟩ := ih z
    have flip (j : Nat) : advance (!b) j = advance b (j+1) := by
      induction j with
      | zero => rfl
      | succ j a => rw [advance,a]; rfl
    rw [flip,Nat.add_assoc t 1,Nat.add_comm 1] at endAt
    refine ⟨endAt,?_⟩
    intro i e
    cases i with
    | zero =>
      have y := funded h.1
      exact ⟨h.2.1,b,h.1,y.1,y.2.2⟩
    | succ i =>
      have g := all i (Nat.lt_of_succ_lt_succ e)
      rw [Nat.add_assoc,Nat.add_comm 1] at g
      exact g

open RouteMemory (exchanged)

private theorem separated (h : SetBoth v b) :
    Memory v.l (some true) ∧ Memory v.r (some false) := by
  cases b
  · exact ⟨h.2.1,h.2.2⟩
  · exact ⟨h.2.2,h.2.1⟩

private theorem openGate (h : Frame v b true) : any v.gates = true := by
  have g := h.2
  unfold any
  cases b
  · change v.gates.1 = true at g
    rw [g]; rfl
  · change v.gates.2 = true at g
    rw [g]; cases v.gates.1 <;> rfl

theorem rerouted (h : SetBoth v b) (x : Bool) :
    exchanged v b x = operate v false true ∧
    (exchanged v b x).gates = (!b,b) ∧ (tick v x).gates = (b,!b) := by
  obtain ⟨l,r⟩ := separated h
  obtain ⟨a,c⟩ := outlets h.1
  have i : choose v.l x = true := direction l x
  have j : choose v.r x = false := direction r x
  have f : choose (v.l.2,v.l.1) x = false := RouteMemory.flip l x
  have g : choose (v.r.2,v.r.1) x = true := RouteMemory.flip r x
  have e : exchanged v b x = operate v false true := by
    rw [exchanged,if_pos (openGate h.1)]
    cases b
    · change operate v (choose (v.l.2,v.l.1) x) (choose v.r x) = _
      rw [f,j]
      unfold operate
      rw [a,c]
      rfl
    · change operate v (choose v.l x) (choose (v.r.2,v.r.1) x) = _
      rw [g,i]
      unfold operate
      rw [a,c]
      rfl
  rw [e,passing h.1]
  unfold advanceWith
  rw [i,j]
  unfold operate
  rw [a,c]
  cases b <;> exact ⟨rfl,rfl,rfl⟩

private theorem wrongSide (h : Frame v b true) (x : Bool) :
    exchanged v (!b) x = tick v x := by
  rw [exchanged,if_pos (openGate h),passing h]
  unfold advanceWith operate
  obtain ⟨a,c⟩ := outlets h
  rw [a,c]
  cases b <;> rfl

private theorem silent (h : running v = false) (p x : Bool) :
    exchanged v p x = tick v x := by
  obtain ⟨a,c⟩ := Bool.or_eq_false_iff.mp h
  unfold exchanged GateRepair.tick advanceWith operate
  rw [a,c]
  rfl

/-- An effective exchange is possible exactly at the active switch,
after both crossings. Earlier misroutes and all recovery ticks are included. -/
theorem effect (h : Ready u b) (w : Cue) (n : Nat) (p x : Bool) :
    let v := run u w n
    exchanged v p x ≠ tick v x ↔ SetBoth v p := by
  dsimp only
  constructor
  · intro diff
    cases a : onAt u w n with
    | false => exact False.elim (diff (silent a p x))
    | true =>
      obtain ⟨q,e⟩ := RouteMemory.atWork h w n a
      have same : p = q := by
        by_cases d : p = q
        · exact d
        · have r : p = !q := by revert d; cases p <;> cases q <;> decide
          exact False.elim (diff (r.symm ▸ wrongSide e.frame x))
      subst p
      cases k : RouteMemory.memory RouteMemory.counter u w n <;> rw [k] at e
      · exact False.elim (diff (RouteMemory.early (m := none) (b := q) (a := true) e q x))
      · exact False.elim (diff (RouteMemory.early (m := some q) (b := q) (a := true) e q x))
      · exact e
  · intro e same
    have d := (rerouted e x).2
    have z := d.1.symm.trans ((congrArg Device.gates same).trans d.2)
    cases p <;> contradiction

/-- Number of deposits owed immediately after the diagnostic misroute.
The already worn crossing from each side can have one or two missing lights. -/
def repairs (v : Device) :=
  (register v.l.2).toNat + (register v.r.1).toNat + 3

private theorem oweAfter (h : SetBoth v b) :
    Due (operate v false true) (repairs v) := by
  obtain ⟨l,r⟩ := separated h
  have ll := clean l.1
  have lr := debt l.2
  have rl := debt r.1
  have rr := clean r.2
  obtain ⟨a,c⟩ := outlets h.1
  unfold operate
  rw [a,c]
  let i := (register v.l.2).toNat+1
  let j := (register v.r.1).toNat+1
  cases b
  · refine ⟨1+i,j+0,⟨1,i,newHit ll,idle lr,rfl⟩,⟨j,0,idle rl,idle rr,rfl⟩,?_⟩
    dsimp only [i,j,repairs]
    cases register v.l.2 <;> cases register v.r.1 <;> rfl
  · refine ⟨0+i,j+1,⟨0,i,idle ll,idle lr,rfl⟩,⟨j,1,idle rl,newHit rr,rfl⟩,?_⟩
    dsimp only [i,j,repairs]
    cases register v.l.2 <;> cases register v.r.1 <;> rfl

private theorem afterMiss (h : SetBoth v b) (x : Bool) (c : Cue) :
    onAt (exchanged v b x) c 0 = false ∧
    Down (run (exchanged v b x) c 1) b (repairs v) := by
  have z := rerouted h x
  rw [z.1]
  rw [z.1] at z
  have a : Frame (operate v false true) (!b) false := by
    have k := WornPaths.shift h.1 false true
    cases b <;> exact k
  have g : any (operate v false true).gates = true := by
    rw [z.2.1]
    cases b <;> rfl
  obtain ⟨s,d,j⟩ := missed a g (c 0)
  rw [Bool.not_not] at s
  refine ⟨reads a,s,d,?_⟩
  obtain ⟨m,n,l,r,e⟩ := oweAfter h
  refine ⟨m,n,?_,?_,e⟩
  · change Bill (pathsAt (tick (operate v false true) (c 0)) false) m
    rw [j]
    exact rest l
  · change Bill (pathsAt (tick (operate v false true) (c 0)) true) n
    rw [j]
    exact rest r


/-- Number of consecutive silent ticks after an effective probe, not
counting the probe itself. The first silent tick still has a misplaced
live gate, the last uses a light to arm the new gate. -/
def lost (v : Device) := repairs v + 2

theorem range (v : Device) : lost v = 5 ∨ lost v = 6 ∨ lost v = 7 := by
  unfold lost repairs
  cases register v.l.2 <;> cases register v.r.1 <;> decide

theorem cost (h : SetBoth v b) (x : Bool) (c : Cue) :
    let z := exchanged v b x
    Ready (run z c (lost v)) (advance b (lost v+1)) ∧
    (∀ i, i < lost v → onAt z c i = false) ∧
    (∀ i, i < repairs v+1 → Financed (run z c (i+1))) := by
  dsimp only
  obtain ⟨miss,down⟩ := afterMiss h x c
  obtain ⟨back,all⟩ := schedule down
  rw [Nat.add_comm 1] at back
  have f (i : Nat) (le : i < repairs v+1) :
      Financed (run (exchanged v b x) c (i+1)) := by
    rw [Nat.add_comm]
    exact all i le
  refine ⟨?_,?_,f⟩
  · unfold lost
    rw [advance,advance,Bool.not_not]
    exact back
  · intro i e
    cases i with
    | zero => exact miss
    | succ i =>
      have off := (f i (Nat.lt_of_succ_lt_succ e)).1
      unfold onAt running leftOn rightOn
      rw [off]
      rfl

private theorem onceFree (m : Mark s) : register s = false := by
  obtain ⟨q,e⟩ := m
  exact (oneWrite (m := false) (p := q) e).1

private theorem cleanFree (m : Known s false) : register s = false := by
  cases clean m with
  | @zero q e =>
    unfold register right
    rw [e 1,e 2]
    cases q <;> rfl

private theorem notSpent (a : One p) : register p.1 = false ∧ register p.2 = false := by
  rcases a with ⟨e,f⟩|⟨e,f⟩
  · exact ⟨onceFree e,cleanFree f⟩
  · exact ⟨cleanFree e,onceFree f⟩

/-- First opportunity after an actual matching attempt, even if there
have been failures and repairs earlier. -/
theorem earliest {c : Cue} (h : Ready (run u c t) b) (yes : TrialTimes.Matches b c t) :
    SetBoth (run u c (t+2)) b ∧ lost (run u c (t+2)) = 5 := by
  obtain ⟨a,_,one,_⟩ := first h (c t)
  rw [show (c t != b) = true by rw [yes.1]; cases b <;> rfl] at a
  obtain ⟨k,_,two,q⟩ := first a (c (t+1))
  have old := lasts one false
  rw [Bool.not_not] at q
  rw [← q] at old
  rw [show (c (t+1) != !b) = true by rw [yes.2]; cases b <;> rfl,yes.1,yes.2] at k
  constructor
  · rw [run,run,yes.1,yes.2]
    cases b <;> exact k
  · have z (v : Device) (l : One v.l) (r : One v.r) : lost v = 5 := by
      unfold lost repairs
      rw [(notSpent l).2,(notSpent r).1]
      rfl
    cases b
    · exact z _ old two
    · exact z _ two old

private theorem spentNext (h : Known s true) (a : Bool) :
    register (move s a) = (a || register s) := by
  obtain ⟨k,q,e,z⟩ := h
  cases k
  · exact False.elim (Bool.noConfusion z)
  · rw [(oneWrite (m := false) (p := q) e).1]
    cases a
    · exact (oneWrite (m := false) (p := !q) (e.step.trans (cycles q).2.1)).1
    · exact (oneWrite (m := true) (p := !q) ((e.remove _).step.trans (strikes q).2.1)).1
  · rw [(oneWrite (m := true) (p := q) e).1]
    cases a
    · exact (oneWrite (m := true) (p := !q) (e.step.trans (cycles q).2.2)).1
    · exact (oneWrite (m := true) (p := !q) ((e.remove _).step.trans (strikes q).2.2)).1

private theorem oneMore (h : SetBoth v b) (x : Bool) :
    let z := GateRepair.tick v x
    SetBoth z (!b) ∧ register z.l.2 = (!b || register v.l.2) ∧
      register z.r.1 = (b || register v.r.1) := by
  rw [passing h.1]
  refine ⟨stable h _,?_⟩
  obtain ⟨l,r⟩ := separated h
  have i : choose v.l x = true := direction l x
  have j : choose v.r x = false := direction r x
  obtain ⟨a,c⟩ := outlets h.1
  dsimp only [advanceWith,operate,travel]
  rw [i,j,a,c,spentNext l.2,spentNext r.1]
  cases b <;> exact ⟨rfl,rfl⟩

/-- Delay by j ticks after the first effective opportunity. The indicator
seen by the selector does not change as the second deposits come due. -/
theorem delayed {c : Cue} (h : Ready (run u c t) b) (yes : TrialTimes.Matches b c t) (j : Nat) :
    let v := run u c (t+2+j)
    SetBoth v (advance b j) ∧ lost v = (match j with | 0 => 5 | 1 => 6 | _+2 => 7) := by
  obtain ⟨a,z⟩ := earliest h yes
  have free : register (run u c (t+2)).l.2 = false ∧ register (run u c (t+2)).r.1 = false := by
    unfold lost repairs at z
    revert z
    cases register (run u c (t+2)).l.2 <;> cases register (run u c (t+2)).r.1 <;> decide
  have all (k : Nat) :
      let v := run u c (t+2+k)
      SetBoth v (advance b k) ∧
        register v.l.2 = (match k with | 0 => false | 1 => !b | _+2 => true) ∧
        register v.r.1 = (match k with | 0 => false | 1 => b | _+2 => true) := by
    induction k with
    | zero => exact ⟨a,free⟩
    | succ k ih =>
      obtain ⟨p,l,r⟩ := ih
      obtain ⟨e,d,f⟩ := oneMore p (c (t+2+k))
      rw [l] at d
      rw [r] at f
      refine ⟨e,?_⟩
      rw [Nat.add_succ,run,d,f]
      match k with
      | 0 | 1 => cases b <;> exact ⟨rfl,rfl⟩
      | k+2 => cases advance b (k+2) <;> exact ⟨rfl,rfl⟩
  obtain ⟨p,l,r⟩ := all j
  refine ⟨p,?_⟩
  unfold lost repairs
  rw [l,r]
  match j with
  | 0 | 1 => cases b <;> rfl
  | k+2 => rfl

/-- Two more actual crossings after the switch has become testable
put both routes at their maximum repair cost. -/
theorem mature {c : Cue} (h : SetBoth (run u c t) b) :
    SetBoth (run u c (t+2)) b ∧ lost (run u c (t+2)) = 7 := by
  obtain ⟨f,l,r⟩ := oneMore h (c t)
  obtain ⟨g,i,j⟩ := oneMore f (c (t+1))
  rw [Bool.not_not] at g
  refine ⟨g,?_⟩
  unfold lost repairs
  rw [run,run,i,j,l,r]
  cases b <;> rfl

#print axioms mature
#print axioms delayed
#print axioms rerouted
#print axioms effect
#print axioms range
#print axioms cost
#print axioms earliest

end SwitchCost
