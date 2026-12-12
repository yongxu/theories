import RouteMemory

/-!
# A new switch, without the preceding switch's private state

A replacement is installed before any chosen tick, possibly every tick.
A report is all it receives from the old process, beyond the live side
(or silence) and the cue. The mechanism that prepares a report can see
the paths once. Movement, maintenance and the source are unchanged.
-/

namespace RouteHandoff

open Dao.Core.LocalRegeneration (Same step)
open FixedContact WornPaths TwoPassages Restart RouteMemory

/-- Only actual histories starting at either work phase. -/
def Reached (v : Device) :=
  ∃ (u : Device) (b : Bool) (w : Cue) (t : Nat), Ready u b ∧ run u w t = v

/-- The worn flag on the route FROM side x TO the other side. -/
def mark (v : Device) (x : Bool) :=
  if x then worn v.r.1 else worn v.l.2

/-- Three possible reports before the new cue. The active side is public.
On a silent tick this report will not matter. -/
def early (v : Device) : Count :=
  let b := rightOn v
  if mark v b then .twice else if mark v (!b) then .once else .fresh

/-- One bit after the first cue. No further path reading by this switch. -/
def install (m : Bool) : Count := if m then .twice else .fresh

variable {u v : Device} {b : Bool} {w : Cue} {k : Count}

private def atLeastOnce : Count → Bool
  | .fresh => false
  | .once | .twice => true

private def atLeastTwice : Count → Bool
  | .twice => true
  | .once | .fresh => false

private theorem own (h : Stage v b k) :
    mark v b = atLeastTwice k := by
  cases k <;> cases b
  · exact flag h.2.1.2
  · exact flag h.2.1.1
  · exact flag h.2.1.2
  · exact flag h.2.1.1
  · exact flag h.2.1.2
  · exact flag h.2.1.1

private theorem other (h : Stage v b k) :
    mark v (!b) = atLeastOnce k := by
  cases k <;> cases b
  · exact flag h.2.2.1
  · exact flag h.2.2.2
  · exact flag h.2.2.1
  · exact flag h.2.2.2
  · exact flag h.2.2.1
  · exact flag h.2.2.2

theorem readBoth (h : Stage v b k) : early v = k := by
  have p : rightOn v = b := (outlets h.frame).2.trans (Bool.true_and b)
  unfold early
  rw [p]
  dsimp only
  rw [own h,other h]
  cases k <;> rfl

/-- The replacement may count differently after a misroute. The very
next tick is then silent, so that discrepancy has no effect. -/
def Covers (b x : Bool) (old next : Count) :=
  counter.send next b x = counter.send old b x ∧
    (counter.send old b x ≠ b → bump next = bump old)

theorem readOne (h : Stage v b k) (x : Bool) :
    Covers b x k (install (mark v x)) := by
  by_cases p : x = b
  · rw [p,own h]
    cases b <;> cases k <;> first
      | exact ⟨rfl,fun _ => rfl⟩
      | exact ⟨rfl,fun q => False.elim (q rfl)⟩
  · have r : x = !b := by revert p; cases b <;> cases x <;> decide
    rw [r,other h]
    cases b <;> cases k <;> first
      | exact ⟨rfl,fun _ => rfl⟩
      | exact ⟨rfl,fun q => False.elim (q rfl)⟩

variable {Q : Type}

/-- The next switch has no access to the outgoing private state. The
schedule controls replacement only. An installed switch can store and
update its own memory until the next replacement. -/
def relay (f : Selector Q) (load : Device → Bool → Q)
    (v : Device) (c swap : Cue) : Nat → Device × Q
  | 0 => (v,f.init)
  | n+1 =>
    let z := relay f load v c swap n
    let a := z.1
    let x := c n
    let q := if swap n then load a x else z.2
    (if any a.gates then operate a (f.send q false x) (f.send q true x)
      else GateRepair.service a, f.keep q (event a) x)

def Follows (f : Selector Q) (load : Device → Bool → Q) :=
  ∀ v, Reached v → ∀ c swap : Cue, swap 0 = true → ∀ n,
    (relay f load v c swap n).1 = run v c n

def Answers (f : Selector Q) (load : Device → Bool → Q) :=
  ∀ v, Reached v → ∀ c swap : Cue, swap 0 = true → ∀ n,
    (relay f load v c swap n).1.gates.2 = (run v c n).gates.2

theorem Follows.answers {f : Selector Q} {load : Device → Bool → Q}
    (h : Follows f load) : Answers f load :=
  fun a ha c s z n => congrArg (fun v => v.gates.2) (h a ha c s z n)

private theorem offset (t n : Nat) : t+n-t = n := by
  induction t with
  | zero => rw [Nat.zero_add]; rfl
  | succ t ih =>
    rw [Nat.succ_add,Nat.succ_sub_succ_eq_sub]
    exact ih

/-- Splice an arbitrary new cue stream onto the real finite history. -/
private theorem extend (h : Reached v) (c : Cue) :
    ∃ (u : Device) (b : Bool) (w : Cue) (t : Nat), Ready u b ∧
      ∀ n, run u w (t+n) = run v c n ∧ w (t+n) = c n := by
  obtain ⟨a,p,y,t,init,rfl⟩ := h
  let s : Cue := fun j => if j < t then y j else c (j-t)
  have start (j : Nat) (e : j ≤ t) : run a s j = run a y j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [run,run,ih (Nat.le_of_succ_le e),show s j = y j from if_pos e]
  have val (n : Nat) : s (t+n) = c n := by
    dsimp only [s]
    rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right _ _)),offset]
  refine ⟨a,p,s,t,init,fun n => ⟨?_,val n⟩⟩
  induction n with
  | zero => exact start t (Nat.le_refl _)
  | succ n ih => rw [Nat.add_succ,run,run,ih,val]

private def moveWith (v : Device) (q : Count) (x : Bool) :=
  if any v.gates then operate v (counter.send q false x) (counter.send q true x)
  else GateRepair.service v

private theorem activeStep {j : Count} {x : Bool} (h : Stage v b k)
    (e : Covers b x k j) :
    moveWith v j x = GateRepair.tick v x ∧
    (running (GateRepair.tick v x) = true → counter.keep j (event v) x =
      counter.keep k (event v) x) := by
  have a := h.frame
  have dir : counter.send k b x = choose (pathsAt v b) x := by
    cases k <;> rw [direction h.2.1] <;> rfl
  have l := e.1.trans dir
  have r := outlets a
  refine ⟨?_,?_⟩
  · unfold moveWith GateRepair.tick advanceWith
    cases b
    · change counter.send j false x = choose v.l x at l
      rw [l]
      unfold operate
      rw [r.2]
      rfl
    · change counter.send j true x = choose v.r x at l
      rw [l]
      unfold operate
      rw [r.1]
      rfl
  · intro onNow
    rw [passing a] at onNow
    have z := shift a (choose v.l x) (choose v.r x)
    change running (operate v (choose v.l x) (choose v.r x)) = true at onNow
    rw [reads z] at onNow
    have diff : counter.send k b x ≠ b := by
      intro eq
      rw [dir] at eq
      cases b
      · change choose v.l x = false at eq
        change (true && (choose v.l x != false)) = true at onNow
        rw [eq] at onNow
        contradiction
      · change choose v.r x = true at eq
        change (true && (choose v.r x != true)) = true at onNow
        rw [eq] at onNow
        contradiction
    unfold event
    rw [reads a]
    exact e.2 diff

private theorem silentStep (j k : Count) (x : Bool) (h : running v = false) :
    moveWith v j x = GateRepair.tick v x ∧
    counter.keep j (event v) x = counter.keep k (event v) x := by
  have r := Bool.or_eq_false_iff.mp h
  constructor
  · unfold moveWith GateRepair.tick advanceWith operate
    rw [r.1,r.2]
    rfl
  · unfold event
    rw [h]
    rfl

/-- A single local test suffices even if a distinct controller arrives
on every tick. The service routine itself still has its path sensors. -/
theorem replace (load : Device → Bool → Count)
    (ok : ∀ {v b k}, Reached v → Stage v b k → ∀ x, Covers b x k (load v x)) :
    Follows counter load := by
  intro v h c swap start n
  obtain ⟨a,p,s,t,init,agree⟩ := extend h c
  have inv (i : Nat) :
      (relay counter load v c swap i).1 = run v c i ∧
      (swap i = false → running (run v c i) = true →
       (relay counter load v c swap i).2 = memory counter a s (t+i)) := by
    induction i with
    | zero => exact ⟨rfl,fun e => False.elim (Bool.noConfusion (start.symm.trans e))⟩
    | succ i ih =>
      let y := run v c i
      let j := if swap i then load y (c i) else (relay counter load v c swap i).2
      let k := memory counter a s (t+i)
      have stepNow : moveWith y j (c i) = GateRepair.tick y (c i) ∧
          (running (GateRepair.tick y (c i)) = true →
            counter.keep j (event y) (c i) = counter.keep k (event y) (c i)) := by
        cases r : running y with
        | false =>
          have a := silentStep j k (c i) r
          exact ⟨a.1,fun _ => a.2⟩
        | true =>
          have o : onAt a s (t+i) = true := by
            unfold onAt
            rw [(agree i).1]
            exact r
          obtain ⟨b,e⟩ := atWork init s (t+i) o
          rw [(agree i).1] at e
          apply activeStep (k := k) e
          unfold j
          cases g : swap i with
          | true => exact ok ⟨a,p,s,t+i,init,(agree i).1⟩ e _
          | false =>
            rw [if_neg (by decide : ¬ false = true),ih.2 g r]
            exact ⟨rfl,fun _ => rfl⟩
      rw [relay]
      dsimp only
      rw [ih.1,run]
      refine ⟨stepNow.1,fun _ onNow => ?_⟩
      rw [Nat.add_succ,memory,(agree i).1,(agree i).2]
      exact stepNow.2 onNow
  exact (inv n).1

theorem before : Follows counter (fun v _ => early v) := by
  apply replace
  intro v b k _ h x
  rw [readBoth h]
  exact ⟨rfl,fun _ => rfl⟩

theorem after : Follows counter (fun v x => install (mark v x)) :=
  replace _ (fun _ h => readOne h)

#print axioms readBoth
#print axioms readOne
#print axioms replace
#print axioms before
#print axioms after

/-! The converse. A single replacement, no further changes of controller
and two repetitions of the first cue already force the necessary bit. -/

private def onceOnly : Cue
  | 0 => true
  | _+1 => false

private theorem side (h : Frame v b true) : rightOn v = b :=
  (outlets h).2.trans (Bool.true_and b)

private theorem along {f : Selector Q} {q : Q} {x : Bool}
    (r : Frame v b true) (a : Agrees f q v x) :
    f.send q b x = choose (pathsAt v b) x := by
  cases b
  · exact a.1 (outlets r).1
  · exact a.2 (outlets r).2

private theorem nextStage (e : Stage v b k) :
    Stage (GateRepair.tick v (!b)) (!b) (bump k) := by
  rw [passing e.frame]
  cases k
  · have h := nextForm e (!b)
    cases b <;> exact h
  · have h := nextForm e (!b)
    cases b <;> exact h
  · exact stable e _

/-- Decode by running just the controller, first on (b,x) and, when it
crosses by request, also on (!b,x). No physical path or history is read. -/
def recover (f : Selector Q) (q : Q) (b x : Bool) :=
  (if x == b then f.send q b x
   else f.send (f.keep q (some b) x) (!b) x) != x

theorem decode {f : Selector Q} {load : Device → Bool → Q}
    (a : Answers f load) (h : Reached v) (e : Stage v b k) (x : Bool) :
    recover f (load v x) b x = mark v x := by
  let q := load v x
  let c : Cue := fun _ => x
  have test := a v h c onceOnly rfl
  have first : Agrees f q v x := readoff f q x e.frame (test 1)
  by_cases p : x = b
  · have dir := along e.frame first
    unfold q at dir
    rw [p,own e]
    rw [p] at dir
    cases k <;> rw [direction e.2.1] at dir <;>
      cases b <;> unfold recover <;> rw [dir] <;> rfl
  · have opposite : x = !b := by revert p; cases b <;> cases x <;> decide
    have step1 : relay f load v c onceOnly 1 =
        (GateRepair.tick v x, f.keep q (some b) x) := by
      change ((if any v.gates then operate v (f.send q false x) (f.send q true x)
        else GateRepair.service v),f.keep q (event v) x) = _
      rw [equalStep f v q x first,event,reads e.frame,side e.frame]
      rfl
    have step2 := test 2
    rw [relay,step1] at step2
    have stage : Stage (GateRepair.tick v x) (!b) (bump k) := by
      rw [opposite]
      exact nextStage e
    have second := readoff f (f.keep q (some b) x) x stage.frame step2
    have dir := along stage.frame second
    unfold q at dir
    rw [opposite,other e]
    cases k <;> rw [direction stage.2.1,opposite] at dir <;>
      cases b <;> unfold recover <;> rw [dir] <;> rfl

variable {M : Type}

/-- The public event and the cue themselves carry no handoff charge.
The incoming switch can have arbitrary deterministic memory. -/
def Enough (report : Device → Bool → M) :=
  ∃ (Q : Type) (f : Selector Q) (init : M → Option Bool → Bool → Q),
    Answers f fun v x => init (report v x) (event v) x

def Gives (report : Device → Bool → M) :=
  ∃ d : M → Bool → Bool → Bool,
    ∀ {v b k}, Reached v → Stage v b k → ∀ x, d (report v x) b x = mark v x

theorem sufficient {report : Device → Bool → M} (h : Gives report) :
    ∃ init : M → Option Bool → Bool → Count,
      Follows counter fun v x => init (report v x) (event v) x := by
  obtain ⟨d,r⟩ := h
  refine ⟨fun m ev x => install (d m (ev.getD false) x),?_⟩
  apply replace
  intro v b k h e x
  rw [event,reads e.frame,side e.frame]
  change Covers b x k (install (d (report v x) b x))
  rw [r h e]
  exact readOne e x

theorem exact {report : Device → Bool → M} :
    Enough report ↔ Gives report := by
  constructor
  · rintro ⟨Q,f,init,a⟩
    refine ⟨fun m b x => recover f (init m (some b) x) b x,?_⟩
    intro v b k h e x
    have p := decode a h e x
    rw [event,reads e.frame,side e.frame] at p
    exact p
  · intro g
    obtain ⟨init,a⟩ := sufficient g
    exact ⟨Count,counter,init,a.answers⟩

#print axioms decode
#print axioms sufficient
#print axioms exact

/-! Attainment and minimality. No private phase, clock or old record is
handed over for free. The entire work line and both gates coincide in
these witnesses. The first and last cuts even have the same time. -/

private def beginAt (b : Bool) := start false b false false false false
private def goLeft : Cue := fun _ => false
private def cross : Cue := EncounterTrace.advance true

def repaired := run (beginAt false) goLeft 4
def passed := run (beginAt true) goLeft 1
def settled := run (beginAt false) cross 4

private theorem readyAt (b : Bool) : Ready (beginAt b) b :=
  initial _ _ _ _ _ _

private theorem actual (b : Bool) (w : Cue) (n : Nat) : Reached (run (beginAt b) w n) :=
  ⟨_,_,_,_,readyAt b,rfl⟩

theorem cuts :
    (Reached repaired ∧ Stage repaired false .fresh) ∧
    (Reached passed ∧ Stage passed false .once) ∧
    (Reached settled ∧ Stage settled false .twice) := by
  refine ⟨⟨actual false goLeft 4,?_⟩,⟨actual true goLeft 1,?_⟩,⟨actual false cross 4,?_⟩⟩
  · exact (short (u := beginAt false) goLeft 0 (readyAt false) rfl).2.2.2.2
  · exact nextStage (v := beginAt true) (k := .fresh) (b := true) (readyAt true)
  · have h := nextStage (v := beginAt false) (k := .fresh) (b := false) (readyAt false)
    exact nextStage (nextStage (nextStage h))

private theorem stock (b : Bool) (w : Cue) (n : Nat) :
    Same (run (beginAt b) w n).work
      (source false (EncounterTrace.advance b n) true) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    let v := run (beginAt b) w n
    let p := EncounterTrace.advance b n
    have e : Frame v p (gatesAt v p) := ⟨⟨false,ih⟩,rfl⟩
    rw [run,GateRepair.tick,EncounterTrace.advance]
    by_cases g : any v.gates = true
    · rw [if_pos g]
      change Same (step (leave v.work (leftOn v,false) (false,rightOn v)))
        (source false (!p) true)
      rw [(outlets e).1,(outlets e).2]
      have z : Same v.work (source false p true) := ih
      revert z
      cases gatesAt v p <;> cases p <;> intro z
      · exact supply z false false
      · exact supply z false false
      · exact supply z true false
      · exact supply z false true
    · rw [if_neg g]
      change Same (step (leave v.work (GateRepair.pickup v.work) (false,false)))
        (source false (!p) true)
      have z : Same v.work (source false p true) := ih
      have out : GateRepair.pickup v.work = (!p,p) := by
        unfold GateRepair.pickup
        rw [(signals z _ (false,false)).1]
        cases p <;> rfl
      rw [out]
      revert z
      cases p <;> intro z <;> exact supply z true false

theorem sameVisible :
    Same repaired.work passed.work ∧ Same repaired.work settled.work ∧
    repaired.gates = (true,false) ∧ passed.gates = (true,false) ∧
    settled.gates = (true,false) := by
  have a : Same repaired.work (source false false true) := stock false goLeft 4
  have y : Same passed.work (source false false true) := stock true goLeft 1
  have z : Same settled.work (source false false true) := stock false cross 4
  exact ⟨a.trans y.symm,a.trans z.symm,rfl,rfl,rfl⟩

theorem needed {r : Device → Bool → M} (ok : Enough r) :
    r repaired false ≠ r settled false ∧ r passed false ≠ r settled false ∧
    r repaired true ≠ r passed true ∧ r repaired true ≠ r settled true := by
  obtain ⟨d,e⟩ := exact.mp ok
  obtain ⟨⟨a,i⟩,⟨y,j⟩,⟨z,l⟩⟩ := cuts
  have sep {x : Bool} {v t : Device} (h : d (r v x) false x = false)
      (k : d (r t x) false x = true) : r v x ≠ r t x := by
    intro u
    rw [u,k] at h
    contradiction
  exact ⟨sep ((e a i false).trans (own i)) ((e z l false).trans (own l)),
    sep ((e y j false).trans (own j)) ((e z l false).trans (own l)),
    sep ((e a i true).trans (other i)) ((e y j true).trans (other j)),
    sep ((e a i true).trans (other i)) ((e z l true).trans (other l))⟩

theorem three {r : Device → M} (ok : Enough (fun v _ => r v)) :
    r repaired ≠ r passed ∧ r repaired ≠ r settled ∧ r passed ≠ r settled :=
  ⟨(needed ok).2.2.1,(needed ok).1,(needed ok).2.1⟩

theorem bitFails (r : Device → Bool) : ¬ Enough (fun v _ => r v) := by
  intro ok
  have q := three ok
  revert q
  cases r repaired <;> cases r passed <;> cases r settled <;> decide

theorem late : Enough mark := ⟨Count,counter,fun m _ _ => install m,after.answers⟩

theorem noInfo (r : Bool → M) : ¬ Enough (fun _ x => r x) :=
  fun ok => (needed ok).1 rfl

#print axioms cuts
#print axioms sameVisible
#print axioms needed
#print axioms three
#print axioms bitFails
#print axioms late
#print axioms noInfo

/-! If the replacement is told the initial side or the parity of the
original clock, even a report prepared before the cue needs just one
bit. Without that bit, repaired and settled still coincide at t = 4. -/

def unpack (wornHere second : Bool) : Count :=
  if wornHere then .twice else if second then .once else .fresh

private theorem sideInfo {p : Bool} {t : Nat} (h : Stage v p k) (r : Phase b p t k) :
    unpack (mark v p) (p != b) = k ∧
    unpack (mark v p) (EncounterTrace.advance false t) = k := by
  rw [own h]
  cases k
  · obtain ⟨s,x⟩ := r
    rw [s,x]
    cases b <;> exact ⟨rfl,rfl⟩
  · obtain ⟨s,x⟩ := r
    rw [s,x]
    cases b <;> exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

theorem withHelp (h : Ready u b) (w : Cue) (n : Nat) (onNow : onAt u w n = true) :
    let v := run u w n
    let p := rightOn v
    unpack (mark v p) (p != b) = early v ∧
    unpack (mark v p) (EncounterTrace.advance false n) = early v := by
  obtain ⟨p,e,t⟩ := withPhase h w n onNow
  dsimp only
  rw [side e.frame,readBoth e]
  exact sideInfo e t

#print axioms withHelp

end RouteHandoff
