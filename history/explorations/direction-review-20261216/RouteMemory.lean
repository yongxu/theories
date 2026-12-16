import TrialTimes

/-!
# Does a switch have to read the paths?

Only the routing selector changes. GateRepair.service still sees and
repairs the physical paths. Each tick supplies the selector with the
active side (or silence) and the cue. It gets neither a clock nor the
work phase at startup. Every initial phase and every cue stream count.
-/

namespace RouteMemory

open WornPaths TwoPassages Restart

structure Selector (Q : Type) where
  init : Q
  keep : Q → Option Bool → Bool → Q
  send : Q → Bool → Bool → Bool

variable {Q : Type} (f : Selector Q) (u : Device) (c : Cue)

def event (v : Device) :=
  if running v then some (rightOn v) else none

def memory : Nat → Q
  | 0 => f.init
  | n+1 => f.keep (memory n) (event (run u c n)) (c n)

def Agrees (q : Q) (v : Device) (x : Bool) :=
  (leftOn v = true → f.send q false x = choose v.l x) ∧
  (rightOn v = true → f.send q true x = choose v.r x)

def Explains :=
  ∀ (v : Device) (p : Bool), Ready v p → ∀ (w : Cue) (n : Nat),
    Agrees f (memory f v w n) (run v w n) (w n)

/-- Independent replay. No reference to the original run or choices. -/
def replay : Nat → Device × Q
  | 0 => (u,f.init)
  | n+1 =>
    let z := replay n
    let v := z.1
    let q := z.2
    let x := c n
    (if FixedContact.any v.gates then operate v (f.send q false x) (f.send q true x)
     else GateRepair.service v, f.keep q (event v) x)

theorem equalStep (q : Q) (x : Bool) (eq : Agrees f q u x) :
    operate u (f.send q false x) (f.send q true x) =
      operate u (choose u.l x) (choose u.r x) := by
  unfold operate
  cases p : leftOn u <;> cases r : rightOn u
  · rfl
  · rw [eq.2 r]; rfl
  · rw [eq.1 p]; rfl
  · rw [eq.1 p,eq.2 r]

theorem duplicate (ok : Explains f) {b : Bool} (h : Ready u b) (n : Nat) :
    replay f u c n = (run u c n, memory f u c n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [replay,ih,run,memory,GateRepair.tick]
    dsimp only
    rw [equalStep f _ _ _ (ok u b h c n)]
    rfl

/-- Count successive emissions, saturating at two. A pause erases
the count even though the physical repair may take several more ticks. -/
inductive Count where
  | fresh | once | twice

def bump : Count → Count
  | .fresh => .once
  | .once | .twice => .twice

def counter : Selector Count where
  init := .fresh
  keep k e _ := if e.isSome then bump k else .fresh
  send k b x := match k with
    | .fresh | .once => x
    | .twice => !b

variable {u : Device} {c : Cue} {b : Bool} {t : Nat}

private theorem up (a : onAt u c t = true) :
    memory counter u c (t+1) = bump (memory counter u c t) := by
  unfold onAt at a
  rw [memory,event,if_pos a]
  rfl

private theorem reset (a : onAt u c t = false) :
    memory counter u c (t+1) = .fresh := by
  unfold onAt at a
  rw [memory,event,a]
  rfl

/-- A certificate for each *active* moment, including after maintenance.
'some b' in the last argument means that the other side has sent
here. No work phase is supplied to the switch. -/
def Stage (v : Device) (b : Bool) : Count → Prop
  | .fresh => Ready v b
  | .once => Form v b true none (some b)
  | .twice => SetBoth v b

theorem Stage.frame {v : Device} {k : Count} (e : Stage v b k) : Frame v b true := by
  cases k <;> exact e.1

/-- No clock or initial side is supplied to the basic selector. -/
def Phase (firstSide p : Bool) (t : Nat) : Count → Prop
  | .fresh => p = firstSide ∧ EncounterTrace.advance false t = false
  | .once => p = !firstSide ∧ EncounterTrace.advance false t = true
  | .twice => True

private def RightAt (b : Bool) (u : Device) (c : Cue) (t : Nat) :=
  onAt u c t = true → ∃ p, Stage (run u c t) p (memory counter u c t) ∧
    Phase b p t (memory counter u c t)

private theorem quiet (a : onAt u c t = false) : RightAt b u c t :=
  fun e => False.elim (Bool.noConfusion (a.symm.trans e))

private theorem oneSide {v : Device} {k : Count} {x : Bool}
    (h : Frame v b true) (p : counter.send k b x = choose (pathsAt v b) x) :
    Agrees counter k v x := by
  unfold Agrees
  rw [(outlets h).1,(outlets h).2]
  cases b
  · exact ⟨fun _ => p,fun e => False.elim (Bool.noConfusion e)⟩
  · exact ⟨fun e => False.elim (Bool.noConfusion e),fun _ => p⟩

private theorem arrived {m : Option Bool}
    (h : Form (run u c t) b true none m) (e : c t = !b) :
    Form (run u c (t+1)) (!b) true m (some (!b)) := by
  have z := (first h (c t)).1
  rw [e] at z
  rw [run,e]
  cases b <;> exact z

private theorem locked (h : SetBoth (run u c t) b) (k : memory counter u c t = .twice)
    (n : Nat) : RightAt b u c (t+n) := by
  have stay (m : Nat) : ∃ p, SetBoth (run u c (t+m)) p ∧ memory counter u c (t+m) = .twice := by
    induction m with
    | zero => exact ⟨b,h,k⟩
    | succ m ih =>
      obtain ⟨p,g,w⟩ := ih
      refine ⟨!p,?_,?_⟩
      · rw [Nat.add_succ,run,passing g.1]; exact stable g _
      · rw [Nat.add_succ,up (show onAt u c (t+m) = true from reads g.1),w]; rfl
  obtain ⟨p,g,w⟩ := stay n
  intro _
  rw [w]
  exact ⟨p,g,True.intro⟩

private theorem within (n : Nat) (h : Ready (run u c t) b)
    (k : memory counter u c t = .fresh) (even : EncounterTrace.advance false t = false) :
    RightAt b u c (t+n) := by
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    have here : RightAt b u c t := by
      intro _
      rw [k]
      exact ⟨b,h,rfl,even⟩
    by_cases e : c t = b
    · obtain ⟨_,a,d,g,z⟩ := short c t h e
      match n with
      | 0 => exact here
      | 1 => exact quiet a
      | 2 => exact quiet d
      | 3 => exact quiet g
      | j+4 =>
        rw [Nat.add_comm j 4,← Nat.add_assoc]
        exact ih j (Nat.lt_add_of_pos_right (by decide)) z (reset g)
          (by change (!(!(!(!EncounterTrace.advance false t)))) = false; rw [even]; rfl)
    have e0 : c t = !b := by revert e; cases c t <;> cases b <;> decide
    have a := arrived h e0
    have m : memory counter u c (t+1) = .once := by
      rw [up (show onAt u c t = true from reads h.1),k]; rfl
    have second : RightAt b u c (t+1) := by
      intro _
      rw [m]
      refine ⟨!b,a,rfl,?_⟩
      change (!EncounterTrace.advance false t) = true
      rw [even]; rfl
    by_cases e1 : c (t+1) = b
    · have d := arrived a (e1.trans (Bool.not_not b).symm)
      have g : SetBoth (run u c (t+2)) b := by cases b <;> exact d
      have p : memory counter u c (t+2) = .twice := by
        rw [up (show onAt u c (t+1) = true from reads a.1),m]; rfl
      match n with
      | 0 => exact here
      | 1 => exact second
      | j+2 => rw [Nat.add_comm j 2,← Nat.add_assoc]; exact locked g p j
    · have l : c (t+1) = !b := by revert e1; cases c (t+1) <;> cases b <;> decide
      obtain ⟨_,_,p,q,r,s,z⟩ := long c t h e0 l
      match n with
      | 0 => exact here
      | 1 => exact second
      | 2 => exact quiet p
      | 3 => exact quiet q
      | 4 => exact quiet r
      | 5 => exact quiet s
      | j+6 =>
        rw [Nat.add_comm j 6,← Nat.add_assoc]
        exact ih j (Nat.lt_add_of_pos_right (by decide)) z (reset s)
          (by change (!(!(!(!(!(!EncounterTrace.advance false t)))))) = false; rw [even]; rfl)

theorem withPhase (h : Ready u b) (w : Cue) (n : Nat) (onNow : onAt u w n = true) :
    ∃ p, Stage (run u w n) p (memory counter u w n) ∧ Phase b p n (memory counter u w n) := by
  have a := within (u := u) (c := w) (t := 0) (b := b) n h rfl rfl
  rw [Nat.zero_add] at a
  exact a onNow

theorem atWork (h : Ready u b) (w : Cue) (n : Nat) (onNow : onAt u w n = true) :
    ∃ p, Stage (run u w n) p (memory counter u w n) := by
  obtain ⟨p,e,_⟩ := withPhase h w n onNow
  exact ⟨p,e⟩

theorem agreesAt {v : Device} {k : Count} (x : Bool) (a : Stage v b k) :
    Agrees counter k v x := by
  apply oneSide a.frame
  cases k <;> rw [direction a.2.1] <;> rfl

theorem enough : Explains counter := by
  intro v p h w n
  cases a : onAt v w n with
  | true =>
    obtain ⟨b,e⟩ := atWork h w n a
    exact agreesAt _ e
  | false =>
    unfold onAt running at a
    obtain ⟨l,r⟩ := Bool.or_eq_false_iff.mp a
    unfold Agrees
    rw [l,r]
    exact ⟨fun e => False.elim (Bool.noConfusion e),fun e => False.elim (Bool.noConfusion e)⟩

#print axioms withPhase
#print axioms atWork

theorem sameHistory (h : Ready u b) (w : Cue) (n : Nat) :
    (replay counter u w n).1 = run u w n :=
  congrArg Prod.fst (duplicate counter u w enough h n)

#print axioms duplicate
#print axioms enough
#print axioms sameHistory

/-! The lower bound also applies if we ask to reproduce just the right
gate, not the controller's decision. At every tick there is at most one
active side. While it is active the next right gate is its destination. -/

def RightGate (s : Selector Q) :=
  ∀ (v : Device) (p : Bool), Ready v p → ∀ (w : Cue) (n : Nat),
    (replay s v w n).1.gates.2 = (run v w n).gates.2

theorem supplied (h : Ready u b) (w : Cue) (n : Nat) :
    GateRepair.Supply (run u w n) (EncounterTrace.advance b n) := by
  induction n with
  | zero => exact h.1.1
  | succ n z =>
    let p := EncounterTrace.advance b n
    have k : Frame (run u w n) p (gatesAt (run u w n) p) := ⟨z,rfl⟩
    change GateRepair.Supply (run u w (n+1)) (!p)
    rw [run,GateRepair.tick]
    by_cases g : FixedContact.any (run u w n).gates = true
    · rw [if_pos g]
      exact (WornPaths.shift k (choose _ (w n)) (choose _ (w n))).1
    · rw [if_neg g]; exact (GateRepair.funded z).2.2

theorem readoff (s : Selector Q) (q : Q) (x : Bool) {a : Bool}
    (h : Frame u b a)
    (e : (if FixedContact.any u.gates then operate u (s.send q false x) (s.send q true x)
      else GateRepair.service u).gates.2 = (GateRepair.tick u x).gates.2) :
    Agrees s q u x := by
  unfold Agrees
  by_cases g : FixedContact.any u.gates = true
  · rw [if_pos g,GateRepair.tick,if_pos g] at e
    change ((leftOn u && s.send q false x) || (rightOn u && s.send q true x)) =
      ((leftOn u && choose u.l x) || (rightOn u && choose u.r x)) at e
    rw [(outlets h).1,(outlets h).2] at e ⊢
    cases b <;> cases a
    · exact ⟨fun h => False.elim (Bool.noConfusion h),fun h => False.elim (Bool.noConfusion h)⟩
    · change (s.send q false x || false) = (choose u.l x || false) at e
      rw [Bool.or_false,Bool.or_false] at e
      exact ⟨fun _ => e,fun h => False.elim (Bool.noConfusion h)⟩
    · exact ⟨fun h => False.elim (Bool.noConfusion h),fun h => False.elim (Bool.noConfusion h)⟩
    · exact ⟨fun h => False.elim (Bool.noConfusion h),fun _ => e⟩
  · have off := Bool.or_eq_false_iff.mp (show (u.gates.1 || u.gates.2) = false from
      Bool.eq_false_iff.mpr g)
    unfold leftOn rightOn
    rw [off.1,off.2]
    exact ⟨fun h => False.elim (Bool.noConfusion h),fun h => False.elim (Bool.noConfusion h)⟩

theorem gateIff (s : Selector Q) : RightGate s ↔ Explains s := by
  constructor
  · intro h v p z w n
    have next (t : Nat)
        (a : replay s v w t = (run v w t, memory s v w t)) :
        Agrees s (memory s v w t) (run v w t) (w t) := by
      let b := EncounterTrace.advance p t
      have stock := supplied z w t
      have k := h v p z w (t+1)
      rw [replay,a,run] at k
      exact readoff s _ _ (b := b) (a := gatesAt (run v w t) b) ⟨stock,rfl⟩ k
    apply next n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [replay,ih,run,memory,GateRepair.tick]
      dsimp only
      rw [equalStep s _ _ _ (next n ih)]
      rfl
  · intro h v p z w n
    rw [duplicate s v w h z]

#print axioms gateIff

/-! Just three reachable prefixes already require three different
private states. All end with the same next active side (left). -/

private def freshDevice (p : Bool) := start false p false false false false
private def bits (x y z : Bool) : Cue
  | 0 => x
  | 1 => y
  | _+2 => z

/-- The distinguishing continuations are (left, left cue) and
(left, right cue) followed by (right, right cue). -/
theorem necessary (s : Selector Q) (gate : RightGate s) :
    ∃ x y z : Q, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have ok := (gateIff s).mp gate
  have req (p : Bool) (w : Cue) (n : Nat) :=
    ok (freshDevice p) p (initial _ _ _ _ _ _) w n
  let x := s.init
  let y := s.keep x (some true) false
  let z := s.keep (s.keep x (some false) true) (some true) false
  let now := fun q => s.send q false false
  let after := fun q => s.send (s.keep q (some false) true) true true
  have a : now x = false :=
    (req false (bits false false false) 0).1 (by decide +kernel)
  have p : now y = false :=
    (req true (bits false false false) 1).1 (by decide +kernel)
  have r : now z = true :=
    (req false (bits true false false) 2).1 (by decide +kernel)
  have i : after x = true :=
    (req false (bits true true true) 1).2 (by decide +kernel)
  have j : after y = false :=
    (req true (bits false true true) 2).2 (by decide +kernel)
  exact ⟨x,y,z,
    fun e => Bool.noConfusion (i.symm.trans ((congrArg after e).trans j)),
    fun e => Bool.noConfusion (a.symm.trans ((congrArg now e).trans r)),
    fun e => Bool.noConfusion (p.symm.trans ((congrArg now e).trans r))⟩

theorem bitFails (s : Selector Bool) : ¬ RightGate s := by
  intro ok
  obtain ⟨x,y,z,h⟩ := necessary s ok
  revert h
  cases x <;> cases y <;> cases z <;> decide

#print axioms necessary
#print axioms bitFails

/-! Swap the two input leads of one selector for one tick. Only the
argument of choose changes. The paths supplied to operate are untouched. -/

private def leads (p : Paths) (swap : Bool) :=
  if swap then (p.2,p.1) else p

def exchanged (v : Device) (side x : Bool) :=
  if FixedContact.any v.gates then
    operate v (choose (leads v.l (!side)) x) (choose (leads v.r side) x)
  else GateRepair.service v

private theorem blankSide {p : Paths} (h : Memory p none) (x sw : Bool) :
    choose (leads p sw) x = choose p x := by
  cases sw
  · rfl
  · exact (direction (m := none) (p := (p.2,p.1)) ⟨h.2,h.1⟩ x).trans (direction h x).symm

theorem early {a : Bool} {m : Option Bool}
    (h : Form u b a none m) (side x : Bool) : exchanged u side x = GateRepair.tick u x := by
  obtain ⟨l,r⟩ := outlets h.1
  have same :
      operate u (choose (leads u.l (!side)) x) (choose (leads u.r side) x) =
      advanceWith true u x := by
    cases b
    · rw [blankSide (p := u.l) h.2.1]
      have off : rightOn u = false := by rw [r]; cases a <;> rfl
      unfold advanceWith operate
      rw [off]
      rfl
    · rw [blankSide (p := u.r) h.2.1]
      have off : leftOn u = false := by rw [l]; cases a <;> rfl
      unfold advanceWith operate
      rw [off]
      rfl
  unfold exchanged GateRepair.tick
  rw [same]

/-- At either of the first two ticks, changing either switch's leads
does not change even the complete next state. -/
theorem tooSoon (h : Ready u b) (w : Cue) (side : Bool) :
    exchanged u side (w 0) = run u w 1 ∧
    exchanged (run u w 1) side (w 1) = run u w 2 := by
  have z := (first h (w 0)).1
  exact ⟨early h _ _,early z _ _⟩

theorem flip {p : Paths} {d : Bool} (h : Memory p (some d)) (y : Bool) :
    choose (p.2,p.1) y = !d := by
  have rev : Memory (p.2,p.1) (some (!d)) := by cases d <;> exact ⟨h.2,h.1⟩
  exact direction rev y

/-- Both starting sides, and arbitrary effective third cues. Read the
two actual destinations through the next pair of gates. -/
theorem third (h : Ready u b) (w : Cue) (fit : FitsFirst b w) (x y : Bool) :
    let v := run u w 2
    event v = some b ∧
    (GateRepair.tick v x).gates = (b,!b) ∧
    (exchanged v b y).gates = (!b,b) := by
  have a := arrived (u := u) (c := w) (t := 0) h fit.1
  have d := arrived a (fit.2.trans (Bool.not_not b).symm)
  have g : SetBoth (run u w 2) b := by cases b <;> exact d
  have yes : FixedContact.any (run u w 2).gates = true := by
    have o := g.1.2
    unfold FixedContact.any
    cases b
    · change (run u w 2).gates.1 = true at o
      rw [o]; rfl
    · change (run u w 2).gates.2 = true at o
      rw [o]; cases (run u w 2).gates.1 <;> rfl
  dsimp only
  obtain ⟨l,r⟩ := outlets g.1
  constructor
  · rw [event,reads g.1,r]; rfl
  have old := direction g.2.1 x
  have new := flip g.2.1 y
  rw [passing g.1,exchanged,if_pos yes]
  change (operate _ (choose _ x) (choose _ x)).gates = _ ∧ _
  unfold operate
  rw [l,r]
  cases b
  · change choose (run u w 2).l x = true at old
    change choose (leads (run u w 2).l (!false)) y = false at new
    rw [old,new]
    exact ⟨rfl,rfl⟩
  · change choose (run u w 2).r x = false at old
    change choose (leads (run u w 2).r true) y = true at new
    rw [old,new]
    exact ⟨rfl,rfl⟩

#print axioms tooSoon
#print axioms third

/-! Only one paired trial is available. x and y are the cues actually
heard, not the values printed on the two preparation forms. -/

def Seen (s : Selector Q) (x p : Bool) :=
  let play := replay s (freshDevice false) (bits true false x)
  (play 1).1.gates = (false,true) ∧ (play 2).1.gates = (true,false) ∧
    (play 3).1.gates = (!p,p)

theorem unconnected (s : Selector Q) {x y p q : Bool}
    (a : Seen s x p) (d : Seen s y q) (e : x = y) : p = q := by
  subst y
  exact congrArg Prod.snd (a.2.2.symm.trans d.2.2)

private def follow (g : Bool → Bool) : Selector Bool where
  init := false
  keep _ e _ := e.getD false
  send k _ x := if k then g x else x

private theorem possible (g : Bool → Bool) (x : Bool) :
    Seen (follow g) x (g x) := by
  refine ⟨rfl,rfl,?_⟩
  change ((true && !(g x)) || (false && !(g x)), (true && g x) || (false && g x)) = _
  cases g x <;> rfl

/-- Necessity even with unbounded memory by unconnected. Two states
are sufficient for every consistent pair. There is no claim about other
experiments matching this programmed alternative. -/
theorem paired (x y p q : Bool) :
    (∃ s : Selector Bool, Seen s x p ∧ Seen s y q) ↔ (x = y → p = q) := by
  constructor
  · rintro ⟨s,a,d⟩
    exact unconnected s a d
  · intro h
    let g : Bool → Bool := fun a => if a = x then p else q
    have l : g x = p := if_pos rfl
    have r : g y = q := by
      by_cases e : y = x
      · exact (if_pos e).trans (h e.symm)
      · exact if_neg e
    exact ⟨follow g,l ▸ possible g x,r ▸ possible g y⟩

/-- A common filled-in value plus a flipped cue permits every pair of
outputs. Prefilling the opposite value removes the confound. -/
theorem corrected (x p q : Bool) :
    (∃ s : Selector Bool, Seen s x p ∧ Seen s (!x) q) ∧
    ((∃ s : Selector Bool, Seen s x p ∧ Seen s (!(!x)) q) ↔ p = q) := by
  refine ⟨(paired _ _ _ _).mpr ?_,Iff.trans (paired _ _ _ _) ?_⟩
  · exact fun h => False.elim ((show x ≠ !x by cases x <;> decide) h)
  · exact ⟨fun h => h (Bool.not_not x).symm, fun h _ => h⟩

#print axioms unconnected
#print axioms paired
#print axioms corrected

end RouteMemory
