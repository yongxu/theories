import LeastSupply

/-!
# Two outlets on the same work line

Use JointTrace's actual facing ends. At the outer phase they are -7,-4,
at the inner phase -6,-5. Later we add a fixed two-site reader. A trace of
further erasures can include any number of empty lists (waiting).

If even one scheduled end comes back after clearing both, the *uninjured*
line must by then have produced a solid triple near the ends. If the
first withdrawal is deferred, five more ticks after that return suffice
to supply both at every later tick. The extra five cannot be reduced.
The claim concerns the scheduled ends, not recovery of the entire line.
-/
set_option autoImplicit false

namespace PairedDraw
open Dao.Core.LocalRegeneration JointTrace WorkReserve

def Ready (b : Bool) (s : State) := s (left b) = true ∧ s (right b) = true
def Dark (b : Bool) (s : State) := s (left b) = false ∧ s (right b) = false
def Triple (s : State) := ∃ a : Int, s a = true ∧ s (a+1) = true ∧ s (a+2) = true
def Near (s : State) := ∃ a : Int, -8 ≤ a ∧ a ≤ -5 ∧
  s a = true ∧ s (a+1) = true ∧ s (a+2) = true
def withdraw (b : Bool) (s : State) := remove [left b, right b] s

private theorem v13 (s : State) (i : Int) (x : s (i-2) = true) (y : s (i+1) = true) :
    step s i = true := by
  unfold step
  rw [x,y]
  cases s (i-1) <;> cases s (i+2) <;> rfl

private theorem v24 (s : State) (i : Int) (x : s (i-1) = true) (y : s (i+2) = true) :
    step s i = true := by
  unfold step
  rw [x,y]
  cases s (i-2) <;> cases s (i+1) <;> rfl

private theorem readyStep {b : Bool} {s : State} (h : Ready b s) : Ready (!b) (step s) := by
  obtain ⟨x,y⟩ := h
  cases b
  · exact ⟨v24 s (-6) x y,v13 s (-5) x y⟩
  · constructor
    · change fire (s (-9)) (s (-8)) (s (-6)) (s (-5)) = true
      change s (-6) = true at x
      change s (-5) = true at y
      rw [x,y]
      cases s (-9) <;> cases s (-8) <;> rfl
    · change fire (s (-6)) (s (-5)) (s (-3)) (s (-2)) = true
      change s (-6) = true at x
      change s (-5) = true at y
      rw [x,y]
      cases s (-3) <;> cases s (-2) <;> rfl

set_option maxHeartbeats 1150000 in
/-- At the *first* return the two missing votes must be replaced.
Together with the uncut votes they light three consecutive cells. -/
theorem localFork {b : Bool} {s t : State} (p : Ready b s) (h : Below t s) (d : Dark b t) :
    Dark (!b) (step t) ∨ Near (step s) := by
  obtain ⟨l,r⟩ := readyStep p
  obtain ⟨x,y⟩ := p
  obtain ⟨a,c⟩ := d
  cases b
  · change t (-7) = false at a
    change t (-4) = false at c
    cases u : step t (-6)
    · cases v : step t (-5)
      · exact .inl ⟨u,v⟩
      · change fire (t (-7)) (t (-6)) (t (-4)) (t (-3)) = true at v
        rw [a,c] at v
        have q : ∀ i j, fire false i false j = true → i = true ∧ j = true := by
          intro i j; cases i <;> cases j <;> decide
        obtain ⟨i,j⟩ := q _ _ v
        exact .inr ⟨-6,by decide,by decide,l,r,v13 s (-4) (h (-6) i) (h (-3) j)⟩
    · change fire (t (-8)) (t (-7)) (t (-5)) (t (-4)) = true at u
      rw [a,c] at u
      have q : ∀ i j, fire i false j false = true → i = true ∧ j = true := by
        intro i j; cases i <;> cases j <;> decide
      obtain ⟨i,j⟩ := q _ _ u
      exact .inr ⟨-7,by decide,by decide,v24 s (-7) (h (-8) i) (h (-5) j),l,r⟩
  · change s (-6) = true at x
    change s (-5) = true at y
    change t (-6) = false at a
    change t (-5) = false at c
    cases u : step t (-7)
    · cases v : step t (-4)
      · exact .inl ⟨u,v⟩
      · change fire (t (-6)) (t (-5)) (t (-3)) (t (-2)) = true at v
        rw [a,c] at v
        have q : ∀ i j, fire false false i j = true → i = true ∧ j = true := by
          intro i j; cases i <;> cases j <;> decide
        obtain ⟨i,j⟩ := q _ _ v
        have last : step s (-3) = true := by
          change fire (s (-5)) (s (-4)) (s (-2)) (s (-1)) = true
          rw [y,h (-2) j]
          cases s (-4) <;> cases s (-1) <;> rfl
        exact .inr ⟨-5,by decide,by decide,v24 s (-5) x (h (-3) i),r,last⟩
    · change fire (t (-9)) (t (-8)) (t (-6)) (t (-5)) = true at u
      rw [a,c] at u
      have q : ∀ i j, fire i j false false = true → i = true ∧ j = true := by
        intro i j; cases i <;> cases j <;> decide
      obtain ⟨i,j⟩ := q _ _ u
      exact .inr ⟨-8,by decide,by decide,v24 s (-8) (h (-9) i) x,l,v13 s (-6) (h (-8) j) y⟩

private theorem lower (s : State) (xs : List Int) : Below (remove xs s) s := by
  intro i h
  unfold remove at h
  cases u : s i
  · rw [u] at h
    exact False.elim (Bool.noConfusion h)
  · rfl

private theorem cleared (b : Bool) (s : State) : Dark b (withdraw b s) := by
  cases b <;> exact ⟨Bool.and_false _,Bool.and_false _⟩

private theorem shift (s : State) (n : Nat) : evolve (step s) n = evolve s (n+1) := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg step ih

/-- No periodicity assumption. The right side refers to the uncut orbit. -/
theorem alternative {b : Bool} {s t : State} (p : Ready b s) (h : Below t s)
    (d : Dark b t) (ds : List (List Int)) :
    Dark (nextPhase b ds) (erode t ds) ∨
    ∃ n : Nat, 0 < n ∧ n ≤ ds.length ∧ Near (evolve s n) := by
  induction ds generalizing b s t with
  | nil => exact .inl d
  | cons z ds ih =>
    have e : Dark b (remove z t) := by
      unfold Dark remove
      rw [d.1,d.2]
      exact ⟨rfl,rfl⟩
    have u : Below (remove z t) s := fun i v => h i (lower t z i v)
    rcases localFork p u e with gone | lit
    · rcases ih (readyStep p) (belowStep u) gone with off | ⟨n,_,bound,three⟩
      · exact .inl off
      · rw [shift] at three
        exact .inr ⟨n+1,Nat.zero_lt_succ n,Nat.succ_le_succ bound,three⟩
    · exact .inr ⟨1,Nat.zero_lt_succ 0,Nat.succ_le_succ (Nat.zero_le _),lit⟩

/-! ## A sufficient reserve for consecutive joint withdrawals -/

open TripleGrowth

def reserve := sites [-10,-9,-8,-7,-6,-5,-4,-3,-2,-1]

/-- Test a deterministic action for n+1 successive withdrawals. -/
def Serve : Nat → Bool → State → Prop
  | 0, b, s => Ready b s
  | n+1, b, s => Ready b s ∧ Serve n (!b) (step (withdraw b s))

def Forever (b : Bool) (s : State) := ∀ n, Serve n b s

private theorem liftCut {s t : State} (h : Below s t) (b : Bool) :
    Below (withdraw b s) (withdraw b t) := by
  intro i u
  have e := lower s [left b, right b] i u
  unfold withdraw remove at u ⊢
  rw [h i e]
  rw [e] at u
  exact u

private theorem maintains (b : Bool) : Below reserve (step (withdraw b reserve)) := by
  intro i v
  match i with
  | .ofNat _ => exact False.elim (Bool.noConfusion v)
  | .negSucc n =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => cases b <;> rfl
    | _+10 => exact False.elim (Bool.noConfusion v)

private theorem enough {s : State} (h : Below reserve s) (b : Bool) : Forever b s := by
  intro n
  have now {t : State} (u : Below reserve t) (c : Bool) : Ready c t := by
    cases c <;> exact ⟨u _ rfl,u _ rfl⟩
  induction n generalizing b s with
  | zero => exact now h b
  | succ n ih =>
    have f := belowStep (liftCut h b)
    exact ⟨now h b,ih (fun i l => f i (maintains b i l)) _⟩

private theorem contains {s : State} {l r : Int} (h : Solid s l r)
    (hl : l ≤ -10) (hr : -1 ≤ r) : Below reserve s := by
  intro i v
  apply h
  · match i with
    | .ofNat n => exact False.elim (Bool.noConfusion v)
    | .negSucc n =>
      match n with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => exact Int.le_trans hl (by decide)
      | _+10 => exact False.elim (Bool.noConfusion v)
  · match i with
    | .ofNat n => exact False.elim (Bool.noConfusion v)
    | .negSucc n =>
      match n with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => exact Int.le_trans (by decide) hr
      | _+10 => exact False.elim (Bool.noConfusion v)

private theorem solid {s : State} {a : Int}
    (h : s a = true ∧ s (a+1) = true ∧ s (a+2) = true) : Solid s a (a+2) := by
  intro i lo hi
  have e : i = a ∨ i = a+1 ∨ i = a+2 := by omega
  rcases e with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

private theorem add (s : State) (n m : Nat) : evolve (evolve s n) m = evolve s (n+m) := by
  induction m with
  | zero => rfl
  | succ _ ih => exact congrArg step ih

/-- A bound on a different schedule starting from the same initial line.
No guarantee of repair is made on the branch that has already consumed both. -/
theorem delay {b : Bool} {s t : State} (p : Ready b s) (h : Below t s) (d : Dark b t)
    (ds : List (List Int)) (back : ¬ Dark (nextPhase b ds) (erode t ds))
    (c : Bool) : Forever c (evolve s (ds.length + 5)) := by
  rcases alternative p h d ds with no | ⟨n,_,hn,a,lo,hi,three⟩
  · exact False.elim (back no)
  have fills := grows _ _ (solid three) (ds.length + 5 - n)
  rw [add,show n + (ds.length + 5 - n) = ds.length + 5 by omega] at fills
  exact enough (contains fills (by omega) (by omega)) c

/-! ## Exactly when can one wait for enough? -/

def wait : Nat → List (List Int)
  | 0 => []
  | n+1 => [] :: wait n

def Expands (s : State) := ∃ n, Triple (evolve s n)

def Sustainable (b : Bool) (s : State) :=
  ∃ n, Forever (nextPhase b (wait n)) (evolve s n)

/-- The prefix can contain arbitrary extra erasures. At the indicated tick,
both must actually be present. Afterwards one return on either scheduled
end suffices, with any further erasures allowed, and no other writes. -/
def Returns (b : Bool) (s : State) :=
  ∃ pre ds : List (List Int),
    let c := nextPhase b pre
    let u := erode s pre
    Ready c u ∧ ¬ Dark (nextPhase c ds) (erode (withdraw c u) ds)

private theorem waited (s : State) (n : Nat) : Same (erode s (wait n)) (evolve s n) := by
  induction n generalizing s with
  | zero => exact fun _ => rfl
  | succ n ih =>
    have e : Same (remove [] s) s := fun i => Bool.and_true (s i)
    have recur (t u : State) (h : Same t u) (m : Nat) : Same (evolve t m) (evolve u m) := by
      induction m with
      | zero => exact h
      | succ _ back => exact back.step
    rw [← shift]
    exact (ih _).trans (recur _ _ e.step n)

private theorem shadow (pre : List (List Int)) (s t : State) (h : Below t s) :
    Below (erode t pre) (evolve s pre.length) := by
  induction pre generalizing s t with
  | nil => exact h
  | cons z pre ih =>
    have e : Below (remove z t) s := fun i u => h i (lower t z i u)
    have v := ih _ _ (belowStep e)
    rw [shift] at v
    exact v

theorem fromRecord {b : Bool} {s : State} (pre ds : List (List Int))
    (p : Ready (nextPhase b pre) (erode s pre))
    (back : ¬ Dark (nextPhase (nextPhase b pre) ds)
      (erode (withdraw (nextPhase b pre) (erode s pre)) ds)) :
    Expands s ∧ ∀ c, Forever c (evolve s (pre.length + ds.length + 5)) := by
  let a := nextPhase b pre
  let u := erode s pre
  have m := shadow pre s s (fun _ l => l)
  have r : Ready a (evolve s pre.length) := ⟨m _ p.1,m _ p.2⟩
  have v : Below (withdraw a u) (evolve s pre.length) :=
    fun i h => m i (lower u [left a,right a] i h)
  have e := cleared a u
  constructor
  · rcases alternative r v e ds with off | ⟨n,_,_,j,_,_,x⟩
    · exact False.elim (back off)
    · refine ⟨pre.length+n,?_⟩
      rw [← add]
      exact ⟨j,x⟩
  · intro c
    rw [Nat.add_assoc,← add]
    exact delay r v e ds back c

private theorem serveAgain {s : State} {b : Bool} (h : Sustainable b s) : Returns b s := by
  obtain ⟨n,can⟩ := h
  have both := can 1
  let c := nextPhase b (wait n)
  have e := waited s n
  refine ⟨wait n,[[]],⟨(e _).trans both.1.1,(e _).trans both.1.2⟩,?_⟩
  intro off
  have v : Same (remove [] (withdraw c (erode s (wait n)))) (withdraw c (evolve s n)) :=
    fun i => (Bool.and_true _).trans (e.remove [left c,right c] i)
  exact Bool.noConfusion (off.1.symm.trans ((v.step _).trans both.2.1))

private theorem eventuallyFull {s : State} (h : Expands s) : ∃ n, Below reserve (evolve s n) := by
  obtain ⟨n,a,three⟩ := h
  have f := grows _ _ (solid three) (a.natAbs + 10)
  refine ⟨n + (a.natAbs + 10),?_⟩
  rw [← add]
  exact contains f (by omega) (by omega)

private theorem waitForGrowth {s : State} (h : Expands s) (b : Bool) : Sustainable b s := by
  obtain ⟨n,h⟩ := eventuallyFull h
  exact ⟨n,enough h _⟩

/-- The weak and strong tasks have exactly the same initial states,
in either starting phase. Their successful schedules need not be the same. -/
theorem capacity (s : State) (b : Bool) :
    (Returns b s ↔ Expands s) ∧ (Sustainable b s ↔ Expands s) := by
  have necessary : Returns b s → Expands s := by
    rintro ⟨pre,ds,h⟩
    exact (fromRecord (b := b) (s := s) pre ds h.1 h.2).1
  exact ⟨⟨necessary,fun h => serveAgain (waitForGrowth h b)⟩,
    ⟨fun h => necessary (serveAgain h),fun h => waitForGrowth h b⟩⟩

/-! ## The five extra ticks cannot be replaced by four -/

def exampleSeed := sites [-9,-8,-6,-5]

private theorem later {s : State} {b : Bool} (can : Forever b s) :
    Forever (!b) (step s) := by
  have up (n : Nat) (c : Bool) (u v : State) (h : Below u v) : Serve n c u → Serve n c v := by
    induction n generalizing c u v with
    | zero =>
      intro ok
      exact ⟨h _ ok.1,h _ ok.2⟩
    | succ _ ih =>
      intro ok
      exact ⟨⟨h _ ok.1.1,h _ ok.1.2⟩,ih _ _ _ (belowStep (liftCut h c)) ok.2⟩
  intro n
  exact up n (!b) _ _ (belowStep (lower s [left b,right b])) (can (n+1)).2

private theorem tooSoon : ¬ Forever false (evolve exampleSeed 5) := by
  let s1 := sites [-10,-8,-7,-6,-4]
  let s2 := sites [-9,-8,-7,-6,-5]
  let s3 := sites [-10,-9,-8,-7,-6,-5,-4]
  let s4 := sites [-11,-10,-9,-8,-7,-6,-5,-4,-3]
  let s5 := sites [-12,-11,-10,-9,-8,-7,-6,-5,-4,-3,-2]
  have a : Same (step exampleSeed) s1 := checked rfl (fun _ => rfl)
  have b : Same (step s1) s2 := checked rfl (fun _ => rfl)
  have c : Same (step s2) s3 := checked rfl (fun _ => rfl)
  have d : Same (step s3) s4 := checked rfl (fun _ => rfl)
  have e : Same (step s4) s5 := by
    refine checked rfl ?_
    intro i
    match i with | 0 | _+1 => rfl
  have eq : Same (evolve exampleSeed 5) s5 :=
    (((a.step.trans b).step.trans c).step.trans d).step.trans e
  have one := (eq.remove [left false,right false]).step
  have two := (one.remove [left true,right true]).step
  intro ok
  have miss := (two (-4)).symm.trans (ok 2).2.2.2
  exact Bool.noConfusion miss

/-- Tick zero is the proposed joint withdrawal. At tick one the left
end alone is already back. On the *alternative* uncut line sustained
service is first possible at tick six, not on the damaged branch. -/
theorem sharp :
    let s := exampleSeed
    Ready true s ∧ step (withdraw true s) (left false) = true ∧
    step (withdraw true s) (right false) = false ∧
    (∀ n, n ≤ 5 → ¬ Forever (nextPhase true (wait n)) (evolve s n)) ∧
    Forever true (evolve s 6) := by
  have p : Ready true exampleSeed := ⟨rfl,rfl⟩
  refine ⟨p,rfl,rfl,?_,?_⟩
  · intro n bound yes
    match n with
    | 0 => exact tooSoon (later (later (later (later (later yes)))))
    | 1 => exact tooSoon (later (later (later (later yes))))
    | 2 => exact tooSoon (later (later (later yes)))
    | 3 => exact tooSoon (later (later yes))
    | 4 => exact tooSoon (later yes)
    | 5 => exact tooSoon yes
    | _+6 => exact (Nat.not_succ_le_self 5) (Nat.le_trans (Nat.le_add_left _ _) bound)
  · have gone : ¬ Dark (nextPhase true [[]]) (erode (withdraw true exampleSeed) [[]]) := by
      intro f
      exact Bool.noConfusion f.1
    exact delay p (lower exampleSeed [left true,right true]) (cleared true _) [[]] gone true

/-! ## Application to the two-phase supplies used in LeastSupply -/

/-- The two-phase assumption and a single joint withdrawal with any
return already force the entire line to be lit in both phases. -/
theorem onSupply {w : Bool → State} (h : LeastSupply.Supplies w) (b : Bool) :
    Returns b (w b) ↔ ∀ c i, w c i = true := by
  rw [(capacity (w b) b).1]
  constructor
  · rintro ⟨n,a,three⟩
    have cycle : Same (step (step (w b))) (w b) := by
      apply (h.idle b).step.trans
      cases b <;> exact h.idle _
    have twice (m : Nat) : Same (evolve (w b) (m+m)) (w b) := by
      induction m with
      | zero => exact fun _ => rfl
      | succ m ih =>
        rw [show m+1+(m+1) = m+m+1+1 by omega]
        exact ih.step.step.trans cycle
    have lit (i : Int) : w b i = true := by
      let m := n + (i-a).natAbs
      have spread := grows _ _ (solid three) (m+m-n)
      rw [add,show n + (m+m-n) = m+m by unfold m; omega] at spread
      exact (twice m i).symm.trans (spread i (by unfold m; omega) (by unfold m; omega))
    have next (i : Int) : w (!b) i = true :=
      (h.idle b i).symm.trans (v13 (w b) i (lit _) (lit _))
    intro c i
    cases c <;> cases b <;> first | exact lit i | exact next i
  · intro all
    exact ⟨0,0,all _ _,all _ _,all _ _⟩

/-- Directly consumes the already proved single-draw supply, without
assuming that the pair of single-draw promises composes. -/
theorem sixLights (b : Bool) : ¬ Returns b (FixedContact.small b true) := by
  intro back
  have all := (onSupply LeastSupply.enough b).mp back
  exact Bool.noConfusion (all false 1)

/-! ## Deciding whether to start, without first taking anything -/

/-- A fixed reader checks the same two inner sites twice. It does not
follow the phase of the outlets. Both samples are taken before harvesting. -/
def Signal (s : State) (n : Nat) :=
  Ready true (evolve s n) ∧ Ready true (evolve s (n+1))

/-- A common four-site lower bound suffices. This form can be used
when lifting the action to rows with different neighbours. -/
theorem fromFour {s : State} (four : Solid s (-7) (-4)) (b : Bool) :
    Forever b (evolve s 3) := by
  have a := stepSolid _ _ _ (by decide) four
  have u := stepSolid _ _ _ (by decide) a
  have v := stepSolid _ _ _ (by decide) u
  exact enough (contains v (by decide) (by decide)) b

theorem confirmed {s : State} {n : Nat} (sig : Signal s n) (b : Bool) :
    Forever b (evolve s (n+1+3)) := by
  have outside := readyStep sig.1
  have inside := sig.2
  have four : Solid (evolve s (n+1)) (-7) (-4) := by
    intro i lo hi
    have c : i = -7 ∨ i = -6 ∨ i = -5 ∨ i = -4 := by omega
    rcases c with rfl | rfl | rfl | rfl
    · exact outside.1
    · exact inside.1
    · exact inside.2
    · exact outside.2
  exact fromFour four b

theorem signalIff (b : Bool) (s : State) :
    (∃ n, Signal s n) ↔ Sustainable b s := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n+1+3,confirmed h _⟩
  · intro h
    obtain ⟨n,v⟩ := eventuallyFull ((capacity s b).2.mp h)
    have q : Below reserve (evolve s (n+1)) := fun i e =>
      belowStep (fun j u => v j (lower reserve [left true,right true] j u)) i (maintains true i e)
    exact ⟨n,⟨v _ rfl,v _ rfl⟩,q _ rfl,q _ rfl⟩

private theorem seenAlways {b : Bool} {s : State} (p : Ready b s) (n : Nat) :
    Ready (nextPhase b (wait n)) (evolve s n) := by
  induction n generalizing b s with
  | zero => exact p
  | succ _ ih =>
    rw [← shift]
    exact ih (readyStep p)

/-- In contrast, observing both scheduled sites forever without touching
the line yields identical pairs of bits for two opposite answers. -/
theorem blind (b : Bool) :
    let a := FixedContact.small b true
    let z := reserve
    (∀ n, Ready (nextPhase b (wait n)) (evolve a n) ∧
      Ready (nextPhase b (wait n)) (evolve z n)) ∧
    ¬ Sustainable b a ∧ Sustainable b z := by
  have p : Ready b (FixedContact.small b true) :=
    ⟨LeastSupply.enough.haveL b,LeastSupply.enough.haveR b⟩
  have q : Ready b reserve := by cases b <;> exact ⟨rfl,rfl⟩
  exact ⟨fun n => ⟨seenAlways p n,seenAlways q n⟩,
    fun x => sixLights b (serveAgain x),0,enough (s := reserve) (fun _ e => e) b⟩

/-- The first consecutive positive samples are at 2 and 3.
Two more ticks fail. Three work, for the very same seed as in sharp. -/
theorem signalSharp :
    ¬ Signal exampleSeed 0 ∧ ¬ Signal exampleSeed 1 ∧ Signal exampleSeed 2 ∧
    ¬ Forever false (evolve exampleSeed 5) ∧ Forever true (evolve exampleSeed 6) := by
  have h : Signal exampleSeed 2 := ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  exact ⟨fun bad => Bool.noConfusion bad.2.2,fun bad => Bool.noConfusion bad.1.2,
    h,tooSoon,confirmed h true⟩

#print axioms localFork
#print axioms alternative
#print axioms delay
#print axioms fromRecord
#print axioms capacity
#print axioms sharp
#print axioms onSupply
#print axioms sixLights
#print axioms fromFour
#print axioms confirmed
#print axioms signalIff
#print axioms blind
#print axioms signalSharp

end PairedDraw
