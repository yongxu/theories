import PrefixCost

/-!
# What exactly can be bought with one reactivation?

The queue and left cell keep one carrier each. The third cannot
expire at all. Once sent right, it forces the subsequent delivery
times, though the tags of the delivered carriers still change.
-/
namespace ReturnFuel
namespace Trials

open ReturnPass (Piece)

def AtMostOne (t : Trials) (admit : Stream → Prop) :=
  ∀ w, admit w → ∀ n, t.paid w n ≤ 1

variable {admit : Stream → Prop}

/-- Shut the outlet after the first tick. This is a restriction on
supply. The left return must still actually displace a carrier. -/
def once : Stream := fun i => i == 0

def execute (d : Piece) (p : Stream) (rule : Stream → Nat → Device → Bool)
    (w : Stream) : Nat → Device
  | 0 => initial d
  | n+1 =>
    let s := execute d p rule w n
    advance (p n) (w n) (rule w n s) s

def feedback (d : Piece) (p : Stream) (rule : Stream → Nat → Device → Bool) : Trials where
  tag := d
  go := execute d p rule
  input _ := p
  start _ := rfl
  move w n := ⟨rule w n (execute d p rule w n),rfl⟩

theorem feedbackStep (d : Piece) (p : Stream) (rule : Stream → Nat → Device → Bool)
    (w : Stream) (n : Nat) :
    let s := feedback d p rule
    s.state w (n+1) = (s.state w n).next (p n) (w n) (rule w n (s.go w n)) := project ..

def release (d : Piece) (turn : Stream → Stream) : Trials :=
  feedback d once (fun w n _ => turn w n)

theorem releaseStep (d : Piece) (turn : Stream → Stream) (w : Stream) (n : Nat) :
    (release d turn).state w (n+1) =
      ((release d turn).state w n).next (once n) (w n) (turn w n) := project ..

theorem onePaid (d : Piece) (turn : Stream → Stream) (w : Stream) (n : Nat) :
    (release d turn).paid w (n+1) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem within (d : Piece) (turn : Stream → Stream) (admit : Stream → Prop) :
    (release d turn).AtMostOne admit := by
  intro w _ n
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact Nat.le_of_eq (onePaid ..)

def outgoing : Frame := ⟨2,true,2,0,1⟩
def across : Frame := ⟨1,false,1,2,1⟩
def receiving : Frame := ⟨1,true,2,1,1⟩

/-- A single decision to bypass from tick k onwards. Before the
decision the two left carriers exchange, with an extra one in the queue
after the pulse. Only widths at k+1, k+3, ... enter the proof. -/
theorem released (d : Piece) (turn : Stream → Stream) (w : Stream) (k : Nat)
    (switch : ∀ n, turn w n = decide (k ≤ n)) (ok : ∀ j, w (k+1+2*j) = true) :
    Succeeds ((release d turn).state w) := by
  let f := (release d turn).state w
  have step (n : Nat) : f (n+1) = (f n).next (once n) (w n) (decide (k ≤ n)) := by
    unfold f
    rw [releaseStep,switch]
  have before (n : Nat) (h : n ≤ k) :
      f n = if n = 0 then (waiting 1).2 else (waiting 2).2 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [step, ih (by omega), decide_eq_false (by omega)]
      cases n <;> rfl
  have start : f (k+1) = outgoing := by
    rw [step, before k (Nat.le_refl _),decide_eq_true (Nat.le_refl _)]
    cases k <;> rfl
  have next (i : Nat) : f (k+1+i+1) = (f (k+1+i)).next false (w (k+1+i)) true := by
    rw [step,decide_eq_true (by omega),show once (k+1+i) = false from by simp [once]]
  have pair (j : Nat) :
      f (k+1+2*j+1) = across ∧ f (k+1+2*j+2) = receiving := by
    induction j with
    | zero =>
      have h := next 0
      rw [Nat.add_zero, start, ok 0] at h
      refine ⟨h,?_⟩
      rw [show k+1+2*0+2 = k+1+1+1 by omega,next 1,h]
      rfl
    | succ j ih =>
      have a : f (k+1+2*(j+1)+1) = across := by
        rw [next,ok,show k+1+2*(j+1) = k+1+2*j+2 by omega,ih.2]
        rfl
      refine ⟨a,?_⟩
      rw [show k+1+2*(j+1)+2 = k+1+(2*(j+1)+1)+1 by omega,next]
      rw [show k+1+(2*(j+1)+1) = k+1+2*(j+1)+1 by omega,a]
      rfl
  have after (n : Nat) (h : k+2 ≤ n) : f n = across ∨ f n = receiving := by
    let j := (n-(k+2))/2
    have alt : n = k+1+2*j+1 ∨ n = k+1+2*j+2 := by unfold j; omega
    rcases alt with a|a
    · exact .inl (by rw [a]; exact (pair _).1)
    · exact .inr (by rw [a]; exact (pair _).2)
  change Succeeds f
  refine ⟨?_,⟨k+2,?_⟩,?_⟩
  · intro n
    by_cases h : n ≤ k
    · rw [before n h]; split <;> exact ⟨Nat.succ_pos _,Nat.succ_pos _⟩
    by_cases a : n = k+1
    · rw [a,start]; exact ⟨Nat.succ_pos _,Nat.succ_pos _⟩
    rcases after n (by omega) with e|e <;> rw [e] <;> exact ⟨Nat.succ_pos _,Nat.succ_pos _⟩
  · intro n h
    rcases after n h with e|e <;> rw [e] <;> exact Nat.succ_pos _
  · intro n
    exact ⟨k+1+2*n+2,by omega,by dsimp only; rw [(pair n).2]; rfl⟩

/-- 'The prefix licenses those visits' can be an undecidable test of
the admitted class. This witness is an existence result. Two concrete
computable witnesses follow below. -/
noncomputable def ring (admit : Stream → Prop) (w : Stream) (n : Nat) : Bool := by
  classical
  exact decide (∃ i, i ≤ n ∧ Window admit w i)

private theorem signal (admit : Stream → Prop) (w : Stream) (n : Nat) :
    ring admit w n = true ↔ ∃ i, i ≤ n ∧ Window admit w i := by
  classical
  exact decide_eq_true_iff

private theorem transmit {w v : Stream} {n : Nat} (h : Agree n w v) :
    Window admit w n → Window admit v n := by
  intro a u hu hu' j
  exact a u hu (fun i hi => (h i hi).trans (hu' i hi)) j

theorem onPast (admit : Stream → Prop) (w v : Stream) (n : Nat) (h : Agree n w v) :
    ring admit w n = ring admit v n := by
  apply Bool.eq_iff_iff.mpr
  rw [signal,signal]
  constructor
  · rintro ⟨i,hi,a⟩
    exact ⟨i,hi,transmit (fun j hj => h j (by omega)) a⟩
  · rintro ⟨i,hi,a⟩
    exact ⟨i,hi,transmit (fun j hj => (h j (by omega)).symm) a⟩

theorem releaseFinite (d : Piece) (turn : Stream → Stream)
    (past : ∀ w v n, Agree (n+1) w v → turn w n = turn v n) :
    (release d turn).Finite admit := by
  intro w _ n
  refine ⟨n,fun v _ eq i hi => ?_⟩
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [releaseStep,releaseStep,ih (by omega),eq i hi,past w v i (fun j hj => eq j (by omega))]

private theorem first {P : Nat → Prop} (yes : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, P j → i ≤ j := by
  classical
  obtain ⟨i,h⟩ := yes
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases prev : ∃ j, j < i ∧ P j
    · obtain ⟨j,lt,hj⟩ := prev
      exact ih j lt hj
    · exact ⟨i,h,fun j hj => Nat.le_of_not_lt (fun lt => prev ⟨j,lt,hj⟩)⟩

theorem knownSuffices (d : Piece) (known : EventuallyKnown admit) :
    (release d (ring admit)).Wins admit := by
  intro w hw
  obtain ⟨k,can,least⟩ := first (known w hw)
  refine released d _ w k ?_ (can w hw (fun _ _ => rfl))
  intro n
  apply Bool.eq_iff_iff.mpr
  rw [signal,decide_eq_true_iff]
  exact ⟨fun ⟨j,jn,h⟩ => Nat.le_trans (least j h) jn,fun h => ⟨k,h,can⟩⟩

/-- Any finite preview, arbitrary withdrawals and arbitrary timing in
the forward direction. In the reverse, a past-only rule and a single
pulse at the initial exchange suffice. -/
theorem oneIff (d : Piece) (admit : Stream → Prop) :
    (∃ t : Trials, t.tag = d ∧ t.Finite admit ∧ t.Wins admit ∧ t.AtMostOne admit) ↔
    EventuallyKnown admit := by
  refine ⟨fun ⟨_,_,fin,win,cap⟩ => oneNeeded fin win cap,fun ok => ?_⟩
  exact ⟨release d (ring admit),rfl,releaseFinite _ _ (fun w v n h =>
      onPast _ w v n (fun i hi => h i (by omega))),knownSuffices d ok,within _ _ _⟩

def NoRelapse (w : Stream) := ∃ k, w = late k

/-- No oracle. Read only the current width on histories with at most
one switch from short to long. -/
theorem useCurrent (d : Piece) :
    let t := release d id
    t.Finite NoRelapse ∧ t.Wins NoRelapse ∧ t.AtMostOne NoRelapse := by
  refine ⟨releaseFinite _ _ (fun _ _ n h => h n (Nat.lt_succ_self _)),?_,within _ _ _⟩
  rintro w ⟨k,rfl⟩
  exact released d _ _ k (fun _ => rfl) (fun _ => decide_eq_true (by omega))

/-- Same class with the width wire removed. Even retaining the complete
local visit and arbitrary private memory, no uniform bill is possible
on the admitted single-switch histories themselves. -/
theorem localCost {M : Type} {rule : Control M} {m : M} {d : Piece} {p : Stream}
    (win : (localRun rule m d p).Wins NoRelapse) (b : Nat) :
    ∃ k, b < (localRun rule m d p).paid (late k) k := by
  let t := localRun rule m d p
  let short : Stream := fun _ => false
  have oil : Often (fun i => draws (p i) (t.go short i) = true) :=
    lateDraws (rule:=rule) (m:=m) (d:=d) (p:=p) (fun k => win (late k) ⟨k,rfl⟩)
  have high : ∃ k, b < t.paid short k := by
    suffices ∀ n, ∃ k, n ≤ t.paid short k from this (b+1)
    intro n
    induction n with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨i,hi⟩ := ih
      obtain ⟨j,ij,on⟩ := oil i
      refine ⟨j+1,?_⟩
      change n+1 ≤ t.paid short j + (draws (p j) (t.go short j)).toNat
      rw [on]
      exact Nat.succ_le_succ (Nat.le_trans hi (grows _ ij))
  obtain ⟨k,hk⟩ := high
  have same (i : Nat) (ik : i ≤ k) : play rule m d p (late k) i = play rule m d p short i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [play,play,ih (by omega),show late k i = false from decide_eq_false (by omega)]
  have bill (i : Nat) (ik : i ≤ k) : t.paid (late k) i = t.paid short i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change t.paid (late k) i + (draws (p i) (play rule m d p (late k) i).2).toNat =
        t.paid short i + (draws (p i) (play rule m d p short i).2).toNat
      rw [ih (by omega),same _ (by omega)]
  exact ⟨k,by change b < t.paid (late k) k; rw [bill _ (Nat.le_refl _)]; exact hk⟩

def OddOnly (w : Stream) := ∀ j, w (1+2*j) = true

/-- Fixed bypass with no width reading on an admitted class that can
include an infinity of short ticks. -/
theorem usePhase (d : Piece) :
    let t := release d (fun _ _ => true)
    t.Finite OddOnly ∧ t.Wins OddOnly ∧ t.AtMostOne OddOnly := by
  refine ⟨releaseFinite _ _ (fun _ _ _ _ => rfl),?_,within _ _ _⟩
  intro w hw
  exact released d _ w 0 (fun _ => (decide_eq_true (Nat.zero_le _)).symm) hw

#print axioms onePaid
#print axioms released
#print axioms onPast
#print axioms oneIff
#print axioms useCurrent
#print axioms localCost
#print axioms usePhase
end Trials
end ReturnFuel
