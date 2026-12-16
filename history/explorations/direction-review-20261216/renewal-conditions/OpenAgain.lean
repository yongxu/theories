import ReturnFuel

/-!
# Which pulse schedules let the junction find a late recovery?

Width affects only a new landing. Pulses are opportunities, never
credits in the absence of a returning left carrier and a worn one.
The target combines uninterrupted supply to the queue and left cell
with eventual continued occupancy of the right cell and fresh reports.
-/
namespace ReturnFuel

open ReturnPass (Piece)
open ReturnMeeting (Visit see)

abbrev Stream := Nat → Bool
def Often (p : Nat → Prop) := ∀ k, ∃ n, k ≤ n ∧ p n
def Recurrent (power : Stream) := Often fun n => power n = true
def Lasting (width : Stream) := ∃ k, ∀ n, k ≤ n → width n = true

variable {M : Type}

abbrev Control (M : Type) := M → Visit → M × Bool

def play (rule : Control M) (seed : M) (d : Piece) (power width : Stream) :
    Nat → M × Device
  | 0 => (seed, initial d)
  | n+1 =>
    let (m,s) := play rule seed d power width n
    let (next,divert) := rule m (see s.live)
    (next, advance (power n) (width n) divert s)

def viable (f : Frame) := 0 < f.q ∧ 0 < f.l

def Succeeds (run : Nat → Frame) : Prop :=
  (∀ n, viable (run n)) ∧
  (∃ k, ∀ n, k ≤ n → 0 < (run n).r) ∧
  Often (fun n => (run n).evidence = true)

def Finds (rule : Control M) (seed : M) (d : Piece) (power : Stream) : Prop :=
  ∀ w, Lasting w → Succeeds (fun n => view (play rule seed d power w n).2)

/-- Store only the previous departure side, refreshed even on a failed
right visit. Wait for three in the queue to start. With two, continue
a trial in progress but do not start a new one. -/
def divert (previous right : Bool) (q : Nat) :=
  right || decide (3 ≤ q) || (previous && decide (2 ≤ q))

def remember : Control Bool := fun prev v => (v.right, divert prev v.right v.stock.length)

abbrev Marked := Bool × Frame
def mark (x : Marked) (power width : Bool) : Marked :=
  (x.2.right, x.2.next power width (divert x.1 x.2.right x.2.q))

def path (d : Piece) (power width : Stream) (n : Nat) : Marked :=
  let z := play remember false d power width n
  (z.1, view z.2)

theorem march (d : Piece) (p w : Stream) (n : Nat) :
    path d p w (n+1) = mark (path d p w n) (p n) (w n) := by
  simp only [path, play, remember, project]
  rfl

/-- All shapes after the five ticks of warm-up. The last parameter of
each frame counts retired material, not a signal available to the rule. -/
def waiting (q : Nat) : Marked := (false,⟨q,false,2,0,3-q⟩)
def launching : Marked := (false,⟨3,true,2,0,0⟩)
def left (w : Bool) : Marked := (true,⟨2,false,1,if w then 2 else 1,0⟩)
def right (w : Bool) : Marked :=
  (false,⟨2,true,2,if w then 1 else 0,if w then 0 else 1⟩)
def missed (w : Bool) : Marked := (true,⟨1,false,1,if w then 2 else 1,1⟩)
def clearing (q : Nat) : Marked := (false,⟨q,false,2,1,2-q⟩)

inductive Reach : Marked → Prop where
  | wait1 : Reach (waiting 1)
  | wait2 : Reach (waiting 2)
  | wait3 : Reach (waiting 3)
  | probe : Reach launching
  | here (w : Bool) : Reach (left w)
  | there (w : Bool) : Reach (right w)
  | miss (w : Bool) : Reach (missed w)
  | clear1 : Reach (clearing 1)
  | clear2 : Reach (clearing 2)

theorem progress {s : Marked} (h : Reach s) (p w : Bool) : Reach (mark s p w) := by
  cases h with
  | wait1 => cases p; exact .wait1; exact .wait2
  | wait2 => cases p; exact .wait2; exact .wait3
  | wait3 => cases p <;> exact .probe
  | probe => cases p <;> exact .here w
  | here b =>
    cases b
    · cases p <;> exact .there false
    · cases p <;> exact .there true
  | there b =>
    cases b
    · cases p <;> exact .miss w
    · cases p <;> exact .here w
  | miss b =>
    cases b <;> cases p
    · exact .wait1
    · exact .wait2
    · exact .clear1
    · exact .clear2
  | clear1 => cases p; exact .wait1; exact .wait2
  | clear2 => cases p <;> exact .wait2

theorem reachable (d : Piece) (p w : Stream) (n : Nat) : Reach (path d p w n) := by
  induction n with
  | zero => exact .wait1
  | succ n ih => rw [march]; exact progress ih _ _

theorem safe (d : Piece) (p w : Stream) (n : Nat) :
    viable (view (play remember false d p w n).2) := by
  change viable (path d p w n).2
  suffices ∀ s : Marked, Reach s → viable s.2 from this _ (reachable d p w n)
  intro s h
  cases h <;> exact ⟨Nat.succ_pos _, Nat.succ_pos _⟩

/-- While the right side is long we either already have a complete pair,
or each actual pulse lowers a finite upper bound on the distance to it.
A pulse during a forced passage need not be drawn. -/
def rank (s : Marked) : Nat :=
  let f := s.2
  if f.right then
    if f.q == 3 then 1 else if f.r == 0 then 7 else 0
  else if s.1 then
    if f.q == 1 then 6 else if f.r == 1 then 8 else 0
  else if f.r == 1 then 5 else 5-f.q

theorem decrease {s : Marked} (h : Reach s) (p : Bool) :
    rank (mark s p true) ≤ rank s ∧
    (0 < rank s → p = true → rank (mark s p true) < rank s) := by
  cases h with
  | here b | there b | miss b => cases p <;> cases b <;> decide
  | _ => cases p <;> decide

theorem settled {s : Marked} (h : Reach s) (z : rank s = 0) (p : Bool) :
    0 < s.2.r ∧ (s.2.evidence = true ∨ (mark s p true).2.evidence = true) := by
  cases h with
  | here b => cases b; contradiction; cases p <;> exact ⟨by decide,.inr rfl⟩
  | there b => cases b; contradiction; exact ⟨by decide,.inl rfl⟩
  | _ => contradiction


/-- A minimum over a nonempty tail, without a bound on its location. -/
private theorem minimum (f : Nat → Nat) (k : Nat) :
    ∃ n, k ≤ n ∧ ∀ m, k ≤ m → f n ≤ f m := by
  classical
  suffices ∀ b n, k ≤ n → f n < b → ∃ j, k ≤ j ∧ ∀ m, k ≤ m → f j ≤ f m from
    this _ k (Nat.le_refl k) (Nat.lt_succ_self _)
  intro b
  induction b with
  | zero => intro n _ lt; exact False.elim (Nat.not_lt_zero _ lt)
  | succ b ih =>
    intro n kn lt
    by_cases h : ∃ m, k ≤ m ∧ f m < f n
    · obtain ⟨m,km,lower⟩ := h
      exact ih m km (Nat.lt_of_lt_of_le lower (Nat.le_of_lt_succ lt))
    · refine ⟨n,kn,fun m km => ?_⟩
      exact Nat.le_of_not_lt (fun bad => h ⟨m,km,bad⟩)

/-- The route is fixed once and for all, independently of both schedules.
After the last shortening, every step preserves or decreases rank. A
pulse at positive rank decreases it strictly. -/
theorem enough (d : Piece) {p : Stream} (power : Recurrent p) :
    Finds remember false d p := by
  intro w wide
  obtain ⟨k,hk⟩ := wide
  let r := fun n => rank (path d p w n)
  have step (n : Nat) (kn : k ≤ n) :
      r (n+1) ≤ r n ∧ (0 < r n → p n = true → r (n+1) < r n) := by
    unfold r
    rw [march,hk n kn]
    exact decrease (reachable d p w n) _
  obtain ⟨j,kj,least⟩ := minimum r k
  obtain ⟨m,jm,pm⟩ := power j
  have small (n : Nat) (jn : j ≤ n) : r n ≤ r j := by
    induction jn with
    | refl => exact Nat.le_refl _
    | @step n jn ih => exact Nat.le_trans (step n (Nat.le_trans kj jn)).1 ih
  have zero : r j = 0 := by
    apply Classical.byContradiction; intro bad
    have pos := Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero bad) (least m (Nat.le_trans kj jm))
    have lt := (step m (Nat.le_trans kj jm)).2 pos pm
    exact Nat.not_lt_of_le (least (m+1) (by omega)) (Nat.lt_of_lt_of_le lt (small m jm))
  have pair (n : Nat) (jn : j ≤ n) :
      0 < (path d p w n).2.r ∧
      ((path d p w n).2.evidence = true ∨ (path d p w (n+1)).2.evidence = true) := by
    rw [march,hk n (Nat.le_trans kj jn)]
    exact settled (reachable d p w n) (Nat.eq_zero_of_le_zero (by have := small n jn; change r n ≤ 0; omega)) _
  refine ⟨safe d p w, ⟨j,fun n jn => (pair n jn).1⟩, ?_⟩
  intro i
  rcases (pair (max i j) (Nat.le_max_right _ _)).2 with h | h
  · exact ⟨max i j,Nat.le_max_left _ _,h⟩
  · exact ⟨max i j + 1,by omega,h⟩


/-- After a short landing the other side must be visited before
the next right arrival. No carrier can come back from the right. -/
def Short (f : Frame) := f.r ≤ 1 ∧ (f.right = true → f.r = 0)

theorem staysShort {s : Frame} (h : Short s) (p b : Bool) :
    Short (s.next p false b) := by
  rcases s with ⟨q,dir,l,r,d⟩
  have small : r ≤ 1 := h.1
  have aged : r - 1 = 0 := Nat.sub_eq_zero_of_le small
  cases q with
  | zero => exact ⟨by change r - 1 ≤ 1; omega,fun _ => aged⟩
  | succ n =>
    cases dir
    · exact ⟨by change r - 1 ≤ 1; omega,fun _ => aged⟩
    · have miss : r = 0 := h.2 rfl
      subst r
      exact ⟨Nat.le_refl _,fun e => Bool.noConfusion e⟩

theorem cost {s : Frame} (h : Short s) (b : Bool) :
    (s.next false false b).q ≤ s.q ∧
    (0 < s.q → s.right = true → (s.next false false b).q < s.q) := by
  rcases s with ⟨q,dir,l,r,d⟩
  cases q with
  | zero => exact ⟨Nat.le_refl _,fun bad => False.elim (Nat.not_lt_zero _ bad)⟩
  | succ n =>
    cases dir
    · refine ⟨?_,fun _ e => Bool.noConfusion e⟩
      cases l <;> first | exact Nat.le_refl _ | exact Nat.le_succ _
    · have miss : r = 0 := h.2 rfl
      subst r
      exact ⟨Nat.le_succ _,fun _ _ => Nat.lt_succ_self _⟩

def late (k : Nat) : Stream := fun n => decide (k ≤ n)

theorem opens (k : Nat) : Lasting (late k) :=
  ⟨k,fun _ kn => decide_eq_true kn⟩

/-- The new lifetime affects the state only when there is an actual
delivery to the right. No control can read it on the left. -/
theorem unchanged (s : Device) (p b : Bool) (h : s.live.right = false) (w : Bool) :
    advance p w b s = advance p false b s := by
  rcases s with ⟨⟨q,r,l,t⟩,d⟩
  change r = false at h
  subst r
  cases q <;> rfl

/-- If a controller could find arbitrarily late recovery while drawing
only finitely often on the always-short history, that last stock would
have to pay for arbitrarily many misses. This uses the actual contacts,
not the frequency of the offered pulses. -/
theorem lateDraws {rule : Control M} {m : M} {p : Stream} {d : Piece}
    (works : ∀ k, Succeeds (fun n => view (play rule m d p (late k) n).2)) :
    Often (fun n => draws (p n) (play rule m d p (fun _ => false) n).2 = true) := by
  intro k
  apply Classical.byContradiction
  intro stop
  let go := play rule m d p (fun _ => false)
  let f := fun n => view (go n).2
  have off (n : Nat) (kn : k ≤ n) (b : Bool) :
      (f n).next (p n) false b = (f n).next false false b := by
    have no : (f n).spend (p n) = false :=
      (spends _ _).trans (Bool.eq_false_iff.mpr (fun hit => stop ⟨n,kn,hit⟩))
    unfold Frame.next
    rw [no]
    rfl
  let turn := fun n => (rule (go n).1 (see (go n).2.live)).2
  have step (n : Nat) : f (n+1) = (f n).next (p n) false (turn n) := project _ _ _ _
  have short (n : Nat) : Short (f n) := by
    induction n with
    | zero => exact ⟨Nat.zero_le 1,fun h => Bool.noConfusion h⟩
    | succ n ih => rw [step]; exact staysShort ih _ _
  have same (j n : Nat) (nj : n ≤ j) :
      play rule m d p (late j) n = go n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have prev := ih (Nat.le_of_succ_le nj)
      have no : late j n = false := decide_eq_false (by omega)
      rw [play,prev,no]
      rfl
  have alive (n : Nat) : 0 < (f n).q := by
    have a := (works n).1 n
    dsimp only at a
    rw [same n n (Nat.le_refl _)] at a
    exact a.1
  obtain ⟨j,kj,least⟩ := minimum (fun n => (f n).q) k
  have stable (n : Nat) (jn : j ≤ n) : (f n).q ≤ (f j).q := by
    induction jn with
    | refl => exact Nat.le_refl _
    | @step n jn ih =>
      rw [step,off n (Nat.le_trans kj jn) _]
      exact Nat.le_trans (cost (short n) _).1 ih
  have avoided (n : Nat) (jn : j ≤ n) : (go n).2.live.right = false := by
    apply Bool.eq_false_iff.mpr
    intro trip
    have lt : (f (n+1)).q < (f n).q := by
      rw [step,off n (Nat.le_trans kj jn) _]
      exact (cost (short n) _).2 (alive n) trip
    exact Nat.not_lt_of_le (least (n+1) (by omega)) (Nat.lt_of_lt_of_le lt (stable n jn))
  have forever (n : Nat) (jn : j ≤ n) : play rule m d p (late j) n = go n := by
    induction jn with
    | refl => exact same j j (Nat.le_refl _)
    | @step n jn ih =>
      rw [play,ih]
      exact congrArg (fun x => ((rule (go n).1 (see (go n).2.live)).1,x))
        (unchanged (go n).2 _ (turn n) (avoided n jn) _)
  obtain ⟨n,jn,yes⟩ := (works j).2.2 j
  dsimp only at yes
  rw [forever n jn,observes,report,avoided n jn] at yes
  exact Bool.noConfusion yes

theorem mustDraw {rule : Control M} {m : M} {p : Stream} {d : Piece}
    (works : Finds rule m d p) :
    Often (fun n => draws (p n) (play rule m d p (fun _ => false) n).2 = true) :=
  lateDraws (fun k => works (late k) (opens k))

theorem necessary {rule : Control M} {m : M} {p : Stream} {d : Piece}
    (works : Finds rule m d p) : Recurrent p := by
  intro k
  obtain ⟨n,kn,hit⟩ := mustDraw works k
  refine ⟨n,kn,?_⟩
  cases h : p n
  · rw [h] at hit; exact Bool.noConfusion hit
  · exact h

theorem possibleIff (d : Piece) (p : Stream) :
    (∃ (M : Type) (rule : Control M) (seed : M), Finds rule seed d p) ↔ Recurrent p :=
  ⟨fun ⟨_,_,_,ok⟩ => necessary ok, fun h => ⟨Bool,remember,false,enough d h⟩⟩

def clock (first : Bool) : Stream
  | 0 => first
  | n+1 => !clock first n

theorem pulses (first : Bool) : Recurrent (clock first) := by
  intro k
  cases h : clock first k
  · exact ⟨k+1,Nat.le_succ _,by change (!clock first k) = true; rw [h]; rfl⟩
  · exact ⟨k,Nat.le_refl _,h⟩

#print axioms safe
#print axioms enough
#print axioms lateDraws
#print axioms mustDraw
#print axioms necessary
#print axioms possibleIff
end ReturnFuel
