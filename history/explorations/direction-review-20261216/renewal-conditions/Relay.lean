import OneCharge

/-!
# The waiting cell can operate both the switch and the inlet

A left exchange with only one carrier queued and no pressure drives
a reactivation. Otherwise we draw nothing. With two queued the junction
may wait for permission to start. Once started, only the old linkage
decides whether to continue the alternating visits.
-/
namespace ReturnFuel.Relay

open Trials
open ReturnPass (Piece)
open ReturnPressure (pressure)

/-- The optional permission concerns the *start* of an attempt only.
Its arguments are number of short right landings, widths and time. -/
abbrev Permit := Nat → Stream → Nat → Bool
def free : Permit := fun _ _ _ => true

def route (a : Bool) (s : Device) : Bool :=
  s.live.right || pressure s.live || (decide (2 ≤ s.live.stock.length) && a)

def engage (s : Device) : Bool :=
  !s.live.right && !pressure s.live && s.live.stock.length == 1

def delivery (d : Piece) (p : Stream) (u : Permit) (w : Stream) : Nat → Nat × Device
  | 0 => (0,initial d)
  | i+1 =>
    let (b,s) := delivery d p u w i
    let t := advance (p i && engage s) (w i) (route (u b w i) s) s
    (b + (s.live.right && !w i).toNat,t)

def trial (d : Piece) (p : Stream) (u : Permit) : Trials where
  tag := d
  go w i := (delivery d p u w i).2
  input w i := p i && engage (delivery d p u w i).2
  start _ := rfl
  move w i :=
    let z := delivery d p u w i
    ⟨route (u z.1 w i) z.2,rfl⟩

variable (d : Piece) (p : Stream) (u : Permit) (w : Stream)

theorem access : (trial d p u).Uses p := by
  intro v i h
  exact (Bool.and_eq_true _ _ |>.mp h).1

theorem samePast (past : ∀ b w v i, Agree i w v → u b w i = u b v i)
    {x v : Stream} {n : Nat} (h : Agree n x v) :
    delivery d p u x n = delivery d p u v n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [delivery,delivery,ih (fun j hj => h j (by omega)),h i (Nat.lt_succ_self _)]
    simp only [past _ x v i (fun j hj => h j (by omega))]

theorem finite (admit : Stream → Prop)
    (past : ∀ b w v i, Agree i w v → u b w i = u b v i) :
    (trial d p u).Finite admit := by
  intro x _ n
  refine ⟨n,fun v _ h i hi => ?_⟩
  exact congrArg (fun a : Nat × Device => view a.2)
    (samePast d p u past (n:=i) (x:=x) (v:=v) (fun j hj => h j (by omega)))

/-- Six shapes suffice, even for arbitrary permission and pulse streams.
The first two are the one- and two-deep queues waiting on the left.
The last two are right landings after a short and a long tick. -/
inductive Stage where
  | rest | ready | launch | receive | miss | stay
  deriving DecidableEq

namespace Stage
def frame : Stage → Frame
  | .rest => (waiting 1).2
  | .ready => (waiting 2).2
  | .launch => outgoing
  | .receive => receiving
  | .miss => (missed false).2
  | .stay => across

def next (s : Stage) (p a w : Bool) : Stage :=
  match s with
  | .rest | .miss => if p then .ready else .rest
  | .ready => if a then .launch else .ready
  | .launch | .receive => if w then .stay else .miss
  | .stay => .receive

def charge : Stage → Bool
  | .rest | .miss => true
  | _ => false

def credit (s : Stage) : Nat := (!s.charge).toNat
def hit (s : Stage) (w : Bool) := (s.frame.right && !w).toNat

private theorem linkage (z : Device) :
    route a z = ((view z).right || decide (2 ≤ (view z).r) || (decide (2 ≤ (view z).q) && a)) ∧
    engage z = (!(view z).right && !(decide (2 ≤ (view z).r)) && (view z).q == 1) := by
  rcases z with ⟨⟨q,r,l,x⟩,g⟩
  cases r <;> cases x <;> exact ⟨rfl,rfl⟩

theorem agrees {z : Device} {s : Stage} (h : view z = s.frame) (p a w : Bool) :
    z.live.right = s.frame.right ∧
    draws (p && engage z) z = (p && s.charge) ∧
    view (advance (p && engage z) w (route a z) z) = (s.next p a w).frame := by
  have eq := linkage (a:=a) z
  rw [h] at eq
  refine ⟨congrArg Frame.right h,?_⟩
  rw [← spends,project,h,eq.1,eq.2]
  cases s <;> cases p <;> cases a <;> cases w <;> exact ⟨rfl,rfl⟩

theorem tick (s : Stage) (p a w : Bool) :
    s.credit + (p && s.charge).toNat = s.hit w + (s.next p a w).credit := by
  cases s <;> cases p <;> cases a <;> cases w <;> rfl
end Stage

structure Point where
  misses : Nat
  atStage : Stage

def point : Nat → Point
  | 0 => ⟨0,.rest⟩
  | i+1 =>
    let x := point i
    ⟨x.misses + x.atStage.hit (w i), x.atStage.next (p i) (u x.misses w i) (w i)⟩

theorem represents (n : Nat) :
    (delivery d p u w n).1 = (point p u w n).misses ∧
    (trial d p u).state w n = (point p u w n).atStage.frame := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have h := Stage.agrees (z:=(delivery d p u w n).2) ih.2
      (p n) (u (point p u w n).misses w n) (w n)
    simp only [Trials.state,trial,delivery,point,ih.1,h.1]
    exact ⟨rfl,h.2.2⟩

theorem drawsAt (n : Nat) :
    draws ((trial d p u).input w n) ((trial d p u).go w n) =
      (p n && (point p u w n).atStage.charge) :=
  (Stage.agrees (z:=(delivery d p u w n).2) (represents d p u w n).2 (p n) false false).2.1

/-- Every prefix, not just a terminal comparison. A short right landing
consumes the previous credit. The corresponding carrier expires on
the next left delivery. -/
theorem bill (n : Nat) :
    (trial d p u).paid w n = (point p u w n).misses + (point p u w n).atStage.credit := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (trial d p u).paid w n + (draws _ _).toNat = _
    rw [drawsAt,ih,Nat.add_assoc,Stage.tick _ _ (u (point p u w n).misses w n) (w n)]
    simp only [point,Nat.add_assoc]

theorem safe (n : Nat) : viable ((trial d p u).state w n) := by
  rw [(represents d p u w n).2]
  cases (point p u w n).atStage <;> exact ⟨Nat.succ_pos _,Nat.succ_pos _⟩

def Allowed (p : Stream) (u : Permit) (w : Stream) :=
  ∀ i, (point p u w i).atStage = .ready →
    ∃ j, i ≤ j ∧ u (point p u w i).misses w j = true

def Clear (p : Stream) (u : Permit) (w : Stream) (k : Nat) :=
  ∀ i, k ≤ i → (point p u w i).atStage.frame.right = true → w i = true

/-- Once all actual right landings are long, either we're alternating
already or one opportunity followed by one permitted start gets there. -/
private theorem receives {k : Nat} (power : Recurrent p)
    (allowed : Allowed p u w) (clear : Clear p u w k) :
    ∃ i, k ≤ i ∧ (point p u w i).atStage = .receive := by
  apply Classical.byContradiction
  intro never
  have no (i : Nat) (ki : k ≤ i) : (point p u w i).atStage ≠ .receive :=
    fun e => never ⟨i,ki,e⟩
  have notStay (i : Nat) (ki : k ≤ i) : (point p u w i).atStage ≠ .stay := by
    intro h
    apply no (i+1) (by omega)
    rw [point]
    dsimp only
    rw [h]; rfl
  have notLaunch (i : Nat) (ki : k ≤ i) : (point p u w i).atStage ≠ .launch := by
    intro h
    have wide := clear i ki (by rw [h]; rfl)
    apply notStay (i+1) (by omega)
    rw [point]
    dsimp only
    rw [h,wide]; rfl
  have notReady (i : Nat) (ki : k ≤ i) : (point p u w i).atStage ≠ .ready := by
    intro h
    obtain ⟨j,ij,on⟩ := allowed i h
    have still (n : Nat) (le : i ≤ n) : point p u w n = point p u w i := by
      induction le with
      | refl => rfl
      | @step n le ih =>
        have z : u (point p u w i).misses w n = false := by
          apply Bool.eq_false_iff.mpr
          intro hit
          apply notLaunch (n+1) (Nat.le.step (Nat.le_trans ki le))
          rw [point,ih]
          dsimp only
          rw [h,hit]; rfl
        rw [point,ih]
        rw [h,z]
        exact (show (Point.mk (point p u w i).misses .ready) = point p u w i by rw [← h])
    apply notLaunch (j+1) (by omega)
    rw [point,still j ij]
    dsimp only
    rw [h,on]; rfl
  obtain ⟨i,ki,on⟩ := power k
  apply notReady (i+1) (by omega)
  rw [point]
  dsimp only
  cases h : (point p u w i).atStage with
  | ready => exact False.elim (notReady i ki h)
  | stay => exact False.elim (notStay i ki h)
  | launch => exact False.elim (notLaunch i ki h)
  | receive => exact False.elim (no i ki h)
  | rest | miss => rw [on]; rfl

theorem succeeds {k : Nat} (power : Recurrent p)
    (allowed : Allowed p u w) (clear : Clear p u w k) :
    Succeeds ((trial d p u).state w) := by
  obtain ⟨j,kj,start⟩ := receives p u w power allowed clear
  have settled (i : Nat) (h : j ≤ i) :
      (point p u w i).atStage = .receive ∨ (point p u w i).atStage = .stay := by
    induction h with
    | refl => exact .inl start
    | @step i ji ih =>
      rw [point]
      dsimp only
      rcases ih with e|e
      · rw [e,clear i (Nat.le_trans kj ji) (by rw [e]; rfl)]
        exact .inr rfl
      · rw [e]; exact .inl rfl
  refine ⟨safe d p u w,⟨j,?_⟩,?_⟩
  · intro i ji
    rw [(represents d p u w i).2]
    rcases settled i ji with e|e <;> rw [e] <;> exact Nat.succ_pos _
  · intro i
    rcases settled (max i j) (Nat.le_max_right _ _) with e|e
    · refine ⟨max i j,Nat.le_max_left _ _,?_⟩
      dsimp only
      rw [(represents d p u w _).2,e]; rfl
    · refine ⟨max i j+1,by omega,?_⟩
      dsimp only
      rw [(represents d p u w _).2,point]
      dsimp only
      rw [e]; rfl

theorem easy (power : Recurrent p) : (trial d p free).Wins Lasting := by
  rintro v ⟨k,h⟩
  exact succeeds d p free v (k:=k) power (fun i _ => ⟨i,Nat.le_refl _,rfl⟩)
    (fun i ki _ => h i ki)

/-- The counter and clock in the analysis are not parts of the free
device. This form runs on carriers and the offered pulse alone. -/
def automatic : Nat → Device
  | 0 => initial d
  | n+1 =>
    let s := automatic n
    advance (p n && engage s) (w n) (route true s) s

theorem plain (n : Nat) : automatic d p w n = (trial d p free).go w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [automatic,ih]
    rfl

#print axioms represents
#print axioms bill
#print axioms safe
#print axioms succeeds
#print axioms easy
#print axioms plain
end ReturnFuel.Relay
