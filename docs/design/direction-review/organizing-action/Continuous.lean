import Residue

/-! A second trace, initially blank, receives every active work pulse.
It has no clocked tap, reset, access to the pages or pause notification.
The sender never reads the receiver. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts

/-- After k active beats of this episode, which have positions 0 to k-1.
We use this only through the first silence. -/
def listen (p : Pages) (h r : H) : Nat → H
  | 0 => r
  | i+1 => contact (listen p h r i) (view p h i)

def hear (p : Pages) (h r : H) := listen p h r (size h)

theorem same_hearing (p q : Pages) (h r : H) (e : agreeOn p q h) :
    hear p h r = hear q h r := by
  suffices a : ∀ k, listen p h r k = listen q h r k from a _
  intro k
  induction k with
  | zero => rfl
  | succ i ih => rw [listen,listen,ih,e i]

/- Compute from physical pulses. The scalar recurrence below is derived
from tick, rather than substituted for the work trace in the experiment. -/
private def drive (b : Nat) (x : Int) : Nat → Int
  | 0 => x
  | i+1 =>
    let y := drive b x i
    let z := -(y + value (Future.oppose [sign y]))
    if i < b then -z else z

private theorem drive_eq (p : Pages) (h : H) (k : Nat) (le : k ≤ size h) :
    outside (atBeat p h k).work = drive (size p.previous) (outside h) k := by
  induction k with
  | zero => rfl
  | succ i ih =>
    have live : port (atBeat p h i).work ≠ none :=
      fun e => by have := (first_silence ..).mp e; omega
    have prev : port (atBeat p h i).pages.previous = none ↔ size p.previous ≤ i := by
      rw [silent, (progress ..).2.1]; omega
    rw [atBeat,tick,if_neg live,drive]
    by_cases a : i < size p.previous
    · have act : port (atBeat p h i).pages.previous ≠ none :=
        fun e => Nat.not_le.mpr a (prev.mp e)
      simp only [if_neg act,if_pos a]
      simp only [spend,inject_outside,read_outside,ih (by omega),
        show value quiet = 0 by rfl,Int.add_zero]
    · simp only [(prev.mpr (by omega)),if_true,if_neg a]
      simp only [spend,inject_outside,
        read_outside,ih (by omega)]

private def received (b : Nat) (x z : Int) : Nat → Int
  | 0 => z
  | i+1 =>
    -(received b x z i + value (match sign (drive b x i) with
      | some c => single c
      | none => quiet))

private theorem heard_at (p : Pages) (h r : H) (k : Nat) (le : k ≤ size h) :
    outside (listen p h r k) = received (size p.previous) (outside h) (outside r) k := by
  induction k with
  | zero => rfl
  | succ i ih =>
    rw [listen,contact.eq_def,inject_outside,ih (by omega),view,read_outside,drive_eq _ _ _ (by omega)]
    rfl

private theorem heard (p : Pages) (h r : H) :
    outside (hear p h r) = received (size p.previous) (outside h) (outside r) (size h) :=
  heard_at _ _ _ _ (Nat.le_refl _)

/-- All signals from the first three episodes arrive, including the
earlier ones that jointly left the receiver nonempty. -/
def firstThree (u v : H) (a b : Nat) : H :=
  let p := rest blank u a
  let q := rest p v b
  hear q v (hear p v (hear blank u []))

def arrival (u v z : H) (a b c : Nat) : H :=
  let p := rest (rest (rest blank u a) v b) v c
  hear p z (firstThree u v a b)

def replaced (u v z : H) : H :=
  let p := fresh blank u
  let q := fresh p v
  hear (fresh q v) z (hear q v (hear p v (hear blank u [])))

theorem before_last {u v : H} (hu : outside u = 2) (hv : outside v = 1) (a b : Nat) :
    outside (firstThree u v a b) = 2 := by
  have su : size u = 2 := by simp [size,hu]
  have sv : size v = 1 := by simp [size,hv]
  simp only [firstThree,heard,(rest_fields ..).1,(rest_fields ..).2,
    show size blank.previous = 0 by rfl, show size blank.next = 0 by rfl,
    Nat.zero_sub, Nat.zero_add, show outside [] = 0 by rfl, su,sv,hu,hv]
  decide

/-- Sizes 2,1,1,4 with positive starts. Extra service only at the
second handoff changes what the receiver has to do next. -/
theorem arrival_eq {u v z : H} (hu : outside u = 2) (hv : outside v = 1)
    (hz : outside z = 4) (a b c : Nat) :
    outside (arrival u v z a b c) = if b = 0 then 4 else 0 := by
  have su : size u = 2 := by simp [size,hu]
  have sv : size v = 1 := by simp [size,hv]
  have sz : size z = 4 := by simp [size,hz]
  simp only [arrival,heard,before_last hu hv,(rest_fields ..).1,(rest_fields ..).2,
    show size blank.next = 0 by rfl,Nat.zero_add,su,sv,sz,hz]
  split
  next zero => subst b; decide
  next pos =>
    rw [show 2 - (1 + b) = 0 by omega]
    decide

theorem replaced_eq {u v z : H} (hu : outside u = 2) (hv : outside v = 1)
    (hz : outside z = 4) : outside (replaced u v z) = 0 := by
  have su : size u = 2 := by simp [size,hu]
  have sv : size v = 1 := by simp [size,hv]
  have sz : size z = 4 := by simp [size,hz]
  simp only [replaced,heard,(new_fields ..).1,(new_fields ..).2,
    show size blank.previous = 0 by rfl,show size blank.next = 0 by rfl,
    show outside [] = 0 by rfl,su,sv,sz,hu,hv,hz]
  decide

theorem receiver_cost {u v z : H} (hu : outside u = 2) (hv : outside v = 1)
    (hz : outside z = 4) (a b c k : Nat) :
    Future.canSettle (arrival u v z a b c) k ↔ 0 < b ∨ 4 ≤ k := by
  rw [Future.settle_iff,arrival_eq hu hv hz]
  split <;> omega

/-- The pulse received and the balance immediately after it. -/
def reading (p : Pages) (h r : H) (i : Nat) :=
  (view p h i, outside (listen p h r (i+1)))

/-- Inputs separate at the third pulse. The receiver's own exposed
sign still agrees until the fourth one. -/
theorem first_difference {u v z : H} (hu : outside u = 2) (hv : outside v = 1)
    (hz : outside z = 4) (a b c : Nat) :
    let p := rest (rest (rest blank u a) v b) v c
    let r := firstThree u v a b
    [reading p z r 0, reading p z r 1, reading p z r 2, reading p z r 3] =
      if b = 0 then
        [(some true,-3),(some true,2),(some true,-3),(some false,4)]
      else
        [(some true,-3),(some true,2),(some false,-1),(some true,0)] := by
  have su : size u = 2 := by simp [size,hu]
  have sv : size v = 1 := by simp [size,hv]
  have sz : size z = 4 := by simp [size,hz]
  have e (p : Pages) (r : H) (i : Nat) (lt : i < 4) :
      reading p z r i = (sign (drive (size p.previous) 4 i),
        received (size p.previous) 4 (outside r) (i+1)) := by
    rw [reading,view,read_outside,drive_eq _ _ _ (by omega),heard_at _ _ _ _ (by omega),hz]
  simp only [e _ _ 0 (by decide),e _ _ 1 (by decide),e _ _ 2 (by decide),e _ _ 3 (by decide),
    before_last hu hv,(rest_fields ..).1,(rest_fields ..).2,
    show size blank.next = 0 by rfl,Nat.zero_add,su,sv]
  split
  next zero => subst b; decide
  next pos => rw [show 2 - (1 + b) = 0 by omega]; decide

end Organizing.Ports.Drafts
