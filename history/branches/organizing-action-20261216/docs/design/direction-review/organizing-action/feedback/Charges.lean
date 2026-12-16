import Coupled

/-! Separating the accounting of signed events and quiet events,
even within the same clocked writer. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback

def sample : Work where
  u := [single false,single false,single false]
  v := unitWork
  positive := rfl
  inner := rfl
  short := by decide
  odd := rfl

def openingPair (a : Bool) : Window sample where
  desk := round 0 a (!a) sample.u sample.v (openDesk sample.u)
  prev := (again (opening sample.positive).1 sample.short 0 a (!a)).1
  next := (again (opening sample.positive).1 sample.short 0 a (!a)).2.1

theorem onset (a : Bool) :
    outside (openingPair a).desk.ear = if a then -2 else 2 := by
  change outside (round 0 a (!a) _ _ _).ear = _
  rw [balance (opening sample.positive).1 sample.positive sample.inner sample.short]
  cases a <;> rfl

def active (m : H) := (m.filter (·.1)).length

/-- Count all of the new writer's events from its first observation
until its job is committed, including the three preparation events. -/
def price (h d : H) (i : Nat) :=
  let m := draft sample (whole h i d)
  (m.length,active m,port m)

/-- Same starting desk. Same time. Same number of signed and quiet
events, for *either* visitor. Only early service permits both signs. -/
theorem equal_charges (d : H) :
    price (openingPair true).desk.ear d 0 = (7,5,some true) ∧
    price (openingPair true).desk.ear d 1 = (7,5,some (!wire d)) := by
  have start : outside (openingPair true).desk.ear = outside [single false,single false] := by
    rw [onset]; rfl
  cases v : wire d
  · have e := same_signals (d:=d) (e:=[]) start v
    simp only [price,e]
    decide
  · have e := same_signals (d:=d) (e:=[quiet]) start v
    simp only [price,e]
    decide

/-- Reversing the two old routes can change the signed-event bill.
The count of recorded events remains seven. -/
theorem unequal_charges :
    price (openingPair false).desk.ear [] 0 = (7,7,some false) ∧
    price (openingPair false).desk.ear [] 1 = (7,5,some true) := by
  have start : outside (openingPair false).desk.ear = outside [single true,single true] := by
    rw [onset]; rfl
  simp only [price,same_signals (d:=[]) (e:=[]) start rfl]
  decide

theorem jobs (d : H) (i : Nat) (le : i ≤ 1) :
    let q := openingPair true
    size (q.use i d (draft sample)).ear = if i = 0 ∧ wire d = true then 2 else 0 := by
  let q := openingPair true
  have cap : q.early i = i := by
    change min i (size (openingPair true).desk.ear) = _
    rw [size,onset]
    change min i 2 = _
    omega
  have charge := equal_charges d
  simp only [price,Prod.mk.injEq] at charge
  change size (q.use i d (draft sample)).ear = _
  rw [Window.use, first_use sample _ (q.resumed i d).1 d _ (draft_cost ..).2, Window.heard,cap]
  rcases show i = 0 ∨ i = 1 by omega with z|z
  · rw [z,charge.1.2.2]; cases wire d <;> decide
  · rw [z,charge.2.2.2]; simp

end Organizing.Ports.Drafts.Feedback
