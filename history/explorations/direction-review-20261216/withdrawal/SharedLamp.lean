import FixedContact
import LivingRecord

/-!
The repair and a second draw use a single integer line. The two older
oscillations agree on four sites. This is enough to run one update
through the overlap, also on a tick with an actual withdrawal of lights.
-/

namespace SharedLamp

open Dao.Core.LocalRegeneration EncounterTrace EncounterRenewal
open FixedContact (small Port sendL sendR leave pulse)
open LivingRecord (shape profiles message)
open Retest (Input Mask left both)

def join (a b : State) : State := fun i => if i ≤ -2 then a i else b i

def Agree (a b : State) := ∀ i : Int, -3 ≤ i → i ≤ 0 → a i = b i

theorem together {a b : State} (ok : Agree a b) :
    step (join a b) = join (step a) (step b) := by
  have l (i : Int) (hi : i ≤ 0) : join a b i = a i := by
    unfold join
    split
    · rfl
    · exact (ok i (by omega) hi).symm
  have r (i : Int) (hi : -3 ≤ i) : join a b i = b i := by
    unfold join
    split
    · exact ok i hi (by omega)
    · rfl
  funext i
  by_cases cut : i ≤ -2
  · rw [show join (step a) (step b) i = step a i from if_pos cut]
    unfold step
    rw [l _ (by omega), l _ (by omega), l _ (by omega), l _ (by omega)]
  · rw [show join (step a) (step b) i = step b i from if_neg cut]
    unfold step
    rw [r _ (by omega), r _ (by omega), r _ (by omega), r _ (by omega)]

def bed (p live : Bool) := small (!p) live
def line (x : Input) (p live : Bool) := join (bed p live) (shape x p)

private theorem fits (x : Input) (p live : Bool) : Agree (bed p live) (shape x p) := by
  intro i lo hi
  have list : i = -3 ∨ i = -2 ∨ i = -1 ∨ i = 0 := by omega
  rcases profiles x with rfl|rfl|rfl <;> cases p <;> cases live <;>
    rcases list with rfl|rfl|rfl|rfl <;> rfl

private theorem supply (p live pay other : Bool) :
    step (leave (bed p live) (pulse p (live && pay)) (pulse p (live && other))) =
      bed (!p) (live && !(pay && other)) := by
  have e := funext (FixedContact.supply (s := bed p live)
      (wide := false) (b := !p) (live := live) (fun _ => rfl) pay other)
  rw [Bool.not_not] at e
  simpa only [bed, Bool.not_not] using e

private theorem idle (p live : Bool) : step (bed p live) = bed (!p) live := by
  have e := supply p live false false
  have off : leave (bed p live) (pulse p (live && false)) (pulse p (live && false))
      = bed p live := by
    funext i
    cases p <;> simp [leave, pulse]
  rw [off] at e
  simpa using e

theorem quiet (x : Input) (p live : Bool) (n : Nat) :
    evolve (line x p live) n = line x (advance p n) live := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [evolve, ih]
    have turn : step (shape x (advance p n)) = shape x (!(advance p n)) :=
      LivingRecord.quiet x (advance p n) 1
    rw [line, together (fits x _ live), idle, turn, advance]
    rfl

def cuts (s : State) (m : Mask) : State :=
  let inner := if false ∈ m then remove [1,2] s else s
  if true ∈ m then inner else remove [3,4] inner

/-- Both sides start on the same seed. Only positive-site removals depend
on the firing set, before the one joint vote at every integer. -/
def write (p : Bool) (m : Mask) := step (cuts (join (bed p true) (fresh p)) m)

theorem written (x : Input) (p : Bool) :
    write p x.val = line x (!p) true := by
  have splice : cuts (join (bed p true) (fresh p)) x.val =
      join (bed p true) (cuts (fresh p) x.val) := by
    funext i
    by_cases h : i ≤ -2
    · have a : i ≠ 1 := by omega
      have b : i ≠ 2 := by omega
      have c : i ≠ 3 := by omega
      have d : i ≠ 4 := by omega
      unfold cuts
      split_ifs <;> simp [remove,join,h,a,b,c,d]
    · unfold cuts
      split_ifs <;> simp [remove,join,h]
  have overlap : Agree (bed p true) (cuts (fresh p) x.val) := by
    intro i lo hi
    have list : i = -3 ∨ i = -2 ∨ i = -1 ∨ i = 0 := by omega
    rcases profiles x with rfl|rfl|rfl <;> cases p <;>
      rcases list with rfl|rfl|rfl|rfl <;> rfl
  rw [write, splice, together overlap, idle]
  exact congrArg (join _) (LivingRecord.written x p)

/-- The two supply outlets are sampled in the same tick, before the
vote. The left one has a line to the repair, gated by the actual
protection pulse and the two sites that are about to be consumed.
The right one faces a separate demand. There is no clock input. -/
def feed (s : State) (auth : Bool) := sendL s (auth && s 2, auth && s 1)
def out (s : State) (other : Bool) := sendR s (other,other)

def read (s : State) (auth other : Bool) : Mask × State :=
  let l := feed s auth
  let t := hit (leave s l (out s other))
  (message (register s) (register t), if FixedContact.any l then renew t else t)

def wants (x : Input) (auth : Bool) := auth && decide (true ∈ x.val)
def keep (x : Input) (auth other live : Bool) := live && !(wants x auth && other)

theorem sends (x : Input) (p live auth other : Bool) :
    feed (line x p live) auth = pulse p (live && wants x auth) ∧
    out (line x p live) other = pulse p (live && other) := by
  rcases profiles x with rfl|rfl|rfl <;> cases p <;> cases live <;>
    cases auth <;> cases other <;> exact ⟨rfl,rfl⟩

private theorem depart {a b : State} (ok : Agree a b) (l r : Port) :
    hit (leave (join a b) l r) = join (step (leave a l r)) (hit b) := by
  have splice : remove [1,2] (leave (join a b) l r) =
      join (leave a l r) (remove [1,2] b) := by
    funext i
    by_cases h : i ≤ -2
    · have hi : i ≠ 1 := by omega
      have hj : i ≠ 2 := by omega
      simp [leave,remove,join,h,hi,hj]
    · have d : i ≠ -7 := by omega
      have e : i ≠ -6 := by omega
      have f : i ≠ -5 := by omega
      have g : i ≠ -4 := by omega
      simp [leave,remove,join,h,d,e,f,g]
  rw [hit, splice]
  apply together
  intro i lo hi
  have d : i ≠ -7 := by omega
  have e : i ≠ -6 := by omega
  have f : i ≠ -5 := by omega
  have g : i ≠ -4 := by omega
  have u : i ≠ 1 := by omega
  have v : i ≠ 2 := by omega
  simp [leave,remove,d,e,f,g,u,v,ok i lo hi]

private theorem renewRight (a b : State) : renew (join a b) = join a (renew b) := by
  have positive : 0 < address b := by
    unfold address
    split_ifs <;> decide
  have dest : address (join a b) = address b := rfl
  funext i
  by_cases h : i ≤ -2
  · have miss : i ≠ address b := by omega
    simp [renew, addAt, dest, join, h, miss]
  · simp [renew, addAt, dest, join, h]

/-- At the instant before the lamp is put back. Both loads have already
removed their actual draws and every site has voted. -/
theorem beforeWrite (x : Input) (p live auth other : Bool) :
    let s := line x p live
    hit (leave s (feed s auth) (out s other)) =
      join (bed (!p) (keep x auth other live)) (hit (shape x p)) := by
  obtain ⟨l,r⟩ := sends x p live auth other
  dsimp only
  rw [l,r,line,depart (fits x p live),supply]
  rfl

/-- Exact decomposition despite an actual shared vote. The permission
to renew is effective only when the supplying sites have not gone dark. -/
theorem splitRead (x : Input) (p live auth other : Bool) :
    read (line x p live) auth other =
      let recd := LivingRecord.touch (shape x p) (live && auth)
      (recd.1, join (bed (!p) (keep x auth other live)) recd.2) := by
  have l := (sends x p live auth other).1
  have power : FixedContact.any (pulse p (live && wants x auth)) =
      ((live && auth) && !register (shape x p)) := by
    rcases profiles x with rfl|rfl|rfl <;> cases p <;> cases live <;> cases auth <;> rfl
  have eq (a b : State) : register (join a b) = register b := rfl
  simp only [read,beforeWrite]
  simp only [l,power]
  simp only [eq,line,LivingRecord.touch]
  split
  · rw [renewRight]
  · rfl

def fade (x : Input) : Input := if false ∈ x.val then left else both

private theorem unlit (x : Input) (p : Bool) :
    LivingRecord.touch (shape x p) false = (x.val, shape (fade x) (!p)) := by
  apply Prod.ext
  · exact LivingRecord.last x p false
  rcases profiles x with rfl|rfl|rfl
  · exact funext (strikes p).2.2
  · exact funext (strikes p).1
  · exact funext (strikes p).2.1

theorem contact (x : Input) (p live auth other : Bool) :
    read (line x p live) auth other =
      (x.val, line (if live && auth then x else fade x) (!p) (keep x auth other live)) := by
  rw [splitRead]
  cases h : live && auth
  · rw [unlit]; rfl
  · rw [LivingRecord.again]; rfl

/-- On a request for both outlets the repair draws an actual light
exactly when the contact has something to take. The other load always
takes its light on this live bed. -/
theorem drawn (x : Input) (p : Bool) :
    let s := line x p true
    let t := leave s (feed s true) (out s true)
    let i : Int := if p then -7 else -6
    let j : Int := if p then -4 else -5
    s i = true ∧ t i = !(decide (true ∈ x.val)) ∧
    s j = true ∧ t j = false ∧ i ≠ j := by
  rcases profiles x with rfl|rfl|rfl <;> cases p <;> exact ⟨rfl,rfl,rfl,rfl,by decide⟩

/-- Two fixed sites suffice to see whether the source remains live. -/
def lit (s : State) := s (-7) || s (-6)

theorem visible (x : Input) (p live : Bool) :
    lit (line x p live) = live ∧ register (line x p live) = !decide (true ∈ x.val) := by
  rcases profiles x with rfl|rfl|rfl <;> cases p <;> cases live <;> exact ⟨rfl,rfl⟩

#print axioms drawn
#print axioms visible
#print axioms together
#print axioms quiet
#print axioms written
#print axioms sends
#print axioms beforeWrite
#print axioms splitRead
#print axioms contact

end SharedLamp
