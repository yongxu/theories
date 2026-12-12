import LearnContact
import VisitTiming

/-!
# Can one reader recheck without hiding the previous visit from another?

Both start after the same founding procedure. The first reader may inspect
sites 0 and 3 and whether 1 or 2 is lit, on line zero only. The scheduling
choice is made at the end of the first ordinary visit, before any optional
quiet tick. There is no clock, record of the main contact or prior estimate.
The second reader gets the phase at the actual handoff and at the end of
the next visit. The starting phase is known to be zero. All writes are made.
-/
namespace QuietHandoff
open Dao.Core.LocalRegeneration EncounterTrace EncounterRenewal EncounterStart
open EncounterSuccession LearnContact

abbrev View := Bool × Bool × Bool
def read (x : Pair) : View := (x.1 0, right x.1, x.1 3)
def goal (x : Pair) := right (hit x.1)
def still (x : Pair) := turn x false false
def start (r : Bool) := hand (virgin false false) (r,true)
def first (r a : Bool) := hand (start r) (a,true)

private theorem init (r : Bool) : Named r false (start r) ∧ (start r).1 0 = false := by
  exact ⟨history false false (r,true) [], by cases r <;> rfl⟩

private theorem ready (r a : Bool) : Named r false (first r a) := by
  have h := (relay (init r).1 (a,true)).2
  have u : owed r (a,true) = false := by cases r <;> cases a <;> rfl
  rw [u] at h
  exact h

private theorem rest {r : Bool} {x : Pair} (h : Named r false x) :
    Named r false (still x) ∧ (still x).1 0 = !(x.1 0) := by
  obtain ⟨⟨p,k⟩,⟨q,l⟩,u⟩ := h
  have left := idle k
  refine ⟨⟨⟨_,left⟩,⟨_,idle l⟩,u⟩,?_⟩
  change step x.1 0 = _
  rw [left 0,k 0]
  cases p <;> cases r <;> rfl

private theorem optics {r : Bool} {x : Pair} (h : Named r false x) :
    read x = (x.1 0,true,!(x.1 0) && r) ∧ goal x = r ∧
    (x.1 3 || x.1 4) = r ∧ onLine x.1 := by
  obtain ⟨p,u⟩ := h.1
  have k := post u
  refine ⟨?_,?_,?_,?_⟩
  · unfold read right
    rw [u 0,u 1,u 2,u 3]
    cases p <;> cases r <;> rfl
  · unfold goal right
    rw [k 1,k 2]
    cases p <;> cases r <;> rfl
  · rw [u 3,u 4]
    cases p <;> cases r <;> rfl
  · cases r
    · exact ⟨.marked,p,u⟩
    · exact ⟨.new,p,u⟩

private theorem phase (r a : Bool) : (first r a).1 0 = (a == r) := by
  have h : ((first r a).1 0 != (start r).1 0) = (a == r) :=
    (lastVisit (init r).1 a false).1
  rw [(init r).2] at h
  exact (show (first r a).1 0 = ((first r a).1 0 != false) by
    cases (first r a).1 0 <;> rfl).trans h

theorem readings (r a : Bool) :
    read (first r a) = ((a == r),true,!(a == r) && r) ∧ goal (first r a) = r := by
  have h := optics (ready r a)
  exact ⟨h.1.trans (by rw [phase]),h.2.1⟩

abbrev Ask := View → Bool
abbrev Decide := View → Option View → Bool

def answer (ask : Ask) (dec : Decide) (x : Pair) :=
  dec (read x) (if ask (read x) then some (read (still x)) else none)

def Correct (ask : Ask) (dec : Decide) :=
  ∀ r a, answer ask dec (first r a) = goal (first r a)

-- Only a visit whose main contact missed the reference needs a second hit.
-- It has spent both ticks by the time this reader can act.
def OnTime (ask : Ask) :=
  ∀ r a, (a == r) = false → ask (read (first r a)) = false

-- Count the actual advance instructions, including the optional check
-- selected by the visitor. Observation and writing have no turn cost here.
def turns : Plan → Pair → Nat
  | .done _, _ => 0
  | .look f, x => turns (f (eyes x)) x
  | .advance l r k, x => 1 + turns k (turn x l r)
  | .light b i k, x => turns k (put x b i)

private theorem lengthOfPlan (x : Pair) :
    turns (policy true) (turn x true false) =
      if EncounterStart.dark (central (hit x.1)) then 0 else 1 := by
  rw [policy,turns]
  change turns (if EncounterStart.dark (central (hit x.1)) then _ else _) _ = _
  cases EncounterStart.dark (central (hit x.1)) with
  | true => rfl
  | false =>
    rw [if_neg Bool.false_ne_true,turns,turns]
    change 1 + turns (if EncounterStart.dark (central (hit (step x.2))) then _ else _) _ = _
    cases EncounterStart.dark (central (hit (step x.2))) <;> rfl

def elapsed (ask : Ask) (r a : Bool) : Nat :=
  1 + turns (policy true) (turn (order a (start r)) true false) +
    (if ask (read (first r a)) then 1 else 0)

theorem time (ask : Ask) (r a : Bool) :
    elapsed ask r a = (if a == r then 1 else 2) +
      (if ask (read (first r a)) then 1 else 0) := by
  have tag : EncounterStart.dark (central (hit (order a (start r)).1)) = (a == r) := by
    cases a with
    | false =>
      obtain ⟨p,h⟩ := (init r).1.1
      have k : EncounterStart.dark (central (hit (start r).1)) = !r := (oneWrite (post h)).1
      exact k.trans (by cases r <;> rfl)
    | true =>
      obtain ⟨p,h⟩ := (init r).1.2.1
      have k : EncounterStart.dark (central (hit (start r).2)) = r := (oneWrite (post h)).1
      exact k.trans (by cases r <;> rfl)
  rw [elapsed,lengthOfPlan,tag]
  cases (a == r) <;> rfl

theorem twoTicks (ask : Ask) : OnTime ask ↔ ∀ r a, elapsed ask r a ≤ 2 := by
  constructor
  · intro h r a
    rw [time]
    cases e : (a == r) with
    | true => cases ask (read (first r a)) <;> decide
    | false => rw [h r a e]; decide
  · intro h r a miss
    have bound := h r a
    rw [time,miss] at bound
    cases e : ask (read (first r a)) with
    | false => rfl
    | true =>
      rw [e] at bound
      exact False.elim ((by decide : ¬ (2 + 1 ≤ (2:Nat))) bound)

def learned (v : View) : Option View → Bool
  | none => v.2.2
  | some w => predict (fitted false) (v.2.1,v.2.2,false,w.2.1,w.2.2,false)

private theorem canRead (ask : Ask)
    (waits : ∀ r a, (a == r) = true → ask (read (first r a)) = true) :
    Correct ask learned := by
  intro r a
  have h := ready r a
  have e := optics h
  unfold answer
  cases pick : ask (read (first r a)) with
  | true =>
    change boot false (first r a).1 false = goal (first r a)
    rw [bootIff e.2.2.2 false false]
    exact (optics (rest h).1).2.1.trans e.2.1.symm
  | false =>
    have miss : (a == r) = false := by
      cases eq : (a == r)
      · rfl
      · exact Bool.noConfusion (pick.symm.trans (waits r a eq))
    rw [(readings r a).1,miss,e.2.1]
    rfl

/-- This necessity quantifies over all deterministic readers of the two
allowed snapshots, not just the rule fitted from the four older receipts. -/
theorem forced (ask : Ask) :
    (OnTime ask ∧ ∃ dec, Correct ask dec) ↔
      ∀ r a, ask (read (first r a)) = (a == r) := by
  constructor
  · rintro ⟨timely,dec,correct⟩
    have must : ask (true,true,false) = true := by
      cases h : ask (true,true,false) with
      | true => rfl
      | false =>
        have both (r : Bool) : dec (true,true,false) none = r := by
          have k := correct r r
          have obs : read (first r r) = (true,true,false) :=
            (readings r r).1.trans (by cases r <;> rfl)
          unfold answer at k
          rw [obs,h,(readings r r).2] at k
          exact k
        exact Bool.noConfusion ((both false).symm.trans (both true))
    intro r a
    cases e : (a == r) with
    | false => exact timely r a e
    | true => rw [(readings r a).1,e]; exact must
  · intro h
    exact ⟨fun r a m => (h r a).trans m,
      learned,canRead ask (fun r a m => (h r a).trans m)⟩

-- The first reader sends no mark by moving a lamp. Only the amount of
-- silence chosen by ask affects the world that the second reader receives.
def give (ask : Ask) (r a : Bool) :=
  let x := first r a
  if ask (read x) then still x else x

def seen (ask : Ask) (r a b : Bool) :=
  let y := give ask r a
  (y.1 0, (hand y (b,true)).1 0)

private theorem second {r : Bool} {x : Pair} (h : Named r false x) (b : Bool) :
    (hand x (b,true)).1 0 = (x.1 0 ^^ (b == r)) := by
  have k : ((hand x (b,true)).1 0 != x.1 0) = (b == r) := (lastVisit h b false).1
  rw [← k]
  cases x.1 0 <;> cases (hand x (b,true)).1 0 <;> rfl

theorem timing (ask : Ask) (r a b : Bool) :
    let m := (a == r) ^^ ask (read (first r a))
    seen ask r a b = (m,m ^^ (b == r)) := by
  dsimp only [seen,give]
  have h := ready r a
  cases e : ask (read (first r a)) with
  | false =>
    change ((first r a).1 0,(hand (first r a) (b,true)).1 0) = _
    rw [second h,phase]
    cases (a == r) <;> rfl
  | true =>
    change ((still (first r a)).1 0,(hand (still (first r a)) (b,true)).1 0) = _
    rw [second (rest h).1,(rest h).2,phase]
    cases (a == r) <;> rfl

private theorem erases {ask : Ask} {dec : Decide} (h : OnTime ask) (c : Correct ask dec)
    (r a b : Bool) :
    (∀ j, Same (side (give ask r a) j) (side (start r) j)) ∧
      seen ask r a b = (false,(b == r)) := by
  have m := (forced ask).mp ⟨h,dec,c⟩ r a
  constructor
  · have k : give ask r a = VisitTiming.between (start r) true a := by
      dsimp only [give,VisitTiming.between]
      rw [m]
      have v : (visit (start r) (a,true)).here = (a == r) :=
        (relay (init r).1 (a,true)).1
      change _ = padded (visit (start r) (a,true))
      rw [padded,v]
      rfl
    rw [k]
    exact (VisitTiming.collision (init r).1 false b a).1
  · rw [timing,m]
    cases (a == r) <;> cases (b == r) <;> rfl

/-- Even reporting the first reader's correct answer, plus the phase
at handoff AND the final phase, does not repair the loss. In fact the two
whole lines at handoff return to their pre-visit states pointwise. -/
theorem loss {ask : Ask} {dec : Decide} (h : OnTime ask) (c : Correct ask dec) :
    (∀ r a j, Same (side (give ask r a) j) (side (start r) j)) ∧
    ¬ ∃ late : Bool → Bool × Bool → Bool, ∀ r a b,
      late (answer ask dec (first r a)) (seen ask r a b) = (a == b) := by
  refine ⟨fun r a => (erases h c r a false).1,?_⟩
  rintro ⟨late,H⟩
  have eq (a : Bool) : late false (false,true) = (a == false) := by
    have u := H false a false
    rw [c,(readings false a).2,(erases h c false a false).2] at u
    exact u
  exact Bool.noConfusion ((eq true).symm.trans (eq false))

def shortOnly (v : View) := v.1
private theorem select (r a : Bool) : shortOnly (read (first r a)) = (a == r) :=
  phase r a

/-- One bit of the pre-wait reading restores both answers within two ticks. -/
theorem saveBit :
    OnTime shortOnly ∧ Correct shortOnly learned ∧
    ∀ r a b, ((read (first r a)).1 == (seen shortOnly r a b).2) = (a == b) := by
  have c := canRead shortOnly (fun r a m => (select r a).trans m)
  have h := ((forced shortOnly).mpr select).1
  refine ⟨h,c,?_⟩
  intro r a b
  rw [(erases h c r a b).2,(readings r a).1]
  cases r <;> cases a <;> cases b <;> rfl

/-- A quiet tick after either length of first visit also works,
without sending anything. The endpoint comparison must now be inverted. -/
theorem thirdTick :
    Correct (fun _ => true) learned ∧ (∀ r a, elapsed (fun _ => true) r a ≤ 3) ∧
    ∀ r a b, (seen (fun _ => true) r a b).2 = (a == b) := by
  refine ⟨canRead _ (fun _ _ _ => rfl),?_,?_⟩
  · intro r a
    rw [time]
    cases (a == r) <;> decide
  intro r a b
  rw [timing]
  cases r <;> cases a <;> cases b <;> rfl

/-- The bound depends on what was visible. Adding site 4 permits answering
both questions immediately at their respective visits, with no extra bit. -/
theorem wider (r a b : Bool) :
    ((first r a).1 3 || (first r a).1 4) = goal (first r a) ∧
    (!(seen (fun _ => false) r a b).2) = (a == b) := by
  have h := optics (ready r a)
  refine ⟨h.2.2.1.trans h.2.1.symm,?_⟩
  rw [timing]
  cases r <;> cases a <;> cases b <;> rfl

#print axioms readings
#print axioms time
#print axioms twoTicks
#print axioms forced
#print axioms timing
#print axioms loss
#print axioms saveBit
#print axioms thirdTick
#print axioms wider

end QuietHandoff
