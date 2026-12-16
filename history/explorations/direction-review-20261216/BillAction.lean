import AskAgain
import VoiceSplit

/-!
Keep the two earlier owner-indexed bills. A supplemental identifier
names the job that STARTED first, including the reader's entry. Compare
this with the job that FINISHED first. No new feedback reaches the
coordinator between dispatching a proposal and committing to it.
-/
namespace BillAction
open Dao.Core.LocalRegeneration EncounterStart EncounterSuccession
open VoiceReturn VoiceOverlap VoiceOrder VoiceSplit AskAgain

abbrev Bill := Row × Nat × Nat
abbrev PairBill := Bill × Bill

-- Here A is the partner. B enters on A's job. C then completes the
-- solo job. A's two writes and the return of B's advance close A's job.
def middle (x : Three) (m : Bool) := insert (enter x m) 0 0
def crossed (x : Three) (m : Bool) := endJob (middle x m)

def splitBills (x : Three) (m n : Bool) : PairBill :=
  let z := middle x m
  let fee := (visit z.lines.pair (true,true)).bill.length
  let a := settle .early (fault m) fee z.paid (lit (endJob z).pair)
  ((a,fee,z.paid), VoiceOverlap.log (swap (enter x m).lines) false n)

private theorem ticket {x : Three} {d : Bool} (h : Valid d x) (b m : Bool) :
    VoiceOverlap.log x b m = (row (kind b) m,1 + b.toNat,b.toNat) := by
  have t := handoff h.1 (kind b)
  unfold VoiceOverlap.log
  dsimp only
  rw [reduce h.1,t.2.1,t.2.2]
  cases b <;> rfl

-- With a second entry check, the opposite intact ordering is blocked.
-- A hypothetical receipt from that branch cannot be a training outcome.
theorem regimes {x : Three} (h : Valid false x) (m : Bool) :
    lit (alone x).pair = false ∧ Valid true (after x unseen) ∧
    Valid false (crossed x m) ∧ command (middle x m) m = write .early (fault m) :=
  ⟨signal (solo h).1.1,VoiceOverlap.closed h (options h).1,
   (between h m 0 0).2.2.2.2.2.1,rfl⟩

theorem sameBills {x : Three} (h : Valid false x) (m n : Bool) :
    bills x unseen m n = splitBills x m n := by
  have b := between h m 0 0
  have fee : (visit (middle x m).lines.pair (true,true)).bill.length = 2 :=
    b.2.2.2.2.1
  have coin : (middle x m).paid = 1 := b.2.1
  have litA : lit (endJob (middle x m)).pair = true := signal b.2.2.2.2.2.1.1
  change (VoiceOverlap.log x true m,VoiceOverlap.log (swap (work x true)) false n) = _
  unfold splitBills
  dsimp only
  rw [ticket h,ticket (swapped (worked h true).1),
      ticket (swapped (entry h m).1),fee,coin,litA]
  rfl

-- In this stress test both jobs are severe. Even the technician's
-- separate record of the first completed task's write is unchanged.
def fromBills (b : PairBill) (firstWrite startsA : Bool) : Input :=
  ⟨b.1.2.2 == 1,b.2.2.2 == 1,firstWrite,startsA⟩

def intactInput (x : Three) := extract x unseen false false
def splitInput (x : Three) :=
  fromBills (splitBills x false false) (write .solo (fault false)) true

-- Both witnesses pass the very same entry check, under the same menu.
-- Only the position of C's solo visit changes. No idle time is needed.
theorem admitted {x : Three} (h : Valid false x) (m : Bool) :
    lamps x m 0 0 0 0 .after = (true,false) ∧
    lamps x m 0 0 0 0 .between = (true,true) ∧
    (lamps x m 0 0 0 0 .after).2 = lit (after x unseen).pair ∧
    (lamps x m 0 0 0 0 .between).2 = lit (crossed x m).pair := by
  have e := (regimes h m).2.1
  refine ⟨?_,(unique h m 0 0 0 0 .between).mpr rfl,rfl,rfl⟩
  change (lit x.pair,lit (after x unseen).pair) = _
  rw [signal h.1,signal e.1]
  rfl

theorem ambiguous {x : Three} (h : Valid false x) :
    intactInput x = splitInput x ∧
    desk (after x unseen) = false ∧ desk (crossed x false) = true := by
  have v := (regimes h false).2.2.1
  refine ⟨?_,(heldOut h false false).2.2.2,?_⟩
  · unfold splitInput
    rw [← sameBills h]
    rfl
  · unfold desk VoicePause.ready
    dsimp only
    rw [v.2.2]
    exact signal v.1

theorem noDecoder {x : Three} (h : Valid false x) (f : Input → Bool) :
    ¬ (f (intactInput x) = desk (after x unseen) ∧
       f (splitInput x) = desk (crossed x false)) := by
  obtain ⟨e,a,b⟩ := ambiguous h
  rw [e,a,b]
  exact fun z => Bool.noConfusion (z.1.symm.trans z.2)

-- One proposal, delivered before the new clock starts. A willingness
-- to sign, B willingness to offer, C permission to pay for one extra
-- light. B can be booked only with A here. C's solo slot is fixed.
structure Consent where
  a : Bool
  b : Bool
  c : Bool

def sign (z : Three) (early : Bool) (v : Consent) :=
  (deals z (if early && v.b then some true else none) v.a false).1

private theorem available {z : Three} {d : Bool} (h : Valid d z) : desk z = !d := by
  unfold desk VoicePause.ready
  dsimp only
  rw [h.2.2]
  exact signal h.1

theorem lock (z : Three) (early : Bool) (v : Consent) :
    sign z early v = (early && v.b && desk z && v.a) := by
  unfold sign
  cases early && v.b
  · rfl
  · change (desk z && true && v.a) = _
    cases desk z <;> rfl

-- Outcomes record actual participation, C's whole visit bill and the
-- NEXT eligibility. They never enter the forecast. On rejection, ticks
-- 1..3 are A's solo and 3..5 are C's. A second proposal is unavailable.
abbrev Score := Bool × Nat × Bool

def apart (z : Three) (pay : Bool) : Score :=
  let y := beforeC (pause z) false
  (false,(visit y.pair (true,pay)).bill.length,desk (swap (closeSolo y pay)))

def together (z : Three) (m : Bool) : Score :=
  let y := wait 2 (enter z m).lines
  (true,(visit (swap y).pair (true,false)).bill.length,
    desk (endJob (insert (enter z m) 2 0)))

def act (z : Three) (early : Bool) (v : Consent) (m : Bool) : Score :=
  if sign z early v then together z m else apart z (!early && v.c)

private theorem separatePay {z : Three} {d : Bool} (h : Valid d z) (pay : Bool) :
    apart z pay = (false,1 + pay.toNat,pay) := by
  have j := bothSolo (paused h) pay
  unfold apart
  dsimp only
  rw [j.2.2,available j.2.1,Bool.not_not]

private theorem jointPay {z : Three} (h : Valid false z) (m : Bool) :
    together z m = (true,1,true) := by
  have j := between h m 2 0
  unfold together
  dsimp only
  rw [j.2.2.1,available j.2.2.2.2.2.1]
  rfl

-- The actual entry check and settlement are performed by the protocol.
-- An erroneous proposal cannot send B through a dark gate.
theorem outcomes {z : Three} {d : Bool} (h : Valid d z) (v : Consent) (m : Bool) :
    act z true v m =
      (if !d && v.b && v.a then (true,1,true) else (false,1,false)) ∧
    act z false v m = (false,1 + v.c.toNat,v.c) := by
  unfold act
  rw [lock,lock,available h,separatePay h,separatePay h]
  cases d
  · rw [jointPay h]
    cases v.b <;> cases v.a <;> exact ⟨rfl,rfl⟩
  · cases v.b <;> exact ⟨rfl,rfl⟩

def yes : Consent := ⟨true,true,true⟩
def propose (d : Data) (i : Input) := (forecast d i).getD false

-- Train on the same five historical receipts. One new record and one
-- pre-opening choice. No result of the current booking is in 'i'.
theorem reversal {x : Three} (h : Valid false x) (m : Bool) :
    let i := intactInput x
    let j := splitInput x
    let dark := after x unseen
    let bright := crossed x false
    act dark (propose (changed x) i) yes m = (false,2,true) ∧
    act dark (propose (old x) i) yes m = (false,1,false) ∧
    act bright (propose (changed x) j) yes m = (false,2,true) ∧
    act bright (propose (old x) j) yes m = (true,1,true) := by
  have k := regimes h false
  have f := heldOut h false false
  have e := (ambiguous h).1
  dsimp only [propose]
  rw [← e]
  unfold intactInput
  rw [f.1,f.2.2.1]
  exact ⟨(outcomes k.2.1 yes m).2,(outcomes k.2.1 yes m).1,
    (outcomes k.2.2.1 yes m).2,(outcomes k.2.2.1 yes m).1⟩

theorem byHand {x : Three} (h : Valid false x) (i : Input) (z : Three)
    (v : Consent) (m : Bool) :
    act z (propose (changed x) i) v m = act z (AskAgain.fixed i) v m := by
  unfold propose
  rw [tie h]
  rfl

-- Start order and completion order are equal for every unsplit record.
-- In the split job the second owner to finish is actually A.
def byClose (i : Input) (aClosedFirst : Bool) :=
  AskAgain.fixed { i with firstID := aClosedFirst }

theorem alternative {x : Three} (h : Valid false x) (m : Bool) :
    (∀ i, byClose i i.firstID = propose (changed x) i) ∧
    act (crossed x false) (byClose (splitInput x) false) yes m = (true,1,true) := by
  refine ⟨fun i => ?_,?_⟩
  · unfold propose
    rw [tie h]
    rfl
  · have j := congrArg Mark.seen (actual h (r := unseen) (options h).1 false false)
    change intactInput x = _ at j
    rw [← (ambiguous h).1,j]
    exact (outcomes (regimes h false).2.2.1 yes m).1

-- Direct timely access to the previous period's light (cash is one).
theorem direct {z : Three} {d : Bool} (h : Valid d z) (m : Bool) :
    act z (lit z.pair) yes m =
      (if d then (false,2,true) else (true,1,true)) := by
  rw [signal h.1]
  cases d
  · exact (outcomes h yes m).1
  · exact (outcomes h yes m).2

-- The conflict is operational: keep eligibility after the dark history,
-- and obtain a real participation after the bright one. A fixed proposal
-- inferred only from the common evidence cannot accomplish both.
theorem noSingle {x : Three} (h : Valid false x) (m : Bool) (policy : Input → Bool) :
    ¬ ((act (after x unseen) (policy (intactInput x)) yes m).2.2 = true ∧
       (act (crossed x false) (policy (splitInput x)) yes m).1 = true) := by
  have k := regimes h false
  rw [← (ambiguous h).1]
  cases policy (intactInput x)
  · rw [(outcomes k.2.2.1 yes m).2]
    exact fun z => Bool.noConfusion z.2
  · rw [(outcomes k.2.1 yes m).1]
    exact fun z => Bool.noConfusion z.1

-- A different authorization: C may pre-commit one extra write ONLY
-- when its own observation is dark. C observes after the main contact
-- but before hitting B. C does not get the booking result as a message.
def atC (z : Three) (signed m : Bool) :=
  if signed then swap (wait 2 (enter z m).lines) else beforeC (pause z) false

def conditional (z : Three) (v : Consent) (m : Bool) : Bool × Score :=
  let signed := sign z true v
  let pay := v.c && !sees (atC z signed m)
  (pay, if signed then together z m else apart z pay)

theorem fallback {z : Three} {d : Bool} (h : Valid d z) (v : Consent) (m : Bool) :
    conditional z v m =
      if !d && v.b && v.a then (false,true,1,true)
      else (v.c,false,1 + v.c.toNat,v.c) := by
  have dark : sees (atC z false m) = false := (bothSolo (paused h) false).1
  have signed : sign z true v = (!d && v.b && v.a) := by
    rw [lock,available h]
    cases d <;> cases v.b <;> rfl
  unfold conditional
  rw [signed]
  cases e : !d && v.b && v.a with
  | false =>
    dsimp only
    rw [dark,separatePay h]
    cases v.c <;> rfl
  | true =>
    have on : Valid false z := by
      cases d
      · exact h
      · exact Bool.noConfusion e
    have light : sees (atC z true m) = true :=
      atContact (swapped (waiting (entry on m).1 2))
    dsimp only
    rw [light,jointPay on]
    cases v.c <;> rfl

theorem withoutHistory {z : Three} {d : Bool} (h : Valid d z) (m : Bool) :
    (conditional z yes m).2 = act z (lit z.pair) yes m := by
  rw [fallback h,direct h]
  cases d <;> rfl

#print axioms admitted
#print axioms noSingle
#print axioms regimes
#print axioms sameBills
#print axioms ambiguous
#print axioms noDecoder
#print axioms lock
#print axioms outcomes
#print axioms reversal
#print axioms byHand
#print axioms alternative
#print axioms direct
#print axioms fallback
#print axioms withoutHistory
end BillAction
