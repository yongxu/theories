import SupplyTrace

/-! The common field is written by the same protected event, then B is
withdrawn. Every request, including a missed return, pays the original
actuator. The receiver gets neither a transcript nor a supply flag. -/

namespace SharedHandoff

open EncounterEntry PendingEntry ActingNames GuidedVisit
open AfterLoss (Pair)
open LaterNotice (trialBill fourth)
open Dao.Core.LocalRegeneration Dao.Core.Observation
open SharedVisits SupplyTrace
open Retest (Input Mask left both)
open ReturnVisit (Joint Outcome Visit)

def start (p : Pair) (r s : Nat) (h phase : Bool) (x : Input) : Option Joint := do
  let (st,active) ← Retest.recordAndAct p r s h x
  return (KeptAfterLoss.cut true st, SharedLamp.write phase active)

def episode (p : Pair) (r s : Nat) (h phase : Bool) (vs : List Call) (x : Input) :=
  (start p r s h phase x).bind (SharedVisits.run vs)

def handoff (plain : Bool) (p : Pair) (r s : Nat) (h phase : Bool) (vs : List Call) :=
  ∃ z : Input → Joint, ExactSummary (answer p r s h 1) z ∧ ∀ x,
    episode p r s h phase vs x = some (List.replicate vs.length x.val, z x) ∧
    (plain = true → last (z x).2 = x.val) ∧ Together (z x).1 fourth

theorem entry (p : Pair) (r s : Nat) (h phase : Bool) (x : Input) :
    start p r s h phase x = some (KeptAfterLoss.cut true (common p r s h),
      beginAt (!phase) full x) := by
  simp [start, Retest.sameVisit, SharedLamp.written, beginAt, full]

/-- R = r + 29 and T = s + 15. The scheduling condition does not use
the initial reserve, the firing set, or the phase of the field. -/
theorem threshold (plain : Bool) (p : Pair) (r s : Nat) (h phase : Bool) (vs : List Call) :
    handoff plain p r s h phase vs ↔
      possible plain vs ∧ 27 + trialBill h + amount vs ≤ r + 29 ∧ 18 + vs.length ≤ s + 15 := by
  let st := KeptAfterLoss.cut true (common p r s h)
  have same : handoff plain p r s h phase vs ↔ works plain vs st (beginAt (!phase) full) := by
    simp only [handoff, Retest.sufficientIff, episode, entry, works, delivered]
    rfl
  have money : st.reserve + 18 + trialBill h = r + 29 := by
    cases p <;> cases h <;> rfl
  have time : st.stepsLeft = s+1 := rfl
  have ok : able st := readyAfter p r s h
  rw [same,criterion plain vs ok,enough,time]
  apply and_congr Iff.rfl
  omega

def alone (u : Visit) : Call := ⟨u,false⟩

private theorem oldWord (plain : Bool) (vs : List Visit) :
    possible plain (vs.map alone) ↔ ∀ v ∈ vs, KeptAfterLoss.live true v := by
  induction vs with
  | nil => simp [possible]
  | cons v vs ih =>
    rw [List.map_cons,possible,List.forall_mem_cons]
    simp [alone,permits,fires,KeptAfterLoss.live,ih]

private theorem oldBill (vs : List Visit) (on : ∀ v ∈ vs, KeptAfterLoss.live true v) :
    amount (vs.map alone) = vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.forall_mem_cons] at on
    have yes : fires (alone v) = true := decide_eq_true (on.1.2 rfl)
    rw [List.map_cons,amount,yes,if_pos rfl,ih on.2,List.length_cons,Nat.add_comm]

/-- Without the other claim, both versions give exactly the previous
answer for every itinerary, including broken wires and arbitrary waits. -/
theorem previous (plain : Bool) (p : Pair) (r s : Nat) (h phase : Bool) (vs : List Visit) :
    handoff plain p r s h phase (vs.map alone) ↔
      KeptAfterLoss.handoff p r s h true phase vs := by
  rw [threshold,KeptAfterLoss.threshold,oldWord,List.length_map]
  apply and_congr_right
  intro on
  rw [oldBill vs on]

/-- Even the supply is identical after two further contacts on the
worn-out source. There is no output history in the joint state. -/
theorem gone (p : Bool) (wait : Nat) (auth other : Bool) :
    (SharedLamp.read (evolve (worn p both) wait) auth other).2 =
    (SharedLamp.read (evolve (worn p Retest.right) wait) auth other).2 := by
  unfold worn
  rw [SharedLamp.quiet, SharedLamp.quiet,SharedLamp.contact,SharedLamp.contact]
  rfl

def first (other : Bool) : Call := ⟨⟨0,left,true⟩,other⟩
def next (u : Input) (wire : Bool) : Call := ⟨⟨0,u,wire⟩,false⟩

/-- Last reader sees just the last two samples on the right, or also
the two supply sites on the left. Both actions and the complete correction
run through the existing interpreter. -/
def execute (r : Nat) (other : Bool) (u : Input) (wire : Bool) (x : Input) :
    Option (List Mask × Mask × Bool × Mask × Nat × Option (Act × Nat × Nat)) := do
  let (answers,st,field) ← episode .zeroTwo r 5 false false [first other,next u wire] x
  let finish := (runOps st (accept fourth)).map fun z => (z.lastAct,z.reserve,z.stepsLeft)
  return (answers,last field,SharedLamp.lit field,recover field,st.reserve,finish)

theorem casesAtTurn :
    execute 6 false left false both =
      some ([both.val,both.val],left.val,true,left.val,9,some (.protect,5,0)) ∧
    execute 6 true left false both =
      some ([both.val,both.val],left.val,false,both.val,9,some (.protect,5,0)) ∧
    execute 6 true left false left =
      some ([left.val,left.val],left.val,true,left.val,9,some (.protect,5,0)) ∧
    execute 6 true left false Retest.right =
      some ([Retest.right.val,Retest.right.val],both.val,false,Retest.right.val,9,
        some (.protect,5,0)) ∧
    execute 6 true Retest.right true both =
      some ([both.val,both.val],left.val,false,both.val,4,none) ∧
    execute 11 true Retest.right true both =
      some ([both.val,both.val],left.val,false,both.val,9,some (.protect,5,0)) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms entry
#print axioms threshold
#print axioms previous
#print axioms gone
#print axioms casesAtTurn

end SharedHandoff
