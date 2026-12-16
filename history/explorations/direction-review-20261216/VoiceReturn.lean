import EncounterSuccession
import Dao.Core.RepairEvidence
import VoiceValue

/-!
# When the second reader can come first

An established reference belongs to B (false). A (true) controls the job.
The two handoff lines persist. Each new job is a separate damaged line.
Booking and payment rules are assumptions. The light, bills, readings,
result of intervention and consequent cash flows are computed below.
-/

namespace VoiceReturn

open Dao.Core.LocalRegeneration Dao.Core.RepairEvidence
open EncounterTrace EncounterStart EncounterSuccession

/-- The origin can be made from two unvisited lines. -/
def opening (p q : Bool) := hand (virgin p q) (false,false)

theorem opened (p q : Bool) : Named false false (opening p q) :=
  history p q (false,false) []

def lit (x : Pair) := right (side x false)

theorem signal {x : Pair} {due : Bool} (h : Named false due x) : lit x = !due := by
  have e : (!lit x) = due := darkIffDue h false
  cases t : lit x <;> rw [t] at e <;> rw [← e] <;> rfl

theorem aVisit {x : Pair} {due : Bool} (h : Named false due x) (full : Bool) :
    Named false (!full) (hand x (true,full)) ∧
    lit (hand x (true,full)) = full ∧
    (visit x (true,full)).bill = (if full then [false,true] else [false]) := by
  have t : Condition false true due (x.2,x.1) :=
    ⟨h.2.1,h.1,fun bad => h.2.2 ⟨bad.2,bad.1⟩⟩
  have k : Named false (!full) (hand x (true,full)) := (relay h (true,full)).2
  exact ⟨k,(signal k).trans (by cases full <;> rfl),(manage full t).2.2⟩

/-- This works even in darkness. A ban on booking from a dark line is
an extra rule of this game, not a theorem about the medium. -/
theorem bVisit {x : Pair} {due : Bool} (h : Named false due x) :
    Named false false (hand x (false,false)) ∧
    (visit x (false,false)).bill = [false] :=
  ⟨(relay h (false,false)).2, (manage false h).2.2⟩

/-- Count every advance in the actual plan, apart from the mandatory
first tick. Neither looking nor lighting takes an extra tick. -/
def advances : Plan → Pair → Nat
  | .done _, _ => 0
  | .look f, x => advances (f (eyes x)) x
  | .advance l r k, x => 1 + advances k (turn x l r)
  | .light b i k, x => advances k (put x b i)

def ticks (x : Pair) (v : Visit) :=
  1 + advances (EncounterStart.policy v.2) (turn (order v.1 x) true false)

private theorem duration {a b due : Bool} {x : Pair} (h : Condition a b due x) (full : Bool) :
    1 + advances (EncounterStart.policy full) (turn x true false) = if a then 1 else 2 := by
  obtain ⟨⟨_,left⟩,_,_⟩ := h
  have read : dark (eyes (turn x true false)).1 = a :=
    (EncounterRenewal.oneWrite (post left)).1
  unfold EncounterStart.policy
  rw [advances,read]
  cases a
  · rw [if_neg Bool.false_ne_true,advances,advances]
    split <;> cases full <;> rfl
  · rfl

/-- F leaves A waiting for B, E leaves B waiting for A. -/
theorem waiting {x : Pair} {due : Bool} (h : Named false due x) :
    ticks (hand x (true,true)) (false,false) = 1 ∧
    ticks (hand x (false,false)) (true,true) = 2 := by
  have j := (bVisit h).1
  have swapped : Condition false true false
      ((hand x (false,false)).2,(hand x (false,false)).1) :=
    ⟨j.2.1,j.1,fun bad => j.2.2 ⟨bad.2,bad.1⟩⟩
  exact ⟨duration (aVisit h true).1 false,duration swapped true⟩

inductive Order where
  | solo | risk | invite | early

/-- Permission to offer an early slot, before the job is seen. -/
def CanOffer (x : Pair) (cash : Nat) := lit x = true ∧ 1 ≤ cash

/-- Once the order is agreed, each main visit incurs its own actual bill. -/
structure Shift where
  lines : Pair
  a : Nat
  b : Nat

def shift (x : Pair) : Order → Shift
  | .solo | .risk =>
    ⟨hand x (true,false),(visit x (true,false)).bill.length,0⟩
  | .invite =>
    let y := hand x (true,true)
    ⟨hand y (false,false),(visit x (true,true)).bill.length,(visit y (false,false)).bill.length⟩
  | .early =>
    let y := hand x (false,false)
    ⟨hand y (true,true),(visit y (true,true)).bill.length,(visit x (false,false)).bill.length⟩

def paired : Order → Bool
  | .early | .invite => true
  | .solo | .risk => false

theorem handoff {x : Pair} {due : Bool} (h : Named false due x) (o : Order) :
    Named false (!(paired o)) (shift x o).lines ∧
    (shift x o).a = (if paired o then 2 else 1) ∧
    (shift x o).b = (if paired o then 1 else 0) := by
  cases o with
  | solo | risk =>
    have k := aVisit h false
    exact ⟨k.1,congrArg List.length k.2.2,rfl⟩
  | invite =>
    have k := aVisit h true
    have j := bVisit k.1
    exact ⟨j.1,congrArg List.length k.2.2,congrArg List.length j.2⟩
  | early =>
    have j := bVisit h
    have k := aVisit j.1 true
    exact ⟨k.1,congrArg List.length k.2.2,congrArg List.length j.2⟩

/-- Site 2 is always missing. Only the status of its supports varies. -/
def fault (mild : Bool) : Damage := ⟨true,!mild⟩

theorem readings (mild : Bool) :
    first (fault mild) = false ∧ second (fault mild) = mild := by
  cases mild <;> exact ⟨rfl,rfl⟩

def write (o : Order) (d : Damage) : Bool :=
  match o with
  | .solo => true
  | .risk => false
  | .invite | .early => decideWrite (first d) (second d)

def result (o : Order) (d : Damage) := step (intervene d (write o d))

/-- Score a job by site 0. On this family that tests the whole field. -/
theorem score (o : Order) (mild : Bool) :
    Same (result o (fault mild)) (Dao.Core.LocalRegeneration.run .six 2) ↔
      result o (fault mild) 0 = true := by
  refine ⟨fun ok => ok 0, ?_⟩
  cases o with
  | solo => exact fun _ => alwaysWrite _
  | invite | early => exact fun _ => (selectiveRepair _).1
  | risk =>
    cases mild
    · exact fun bad => Bool.noConfusion (show false = true from bad)
    · exact fun _ => repairSix

theorem masked : Same (result .solo (fault false)) (result .solo (fault true)) :=
  (alwaysWrite (fault false)).trans (alwaysWrite (fault true)).symm

def wage : Order → Nat
  | .solo | .risk => 0
  | .invite => 2
  | .early => 1

structure Row where
  owner : Nat
  reader : Nat
  news : Option Bool
  lamp : Bool

/-- One common unit covers A's mandatory visit. Before netting, check
that the revenues really cover every charge (see balanced). -/
def receipts (o : Order) (d : Damage) := 1 + if result o d 0 then 20 else 0
def spent (o : Order) (d : Damage) (a : Nat) := a + wage o + if write o d then 10 else 0

def settle (o : Order) (d : Damage) (a b : Nat) (lamp : Bool) : Row :=
  ⟨receipts o d - spent o d a,wage o - b,
    if paired o then some (second d) else if write o d then none else some (result o d 0),
    lamp⟩

def play (x : Pair) (o : Order) (mild : Bool) : Row :=
  let z := shift x o
  settle o (fault mild) z.a z.b (lit z.lines)

/-- The small evaluator exported to the game checker. -/
def row (o : Order) (mild : Bool) :=
  settle o (fault mild) (if paired o then 2 else 1) (if paired o then 1 else 0) (paired o)

theorem reduce {x : Pair} {due : Bool} (h : Named false due x) (o : Order) (mild : Bool) :
    play x o mild = row o mild := by
  obtain ⟨t,a,b⟩ := handoff h o
  have l : lit (shift x o).lines = paired o := (signal t).trans (by cases o <;> rfl)
  change settle o (fault mild) (shift x o).a (shift x o).b (lit (shift x o).lines) = _
  rw [a,b,l]
  rfl

theorem balanced {x : Pair} {due : Bool} (h : Named false due x) (o : Order) (mild : Bool) :
    let cost := spent o (fault mild) (shift x o).a
    cost + (play x o mild).owner = receipts o (fault mild) ∧ cost ≤ 14 ∧
    (shift x o).b + (play x o mild).reader = wage o := by
  dsimp only
  rw [reduce h, (handoff h o).2.1, (handoff h o).2.2]
  cases o <;> cases mild <;> exact ⟨rfl,by decide,rfl⟩

theorem nextOffer {x : Pair} {due : Bool} (h : Named false due x) (o : Order)
    (cash : Nat) (mild : Bool) :
    CanOffer (shift x o).lines (cash + (play x o mild).reader) ↔
      paired o = true ∧ (1 ≤ cash ∨ o = .invite) := by
  have e : lit (shift x o).lines = paired o :=
    (signal (handoff h o).1).trans (by cases o <;> rfl)
  unfold CanOffer
  rw [reduce h,e]
  cases o with
  | solo | risk => exact ⟨fun t => Bool.noConfusion t.1,fun t => Bool.noConfusion t.1⟩
  | invite => exact ⟨fun _ => ⟨rfl,Or.inr rfl⟩,fun _ => ⟨rfl,Nat.succ_le_succ (Nat.zero_le _)⟩⟩
  | early =>
    exact ⟨fun t => ⟨rfl,Or.inl t.2⟩,fun t =>
      ⟨rfl,t.2.elim id (fun bad => nomatch bad)⟩⟩

/-- Opening intervention only. A advances the ordinary wage, B visits
first, A visits last. The exceptional lamp price is accounted separately,
so here only A's mandatory light is charged at its ordinary price. -/
def trial (x : Pair) (keep mild : Bool) : Row :=
  let y := hand x (false,false)
  let a := visit y (true,keep)
  settle .invite (fault mild) (a.bill.length - keep.toNat)
    (visit x (false,false)).bill.length (lit a.state)

theorem isolate {x : Pair} {due : Bool} (h : Named false due x) (keep mild : Bool) :
    let y := hand x (false,false)
    let z := hand y (true,keep)
    Named false (!keep) z ∧
    (visit y (true,keep)).bill.length = 1 + keep.toNat ∧
    trial x keep mild = ⟨(row .invite mild).owner + 1,1,some mild,keep⟩ := by
  obtain ⟨hb,bc⟩ := bVisit h
  obtain ⟨ha,light,ac⟩ := aVisit hb keep
  refine ⟨ha,?_,?_⟩
  · rw [ac]
    cases keep <;> rfl
  · unfold trial
    dsimp only
    change lit (visit (hand x (false,false)) (true,keep)).state = keep at light
    rw [ac,bc,light]
    cases keep <;> cases mild <;> rfl

def old : VoiceValue.Action → Order
  | .solo => .solo
  | .fund => .invite
  | .risk => .risk

def observations : VoiceValue.Action → Option Bool × Option Bool
  | .solo => (none,none)
  | .fund | .risk => (some false,some true)

/-- The coefficients in the private decision tree, per unit of either
environment's mass. The 80 on each side is eight times the solo flow. -/
theorem coefficients {x : Pair} {due : Bool} (h : Named false due x) (a : VoiceValue.Action) :
    let low := play x (old a) false
    let high := play x (old a) true
    4 * (low.owner + high.owner) = 80 + VoiceValue.credit a 1 ∧
    8 * low.owner + VoiceValue.cost a 1 = 80 ∧
    (low.news, high.news) = observations a := by
  dsimp only
  rw [reduce h,reduce h]
  cases a <;> exact ⟨rfl,rfl,rfl⟩

#print axioms isolate
#print axioms waiting
#print axioms opened
#print axioms signal
#print axioms aVisit
#print axioms bVisit
#print axioms handoff
#print axioms readings
#print axioms score
#print axioms masked
#print axioms reduce
#print axioms balanced
#print axioms nextOffer
#print axioms coefficients

private def exportRows : IO Unit := do
  for (o,tag) in [(Order.solo,"S"),(.risk,"R"),(.invite,"F"),(.early,"E")] do
    for mild in [false,true] do
      let t := row o mild
      let news := match t.news with
        | none => "-"
        | some b => toString b.toNat
      IO.println s!"VOICE {tag} {mild.toNat} {t.owner} {t.reader} {news} {t.lamp.toNat}"

#eval exportRows

end VoiceReturn
