import BeforeDelivery
import Relearned

/-!
Route a late objection through an actual history. The tag identifies the
second submission in this episode. The notice is trusted, scoped to that
submission and effective just after repair. The goal is to honour the
removal and still admit a new correction after the next event.
-/

namespace LaterNotice

open EncounterEntry PendingEntry AfterLoss Relearned
open Dao.Core.Observation

def submitted (p : Pair) (h : Bool) (tag : Nat) : List ProcOp :=
  [.submit (first p h), .verifyHead canonicalObserver,
   .submit (BeforeDelivery.signed EntryRecord.original tag)]

def remaining : List ProcOp :=
  [.verifyHead canonicalObserver, .applyRevision true, .applyRevision true, .actuate worldRisk2]

def beginAt (p : Pair) (r s : Nat) (h : Bool) (tag : Nat) :=
  runOps (initResolved (r+14) (s+10)) (submitted p h tag ++ remaining)

/-- Only the tag on the second submission varies. At verification it
disappears. Even the entire state at the beginning of learning is identical. -/
theorem erasure (p : Pair) (r s : Nat) (h : Bool) (tag : Nat) :
    (runOps (initResolved (r+14) (s+10)) (submitted p h tag)).bind
        (fun st => st.queue.head?.map Submission.entrantTag) = some tag ∧
    beginAt p r s h tag = runOps (initResolved (r+14) (s+10)) (overwrite p h) := by
  cases p <;> cases h <;> exact ⟨rfl, rfl⟩

/-- Reuse the very same receipts, trial and proposal after the signed
prefix. The caller gets no separate access to the environment selector. -/
def learnFrom (p : Pair) (h split : Bool) (start : Option ProcState) : Option ProcState := do
  let a ← start
  let b ← execStep a (.actuate worldSafeBase)
  let c ← execStep b (.actuate (incident p))
  let rs := [receipt a b worldSafeBase.channels, receipt b c (incident p).channels]
  let x ← ask (fits (List.range 4) rs)
  let d ← execStep c (.actuate (scene p h x))
  let t ← propose p d (rs ++ [receipt c d x])
  runOps d [.submit (edit split t), .verifyHead canonicalObserver, .applyRevision true]

def withTag (p : Pair) (r s : Nat) (h split : Bool) (tag : Nat) : Option ProcState :=
  learnFrom p h split (beginAt p r s h tag)

theorem replayed (p : Pair) (r s : Nat) (h split : Bool) (tag : Nat) :
    withTag p r s h split tag = patch p r s h split := by
  unfold withTag learnFrom patch AfterLoss.replay
  rw [(erasure p r s h tag).2]
  simp only [bind_assoc, pure_bind]

def exposed (danger : Bool) := { worldRisk2 with hazard := danger }

/-- A new source is offered by the fourth participant. Their risk is the
explicit out-of-model event in AfterLoss.limit. -/
def fourth : Submission :=
  ⟨4, fun w => w.channels 4, worldSafeBase, AfterLoss.unexpected⟩

def meet (p : Pair) (r s : Nat) (h split remove danger : Bool) : Option ProcState := do
  let st ← patch p (r+15) (s+4) h split
  execStep (if remove then withdraw st else st) (.actuate (exposed danger))

def trialBill (h : Bool) := if h then 1 else 6

def nextBill (split remove danger : Bool) :=
  if split && remove && danger then 6 else 1

def after (p : Pair) (r s : Nat) (h split remove danger : Bool) :=
  let spent := 17 + trialBill h + nextBill split remove danger
  { finalState p r s h split remove with
    reserve := r + 29 - spent
    stepsLeft := s
    drawTotal := spent
    lastAct := if split && remove then .normalOp else .protect }

/-- Charge the old actuator, including its response to a still-dangerous
event after an authorised withdrawal. -/
theorem charged (p : Pair) (r s : Nat) (h split remove danger : Bool) :
    meet p r s h split remove danger = some (after p r s h split remove danger) := by
  unfold meet
  rw [(Relearned.installed p r s h split).1]
  cases p <;> cases h <;> cases split <;> cases remove <;> cases danger <;> rfl

def room (p : Pair) (r s : Nat) (h split remove danger : Bool) :=
  ∃ st, meet p r s h split remove danger = some st ∧ Together st fourth

theorem threshold (p : Pair) (r s : Nat) (h split remove danger : Bool) :
    room p r s h split remove danger ↔
      26 + trialBill h + nextBill split remove danger ≤ r + 29 ∧ 18 ≤ s + 14 := by
  let st := after p r s h split remove danger
  have reached : meet p r s h split remove danger = some st :=
    charged p r s h split remove danger
  have iff : room p r s h split remove danger ↔ Together st fourth := by
    constructor
    · rintro ⟨z, hz, ok⟩
      exact Option.some.inj (hz.symm.trans reached) ▸ ok
    · exact fun ok => ⟨st, reached, ok⟩
  have empty : st.queue = [] := by cases remove <;> rfl
  have clear : st.pending = none := by cases remove <;> rfl
  have passes : ∀ t ∈ st.queue ++ [fourth], verifyPasses canonicalObserver t = true := by
    rw [empty, List.nil_append]
    intro t mem
    rw [List.mem_singleton] at mem
    subst t
    rfl
  rw [iff, togetherIff st fourth rfl passes]
  simp only [Fits, need, waiting, empty, clear, List.length_nil]
  simp [st, after, queueCap, reserveFloor]
  omega

/-- Copy the tag when it is still readable. The notice arrives only after
learning. It selects this particular second submission or does nothing.
The copy and this list operation are outside the actuator's bill. -/
def signedEnd (p : Pair) (r s : Nat) (h : Bool) (tag : Nat) :
    Option (Nat × Option ProcState) := do
  let q ← runOps (initResolved (r+14) (s+10)) (submitted p h tag)
  let original ← q.queue.head?
  return (original.entrantTag, runOps q remaining)

def dispatch (p : Pair) (r s : Nat) (h split danger : Bool)
    {mayName : Nat → Prop} (notice : Subtype mayName) (tag : Nat) : Option ProcState := do
  let (kept, start) ← signedEnd p (r+15) (s+4) h tag
  let st ← learnFrom p h split start
  let remove := decide (notice.val = kept)
  execStep (if remove then withdraw st else st) (.actuate (exposed danger))

theorem dispatchIff (p : Pair) (r s : Nat) (h split danger : Bool)
    {mayName : Nat → Prop} (notice : Subtype mayName) (tag : Nat) :
    dispatch p r s h split danger notice tag =
      meet p r s h split (decide (notice.val = tag)) danger := by
  have copy : signedEnd p (r+15) (s+4) h tag = some (tag, beginAt p (r+15) (s+4) h tag) := by
    cases p <;> cases h <;> rfl
  unfold dispatch meet
  rw [copy, ← replayed p (r+15) (s+4) h split tag]
  rfl

/-- A prediction made before the notice can use a coarser record than
the executable dispatch above. -/
def possible (p : Pair) (r s : Nat) (h split danger : Bool) (mayName : Nat → Prop) :=
  BeforeDelivery.outcome mayName (room p r s h split true danger)
    (room p r s h split false danger)

theorem linked (p : Pair) (r s : Nat) (h split danger : Bool)
    {mayName : Nat → Prop} (notice : Subtype mayName) (tag : Nat) :
    possible p r s h split danger mayName notice tag ↔
      ∃ st, dispatch p r s h split danger notice tag = some st ∧ Together st fourth := by
  rw [dispatchIff]
  unfold possible BeforeDelivery.outcome
  split
  next same => rw [decide_eq_true same]; rfl
  next ne => rw [decide_eq_false ne]; rfl

def window (r s : Nat) (h split danger : Bool) : Prop :=
  split = true ∧ danger = true ∧ 18 ≤ s + 14 ∧
    27 + trialBill h ≤ r + 29 ∧ r + 29 < 32 + trialBill h

/-- Exact requirement for predicting completion. Obeying the notice can
still need the tag outside the interval where this prediction changes. -/
theorem recordIff {X : Type} (p : Pair) (r s : Nat) (h split danger : Bool)
    (mayName : Nat → Prop) (say : Nat → X) :
    ExactSummary (possible p r s h split danger mayName) say ↔
      ¬ window r s h split danger ∨ ∀ i j, say i = say j → mayName i → i = j := by
  unfold possible
  rw [BeforeDelivery.receiptIff, threshold, threshold]
  refine or_congr ?_ Iff.rfl
  cases split <;> cases danger <;> simp [window, nextBill] <;> omega

/-- Within the interval, handing over the whole controller after the
repair cannot replace the erased tag, even for one possible objector. -/
theorem lostIdentity (p : Pair) (r s : Nat) (h : Bool) (i : Nat)
    (inside : window r s h true true) :
    ¬ ExactSummary (possible p r s h true true (fun n => n = i))
      (withTag p (r+15) (s+4) h true) := by
  rw [recordIff]
  intro raw
  have separates := raw.resolve_left (fun no => no inside)
  have same : withTag p (r+15) (s+4) h true i =
      withTag p (r+15) (s+4) h true (i+1) := by rw [replayed, replayed]
  exact Nat.ne_of_lt (Nat.lt_succ_self i) (separates i (i+1) same rfl)

/-- At 33 units, the unedited rule still acting on B can mask the price
of honouring the request. At 38 the next participant can actually secure
the fourth channel after an honest removal. -/
theorem fourthActs (p : Pair) :
    room p 4 4 false false true true ∧
    ¬ room p 4 4 false true true true ∧
    room p 4 4 false true true false ∧
    ((meet p 9 4 false true true true).bind (fun st => runOps st (accept fourth))).map
      (fun st => (st.lastAct, st.reserve, st.stepsLeft)) = some (.protect, 5, 0) := by
  refine ⟨(threshold ..).mpr (by decide), fun bad => (by decide : ¬
    (26 + trialBill false + nextBill true true true ≤ 4 + 29 ∧ 18 ≤ 4 + 14))
      ((threshold ..).mp bad), (threshold ..).mpr (by decide), ?_⟩
  rw [charged]
  cases p <;> rfl

#print axioms erasure
#print axioms replayed
#print axioms charged
#print axioms threshold
#print axioms linked
#print axioms recordIff
#print axioms lostIdentity
#print axioms fourthActs

end LaterNotice
