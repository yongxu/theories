import NextOpening

/-!
Unknown opening. What information must a message, written before
the new timetable is set, preserve? Allow all the current observations
in both passes, but no new probe or actual arrival times.
-/
namespace OpeningReport
open VoiceOverlap BillAction LearnContact SoloClock ClockCost ClockAction
open Shift Ticket Dao.Core.Observation
open WenBridges.ExactSummaryIffFibers (daoFromWen)

-- Two early readings suffice when they agree. When they differ,
-- the answer is exactly the eligibility handed over from before.
def localAnswer (p : Panel) : Option Bool :=
  if p.2.1 == p.2.2.2.2.1 then some (!p.2.1) else none

def usePrevious (openAtStart : Bool) (p : Panel) :=
  (localAnswer p).getD openAtStart

theorem decode {z : Three} {d : Bool} (h : Valid d z) (c : Shift) (a : Ticket) (b : Bool) :
    usePrevious (!d) (play z c a b).pre = answer z c a b := by
  rw [capture h,(paid h c a b).1]
  cases label c a b <;> cases d <;> cases b <;> rfl

-- Histories can be any family of preceding decisions, including refusals.
-- The message may depend on all of that history but not on C's next time.
structure Past where
  world : Three
  dark : Bool
  ok : Valid dark world
  early : Bool
  agree : Consent
  damage : Bool

def start (p : Past) := next p.world p.early p.agree p.damage
def eligible (p : Past) := (act p.world p.early p.agree p.damage).2.2

theorem opens (p : Past) : Valid (!(eligible p)) (start p) :=
  (accounting p.ok p.early p.agree p.damage).1

-- Obtain the bit from the last two bills. No question to the gate.
def retained (p : Past) :=
  let fees := raw p.world p.early p.agree p.damage
  fees.2.1 == 1 || fees.2.2 == 2

theorem source (p : Past) : retained p = eligible p := by
  unfold retained eligible
  dsimp only
  rw [(accounting p.ok p.early p.agree p.damage).2]
  have e := outcomes p.ok p.agree p.damage
  cases p.early
  · rw [e.2]
    cases p.agree.c <;> rfl
  · rw [e.1]
    cases !p.dark && p.agree.b && p.agree.a <;> rfl

def current (z : Three) (c : Shift) (a : Ticket) (b : Bool) :=
  let r := play z c a b
  (r.pre,r.note)

-- For either payer and any ticket, both openings can have the
-- identical mixed current panel, with opposite eligibility.
def matching (b l : Bool) := if b == l then s0 else s3

theorem overlap (p : Past) (a : Ticket) (b : Bool) :
    let c := matching b (eligible p)
    current (start p) c a b = ((note b).1,note b) ∧
    answer (start p) c a b = eligible p := by
  have u := opens p
  unfold current
  dsimp only
  rw [capture u,(played u _ _ _).2,(paid u _ _ _).1]
  cases eligible p <;> cases a <;> cases b <;> exact ⟨rfl,rfl⟩

variable {H Q : Type}

def task (last : H → Past) (a : Ticket) (b y : Bool) (s : H × Shift) :=
  answer (start (last s.1)) s.2 a b = y

def packet (last : H → Past) (a : Ticket) (b : Bool) (save : H → Q) (s : H × Shift) :=
  (save s.1,current (start (last s.1)) s.2 a b)

-- Use the exported Wen theorem in both directions. The incoming shift
-- may be chosen independently for every preceding history.
theorem handoffIff (last : H → Past) (a : Ticket) (b : Bool) (save : H → Q) :
    ExactSummary (task last a b) (packet last a b save) ↔
      ∀ h k, save h = save k → eligible (last h) = eligible (last k) := by
  refine (daoFromWen _ _ _ (task last a b) (packet last a b save)).trans ?_
  constructor
  · intro same h k eq
    have l := overlap (last h) a b
    have r := overlap (last k) a b
    have hit := same (h,matching b (eligible (last h))) (k,matching b (eligible (last k)))
      (Prod.ext eq (l.1.trans r.1.symm)) (eligible (last k))
    exact l.2.symm.trans (hit.mpr r.2)
  · intro same s t eq y
    have i := same s.1 t.1 (congrArg Prod.fst eq)
    have j := congrArg (fun e => e.2.1) eq
    have u (p : Past) (c : Shift) :
        answer (start p) c a b = usePrevious (eligible p) (current (start p) c a b).1 := by
      have k := decode (opens p) c a b
      rw [Bool.not_not] at k
      exact k.symm
    unfold task
    unfold packet at j
    dsimp only at j
    rw [u,u,i,j]

theorem sufficient (a : Ticket) (b : Bool) :
    ExactSummary (task id a b) (packet id a b retained) := by
  apply (handoffIff id a b retained).mpr
  exact fun p q e => (source p).symm.trans (e.trans (source q))

-- The distinction is inhabited after actual visits: the sole
-- difference between these two prior decisions is C's payment.
def lastJob {x : Three} (h : Valid false x) (pay : Bool) : Past :=
  ⟨(play (KeepLook.archive x).1 s3 mid false).world,false,
    (played (KeepLook.collected h).1 s3 mid false).1,false,⟨true,true,pay⟩,false⟩

theorem paymentIff {x : Three} (h : Valid false x) (a : Ticket) (b : Bool)
    (save : Bool → Q) :
    ExactSummary (task (lastJob h) a b) (packet (lastJob h) a b save) ↔
      save false ≠ save true := by
  have status (pay : Bool) : eligible (lastJob h pay) = pay :=
    congrArg (fun s : Score => s.2.2)
      (outcomes (lastJob h pay).ok (lastJob h pay).agree false).2
  refine (handoffIff (lastJob h) a b save).trans ?_
  constructor
  · intro e same
    have bad := e false true same
    rw [status,status] at bad
    exact Bool.noConfusion bad
  · intro diff p q eq
    rw [status,status]
    cases p <;> cases q <;>
      first | rfl | exact False.elim (diff eq) | exact False.elim (diff eq.symm)

-- With consent restored, the bit from the actual bills and the
-- incoming early readings suffice even after the veto.
theorem reopen (p : Past) (c : Shift) (a : Ticket) (b m : Bool) :
    let r := play (start p) c a b
    let offer := usePrevious (retained p) r.pre
    act r.world offer yes m = outcome (label c a b) yes ∧
    Valid false (next r.world offer yes m) := by
  have k := opens p
  have e := decode k c a b
  rw [Bool.not_not,(paid k c a b).1] at e
  have v := (played k c a b).1
  dsimp only
  rw [source p,e]
  have good : act (play (start p) c a b).world (label c a b) yes m =
      outcome (label c a b) yes := by
    have o := outcomes v yes m
    cases w : label c a b
    · exact o.2
    · rw [w] at o
      exact o.1
  have t := (accounting v (label c a b) yes m).1
  have u : (!(outcome (label c a b) yes).2.2) = false := by cases label c a b <;> rfl
  rw [good,u] at t
  exact ⟨good,t⟩

-- The delivered criterion calls both the exported proof and the actual
-- billing and observation laws. Removing one input must be visible.
open Lean in
run_cmd do
  let d := WenBridges.Guard.reach (← getEnv) ``sufficient
  unless d.contains ``WenCone.exact_summary_iff_fibers.DaoliKernelV2Export.exact_summary_iff_fibers &&
      d.contains ``ClockCost.accounting && d.contains ``SoloClock.capture do
    throwError "Missing Wen proof, actual payment or earlier reading"

#print axioms decode
#print axioms opens
#print axioms source
#print axioms overlap
#print axioms handoffIff
#print axioms sufficient
#print axioms paymentIff
#print axioms reopen
end OpeningReport
