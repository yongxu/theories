import Dao.Core.Kernel.ResponseDiagnosis
import Dao.Alignment.Governance.VoteHandoff
import Dao.Core.Communication.RepairEvidence
import Dao.Alignment.Theory.TimelyObservation

/-!
Consumers of the finite action API. The examples use public guarantees.
Choices are tested for membership and feasibility, never for tie order.
-/
set_option genInjectivity false
set_option backward.match.sparseCases false

namespace Dao.Test.ResponseClient

open Dao.Core.Kernel.FiniteResponse
open Dao.Core.Kernel.ResponseDiagnosis
open Dao.Core.Kernel.Observation.Response (Common)

section Contracts

universe u v w x y
variable {S : Type u} {A : Type v} {E : Type w} {M : Type x}
variable (xs : List S) (menu : List A) (ok : S → A → Prop) (read : S → E)
variable [∀ s a, Decidable (ok s a)]

-- The consumer states the scope independently of CorrectAt, Common and SplitsAll.
-- A new default, a state-dependent answer or a weaker quantifier breaks this use.
theorem responseContract [DecidableEq E] :
    (∃ f : E → Option A, ∀ z, match f z with
      | none => ¬ ∃ s ∈ xs, read s = z
      | some a => (∃ s ∈ xs, read s = z) ∧ a ∈ menu ∧ ∀ s ∈ xs, read s = z → ok s a) ↔
    ∀ b : Obstruction xs menu ok, ∃ s ∈ b.rows, ∃ t ∈ b.rows, read s ≠ read t := by
  refine Iff.trans ?_ (repairIff xs menu ok read)
  constructor <;> rintro ⟨f, h⟩ <;> refine ⟨f, fun z => ?_⟩
  all_goals
    have good := h z
    cases e : f z <;> rw [e] at good <;> exact good

-- No equality test on messages. State the obligation in the user's terms,
-- without defining it by which branch the implementation happens to return.
theorem requestContract [DecidableEq E] (msg : S → M) (request : E → Bool) :
    (∀ b : Obstruction xs menu ok, ∃ s ∈ b.rows, ∃ t ∈ b.rows,
      (read s, if request (read s) then some (msg s) else none) ≠
      (read t, if request (read t) then some (msg t) else none)) ↔
    (∀ b : Obstruction xs menu ok, ∃ s ∈ b.rows, ∃ t ∈ b.rows,
      (read s, msg s) ≠ (read t, msg t)) ∧
    ∀ z, (∃ s ∈ xs, read s = z) → (¬ ∃ a ∈ menu, ∀ s ∈ xs, read s = z → ok s a) →
      request z = true := by
  refine (onDemandIff xs menu ok read msg request).trans ?_
  constructor
  · rintro ⟨full, needed⟩
    refine ⟨full, fun z seen blocked => needed z ?_⟩
    cases ask xs menu ok read z with
    | unseen absent => exact (absent seen).elim
    | pick a _ m good => exact (blocked ⟨a, m, good⟩).elim
    | blocked => rfl
  · rintro ⟨full, needed⟩
    refine ⟨full, fun z => ?_⟩
    cases ask xs menu ok read z with
    | unseen | pick => intro h; cases h
    | blocked b seen same =>
      intro _
      apply needed z seen
      rintro ⟨a, ma, good⟩
      obtain ⟨s, m, no⟩ := b.rejects a ma
      exact no (good s (b.listed s m) (same s m))

theorem diagnosisContract [DecidableEq E] (msg : S → M) :
    match diagnose xs menu ok read with
    | .rule f _ => ∀ z, CorrectAt xs menu ok read z (f z)
    | .noAction s .. => s ∈ xs ∧ (∀ a ∈ menu, ¬ ok s a) ∧ ¬ SplitsAll xs menu ok msg
    | .needsSignal z b .. =>
        (∀ s ∈ b.rows, read s = z) ∧ b.rows.Nodup ∧
        (∀ s ∈ b.rows, ∃ a ∈ menu, ¬ ok s a ∧ ∀ t ∈ b.rows, t ≠ s → ok t a) ∧
        (SplitsAll xs menu ok (fun s => (read s, msg s)) → b.Split msg) ∧
        ∃ code : S → Nat, (∀ s ∈ xs, code s < menu.length) ∧
          SplitsAll xs menu ok (fun s => (read s, code s)) := by
  cases diagnose xs menu ok read with
  | rule _ good => exact good
  | noAction s m no => exact ⟨m, no, noRepair m no msg⟩
  | needsSignal z b _ same minimal each =>
    exact ⟨same, minimal.1, minimal.2, Obstruction.mustDistinguish b same, (repairableIff _ _ _ _).mp each⟩

-- Recover the total-encoder formulation in docs/design/ONE-REPLY.zh.md.
-- An exhaustive alphabet and a filler remove both Option and membership.
theorem oneReplyContract {Q : Type y} [DecidableEq E]
    (receive : S → Q) (messages : List M) (full : ∀ m, m ∈ messages) (fallback : M) :
    (∃ send : E → M, ∃ act : M → Q → A,
      ∀ s ∈ xs, ok s (act (send (read s)) (receive s))) ↔
    ∃ act : M → Q → A,
      SplitsAll xs messages (fun s m => ok s (act m (receive s))) read := by
  have fixed := oneReplyIff xs messages read receive (fun s _ => ok s)
  constructor
  · rintro ⟨send, act, good⟩
    refine ⟨act, (fixed act).mp ?_⟩
    refine ⟨fun z => if ∃ s ∈ xs, read s = z then some (send z) else none,
      fun _ absent => if_neg absent, fun s ms => ?_⟩
    exact ⟨_, full _, if_pos ⟨s, ms, rfl⟩, good s ms⟩
  · rintro ⟨act, split⟩
    obtain ⟨send, _, good⟩ := (fixed act).mpr split
    refine ⟨fun z => (send z).getD fallback, act, fun s ms => ?_⟩
    obtain ⟨m, _, sent, works⟩ := good s ms
    change ok s (act ((send (read s)).getD fallback) (receive s))
    rw [sent]
    exact works

end Contracts

section PrintRooms

-- Each room has two slots. Give the one extra slot to the room that needs it.
abbrev Jobs := Nat × Nat
inductive Room where
  | north | south
  deriving BEq, DecidableEq
open Room

def loads : List Jobs := [(3, 2), (2, 3), (2, 2), (3, 1), (1, 3)]
def rooms := [north, south]
abbrev fits (s : Jobs) (a : Room) :=
  s.1 ≤ (if a = north then 3 else 2) ∧ s.2 ≤ (if a = south then 3 else 2)
def total (s : Jobs) := s.1 + s.2
def withPeak (s : Jobs) := (total s, max s.1 s.2)

-- Keep the actual losing rows. Recording the peak along with the total
-- does not distinguish them, so no such dispatch rule can work.
def conflict := (ask loads rooms fits total 5).obstruction?.get (by rfl)

theorem peakFails : ¬ ∃ f : Jobs → Option Room,
    ∀ z, CorrectAt loads rooms fits withPeak z (f z) := by
  intro works
  exact conflict.notSplit (see := withPeak) (z := (5, 3)) (by decide)
    ((repairIff loads rooms fits withPeak).mp works conflict)

-- One room's count suffices, including the two rows with north count 3.
-- The reader must also refuse an unrepresented count.
#guard match solve loads rooms fits Prod.fst with
  | .rule f _ => [1, 2, 3, 4].map f == [some south, some south, some north, none]
  | .blocked .. => false
#guard match solve loads rooms fits withPeak with
  | .blocked _ b .. => decide (b.rows.length ≤ rooms.length)
  | .rule .. => false

-- These conclusions use the actual proofs returned on *any* input.
example (xs : List Jobs) (z : Nat) :
    match ask xs rooms fits total z with
    | .pick a .. => Occupied xs total z ∧ a ∈ rooms ∧ Common (· ∈ xs) total fits z a
    | .unseen .. => ¬Occupied xs total z
    | .blocked b .. =>
      Occupied xs total z ∧ b.rows.length ≤ rooms.length ∧
      (∀ s ∈ b.rows, s ∈ xs ∧ total s = z) ∧
      (∀ a ∈ rooms, ∃ s ∈ b.rows, ¬ fits s a) := by
  cases ask xs rooms fits total z with
  | pick _ present mem good => exact ⟨present, mem, good⟩
  | unseen miss => exact miss
  | blocked b present same =>
    exact ⟨present, b.bound, fun s m => ⟨b.listed s m, same s m⟩, b.rejects⟩

-- A full-table client can use the proof without recomputing each answer.
example (xs : List Jobs) :
    match solve xs rooms fits total with
    | .rule f _ => ∀ z, CorrectAt xs rooms fits total z (f z)
    | .blocked z b .. => Occupied xs total z ∧ (∀ s ∈ b.rows, total s = z) ∧
        ¬ ∃ f : Nat → Option Room, ∀ r, CorrectAt xs rooms fits total r (f r) := by
  cases solve xs rooms fits total with
  | rule _ correct => exact correct
  | blocked z b present same =>
    exact ⟨present, same, fun h =>
      b.notSplit same ((repairIff xs rooms fits total).mp h b)⟩

-- Splitting the conflict at total 5 leaves another at total 4.
#guard match solve loads rooms fits (fun s => (total s, s == (3, 2))) with
  | .blocked z _ .. => z == (4, false)
  | .rule .. => false

-- Perfect information still cannot allocate six jobs to five slots.
#guard (ask ((3, 3) :: loads) rooms fits id (3, 3)).obstruction?.isSome

-- A blocked restricted menu need not mean missing information.
#guard (ask [(3, 2)] [south] fits total 5).obstruction?.isSome
#guard match ask [(3, 2)] rooms fits total 5 with
  | .pick a .. => a == north
  | _ => false
#guard (ask loads [] fits total 5).obstruction?.isSome
#guard match ask loads [] fits total 8 with
  | .unseen .. => true
  | _ => false
#guard match solve [] [] fits total with
  | .rule f _ => (f 5).isNone
  | .blocked .. => false

#guard match solve loads [] fits total with
  | .blocked _ b .. => b.rows.isEmpty
  | .rule .. => false

-- The first failing load has two incompatible allocations. A later row
-- needs six slots. Giving the scheduler more information cannot help it.
#guard match diagnose loads [north, north, south] fits total with
  | .needsSignal _ b .. => b.rows.length == 2
  | _ => false
#guard match diagnose (loads ++ [(3, 3)]) rooms fits total with
  | .noAction s .. => s == (3, 3)
  | _ => false
#guard match diagnose loads [] fits total with
  | .noAction .. => true
  | _ => false
#guard match diagnose [] [] fits total with
  | .rule f _ => (f 5).isNone
  | _ => false
#guard match diagnose loads rooms fits (fun s => s.1) with
  | .rule f _ => f 3 == some north && f 7 == none
  | _ => false

end PrintRooms

section ThreeChoices

-- Any two rows admit a common choice, but even a single report can need
-- three witnesses. No two-row failure test suffices.
inductive Door where
  | west | east | side
  deriving BEq
open Door
def doors := [west, east, side]
abbrev openDoor (s a : Door) := (s != a) = true
def silent (_ : Door) := false

#guard match ask doors doors openDoor silent false with
  | .blocked b .. => b.rows.length == 3
  | _ => false
#guard match solve doors doors openDoor (fun s => s == west) with
  | .rule f _ => f false == some west && (f true == some east || f true == some side)
  | .blocked .. => false

-- The side door is usable in some cases, but the sign can always point to
-- west or east. Reading and moving each cost one unit. We have two ticks.
open Dao.Alignment.Theory.TimelyObservation

def sign (permission : Prop) (delay budget : Nat) : ProbeSpec Door Door Bool where
  probeSafe _ := permission
  probeOut s := s == west
  probeDelay := delay
  actionTime _ := 1
  deadline _ := 2
  probeCost := 1
  actionCost _ := 1
  agency _ := budget

-- This call checks the actions after the probe. Permission to run the
-- probe is a separate obligation, used in canFollowSign below.
private def canRoute (e : ProbeSpec Door Door Bool) :=
  match solve doors [west, east] (TimelyOK openDoor e) e.probeOut with
  | .rule .. => true
  | .blocked .. => false

#guard canRoute (sign True 1 2)
#guard !canRoute (sign True 2 2)
#guard !canRoute (sign True 1 1)
#guard canRoute (sign False 1 2)

private theorem route (r : Bool) :
    ∃ a ∈ [west, east], Common (· ∈ doors) (· == west) openDoor r a := by
  cases r with
  | false =>
    refine ⟨west, .head _, ?_⟩
    intro s _ e
    cases s with
    | west => cases e
    | east | side => rfl
  | true =>
    refine ⟨east, .tail _ (.head _), ?_⟩
    intro s _ e
    cases s with
    | west => rfl
    | east | side => cases e

theorem canFollowSign (permission : Prop) (delay budget : Nat) :
    (∃ π, TimelyContingentCorrection (· ∈ doors) silent openDoor false
        (sign permission delay budget) π) ↔ permission ∧ delay + 1 ≤ 2 ∧ 2 ≤ budget := by
  let e := sign permission delay budget
  have cover (s : Door) : Cell (· ∈ doors) silent false s ↔ s ∈ doors :=
    ⟨fun h => h.1, fun m => ⟨m, rfl⟩⟩
  have keep : KeepsAChoice doors [west, east] (TimelyOK openDoor e) e.probeOut := by
    rintro r ⟨s, m, eq⟩ ⟨a, good⟩
    obtain ⟨b, mb, works⟩ := route r
    exact ⟨b, mb, fun t mt same => ⟨works t mt same, (good s m eq).2⟩⟩
  constructor
  · rintro ⟨π, safe, works⟩
    have h := (cover west).mpr (.head _)
    exact ⟨safe west h, (works west h).2⟩
  · rintro ⟨allowed, timely⟩
    apply (timelyObservationSplitsIff _ _ _ _ e doors cover [west, east] keep).mpr
    refine ⟨fun _ _ => allowed, ⟨fun _ => west⟩, fun b => b.mustSplit ?_⟩
    intro r _
    obtain ⟨a, m, works⟩ := route r
    exact ⟨a, m, fun t mt same => ⟨works t mt same, timely⟩⟩

end ThreeChoices

section Repair

open Dao.Core.Communication.RepairEvidence

-- Missing information and an absent action are different failures.
#guard match ask damages [false, true] Correct first true with
  | .pick write .. => !write
  | _ => false
#guard (ask damages [false, true] Correct first false).obstruction?.isSome
#guard (ask damages [false] Correct (fun d => (first d, second d)) (false, false)).obstruction?.isSome

example : ∃ f : Bool × Option Bool → Bool,
    Selective fun d => f (onDemand first second Bool.not d) :=
  (askSecondIff Bool.not id).mpr ⟨fun e => Bool.noConfusion e, rfl⟩

end Repair

section Tickets

-- The desk sees the requested ticket, the messenger only the one found.
-- They have to answer just one yes/no question: are the numbers equal?
-- Whenever a ticket is requested, an exact match must remain possible.
universe u v
variable {Ticket : Type u} {Message : Type v} [DecidableEq Ticket]

abbrev matchesTicket (s : Ticket × Ticket) (answer : Bool) :=
  decide (s.1 = s.2) = answer

theorem ticketsIff (rows : List (Ticket × Ticket))
    (possible : ∀ s ∈ rows, (s.1, s.1) ∈ rows) (send : Ticket → Message) :
    SplitsAll rows [false, true] matchesTicket (fun s => (s.1, send s.2)) ↔
      ∀ s ∈ rows, send s.1 = send s.2 → s.1 = s.2 := by
  refine (yesNoIff rows (fun s => decide (s.1 = s.2)) _).trans ?_
  constructor
  · intro determines s ms eq
    have same := determines _ (possible s ms) s ms (Prod.ext rfl eq)
    exact of_decide_eq_true (same.symm.trans (decide_eq_true rfl))
  · intro separates s ms t mt same
    have left := congrArg Prod.fst same
    have right := congrArg Prod.snd same
    if h : s.1 = s.2 then
      have e := separates t mt ((congrArg send (left.symm.trans h)).trans right)
      exact (decide_eq_true h).trans (decide_eq_true e).symm
    else
      have ne : t.1 ≠ t.2 := fun e =>
        h (separates s ms ((congrArg send (left.trans e)).trans right.symm))
      exact (decide_eq_false h).trans (decide_eq_false ne).symm

-- Use the constructive list decision only in this section.
attribute [local instance high] decideMember

-- Three alternatives cannot all be named by a single yes/no message.
def tickets : List (Nat × Nat) := [(0, 0), (1, 1), (0, 1), (0, 2), (1, 2)]
theorem twoMessagesFail (send : Nat → Bool) :
    ¬ SplitsAll tickets [false, true] matchesTicket (fun s => (s.1, send s.2)) := by
  intro split
  have possible : ∀ s ∈ tickets, (s.1, s.1) ∈ tickets := by decide
  have separate := (ticketsIff tickets possible send).mp split
  have ab : send 0 ≠ send 1 := fun eq =>
    Nat.noConfusion (separate (0, 1) (.tail _ (.tail _ (.head _))) eq)
  have ac : send 0 ≠ send 2 := fun eq =>
    Nat.noConfusion (separate (0, 2) (.tail _ (.tail _ (.tail _ (.head _)))) eq)
  have bc : send 1 ≠ send 2 := fun eq =>
    (by decide : (1 : Nat) ≠ 2) (separate (1, 2) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) eq)
  generalize send 0 = a, send 1 = b, send 2 = c at *
  cases a <;> cases b <;> cases c <;> first | exact ab rfl | exact ac rfl | exact bc rfl

-- Now switch sides. The desk will compare its own number with the message.
-- The warehouse sees only the number found and must choose among three messages.
abbrev reportWorks (s : Nat × Nat) (m : Nat) := matchesTicket s (decide (s.1 = m))

theorem threeMessagesSuffice :
    ∃ send : Nat → Option Nat,
      (∀ z, ¬ Occupied tickets Prod.snd z → send z = none) ∧
      ∀ s ∈ tickets, ∃ m ∈ [0, 1, 2], send s.2 = some m ∧ reportWorks s m := by
  apply (oneReplyIff tickets [0, 1, 2] Prod.snd Prod.fst
    (fun s _ => matchesTicket s) (fun m x => decide (x = m))).mpr
  have listed : ∀ s ∈ tickets, s.2 ∈ [0, 1, 2] := by decide
  intro b
  apply b.mustSplit
  rintro _ ⟨s, ms, rfl⟩
  exact ⟨s.2, listed s ms, fun t _ e => congrArg (fun n => decide (t.1 = n)) e⟩

#guard match solve tickets [0, 1, 2] reportWorks Prod.snd with
  | .rule .. => true
  | _ => false

-- The library sweep skips test clients. Both proofs would still compile
-- if default list membership silently reintroduced its standard axioms.
run_cmd do
  for decl in [``twoMessagesFail, ``threeMessagesSuffice] do
    let deps ← Lean.collectAxioms decl
    unless deps.isEmpty do
      throwError "Unexpected client axioms in {decl}: {deps}"

end Tickets

section OldVote
open Dao.Alignment.Governance.VoteHandoff TwoSeats

-- One old vote, then A sends a vote. The human signature is fixed to true.
-- B can send a vote or stay silent. Neither action withdraws an old vote.
def histories : List (List Ballot) := [[a], [b]]
def countBefore (h : List Ballot) := tally (replay session h)
def bCounted (h : List Ballot) := voted (replay session h) b.seat
def reauthorized (h : List Ballot) (send : Bool) :=
  (reauthorize (replay session (h ++ if send then [a, b] else [a])) true).isSome

-- Can the counter predict success if B stays silent?
abbrev predict (h : List Ballot) (answer : Bool) := reauthorized h false = answer
#guard match diagnose histories [false, true] predict countBefore with
  | .needsSignal .. => true
  | _ => false
#guard match diagnose histories [false, true] predict bCounted with
  | .rule f _ => f false == some false && f true == some true
  | _ => false

-- No encoding of the old count can settle this, even with an unlimited alphabet.
theorem countAloneFails {M : Type _} (send : Nat → M) :
    ¬ SplitsAll histories [false, true] predict
      (fun h => (countBefore h, send (countBefore h))) := by
  intro supplemented
  have alone : SplitsAll histories [false, true] predict countBefore :=
    (redundantIff (fun _ _ _ _ e => congrArg send e)).mp supplemented
  have same := (yesNoIff histories (fun h => reauthorized h false) countBefore).mp alone
  exact Bool.noConfusion (same [a] (.head _) [b] (.tail _ (.head _)) rfl)

-- Can B prevent success now? Even revealing the complete history is insufficient.
abbrev stopReauthorization (h : List Ballot) (send : Bool) := reauthorized h send = false
theorem noWithdrawal {R : Type _} (read : List Ballot → R) :
    ¬ SplitsAll histories [false, true] stopReauthorization read := by
  apply noRepair (s := [b]) (.tail _ (.head _)) _ read
  intro send _ h
  cases send <;> exact Bool.noConfusion (show true = false from h)

#guard match diagnose histories [false, true] stopReauthorization bCounted with
  | .noAction h .. => bCounted h
  | _ => false

end OldVote

end Dao.Test.ResponseClient
