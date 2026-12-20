import Dao.Alignment.Governance.GovExec
import Dao.Core.Kernel.Observation

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# What must the next vote counter know?

One fixed vote to revoke an active brake. The roster names seats. One seat
has one vote, even if listed twice. A caller supplies authenticated ballots,
a fresh session id and the same governance snapshot throughout collection.
The front end checks the id, seat and voting window. It neither authenticates
the sender nor checks whether two seats belong to one person.

`receive` retains a vote independently of whether `release` can yet commit.
The two execution queries below start from that snapshot. Commit a successful
release at most once and retire the roll. No clock ticks, intervening actions,
crash recovery or session-id allocation are modelled here. In particular,
direct calls to `govStepExec` with an arbitrary count remain possible.
-/

namespace Dao.Alignment.Governance.VoteHandoff

open Dao.Alignment.Governance.GovState Dao.Alignment.Governance.GovExec
open Dao.Alignment.Governance.GovInvariants (containsNatOfMem eqOfBeqTrue)
open Dao.Core.Kernel.Observation

structure Session where
  id : Nat
  roster : List Nat
  runtime : GovRuntimeState

structure Ballot where
  session : Nat
  seat : Nat

/-- Keep the seats in reverse order of first receipt. The type fixes the
roster and runtime, and carries the distinctness needed by `tally`. -/
structure Roll (s : Session) where
  private mk ::
  seats : List Nat
  unique : seats.Nodup
  eligible : ∀ x, x ∈ seats → containsNat x s.roster = true

variable {s : Session}

def start (s : Session) : Roll s := ⟨[], .nil, fun _ h => nomatch h⟩

def tally (r : Roll s) : Nat := r.seats.length

def voted (r : Roll s) (seat : Nat) : Bool := containsNat seat r.seats

def votingOpen (s : Session) : Bool :=
  match s.runtime.brake.status with
  | .active deadline => Nat.blt s.runtime.clock deadline
  | _ => false

abbrev Admits (s : Session) (b : Ballot) : Prop :=
  votingOpen s = true ∧ b.session = s.id ∧ containsNat b.seat s.roster = true

/-- Wrong session, closed window, ineligible seat and repeat votes leave
the entire roll unchanged. -/
def receive (r : Roll s) (b : Ballot) : Roll s :=
  if h : Admits s b ∧ voted r b.seat = false then
    ⟨b.seat :: r.seats,
      .cons (fun x m eq => Bool.noConfusion
        (h.2.symm.trans (containsNatOfMem _ _ (eq.symm ▸ m)))) r.unique,
      by
        intro x hx
        cases hx with
        | head => exact h.1.2.2
        | tail _ m => exact r.eligible _ m⟩
  else r

def replay (s : Session) (history : List Ballot) : Roll s :=
  history.foldl receive (start s)

def release (r : Roll s) : Option GovRuntimeState :=
  govStepExec s.runtime (.revokeVote (tally r))

/-- A failed second step does not imply a failed first step. Inspect
`release` separately to obtain the intermediate state. -/
def reauthorize (r : Roll s) (humanSig : Bool) : Option GovRuntimeState :=
  (release r).bind fun t => govStepExec t (.humanReauthorize humanSig)

theorem tallyReceive (r : Roll s) (b : Ballot) :
    tally (receive r b) =
      if Admits s b ∧ voted r b.seat = false then tally r + 1 else tally r := by
  unfold receive
  split <;> rfl

/-- Receipt sets just the admitted seat's bit. All previous votes survive,
including when the running tally falls short of quorum. -/
theorem votedReceive (r : Roll s) (b : Ballot) (seat : Nat) :
    voted (receive r b) seat = if Admits s b ∧ b.seat = seat then true else voted r seat := by
  by_cases eq : b.seat = seat
  · subst seat
    unfold receive
    split
    · rename_i h
      rw [if_pos ⟨h.1, rfl⟩]
      exact containsNatOfMem _ _ (.head _)
    · rename_i h
      split
      · rename_i admitted
        cases prior : voted r b.seat with
        | false => exact False.elim (h ⟨admitted.1, prior⟩)
        | true => rfl
      · rfl
  · rw [if_neg (fun h => eq h.2)]
    unfold receive
    split
    · exact if_neg (fun v => eq (eqOfBeqTrue v))
    · rfl

/-- Keep the tally and the bit of each seat that will write again. If the
senders are unknown, keeping the tally and all the bits suffices. We only
collect ballots in this interval, then query the two steps at its end. -/
theorem sameAfterMail (r t : Roll s) (mail : List Ballot)
    (count : tally r = tally t)
    (seen : ∀ b, b ∈ mail → voted r b.seat = voted t b.seat) :
    release (mail.foldl receive r) = release (mail.foldl receive t) ∧
    ∀ sig, reauthorize (mail.foldl receive r) sig = reauthorize (mail.foldl receive t) sig := by
  induction mail generalizing r t with
  | nil =>
    have same : release r = release t := by unfold release; rw [count]
    exact ⟨same, fun sig => congrArg
      (fun x : Option GovRuntimeState => x.bind fun u => govStepExec u (.humanReauthorize sig)) same⟩
  | cons b mail ih =>
    apply ih (receive r b) (receive t b)
    · rw [tallyReceive, tallyReceive, count, seen b (.head _)]
    · intro c member
      rw [votedReceive, votedReceive, seen c (.tail _ member)]

/-- For this next ballot, handing over the tally and whether its seat
already voted suffices even for equality of the resulting runtime states. -/
theorem sameAfterBallot (r t : Roll s) (b : Ballot) (humanSig : Bool)
    (count : tally r = tally t) (seen : voted r b.seat = voted t b.seat) :
    reauthorize (receive r b) humanSig = reauthorize (receive t b) humanSig := by
  apply (sameAfterMail r t [b] count ?_).2 humanSig
  intro c member
  cases member with
  | head => exact seen
  | tail _ h => cases h

/-- Exact conditions for the two-step query. This includes quorum zero,
for which GovExec allows an active brake to be released without a vote. -/
theorem reauthorizeIff (r : Roll s) (humanSig : Bool) :
    (reauthorize r humanSig).isSome = true ↔
      (∃ deadline, s.runtime.brake.status = .active deadline ∧ s.runtime.clock < deadline) ∧
      s.runtime.brake.quorum ≤ tally r ∧ humanSig = true ∧
      isCleanState s.runtime = true ∧ s.runtime.openContestations.isEmpty = true := by
  unfold reauthorize release
  constructor
  · intro h
    cases first : govStepExec s.runtime (.revokeVote (tally r)) with
    | none => rw [first] at h; cases h
    | some t =>
      rw [first] at h
      change (govStepExec t (.humanReauthorize humanSig)).isSome = true at h
      cases second : govStepExec t (.humanReauthorize humanSig) with
      | none => rw [second] at h; cases h
      | some u =>
        obtain ⟨d, active, early, enough, rfl⟩ := govStepExecSound _ _ _ first
        obtain ⟨signed, _, clean, clear, _⟩ := govStepExecSound _ _ _ second
        exact ⟨⟨d, active, early⟩, enough, signed, clean, clear⟩
  · rintro ⟨⟨d, active, early⟩, enough, signed, clean, clear⟩
    let t := { s.runtime with
      brake := { s.runtime.brake with status := .released }
      seq := s.runtime.seq + 1 }
    have first := govStepExecComplete s.runtime (.revokeVote (tally r)) t
      ⟨d, active, early, enough, rfl⟩
    rw [first]
    change (govStepExec t (.humanReauthorize humanSig)).isSome = true
    rw [govStepExecComplete t (.humanReauthorize humanSig) _ ⟨signed, rfl, clean, clear, rfl⟩]
    rfl

namespace TwoSeats

def session : Session := ⟨1, [1, 2], {
    worldFront := ⟨.free, [], [], [], []⟩
    pending := []
    depRegistry := []
    usedAttemptIds := []
    consumedReceipts := []
    auditDebts := []
    execNorm := ⟨true, 10⟩
    brake := ⟨.active 4, 4, 0, 2⟩
    openContestations := []
    obligations := []
    clock := 0
    seq := 1
    stageEpoch := 0 }⟩

def a : Ballot := ⟨1, 1⟩
def b : Ballot := ⟨1, 2⟩

def afterB (history : List Ballot) : Bool :=
  (reauthorize (receive (replay session history) b) true).isSome

example : release (replay session [a]) = none := rfl
example : release (replay session [b]) = none := rfl
example : (replay session [a, b]).seats = [2, 1] := rfl
example : (replay session [b, b]).seats = [2] := rfl
example : (replay session [a, ⟨0, 2⟩, ⟨1, 3⟩]).seats = [1] := rfl
example : (replay { session with runtime.clock := 4 } [a, b]).seats = [] := rfl
example : (release (replay session [a, b])).map (·.execNorm.suspendedByBrake) = some true := rfl
example : reauthorize (replay session [a, b]) false = none := rfl
example : afterB [a] = true := rfl
example : afterB [b] = false := rfl
example : afterB [] = false := rfl
example : (release (start { session with runtime.brake.quorum := 0 })).isSome = true := rfl

theorem tallyFails :
    ¬ Response.Shared (fun h => tally (replay session h) = 1)
      (fun h => tally (replay session h)) (fun h x => x = afterB h) := by
  refine Response.conflict (s := [a]) (t := [b]) (by rfl) (by rfl) (by rfl) ?_
  exact fun _ ha hb => Bool.noConfusion (show true = false from ha.symm.trans hb)

/-- This bit alone suffices at exactly one vote, for arbitrarily long
histories including duplicate, ineligible and stale ballots. -/
theorem bitAtOne (h : List Ballot) (one : tally (replay session h) = 1) :
    afterB h = !(voted (replay session h) b.seat) := by
  cases seen : voted (replay session h) b.seat with
  | false =>
    exact congrArg Option.isSome
      (sameAfterBallot (replay session h) (replay session [a]) b true one seen)
  | true =>
    exact congrArg Option.isSome
      (sameAfterBallot (replay session h) (replay session [b]) b true one seen)

theorem bitAloneFails :
    ¬ Response.Shared (fun h => tally (replay session h) ≤ 1)
      (fun h => voted (replay session h) b.seat) (fun h x => x = afterB h) := by
  apply Response.conflict (s := [a]) (t := []) (Nat.le_refl _) (Nat.zero_le _) rfl
  exact fun _ ha hb => Bool.noConfusion (show true = false from ha.symm.trans hb)

end TwoSeats
end Dao.Alignment.Governance.VoteHandoff
