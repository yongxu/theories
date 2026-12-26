import Dao.Alignment.Theory.InquiryBoundary
import Dao.Alignment.Theory.Revision

set_option genInjectivity false
set_option autoImplicit false

/-!
# Can one answer without losing the next opportunity to learn?

**Main theorem.** `finiteIff`: Over the finite state list, renewability across rounds holds if and only if the bounded operator survives for `states.length` steps.

Use the inquirer's information states, with all assumptions, history and
resources needed for future choices. Asking can change them. A submission
must be correct on the whole current information state. Its outcomes include
all possible next tasks and what their recipients can actually observe.

A single round must end in a submission, with no preset deadline. Induction
inside a round rules out answering by waiting forever. Coinduction across
rounds allows indefinitely many new tasks. The dual failure certificate
lets an adverse outcome keep each inquiry inside a region and makes every
correct submission drop a level. No notion of likelihood or intent is used.
-/

namespace Dao.Alignment.InquiryRenewal

open Dao.Core.Kernel.Unfolding Dao.Core.Kernel.Fixpoint
open Dao.Alignment.LastChance Dao.Alignment.ReviewDepth
open Dao.Alignment.InquiryBoundary

universe u v w
variable {S : Type u} {A : Type v} {B : Type w}

/-- Restrict submissions by the answer, without dropping any possible
consequence of a correct answer. Coverage and correctness must be justified
in the application, including failures of delivery. -/
def certified (handoff : Process S B) (correct : S → B → Prop) : Process S B :=
  ⟨fun s b t => correct s b ∧ handoff.step s b t⟩

theorem certifiedIff {handoff : Process S B} {correct : S → B → Prop} {K : S → Prop} {s : S} :
    can (certified handoff correct) K s ↔
      ∃ b, correct s b ∧ Enabled handoff s b ∧ ∀ t, handoff.step s b t → K t := by
  constructor
  · rintro ⟨b, ⟨t, ok, st⟩, all⟩
    exact ⟨b, ok, ⟨t, st⟩, fun y hy => all y ⟨ok, hy⟩⟩
  · rintro ⟨b, ok, ⟨t, st⟩, all⟩
    exact ⟨b, ⟨t, ok, st⟩, fun y hy => all y hy.2⟩

/- Here and below submit contains just the certified actions. -/
variable (ask : Process S A) (submit : Process S B)

def once (K : S → Prop) : S → Prop := Reaches ask (can submit K)

theorem onceMono : MonotoneOp (once ask submit) := by
  intro K L sub s ok X close
  exact ok X fun y h => close y (Or.imp (canMono sub) id h)

def renewable : S → Prop := Gfp (once ask submit)

theorem renewableIff (s : S) :
    renewable ask submit s ↔ Reaches ask (can submit (renewable ask submit)) s :=
  gfpFixed (onceMono ask submit) s

/-- A level counts submissions, not the number of queries before them.
At level one any correct, enabled submission would defeat the witness.
When nothing is enabled the witness need not give an infinite path. -/
def loses : Nat → S → Prop
  | 0 => fun _ => False
  | n + 1 => Gfp fun R s =>
      (∀ a, Enabled ask s a → ∃ t, ask.step s a t ∧ R t) ∧
      (∀ b, Enabled submit s b → ∃ t, submit.step s b t ∧ loses n t)

/-- Sound for arbitrary state spaces, even when some answers have infinitely
many possible consequences. A lucky sequence can still succeed. -/
theorem loses.noRounds (n : Nat) (s : S) :
    loses ask submit n s → ¬ rounds (once ask submit) n s := by
  induction n generalizing s with
  | zero => exact fun h => False.elim h
  | succ n ih =>
    rintro ⟨K, post, here⟩
    have trap : Trapped ask (can submit (rounds (once ask submit) n)) s := by
      refine ⟨K, fun x hx => ⟨?_, (post x hx).1⟩, here⟩
      rintro ⟨b, on, all⟩
      obtain ⟨y, st, lost⟩ := (post x hx).2 b on
      exact ih y lost (all y st)
    exact trap.notReaches

theorem loses.notRenewable (n : Nat) (s : S) (h : loses ask submit n s) :
    ¬ renewable ask submit s :=
  fun ok => loses.noRounds ask submit n s h (gfpRounds (onceMono ask submit) n s ok)

/-- The submission itself is additional to the query allowance. -/
def timely (cap : Nat) (K : S → Prop) : S → Prop :=
  within ask (can submit K) cap

theorem timelyMono (cap : Nat) : MonotoneOp (timely ask submit cap) :=
  fun _ _ h => withinMono (fun _ => canMono h) cap

/-- A timed round is precisely a review with one kind of request. The
identity of the actual new task is already in the information state. -/
def asRevision (cap : Nat) : Revision.Rule S A B Unit where
  probe _ := ask
  enact _ := submit
  allowance _ _ := cap
  honors _ _ _ := True

theorem timelyIffReview (cap : Nat) (K : S → Prop) (s : S) :
    timely ask submit cap K s ↔ Revision.review (asRevision ask submit cap) K s :=
  ⟨fun h _ => withinMono (P := ask) (fun _ => canMono (P := submit)
       (fun _ k => And.intro True.intro k)) cap s h,
   fun h => withinMono (P := ask) (fun _ => canMono (P := submit)
       (fun _ k => k.2)) cap s (h ())⟩

section Finite
variable {ask : Process S A} {submit : Process S B}
  (questions : FiniteOutcomes ask) (answers : FiniteOutcomes submit)
  (states : List S) (cover : ∀ x, x ∈ states)
  (test : ∀ n m x, Decidable (timely ask submit m
    (rounds (timely ask submit (states.length - 1)) n) x))

local notation "bounded" => timely ask submit (states.length - 1)

private def testRound : ∀ n x, Decidable (rounds bounded n x)
  | 0, _ => .isTrue True.intro
  | n + 1, x => test n (states.length - 1) x

include questions answers cover test

/-- Failure of the bounded search produces a witness against *all*
well-founded inquiries, including ones with no preset duration. -/
theorem losesOfMiss (n : Nat) (s : S) :
    ¬ rounds bounded n s → loses ask submit n s := by
  induction n generalizing s with
  | zero => exact fun no => (no True.intro).elim
  | succ n ih =>
    intro miss
    obtain ⟨K, post, here⟩ :=
      (finiteBoundary questions states cover (test n) s).mpr miss
    refine ⟨K, fun x hx => ⟨(post x hx).2, ?_⟩, here⟩
    intro b on
    obtain ⟨y, st, no⟩ := badReply answers (testRound states test n) on (post x hx).1
    exact ⟨y, st, ih y no⟩

theorem roundsIffBounded (n : Nat) (s : S) :
    rounds (once ask submit) n s ↔ rounds bounded n s := by
  constructor
  · intro ok
    cases testRound states test n s with
    | isTrue yes => exact yes
    | isFalse no =>
      have lost := losesOfMiss questions answers states cover test n s no
      exact (loses.noRounds ask submit n s lost ok).elim
  · induction n generalizing s with
    | zero => exact id
    | succ n ih =>
      exact fun ok => reachesOfWithin (timelyMono ask submit _ _ _ ih s ok)

/-- Exact at each horizon, including lost opportunities before the first
answer. A certificate at n+1 and a guarantee at n locate the first horizon
without a guarantee. They do not predict the time of any actual failure. -/
theorem losesIff (n : Nat) (s : S) :
    loses ask submit n s ↔ ¬ rounds (once ask submit) n s :=
  ⟨loses.noRounds ask submit n s, fun miss =>
    losesOfMiss questions answers states cover test n s fun ok =>
      miss ((roundsIffBounded questions answers states cover test n s).mpr ok)⟩

/-- N information states suffice for N rounds of backward testing. Each
round allows at most N-1 queries before one mandatory submission. -/
theorem finiteIff (s : S) :
    renewable ask submit s ↔ rounds bounded states.length s := by
  refine ⟨fun h => (roundsIffBounded questions answers states cover test _ s).mp
    (gfpRounds (onceMono ask submit) _ s h), ?_⟩
  intro ok
  have keep := (gfpIffRounds (timelyMono ask submit _) states cover s).mpr ok
  exact gfpMono (F := bounded) (G := once ask submit) (fun _ _ => reachesOfWithin) s keep

theorem notRenewableIff (s : S) :
    ¬ renewable ask submit s ↔ loses ask submit states.length s :=
  ⟨fun miss => losesOfMiss questions answers states cover test _ s fun ok =>
     miss ((finiteIff questions answers states cover test s).mpr ok),
   loses.notRenewable ask submit _ s⟩

end Finite
end Dao.Alignment.InquiryRenewal
