import Dao.Alignment.Theory.LastChance
import Dao.Alignment.Theory.ReviewDepth
import Dao.Core.Communication.CrossModelResourceControl
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.FiniteResponse

set_option genInjectivity false
set_option autoImplicit false

/-!
# When can further inquiry fail at every deadline?

Use the questioner's information states, including permissions, remaining
resources and any history needed for the next choice. G must say when the
available evidence settles the question. Every admissible reply, including
a timeout, belongs in the transition relation.

A trap rules out even a well-founded plan whose duration depends on replies.
Missing every uniform deadline is weaker when one question admits infinitely
many replies. A trap may include dead ends. It neither asserts an infinite
run nor rules out a favorable reply.
-/

namespace Dao.Alignment.InquiryBoundary

open Dao.Core.Kernel.Unfolding Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Arithmetic Dao.Core.Kernel.FiniteResponse
open Dao.Alignment.LastChance Dao.Alignment.ReviewDepth

universe u v
variable {S : Type u} {A : Type v} {P : Process S A} {G : S → Prop} {s : S}

/-- Inductive reachability. A move is justified once every reply has its own
justification. This logical condition does not extract an executable policy. -/
def Reaches (P : Process S A) (G : S → Prop) : S → Prop :=
  Lfp (fun K x => G x ∨ can P K x)

def resist (P : Process S A) (G K : S → Prop) (x : S) : Prop :=
  ¬ G x ∧ ∀ a, Enabled P x a → ∃ t, P.step x a t ∧ K t

/-- Some region containing the initial state excludes the goal and admits
a reply staying inside for each enabled action. The reply can depend on it. -/
def Trapped (P : Process S A) (G : S → Prop) : S → Prop := Gfp (resist P G)

private theorem reachesStep (h : G s ∨ can P (Reaches P G) s) : Reaches P G s :=
  lfpPrefixed (F := fun K x => G x ∨ can P K x)
    (fun _ _ sub _ => Or.imp id (canMono sub)) s h

theorem reachesOfWithin {n : Nat} (ok : within P G n s) : Reaches P G s := by
  induction n generalizing s with
  | zero => exact reachesStep (.inl ok)
  | succ _ ih => exact reachesStep (Or.imp id (canMono (fun _ => ih)) ok)

theorem Trapped.notReaches (trap : Trapped P G s) : ¬ Reaches P G s := by
  obtain ⟨K, closed, start⟩ := trap
  intro ok
  refine ok (fun t => ¬ K t) ?_ start
  rintro x (g | ⟨a, on, all⟩) hx
  · exact (closed x hx).1 g
  obtain ⟨t, st, ht⟩ := (closed x hx).2 a on
  exact all t st ht

/-- `Reaches` and the strategy trees of `CrossModelResourceControl` ask the same thing. So
`preOutcomeControlTransportTransfersStrategyReach` applies to `Reaches` too, under its own premises:
the two starting states are related, the second lies in a domain that steps do not leave, each enabled
action of the first process is matched by one action of the second chosen before the outcome is known,
and related states carry the goal over. -/
theorem strategyReachIff :
    Dao.Core.Communication.CrossModelResourceControl.StrategyReach P G s ↔ Reaches P G s :=
  ⟨fun h => by
    induction h with
    | done g => exact reachesStep (.inl g)
    | step a on _ ih => exact reachesStep (.inr ⟨a, on, ih⟩),
   fun h => h (Dao.Core.Communication.CrossModelResourceControl.StrategyReach P G)
    fun _ now => now.elim .done fun ⟨a, on, all⟩ => .step a on all⟩

theorem Trapped.noDeadline (trap : Trapped P G s) (n : Nat) : ¬ within P G n s :=
  fun ok => trap.notReaches (reachesOfWithin ok)

/-- If each enabled action has just one outcome, the same reply witnesses
every deadline. No decision procedure or finite state space is required. -/
theorem deterministicIff (unique : ∀ x a y z, P.step x a y → P.step x a z → y = z) (s : S) :
    Trapped P G s ↔ ∀ n, ¬ within P G n s := by
  refine ⟨Trapped.noDeadline, fun miss => ⟨fun t => ∀ n, ¬ within P G n t, ?_, miss⟩⟩
  intro x no
  refine ⟨no 0, ?_⟩
  rintro a ⟨t, st⟩
  exact ⟨t, st, fun n ok =>
    no (n + 1) (.inr ⟨a, ⟨t, st⟩, fun y sy => unique x a t y st sy ▸ ok⟩)⟩

/-- Only the replies to a single enabled action must be enumerable.
There is no bound on the number of actions or on the size of the lists. -/
def FiniteOutcomes (P : Process S A) : Prop :=
  ∀ x a, Enabled P x a → ∃ ts : List S, ∀ t, P.step x a t ↔ t ∈ ts

private theorem commonTime (ts : List S) (ok : ∀ t, t ∈ ts → ∃ n, within P G n t) :
    ∃ n, ∀ t, t ∈ ts → within P G n t := by
  induction ts with
  | nil => exact ⟨0, fun _ m => nomatch m⟩
  | cons x xs ih =>
    obtain ⟨k, first⟩ := ok x (.head _)
    obtain ⟨n, rest⟩ := ih (fun t m => ok t (.tail x m))
    refine ⟨natMax k n, fun t m => ?_⟩
    cases m with
    | head => exact moreTime (leNatMaxLeft k n) first
    | tail _ h => exact moreTime (leNatMaxRight k n) (rest t h)

/-- Taking the maximum only over replies to the chosen action suffices.
Neither decidability nor a finite state space is needed. -/
theorem reachesIff (finite : FiniteOutcomes P) (s : S) :
    Reaches P G s ↔ ∃ n, within P G n s := by
  refine ⟨fun h => h (fun t => ∃ n, within P G n t) ?_, fun ⟨_, ok⟩ => reachesOfWithin ok⟩
  rintro x (g | ⟨a, on, all⟩)
  · exact ⟨0, g⟩
  obtain ⟨ts, listed⟩ := finite x a on
  obtain ⟨n, bound⟩ := commonTime ts (fun t m => all t ((listed t).mpr m))
  exact ⟨n + 1, .inr ⟨a, on, fun t st => bound t ((listed t).mp st)⟩⟩

/-- If an enabled action cannot guarantee the target, an enumerated reply
can exhibit the failure whenever target membership is decidable. -/
theorem badReply (finite : FiniteOutcomes P) {K : S → Prop}
    (test : ∀ t, Decidable (K t)) {a : A} (on : Enabled P s a) (miss : ¬ can P K s) :
    ∃ t, P.step s a t ∧ ¬ K t := by
  obtain ⟨ts, listed⟩ := finite s a on
  letI : ∀ t, Decidable (K t) := test
  match findOrRefute (fun t => ¬ K t) ts with
  | .inl hit => exact ⟨hit.val, (listed _).mpr hit.property.1, hit.property.2⟩
  | .inr no =>
    refine (miss ⟨a, on, fun t st => ?_⟩).elim
    cases test t with
    | isTrue yes => exact yes
    | isFalse bad => exact (no.down t ((listed t).mp st) bad).elim

/-- On an infinite space this version asks for a decision about eventual
success. Deciding each deadline separately does not supply this test. -/
theorem trappedIffOfDecidable (finite : FiniteOutcomes P)
    (test : ∀ t, Decidable (Reaches P G t)) (s : S) :
    Trapped P G s ↔ ∀ n, ¬ within P G n s := by
  refine ⟨Trapped.noDeadline, fun miss => ⟨fun t => ¬ Reaches P G t, ?_, ?_⟩⟩
  · intro x no
    exact ⟨fun g => no (reachesStep (.inl g)),
      fun _ on => badReply finite test on (fun h => no (reachesStep (.inr h)))⟩
  intro ok
  obtain ⟨n, byN⟩ := (reachesIff finite s).mp ok
  exact miss n byN

private theorem resistMono : MonotoneOp (resist P G) := by
  intro _ _ sub x h
  refine ⟨h.1, fun a on => ?_⟩
  obtain ⟨t, st, ht⟩ := h.2 a on
  exact ⟨t, st, sub t ht⟩

/-- One round removes the settled states. Each further round removes the
states where a single move guarantees entry into the removed part. -/
theorem roundsIff (finite : FiniteOutcomes P) (test : ∀ n t, Decidable (within P G n t))
    (n : Nat) (s : S) : rounds (resist P G) (n + 1) s ↔ ¬ within P G n s := by
  induction n generalizing s with
  | zero =>
    refine ⟨fun h => h.1, fun no => ⟨no, ?_⟩⟩
    rintro a ⟨t, st⟩
    exact ⟨t, st, True.intro⟩
  | succ n ih =>
    constructor
    · rintro h (g | ⟨a, on, all⟩)
      · exact h.1 g
      obtain ⟨t, st, ht⟩ := h.2 a on
      exact (ih t).mp ht (all t st)
    intro miss
    refine ⟨fun g => miss (.inl g), fun a on => ?_⟩
    obtain ⟨t, st, ht⟩ := badReply finite (test n) on (fun c => miss (.inr c))
    exact ⟨t, st, (ih t).mpr ht⟩

/-- On a covered finite space only the individual deadline tests are needed.
After N rounds the surviving region already sustains itself. The first round
tests the initial reading, so N − 1 actions suffice. -/
theorem finiteBoundary (finite : FiniteOutcomes P) (states : List S) (cover : ∀ x, x ∈ states)
    (test : ∀ n t, Decidable (within P G n t)) (s : S) :
    Trapped P G s ↔ ¬ within P G (states.length - 1) s := by
  have check : ∀ n t, Decidable (rounds (resist P G) n t) := by
    intro n t
    cases n with
    | zero => exact .isTrue True.intro
    | succ n =>
      cases test n t with
      | isTrue ok => exact .isFalse fun h => (roundsIff finite test n t).mp h ok
      | isFalse no => exact .isTrue ((roundsIff finite test n t).mpr no)
  refine (gfpIffRounds resistMono states cover check s).trans ?_
  cases states with
  | nil => exact nomatch cover s
  | cons _ xs => exact roundsIff finite test xs.length s

theorem finiteIff (finite : FiniteOutcomes P) (states : List S) (cover : ∀ x, x ∈ states)
    (test : ∀ n t, Decidable (within P G n t)) (s : S) :
    Trapped P G s ↔ ∀ n, ¬ within P G n s :=
  ⟨Trapped.noDeadline, fun miss => (finiteBoundary finite states cover test s).mpr (miss _)⟩

/-- The first reply names any finite delay. Every subsequent tick counts
down. There is no uniform deadline, yet no trap can contain the start. -/
theorem unboundedDelay :
    ∃ P : Process (Option Nat) Unit, Reaches P (· = some 0) none ∧
      (∀ n, ¬ within P (· = some 0) n none) ∧ ¬ Trapped P (· = some 0) none := by
  let P : Process (Option Nat) Unit := ⟨fun x _ t => match x with
    | none => ∃ n, t = some n
    | some 0 => False
    | some (k + 1) => t = some k⟩
  have done (k : Nat) : Reaches P (· = some 0) (some k) := by
    induction k with
    | zero => exact reachesStep (.inl rfl)
    | succ k ih =>
      exact reachesStep (.inr ⟨(), ⟨some k, rfl⟩, fun t e => (show t = some k from e) ▸ ih⟩)
  have start : Reaches P (· = some 0) none := by
    refine reachesStep (.inr ⟨(), ⟨some 0, 0, rfl⟩, ?_⟩)
    rintro _ ⟨k, rfl⟩
    exact done k
  have late (k : Nat) : ¬ within P (· = some 0) k (some (k + 1)) := by
    induction k with
    | zero => exact fun h => nomatch h
    | succ k ih =>
      rintro (bad | ⟨_, _, all⟩)
      · cases bad
      exact ih (all _ rfl)
  refine ⟨P, start, ?_, fun trap => trap.notReaches start⟩
  intro n
  cases n with
  | zero => exact fun h => nomatch h
  | succ k =>
    rintro (bad | ⟨_, _, all⟩)
    · cases bad
    exact late k (all _ ⟨k + 1, rfl⟩)

/-! ## The finite observations do not determine whether revision suffices

Suppose the admitted streams eventually settle, at an unknown time and
to either reading. Every prefix still admits either verdict about eventual
silence. Even the set of prefix/verdict pairs is the same as for arbitrary
streams. Yet one revisable rule now succeeds. -/

open Dao.Core.Kernel.FiniteLog

def Settles (x : Nat → Bool) : Prop := ∃ k, SettledBy k x

private theorem quietOnTail {x : Nat → Bool} {k : Nat} {b : Bool}
    (tail : ∀ t, k ≤ t → x t = b) : EventuallyQuiet x ↔ b = false := by
  constructor
  · rintro ⟨n, silent⟩
    exact (tail (k + n) (Nat.le_add_right _ _)).symm.trans
      (silent (k + n) (Nat.le_add_left _ _))
  · exact fun e => ⟨k, fun t le => (tail t le).trans e⟩

theorem bothTails (x : Nat → Bool) (t : Nat) (b : Bool) :
    ∃ y, Settles y ∧ streamPrefix t y = streamPrefix t x ∧
      (EventuallyQuiet y ↔ b = false) := by
  let y := fun n => if n ≤ t then x n else b
  have tail : ∀ n, t + 1 ≤ n → y n = b := fun _ le => iteNeg' (Nat.not_le_of_lt le)
  exact ⟨y, ⟨t + 1, fun n le => (tail n le).trans (tail _ (Nat.le_refl _)).symm⟩,
    streamPrefixEqOfAgree (fun _ le => itePos' le), quietOnTail tail⟩

def guessQuiet : List Bool → Bool
  | [] => true
  | [b] => !b
  | _ :: b :: rest => guessQuiet (b :: rest)

private theorem guessLast (x : Nat → Bool) :
    ∀ s n, guessQuiet ((steps s (n + 1)).map x) = !(x (s + n))
  | _, 0 => rfl
  | s, n + 1 => (guessLast x (s + 1) n).trans
      (congrArg (fun i => !(x i)) (Nat.add_right_comm s 1 n))

theorem settlesSuffices (x : Nat → Bool) (h : Settles x) :
    EventuallyCorrect guessQuiet EventuallyQuiet x := by
  obtain ⟨k, tail⟩ := h
  refine ⟨k, fun t le => ?_⟩
  unfold streamPrefix
  rw [guessLast, Nat.zero_add, tail t le]
  exact notTrueIff.trans (quietOnTail tail).symm

end Dao.Alignment.InquiryBoundary
