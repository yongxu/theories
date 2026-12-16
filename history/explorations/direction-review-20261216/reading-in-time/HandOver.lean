import HeardCalls
import ReturnAttempts
import Rebuild

/-!
What did the attempt to remove A itself reveal? A controller that can
follow feedback does not thereby pass it on. Compare several deliveries
of evidence without changing the successful terminal state.
-/
set_option autoImplicit false
namespace JointDecision.Attempts
open Composite Hidden Finset
universe u v w
variable {G : Type u} [Group G] [DecidableEq G] {d : Two G}
  {P : Finset Nat} {O : Type v} {Y : Type w}

/-- The same subsequent action with the same time and starting history
cannot distinguish two successful interventions from their states alone. -/
theorem sameAfter {h : P} {a b : Plan G} {k l : Nat}
    (one : reacts d P k h a) (two : reacts d P l h b)
    {X : Sort*} (later : State G → X) :
    let s := scene d P h
    later (run s (path s k a)) = later (run s (path s l b)) := by
  exact congrArg later (Eq.trans one (Eq.symm two))

/-- A fully live list has the same string of hits everywhere it is live. -/
theorem allHits {s : State G} {L : Script G} (live : Live s L) :
    heard s L.length (fixed L) = List.replicate L.length true := by
  induction L generalizing s with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨x, y⟩ := p
    simp only [Live] at live
    simp [List.replicate_succ, fixed, heard, live.1, ih live.2]

/-- A converse with no time limit. For any two distinct histories, when
the common stock suffices, an all-live script witnesses indistinguishability. -/
theorem forcedEvidence (fr : d.Free) {h j : P} (ne : h ≠ j) :
    (∀ k plan, reacts d P k h plan → reacts d P k j plan →
      heard (scene d P h) k plan ≠ heard (scene d P j) k plan) ↔ spacing P ≠ 1 := by
  constructor
  · intro forced unit
    obtain ⟨L, _, ok⟩ := unified fr unit
    have works (i : P) : reacts d P L.length i (fixed L) := by
      rw [reacts, fixedPath L _ _ le_rfl]
      exact (ok i).2
    exact forced _ _ (works h) (works j) ((allHits (ok h).1).trans (allHits (ok j).1).symm)
  · intro nonunit _ _ a b eq
    exact ne (heardSeparates fr (mt (blocks fr) nonunit) a b eq)

/-- On a successful branch, only the actual answer and actual attempt log
are available to the sender. The receiver can get any function of them. -/
def delivery (d : Two G) (P : Finset Nat) (tell : P → O → Prop)
    (k : O → Nat) (act : O → Plan G) (send : O → List Bool → Y) (h : P) (y : Y) :=
  ∃ o, tell h o ∧ reacts d P (k o) h (act o) ∧
    send o (heard (scene d P h) (k o) (act o)) = y

theorem oneMore (fr : d.Free) (nonunit : spacing P ≠ 1) (tell : P → O → Prop)
    (k : O → Nat) (act : O → Plan G) :
    canReturn d P (delivery d P tell k act Prod.mk) (fun _ => 1) := by
  classical
  rw [returnIff fr (mt (blocks fr) nonunit)]
  intro y
  unfold width
  apply card_le_one.mpr
  intro h mh j mj
  obtain ⟨o, _, left, rfl⟩ := (mem_filter.mp mh).2
  obtain ⟨p, _, right, eq⟩ := (mem_filter.mp mj).2
  obtain ⟨rfl, same⟩ := Prod.mk.inj eq
  exact heardSeparates fr (mt (blocks fr) nonunit) left right same.symm

/-- If the outgoing controller guarantees success on every possible
answer, retaining just that answer does not refine any ambiguity. -/
theorem answerOnly {tell : P → O → Prop} {k : O → Nat} {act : O → Plan G}
    (ok : ∀ h o, tell h o → reacts d P (k o) h (act o)) :
    delivery d P tell k act (fun o _ => o) = tell := by
  funext h o
  apply propext
  constructor
  · rintro ⟨_, t, _, rfl⟩
    exact t
  · exact fun t => ⟨o, t, ok h o t, rfl⟩

theorem justSuccess {tell : P → O → Prop} {k : O → Nat} {act : O → Plan G}
    (total : ∀ h, ∃ o, tell h o) (ok : ∀ h o, tell h o → reacts d P (k o) h (act o)) :
    delivery d P tell k act (fun _ _ => ()) = fun _ _ => True := by
  funext h o
  obtain ⟨y, pos⟩ := total h
  exact propext (iff_true_intro ⟨y, pos, ok h y pos, rfl⟩)

end JointDecision.Attempts
