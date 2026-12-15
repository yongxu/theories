import AHistoryOfPromises

/-! Forget the event labels. Which events can be omitted so that
everything else fits? This test uses only reachability and the events
reconstructed from it. Its answer can change when we ask more than
one question on the same material. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff
open Composite Intrinsic Intrinsic.System
universe u
variable {E : Type u} {W : Family E} {i : Issue E}

def enoughToOmit {S : Type u} (D : System S) (e : D.Event) :=
  ∃ x : S, ∀ f : D.Event, f ≠ e → D.Present x f

theorem omitNamed (W : Family E) (i : Issue E) :
    enoughToOmit (order W) ((view W).event i) ↔ W.possible (fun j => j ≠ i) := by
  rw [← unnamed W (fun j => j ≠ i)]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x,fun j ne => h _ (fun eq => ne ((view W).event_injective eq))⟩
  rintro ⟨x,h⟩
  refine ⟨x,fun f ne => ?_⟩
  obtain ⟨j,rfl⟩ := (view W).event_surjective f
  exact h j (fun eq => ne (congrArg _ eq))

theorem canAlwaysKeepTheRecord (W : Family E) :
    enoughToOmit (order W) ((view W).event none) :=
  (omitNamed W none).mpr W.informed

def distinctive (W : Family E) := ∀ x : E, ¬omitOne W (some x)

def uniqueReport (W : Family E) :=
  ∀ f, enoughToOmit (order W) f → f = (view W).event none

theorem recognizable (W : Family E) : uniqueReport W ↔ distinctive W := by
  constructor
  · intro only x h
    have same := only _ ((omitNamed W (some x)).mpr h)
    exact (Option.some_ne_none _) ((view W).event_injective same)
  intro split f yes
  obtain ⟨j,rfl⟩ := (view W).event_surjective f
  cases j with
  | none => rfl
  | some x => exact (split x ((omitNamed W (some x)).mp yes)).elim

end JointDecision.Attempts.Futures.Handoff
