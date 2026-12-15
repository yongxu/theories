import RepairExecution
import CausalMessages

/-!
# RequiredMoves: Minimal Local Permissions for Eventual Repair

This module connects local message-passing permissions (`Local`) with eventual
repair (`Wins` / `Test`) into semantic if-and-only-if characterizations:

- Any local rule that reaches a completion family `W` from `x` must permit every
  event needed to reach `W` from `x` together with its entire `L.view`-equivalence
  class, except that an exogenously `free` event does not force non-`free` events
  sharing its view.
- `Forced L x free W` is the pointwise least local permission supporting `W` from `x`,
  yielding `local_wins_iff`.
- For an unknown starting state in a set `X : S → Prop`, one fixed local rule must
  work uniformly across all `x` in `X`. Pooling `Forced L x free (W x)` across `X`
  yields `local_wins_from_iff` without intersecting rules or re-selecting after
  observing the hidden start.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

section

variable {S E : Type u} {D : System S}

/-- Monotonicity of `Test` under shrinking the tested reachable region. -/
theorem Test.shrink {Z Z' safe goal W : S → Prop}
    (t : Test D Z safe goal W) (sub : ∀ z, Z' z → Z z) :
    Test D Z' safe goal W where
  keep y hy := t.keep y (sub y hy)
  stable y hy habove := t.stable y (sub y hy) habove
  extend y hy hnabove := t.extend y (sub y hy) hnabove
  ends := fun ⟨f, hf⟩ =>
    t.ends ⟨f, fun n => ⟨⟨sub (f n) (hf n).1.1, (hf n).1.2⟩, (hf n).2⟩⟩

/-- Monotonicity of `Supported` in the permitted event set. -/
theorem Supported.mono {H : Presentation D E} {x : S} {b b' : E → Prop}
    (hle : ∀ e, b e → b' e) {y : S} (hy : Supported H x b y) : Supported H x b' y :=
  ⟨hy.1, fun e hye hnxe => hle e (hy.2 e hye hnxe)⟩

/-- Event `e` is not yet seen at `x` and is required to reach some completion state in `W`. -/
def Needed (H : Presentation D E) (x : S) (W : S → Prop) (e : E) : Prop :=
  (∃ w, W w ∧ H.seen w e) ∧ ¬ H.seen x e

section

variable {H : Presentation D E}

/-- Pointwise minimal local permission supporting `W` from `x`: `free` events plus
every event sharing `L.view` with a non-`free` event needed to reach `W` from `x`. -/
def Forced (L : Channel H) (x : S) (free : E → Prop) (W : S → Prop) (e : E) : Prop :=
  free e ∨ ∃ d, Needed H x W d ∧ ¬ free d ∧ L.view d = L.view e

/-- Any local permission supporting `W` from `x` must contain `Forced L x free W`. -/
theorem forced_le {L : Channel H} {x : S} {free b : E → Prop} {W : S → Prop}
    (loc : L.can free b) (ends : ∀ w, W w → Supported H x b w) :
    ∀ e, Forced L x free W e → b e := by
  rcases L.exact_iff.mp loc with ⟨read, hread⟩
  intro e he
  rcases he with hfree | ⟨d, ⟨⟨w, hWw, hwd⟩, hnxd⟩, hnfree, hview⟩
  · exact (hread e).mpr (Or.inl hfree)
  · have hbd : b d := (ends w hWw).2 d hwd hnxd
    have hreadd : read (L.view d) := ((hread d).mp hbd).resolve_left hnfree
    exact (hread e).mpr (Or.inr (hview ▸ hreadd))

/-- `Forced L x free W` is itself locally realizable over `L`. -/
theorem forced_local (L : Channel H) (x : S) (free : E → Prop) (W : S → Prop) :
    L.can free (Forced L x free W) :=
  L.exact_iff.mpr ⟨fun t => ∃ d, Needed H x W d ∧ ¬ free d ∧ L.view d = t, fun _ => Iff.rfl⟩

/-- Every completion state in `W` reachable from `x` in `D` is supported by `Forced L x free W`. -/
theorem supported_forced (L : Channel H) (x : S) (free : E → Prop) (W : S → Prop)
    (raw : ∀ w, W w → D.Reach x w) :
    ∀ w, W w → Supported H x (Forced L x free W) w := by
  intro w hWw
  refine ⟨raw w hWw, fun e hwe hnxe => ?_⟩
  by_cases hfree : free e
  · exact Or.inl hfree
  · exact Or.inr ⟨e, ⟨⟨w, hWw, hwe⟩, hnxe⟩, hfree, rfl⟩

/-- Semantic characterization of local eventual repair from a known start state `x`. -/
theorem local_wins_iff (L : Channel H) (x : S) (free : E → Prop) (safe goal : S → Prop) :
    (∃ b, L.can free b ∧ Wins H x safe goal b) ↔
    ∃ W, (∀ w, W w → D.Reach x w) ∧ Test D (Supported H x (Forced L x free W)) safe goal W := by
  constructor
  · rintro ⟨b, hloc, hwin⟩
    rcases test_of_wins hwin with ⟨W, hinc, htest⟩
    exact ⟨W, fun w hWw => (hinc w hWw).1,
      htest.shrink (fun _ hy => Supported.mono (forced_le hloc hinc) hy)⟩
  · rintro ⟨W, hraw, htest⟩
    exact ⟨Forced L x free W, forced_local L x free W,
      wins_of_test (supported_forced L x free W hraw) htest⟩

/-- Pooled minimal local permission across an unknown set of possible starting states `X`,
allowing a distinct completion family `W x` for each `x` in `X`. -/
def pooled (L : Channel H) (X : S → Prop) (free : E → Prop) (W : S → S → Prop) (e : E) : Prop :=
  free e ∨ ∃ x, X x ∧ Forced L x free (W x) e

/-- Any local permission supporting `W x` from every `x` in `X` must contain `pooled`. -/
theorem pooled_le {L : Channel H} {X : S → Prop} {free b : E → Prop} {W : S → S → Prop}
    (loc : L.can free b) (ends : ∀ x, X x → ∀ w, W x w → Supported H x b w) :
    ∀ e, pooled L X free W e → b e := by
  intro e he
  rcases he with hfree | ⟨x, hXx, hforced⟩
  · rcases L.exact_iff.mp loc with ⟨_, hread⟩
    exact (hread e).mpr (Or.inl hfree)
  · exact forced_le loc (ends x hXx) e hforced

/-- `pooled L X free W` is locally realizable over `L` as a single uniform rule. -/
theorem pooled_local (L : Channel H) (X : S → Prop) (free : E → Prop) (W : S → S → Prop) :
    L.can free (pooled L X free W) := by
  refine L.exact_iff.mpr
    ⟨fun t => ∃ x, X x ∧ ∃ d, Needed H x (W x) d ∧ ¬ free d ∧ L.view d = t, ?_⟩
  intro e
  constructor
  · rintro (hfree | ⟨x, hXx, hfree' | ⟨d, hd⟩⟩)
    · exact Or.inl hfree
    · exact Or.inl hfree'
    · exact Or.inr ⟨x, hXx, d, hd⟩
  · rintro (hfree | ⟨x, hXx, d, hd⟩)
    · exact Or.inl hfree
    · exact Or.inr ⟨x, hXx, Or.inr ⟨d, hd⟩⟩

/-- For each `x` in `X`, every `w` in `W x` reachable from `x` in `D` is supported by `pooled`. -/
theorem supported_pooled (L : Channel H) (X : S → Prop) (free : E → Prop) (W : S → S → Prop)
    {x : S} (hXx : X x) (raw : ∀ w, W x w → D.Reach x w) :
    ∀ w, W x w → Supported H x (pooled L X free W) w :=
  fun w hWw => Supported.mono (fun _ he => Or.inr ⟨x, hXx, he⟩)
    (supported_forced L x free (W x) raw w hWw)

/-- Semantic characterization of uniform local eventual repair from an unknown start in `X`. -/
theorem local_wins_from_iff (L : Channel H) (X : S → Prop) (free : E → Prop)
    (safe goal : S → Prop) :
    (∃ b, L.can free b ∧ ∀ x, X x → Wins H x safe goal b) ↔
    ∃ W, ∀ x, X x →
      (∀ w, W x w → D.Reach x w) ∧
      Test D (Supported H x (pooled L X free W)) safe goal (W x) := by
  constructor
  · rintro ⟨b, hloc, hwin⟩
    have hex : ∀ x : S, ∃ Wx : S → Prop,
        X x → (∀ w, Wx w → Supported H x b w) ∧ Test D (Supported H x b) safe goal Wx := by
      intro x
      by_cases hXx : X x
      · rcases test_of_wins (hwin x hXx) with ⟨Wx, hinc, htest⟩
        exact ⟨Wx, fun _ => ⟨hinc, htest⟩⟩
      · exact ⟨fun _ => False, fun h => False.elim (hXx h)⟩
    rcases Classical.axiomOfChoice hex with ⟨W, hW⟩
    have hsub : ∀ e, pooled L X free W e → b e :=
      pooled_le hloc (fun x hXx => (hW x hXx).1)
    refine ⟨W, fun x hXx => ⟨fun w hWw => ((hW x hXx).1 w hWw).1, ?_⟩⟩
    exact (hW x hXx).2.shrink (fun _ hy => Supported.mono hsub hy)
  · rintro ⟨W, hW⟩
    exact ⟨pooled L X free W, pooled_local L X free W, fun x hXx =>
      wins_of_test (supported_pooled L X free W hXx (hW x hXx).1) (hW x hXx).2⟩

end

end

end Intrinsic.Repair
