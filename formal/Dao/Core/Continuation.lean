import Dao.Core.CausalCompression

/-!
# Which distinctions survive a change of questions or operations?

Run the same finite sequence of operations from two states, then ask one question.
Agreement in every such test is the largest relation that preserves the current
answers and is closed under synchronous steps. This is `BestSound` on pairs.

`extensionIff` reduces arbitrary interleavings of old and new operations to a
check on each new operation at **every** old-equivalent pair. Both languages
use a common state space, including the states reached by the new operations.

For the passive and admissible surgical steps of a `CausalCompressionSystem`,
`causalEquivIffOutputs` identifies this finite-test semantics with `CausalEquiv`.
-/

namespace Dao.Core.Continuation

open Dao.Core.Observation
open Dao.Core.Persistence

universe u v w x y z

variable {S : Type u} {A : Type v} {C : Type w} {Q : Type x}
  {B : Type y} {D : Type z}

/-- The question at the end of a finite word, read from left to right. -/
def after (step : S → A → S) (ask : C → S → Prop) (k : List A × C) (s : S) : Prop :=
  ask k.2 (k.1.foldl step s)

/-- The empty word is included, so current answers also have to agree. -/
def Same (step : S → A → S) (ask : C → S → Prop) (s t : S) : Prop :=
  ContextEq (after step ask) s t

theorem sameNow {step : S → A → S} {ask : C → S → Prop} {s t : S}
    (h : Same step ask s t) : ContextEq ask s t :=
  fun c => h ([], c)

theorem sameStep {step : S → A → S} {ask : C → S → Prop} {s t : S}
    (h : Same step ask s t) (a : A) : Same step ask (step s a) (step t a) :=
  fun k => h (a :: k.1, k.2)

/-- Both components take one step with the same input. -/
def sync (step : S → A → S) (p r : S × S) : Prop :=
  ∃ a, r = (step p.1 a, step p.2 a)

/-- The finite tests and the greatest invariant of current agreement coincide. -/
theorem sameIffBestSound (step : S → A → S) (ask : C → S → Prop) (s t : S) :
    Same step ask s t ↔
      BestSound (sync step) (fun p => ContextEq ask p.1 p.2) (s, t) := by
  have cert : SoundFor (sync step) (fun p => Same step ask p.1 p.2)
      (fun p => ContextEq ask p.1 p.2) := by
    refine ⟨?_, fun _ h => sameNow h⟩
    rintro p h _ ⟨a, rfl⟩
    exact sameStep h a
  refine ⟨cert.withinBest (s, t), ?_⟩
  have best := bestSoundFor (sync step) (fun p => ContextEq ask p.1 p.2)
  rintro h ⟨word, c⟩
  induction word generalizing s t with
  | nil => exact best.2 (s, t) h c
  | cons a word ih =>
    exact ih (step s a) (step t a) (best.1 (s, t) h _ ⟨a, rfl⟩)

/-- Prove agreement for all words by exhibiting a relation on the original states. -/
theorem sameOfClosed {step : S → A → S} {ask : C → S → Prop} (R : S → S → Prop)
    (now : ∀ s t, R s t → ContextEq ask s t)
    (next : ∀ s t, R s t → ∀ a, R (step s a) (step t a)) (s t : S) :
    R s t → Same step ask s t := by
  have cert : SoundFor (sync step) (fun p => R p.1 p.2)
      (fun p => ContextEq ask p.1 p.2) := by
    refine ⟨?_, fun p => now p.1 p.2⟩
    rintro p h _ ⟨a, rfl⟩
    exact next p.1 p.2 h a
  exact fun h => (sameIffBestSound step ask s t).mpr (cert.withinBest (s, t) h)

/-- This characterizes decoding all answers. Updating the code itself would
additionally require closure of its own fibres under each step. -/
theorem exactSummaryIffSame (step : S → A → S) (ask : C → S → Prop) (q : S → Q) :
    ExactSummary (after step ask) q ↔ ∀ s t, q s = q t → Same step ask s t :=
  exactSummaryIffFibers (after step ask) q

/-- Old and new operations can be interleaved in any order. -/
def extendStep (step : S → A → S) (extra : S → B → S) (s : S) : A ⊕ B → S
  | .inl a => step s a
  | .inr b => extra s b

/-- Either family of questions may be asked after any word. -/
def extendAsk (ask : C → S → Prop) (more : D → S → Prop) : C ⊕ D → S → Prop
  | .inl c => ask c
  | .inr d => more d

theorem extensionRefines (step : S → A → S) (ask : C → S → Prop)
    (extra : S → B → S) (more : D → S → Prop) (s t : S) :
    Same (extendStep step extra) (extendAsk ask more) s t → Same step ask s t :=
  sameOfClosed (Same (extendStep step extra) (extendAsk ask more))
    (fun _ _ h c => sameNow h (.inl c))
    (fun _ _ h a => sameStep h (.inl a)) s t

/-- An extension preserves exactly the old distinctions iff new questions
agree now and each new operation preserves agreement on all old tests.
An empty input or question type allows either kind of extension alone. -/
theorem extensionIff (step : S → A → S) (ask : C → S → Prop)
    (extra : S → B → S) (more : D → S → Prop) :
    (∀ s t, Same (extendStep step extra) (extendAsk ask more) s t ↔ Same step ask s t) ↔
      (∀ s t, Same step ask s t → ContextEq more s t) ∧
      (∀ s t, Same step ask s t → ∀ b, Same step ask (extra s b) (extra t b)) := by
  constructor
  · intro h
    exact ⟨fun s t e d => sameNow ((h s t).mpr e) (.inr d),
      fun s t e b => (h _ _).mp (sameStep ((h s t).mpr e) (.inr b))⟩
  · rintro ⟨now, next⟩ s t
    refine ⟨extensionRefines step ask extra more s t, sameOfClosed (Same step ask) ?_ ?_ s t⟩
    · intro x y e c
      cases c with
      | inl c => exact sameNow e c
      | inr d => exact now x y e d
    · intro x y e a
      cases a with
      | inl a => exact sameStep e a
      | inr b => exact next x y e b

section Causal

open Dao.Core.CausalCompression
open Dao.Core.SurgicalIntervention

variable {Idx : Type v} {Val : Idx → Type w} {Mech : Type y} {Out : Type z}
  (M : CausalCompressionSystem S Q Idx Val Mech Out)

/-- A passive step or a channel override together with its admissibility proof. -/
abbrev Input := Option {p : Idx × Mech // M.interventions p.1 p.2}

def causalStep (s : S) : Input M → S
  | none => passiveStep M.modular M.sys s
  | some p => doStep M.modular M.sys p.val.1 p.val.2 s

/-- Equality with each possible output encodes the readout using predicates. -/
theorem causalEquivIffSame (s t : S) :
    CausalEquiv M s t ↔ Same (causalStep M) (fun z r => M.eval r = z) s t := by
  constructor
  · refine sameOfClosed (CausalEquiv M) ?_ ?_ s t
    · intro x y e z
      have h := ((causalEquivFixed M).mp e).1
      exact ⟨fun hx => h.symm.trans hx, fun hy => h.trans hy⟩
    · intro x y e i
      have h := ((causalEquivFixed M).mp e).2
      cases i with
      | none => exact h.1
      | some p => exact h.2 p.val.1 p.val.2 p.property
  · intro e
    refine ⟨fun p => Same (causalStep M) (fun z r => M.eval r = z) p.1 p.2, ?_, e⟩
    intro p h
    exact ⟨(sameNow h (M.eval p.2)).mpr rfl, sameStep h none,
      fun i m hi => sameStep h (some ⟨(i, m), hi⟩)⟩

/-- The coinductive causal relation holds exactly when all finite experiments
return equal outputs, including experiments ending before any intervention. -/
theorem causalEquivIffOutputs (s t : S) :
    CausalEquiv M s t ↔ ∀ word : List (Input M),
      M.eval (word.foldl (causalStep M) s) = M.eval (word.foldl (causalStep M) t) := by
  apply (causalEquivIffSame M s t).trans
  constructor
  · intro h word
    exact (h (word, M.eval (word.foldl (causalStep M) t))).mpr rfl
  · intro h k
    exact ⟨fun hs => (h k.1).symm.trans hs, fun ht => (h k.1).trans ht⟩

end Causal

end Dao.Core.Continuation
