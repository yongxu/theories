import Dao.Core.Continuation

/-!
An old experiment feeds a word and tests the endpoint. A response can now
feed its *own* word, using details hidden by the old tests. Its boundaries
are explicit. Intermediate tests require a different experiment.
-/
set_option autoImplicit false

namespace Organizing
open Dao.Core.Continuation

universe u v w z
variable {S : Type u} {A : Type v} {C : Type w} {B : Type z}
  (step : S → A → S) (ask : C → S → Prop) (respond : S → B → List A)

def run (s : S) (b : B) := (respond s b).foldl step s

def Preserves :=
  ∀ s t, Same (extendStep step (run step respond)) (extendAsk ask ask) s t ↔ Same step ask s t

theorem sameWord {s t : S} (h : Same step ask s t) (word : List A) :
    Same step ask (word.foldl step s) (word.foldl step t) := by
  induction word generalizing s t with
  | nil => exact h
  | cons a _ ih => exact ih (sameStep h a)

/-- Maintenance of the old distinctions with arbitrary interleaving.
The two different words are tested on a *single* starting state.
No common action alphabet at the macro scale or fixed duration is needed. -/
theorem substitution :
    Preserves step ask respond ↔
      ∀ s t, Same step ask s t → ∀ b,
        Same step ask ((respond s b).foldl step s) ((respond t b).foldl step s) := by
  unfold Preserves
  rw [extensionIff]
  constructor
  · intro h s t e b k
    exact (h.2 s t e b k).trans (sameWord step ask e (respond t b) k).symm
  · intro h
    exact ⟨fun _ _ e => sameNow e, fun s t e b k =>
      (h s t e b k).trans (sameWord step ask e (respond t b) k)⟩

/-- The stronger selection premise used in the archived chosen_step_commutes
suffices (here it may choose a whole word). -/
theorem uniform (h : ∀ s t, Same step ask s t → ∀ b, respond s b = respond t b) :
    Preserves step ask respond := by
  apply (substitution ..).mpr
  intro s t e b
  rw [h s t e b]
  exact fun _ => Iff.rfl

end Organizing
