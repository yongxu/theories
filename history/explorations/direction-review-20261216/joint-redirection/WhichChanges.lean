import StillATurn

/-! Which one item should this local attempt flip? Separate
the equations for its presence from the physical realization. -/
set_option autoImplicit false
namespace JointDecision.Arrival
open Finset
universe u
variable {I : Type u}

inductive Item (I : Type u) where
  | sign (i : I)
  | extra
  | temporary
  deriving DecidableEq

def target (i : I) : Try I → Item I
  | .meet | .act true => .temporary
  | .act false => .extra
  | _ => .sign i

def source : Try I → Option (Item I)
  | .yieldTo j => some (.sign j)
  | .meet | .act true => some .extra
  | _ => none

namespace Frame

def visible (f : Frame I) : Item I → Prop
  | .sign j => up (f.atSite j) = true
  | .extra => f.made = true
  | .temporary => ∃ i, f.atSite i = .heard true

variable {f : Frame I} {i : I} {a : Try I}

theorem reads (f : Frame I) (a : Try I) :
    f.predicts a = true ↔ ∀ v, source a = some v → f.visible v := by
  cases a with
  | act b => cases b <;> simp [predicts,source,visible]
  | _ => simp [predicts,source,visible]

variable [DecidableEq I] [Fintype I]

omit [DecidableEq I] [Fintype I] in
/-- A site finishing the last action can no longer have a
different site with a temporary product outstanding. -/
theorem nobodyElse (ok : f.Safe) (live : up (f.atSite i) = true)
    (clear : due (f.atSite i) = ∅) :
    f.visible .temporary ↔ f.atSite i = .heard true := by
  constructor
  · rintro ⟨j,h⟩
    rw [alone ok live clear (j := j) (by rw [h];rfl) (by rw [h];rfl)]
    exact h
  exact fun h => ⟨i,h⟩

theorem sameTemporary (unchanged :
    (move f i a).atSite i = .heard true ↔ f.atSite i = .heard true) :
    (move f i a).visible .temporary ↔ f.visible .temporary := by
  apply exists_congr
  intro j
  by_cases e : j = i
  · subst j;exact unchanged
  rw [there e]

theorem onlyOneAffected (ok : f.Safe) (h : allowed (f.atSite i) a)
    {v : Item I} (skip : v ≠ target i a) : (move f i a).visible v ↔ f.visible v := by
  cases v with
  | sign j =>
    simp only [visible]
    by_cases e : j = i
    · subst j
      cases a with
      | meet => rw [show f.atSite i = .looking ∅ from h] at *; simp [after,up]
      | act b => rw [show f.atSite i = .heard b from h] at *; simp [after,up]
      | _ => exact (skip rfl).elim
    rw [there e]
  | extra =>
    cases a with
    | act b =>
      cases b
      · exact (skip rfl).elim
      have yes := ok.heard i true h
      simp [move,visible,← yes]
    | _ => exact Iff.rfl
  | temporary =>
    apply sameTemporary
    rw [here]
    cases a with
    | raise => simp [after,show f.atSite i = .outside from h]
    | yieldTo j =>
      have prev : f.atSite i ≠ .heard true := by
        change j ∈ due (f.atSite i) at h
        intro e
        simp [e,due] at h
      rw [after];split <;> simp [prev]
    | lower => simp [after,show f.atSite i = .leaving from h]
    | meet => exact (skip rfl).elim
    | act b =>
      cases b
      · simp [after,show f.atSite i = .heard false from h]
      exact (skip rfl).elim

theorem changed (ok : f.Safe) (h : allowed (f.atSite i) a)
    (yes : f.predicts a = true) :
    (move f i a).visible (target i a) ↔ ¬f.visible (target i a) := by
  cases a with
  | raise =>
    have v : f.atSite i = .outside := h
    simp only [target,visible,here,after,v,up];simp
  | yieldTo j =>
    have v := owing (show j ∈ due (f.atSite i) from h)
    simp only [target,visible,here,after,if_pos yes,v]
    simp [up]
  | lower =>
    have v : f.atSite i = .leaving := h
    simp only [target,visible,here,after,v,up];simp
  | meet =>
    have start : f.atSite i = .looking ∅ := h
    have old := nobodyElse ok (i := i) (by rw [start];rfl) (by rw [start];rfl)
    rw [target,old,start]
    exact iff_of_true ⟨i,by rw [here,after,yes]⟩ (by simp)
  | act b =>
    have old : f.atSite i = .heard b := h
    have was := ok.heard i b old
    cases b
    · simp [target,move,visible,← was]
    have fresh : (move f i (.act true)).atSite i = .leaving := by rw [here];rfl
    rw [target,nobodyElse (remains ok h) (i := i) (by rw [fresh];rfl)
      (by rw [fresh];rfl),fresh]
    exact iff_of_false (by simp) (fun none => none ⟨i,old⟩)

theorem noEffect (ok : f.Safe) (h : allowed (f.atSite i) a)
    (no : f.predicts a ≠ true) (v : Item I) :
    (move f i a).visible v ↔ f.visible v := by
  by_cases e : v = target i a
  · subst v
    cases a with
    | yieldTo j =>
      have old := owing (show j ∈ due (f.atSite i) from h)
      simp only [target,visible,here,after,if_neg no,old]
      simp [up]
    | meet =>
      apply sameTemporary
      simp [after,no,show f.atSite i = .looking ∅ from h]
    | act b =>
      cases b
      · exact (no rfl).elim
      exact (no (ok.heard _ true h).symm).elim
    | _ => exact (no rfl).elim
  exact onlyOneAffected ok h e

end Frame
end JointDecision.Arrival
