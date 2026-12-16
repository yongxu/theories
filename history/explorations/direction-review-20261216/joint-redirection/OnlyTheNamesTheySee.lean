import TheUnseenCanWait

/-! One pair tests membership in its current n layers, never consulting a global test of the product. The choice of pair is supplied. The separate checker below compares with the physical process. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

variable {n : ℕ}

/-- The operation still updates the shared scene. Only the
choice of birth versus withdrawal has been given a local implementation. -/
def byLayer (s : Scene H) (n : ℕ) (e : Call H) :=
  if enabled s.here e.1 e.2 then
    if child e ∈ layer s e n then cut s e else born s e
  else s

def follow (s : Scene H) (n : ℕ) : Script H → Scene H
  | [] => s
  | f::l => follow (byLayer s n f) n l

theorem correctStep (sound : Sound s) (fire : Ready s e) :
    byLayer s n e = act s e ↔ seesAt s n e := by
  rw [byLayer,act,if_pos fire.2,if_pos fire.2]
  by_cases visible : child e ∈ layer s e n
  · rw [if_pos visible,if_pos (insideLayer sound fire n visible)]
    exact iff_of_true rfl (fun _ => visible)
  rw [if_neg visible]
  by_cases there : child e ∈ s.here
  · rw [if_pos there]
    have no : born s e ≠ cut s e := by
      intro eq
      have h : child e ∈ (born s e).here := mem_insert_self _ _
      rw [eq] at h
      exact notMem_erase _ _ h
    exact iff_of_false no (fun k => visible (k there))
  rw [if_neg there]
  exact iff_of_true rfl (fun h => (there h).elim)

theorem correctRun (sound : Sound s) (h : Local s l) (r : usesAt s n l) :
    follow s n l = sceneAfter s l := by
  induction l generalizing s with
  | nil => rfl
  | cons f l ih =>
    rw [follow,sceneAfter,(correctStep sound h.1).mpr r.1]
    exact ih (live_act sound f) h.2 r.2

/-- Verification only. Its access to physical membership is not a
decision rule used by byLayer. -/
def checked (s : Scene H) (n : ℕ) : Script H → Bool
  | [] => true
  | f::l => decide (Ready s f) && decide (seesAt s n f) && checked (act s f) n l

theorem checkedIff : checked s n l = true ↔ Local s l ∧ usesAt s n l := by
  induction l generalizing s with
  | nil => simp [checked,Local,usesAt]
  | cons f l ih =>
    simp only [checked,Bool.and_eq_true,decide_eq_true_eq,Local,usesAt,ih]
    tauto

def completeAt (s : Scene H) (n : ℕ) (l : Script H) : Bool :=
  checked s n l && decide (options (sceneAfter s l) = ∅)

theorem completeAtIff : completeAt s n l = true ↔ Complete s l ∧ usesAt s n l := by
  rw [completeAt,Bool.and_eq_true,checkedIff,decide_eq_true_eq,Complete,Quiet]
  tauto

theorem exhibits (l : Script H) (k : completeAt s n l = true) : canFinish s n :=
  ⟨l,completeAtIff.mp k⟩

end Composite.Ties.Returns
