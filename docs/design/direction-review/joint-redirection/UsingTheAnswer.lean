import NothingHasToDisappear
import TheSameThreeContacts

/-! A hit can change the next action or change the next material.
To avoid all deletion the difference has to affect the action.
The weaker positive goal alone does not imply that. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t : State G}
    {z x y : G} {n : ℕ} {p : Plan G} {L : Script G}

/-- If only the larger side grows monotonically, no identical
continuation can give the smaller side any of its original omissions
relative to this larger material. -/
theorem stillMissing (sub : s ⊆ t) (out : z ∉ s) (has : z ∈ t)
    (ok : onlyGains t L) : z ∉ run s L := by
  induction L generalizing s t with
  | nil => exact out
  | cons c L ih =>
    obtain ⟨x,y⟩ := c
    obtain ⟨inc,tail⟩ := ok
    rw [run]
    apply ih _ _ (inc has) tail
    · by_cases hit : enabled s x y
      · have on := enabledMore sub hit
        intro a m
        by_cases eq : a = x*y
        · subst a
          rw [step,if_pos on,target]
          intro ht
          have stays := inc ht
          rw [step,if_pos on,target] at stays
          exact stays ht
        exact inc (sub ((notChanged _ eq).mp m))
      rw [step,if_neg hit];exact sub.trans inc
    by_cases hit : enabled s x y
    · have neq : z ≠ x*y := by
        intro eq
        have m := inc has
        rw [step,if_pos (enabledMore sub hit),← eq,target] at m
        exact m has
      exact mt (notChanged _ neq).mp out
    rw [step,if_neg hit];exact out

theorem actualResponse (out : z ∉ s) (goal : z ∈ finish s n p)
    (nondeleting : onlyGains (insert z s) (path (insert z s) n p)) :
    path s n p ≠ path (insert z s) n p := by
  intro eq
  rw [finish,eq] at goal
  exact stillMissing (subset_insert ..) out (mem_insert_self ..) nondeleting goal

namespace FirstPair
open DihedralGroup

/-- One unvarying pair of commands. With z, the first contact
disables a participant in the second. Without z, only the second
contact succeeds. The missing item is not restored. -/
def unvarying : Script (DihedralGroup 0) := [(sr (-1),sr 0),(r 1,sr 1)]

theorem noReadingNeeded :
    run (four 0) unvarying = insert (sr 0) (four 0) ∧
    run (insert (sr 0) (four 0)) unvarying = (insert (sr 0) (four 0)).erase (r 1) ∧
    sr 0 ∈ run (insert (sr 0) (four 0)) unvarying := by decide

end FirstPair
end JointDecision.Attempts.Futures
