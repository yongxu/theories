import ComparedAfterActing
import NeitherWasThere

/-! Separate the limits of two attempts from limits on what material can be kept. Here an issuer can name contacts and use the first answer to choose a second probe. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Absence

def waitForAnswer : Plan M :=
  .ask (key 3) v (.ask (key 3) v .stop .stop) (probeThenMake f v a h)

theorem noCommon :
    ¬∃ p, ∀ w b, fulfills (scene w b) (scene w b) v 2 p := by
  rintro ⟨p,ok⟩
  have both (w : Bool) : fulfills ((material w).erase v) (insert v ((material w).erase v)) v 2 p := by
    have seen : v ∈ material w := by cases w <;> decide
    rw [insert_erase seen]
    exact ⟨(ok w false).1,throughDeadline fun _ n =>
        (erase_subset v (material w)).trans (keptAt (ok w false).2 n)⟩
  cases p with
  | stop =>
    have bad : v ∈ (material false).erase v := (ok false true).1
    exact notMem_erase _ _ bad
  | ask x y yes no =>
    have start (w : Bool) :
        (x ∈ optionsAt (material w) ∧ y = v) ∨ (x = v ∧ y ∈ optionsAt (material w)) :=
      mustInclude (notMem_erase _ _) (ok w true) (both w)
    have l := start false
    have r := start true
    simp only [material,Bool.false_eq_true,if_false,if_true,wider.1,wider.2.2.2,
      mem_singleton,mem_insert] at l r
    have a' : key 3 ≠ v := by decide
    have b' : key 3 ≠ f := by decide
    have c' : key 3 ≠ h := by decide
    rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [a',b',c'] at r

theorem thirdAttempt (w b : Bool) :
    let t := scene w b
    endsAt t t (insert v t) 3 waitForAnswer := by
  let t := scene w b
  change endsAt t t (insert v t) 3 waitForAnswer
  by_cases hit : enabled t (key 3) v
  · have safe : key 3 * v ∉ t := by unfold t;cases w <;> cases b <;> decide
    rw [endsAt,finish,waitForAnswer,path,if_pos hit,path,ite_self,path,keptDuring,keptDuring,
      keptDuring,run,run,run,Composite.undo,insert_eq_of_mem hit.2.1]
    rw [inserted hit safe]
    exact ⟨⟨Subset.refl _,subset_insert ..,Subset.refl _⟩,rfl⟩
  have fallback : withCare t t v a h (some f) := by
    rw [withCare_iff (Subset.refl _) (by unfold t;cases w <;> cases b <;> decide) (by decide)]
    cases b
    · cases w
      · exact (hit (by decide)).elim
      exact .inr (by decide)
    exact .inl (notMem_erase _ _)
  rw [endsAt,finish,waitForAnswer,path,if_neg hit,keptDuring,run,
      show step t (key 3) v = t from if_neg hit]
  exact ⟨⟨Subset.refl _,fallback.1⟩,fallback.2⟩

theorem ifOnlyCMayLeave (w b : Bool) :
    let t := scene w b
    withCare (t.erase c) t v a h (some f) := by
  dsimp only
  rw [withCare_iff (erase_subset ..) (by cases w <;> cases b <;> decide) (by decide)]
  cases w <;> cases b <;> decide

end Absence

end JointDecision.Attempts.Futures.Handoff.Shared
