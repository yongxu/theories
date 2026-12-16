import OnlyTheNamesTheySee
import EvenIfTheReplyIsLate

/-! Moving the reply earlier preserves the final scene, not what participants have seen. Instead move the obstruction forward across each intervening contact. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

variable {n m : ℕ} {t : Later H}

theorem noHelpBefore (a : Pending s e t) (sound : Sound (born s e))
    (bad : blocked (born s e) n x) (no : ∀ f ∈ s.calls, f ≠ e → child f ≠ x)
    (full : Complete s l) : ¬ usesAt s n l := by
  intro use
  induction l generalizing s with
  | nil => exact List.not_mem_nil (usedBeforeEnd a full)
  | cons f l ih =>
    have tail : Complete (act s f) l := ⟨full.1.2,full.2⟩
    have h := full.1.1
    by_cases eq : f = e
    · subst f
      have v : usesAt (act s e) n l := use.2
      rw [a.early] at tail v
      exact cannotFinish a.2.2.2.2.2 sound bad tail v
    have k := (a.after h eq).1
    have v := blockedAfterOther a.2.2.2.2.2 sound k (no f h.1 eq) bad
    have later : Sound (act (born s e) f) := live_act sound _
    rw [← a.commute h eq] at v later
    refine ih (a.pass h eq) later v ?_ tail use.2
    intro g b ne
    apply no g _ ne
    rw [(a.before h eq).1] at b
    split at b
    · exact b
    · exact (mem_erase.mp b).2

theorem ifPostponed (a : Pending s e t) (old : Sound s)
    (bad : blocked (born s e) n x) (no : ∀ f ∈ s.calls, f ≠ e → child f ≠ x)
    (ok : canFinish (born s e) (n+1)) : canFinish s m ↔ n+1 ≤ m := by
  have sound : Sound (born s e) := by rw [← a.early];exact live_act old e
  constructor
  · rintro ⟨l,h,u⟩
    by_contra fail
    have before : m ≤ n := by omega
    exact noHelpBefore a sound bad no h (alsoWorks old h.1 u before)
  intro b
  obtain ⟨l,h,u⟩ := ok
  have all := alsoWorks sound h.1 u b
  rw [← a.early] at h all
  exact ⟨e::l,⟨⟨a.1,h.1⟩,h.2⟩,fun p => (a.2.1 p).elim,all⟩

end Composite.Ties.Returns
