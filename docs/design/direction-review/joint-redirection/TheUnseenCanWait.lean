import HowFarItIs

/-! When a product that must change cannot be read at this radius by any of its sources, no scheduling of other active contacts can repair the deficit. -/
set_option autoImplicit false
namespace Composite.Ties.Returns
open Finset
variable {H : Type*} [Group H] [DecidableEq H] {s : Scene H} {e : Call H}
    {w : State H} {x : H} {l : Script H} {r : List H}

variable {n m : ℕ}

theorem blockedAfterOther (a : Settling s) (sound : Sound s) (h : Ready s e) (ne : child e ≠ x)
    (bad : blocked s n x) : blocked (act s e) n x := by
  obtain ⟨here,can,blind⟩ := bad
  have same : serving (act s e) x = serving s x := by
    unfold serving;rw [a.available h]
    split
    · rfl
    rw [filter_erase,erase_eq_of_notMem (by simp [ne])]
  unfold blocked
  rw [same]
  refine ⟨?_,can,?_⟩
  · rw [matter,step,if_pos h.2];exact (other _ ne.symm).mpr here
  intro f fire seen
  exact blind f fire (noCloser sound a h (ready_iff.mpr (mem_filter.mp fire).1).1 n ne seen)

theorem stillBlocked (a : Settling s) (sound : Sound s) (h : Ready s e) (ok : seesAt s n e)
    (bad : blocked s n x) : blocked (act s e) n x := by
  apply blockedAfterOther a sound h _ bad
  intro eq
  subst x
  exact bad.2.2 e (mem_filter.mpr ⟨ready_iff.mp h,rfl⟩) (ok bad.1)

theorem cannotFinish (a : Settling s) (sound : Sound s) (bad : blocked s n x)
    (full : Complete s l) : ¬ usesAt s n l := by
  intro path
  induction l generalizing s with
  | nil =>
    obtain ⟨e,he⟩ := bad.2.1
    have v := (mem_filter.mp he).1
    rw [show options s = ∅ from full.2] at v
    exact notMem_empty _ v
  | cons f l ih =>
    exact ih (a.remains full.1.1) (live_act sound f)
      (stillBlocked a sound full.1.1 path.1 bad) ⟨full.1.2,full.2⟩ path.2

theorem wider (sound : Sound s) (h : Ready s e) (b : n ≤ m) :
    layer s e n ⊆ layer s e m := by
  induction b with
  | refl => exact Subset.refl _
  | @step k _ ih =>
    intro z hz
    have k₁ := ih hz
    unfold layer
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_inter.mpr ⟨k₁,insideLayer sound h k k₁⟩))))

theorem alsoWorks (sound : Sound s) (h : Local s l) (u : usesAt s n l)
    (b : n ≤ m) : usesAt s m l := by
  induction l generalizing s with
  | nil => trivial
  | cons f l ih =>
    exact ⟨fun i => wider sound h.1 b (u.1 i),ih (live_act sound f) h.2 u.2⟩

def canFinish (s : Scene H) (n : ℕ) := ∃ l, Complete s l ∧ usesAt s n l

theorem exactRadius (sound : Sound s) (a : Settling s) (bad : blocked s n x)
    (good : canFinish s (n+1)) : canFinish s m ↔ n+1 ≤ m := by
  constructor
  · rintro ⟨l,h,u⟩
    by_contra fail
    exact cannotFinish a sound bad h (alsoWorks sound h.1 u (by omega))
  intro b
  obtain ⟨l,h,u⟩ := good
  exact ⟨l,h,alsoWorks sound h.1 u b⟩

end Composite.Ties.Returns
