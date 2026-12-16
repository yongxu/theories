import UntilTheEnd
import WhoseValues

/-! A test from the supplied stream alone. Count both endpoints of
the initial event and each newly offered site once. Later offers to
either endpoint of the last handoff need not fire. -/
set_option autoImplicit false
namespace Division.Return.Amount
open Finset
variable {I K : Type} [Fintype K] [DecidableEq I]
    {t : Stock I K} {m b : I} {v : Values I}

def seen (m b : I) (s : ℕ → I) : ℕ → Finset I
  | 0 => {m,b}
  | n+1 => insert (s n) (seen m b s n)

theorem begins (h : Hub t m) (bm : b ≠ m) (v : Values I) :
    gathered v {m,b} (landed t m b v) := by
  have on := h.forward bm
  have e := passes_unit v on.1 on.2.1
  refine ⟨by simp [landed],?_,?_⟩
  · change pass t v m b b = _
    rw [e.2,sum_insert (by simpa using bm.symm),sum_singleton,add_comm]
  intro i ib
  change i ≠ b at ib
  change pass t v m b i = _
  by_cases im : i = m
  · subst i;rw [e.1,if_pos (by simp)]
  simp [pass,im,effect,ib]

theorem invited (h : Hub t m) (bm : b ≠ m) (v : Values I) (s : ℕ → I) (n : ℕ) :
    let r := (landed t m b v).run s n
    gathered v (seen m b s n) r ∧ ∃ j, History r j ∧ j ∈ seen m b s n := by
  induction n with
  | zero => exact ⟨begins h bm v,m,⟨t,b,v,h,bm,rfl⟩,mem_insert_self ..⟩
  | succ n ih =>
    obtain ⟨group,j,prior,mem⟩ := ih
    let r := (landed t m b v).run s n
    change gathered v (insert (s n) (seen m b s n)) (r.offer (s n)) ∧
      ∃ j, History (r.offer (s n)) j ∧ j ∈ insert (s n) (seen m b s n)
    by_cases changed : r.offer (s n) ≠ r
    · have e := prior.moves changed
      have more := collect prior group (s n)
      rw [e.2.1] at more
      exact ⟨more,_,e.1,mem_insert_of_mem group.1⟩
    have old : s n ∈ seen m b s n := by
      by_contra absent
      exact changed ((prior.changes _).mpr
        ⟨fun eq => absent (eq.symm ▸ group.1),fun eq => absent (eq.symm ▸ mem)⟩)
    rw [not_ne_iff.mp changed,insert_eq_of_mem old]
    exact ⟨group,j,prior,mem⟩

theorem fromInput (h : Hub t m) (bm : b ≠ m) (nz : v m ≠ 0) (s : ℕ → I) :
    ongoing (starts t m b v) s ↔ beyondTwo s ∧ ∀ n, ∑ i ∈ seen m b s n, v i ≠ 0 := by
  have history : History (landed t m b v) m := ⟨t,b,v,h,bm,rfl⟩
  rw [first (h.forward bm) nz,ongoingIff history]
  have eq (n : ℕ) : value ((landed t m b v).run s n) = ∑ i ∈ seen m b s n, v i :=
    (invited h bm v s n).1.2.1
  simp only [eq]

end Division.Return.Amount
