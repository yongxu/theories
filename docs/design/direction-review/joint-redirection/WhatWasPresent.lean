import ForcedProbe

/-! For an actual attempt list, keep just enough of it to make every
item that appeared along the way present simultaneously. The new
list may depend on the starting material; this is not yet a common
policy for someone who does not know which material is there. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t : State G} {x y z : G}

def seen (s : State G) : Script G → State G
  | [] => s
  | (x,y)::L => s ∪ seen (step s x y) L

theorem startSub (s : State G) (L : Script G) : s ⊆ seen s L := by
  cases L with
  | nil => exact Subset.rfl
  | cons a l => obtain ⟨_,_⟩ := a;exact subset_union_left

theorem endSub (s : State G) (L : Script G) : run s L ⊆ seen s L := by
  induction L generalizing s with
  | nil => exact Subset.rfl
  | cons a l ih =>
    obtain ⟨x,y⟩ := a
    exact (ih (step s x y)).trans subset_union_right

/-- Each item absent at the beginning costs a birth and each
item absent at the end costs a disappearance. -/
theorem changes (s : State G) (L : Script G) :
    2 * (seen s L).card ≤ L.length + s.card + (run s L).card := by
  induction L generalizing s with
  | nil => simp [seen,run];omega
  | cons c L ih =>
    obtain ⟨x,y⟩ := c
    have h := ih (step s x y)
    have inside := startSub (step s x y) L
    rw [seen,List.length_cons,run]
    by_cases on : enabled s x y
    · rw [step,if_pos on,Composite.flip] at inside h ⊢
      by_cases yes : x*y ∈ s
      · rw [if_pos yes] at inside h ⊢
        have incl : s ∪ seen (s.erase (x*y)) L ⊆ insert (x*y) (seen (s.erase (x*y)) L) := by
          apply union_subset _ (subset_insert ..)
          intro a mem
          by_cases e : a = x*y
          · exact mem_insert.mpr (.inl e)
          exact mem_insert_of_mem (inside (mem_erase.mpr ⟨e,mem⟩))
        have le := (card_le_card incl).trans (card_insert_le ..)
        rw [card_erase_of_mem yes] at h
        have pos := card_pos.mpr ⟨_,yes⟩
        omega
      · rw [if_neg yes] at inside h ⊢
        rw [union_eq_right.mpr ((subset_insert ..).trans inside)]
        rw [card_insert_of_notMem yes] at h
        omega
    rw [step,if_neg on] at h inside ⊢
    rw [union_eq_right.mpr inside]
    omega

def adding (s : State G) : Script G → Prop
  | [] => True
  | (x,y)::L => enabled s x y ∧ x*y ∉ s ∧ adding (insert (x*y) s) L

theorem inserted (on : enabled s x y) (new : x*y ∉ s) :
    step s x y = insert (x*y) s := by rw [step,if_pos on,Composite.flip,if_neg new]

/-- Starting with additional material never harms the ability
to make all the products of a single known history. -/
theorem harvest (sub : s ⊆ t) (L : Script G) :
    ∃ M : Script G, adding t M ∧ M.length ≤ L.length ∧ run t M = t ∪ seen s L := by
  induction L generalizing s t with
  | nil => exact ⟨[],trivial,le_rfl,(union_eq_left.mpr sub).symm⟩
  | cons c L ih =>
    obtain ⟨x,y⟩ := c
    rw [seen,List.length_cons,← union_assoc,union_eq_left.mpr sub]
    have skip (more : step s x y ⊆ t) :
        ∃ M : Script G, adding t M ∧ M.length ≤ L.length+1 ∧
          run t M = t ∪ seen (step s x y) L := by
      obtain ⟨M,h,b,e⟩ := ih more
      exact ⟨M,h,Nat.le_succ_of_le b,e⟩
    by_cases on : enabled s x y
    · by_cases old : x*y ∈ t
      · apply skip
        intro z hz
        by_cases hit : z = x*y
        · exact hit.symm ▸ old
        exact sub ((notChanged s hit).mp hz)
      have act := enabledMore sub on
      have z : step s x y = insert (x*y) s := inserted on (fun h => old (sub h))
      rw [z]
      obtain ⟨M,h,b,e⟩ := ih (insert_subset_insert (x*y) sub)
      refine ⟨(x,y)::M,⟨act,old,h⟩,Nat.succ_le_succ b,?_⟩
      rw [run,inserted act old,e,insert_union]
      have known : x*y ∈ t ∪ seen (insert (x*y) s) L :=
        mem_union.mpr (.inr (startSub _ _ (mem_insert_self ..)))
      exact insert_eq_of_mem known
    exact skip (by rw [step,if_neg on];exact sub)

theorem sizeOf {L : Script G} (h : adding s L) :
    (run s L).card = s.card + L.length ∧ s ⊆ run s L := by
  induction L generalizing s with
  | nil => exact ⟨rfl,Subset.rfl⟩
  | cons c L ih =>
    obtain ⟨x,y⟩ := c
    obtain ⟨on,new,tail⟩ := h
    obtain ⟨e,sub⟩ := ih tail
    rw [run,inserted on new,e,List.length_cons,card_insert_of_notMem new]
    exact ⟨by omega,(subset_insert ..).trans sub⟩

def within (s goal : State G) (n : ℕ) :=
  ∃ L : Script G, L.length ≤ n ∧ goal ⊆ run s L

theorem more {goal : State G} {n : ℕ} (sub : s ⊆ t) (possible : within s goal n) :
    within t goal n := by
  obtain ⟨L,b,h⟩ := possible
  obtain ⟨M,_,len,e⟩ := harvest sub L
  exact ⟨M,len.trans b,by rw [e];exact (h.trans (endSub ..)).trans subset_union_right⟩

end JointDecision.Attempts.Futures
