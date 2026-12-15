import BothFromOneBirth
import WhenANameDrawsACycle

/-! A safe upper bound for the first two attempts. The first
action may enable contact between its child and either parent.
Every other possible source of the second action already existed. -/
namespace Composite.Ties.Return.Interval
open Finset Generative
variable {H : Type*} [Group H] [DecidableEq H]

def productsOf (g : Call H) := (fromBirth g).image child
def oneLimit (b : Net H) := b.1 ∪ b.2.biUnion productsOf
def twoLimit (i : Bool) (b : Net H) := oneLimit b ∪ (proposals i b).biUnion productsOf

variable {b t : Net H} {f : Call H} {i : Bool} {l : Script H}

theorem came_from_one (h : f ∈ proposals i b) :
    child f ∈ b.2.biUnion productsOf := by
  obtain ⟨g,m,d⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨g,m,mem_image.mpr ⟨f,(mem_filter.mp d).1,rfl⟩⟩

theorem added_at_most (b : Net H) (f : Call H) :
    (change b f).1 ⊆ insert (child f) b.1 ∧ (change b f).2 ⊆ insert f b.2 := by
  simp only [change]
  split
  · split
    · exact ⟨Subset.trans (erase_subset ..) (subset_insert ..),
        Subset.trans (filter_subset ..) (subset_insert ..)⟩
    · exact ⟨Subset.rfl,Subset.rfl⟩
  · exact ⟨subset_insert ..,subset_insert ..⟩

theorem inside_one (h : Trace (growOn i) b l t) (w : l.length ≤ 1) : t.1 ⊆ oneLimit b := by
  cases l with
  | nil =>
    rw [trace_nil_iff] at h;subst t;exact subset_union_left
  | cons g l =>
    have z : l = [] := by simpa using w
    subst l; rw [first_proposal,trace_nil_iff] at h
    obtain ⟨k,rfl⟩ := h
    exact Subset.trans (added_at_most b g).1
      (insert_subset (mem_union_right _ (came_from_one k)) subset_union_left)

theorem inside_two (h : Trace (growOn i) b l t) (w : l.length ≤ 2) : t.1 ⊆ twoLimit i b := by
  cases l with
  | nil =>
    rw [trace_nil_iff] at h;subst t;exact Subset.trans subset_union_left subset_union_left
  | cons g l =>
    obtain ⟨k,z⟩ := (first_proposal _).mp h
    have m := inside_one z (Nat.le_of_succ_le_succ w)
    intro x d
    rcases mem_union.mp (m d) with e|e
    · have n : Trace (growOn i) b [g] (change b g) := .cons ⟨k,rfl⟩ (.nil _)
      exact mem_union_left _ (inside_one n (by simp) e)
    · obtain ⟨j,c,p⟩ := mem_biUnion.mp e
      rcases mem_insert.mp ((added_at_most b g).2 c) with rfl|q
      · exact mem_union_right _ (mem_biUnion.mpr ⟨_,k,p⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨j,q,p⟩))

end Composite.Ties.Return.Interval
