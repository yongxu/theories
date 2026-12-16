import EachOffer

/-! Noninterference concerns the holders of requests. Partners may be
shared and products may be requested more than once. -/
namespace Composite.Invitation
open Finset
variable {G : Type*} [Group G] [DecidableEq G] {s : World G} {i j : G}

def Free (s : World G) := ∀ i ∈ s.pending,
  i*s.partner i ≠ s.partner i*i ∧ s.partner i ∉ s.pending ∧ s.out i ∉ s.pending

theorem survives (f : Free s) (h : Open s i) (j₀ : j ∈ s.pending) (n : j ≠ i) :
    j ∈ (advance s i).pending ∧ (advance s i).note j = s.note j := by
  have a := f i h.1
  have p : j ≠ s.partner i := fun e => a.2.1 (e ▸ j₀)
  have o : j ≠ s.out i := fun e => a.2.2 (e ▸ j₀)
  have b := independent n p o
  refine ⟨pending_iff.mpr ?_,b⟩
  rw [matter h,other _ o,b]
  exact pending_iff.mp j₀

theorem self_pending (h : Open s i) : i ∈ (advance s i).pending ↔ s.out i ∈ s.here := by
  rw [pending_iff,(used h).2.1]
  split
  next a =>
    have m := (stay (live_pair h))
    have l : i ∈ (advance s i).here := by
      change i ∈ step s.here (s.pair i).1 (s.pair i).2
      cases e : side (s.note i) <;> simp only [World.pair,put,e,if_true,if_false,
        Bool.false_eq_true] at m ⊢
      · exact m.2.1
      · exact m.1
    exact iff_of_true ⟨l,(pending_iff.mp h.1).2⟩ a
  next a => simp [waiting,a]

theorem amended (f : Free s) (h : Open s i) :
    (advance s i).pending =
      if s.out i ∈ s.here then s.pending else s.pending.erase i := by
  split
  next present =>
    apply Subset.antisymm (pending_decreases h)
    intro j hj
    by_cases e : j = i
    · exact e.symm ▸ (self_pending h).mpr present
    exact (survives f h hj e).1
  next gone =>
    apply Subset.antisymm (spent h gone)
    intro j hj
    obtain ⟨e,hj⟩ := mem_erase.mp hj
    exact (survives f h hj e).1

theorem still_waits (f : Free s) (h : Open s i) (p : j ∈ (advance s i).pending) :
    (advance s i).note j = s.note j := by
  by_cases e : j = i
  · subst j
    rw [(used h).2.1,if_pos ((self_pending h).mp p)]
  exact (survives f h (pending_decreases h p) e).2

theorem same_request (f : Free s) (h : Open s i) (p : j ∈ (advance s i).pending) :
    (advance s i).partner j = s.partner j ∧ (advance s i).out j = s.out j := by
  simp only [World.out,World.pair,World.partner,still_waits f h p,and_self]

theorem free_next (f : Free s) (h : Open s i) : Free (advance s i) := by
  intro j p
  obtain ⟨a,b,c⟩ := f j (pending_decreases h p)
  rw [(same_request f h p).1,(same_request f h p).2]
  exact ⟨a,fun e => b (pending_decreases h e),fun e => c (pending_decreases h e)⟩

theorem precise (f : Free s) (h : Open s i) :
    weight (advance s i) + 1 = weight s := by
  unfold weight
  rw [amended f h,count h]
  split
  next a =>
    have m := card_pos.mpr ⟨_,a⟩
    omega
  next =>
    rw [card_erase_of_mem h.1]
    have m := card_pos.mpr ⟨_,h.1⟩
    omega

theorem exact_length {l : List G} (f : Free s) (h : Follows s l) :
    weight (follow s l) + l.length = weight s := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    have a := ih (free_next f h.1) h.2
    have b := precise f h.1
    rw [follow,List.length_cons]
    omega

end Composite.Invitation
