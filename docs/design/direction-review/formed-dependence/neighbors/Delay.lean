import Response

/-! A shortest route on the cut cannot be shortened by a detour in the
ambient system, even when that detour loses part of the common past. -/
open Alternatives.Family Finset
namespace Intrinsic.System.Laws
open scoped Classical
noncomputable section

variable {S : Type*} {D : System S} (h : D.Laws) {x : S}

def token (a : D.OptionAt x) : D.Event :=
  Classical.choose ((h.step_iff_adds _ _).mp a.property)

theorem fresh (a : D.OptionAt x) :
    ¬D.Present x (h.token a) ∧
      ∀ e, D.Present a.val e ↔ D.Present x e ∨ e = h.token a :=
  Classical.choose_spec ((h.step_iff_adds _ _).mp a.property)

theorem identifies (a : D.OptionAt x) (A : D.Cut x) :
    D.Present (h.place A) (h.token a) ↔ a ∈ A.val := by
  have label := ((h.fresh a).2 _).mpr (.inr rfl)
  constructor
  · intro p
    obtain ⟨b,m,g⟩ := ((h.content _ _).mp p).resolve_left (h.fresh a).1
    exact (h.same_option (a := a) (b := b) (h.fresh a).1 label g).symm ▸ m
  · exact fun m => (h.content _ _).mpr (.inr ⟨a,m,label⟩)

theorem distinct : Function.Injective (h.token (x := x)) := by
  intro a b e
  exact h.same_option (h.fresh a).1 (((h.fresh a).2 _).mpr (.inr rfl))
    (((h.fresh b).2 _).mpr (.inr e))

def missing (B : D.Cut x) (s : S) := B.val.filter (fun b => ¬D.Present s (h.token b))

theorem one_gain (B : D.Cut x) {s t : S} (e : D.Neighbor s t) :
    (h.missing B s).card ≤ (h.missing B t).card + 1 := by
  obtain ⟨u,p,q⟩ := e.2.1
  obtain ⟨k,_,g⟩ := (h.step_iff_adds _ _).mp q
  have atMost (b : D.OptionAt x) (m : b ∈ h.missing B s) (n : b ∉ h.missing B t) :
      h.token b = k := by
    obtain ⟨l,i⟩ := mem_filter.mp m
    have pos : D.Present t (h.token b) := by
      by_contra off
      exact n (mem_filter.mpr ⟨l,off⟩)
    exact ((g _).mp pos).resolve_left (fun r => i ((h.reach_iff_present _ _).mp (.ofStep p) _ r))
  by_cases sub : h.missing B s ⊆ h.missing B t
  · exact Nat.le_succ_of_le (card_le_card sub)
  obtain ⟨a,m,n⟩ := Finset.not_subset.mp sub
  apply le_trans _ (card_insert_le a (h.missing B t))
  apply card_le_card
  intro b l
  by_cases inT : b ∈ h.missing B t
  · exact mem_insert_of_mem inT
  exact mem_insert.mpr (.inl (h.distinct ((atMost b l inT).trans (atMost a m n).symm)))

theorem lower (B : D.Cut x) {s t : S} {n : Nat} (p : Walk D s t n) :
    (h.missing B s).card ≤ (h.missing B t).card + n := by
  induction p with
  | stop => exact le_rfl
  | next e _ ih => exact (h.one_gain B e).trans (Nat.succ_le_succ ih)

variable [DecidableEq (D.OptionAt x)] {A B : D.Cut x}

theorem deficit (A B : D.Cut x) :
    h.missing B (h.place A) = B.val \ A.val := by
  ext a
  simp only [missing,mem_filter,mem_sdiff,h.identifies]

theorem no_shortcut {n : Nat} (p : Walk D (h.place A) (h.place B) n) :
    (B.val \ A.val).card ≤ n := by
  have z := h.lower B p
  simpa [h.deficit] using z

theorem lift_path {n : Nat} (p : Walk (D.front x).system A B n) :
    Walk D (h.place A) (h.place B) n := by
  induction p with
  | stop => exact .stop _
  | next e _ ih => exact .next (h.actual_neighbor.mp e) ih

/-- The sharp delay holds for the full signed dynamics, without fixing
the common past during propagation. No converse for different test classes. -/
theorem first_arrival [Fintype S] (aug : (D.front x).Augments)
    (same : (D.front x).Same A B) :
    (∀ n < (B.val \ A.val).card, D.pulse (h.place B) n (h.place A) = 0) ∧
    0 < D.pulse (h.place B) (B.val \ A.val).card (h.place A) := by
  have no : ∀ n < (B.val \ A.val).card, ¬Walk D (h.place A) (h.place B) n :=
    fun _ lt p => lt.not_ge (h.no_shortcut p)
  exact ⟨fun _ lt => silent h (fun _ le => no _ (lt_of_le_of_lt le lt)),
    first h (h.lift_path ((D.front x).geodesic ((D.front x).preserve aug) same)) no⟩

end
end Intrinsic.System.Laws
