import Balanced
import Rigidity

/-! The initial array is read from actual steps of the previous process.
All pairs occur. No complementary pairing is supplied. -/
open Finset Alternatives
namespace Return.Pairs
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α]

abbrev Cell (α : Type*) := {s : Finset α // s.card = 2}
abbrev history (α : Type*) := capacity α 1
abbrev initial (α : Type*) [DecidableEq α] : Matrix (Cell α) α ℝ :=
  Matrix.of fun s i => if i ∈ s.val then 1 else 0
def single (i : α) : (history α).State := ⟨{i},(history α).single _⟩
def full (s : Cell α) : (history α).State := ⟨s.val,s.property.le⟩

omit [Fintype α] in
theorem from_single (i : α) (s : Cell α) :
    (history α).system.step (single i) (full s) ↔ i ∈ s.val := by
  constructor
  · rintro ⟨j,_,h⟩
    change s.val = insert j {i} at h
    rw [h]; simp
  · obtain ⟨x,y,ne,h⟩ := card_eq_two.mp s.property
    rw [h]
    intro e
    rcases mem_insert.mp e with rfl|k
    · exact ⟨y,by simp [single,ne.symm],h.trans (pair_comm _ _)⟩
    · rw [mem_singleton.mp k]
      exact ⟨x,by simp [single,ne],h⟩

omit [Fintype α] in
theorem all_inputs (s : Cell α) (t : (history α).State)
    (p : (history α).system.step t (full s)) : ∃ i, t = single i := by
  obtain ⟨j,n,h⟩ := p
  have eq : (full s).val.card = 2 := s.property
  rw [h, card_insert_of_notMem n] at eq
  obtain ⟨i,g⟩ := card_eq_one.mp (show t.val.card = 1 by omega)
  exact ⟨i,Subtype.ext g⟩

theorem overlap (s t : Cell α) :
    ∑ j, initial α s j * initial α t j = ((s.val ∩ t.val).card : ℝ) := by
  simp
  rw [inter_comm]

theorem start (s t : Cell α) :
    response (initial α) s t = ((s.val ∩ t.val).card : ℝ) / 2 := by
  rw [entry,overlap]

open scoped Classical in
theorem bridge [Fintype (history α).State] (s t : Cell α) :
    2 * response (initial α) s t =
      ((history α).system.kernel (full s) (full t) : ℝ) := by
  let D := (history α).system
  have top : Intrinsic.System.count (D.Above (full s) (full t)) = 0 := by
    apply sum_eq_zero
    exact fun x _ => if_neg (fun e => Capacity.terminal (a := full s) s.property x e.1)
  have card : (s.val ∩ t.val).card =
      (univ.filter (D.Below (full s) (full t))).card := by
    apply card_bij (fun i _ => single i)
    · intro i m
      exact mem_filter.mpr ⟨mem_univ _,(from_single _ _).mpr (mem_inter.mp m).1,
        (from_single _ _).mpr (mem_inter.mp m).2⟩
    · intro i _ j _ eq
      have g : ({i} : Finset α) = {j} := congrArg Subtype.val eq
      simpa using g
    · intro x m
      have h := (mem_filter.mp m).2
      obtain ⟨i,rfl⟩ := all_inputs _ _ h.1
      exact ⟨i,mem_inter.mpr ⟨(from_single _ _).mp h.1,(from_single _ _).mp h.2⟩,rfl⟩
  change 2 * response _ _ _ = (D.kernel _ _ : ℝ)
  rw [start,Intrinsic.System.kernel,top,sub_zero,Intrinsic.System.count,sum_boole,← card]
  push_cast; ring

theorem row (s : Cell α) : ∑ j, initial α s j = 2 := by
  simp [initial,s.property]

theorem degree (j : α) :
    ∑ s, initial α s j = ((Fintype.card α - 1 : Nat) : ℝ) := by
  have size : (univ.filter fun s : Cell α => j ∈ s.val).card =
      (univ.erase j).card := by
    symm
    apply card_bij (fun i m => (⟨{i,j}, by simp [(mem_erase.mp m).1]⟩ : Cell α))
    · intro i m
      simp
    · intro i m k _ h
      have eq : ({i,j} : Finset α) = {k,j} := congrArg Subtype.val h
      have mem : i ∈ ({k,j} : Finset α) := by rw [← eq]; simp
      exact (mem_insert.mp mem).resolve_right (by simpa using (mem_erase.mp m).1)
    · intro s m
      have p := (mem_filter.mp m).2
      obtain ⟨i,e⟩ := card_eq_one.mp (show (s.val.erase j).card = 1 by
        rw [card_erase_of_mem p,s.property])
      have n : i ≠ j := by
        intro eq; subst i
        exact notMem_erase _ _ (e.symm ▸ mem_singleton_self _)
      refine ⟨i,mem_erase.mpr ⟨n,mem_univ _⟩,Subtype.ext ?_⟩
      change ({i,j} : Finset α) = _
      rw [pair_comm,← e,insert_erase p]
  simp only [initial,Matrix.of_apply,sum_boole,size,card_erase_of_mem (mem_univ j),card_univ]

theorem common {i j : α} (ne : i ≠ j) :
    ∑ s, initial α s i * initial α s j = 1 := by
  let z : Cell α := ⟨{i,j},by simp [ne]⟩
  rw [sum_eq_single_of_mem z (mem_univ _)]
  · simp [initial,z]
  · intro s _ n
    have h : ¬(i ∈ s.val ∧ j ∈ s.val) := by
      intro both
      exact n (Subtype.ext (eq_of_subset_of_card_le
        (show z.val ⊆ s.val from insert_subset both.1 (singleton_subset_iff.mpr both.2))
        (s.property.trans z.property.symm).le).symm)
    simp only [initial,Matrix.of_apply]
    by_cases p : i ∈ s.val
    · simp [show j ∉ s.val from fun e => h ⟨p,e⟩]
    · simp [p]

end
end Return.Pairs
