import Echo

/-! Zero padding and separate relabellings of rows and columns commute
with the whole nonlinear dynamics. They also preserve all exact path
lengths, including same-row tests. -/
namespace Pulse
noncomputable section
open Matrix Return Finset

structure Padding {I J A B : Type*} (r : I → A) (c : J → B)
    (X : Matrix I J ℝ) (Y : Matrix A B ℝ) : Prop where
  row : Function.Injective r
  col : Function.Injective c
  matched : ∀ i j, Y (r i) (c j) = X i j
  off_row : ∀ a, a ∉ Set.range r → ∀ b, Y a b = 0
  off_col : ∀ b, b ∉ Set.range c → ∀ a, Y a b = 0

namespace Padding
variable {I J K A B C : Type*} {r : I → A} {c : J → B} {d : K → C}
  {X X' : Matrix I J ℝ} {Y Y' : Matrix A B ℝ}

theorem flip (p : Padding r c X Y) : Padding c r Xᵀ Yᵀ :=
  ⟨p.col,p.row,fun j i => p.matched i j,p.off_col,p.off_row⟩

theorem times (p : Padding r c X Y) (t : ℝ) : Padding r c (t • X) (t • Y) := by
  exact ⟨p.row,p.col,fun i j => by simp [p.matched],
    fun a h b => by simp [p.off_row a h],fun b h a => by simp [p.off_col b h]⟩

theorem sub (p : Padding r c X Y) (q : Padding r c X' Y') :
    Padding r c (X-X') (Y-Y') :=
  ⟨p.row,p.col,fun i j => by simp [p.matched,q.matched],
    fun a h b => by simp [p.off_row a h,q.off_row a h],
    fun b h a => by simp [p.off_col b h,q.off_col b h]⟩

theorem product [Fintype J] [Fintype B] (p : Padding r c X Y)
    {D : Matrix J K ℝ} {E : Matrix B C ℝ} (q : Padding c d D E) :
    Padding r d (X * D) (Y * E) := by
  refine ⟨p.row,q.col,fun i k => ?_,fun a h b => ?_,fun b h a => ?_⟩
  · rw [Matrix.mul_apply,Matrix.mul_apply]
    exact (Fintype.sum_of_injective c p.col _ _ (fun y hy => by simp [p.off_col y hy])
      (fun j => by simp [p.matched,q.matched])).symm
  · simp [Matrix.mul_apply,p.off_row a h]
  · simp [Matrix.mul_apply,q.off_col b h]

theorem response_map [Fintype J] [Fintype B] (p : Padding r c X Y) :
    Padding r r (response X) (response Y) := (p.product p.flip).times _

variable [Fintype I] [Fintype J] [Fintype A] [Fintype B]

theorem next (p : Padding r c X Y) : Padding r c (update X) (update Y) :=
  (p.times _).sub ((p.response_map.product p).times _)

theorem rounds (p : Padding r c X Y) (n : ℕ) :
    Padding r c (update^[n] X) (update^[n] Y) := by
  induction n with
  | zero => exact p
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ih.next

variable [DecidableEq I] [DecidableEq A]

omit [Fintype I] [Fintype J] [Fintype A] [Fintype B] in
theorem deleted (p : Padding r c X Y) (i : I) :
    Padding r c (Return.erase X i) (Return.erase Y (r i)) :=
  ⟨p.row,p.col,fun u v => by simp [Return.erase,p.row.eq_iff,p.matched],
    fun a h b => by simp [Return.erase,p.off_row a h],
    fun b h a => by simp [Return.erase,p.off_col b h]⟩

theorem acts (p : Padding r c X Y) (i k : I) : Acts Y (r k) (r i) ↔ Acts X k i := by
  constructor
  · rintro ⟨b,h⟩
    by_cases m : b ∈ Set.range c
    · obtain ⟨j,rfl⟩ := m
      exact ⟨j,by simpa only [(p.deleted k).next.matched,p.next.matched] using h⟩
    · exact (h (((p.deleted k).next.off_col b m _).trans (p.next.off_col b m _).symm)).elim
  · rintro ⟨j,h⟩
    exact ⟨c j,by simpa only [(p.deleted k).next.matched,p.next.matched] using h⟩

theorem route (p : Padding r c X Y) (n : ℕ) (i k : I) :
    Route Y n (r i) (r k) ↔ Route X n i k := by
  induction n generalizing k with
  | zero => exact p.row.eq_iff
  | succ n ih =>
    constructor
    · rintro ⟨a,h,act⟩
      have m : a ∈ Set.range r := by
        by_contra bad
        have ne : a ≠ r k := fun eq => bad ⟨_,eq.symm⟩
        exact (acts_iff _ ne).mp act (p.response_map.off_row _ bad _)
      obtain ⟨j,rfl⟩ := m
      exact ⟨j,(ih _).mp h,(p.acts _ _).mp act⟩
    · rintro ⟨j,h,b⟩
      exact ⟨r j,(ih _).mpr h,(p.acts _ _).mpr b⟩

theorem echo_map [DecidableEq J] [DecidableEq B] (p : Padding r c X Y)
    {j : J} (h : ∀ k, X k j = 0) (i : I) (n : ℕ) :
    echo Y (r i) (c j) n = echo X i j n := by
  have off (a : A) : Y a (c j) = 0 := by
    by_cases m : a ∈ Set.range r
    · obtain ⟨k,rfl⟩ := m
      exact (p.matched k j).trans (h k)
    · exact p.off_row a m _
  rw [reads off,reads h,(p.rounds n).response_map.matched]

end Padding
end
end Pulse
