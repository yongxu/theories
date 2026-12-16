import Still

/-! The growth count and the iteration count of a signal are different.
No claim of physical time or a positive probability measure. -/
open Finset Alternatives.Family
namespace Intrinsic.System
noncomputable section
open scoped Classical
variable {S : Type*} [Fintype S] {D : System S}

local instance finiteEvents (D : System S) : Fintype D.Event := by
  unfold Event
  infer_instance

def age (D : System S) (s : S) := (univ.filter (D.Present s)).card

theorem Laws.start (h : D.Laws) : D.age D.root = 0 := by
  have n : ∀ e, ¬D.Present D.root e := h.presentation.empty
  simp [age,n]

theorem Laws.tick (h : D.Laws) {s t : S} (p : D.step s t) :
    D.age t = D.age s + 1 := by
  obtain ⟨e,n,g⟩ := (h.step_iff_adds _ _).mp p
  have eq : univ.filter (D.Present t) = insert e (univ.filter (D.Present s)) := by
    ext a
    simp only [mem_filter,mem_univ,true_and,mem_insert,g,or_comm]
  unfold age
  rw [eq,card_insert_of_notMem (by simp [n])]

theorem Laws.clock_unique (h : D.Laws) (clock : S → Nat) (start : clock D.root = 0)
    (tick : ∀ s t, D.step s t → clock t = clock s + 1) (s : S) : clock s = D.age s := by
  induction h.rooted s with
  | refl => exact start.trans h.start.symm
  | tail _ e ih => rw [tick _ _ e,h.tick e,ih]

theorem Laws.equal_age (h : D.Laws) {s t : S} {n : Nat} (p : Walk D s t n) :
    D.age s = D.age t := by
  induction p with
  | stop => rfl
  | next e _ ih =>
    obtain ⟨_,p,q⟩ := e.2.1
    exact (h.tick p).trans ((h.tick q).symm.trans ih)

theorem Laws.no_crossing (h : D.Laws) {s t : S} (different : D.age s ≠ D.age t)
    (n : Nat) : D.pulse t n s = 0 :=
  silent h (fun _ _ path => different (h.equal_age path))

/-- The projection onto any stationary signed pattern is conserved,
including for a superposition of disturbances elsewhere. -/
theorem reciprocal (D : System S) (x y : S) : D.kernel x y = D.kernel y x := by
  have b : D.Below x y = D.Below y x := funext fun _ => propext and_comm
  have a : D.Above x y = D.Above y x := funext fun _ => propext and_comm
  rw [kernel,kernel,b,a]

def overlap (u v : S → ℤ) := ∑ x, u x * v x

theorem conserved {u : S → ℤ} (fixed : D.evolve u = u) (v : S → ℤ) :
    overlap u (D.evolve v) = overlap u v := by
  have adj : overlap u (D.evolve v) = overlap (D.evolve u) v := by
    simp only [overlap,evolve,mul_add,add_mul,sum_add_distrib,mul_sum,sum_mul]
    congr 1
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [D.reciprocal i j,mul_assoc,mul_left_comm]
  exact adj.trans (by rw [fixed])

theorem not_from_zero_overlap {u : S → ℤ} (fixed : D.evolve u = u)
    (nonzero : ∃ x, u x ≠ 0) (v : S → ℤ) (zero : overlap u v = 0) (n : Nat) :
    (D.evolve^[n]) v ≠ u := by
  have invariant : overlap u ((D.evolve^[n]) v) = 0 := by
    induction n with
    | zero => exact zero
    | succ n ih => rw [Function.iterate_succ_apply',conserved fixed,ih]
  have positive : 0 < overlap u u := by
    obtain ⟨x,m⟩ := nonzero
    apply (sum_pos_iff_of_nonneg (fun y _ => mul_self_nonneg (u y))).mpr
    exact ⟨x,mem_univ _,mul_self_pos.mpr m⟩
  intro eq
  rw [eq] at invariant
  exact positive.ne' invariant

end
end Intrinsic.System
