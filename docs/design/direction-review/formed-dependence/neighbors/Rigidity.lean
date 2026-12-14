import Origin

/-! On a terminal layer the commutator reduces to a Gram matrix.
This prevents formation of a fixed pattern from any other data on the layer,
not merely from an initially vanishing projection. -/
open Finset
namespace Intrinsic.System
noncomputable section
open scoped Classical

variable {S : Type*} [Fintype S] (D : System S)

def incoming (v : S → ℤ) (x : S) := ∑ y, if D.step x y then v y else 0
def Terminal (D : System S) (a : S) := ∀ t, ¬D.step a t

theorem at_end (v : S → ℤ) {a : S} (endpt : D.Terminal a) :
    D.evolve v a = v a + ∑ x, if D.step x a then D.incoming v x else 0 := by
  have top (y : S) : count (D.Above a y) = 0 := by
    apply sum_eq_zero
    exact fun x _ => if_neg (fun p => endpt _ p.1)
  simp only [evolve,kernel,top,sub_zero]
  congr 1
  simp only [count,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases e : D.step x a
  · simp only [Below,e,true_and,if_true,ite_mul,one_mul,zero_mul,incoming]
  · simp [Below,e]

theorem energy {v : S → ℤ} (support : ∀ a, v a ≠ 0 → D.Terminal a) :
    overlap v (D.evolve v) = overlap v v + overlap (D.incoming v) (D.incoming v) := by
  have term (a : S) : v a * D.evolve v a =
      v a * v a + ∑ x, (if D.step x a then v a else 0) * D.incoming v x := by
    by_cases z : v a = 0
    · simp [z]
    rw [D.at_end v (support a z),mul_add,mul_sum]
    simp only [mul_ite,ite_mul,mul_zero,zero_mul]
  unfold overlap
  simp only [term,sum_add_distrib]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_mul]
  rfl

/-- T is any terminal layer closed under sharing a direct predecessor. -/
structure Last (D : System S) (T : S → Prop) : Prop where
  terminal : ∀ a, T a → D.Terminal a
  whole : ∀ a b x, T a → D.step x a → D.step x b → T b

variable {D} {T : S → Prop}

theorem Last.reflect (l : D.Last T) {u v : S → ℤ}
    (eq : ∀ a, T a → D.evolve u a = D.evolve v a) {a : S} (ha : T a) : u a = v a := by
  let w := fun x => if T x then u x - v x else 0
  have support (x : S) (n : w x ≠ 0) : D.Terminal x :=
    l.terminal x (by by_contra off; exact n (if_neg off))
  have z (x : S) (tx : T x) : D.evolve w x = 0 := by
    have e := eq x tx
    have endpt := l.terminal x tx
    rw [D.at_end _ endpt,D.at_end _ endpt] at e
    rw [D.at_end _ endpt]
    have split (b : S) :
        (if D.step b x then D.incoming w b else 0) =
          (if D.step b x then D.incoming u b else 0) -
          (if D.step b x then D.incoming v b else 0) := by
      by_cases step : D.step b x
      · simp only [step,if_true,incoming,← sum_sub_distrib]
        apply sum_congr rfl
        intro y _
        by_cases t : D.step b y
        · simp [w,t,l.whole x y b tx step t]
        · simp [t]
      · simp [step]
    simp only [split,sum_sub_distrib]
    rw [show w x = u x - v x from if_pos tx]
    omega
  have zero : overlap w (D.evolve w) = 0 := by
    apply sum_eq_zero
    intro x _
    by_cases t : T x
    · rw [z x t,mul_zero]
    · simp [w,t]
  rw [D.energy support] at zero
  have nonneg : 0 ≤ overlap (D.incoming w) (D.incoming w) :=
    sum_nonneg (fun x _ => mul_self_nonneg _)
  by_contra ne
  have pos : 0 < overlap w w := by
    apply (sum_pos_iff_of_nonneg (fun x _ => mul_self_nonneg (w x))).mpr
    exact ⟨a,mem_univ _,mul_self_pos.mpr (by rw [show w a = u a - v a from if_pos ha]; exact sub_ne_zero.mpr ne)⟩
  exact (add_pos_of_pos_of_nonneg pos nonneg).ne' zero

theorem Last.rigid (l : D.Last T) {u : S → ℤ} (fixed : D.evolve u = u)
    (v : S → ℤ) (n : Nat) (hit : ∀ a, T a → (D.evolve^[n]) v a = u a) :
    ∀ a, T a → v a = u a := by
  induction n with
  | zero => exact hit
  | succ n ih =>
    apply ih
    intro a ha
    apply l.reflect _ ha
    intro x tx
    rw [fixed, ← Function.iterate_succ_apply' D.evolve n v]
    exact hit x tx

end
end Intrinsic.System

namespace Alternatives.Capacity
variable {α : Type*} [DecidableEq α] {k : Nat}

theorem last : (capacity α k).system.Last (fun a => a.val.card = k+1) := by
  refine ⟨fun _ p => terminal p,?_⟩
  rintro a b x m ⟨i,n,e⟩ ⟨j,q,g⟩
  rw [e,card_insert_of_notMem n] at m
  rwa [g,card_insert_of_notMem q]

end Alternatives.Capacity
