import LocalPulse
import Mathlib.Algebra.Order.Ring.Int

/-! One occurrence divides. Option introduces one new occurrence and at
most one active new component. No edge is specified. -/
namespace Division
variable {I K : Type} {s : Stock I K} {t : Stock (Option I) (Option K)} {p : I}

def extend (u : K → ℤ) : Option K → ℤ
  | none => 0
  | some k => u k

structure Balance (s : Stock I K) (p : I) (t : Stock (Option I) (Option K)) : Prop where
  away : ∀ i, i ≠ p → t (some i) = extend (s i)
  balance : ∀ k, t none k + t (some p) k = extend (s p) k

structure Event (s : Stock I K) (p : I) (t : Stock (Option I) (Option K)) : Prop
    extends Balance s p t where
  share : ∀ k, 0 ≤ t none (some k) * t (some p) (some k)

structure Split (s : Stock I K) (p : I) (t : Stock (Option I) (Option K)) : Prop
    extends Balance s p t where
  exclusive : ∀ k, t none (some k) = 0 ∨ t (some p) (some k) = 0

/-- A pure division using only old components cannot couple the children. -/
theorem old_only [Fintype K] {u v : K → ℤ} (ex : ∀ k, u k = 0 ∨ v k = 0) :
    gain u v = 0 := by
  unfold gain
  rw [Finset.sum_eq_zero (fun i _ => mul_eq_zero.mpr (ex i)),neg_zero]

def shared [Fintype K] (t : Stock (Option I) (Option K)) (p : I) :=
  ∑ k : K, t none (some k) * t (some p) (some k)

theorem Balance.coupling [Fintype K] (h : Balance s p t) :
    gain (t none) (t (some p)) = (t none none)^2 - shared t p := by
  have e := h.balance none
  rw [extend] at e
  have b : t (some p) none = - t none none := by omega
  rw [gain,Fintype.sum_option,b,shared]; ring

theorem Balance.criterion [Fintype K] (h : Balance s p t) :
    Meets t none (some p) ↔ (t none none)^2 ≠ shared t p := by
  simp [Meets,h.coupling,sub_eq_zero]

theorem Split.event (h : Split s p t) : Event s p t := by
  refine ⟨h.toBalance,fun k => ?_⟩
  exact (mul_eq_zero.mpr (h.exclusive k)).ge

theorem Event.rigid (h : Event s p t) (small : ∀ k, -1 ≤ s p k ∧ s p k ≤ 1) :
    Split s p t := by
  refine ⟨h.toBalance,fun k => ?_⟩
  have e := h.balance (some k)
  rw [extend] at e
  have b := small k
  rcases mul_nonneg_iff.mp (h.share k) with a|a <;> omega

theorem Event.no_import (h : Event s p t) {k : K} (z : s p k = 0) :
    t none (some k) = 0 ∧ t (some p) (some k) = 0 := by
  have e := h.balance (some k)
  rw [extend,z] at e
  rcases mul_nonneg_iff.mp (h.share k) with a|a <;> omega

theorem Split.siblings [Fintype K] (h : Split s p t) :
    gain (t none) (t (some p)) = (t none none)^2 := by
  have z : shared t p = 0 := Finset.sum_eq_zero fun i _ => mul_eq_zero.mpr (h.exclusive i)
  rw [h.coupling,z,sub_zero]

theorem Split.born [Fintype K] (h : Split s p t) :
    Meets t none (some p) ↔ t none none ≠ 0 := by
  simp [Meets,h.siblings]

theorem Balance.old [Fintype K] (h : Balance s p t) {i j : I} (a : i ≠ p) (b : j ≠ p) :
    gain (t (some i)) (t (some j)) = gain (s i) (s j) := by
  rw [h.away i a,h.away j b,gain,Fintype.sum_option]
  simp [extend,gain]

theorem Balance.conservation [Fintype K] (h : Balance s p t) {i : I} (off : i ≠ p) :
    gain (t none) (t (some i)) + gain (t (some p)) (t (some i)) = gain (s p) (s i) := by
  rw [h.away i off,gain,gain,← neg_add,← Finset.sum_add_distrib]
  simp only [← add_mul,h.balance]
  rw [Fintype.sum_option]
  simp [extend,gain]

variable [DecidableEq I]

def divide (s : Stock I K) (p : I) (take : K → Bool) (c : ℤ) :
    Stock (Option I) (Option K)
  | none, none => c
  | some i, none => if i = p then -c else 0
  | none, some k => if take k then s p k else 0
  | some i, some k => if i = p ∧ take k then 0 else s i k

theorem division (s : Stock I K) (p : I) (take : K → Bool) (c : ℤ) :
    Split s p (divide s p take c) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i ne
    funext k; cases k <;> simp [divide,extend,ne]
  · rintro (_|k)
    · simp [divide,extend]
    · cases e : take k <;> simp [divide,extend,e]
  · intro k; cases e : take k <;> simp [divide,e]

/-- The construction exhausts the equations, including silent divisions. -/
theorem Split.form (h : Split s p t) :
    ∃ take, t = divide s p take (t none none) := by
  let take := fun k : K => decide (t none (some k) ≠ 0)
  refine ⟨take,?_⟩
  funext i k
  have b := h.balance k
  cases i with
  | none =>
    cases k with
    | none => rfl
    | some k =>
      rw [extend] at b
      rcases h.exclusive k with a|a
      · simp [divide,take,a]
      · have e : t none (some k) = s p k := by omega
        by_cases z : t none (some k) = 0
        · simp [divide,take,z]
        · simp only [divide,take,decide_eq_true_eq,if_pos z]; exact e
  | some i =>
    by_cases e : i = p
    · subst i; cases k with
      | none =>
        rw [extend] at b
        simp only [divide,if_true]; omega
      | some k =>
        rw [extend] at b
        by_cases z : t none (some k) = 0
        · simp [divide,take,z]; omega
        · have a := (h.exclusive k).resolve_left z
          simp [divide,take,z,a]
    · rw [h.away i e]; cases k <;> simp [extend,divide,e]

def seed : Stock Unit Empty := fun _ x => nomatch x

inductive Grown : {I K : Type} → Stock I K → Prop
  | start : Grown seed
  | divide {I K : Type} {s : Stock I K} {t : Stock (Option I) (Option K)} {p : I} :
      Grown s → Split s p t → Grown t

inductive Formed : {I K : Type} → Stock I K → Prop
  | start : Formed seed
  | next {I K : Type} {s : Stock I K} {t : Stock (Option I) (Option K)} {p : I} :
      Formed s → Event s p t → Formed t

omit [DecidableEq I] in
theorem Grown.formed (g : Grown s) : Formed s := by
  induction g with
  | start => exact .start
  | divide _ h ih => exact .next ih h.event

theorem first (h : Event seed () t') :
    Meets t' none (some ()) ↔ t' none ≠ (fun _ => 0) := by
  rw [(h.rigid (fun k => nomatch k)).born]
  apply not_congr
  constructor
  · intro e; funext k; cases k with
    | none => exact e
    | some k => nomatch k
  · intro e; exact congrFun e _

end Division
