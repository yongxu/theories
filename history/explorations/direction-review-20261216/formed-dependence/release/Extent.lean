import Prepare
import Criterion

namespace Release
open Matrix Equiv
noncomputable section
variable {I V : Type*} [DecidableEq I] [DecidableEq V] {s t : Net I V} {n : Nat}

/-- For a normalized linear rule of two inputs, forgetting which endpoint
was listed first selects the sum. Keeping orientation permits other rules. -/
theorem unordered (a b : ℝ) :
    ((∀ x y : ℝ, a*x + b*y = a*y + b*x) ∧ a = 1) ↔ a = 1 ∧ b = 1 := by
  constructor
  · rintro ⟨h,rfl⟩; exact ⟨rfl,by linarith [h 0 1]⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨fun x y => by ring,rfl⟩

theorem Run.invariant {X : Type*} (r : Run s n t) (f : V → X) :
    Respects t f ↔ Respects s f := by
  refine ⟨?_,r.respects⟩
  induction r with
  | start => exact id
  | @step n t path i j ih =>
    intro h
    apply ih
    have atJ : f (t j).1 = f (t j).2 := by
      have e := h j
      by_cases m : j = i
      · subst j; simpa [op] using e.symm
      · rwa [away _ m] at e
    have keep (x : V) : f (op t j x) = f x := by
      simp only [op,swap_apply_def]
      split
      · next a => rw [a,atJ]
      · split
        · next a => rw [a,atJ]
        · rfl
    intro k
    have e := h k
    by_cases m : k = i
    · subst k
      rw [here] at e
      exact (keep _).symm.trans (e.trans (keep _))
    · rwa [away _ m] at e

/-- An oriented difference never wakes a silent preparation. -/
theorem difference (r : Run s n t) (u : V → ℝ) :
    (∀ k, u (s k).1 - u (s k).2 = 0) ↔ (∀ k, u (t k).1 - u (t k).2 = 0) := by
  simp only [sub_eq_zero]
  exact (r.invariant u).symm

theorem constant {X : Type*} (all : AllPairs s) (r : Run s n t) {f : V → X}
    (p : Respects t f) (x y : V) : f x = f y := by
  by_cases e : x = y
  · rw [e]
  obtain ⟨i,g⟩ := all x y e
  have h := (r.invariant f).mp p i
  rcases g with g|g
  · rw [g] at h; exact h
  · rw [g] at h; exact h.symm

theorem product {u v : V → ℝ} (all : AllPairs s) (r : Run s n t)
    (pu : BalancedAt t u) (pv : BalancedAt t v) (x y : V) : u x * v x = u y * v y := by
  refine constant all r (f := fun z => u z * v z) ?_ x y
  intro k
  simp only [eq_neg_of_add_eq_zero_left (pu k), eq_neg_of_add_eq_zero_left (pv k),neg_mul_neg]

/-- Starting with the full layer, the null inputs of *any* reachable table
can have at most one independent direction. -/
theorem proportional {u v : V → ℝ} (all : AllPairs s) (r : Run s n t)
    (pu : BalancedAt t u) (pv : BalancedAt t v) {x : V} (nonzero : u x ≠ 0) :
    v = (v x / u x) • u := by
  funext y
  have a := product all r pu pu x y
  have b := product all r pu pv x y
  have nz : u y ≠ 0 := fun e => mul_ne_zero nonzero nonzero (a.trans (by rw [e,zero_mul]))
  simp only [Pi.smul_apply,smul_eq_mul]
  apply mul_left_cancel₀ nz
  rw [← b,mul_left_comm,mul_comm (v x / u x),← a,mul_assoc,
    mul_div_cancel₀ _ nonzero]

variable [Fintype V]

/-- Strict gain on a reachable table uses up the only possible null
direction. A second strict gain requires a prior loss. -/
theorem opens (all : AllPairs s) (v : Valid s) (r : Run s n t) {i j : I}
    (gain : More (table t) (table (meet t i j))) {u : V → ℝ}
    (p : BalancedAt (meet t i j) u) : u = 0 := by
  obtain ⟨_,w,h,nz⟩ := (criterion (r.valid v) i j).mp gain
  have z : BalancedAt t u := by
    intro k
    by_cases e : k = i
    · subst k
      by_contra off
      have old := (more_iff (only t i j)).mp gain
      apply old.2
      apply lone (u := u)
      · rw [read _ (r.valid v)]; exact off
      · intro l ne
        rw [only t i j u l ne,dark ((r.valid v).meet_valid i j) p]; rfl
    · have q := p k
      rwa [away _ e] at q
  have e := proportional all r h z (endpoint h nz)
  let a := u (t i).1 / w (t i).1
  have f : a = 0 := by
    have q := p i
    change u = a • w at e
    rw [e] at q
    simp only [Pi.smul_apply,smul_eq_mul,← mul_add] at q
    exact (mul_eq_zero.mp q).resolve_right nz
  change u = a • w at e
  rwa [f,zero_smul] at e

end
end Release
