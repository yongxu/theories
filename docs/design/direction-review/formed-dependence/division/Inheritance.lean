import PartitionLaw
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! An old contact cannot be duplicated or created by reallocating old
components. The key invariant is proved only for reachable stocks. -/
namespace Division
variable {I K : Type} {s : Stock I K} {t : Stock (Option I) (Option K)} {p : I}

structure Thin (u v : K → ℤ) : Prop where
  sign : ∀ k, u k * v k ≤ 0
  unique : ∀ k l, u k * v k ≠ 0 → u l * v l ≠ 0 → k = l

variable {u v : K → ℤ}

theorem Thin.rev (h : Thin u v) : Thin v u := by
  constructor
  · intro k; rw [mul_comm]; exact h.sign k
  · intro k l; rw [mul_comm (v k),mul_comm (v l)]; exact h.unique k l

theorem Thin.inheritLeft (h : Thin u v) {w : Option K → ℤ}
    (sub : ∀ k, w (some k) ≠ 0 → w (some k) = u k) : Thin w (extend v) := by
  have eq (i : Option K) (nz : w i * extend v i ≠ 0) :
      ∃ k, i = some k ∧ u k * v k ≠ 0 := by
    cases i with
    | none => simp [extend] at nz
    | some k =>
      refine ⟨k,rfl,?_⟩
      rwa [sub k (left_ne_zero_of_mul nz)] at nz
  constructor
  · rintro (_|k)
    · simp [extend]
    · by_cases e : w (some k) = 0
      · simp [e]
      · rw [sub k e]; exact h.sign k
  · intro i j x y
    obtain ⟨k,rfl,a⟩ := eq i x
    obtain ⟨l,rfl,b⟩ := eq j y
    rw [h.unique k l a b]

theorem Split.child (h : Split s p t) (i : Option I) (e : i = none ∨ i = some p)
    (k : K) (nz : t i (some k) ≠ 0) : t i (some k) = s p k := by
  have b := h.balance (some k)
  rw [extend] at b
  rcases e with rfl|rfl
  · rw [(h.exclusive k).resolve_left nz,add_zero] at b; exact b
  · rw [(h.exclusive k).resolve_right nz,zero_add] at b; exact b

theorem Split.family (h : Split s p t) : Thin (t none) (t (some p)) := by
  have z (k : K) : t none (some k) * t (some p) (some k) = 0 :=
    mul_eq_zero.mpr (h.exclusive k)
  constructor
  · rintro (_|k)
    · have e := h.balance none
      rw [extend] at e
      rw [show t (some p) none = -t none none by omega,mul_neg,← pow_two]
      exact neg_nonpos.mpr (sq_nonneg _)
    · exact (z k).le
  · rintro (_|i) (_|j) <;> simp [z]

theorem Grown.thin (g : Grown s) {i j : I} (ne : i ≠ j) : Thin (s i) (s j) := by
  induction g with
  | start => exact False.elim (ne (Subsingleton.elim _ _))
  | @divide I K s t p _ h ih =>
    have a (i : Option I) (e : i = none ∨ i = some p) (j : I) (q : j ≠ p) :
        Thin (t i) (t (some j)) := by
      rw [h.away j q]
      exact (ih q.symm).inheritLeft (h.child i e)
    match i,j with
    | none,none => exact False.elim (ne rfl)
    | none,some j =>
      by_cases e : j = p
      · subst j; exact h.family
      · exact a _ (Or.inl rfl) j e
    | some i,none =>
      by_cases e : i = p
      · subst i; exact h.family.rev
      · exact (a _ (Or.inl rfl) i e).rev
    | some i,some j =>
      have d : i ≠ j := fun e => ne (congrArg some e)
      by_cases e : i = p
      · subst i; exact a _ (Or.inr rfl) _ d.symm
      by_cases b : j = p
      · subst j; exact (a _ (Or.inr rfl) _ d).rev
      rw [h.away i e,h.away j b]
      exact (ih d).inheritLeft (fun _ _ => rfl)

variable [Fintype K]

theorem Grown.positive (g : Grown s) {i j : I} (m : Meets s i j) : 0 < gain (s i) (s j) := by
  have h : 0 ≤ gain (s i) (s j) :=
    neg_nonneg.mpr (Finset.sum_nonpos fun k _ => (g.thin m.1).sign k)
  exact lt_of_le_of_ne h (Ne.symm m.2)

theorem witness (e : gain u v ≠ 0) : ∃ k, u k * v k ≠ 0 := by
  by_contra bad
  push Not at bad
  exact e (by simp [gain,bad])

theorem Split.exactly (h : Split s p t) (g : Grown s) {i : I} (off : i ≠ p) :
    let a := gain (t none) (t (some i))
    let b := gain (t (some p)) (t (some i))
    let c := gain (s p) (s i)
    (a = c ∧ b = 0) ∨ (a = 0 ∧ b = c) := by
  have law := h.conservation off
  dsimp
  by_cases a : gain (t none) (t (some i)) = 0
  · right; rw [a,zero_add] at law; exact ⟨a,law⟩
  have pick (j : Option I) (e : j = none ∨ j = some p)
      (nz : gain (t j) (t (some i)) ≠ 0) :
      ∃ k, t j (some k) ≠ 0 ∧ s p k * s i k ≠ 0 := by
    rw [h.away i off] at nz
    obtain ⟨_|k,q⟩ := witness nz
    · simp [extend] at q
    · have nn := left_ne_zero_of_mul q
      exact ⟨k,nn,by rwa [h.child _ e k nn] at q⟩
  have b : gain (t (some p)) (t (some i)) = 0 := by
    by_contra nz
    obtain ⟨k,n,m⟩ := pick _ (Or.inl rfl) a
    obtain ⟨l,q,r⟩ := pick _ (Or.inr rfl) nz
    have same := (g.thin off.symm).unique k l m r
    subst l
    exact q ((h.exclusive k).resolve_left n)
  rw [b,add_zero] at law
  exact Or.inl ⟨law,b⟩

end Division
