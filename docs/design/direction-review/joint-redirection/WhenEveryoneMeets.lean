import FromInvitations
import SplitValues

/-! Proofs of exhaustion from an actual division history. No fairness
condition on an infinite suffix is needed for this direction. -/
set_option autoImplicit false
namespace Division.Return.Amount
open Finset JointDecision.Field

variable {I K : Type} [Fintype K] [DecidableEq I] {s : ℕ → I}
    {t : Stock I K} {m b : I} {v : Values I}

def firstTie (m b : I) (v : Values I) (s : ℕ → I) (n : ℕ) :=
  (∑ i ∈ seen m b s n, v i) = 0 ∧ ∀ k, k < n → (∑ i ∈ seen m b s k, v i) ≠ 0

theorem vanishes (h : Hub t m) (bm : b ≠ m) (nz : v m ≠ 0) {n : ℕ}
    (tie : firstTie m b v s n) :
    let r := starts t m b v
    (∀ k, k < n → value (run r s k) ≠ 0) ∧
    value (run r s n) = 0 ∧
    (∀ k, n ≤ k → run r s k = run r s n) ∧
    (∀ i, attempt (run r s n) i = run r s n) ∧
    Hub (run r s n).stock (run r s n).holder := by
  let r := landed t m b v
  have his : History r m := ⟨t,b,v,h,bm,rfl⟩
  have eq (j : ℕ) : value (r.run s j) = ∑ i ∈ seen m b s j, v i := (invited h bm v s j).1.2.1
  have ok (j : ℕ) (lt : j < n) : value (r.run s j) ≠ 0 := by rw [eq];exact tie.2 j lt
  have zero : value (r.run s n) = 0 := (eq n).trans tie.1
  have terminal : ∀ k, n ≤ k → run (charged r) s k = charged (r.run s n) :=
    afterEmpty his n ok zero
  have still : Hub (r.run s n).stock (r.run s n).holder := by
    obtain ⟨_,a,b',_,g,ne,e⟩ := his.reached s n
    rw [e];exact g.moves ne
  dsimp only
  rw [first (h.forward bm) nz]
  refine ⟨fun k lt => ?_,?_,?_,?_,?_⟩
  · rw [beforeEmpty his s k (fun j lower => ok j (by omega))]
    exact ok k lt
  · rw [terminal n le_rfl];exact zero
  · intro k le; rw [terminal k le,terminal n le_rfl]
  · intro i;rw [terminal n le_rfl];exact empty _ _ zero
  · rw [terminal n le_rfl];exact still

theorem seenIff (m b : I) (s : ℕ → I) (n : ℕ) (i : I) :
    i ∈ seen m b s n ↔ i = m ∨ i = b ∨ ∃ k, k < n ∧ s k = i := by
  induction n with
  | zero => simp [seen]
  | succ n ih =>
    rw [seen,mem_insert,ih]
    constructor
    · rintro (e|e|e|⟨k,l,g⟩)
      · exact .inr (.inr ⟨n,by omega,e.symm⟩)
      · exact .inl e
      · exact .inr (.inl e)
      · exact .inr (.inr ⟨k,by omega,g⟩)
    · rintro (e|e|⟨k,l,g⟩)
      · exact .inr (.inl e)
      · exact .inr (.inr (.inl e))
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with a|a
      · subst k;exact .inl g.symm
      · exact .inr (.inr (.inr ⟨k,a,g⟩))

omit [Fintype K] in
theorem byLast [Fintype I] (fromZero : Distributed t v) (m b : I) {n : ℕ}
    (all : ∀ i, i ≠ m → i ≠ b → ∃ k, k < n ∧ s k = i) :
    ∃ j, j ≤ n ∧ firstTie m b v s j := by
  classical
  have full : seen m b s n = univ := by
    ext i
    simp only [seenIff,mem_univ,iff_true]
    by_cases e : i = m
    · exact .inl e
    by_cases f : i = b
    · exact .inr (.inl f)
    exact .inr (.inr (all i e f))
  have z : ∑ i ∈ seen m b s n, v i = 0 := by rw [full];exact (origin.mp fromZero).2
  have e : ∃ j, ∑ i ∈ seen m b s j, v i = 0 := ⟨n,z⟩
  exact ⟨Nat.find e,Nat.find_min' e z,Nat.find_spec e,fun _ l => Nat.find_min e l⟩

end Division.Return.Amount
