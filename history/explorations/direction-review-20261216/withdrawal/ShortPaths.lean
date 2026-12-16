import InquiryCost
import Revocable

/-! Count syntactic outputs, including any inconsistent reply paths.
Every realized output is included. One short realized path reduces
the capacity left for other answers in a bounded binary inquiry. -/
namespace ShortPaths

open EncounterEntry Finset

def outputs : Nat → Tree → Finset Nat
  | _, .stop a => {a}
  | 0, .ask _ _ => ∅
  | k+1, .ask _ next => outputs k (next false) ∪ outputs k (next true)

theorem covered (o : Oracle) (k : Nat) (t : Tree) (h : cost o t ≤ k) :
    runTree o t ∈ outputs k t := by
  induction t generalizing k with
  | stop a => simp [runTree,outputs]
  | ask p next ih =>
    cases k with
    | zero => simp [cost] at h
    | succ k =>
      rw [cost,Nat.succ_le_succ_iff] at h
      rw [outputs,runTree,mem_union]
      have yes := ih (o p) k h
      cases b : o p <;> rw [b] at yes
      · exact Or.inl yes
      · exact Or.inr yes

theorem atMost (k : Nat) (t : Tree) : (outputs k t).card ≤ 2^k := by
  induction t generalizing k with
  | stop a => simpa [outputs] using (Nat.one_le_two_pow (n := k))
  | ask p next ih =>
    cases k with
    | zero => simp [outputs]
    | succ k =>
      rw [outputs,pow_succ]
      exact le_trans (card_union_le _ _) (by have := ih true k; have := ih false k; omega)

/-- A reply after at most r questions consumes one prefix among the
potential paths of length k. It displaces at least 2^(k-r)-1 answers. -/
theorem short (o : Oracle) (k r : Nat) (t : Tree) (time : cost o t ≤ r) (fits : r ≤ k) :
    (outputs k t).card + 2^(k-r) ≤ 2^k + 1 := by
  induction t generalizing k r with
  | stop a =>
    rw [outputs,card_singleton]
    have less : (2:Nat)^(k-r) ≤ 2^k := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    omega
  | ask p next ih =>
    cases r with
    | zero => simp [cost] at time
    | succ r =>
      cases k with
      | zero => omega
      | succ k =>
        rw [cost,Nat.succ_le_succ_iff] at time
        have small := ih (o p) k r time (by omega)
        rw [outputs,Nat.succ_sub_succ_eq_sub,pow_succ]
        have union := card_union_le (outputs k (next false)) (outputs k (next true))
        have other := atMost k (next (!(o p)))
        cases reply : o p <;> rw [reply] at small other
        · rw [Bool.not_false] at other
          omega
        · rw [Bool.not_true] at other
          omega

theorem size (probe : Fin 50 → Oracle) (t : Tree)
    (answers : Function.Injective fun i => runTree (probe i) t) (k : Nat) (time : ∀ i, cost (probe i) t ≤ k) :
    50 ≤ (outputs k t).card := by
  let f : Fin 50 → ↥(outputs k t) := fun i => ⟨_,covered (probe i) k t (time i)⟩
  have inj : Function.Injective f := by
    intro i j e
    have h : runTree (probe i) t = runTree (probe j) t := congrArg Subtype.val e
    exact answers h
  simpa using Fintype.card_le_of_injective f inj

private theorem early (a b : Oracle) (p : Nat) (u : Bool → Tree)
    (time : cost a (.ask p u) ≤ 1) (eq : a p = b p) :
    runTree a (.ask p u) = runTree b (.ask p u) := by
  rw [runTree,runTree,← eq]
  rw [cost] at time
  cases which : u (a p) with
  | stop y => rfl
  | ask q v => simp [which,cost] at time

/-- At most one of the two selected allocations can finish after
one question if some third allocation must get a different answer. -/
theorem bottleneck (a b c : Oracle) (t : Tree)
    (ab : runTree a t ≠ runTree b t) (ac : runTree a t ≠ runTree c t)
    (bc : runTree b t ≠ runTree c t) : 2 ≤ cost a t ∨ 2 ≤ cost b t := by
  cases t with
  | stop y => exact (ab rfl).elim
  | ask p u =>
    by_contra! no
    have x : a p ≠ b p := fun h => ab (early a b p u (by omega) h)
    have y : a p ≠ c p := fun h => ac (early a c p u (by omega) h)
    have z : b p ≠ c p := fun h => bc (early b c p u (by omega) h)
    cases x' : a p <;> cases y' : b p <;> cases z' : c p <;> simp_all

#print axioms covered
#print axioms atMost
#print axioms short
#print axioms size
#print axioms bottleneck
end ShortPaths
