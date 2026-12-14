import SmallStock

/-!
A perturbation confined to sites of squared length one stays invisible
to every site still of squared length two. A light receiver that is
still able to act at the end has kept its original offset throughout.
-/
set_option autoImplicit false
namespace JointDecision.Raw
open Division
variable {I K : Type} [Fintype K] [DecidableEq I] {s : Stock I K}
  {v w : Values I} {a b k : I} {L : Plan I}

def equalOnTwo (s : Stock I K) (v w : Values I) :=
  ∀ i, size s i = 2 → v i = w i

theorem equalOnTwo.next (agree : equalOnTwo s v w) (thin : small s) (i j : I) :
    equalOnTwo (retain s i j) (Division.send s v i j) (Division.send s w i j) := by
  intro k big
  have old : size s k = 2 := by
    have := decrease thin i j k
    have := thin k
    omega
  rw [effect,effect,agree k old]
  by_cases e : k = j
  · subst k
    by_cases hit : gain (s i) (s j) = 0
    · simp [hit,agree j old]
    have sendBig : size s i = 2 := Classical.byContradiction fun h => by
      have := spentAt thin hit h
      omega
    rw [agree i sendBig,agree j old]
  · rw [if_neg e,if_neg e]

theorem equalOnTwo.finish (agree : equalOnTwo s v w) (thin : small s) (P : Plan I) :
    equalOnTwo (stock s P) (play s v P) (play s w P) := by
  induction P generalizing s v w with
  | nil => exact agree
  | cons p P ih =>
    obtain ⟨i,j⟩ := p
    exact ih (agree.next thin i j) (thin.next i j)

theorem preserved (agree : equalOnTwo s v w) (thin : small s) (light : size s k ≤ 1)
    (i j : I) (alive : 0 < size (retain s i j) k) :
    Division.send s v i j k - Division.send s w i j k = v k - w k := by
  rw [effect,effect]
  by_cases e : k = j
  · subst k
    by_cases zero : gain (s i) (s j) = 0
    · simp [zero]
    have large : size s i = 2 := Classical.byContradiction fun h => by
      have := spentAt thin zero h
      omega
    rw [agree i large]
    simp
  · simp [e]

theorem before (agree : equalOnTwo s v w) (thin : small s) (light : size s k ≤ 1)
    (alive : 0 < size (stock s L) k) :
    play s v L k - play s w L k = v k - w k ∧
    ∀ t, reads s v L k t - reads s w L k t = v k - w k := by
  induction L generalizing s v w with
  | nil => exact ⟨rfl,fun t => by simp [reads,play]⟩
  | cons p L ih =>
    obtain ⟨i,j⟩ := p
    have thin' := thin.next i j
    have start : 0 < size (retain s i j) k :=
      lt_of_lt_of_le alive ((lastSize thin' L).2 k)
    have same := preserved agree thin light i j start
    obtain ⟨tail,seen⟩ := ih (agree.next thin i j) thin'
      (le_trans (decrease thin i j k) light) alive
    refine ⟨tail.trans same,?_⟩
    intro t
    cases t with
    | zero => rfl
    | succ t => exact (seen t).trans same

omit [DecidableEq I] in
theorem equalOnTwo.refl (s : Stock I K) (v : Values I) : equalOnTwo s v v :=
  fun _ _ => rfl

theorem shift (s : Stock I K) (light : size s a ≤ 1) (v : Values I) (x : ℤ) :
    equalOnTwo s (adjust v a x) v := by
  intro i big
  have ne : i ≠ a := by rintro rfl;omega
  simp [adjust,spike,ne]

end JointDecision.Raw
