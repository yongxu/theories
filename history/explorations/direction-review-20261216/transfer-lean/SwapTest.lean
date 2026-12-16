import Detect
import FieldStudy
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Which low-weight probes suffice?

Use the same permutations and weight as Square.Detect. Label a position
only by the earlier probes that moved it. This label is calculated from
the proposed inputs, with no knowledge of the operation under test.
-/

namespace SwapTest

open Contact Contact.Square Equiv Finset FieldLimit

universe u
variable {M : Type u} [Fintype M] [DecidableEq M]

def mark (w : Nat → Perm M) (n : Nat) (x : M) :=
  (range n).filter (fun j => x ∈ (w j).support)

def Light (w : Nat → Perm M) (n : Nat) := ∀ j, j < n → weight (w j) ≤ 2

def Three (M : Type u) := ∀ i j : M, ∃ k, k ≠ i ∧ k ≠ j

theorem trivialCenter (many : Three M) (d : Perm M) (c : Central d) : d = 1 := by
  apply probes_determine many
  intro z _
  rw [(fixed _ _).mpr (c z)]
  simp [carry]

/-- Equal membership for a pair means swapping that pair commutes
with this probe. This direction uses the weight restriction. -/
theorem indistinct {x y : M} (xy : x ≠ y) {z : Perm M} (low : weight z ≤ 2)
    (eq : x ∈ z.support ↔ y ∈ z.support) : Commute (swap x y) z := by
  by_cases hx : x ∈ z.support
  · have crit : z.support = {x,y} := by
      apply Eq.symm
      apply eq_of_subset_of_card_le
      · exact insert_subset hx (singleton_subset_iff.mpr (eq.mp hx))
      · rwa [card_pair xy]
    have moved (a : M) (h : a ∈ z.support) : z a = x ∨ z a = y := by
      have hz := (Perm.mem_support_iff_of_commute (Commute.refl z) a).mpr h
      rwa [crit,mem_insert,mem_singleton] at hz
    have hy := eq.mp hx
    have zx := (moved x hx).resolve_left (Perm.mem_support.mp hx)
    have zy := (moved y hy).resolve_right (Perm.mem_support.mp hy)
    apply Commute.symm
    show z * swap x y = swap x y * z
    rw [mul_swap_eq_swap_mul,zx,zy,swap_comm]
  · have hy := mt eq.mpr hx
    apply Commute.symm
    show z * swap x y = swap x y * z
    rw [mul_swap_eq_swap_mul,Perm.notMem_support.mp hx,Perm.notMem_support.mp hy]

theorem determines {w : Nat → Perm M} {n : Nat}
    (unique : Function.Injective (mark w n)) (d : Perm M)
    (ok : ∀ j, j < n → Commute d (w j)) : d = 1 := by
  apply Perm.ext
  intro x
  apply unique
  ext j
  simp only [mark,mem_filter,mem_range,Perm.one_apply]
  exact and_congr_right fun h => Perm.mem_support_iff_of_commute (ok j h) x

theorem separatesIff (many : Three M) {w : Nat → Perm M} {n : Nat} (low : Light w n) :
    Separates w n ↔ Function.Injective (mark w n) := by
  constructor
  · intro enough x y same
    by_contra ne
    have e := enough (swap x y) (by
      intro j hj
      apply indistinct ne (low j hj)
      have eq := Finset.ext_iff.mp same j
      simpa only [mark,mem_filter,mem_range,hj,true_and] using eq)
    exact ne (swap_eq_one_iff.mp (trivialCenter many _ e))
  · intro unique d passed
    rw [determines unique _ passed]
    exact fun a => Commute.one_left a

/-- The sharp criterion for arbitrary adaptive policies using only
the return bit. Only their all-true branch is needed for this implication. -/
theorem learnsIff (many : Three M) (i n : Nat) (ask : List Bool → Perm M)
    (low : Light (AdaptiveTest.path ask) n) :
    AdaptiveTest.Decides (FieldStudy.bit i) (fun s => Universal s i) ask n ↔
      Function.Injective (mark (AdaptiveTest.path ask) n) :=
  (FieldStudy.learnsIff i ask n).trans (separatesIff many low)

/-- Count incidences both by probe and by position. -/
theorem total {w : Nat → Perm M} {n : Nat} (low : Light w n) :
    (∑ x : M, (mark w n x).card) ≤ 2*n := by
  have eq := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset M)) (t := range n) (fun x j => x ∈ (w j).support)
  unfold mark
  unfold bipartiteAbove bipartiteBelow at eq
  rw [eq]
  calc
    _ ≤ ∑ _j ∈ range n, (2 : Nat) := by
      apply sum_le_sum
      intro j hj
      have e : (univ.filter fun x => x ∈ (w j).support) = (w j).support := by ext; simp
      rw [e]
      exact low j (mem_range.mp hj)
    _ = 2*n := by simp [Nat.mul_comm]

/-- At most one empty signature and n singleton signatures.
All other positions use at least two incidences. -/
theorem lower {w : Nat → Perm M} {n : Nat} (low : Light w n)
    (unique : Function.Injective (mark w n)) : 2 * Fintype.card M / 3 ≤ n := by
  let f := mark w n
  have z : (univ.filter (fun x => (f x).card = 0)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact unique ((card_eq_zero.mp (mem_filter.mp ha).2).trans
      (card_eq_zero.mp (mem_filter.mp hb).2).symm)
  have o : (univ.filter (fun x => (f x).card = 1)).card ≤ n := by
    let one := (range n).image (fun j => ({j} : Finset Nat))
    have h : one.card ≤ n := card_image_le.trans (card_range n).le
    apply le_trans _ h
    apply card_le_card_of_injOn f _ unique.injOn
    intro x hx
    obtain ⟨j,e⟩ := card_eq_one.mp (mem_filter.mp hx).2
    have hj : j ∈ f x := e.symm ▸ mem_singleton_self j
    exact mem_image.mpr ⟨j,(mem_filter.mp hj).1,e.symm⟩
  have bound : (∑ _x : M, (2 : Nat)) ≤
      ∑ x : M, ((f x).card + (if (f x).card = 0 then 2 else 0) +
        (if (f x).card = 1 then 1 else 0)) := by
    apply sum_le_sum
    intro x _
    split_ifs <;> omega
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter] at bound
  simp only [sum_const,card_univ,Nat.nsmul_eq_mul] at bound
  have t : (∑ x : M, (f x).card) ≤ 2*n := total low
  omega

#print axioms trivialCenter
#print axioms indistinct
#print axioms determines
#print axioms separatesIff
#print axioms learnsIff
#print axioms total
#print axioms lower

end SwapTest
