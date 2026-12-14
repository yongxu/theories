import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/-! Bounding the distinguishable region produced by local pairwise contacts. -/
set_option autoImplicit false

namespace InTime.Spread

variable {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V]

/-- Indices where two configurations differ. -/
def changed (x y : I → V) : Finset I :=
  Finset.univ.filter (fun i => x i ≠ y i)

/-- A local update touching at most two sites and depending only on their values. -/
structure Contact (I V : Type) where
  left : I
  right : I
  apply : (I → V) → I → V
  outside : ∀ (x : I → V) (k : I), k ≠ left → k ≠ right → apply x k = x k
  localPair : ∀ (x y : I → V), x left = y left → x right = y right →
    apply x left = apply y left ∧ apply x right = apply y right

/-- Apply a sequence of contacts from left to right. -/
def run (L : List (Contact I V)) (x : I → V) : I → V :=
  L.foldl (fun v e => e.apply v) x

omit [DecidableEq I] in
theorem mem_changed {x y : I → V} {k : I} :
    k ∈ changed x y ↔ x k ≠ y k := by
  simp [changed]

/-- A single contact increases the set of differing sites by at most one. -/
theorem atMostOne (e : Contact I V) (x y : I → V) :
    (changed (e.apply x) (e.apply y)).card ≤ (changed x y).card + 1 := by
  by_cases hL : x e.left = y e.left
  · by_cases hR : x e.right = y e.right
    · have hsub : changed (e.apply x) (e.apply y) ⊆ changed x y := by
        intro k hk
        rw [mem_changed] at hk ⊢
        have hpair := e.localPair x y hL hR
        have hkl : k ≠ e.left := by
          intro h
          rw [h] at hk
          exact hk hpair.1
        have hkr : k ≠ e.right := by
          intro h
          rw [h] at hk
          exact hk hpair.2
        rw [← e.outside x k hkl hkr, ← e.outside y k hkl hkr]
        exact hk
      exact Nat.le_trans (Finset.card_le_card hsub) (Nat.le_succ _)
    · have hsub : changed (e.apply x) (e.apply y) ⊆ insert e.left (changed x y) := by
        intro k hk
        rw [mem_changed] at hk
        rw [Finset.mem_insert, mem_changed]
        by_cases hkl : k = e.left
        · exact Or.inl hkl
        · refine Or.inr ?_
          by_cases hkr : k = e.right
          · rw [hkr]
            exact hR
          · rw [← e.outside x k hkl hkr, ← e.outside y k hkl hkr]
            exact hk
      exact Nat.le_trans (Finset.card_le_card hsub) (Finset.card_insert_le e.left (changed x y))
  · have hsub : changed (e.apply x) (e.apply y) ⊆ insert e.right (changed x y) := by
      intro k hk
      rw [mem_changed] at hk
      rw [Finset.mem_insert, mem_changed]
      by_cases hkr : k = e.right
      · exact Or.inl hkr
      · refine Or.inr ?_
        by_cases hkl : k = e.left
        · rw [hkl]
          exact hL
        · rw [← e.outside x k hkl hkr, ← e.outside y k hkl hkr]
          exact hk
    exact Nat.le_trans (Finset.card_le_card hsub) (Finset.card_insert_le e.right (changed x y))

/-- A list of contacts increases the set of differing sites by at most its length. -/
theorem spreadBound (L : List (Contact I V)) (x y : I → V) :
    (changed (run L x) (run L y)).card ≤ (changed x y).card + L.length := by
  induction L generalizing x y with
  | nil =>
    simp [run]
  | cons e rest ih =>
    have hstep := atMostOne e x y
    have hrest := ih (e.apply x) (e.apply y)
    have hrunx : run (e :: rest) x = run rest (e.apply x) := rfl
    have hruny : run (e :: rest) y = run rest (e.apply y) := rfl
    rw [hrunx, hruny, List.length_cons]
    omega

end InTime.Spread
