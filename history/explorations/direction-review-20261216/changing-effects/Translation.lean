import EffectLevels

namespace EffectLevels

def translate (x a : Int) : Int := x + a

private theorem translateDiff (u : List Int) (x y : Int) :
    u.foldl translate x - u.foldl translate y = x - y := by
  induction u generalizing x y with
  | nil => rfl
  | cons a u ih =>
    rw [List.foldl_cons, List.foldl_cons, ih (translate x a) (translate y a)]
    dsimp only [translate]
    omega

private theorem translateBase (m x y : Int) :
    level translate (readMod m) 0 x y ↔ m ∣ x - y := by
  rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
  constructor
  · exact fun h => (h ([], y % m)).mpr rfl
  · intro h k
    have e : k.1.foldl translate x % m = k.1.foldl translate y % m := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, translateDiff]
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h
    show k.1.foldl translate x % m = k.2 ↔ k.1.foldl translate y % m = k.2
    rw [e]

/-- With arbitrary translations alone, every positive level collapses to a
single equivalence class. -/
theorem translateCollapse (m : Int) (i : Nat) (x y : Int) :
    level translate (readMod m) (i + 1) x y := by
  induction i generalizing x y with
  | zero =>
    intro k
    unfold pattern
    rw [translateBase, translateBase]
    have h₁ := translateDiff k.1 x y
    have h₂ := translateDiff k.2 x y
    have eq : k.1.foldl translate x - k.2.foldl translate x =
        k.1.foldl translate y - k.2.foldl translate y := by
      omega
    rw [eq]
  | succ i ih =>
    intro k
    unfold pattern
    exact ⟨fun _ => ih _ _, fun _ => ih _ _⟩

/-- Whenever two starting points differ at level `j + 1` under `walk`,
flipping and shifting by `2 * x` turns equal level-`j` effects into
unequal ones, while flipping and shifting by `2 * y` turns unequal
level-`j` effects into equal ones. -/
theorem flipWitness (m : Int) (j : Nat) (x y : Int)
    (h : ¬ level walk (readMod m) (j + 1) x y) :
    let R := level walk (readMod m) j
    let u : List Move := []
    let v : List Move := [.flip, .add (2 * x)]
    let w : List Move := [.flip, .add (2 * y)]
    pattern walk R (u, v) x ∧ ¬ pattern walk R (u, v) y ∧
    ¬ pattern walk R (u, w) x ∧ pattern walk R (u, w) y := by
  rw [doubling, Int.pow_succ, Int.mul_assoc] at h
  dsimp only
  simp only [pattern, List.foldl_cons, List.foldl_nil, walk, doubling]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show x - (-x + 2 * x) = 0 by omega, Int.mul_zero]
    exact Int.dvd_zero m
  · rw [show y - (-y + 2 * x) = -(2 * (x - y)) by omega, Int.mul_neg, Int.dvd_neg]
    exact h
  · rw [show x - (-x + 2 * y) = 2 * (x - y) by omega]
    exact h
  · rw [show y - (-y + 2 * y) = 0 by omega, Int.mul_zero]
    exact Int.dvd_zero m

#print axioms translateCollapse
#print axioms flipWitness

end EffectLevels
