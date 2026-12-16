import Dao.Core.LocalRegeneration

/-!
# Expansion from three consecutive active sites
-/

namespace TripleGrowth

open Dao.Core.LocalRegeneration

def Solid (s : State) (l r : Int) : Prop :=
  ∀ i : Int, l ≤ i → i ≤ r → s i = true

theorem stepSolid (s : State) (l r : Int) (width : l + 2 ≤ r)
    (h : Solid s l r) : Solid (step s) (l - 1) (r + 1) := by
  intro i left right
  unfold step
  by_cases nearLeft : i ≤ l
  · rw [h (i + 1) (by omega) (by omega), h (i + 2) (by omega) (by omega)]
    cases s (i - 2) <;> cases s (i - 1) <;> rfl
  by_cases nearRight : r ≤ i
  · rw [h (i - 2) (by omega) (by omega), h (i - 1) (by omega) (by omega)]
    cases s (i + 1) <;> cases s (i + 2) <;> rfl
  · rw [h (i - 1) (by omega) (by omega), h (i + 1) (by omega) (by omega)]
    cases s (i - 2) <;> cases s (i + 2) <;> rfl

theorem grows (s : State) (a : Int) (h : Solid s a (a + 2)) (t : Nat) :
    Solid (evolve s t) (a - (t : Int)) (a + 2 + (t : Int)) := by
  induction t with
  | zero => simpa [evolve] using h
  | succ t ih =>
    intro i left right
    exact stepSolid (evolve s t) _ _ (by omega) ih i (by omega) (by omega)

def Supported (s : State) (l r : Int) : Prop :=
  ∀ i : Int, s i = true → l ≤ i ∧ i ≤ r

theorem stepSupported (s : State) (l r : Int) (h : Supported s l r) :
    Supported (step s) (l - 1) (r + 1) := by
  have dark (i : Int) (outside : i < l ∨ r < i) : s i = false := by
    cases hi : s i
    · rfl
    · have bounds := h i hi
      omega
  intro i hi
  unfold step at hi
  constructor
  · by_cases inside : l - 1 ≤ i
    · exact inside
    rw [dark (i - 2) (by omega), dark (i - 1) (by omega), dark (i + 1) (by omega)] at hi
    have impossible (b : Bool) : fire false false false b = false := by cases b <;> rfl
    rw [impossible] at hi
    contradiction
  · by_cases inside : i ≤ r + 1
    · exact inside
    rw [dark (i - 1) (by omega), dark (i + 1) (by omega), dark (i + 2) (by omega)] at hi
    have impossible (b : Bool) : fire b false false false = false := by cases b <;> rfl
    rw [impossible] at hi
    contradiction

theorem supportGrowsAtMost (s : State) (l r : Int) (h : Supported s l r) (t : Nat) :
    Supported (evolve s t) (l - (t : Int)) (r + (t : Int)) := by
  induction t with
  | zero => simpa [evolve] using h
  | succ t ih =>
    intro i hi
    have bounds := stepSupported (evolve s t) _ _ ih i hi
    omega

theorem growsExactly (s : State) (l r : Int) (width : l + 2 ≤ r)
    (solid : Solid s l r) (support : Supported s l r) (t : Nat) (i : Int) :
    evolve s t i = true ↔ l - (t : Int) ≤ i ∧ i ≤ r + (t : Int) := by
  refine ⟨supportGrowsAtMost s l r support t i, ?_⟩
  have staysSolid : ∀ t : Nat, Solid (evolve s t) (l - (t : Int)) (r + (t : Int)) := by
    intro t
    induction t with
    | zero => simpa [evolve] using solid
    | succ t ih =>
      intro j left right
      exact stepSolid (evolve s t) _ _ (by omega) ih j (by omega) (by omega)
  exact fun bounds => staysSolid t i bounds.1 bounds.2

/-- Follow a site in coordinates moving left one position per tick. -/
def front (s : State) (j : Int) (t : Nat) : Bool :=
  evolve s t (j - (t : Int))

theorem frontStep (s : State) (j : Int) (t : Nat) :
    front s j (t + 1) =
      fire (front s (j - 3) t) (front s (j - 2) t) (front s j t) (front s (j + 1) t) := by
  simp only [front, evolve, step]
  rw [show j - ((t + 1 : Nat) : Int) - 2 = j - 3 - (t : Int) by omega,
    show j - ((t + 1 : Nat) : Int) - 1 = j - 2 - (t : Int) by omega,
    show j - ((t + 1 : Nat) : Int) + 1 = j - (t : Int) by omega,
    show j - ((t + 1 : Nat) : Int) + 2 = j + 1 - (t : Int) by omega]

private theorem stabilizes (f : Nat → Bool) (N : Nat) (b : Bool)
    (locks : ∀ t, N ≤ t → f t = b → f (t + 1) = b) :
    ∃ T c, ∀ t, T ≤ t → f t = c := by
  classical
  by_cases hit : ∃ T, N ≤ T ∧ f T = b
  · obtain ⟨T, hN, value⟩ := hit
    refine ⟨T, b, ?_⟩
    intro t
    induction t with
    | zero =>
      intro ht
      have eq : T = 0 := by omega
      simpa [eq] using value
    | succ t ih =>
      intro ht
      by_cases late : T ≤ t
      · exact locks t (by omega) (ih late)
      · have eq : T = t + 1 := by omega
        simpa [eq] using value
  · refine ⟨N, !b, fun t ht => ?_⟩
    have ne : f t ≠ b := fun eq => hit ⟨t, ht, eq⟩
    cases b <;> cases h : f t <;> simp_all

/-- Finite initial support forces every site of the moving left edge to settle. -/
theorem frontStabilizes (s : State) (l r : Int) (h : Supported s l r) (j : Int) :
    ∃ T c, ∀ t, T ≤ t → front s j t = c := by
  have below (n : Nat) : ∀ j : Int, j < l + (n : Int) →
      ∃ T c, ∀ t, T ≤ t → front s j t = c := by
    induction n with
    | zero =>
      intro j hj
      refine ⟨0, false, fun t _ => ?_⟩
      cases bit : front s j t
      · rfl
      · have bounds := supportGrowsAtMost s l r h t (j - (t : Int)) bit
        omega
    | succ n ih =>
      intro j hj
      by_cases old : j < l + (n : Int)
      · exact ih j old
      obtain ⟨T, a, ha⟩ := ih (j - 3) (by omega)
      obtain ⟨U, b, hb⟩ := ih (j - 2) (by omega)
      refine stabilizes (front s j) (T + U) (a || b) ?_
      intro t late value
      rw [frontStep, ha t (by omega), hb t (by omega), value]
      cases a <;> cases b <;> cases front s (j + 1) t <;> rfl
  exact below (j - l + 1).toNat j (by omega)

private theorem leftmostSettles (s : State) (l r a : Int) (h : Supported s l r)
    (solid : Solid s a (a + 2)) :
    ∃ j T, j ≤ a ∧ ∀ t, T ≤ t →
      front s j t = true ∧ ∀ i, i < j → front s i t = false := by
  have initialSegment (n : Nat) :
      (∃ T, ∀ t, T ≤ t → ∀ i : Int, i < l + (n : Int) → front s i t = false) ∨
      (∃ j T, j < l + (n : Int) ∧ ∀ t, T ≤ t →
        front s j t = true ∧ ∀ i, i < j → front s i t = false) := by
    induction n with
    | zero =>
      refine Or.inl ⟨0, fun t _ i hi => ?_⟩
      cases bit : front s i t
      · rfl
      · have bounds := supportGrowsAtMost s l r h t (i - (t : Int)) bit
        omega
    | succ n ih =>
      rcases ih with ⟨T, dark⟩ | ⟨j, T, position, stays⟩
      · obtain ⟨U, b, settled⟩ := frontStabilizes s l r h (l + (n : Int))
        cases b
        · refine Or.inl ⟨T + U, fun t late i hi => ?_⟩
          by_cases older : i < l + (n : Int)
          · exact dark t (by omega) i older
          · have eq : i = l + (n : Int) := by omega
            exact eq ▸ settled t (by omega)
        · exact Or.inr ⟨l + (n : Int), T + U, by omega,
            fun t late => ⟨settled t (by omega), dark t (by omega)⟩⟩
      · exact Or.inr ⟨j, T, by omega, stays⟩
  have aLit : ∀ t, front s a t = true := by
    intro t
    exact grows s a solid t _ (by omega) (by omega)
  have la : l ≤ a := (h a (solid a (by omega) (by omega))).1
  rcases initialSegment (a - l + 1).toNat with ⟨T, dark⟩ | ⟨j, T, position, stays⟩
  · exact Bool.noConfusion ((aLit T).symm.trans (dark T (by omega) a (by omega)))
  · exact ⟨j, T, by omega, stays⟩

private theorem frontTriple (s : State) (j : Int) (T : Nat)
    (stays : ∀ t, T ≤ t → front s j t = true ∧ ∀ i, i < j → front s i t = false) :
    Solid (evolve s T) (j - (T : Int)) (j - (T : Int) + 2) := by
  have less (t : Nat) (late : T ≤ t) (i : Int) (hi : i < j) :=
    (stays t late).2 i hi
  have rightVote (a b : Bool) (h : fire false false a b = true) : b = true := by
    cases a <;> cases b <;> first | rfl | contradiction
  have next (t : Nat) (late : T ≤ t) : front s (j + 1) t = true := by
    have vote := (stays (t + 1) (by omega)).1
    rw [frontStep, less t late _ (by omega), less t late _ (by omega)] at vote
    exact rightVote _ _ vote
  have next₂ : front s (j + 2) T = true := by
    have vote := next (T + 1) (by omega)
    rw [frontStep, less T (by omega) _ (by omega), less T (by omega) _ (by omega)] at vote
    have eq : j + 1 + 1 = j + 2 := by omega
    simpa only [eq] using rightVote _ _ vote
  intro i left right
  have choices : i = j - (T : Int) ∨ i = (j + 1) - (T : Int) ∨ i = (j + 2) - (T : Int) := by
    omega
  rcases choices with rfl | rfl | rfl
  · exact (stays T (by omega)).1
  · exact next T (by omega)
  · exact next₂

private theorem evolveAdd (s : State) (t n : Nat) :
    evolve (evolve s t) n = evolve s (t + n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg step ih

private theorem leftEdge (s : State) (l r a : Int) (h : Supported s l r)
    (solid : Solid s a (a + 2)) :
    ∃ (j : Int) (T : Nat), j ≤ a ∧ ∀ t : Nat, T ≤ t →
      (∀ i, i < j - (t : Int) → evolve s t i = false) ∧
      Solid (evolve s t) (j - (t : Int)) (a - (t : Int)) := by
  obtain ⟨j, T, bound, stays⟩ := leftmostSettles s l r a h solid
  refine ⟨j, T + (a - j).toNat, bound, fun t late => ⟨?_, ?_⟩⟩
  · intro i hi
    have dark := (stays t (by omega)).2 (i + (t : Int)) (by omega)
    have eq : i + (t : Int) - (t : Int) = i := by omega
    simpa only [front, eq] using dark
  · intro i lo hi
    let n : Nat := t - T
    have eq : T + n = t := by dsimp [n]; omega
    have growth := grows (evolve s T) (j - (T : Int)) (frontTriple s j T stays) n
    rw [evolveAdd, eq] at growth
    exact growth i (by dsimp [n]; omega) (by dsimp [n]; omega)

private def reflect (s : State) : State := fun i => s (-i)

private theorem reflectStep (s : State) : Same (step (reflect s)) (reflect (step s)) := by
  intro i
  simp only [step, reflect]
  rw [show -(i - 2) = -i + 2 by omega, show -(i - 1) = -i + 1 by omega,
    show -(i + 1) = -i - 1 by omega, show -(i + 2) = -i - 2 by omega]
  cases s (-i + 2) <;> cases s (-i + 1) <;> cases s (-i - 1) <;> cases s (-i - 2) <;> rfl

private theorem reflectEvolve (s : State) (t : Nat) :
    Same (evolve (reflect s) t) (reflect (evolve s t)) := by
  induction t with
  | zero => exact fun _ => rfl
  | succ t ih => exact ih.step.trans (reflectStep (evolve s t))

/-- A bounded initial support containing a triple eventually becomes exactly
one interval. Its endpoints then move out by one position per tick. -/
theorem eventuallyExact (s : State) (l r a : Int) (h : Supported s l r)
    (solid : Solid s a (a + 2)) :
    ∃ L R : Int, ∃ T : Nat, ∀ t, T ≤ t → ∀ i : Int,
      evolve s t i = true ↔ L - (t : Int) ≤ i ∧ i ≤ R + (t : Int) := by
  have mirrorSupport : Supported (reflect s) (-r) (-l) := by
    intro i hi
    have bounds := h (-i) hi
    omega
  have mirrorSolid : Solid (reflect s) (-a - 2) (-a - 2 + 2) := by
    intro i lo hi
    exact solid (-i) (by omega) (by omega)
  obtain ⟨L, T, leftBound, left⟩ := leftEdge s l r a h solid
  obtain ⟨R, U, rightBound, right⟩ := leftEdge (reflect s) (-r) (-l) (-a - 2)
    mirrorSupport mirrorSolid
  refine ⟨L, -R, T + U, fun t late i => ⟨?_, ?_⟩⟩
  · intro lit
    constructor
    · by_cases inside : L - (t : Int) ≤ i
      · exact inside
      have dark := (left t (by omega)).1 i (by omega)
      rw [lit] at dark
      contradiction
    · by_cases inside : i ≤ -R + (t : Int)
      · exact inside
      have dark := (right t (by omega)).1 (-i) (by omega)
      have same := reflectEvolve s t (-i)
      have eq : -(-i) = i := by omega
      change evolve (reflect s) t (-i) = evolve s t (-(-i)) at same
      rw [eq, lit, dark] at same
      contradiction
  · intro bounds
    by_cases leftSide : i < a - (t : Int)
    · exact (left t (by omega)).2 i bounds.1 (by omega)
    by_cases rightSide : a + 2 + (t : Int) < i
    · have lit := (right t (by omega)).2 (-i) (by omega) (by omega)
      have same := reflectEvolve s t (-i)
      have eq : -(-i) = i := by omega
      change evolve (reflect s) t (-i) = evolve s t (-(-i)) at same
      rw [eq] at same
      exact same.symm.trans lit
    · exact grows s a solid t i (by omega) (by omega)

#print axioms grows
#print axioms growsExactly
#print axioms frontStabilizes
#print axioms eventuallyExact

end TripleGrowth
