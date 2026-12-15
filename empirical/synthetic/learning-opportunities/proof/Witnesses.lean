import TwoQuestions
import Mathlib.Data.Fin.VecNotation

/-! The concrete V2 witnesses with C's actual two-example reader.
The stored choices of A and B, and even index at both menus, are inputs here.
The network, training and selection of these two menus are not formalized. -/
set_option autoImplicit false
namespace Asked.TwoQuestions

abbrev Point := ℕ × ℕ
abbrev Menu := Fin 9 → Point
abbrev Bits := Fin 9 → Bool
abbrev Place := ℤ × ℤ

def m536 : Menu :=
  ![(19,20), (9,4), (7,17), (6,6), (2,5), (18,2), (2,4), (9,3), (4,16)]
def m1460 : Menu :=
  ![(1,15), (5,5), (0,2), (5,19), (10,18), (20,21), (7,12), (7,0), (1,16)]

def delta (a b : Point) : Point :=
  (a.1 - b.1 + (b.1 - a.1), a.2 - b.2 + (b.2 - a.2))

def squared (a b : Point) : ℕ := (delta a b).1 ^ 2 + (delta a b).2 ^ 2

/-- The first three entries belong to A, the next three to B, the last three
to C. A sends item 2. B sends 4 originally and 5 on the second trial. -/
def nearerB (m : Menu) (j b : Fin 9) : Bool :=
  let v := delta (m 6) (m j)
  decide (squared v (delta (m 3) (m b)) < squared v (delta (m 0) (m 2)))

def predict (m : Menu) (f : Bits) (j b : Fin 9) :=
  if nearerB m j b then f 3 ^^ f b else f 0 ^^ f 2

/-- Both archived positions are even, so C only picks its second candidate
when its second prediction is strictly greater. -/
def takesSecond (m : Menu) (f : Bits) (b : Fin 9) :=
  !(predict m f 7 b) && predict m f 8 b

def result (m : Menu) (f : Bits) (b : Fin 9) :=
  f 6 ^^ (if takesSecond m f b then f 8 else f 7)

def improved (m : Menu) (f : Bits) := !(result m f 4) && result m f 5

def receipts (f : Bits) : Prop := f 0 = f 2 ∧ f 3 = f 4 ∧ f 6 = f 7
instance (f : Bits) : Decidable (receipts f) := by unfold receipts; infer_instance

/-- This checks both the original C choice and the choice under B's other action. -/
theorem twoReaders (m : Menu) (which : m = m536 ∨ m = m1460) (f : Bits) (h : receipts f) :
    takesSecond m f 4 = false ∧ takesSecond m f 5 = (f 3 ^^ f 5) ∧
    improved m f = ((f 3 ^^ f 5) && (f 6 ^^ f 8)) := by
  have close : nearerB m 7 5 = false ∧ nearerB m 8 5 = true := by
    rcases which with rfl | rfl <;> decide
  have old : takesSecond m f 4 = false := by
    simp [takesSecond, predict, h.1, h.2.1]
  have later : takesSecond m f 5 = (f 3 ^^ f 5) := by
    simp [takesSecond, predict, close.1, close.2, h.1]
  refine ⟨old, later, ?_⟩
  unfold improved result
  rw [old, later]
  cases f 3 ^^ f 5 <;> simp [h.2.2]

def marks (m : Menu) (w : Place) : Bits := fun i =>
  decide (w.2 ≤ 17 * ((m i).1 - 11 : ℤ) + w.1 * ((m i).2 - 11 : ℤ))

def admitted (m : Menu) (w : Place) : Prop :=
  -14 ≤ w.1 ∧ w.1 ≤ 14 ∧ w.1 % 2 = 0 ∧ -128 ≤ w.2 ∧ w.2 ≤ 128 ∧ receipts (marks m w)
instance (m : Menu) (w : Place) : Decidable (admitted m w) := by unfold admitted; infer_instance

def showsSplit (m : Menu) (s t u v : Place) : Prop :=
  let a := marks m s
  let b := marks m t
  let c := marks m u
  let d := marks m v
  admitted m s ∧ admitted m t ∧ admitted m u ∧ admitted m v ∧
  (∀ j, parity (a j) (b j) (c j) (d j) = parity (a 0) (b 0) (c 0) (d 0)) ∧
  parity (improved m a) (improved m b) (improved m c) (improved m d) = true
instance (m : Menu) (s t u v : Place) : Decidable (showsSplit m s t u v) := by
  unfold showsSplit
  dsimp only
  infer_instance

private theorem blocked (m : Menu) (s t u v : Place) (h : showsSplit m s t u v)
    (flip : Bool) (pairs : List (Fin 9 × Fin 9)) :
    ¬ ∀ w, admitted m w → combined (marks m w) flip pairs = improved m (marks m w) := by
  obtain ⟨hs, ht, hu, hv, cols, odd⟩ := h
  intro law
  have even := evenAnswers (marks m s) (marks m t) (marks m u) (marks m v)
    (fun i j => (cols i).trans (cols j).symm) flip pairs
  rw [law s hs, law t ht, law u hu, law v hv, odd] at even
  contradiction

/-- Any fixed XOR, including one comparison or its reverse, fails at some
admissible point of the original test grid. The four points use actual coordinates. -/
theorem oldInsufficient (m : Menu) (which : m = m536 ∨ m = m1460)
    (flip : Bool) (pairs : List (Fin 9 × Fin 9)) :
    ¬ ∀ w, admitted m w → combined (marks m w) flip pairs = improved m (marks m w) := by
  rcases which with rfl | rfl
  · exact blocked m536 (-14,79) (-10,-128) (8,-89) (14,-6) (by decide) flip pairs
  · exact blocked m1460 (-10,-86) (-10,43) (-2,-128) (6,-61) (by decide) flip pairs

/-- At any one place all relative bits determine the absolute answers only up to a
common flip. This concerns the model without the restricted threshold family. -/
theorem sameComparisons {X : Type} (x : X) (f g : X → Bool) :
    (∀ i j, (f i ^^ f j) = (g i ^^ g j)) ↔ ∃ b : Bool, ∀ i, g i = (f i ^^ b) := by
  have solve : ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → c = (a ^^ (b ^^ d)) := by decide
  have cancel : ∀ a b c : Bool, (a ^^ b) = ((a ^^ c) ^^ (b ^^ c)) := by decide
  constructor
  · intro h
    exact ⟨f x ^^ g x, fun i => solve _ _ _ _ (h i x)⟩
  · rintro ⟨b, hb⟩ i j
    rw [hb i, hb j, cancel (f i) (f j) b]

/-- Flip every answer exactly at the sites with a real gain. All comparisons
are unchanged but the other endpoint of the learned probe becomes constant. -/
theorem swapRoles {W X : Type} (f : W → X → Bool) (r v : X) (base : Bool) (gain : W → Bool)
    (fixed : ∀ w, f w r = base) (tracks : ∀ w, f w v = gain w) :
    ∃ g : W → X → Bool, (∀ w i j, (f w i ^^ f w j) = (g w i ^^ g w j)) ∧
      (∀ w, g w r = (base ^^ gain w) ∧ g w v = false) := by
  refine ⟨fun w i => f w i ^^ gain w, fun w => ?_, fun w => ?_⟩
  · exact (sameComparisons r _ _).mpr ⟨gain w, fun _ => rfl⟩
  · simp [fixed w, tracks w]

noncomputable def atSite (k c : ℝ) (p : Point) : Bool :=
  decide (c ≤ 17 * ((p.1 : ℝ) - 11) + k * ((p.2 : ℝ) - 11))

private theorem reads (k c : ℝ) (p : Point) :
    atSite k c p = true ↔ high k c p.1 p.2 := by simp [atSite, high]

private theorem eqBits (x y : Bool) : x = y ↔ (x = true ↔ y = true) := by
  cases x <;> cases y <;> decide

private theorem eqSite (k c : ℝ) (p q : Point) :
    atSite k c p = atSite k c q ↔ (high k c p.1 p.2 ↔ high k c q.1 q.2) := by
  rw [eqBits, reads, reads]

private theorem asProp : ∀ b b' d d' : Bool,
    ((b ^^ b') && (d ^^ d')) = true ↔ useful (b = true) (b' = true) (d = true) (d' = true) := by
  unfold useful
  decide

/-- From the same measured C rule to the exact equality probe across the whole rectangle. -/
theorem learns536 (k c : ℝ) (lo : -15 ≤ k) (hi : k ≤ 15)
    (bottom : -128 ≤ c) (top : c ≤ 128) (h : receipts (atSite k c ∘ m536)) :
    improved m536 (atSite k c ∘ m536) = true ↔
      atSite k c (19,4) = atSite k c (4,16) := by
  have reader := (twoReaders m536 (Or.inl rfl) _ h).2.2
  have a := (eqSite k c (19,20) (7,17)).mp h.1
  have b := (eqSite k c (6,6) (2,5)).mp h.2.1
  norm_num at a b
  obtain ⟨ref, proof⟩ := fixedNew k c lo hi bottom top a b
  rw [reader, asProp, eqSite]
  change useful (atSite k c (6,6) = true) (atSite k c (18,2) = true)
    (atSite k c (2,4) = true) (atSite k c (4,16) = true) ↔ _
  norm_num [reads]
  exact proof.trans (by simp [ref])

/-- The second menu uses inequality. Its old reference never changes. -/
theorem learns1460 (k c : ℝ) (lo : -15 ≤ k) (hi : k ≤ 15)
    (bottom : -128 ≤ c) (h : receipts (atSite k c ∘ m1460)) :
    improved m1460 (atSite k c ∘ m1460) = true ↔
      atSite k c (1,0) ≠ atSite k c (1,15) := by
  have reader := (twoReaders m1460 (Or.inr rfl) _ h).2.2
  have a := (eqSite k c (1,15) (0,2)).mp h.1
  have b := (eqSite k c (5,19) (10,18)).mp h.2.1
  have d := (eqSite k c (7,12) (7,0)).mp h.2.2
  norm_num at a b d
  obtain ⟨ref, proof⟩ := fixedOld k c lo hi bottom a b d
  rw [reader, asProp, Ne, eqSite]
  change useful (atSite k c (5,19) = true) (atSite k c (20,21) = true)
    (atSite k c (7,12) = true) (atSite k c (1,16) = true) ↔ _
  norm_num [reads]
  exact proof.trans (by simp [ref])

/-- Alignment of the integer witness calculation with the real-valued reader. -/
theorem sameThreshold (m : Menu) (w : Place) :
    marks m w = atSite w.1 w.2 ∘ m := by
  funext i
  rw [eqBits]
  simp only [marks, Function.comp_apply, reads, high, decide_eq_true_eq]
  norm_cast

/-- All internal decisions and their consequences depend only on comparisons. -/
theorem invariant (m : Menu) (f g : Bits)
    (agree : ∀ i j, (f i ^^ f j) = (g i ^^ g j)) : improved m f = improved m g := by
  have reading (j b) : predict m f j b = predict m g j b := by
    simp only [predict, agree]
  have action (b) : takesSecond m f b = takesSecond m g b := by
    simp only [takesSecond, reading]
  have outcomes (b) : result m f b = result m g b := by
    unfold result
    rw [action]
    split <;> apply agree
  simp only [improved, outcomes]

end Asked.TwoQuestions
