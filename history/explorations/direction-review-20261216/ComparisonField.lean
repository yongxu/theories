import FieldThreshold

/-!
# Evolving comparisons without field values

The sites and their four neighbours are still given. An update uses only
the sixteen comparisons across two neighbourhoods, counting tied slots.
-/

namespace ComparisonField

open FieldThreshold

abbrev Comparison := ℝ → ℝ → Prop

def profile (u : ℝ → ℝ) : Comparison := fun x y => u x ≤ u y

private def two (a b c d : Prop) : Prop :=
  ((a ∧ b) ∨ (c ∧ d)) ∨ ((a ∨ b) ∧ (c ∨ d))

private def three (a b c d : Prop) : Prop :=
  ((a ∨ b) ∧ (c ∨ d)) ∧ ((a ∧ b) ∨ (c ∧ d))

private def among (count : Prop → Prop → Prop → Prop → Prop)
    (h x : ℝ) (p : ℝ → Prop) : Prop :=
  count (p (x-2*h)) (p (x-h)) (p (x+h)) (p (x+2*h))

/-- At least three neighbours i of x each have at least two neighbours j of y
with r i j. The comparison witnesses may differ between rows. -/
def step (h : ℝ) (r : Comparison) : Comparison :=
  fun x y => among three h x (fun i => among two h y (r i))

def run (h : ℝ) (r : Comparison) : Nat → Comparison
  | 0 => r
  | n+1 => step h (run h r n)

private theorem lower (h y z : ℝ) (u : ℝ → ℝ) :
    among two h y (fun j => z ≤ u j) ↔ z ≤ advance h u y := by
  simp only [among, two, advance, second, le_max_iff, le_min_iff]

private theorem upper (h x z : ℝ) (u : ℝ → ℝ) :
    among three h x (fun i => u i ≤ z) ↔ advance h u x ≤ z := by
  simp only [among, three, advance, second, max_le_iff, min_le_iff]

theorem oneStep (h : ℝ) (u : ℝ → ℝ) :
    step h (profile u) = profile (advance h u) := by
  funext x y
  apply propext
  change among three h x (fun i => among two h y (fun j => u i ≤ u j)) ↔ _
  simp only [lower, upper, profile]

theorem allTimes (h : ℝ) (u : ℝ → ℝ) (n : Nat) :
    run h (profile u) n = profile (FieldThreshold.run h u n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, ih, oneStep, FieldThreshold.run]

/-- The class of equal amplitudes can itself be read from the relation. -/
theorem sameLevel (h : ℝ) (u : ℝ → ℝ) (n : Nat) (x y : ℝ) :
    (run h (profile u) n x y ∧ run h (profile u) n y x) ↔
      FieldThreshold.run h u n x = FieldThreshold.run h u n y := by
  rw [allTimes]
  exact le_antisymm_iff.symm

theorem futureIff (h : ℝ) (u v : ℝ → ℝ) :
    (∀ n, profile (FieldThreshold.run h u n) = profile (FieldThreshold.run h v n)) ↔
      profile u = profile v := by
  constructor
  · exact fun eq => eq 0
  · intro eq n
    rw [← allTimes, ← allTimes, eq]

/-- A fixed external threshold separates the two initial fields, although
no comparison between sites at any common time can distinguish them. -/
theorem ruler (h : ℝ) :
    (∀ n, profile (FieldThreshold.run h (fun x => x) n) =
      profile (FieldThreshold.run h (fun x => 2*x) n)) ∧
    read h 2 3 (fun x => x) 0 ≠ read h 2 3 (fun x => 2*x) 0 := by
  refine ⟨(futureIff h _ _).mpr ?_, by unfold FieldThreshold.read; norm_num⟩
  funext x y
  apply propext
  unfold profile
  constructor <;> intro h <;> linarith

/-! No amplitude function is assumed below. The comparison need only be
transitive and total. Sites still supply the geometry of the four slots. -/

def Ranked (r : Comparison) : Prop :=
  (∀ ⦃x y z⦄, r x y → r y z → r x z) ∧ ∀ x y, r x y ∨ r y x

def signature (r : Comparison) (x : ℝ) : Set ℝ := {y | r y x}

variable {r : Comparison}

theorem signatureSubset (hr : Ranked r) (x y : ℝ) :
    signature r x ⊆ signature r y ↔ r x y := by
  constructor
  · exact fun sub => sub (show x ∈ signature r x from (hr.2 x x).elim id id)
  · exact fun xy _ z => hr.1 z xy

theorem signatureEq (hr : Ranked r) (x y : ℝ) :
    signature r x = signature r y ↔ r x y ∧ r y x := by
  rw [Set.Subset.antisymm_iff, signatureSubset hr, signatureSubset hr]

open scoped Classical

private noncomputable def lo (r : Comparison) (x y : ℝ) := if r x y then x else y
private noncomputable def hi (r : Comparison) (x y : ℝ) := if r x y then y else x

private theorem loRight (hr : Ranked r) (x y z : ℝ) :
    r z (lo r x y) ↔ r z x ∧ r z y := by
  unfold lo
  split <;> rename_i h
  · exact ⟨fun a => ⟨a, hr.1 a h⟩, And.left⟩
  · exact ⟨fun b => ⟨hr.1 b ((hr.2 x y).resolve_left h), b⟩, And.right⟩

private theorem hiRight (hr : Ranked r) (x y z : ℝ) :
    r z (hi r x y) ↔ r z x ∨ r z y := by
  unfold hi
  split <;> rename_i h
  · exact ⟨Or.inr, fun e => e.elim (fun a => hr.1 a h) id⟩
  · exact ⟨Or.inl, fun e => e.elim id (fun b => hr.1 b ((hr.2 x y).resolve_left h))⟩

private theorem loLeft (hr : Ranked r) (x y z : ℝ) :
    r (lo r x y) z ↔ r x z ∨ r y z := by
  unfold lo
  split <;> rename_i h
  · exact ⟨Or.inl, fun e => e.elim id (fun b => hr.1 h b)⟩
  · exact ⟨Or.inr, fun e => e.elim (fun a => hr.1 ((hr.2 x y).resolve_left h) a) id⟩

private theorem hiLeft (hr : Ranked r) (x y z : ℝ) :
    r (hi r x y) z ↔ r x z ∧ r y z := by
  unfold hi
  split <;> rename_i h
  · exact ⟨fun b => ⟨hr.1 h b, b⟩, And.right⟩
  · exact ⟨fun a => ⟨a, hr.1 ((hr.2 x y).resolve_left h) a⟩, And.left⟩

/-- Choose a representative of the second-highest slot, breaking ties
by position in the comparison tree. -/
noncomputable def picker (r : Comparison) (h x : ℝ) : ℝ :=
  let a := x-2*h
  let b := x-h
  let c := x+h
  let d := x+2*h
  hi r (hi r (lo r a b) (lo r c d)) (lo r (hi r a b) (hi r c d))

theorem pickerSlot (r : Comparison) (h x : ℝ) :
    picker r h x ∈ ({x-2*h, x-h, x+h, x+2*h} : Set ℝ) := by
  let s : Set ℝ := {x-2*h, x-h, x+h, x+2*h}
  have l {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) : lo r a b ∈ s := by
    unfold lo; split <;> assumption
  have g {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) : hi r a b ∈ s := by
    unfold hi; split <;> assumption
  have a : x-2*h ∈ s := by simp [s]
  have b : x-h ∈ s := by simp [s]
  have c : x+h ∈ s := by simp [s]
  have d : x+2*h ∈ s := by simp [s]
  exact g (g (l a b) (l c d)) (l (g a b) (g c d))

theorem pickStep (hr : Ranked r) (h x y : ℝ) :
    step h r x y ↔ r (picker r h x) (picker r h y) := by
  have cut (i : ℝ) : among two h y (r i) ↔ r i (picker r h y) := by
    simp only [among, two, picker, loRight hr, hiRight hr]
  simp only [step, cut]
  simp only [among, three, picker, loLeft hr, hiLeft hr]

theorem stepRanked (hr : Ranked r) (h : ℝ) : Ranked (step h r) := by
  constructor
  · intro x y z xy yz
    exact (pickStep hr h x z).mpr
      (hr.1 ((pickStep hr h x y).mp xy) ((pickStep hr h y z).mp yz))
  · intro x y
    rw [pickStep hr, pickStep hr]
    exact hr.2 _ _

theorem runRanked (hr : Ranked r) (h : ℝ) (n : Nat) : Ranked (run h r n) := by
  induction n with
  | zero => exact hr
  | succ n ih => exact stepRanked ih h

/-- The entire lower set pulls back through the selected slots. -/
theorem signatureStep (hr : Ranked r) (h x : ℝ) :
    signature (step h r) x = picker r h ⁻¹' signature r (picker r h x) :=
  Set.ext fun y => pickStep hr h y x

def level (r : Comparison) (x : ℝ) : Set ℝ := {y | signature r y = signature r x}

/-- Each new class is the inverse image of an old one. Thus distinct
classes at the next tick require distinct classes at this tick. -/
theorem levelStep (hr : Ranked r) (h x : ℝ) :
    level (step h r) x = picker r h ⁻¹' level r (picker r h x) := by
  apply Set.ext
  intro y
  change signature (step h r) y = signature (step h r) x ↔
    signature r (picker r h y) = signature r (picker r h x)
  rw [signatureEq (stepRanked hr h), signatureEq hr, pickStep hr, pickStep hr]

/-- The two sites 0 and 1 start tied. Only 0 receives both high votes. -/
theorem membersSeparate :
    ∃ r, Ranked r ∧ (r 0 1 ∧ r 1 0) ∧ ¬ step 1 r 0 1 := by
  let u : ℝ → ℝ := fun x => if x = -2 ∨ x = -1 then 1 else 0
  refine ⟨profile u, ⟨fun _ _ _ => le_trans, fun _ _ => le_total _ _⟩, ?_, ?_⟩
  · norm_num [profile, u]
  · rw [oneStep]
    norm_num [profile, advance, second, u, min_def, max_def]

#print axioms oneStep
#print axioms allTimes
#print axioms sameLevel
#print axioms futureIff
#print axioms ruler
#print axioms signatureSubset
#print axioms signatureEq
#print axioms pickerSlot
#print axioms pickStep
#print axioms stepRanked
#print axioms runRanked
#print axioms signatureStep
#print axioms levelStep
#print axioms membersSeparate

end ComparisonField
