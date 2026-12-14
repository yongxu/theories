import Wave
import Departure

namespace Contact
open Wave Equiv Three Three.Site
open scoped Matrix

/-- Any number of interactions of the two survivors can change their joint state
iff some basis pulse already detects the difference between the two orders. -/
theorem survivor_test {N I : Type*} [Fintype N] [DecidableEq N] (s : I → Perm N) (i j : I) :
    live s i j ↔ ∃ k, minus (U (s i)) (U (s j)) (pulse k) ≠ 0 := by
  rw [live_iff, ← all_dark_iff, not_forall]

/-- The skipped run below is in the normal form proved in Three.skip. -/
theorem from_record :
    (∀ v, minus (U (stored apart left)) (U (stored apart right)) v = 0) ∧
    minus (U (stored together left)) (U (stored together right)) (pulse 0) =
      (1 / 2 : ℂ) • (pulse 1 - pulse (3 : M)) ∧
    density (U (returned together left) *ᵥ pulse 0) 0 0 = 1 ∧
    density (U ((update (setup together) left c) left) *ᵥ pulse 0) 0 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [no_return.1]
    exact experiment.1
  · rw [amplitudes]
    rfl
  · rw [on_pulse, seen.2.1]
    simp [density, pulse]
  · rw [(skip together).2, on_pulse]
    change density (pulse (1 : M)) 0 0 = 0
    simp [density, pulse]

/-- The *change* propagated by a contact when histories differ on both inputs.
The two factors can cancel. The last multiplier is the residual caused by
changing the source, evaluated on the old output. -/
theorem split_change {G : Type*} [Group G] (g g' x x' : G) :
    carry g' x' * (carry g x)⁻¹ =
      carry g' (x' * x⁻¹) * residual (g' * g⁻¹) (carry g x) := by
  unfold residual carry
  group

/-- Two changed inputs can even restore exactly the old output. -/
theorem cancellation_iff {G : Type*} [Group G] (g g' x x' : G) :
    carry g' x' = carry g x ↔ x' = carry (g'⁻¹ * g) x := by
  rw [compose]
  constructor
  · intro h
    rw [← h, undo]
  · rintro rfl
    rw [← compose, mul_inv_cancel]
    simp [carry]

/-- With all participants retained, no operation can become permanently
ineffective just through contact. Undoing the history is an allowed continuation. -/
theorem permanent {G I : Type*} [Group G] [DecidableEq I]
    {s t : I → G} (ht : Reach s t) (i j : I) :
    (∀ u, Reach t u → ¬live u i j) ↔ (∀ u, Reach s u → ¬live u i j) :=
  ⟨fun h u hu => h u (ht.reverse.trans hu), fun h u hu => h u (ht.trans hu)⟩

/-- The fourth action is now performed on the surviving pair alone. -/
def lastInput (s : Site → Op) : Op :=
  let pair := keep s left right
  update pair true (pair false) true

def prepare (s : Site → Op) : Site → Op := update s left (s middle)
def imprint (s : Site → Op) : Site → Op := update s right (s left)
def restore (s : Site → Op) : Site → Op := update s left (s middle)⁻¹

theorem intervention (b : Op) :
    restore (imprint (prepare (setup b))) = stored b ∧
    restore (prepare (setup b)) = setup b ∧
    lastInput (restore (imprint (prepare (setup b)))) = returned b left ∧
    lastInput (restore (prepare (setup b))) = a := by
  have yes : restore (imprint (prepare (setup b))) = stored b := by
    funext k
    cases k <;> simp [restore, imprint, prepare, update, setup, stored, undo]
  have no : restore (prepare (setup b)) = setup b := (skip b).1
  refine ⟨yes, no, ?_, ?_⟩
  · rw [yes]
    simp [lastInput, returned, keep, update]
  · rw [no]
    simpa [lastInput, keep, update, setup] using (fixed c a).mpr initial.1.symm

theorem handed_over :
    lastInput (restore (imprint (prepare (setup together)))) 0 = 0 ∧
    lastInput (restore (prepare (setup together))) 0 = 1 ∧
    lastInput (restore (imprint (prepare (setup apart)))) =
      lastInput (restore (prepare (setup apart))) := by
  rw [(intervention together).2.2.1, (intervention together).2.2.2,
    (intervention apart).2.2.1, (intervention apart).2.2.2, no_return.2]
  exact ⟨seen.2.1, seen.2.2, rfl⟩

theorem phase_nonzero {N : Type*} [Fintype N] [DecidableEq N]
    (A B : Matrix N N ℂ) (h : A * B = -(B * A))
    (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) {v : N → ℂ} (hv : v ≠ 0) :
    density ((A * B) *ᵥ v) = density ((B * A) *ᵥ v) ∧ minus A B v ≠ 0 := by
  refine ⟨(phase_boundary A B h v).1, ?_⟩
  rw [(phase_boundary A B h v).2, ← Matrix.mulVec_mulVec]
  intro e
  apply hv
  have cancel := congrArg (fun u => Aᴴ *ᵥ (Bᴴ *ᵥ u)) e
  dsimp only at cancel
  rwa [Matrix.mulVec_mulVec _ Bᴴ, hb, Matrix.one_mulVec, Matrix.mulVec_mulVec,
    ha, Matrix.one_mulVec, Matrix.mulVec_zero, Matrix.mulVec_zero] at cancel

/-- Handing over a recipe is weaker than retaining changed operations.
If the two available primitives commute then every circuit made solely from
them, including inverse calls, commutes with the first one. -/
inductive Recipe {G : Type*} [Group G] (p q : G) : G → Prop
  | left : Recipe p q p
  | right : Recipe p q q
  | idle : Recipe p q 1
  | invert {x} : Recipe p q x → Recipe p q x⁻¹
  | join {x y} : Recipe p q x → Recipe p q y → Recipe p q (x * y)

theorem recipe_limit {G : Type*} [Group G] {p q x : G} (h : Commute p q)
    (r : Recipe p q x) : Commute p x := by
  induction r with
  | left => exact .refl _
  | right => exact h
  | idle => exact Commute.one_right _
  | invert _ ih => exact ih.inv_right
  | join _ _ u v => exact u.mul_right v

theorem need_retention : ¬Recipe a c (stored together right) := by
  intro r
  exact (live_iff _ _ _).mp after_departure.2.1.2 (recipe_limit initial.1 r)

end Contact
