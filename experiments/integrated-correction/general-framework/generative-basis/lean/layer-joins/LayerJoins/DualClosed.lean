import LayerJoins.FinitelyGeneratedCones

/-!
# Dual-closed cones and bounded states

Row SX, 30 November 2026. Notions for base-norm spaces whose positive cone need not be finitely
generated, stated with functionals only (no topology on the space), and two facts about them in
finite dimension, each proved by a compactness argument in coordinates:

* `exists_atom`: with bounded states, some nonzero positive functional is an atom (an extreme
  point of a compact base of the cone of positive functionals; Krein–Milman).
* `exists_maximizing_state`: with a dual-closed cone and bounded states, every functional attains
  its maximum on the states.

The notions:

* `PosFunctional B φ`: `φ` is nonnegative on the positive cone.
* `DualClosed B`: a vector at which every positive functional is nonnegative is positive (the cone
  is its own double dual).
* `BoundedStates B`: every functional is bounded on the positive cone by a multiple of the unit.
* `IsAtom B e`: a nonzero positive functional below which every positive functional is a multiple
  of it.
* `AllPairs B`: every pair of effects has a joint table.
-/

namespace LayerJoins

open OperationalSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `φ` is nonnegative on the positive cone of `B`. -/
def PosFunctional (B : BaseNormSpace V) (φ : V →ₗ[ℝ] ℝ) : Prop :=
  ∀ v, B.Pos v → 0 ≤ φ v

/-- The positive cone is its own double dual: a vector at which every positive functional is
nonnegative is positive. -/
def DualClosed (B : BaseNormSpace V) : Prop :=
  ∀ w : V, (∀ φ : V →ₗ[ℝ] ℝ, PosFunctional B φ → 0 ≤ φ w) → B.Pos w

/-- Every functional is bounded on the positive cone by a multiple of the unit. -/
def BoundedStates (B : BaseNormSpace V) : Prop :=
  ∀ φ : V →ₗ[ℝ] ℝ, ∃ t : ℝ, ∀ v, B.Pos v → φ v ≤ t * B.unit v

/-- A nonzero positive functional `e` such that every positive functional `g` with `e - g`
positive is a multiple of `e`. -/
def IsAtom (B : BaseNormSpace V) (e : V →ₗ[ℝ] ℝ) : Prop :=
  PosFunctional B e ∧ e ≠ 0 ∧
    ∀ g : V →ₗ[ℝ] ℝ, PosFunctional B g → PosFunctional B (e - g) → ∃ c : ℝ, g = c • e

/-- Every pair of effects of `B` has a joint table. -/
def AllPairs (B : BaseNormSpace V) : Prop :=
  ∀ e f : Effect B, JointEffectCompatible B e f

/-! ## Strict unit and atoms -/

/-- If every functional is bounded on the positive cone by a multiple of the unit
(`BoundedStates B`), the unit is strictly positive at every nonzero positive vector. -/
theorem strictUnit_of_boundedStates {B : BaseNormSpace V} (h : BoundedStates B) :
    StrictUnit B := by
  intro w hw hne
  rcases (B.unit_nonneg hw).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℝ hne
    obtain ⟨t, ht⟩ := h φ
    obtain ⟨s, hs⟩ := h (-φ)
    have h1 := ht w hw
    have h2 := hs w hw
    rw [← heq, mul_zero] at h1 h2
    have h2' : 0 ≤ φ w := by simpa using h2
    exact hφ (le_antisymm h1 h2')

/-- On a nontrivial space, under `BoundedStates B`, the unit functional is not zero. -/
theorem unit_ne_zero_of_nontrivial [Nontrivial V] {B : BaseNormSpace V} (h : BoundedStates B) :
    B.unit ≠ 0 := by
  intro hu
  have hsu := strictUnit_of_boundedStates h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨p, q, hp, hq, rfl⟩ := B.generating v
  by_cases hp0 : p = 0
  · have hq0 : q ≠ 0 := by
      rintro rfl
      exact hv (by simp [hp0])
    have := hsu q hq hq0
    rw [hu] at this
    simp at this
  · have := hsu p hp hp0
    rw [hu] at this
    simp at this

/-- For a finite basis `b` of `V`, some positive vector `x₀` satisfies `|φ (b i)| ≤ φ x₀` for
every positive functional `φ` and every `i` (write `b i = p i - q i` with `p i`, `q i` positive and
take `x₀ = Σ (p i + q i)`). -/
theorem exists_dominating_vector (B : BaseNormSpace V) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ V) :
    ∃ x₀, B.Pos x₀ ∧ ∀ φ : V →ₗ[ℝ] ℝ, PosFunctional B φ → ∀ i, |φ (b i)| ≤ φ x₀ := by
  classical
  choose p q hp hq hpq using fun i => B.generating (b i)
  refine ⟨∑ i, (p i + q i),
    Finset.sum_induction _ B.Pos (fun _ _ => B.pos_add) B.pos_zero
      (fun i _ => B.pos_add (hp i) (hq i)), fun φ hφ i => ?_⟩
  rw [hpq i, map_sum, map_sub]
  have hle : φ (p i + q i) ≤ ∑ j, φ (p j + q j) :=
    Finset.single_le_sum (f := fun j => φ (p j + q j))
      (fun j _ => hφ _ (B.pos_add (hp j) (hq j))) (Finset.mem_univ i)
  rw [map_add] at hle
  have h1 := hφ _ (hp i)
  have h2 := hφ _ (hq i)
  rw [abs_le]
  constructor <;> linarith

/-- On a nontrivial finite-dimensional space, under `BoundedStates B`, the cone of positive
functionals has an atom: a nonzero positive functional `e` such that every positive `g` with
`e - g` positive is a multiple of `e`. -/
theorem exists_atom [FiniteDimensional ℝ V] [Nontrivial V] {B : BaseNormSpace V}
    (h : BoundedStates B) : ∃ e, IsAtom B e := by
  classical
  let b := Module.finBasis ℝ V
  obtain ⟨x₀, hx₀, hbd⟩ := exists_dominating_vector B b
  -- a positive functional vanishing at `x₀` is zero
  have hvan : ∀ φ : V →ₗ[ℝ] ℝ, PosFunctional B φ → φ x₀ = 0 → φ = 0 := by
    intro φ hφ h0
    refine b.ext fun i => ?_
    have := hbd φ hφ i
    rw [h0] at this
    simpa using abs_nonpos_iff.1 this
  have hux : 0 < B.unit x₀ := by
    rcases (B.unit_nonneg hx₀).lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd (hvan B.unit (fun v hv => B.unit_nonneg hv) heq.symm)
        (unit_ne_zero_of_nontrivial h)
  -- coordinates on the dual
  let E : (Fin (Module.finrank ℝ V) → ℝ) ≃ₗ[ℝ] (V →ₗ[ℝ] ℝ) := b.constr ℝ
  let K : Set (Fin (Module.finrank ℝ V) → ℝ) :=
    (⋂ v, ⋂ (_ : B.Pos v), {c | 0 ≤ E c v}) ∩ {c | E c x₀ = 1}
  have hmemK : ∀ c, c ∈ K ↔ PosFunctional B (E c) ∧ E c x₀ = 1 := by
    intro c
    simp only [K, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq, PosFunctional]
  have hcont : ∀ v, Continuous fun c : Fin (Module.finrank ℝ V) → ℝ => E c v := fun v =>
    LinearMap.continuous_of_finiteDimensional
      ((LinearMap.applyₗ (R := ℝ) v).comp E.toLinearMap)
  have hclosed : IsClosed K :=
    (isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_le continuous_const (hcont v)).inter (isClosed_eq (hcont x₀) continuous_const)
  have hbounded : Bornology.IsBounded K := by
    refine isBounded_iff_forall_norm_le.2 ⟨1, fun c hc => ?_⟩
    obtain ⟨hpos, h1⟩ := (hmemK c).1 hc
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    have := hbd (E c) hpos i
    rw [h1] at this
    have hci : E c (b i) = c i := b.constr_basis ℝ c i
    rw [hci] at this
    simpa [Real.norm_eq_abs] using this
  have hcompact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hclosed hbounded
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, E c₀ = (B.unit x₀)⁻¹ • B.unit := ⟨E.symm _, E.apply_symm_apply _⟩
  have hne : K.Nonempty := by
    refine ⟨c₀, (hmemK c₀).2 ⟨fun v hv => ?_, ?_⟩⟩
    · rw [hc₀, LinearMap.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hux.le) (B.unit_nonneg hv)
    · rw [hc₀, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hux.ne']
  obtain ⟨c, hc⟩ := hcompact.extremePoints_nonempty hne
  rw [mem_extremePoints] at hc
  obtain ⟨hcK, hext⟩ := hc
  obtain ⟨hpos, h1⟩ := (hmemK c).1 hcK
  refine ⟨E c, hpos, ?_, ?_⟩
  · intro h0
    rw [h0] at h1
    simp at h1
  · intro g hg heg
    have ha0 : 0 ≤ g x₀ := hg x₀ hx₀
    have ha1 : g x₀ ≤ 1 := by
      have := heg x₀ hx₀
      rw [LinearMap.sub_apply, h1] at this
      linarith
    rcases ha0.lt_or_eq with ha0 | ha0
    · rcases ha1.lt_or_eq with ha1 | ha1
      · -- `0 < g x₀ < 1`: `E c` is a proper convex combination of two points of the base
        have hb0 : 0 < 1 - g x₀ := by linarith
        obtain ⟨c₁, hE1⟩ : ∃ c₁, E c₁ = (g x₀)⁻¹ • g := ⟨E.symm _, E.apply_symm_apply _⟩
        obtain ⟨c₂, hE2⟩ : ∃ c₂, E c₂ = (1 - g x₀)⁻¹ • (E c - g) :=
          ⟨E.symm _, E.apply_symm_apply _⟩
        have hc₁ : c₁ ∈ K := by
          refine (hmemK c₁).2 ⟨fun v hv => ?_, ?_⟩
          · rw [hE1, LinearMap.smul_apply, smul_eq_mul]
            exact mul_nonneg (inv_nonneg.2 ha0.le) (hg v hv)
          · rw [hE1, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ ha0.ne']
        have hc₂ : c₂ ∈ K := by
          refine (hmemK c₂).2 ⟨fun v hv => ?_, ?_⟩
          · rw [hE2, LinearMap.smul_apply, smul_eq_mul]
            exact mul_nonneg (inv_nonneg.2 hb0.le) (heg v hv)
          · rw [hE2, LinearMap.smul_apply, smul_eq_mul, LinearMap.sub_apply, h1,
              inv_mul_cancel₀ hb0.ne']
        have hseg : c ∈ openSegment ℝ c₁ c₂ := by
          refine ⟨g x₀, 1 - g x₀, ha0, hb0, by ring, ?_⟩
          apply E.injective
          rw [map_add, map_smul, map_smul, hE1, hE2, smul_smul, smul_smul,
            mul_inv_cancel₀ ha0.ne', mul_inv_cancel₀ hb0.ne', one_smul, one_smul,
            add_sub_cancel]
        obtain ⟨hc1, -⟩ := hext c₁ hc₁ c₂ hc₂ hseg
        refine ⟨g x₀, ?_⟩
        have hEq : (g x₀)⁻¹ • g = E c := by rw [← hE1, hc1]
        rw [← hEq, smul_smul, mul_inv_cancel₀ ha0.ne', one_smul]
      · -- `g x₀ = 1`: `E c - g` vanishes at `x₀`, hence is zero
        refine ⟨1, ?_⟩
        have hz := hvan (E c - g) heg (by rw [LinearMap.sub_apply, h1, ha1, sub_self])
        rw [one_smul]
        exact (sub_eq_zero.1 hz).symm
    · -- `g x₀ = 0`: `g` is zero
      refine ⟨0, ?_⟩
      rw [zero_smul]
      exact hvan g hg ha0.symm

/-! ## States and maximizing states -/

/-- On a nontrivial `V`, under `BoundedStates B`, a state exists: a positive vector of unit one. -/
theorem exists_state [Nontrivial V] {B : BaseNormSpace V} (h : BoundedStates B) :
    ∃ y, B.Pos y ∧ B.unit y = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨p, q, hp, hq, rfl⟩ := B.generating v
  have key : ∃ w, B.Pos w ∧ w ≠ 0 := by
    by_cases hp0 : p = 0
    · refine ⟨q, hq, fun hq0 => hv ?_⟩
      rw [hp0, hq0, sub_zero]
    · exact ⟨p, hp, hp0⟩
  obtain ⟨w, hw, hne⟩ := key
  have hpos := strictUnit_of_boundedStates h _ hw hne
  refine ⟨(B.unit w)⁻¹ • w, B.pos_smul (inv_nonneg.2 hpos.le) hw, ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne']

/-- For finite-dimensional nontrivial `V`, under `DualClosed B` and `BoundedStates B`, every
functional `e` attains its maximum over the states `{v | B.Pos v ∧ B.unit v = 1}`. In the
coordinates of a basis the states form a closed set (`DualClosed B` makes the cone an
intersection of closed half-spaces) inside a product of closed intervals (`BoundedStates B` at
each coordinate functional and its negative), hence a compact set, nonempty by `exists_state`. -/
theorem exists_maximizing_state [FiniteDimensional ℝ V] [Nontrivial V] {B : BaseNormSpace V}
    (hdc : DualClosed B) (hbs : BoundedStates B) (e : V →ₗ[ℝ] ℝ) :
    ∃ y, B.Pos y ∧ B.unit y = 1 ∧ ∀ z, B.Pos z → B.unit z = 1 → e z ≤ e y := by
  set b := Module.finBasis ℝ V
  set E : V ≃ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := b.equivFun
  -- the states in coordinates
  set S : Set (Fin (Module.finrank ℝ V) → ℝ) :=
    {c | B.Pos (E.symm c) ∧ B.unit (E.symm c) = 1} with hS
  have hcont : ∀ φ : V →ₗ[ℝ] ℝ, Continuous fun c => φ (E.symm c) := fun φ =>
    LinearMap.continuous_of_finiteDimensional (φ ∘ₗ E.symm.toLinearMap)
  -- closed
  have hS' : S = (⋂ φ : V →ₗ[ℝ] ℝ, ⋂ (_ : PosFunctional B φ), {c | 0 ≤ φ (E.symm c)}) ∩
      {c | B.unit (E.symm c) = 1} := by
    ext c
    simp only [hS, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun hc => ⟨fun φ hφ => hφ _ hc.1, hc.2⟩, fun hc => ⟨hdc _ hc.1, hc.2⟩⟩
  have hclosed : IsClosed S := by
    rw [hS']
    exact (isClosed_iInter fun φ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (hcont φ)).inter (isClosed_eq (hcont B.unit) continuous_const)
  -- inside a box
  choose t ht using fun i => hbs (b.coord i)
  choose s hs using fun i => hbs (-b.coord i)
  have hsub : S ⊆ Set.univ.pi fun i => Set.Icc (-s i) (t i) := by
    intro c hc i _
    have hci : b.coord i (E.symm c) = c i := by
      rw [b.coord_apply, ← b.equivFun_apply]
      exact congrFun (E.apply_symm_apply c) i
    have h1 := ht i _ hc.1
    have h2 := hs i _ hc.1
    rw [hc.2, mul_one, hci] at h1
    rw [hc.2, mul_one, LinearMap.neg_apply, hci] at h2
    exact ⟨by linarith, h1⟩
  have hcompact : IsCompact S :=
    (isCompact_univ_pi fun i => isCompact_Icc).of_isClosed_subset hclosed hsub
  -- nonempty
  obtain ⟨y₀, hy₀, hu₀⟩ := exists_state hbs
  have hne : S.Nonempty := ⟨E y₀, by simp [hS, hy₀, hu₀]⟩
  obtain ⟨c, hc, hmax⟩ := hcompact.exists_isMaxOn hne (hcont e).continuousOn
  refine ⟨E.symm c, hc.1, hc.2, fun z hz hzu => ?_⟩
  have hzS : E z ∈ S := by simp [hS, hz, hzu]
  simpa using hmax hzS

end LayerJoins

#print axioms LayerJoins.strictUnit_of_boundedStates
#print axioms LayerJoins.unit_ne_zero_of_nontrivial
#print axioms LayerJoins.exists_dominating_vector
#print axioms LayerJoins.exists_atom
#print axioms LayerJoins.exists_state
#print axioms LayerJoins.exists_maximizing_state
