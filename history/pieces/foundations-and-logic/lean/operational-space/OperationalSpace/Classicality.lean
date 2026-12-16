import OperationalSpace.Base
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Core Kernel II — Matrix-Free Operational Classicality & Tier +1 Predicates (`OperationalSpace.Classicality`)

Wave 1, Core Kernel II, 28 November 2026. Defines 100% matrix-free operational
effects, instruments, bipartite composites, and all four Tier +1 classical/commutative separation
predicates directly over `OperationalSpace.Base` (zero `Matrix`, zero `Complex`, zero upward
imports into `UniversalKernel.*`, `ObservationalFidelity`, or `QuantumOperatorLayer`):

1. **Operational Effects & Universal Operational Bound (`Effect`, `abs_signed_effect_le_baseSeminorm`,
   `abs_effect_diff_le_baseDist`):**
   Positive linear functionals bounded by `B.trace` on `B.cone`, evaluating in `[0, 1]` on states,
   obeying `|2 * e.form x - B.trace x| ≤ B.baseSeminorm x` and the universal Helstrom bound
   `|e.eval ρ - e.eval σ| ≤ B.baseDist ρ.val σ.val`.
2. **Tier +1 Predicate 1 (`BinaryEffectCompatible`):**
   Intrinsic 4-outcome positive joint refinement of two binary effects `e, f : Effect B`.
3. **Tier +1 Predicate 2 (`OperationalInstrument`, `InstrumentNonDisturbing`,
   `binaryEffectCompatible_of_nonDisturbing_binary`):**
   Finite-outcome positive instruments summing to a trace-preserving `totalChannel`, non-disturbance
   of every effect on every state, and the matrix-free universal information-disturbance theorem
   showing every non-disturbing binary instrument renders its measured effect jointly compatible
   with every effect `f : Effect B`.
4. **Tier +1 Predicate 3 (`BipartiteComposite`, `chshValue`, `CHSHBounded`,
   `prodForm_signed_abs_le_one`, `chsh_le_two_of_product_state`, `chsh_le_two_of_convex_product`,
   `chsh_le_two_of_separable`):**
   Intrinsic bipartite composite with marginal maps, product states, and a bilinear,
   trace-normalized, product-effect-positive observable pairing `prodForm`; derives
   `|prodForm (2e-u₁) (2f-u₂) s| ≤ 1` and `|CHSH| ≤ 4` universally, and proves `|CHSH| ≤ 2`
   universally for every product state and every finite convex combination of product states.
5. **Tier +1 Predicate 4 (`Broadcasts`, `StateBroadcastable`, `UniqueProductMarginal`,
   `no_cloning_of_product_dist_expansion`, `no_broadcasting_of_dist_expansion`):**
   Universal no-cloning and no-broadcasting obstructions derived in 4 lines directly from
   `PositiveUnitMap.baseDist_dpi`.

All declarations are named and non-private, use no `lemma`, `class`, `opaque`, `sorry`, `admit`,
`axiom`, `unsafe`, `native_decide`, or unnamed `instance`, and depend only on Lean's three
standard axioms via Mathlib.
-/

namespace OperationalSpace

open scoped BigOperators

universe u v w

/-! ## Section 1: Operational Effects & Universal Operational Norm / Helstrom Bounds -/

/-- Operational binary effect on a `BaseNormSpace`: a linear functional `form : V →ₗ[ℝ] ℝ`
satisfying `0 ≤ form x ≤ trace x` on the positive cone `B.cone`. -/
structure Effect {V : Type u} [AddCommGroup V] [Module ℝ V] (B : BaseNormSpace V) where
  form : V →ₗ[ℝ] ℝ
  nonneg_on_pos : ∀ {x : V}, B.cone x → 0 ≤ form x
  le_unit_on_pos : ∀ {x : V}, B.cone x → form x ≤ B.trace x

theorem Effect.ext {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    {e₁ e₂ : Effect B} (h : e₁.form = e₂.form) : e₁ = e₂ := by
  cases e₁
  cases e₂
  cases h
  rfl

/-- Zero effect (`0` on every vector). -/
def Effect.zero {V : Type u} [AddCommGroup V] [Module ℝ V] (B : BaseNormSpace V) : Effect B where
  form := 0
  nonneg_on_pos := fun _ => le_rfl
  le_unit_on_pos := fun hx => B.trace_nonneg hx

/-- Unit effect (`B.trace` on every vector, evaluating to `1` on every state). -/
def Effect.unitEff {V : Type u} [AddCommGroup V] [Module ℝ V] (B : BaseNormSpace V) : Effect B where
  form := B.trace
  nonneg_on_pos := fun hx => B.trace_nonneg hx
  le_unit_on_pos := fun _ => le_rfl

/-- Complement effect `u - e` representing the complementary binary outcome. -/
def Effect.complement {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (e : Effect B) : Effect B where
  form := B.trace - e.form
  nonneg_on_pos := fun hx => sub_nonneg.mpr (e.le_unit_on_pos hx)
  le_unit_on_pos := fun hx => by
    simp only [LinearMap.sub_apply]
    linarith [e.nonneg_on_pos hx]

theorem Effect.complement_form {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (e : Effect B) : e.complement.form = B.trace - e.form :=
  rfl

/-- Probability of effect `e` occurring in normalized state `s`. -/
def Effect.eval {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (e : Effect B) (s : State B) : ℝ :=
  e.form s.val

/-- Every effect evaluates within `[0, 1]` on every normalized state. -/
theorem Effect.eval_bounds {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (e : Effect B) (s : State B) : 0 ≤ e.eval s ∧ e.eval s ≤ 1 := by
  refine ⟨e.nonneg_on_pos s.pos, ?_⟩
  simpa [Effect.eval, s.unit_one] using e.le_unit_on_pos s.pos

/-- Complement evaluation identity `e.complement.eval s = 1 - e.eval s`. -/
theorem Effect.eval_complement {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (e : Effect B) (s : State B) : e.complement.eval s = 1 - e.eval s := by
  rw [Effect.eval, Effect.complement_form, LinearMap.sub_apply, s.unit_one, Effect.eval]

/-- Heisenberg-picture pullback of an effect along a positive unit map. -/
def Effect.pullback {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : PositiveUnitMap B₁ B₂) (e : Effect B₂) : Effect B₁ where
  form := e.form.comp Φ.map
  nonneg_on_pos := fun hx => e.nonneg_on_pos (Φ.maps_cone hx)
  le_unit_on_pos := fun hx => by
    simpa [LinearMap.comp_apply, Φ.preserves_trace] using e.le_unit_on_pos (Φ.maps_cone hx)

theorem Effect.eval_pullback {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : PositiveUnitMap B₁ B₂) (e : Effect B₂) (s : State B₁) :
    (e.pullback Φ).eval s = e.eval (Φ.applyState s) :=
  rfl

/-- Signed dichotomic observable `2 • e.form - B.trace` associated with binary effect `e`,
taking values in `[-1, 1]` on normalized states. -/
def Effect.signedForm {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (e : Effect B) : V →ₗ[ℝ] ℝ :=
  (2 : ℝ) • e.form - B.trace

theorem Effect.signedForm_apply {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (e : Effect B) (x : V) : e.signedForm x = 2 * e.form x - B.trace x := by
  simp [Effect.signedForm]

theorem Effect.abs_signedForm_on_pos {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (e : Effect B) {x : V} (hx : B.cone x) :
    |e.signedForm x| ≤ B.trace x := by
  rw [e.signedForm_apply, abs_le]
  exact ⟨by linarith [e.nonneg_on_pos hx], by linarith [e.le_unit_on_pos hx]⟩

theorem Effect.abs_signedForm_state {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (e : Effect B) (s : State B) :
    |e.signedForm s.val| ≤ 1 := by
  simpa [s.unit_one] using e.abs_signedForm_on_pos s.pos

/-- **Universal Operational Norm Bound (`abs_signed_effect_le_baseSeminorm`):**
For every binary effect `e : Effect B` and every vector `x : V`, the signed observable
`2 * e.form x - B.trace x` is bounded in absolute value by `B.baseSeminorm x`. -/
theorem abs_signed_effect_le_baseSeminorm {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (e : Effect B) (x : V) :
    |2 * e.form x - B.trace x| ≤ B.baseSeminorm x := by
  refine B.le_baseSeminorm fun p q hp hq hEq => ?_
  have hp_le : |2 * e.form p - B.trace p| ≤ B.trace p := by
    simpa [e.signedForm_apply] using e.abs_signedForm_on_pos hp
  have hq_le : |2 * e.form q - B.trace q| ≤ B.trace q := by
    simpa [e.signedForm_apply] using e.abs_signedForm_on_pos hq
  have hsub : 2 * e.form x - B.trace x = (2 * e.form p - B.trace p) - (2 * e.form q - B.trace q) := by
    rw [hEq, map_sub, map_sub]
    ring
  rw [hsub]
  exact (abs_sub _ _).trans (add_le_add hp_le hq_le)

/-- **Universal Helstrom / Operational Distinguishability Bound (`abs_effect_diff_le_baseDist`):**
No single binary effect can separate two normalized states by more than their operational base
distance `B.baseDist ρ.val σ.val`. -/
theorem abs_effect_diff_le_baseDist {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (e : Effect B) (ρ σ : State B) :
    |e.eval ρ - e.eval σ| ≤ B.baseDist ρ.val σ.val := by
  have hbound := abs_signed_effect_le_baseSeminorm e (ρ.val - σ.val)
  have hunit0 : B.trace (ρ.val - σ.val) = 0 := by
    rw [map_sub, ρ.unit_one, σ.unit_one, sub_self]
  have hdiff : 2 * e.form (ρ.val - σ.val) - B.trace (ρ.val - σ.val) = 2 * (e.eval ρ - e.eval σ) := by
    rw [map_sub, hunit0]
    simp only [Effect.eval]
    ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hbound
  unfold BaseNormSpace.baseDist
  linarith

/-! ## Section 2: Tier +1 Predicate 1 — Binary Effect Compatibility -/

/-- **Tier +1 Predicate 1 (`BinaryEffectCompatible`):**
Two binary effects `e, f : Effect B` are jointly measurable when a single 4-outcome positive
linear functional table `g : Bool × Bool → (V →ₗ[ℝ] ℝ)` recovers both `e`, `u - e`, `f`,
and `u - f` as exact marginals. -/
def BinaryEffectCompatible {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (e f : Effect B) : Prop :=
  ∃ g : Bool × Bool → (V →ₗ[ℝ] ℝ),
    (∀ ab x, B.cone x → 0 ≤ g ab x) ∧
    (∀ x, g (true, true) x + g (true, false) x = e.form x) ∧
    (∀ x, g (false, true) x + g (false, false) x = B.trace x - e.form x) ∧
    (∀ x, g (true, true) x + g (false, true) x = f.form x) ∧
    (∀ x, g (true, false) x + g (false, false) x = B.trace x - f.form x)

theorem binaryEffectCompatible_symm {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} {e f : Effect B}
    (h : BinaryEffectCompatible B e f) : BinaryEffectCompatible B f e := by
  rcases h with ⟨g, hpos, he1, he0, hf1, hf0⟩
  refine ⟨fun ab => g (ab.2, ab.1), fun ab x hx => hpos (ab.2, ab.1) x hx,
    hf1, hf0, he1, he0⟩

theorem binaryEffectCompatible_self {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (e : Effect B) : BinaryEffectCompatible B e e := by
  let g : Bool × Bool → (V →ₗ[ℝ] ℝ) := fun ab =>
    cond ab.1 (cond ab.2 e.form 0) (cond ab.2 0 (B.trace - e.form))
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · intro ab x hx
    rcases ab with ⟨a, b⟩
    cases a <;> cases b
    · exact sub_nonneg.mpr (e.le_unit_on_pos hx)
    · exact le_rfl
    · exact le_rfl
    · exact e.nonneg_on_pos hx
  · intro x; simp [g]
  · intro x; simp [g]
  · intro x; simp [g]
  · intro x; simp [g]

theorem binaryEffectCompatible_complement {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (e : Effect B) : BinaryEffectCompatible B e e.complement := by
  let g : Bool × Bool → (V →ₗ[ℝ] ℝ) := fun ab =>
    cond ab.1 (cond ab.2 0 e.form) (cond ab.2 (B.trace - e.form) 0)
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · intro ab x hx
    rcases ab with ⟨a, b⟩
    cases a <;> cases b
    · exact le_rfl
    · exact sub_nonneg.mpr (e.le_unit_on_pos hx)
    · exact e.nonneg_on_pos hx
    · exact le_rfl
  · intro x; simp [g]
  · intro x; simp [g]
  · intro x; simp [g, Effect.complement_form]
  · intro x; simp [g, Effect.complement_form]

/-- Channel pullback preserves binary effect compatibility in the Heisenberg picture. -/
theorem binaryEffectCompatible_pullback {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : PositiveUnitMap B₁ B₂) {e f : Effect B₂}
    (h : BinaryEffectCompatible B₂ e f) :
    BinaryEffectCompatible B₁ (e.pullback Φ) (f.pullback Φ) := by
  rcases h with ⟨g, hpos, he1, he0, hf1, hf0⟩
  refine ⟨fun ab => (g ab).comp Φ.map,
    fun ab x hx => hpos ab (Φ.map x) (Φ.maps_cone hx),
    fun x => he1 (Φ.map x),
    fun x => by simpa [Φ.preserves_trace] using he0 (Φ.map x),
    fun x => hf1 (Φ.map x),
    fun x => by simpa [Φ.preserves_trace] using hf0 (Φ.map x)⟩

/-! ## Section 3: Tier +1 Predicate 2 — Operational Instruments & Non-Disturbance -/

/-- Finite sums of cone elements remain inside `B.cone`. -/
theorem BaseNormSpace.pos_sum {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) {ι : Type v} (s : Finset ι) (f : ι → V)
    (hf : ∀ i ∈ s, B.cone (f i)) : B.cone (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using B.cone_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact B.cone_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Finite-outcome operational instrument: a family of positive linear branch maps whose sum
preserves the trace functional `B.trace`. -/
structure OperationalInstrument {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (κ : Type v) [Fintype κ] where
  branch : κ → (V →ₗ[ℝ] V)
  maps_pos : ∀ (k : κ) {x : V}, B.cone x → B.cone (branch k x)
  sum_preserves_unit : ∀ x : V, ∑ k : κ, B.trace (branch k x) = B.trace x

/-- Non-selective (average) positive unit map obtained by summing all instrument branches. -/
noncomputable def OperationalInstrument.totalChannel {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} {κ : Type v} [Fintype κ]
    (I : OperationalInstrument B κ) : PositiveUnitMap B B where
  map := ∑ k : κ, I.branch k
  maps_cone := fun hx => by
    rw [LinearMap.sum_apply]
    exact B.pos_sum Finset.univ (fun k => I.branch k _) fun k _ => I.maps_pos k hx
  preserves_trace := fun x => by
    rw [LinearMap.sum_apply, map_sum]
    exact I.sum_preserves_unit x

/-- Induced operational effect `x ↦ B.trace (I.branch k x)` associated with outcome `k : κ`. -/
def OperationalInstrument.branchEffect {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} {κ : Type v} [Fintype κ]
    (I : OperationalInstrument B κ) (k : κ) : Effect B where
  form := B.trace.comp (I.branch k)
  nonneg_on_pos := fun hx => B.trace_nonneg (I.maps_pos k hx)
  le_unit_on_pos := fun hx => by
    rw [← I.sum_preserves_unit]
    exact Finset.single_le_sum (fun j _ => B.trace_nonneg (I.maps_pos j hx)) (Finset.mem_univ k)

theorem OperationalInstrument.branchEffect_form {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} {κ : Type v} [Fintype κ]
    (I : OperationalInstrument B κ) (k : κ) :
    (I.branchEffect k).form = B.trace.comp (I.branch k) :=
  rfl

/-- **Tier +1 Predicate 2 (`InstrumentNonDisturbing`):**
An operational instrument `I` is non-disturbing when its non-selective average channel leaves
every effect probability invariant on every normalized state. -/
def InstrumentNonDisturbing {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) {κ : Type v} [Fintype κ] (I : OperationalInstrument B κ) : Prop :=
  ∀ (e : Effect B) (s : State B), e.eval (I.totalChannel.applyState s) = e.eval s

/-- Non-disturbance on normalized states extends linearly to all vectors `x : V` without
requiring separation or finite dimensionality. -/
theorem nonDisturbing_eval_eq_on_vec {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} {κ : Type v} [Fintype κ] {I : OperationalInstrument B κ}
    (hND : InstrumentNonDisturbing B I) (f : Effect B) (x : V) :
    f.form (I.totalChannel.map x) = f.form x := by
  have hpos : ∀ p : V, B.cone p → f.form (I.totalChannel.map p) = f.form p := by
    intro p hp
    rcases eq_or_lt_of_le (B.trace_nonneg hp) with hzero | hu_pos
    · have hfp0 : f.form p = 0 :=
        le_antisymm (by linarith [f.le_unit_on_pos hp]) (f.nonneg_on_pos hp)
      have htp_pos : B.cone (I.totalChannel.map p) := I.totalChannel.maps_cone hp
      have htu0 : B.trace (I.totalChannel.map p) = 0 := by
        rw [I.totalChannel.preserves_trace, ← hzero]
      have hftp0 : f.form (I.totalChannel.map p) = 0 :=
        le_antisymm (by linarith [f.le_unit_on_pos htp_pos]) (f.nonneg_on_pos htp_pos)
      rw [hftp0, hfp0]
    · let s : State B :=
        { val := (B.trace p)⁻¹ • p
          pos := B.cone_smul (inv_nonneg.mpr (le_of_lt hu_pos)) hp
          unit_one := by
            rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (ne_of_gt hu_pos)] }
      have hs : f.form (I.totalChannel.map ((B.trace p)⁻¹ • p)) = f.form ((B.trace p)⁻¹ • p) :=
        hND f s
      rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hs
      exact mul_left_cancel₀ (inv_ne_zero (ne_of_gt hu_pos)) hs
  obtain ⟨p, q, hp, hq, rfl⟩ := B.generating x
  rw [map_sub, map_sub, map_sub, hpos p hp, hpos q hq]

/-- **Universal Information-Disturbance Link (`binaryEffectCompatible_of_nonDisturbing_binary`):**
In any `BaseNormSpace`, a non-disturbing binary instrument renders its measured effect
`I.branchEffect true` jointly compatible with EVERY effect `f : Effect B` via sequential
measurement. -/
theorem binaryEffectCompatible_of_nonDisturbing_binary {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} {I : OperationalInstrument B Bool}
    (hND : InstrumentNonDisturbing B I) (f : Effect B) :
    BinaryEffectCompatible B (I.branchEffect true) f := by
  let g : Bool × Bool → (V →ₗ[ℝ] ℝ) := fun ab =>
    cond ab.1
      (cond ab.2 (f.form.comp (I.branch true)) (f.complement.form.comp (I.branch true)))
      (cond ab.2 (f.form.comp (I.branch false)) (f.complement.form.comp (I.branch false)))
  have hsum_unit : ∀ x : V, B.trace (I.branch true x) + B.trace (I.branch false x) = B.trace x := by
    intro x
    have h := I.sum_preserves_unit x
    simpa [Fintype.sum_bool] using h
  have htot : ∀ x : V, I.totalChannel.map x = I.branch true x + I.branch false x := by
    intro x
    change (∑ k : Bool, I.branch k) x = I.branch true x + I.branch false x
    rw [LinearMap.sum_apply, Fintype.sum_bool]
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · intro ab x hx
    rcases ab with ⟨a, b⟩
    cases a <;> cases b
    · exact f.complement.nonneg_on_pos (I.maps_pos false hx)
    · exact f.nonneg_on_pos (I.maps_pos false hx)
    · exact f.complement.nonneg_on_pos (I.maps_pos true hx)
    · exact f.nonneg_on_pos (I.maps_pos true hx)
  · intro x
    simp [g, Effect.complement_form, OperationalInstrument.branchEffect_form]
  · intro x
    simp only [g, cond_false, cond_true, LinearMap.comp_apply, Effect.complement_form,
      LinearMap.sub_apply, OperationalInstrument.branchEffect_form]
    linarith [hsum_unit x]
  · intro x
    have hnd := nonDisturbing_eval_eq_on_vec hND f x
    rw [htot x, map_add] at hnd
    simpa [g] using hnd
  · intro x
    have hnd := nonDisturbing_eval_eq_on_vec hND f x
    rw [htot x, map_add] at hnd
    simp only [g, cond_true, cond_false, LinearMap.comp_apply, Effect.complement_form,
      LinearMap.sub_apply]
    linarith [hsum_unit x, hnd]

/-- Contrapositive operational information-disturbance obstruction: if `I.branchEffect true`
is incompatible with any effect `f`, then `I` cannot be non-disturbing. -/
theorem incompatible_implies_instrument_disturbs {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} {I : OperationalInstrument B Bool} {f : Effect B}
    (hIncomp : ¬ BinaryEffectCompatible B (I.branchEffect true) f) :
    ¬ InstrumentNonDisturbing B I :=
  fun hND => hIncomp (binaryEffectCompatible_of_nonDisturbing_binary hND f)

/-! ## Section 4: Tier +1 Predicate 3 — Bipartite Composites & Universal CHSH Bounds -/

/-- Intrinsic matrix-free bipartite composite of two operational base-norm spaces `B₁, B₂`
into a joint space `B₁₂`, equipped with marginal maps, product states, and a bilinear,
trace-normalized, product-effect-positive functional pairing `prodForm` evaluating multiplicatively
on product states. -/
structure BipartiteComposite {V₁ : Type u} {V₂ : Type v} {V₁₂ : Type w}
    [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup V₁₂] [Module ℝ V₁₂]
    (B₁ : BaseNormSpace V₁) (B₂ : BaseNormSpace V₂) (B₁₂ : BaseNormSpace V₁₂) where
  margLeft : PositiveUnitMap B₁₂ B₁
  margRight : PositiveUnitMap B₁₂ B₂
  prodState : State B₁ → State B₂ → State B₁₂
  margLeft_prod : ∀ s₁ s₂, margLeft.applyState (prodState s₁ s₂) = s₁
  margRight_prod : ∀ s₁ s₂, margRight.applyState (prodState s₁ s₂) = s₂
  prodForm : (V₁ →ₗ[ℝ] ℝ) → (V₂ →ₗ[ℝ] ℝ) → (V₁₂ →ₗ[ℝ] ℝ)
  prodForm_prodState : ∀ φ ψ s₁ s₂,
    prodForm φ ψ (prodState s₁ s₂).val = φ s₁.val * ψ s₂.val
  prodForm_add_left : ∀ f₁ f₂ g x,
    prodForm (f₁ + f₂) g x = prodForm f₁ g x + prodForm f₂ g x
  prodForm_smul_left : ∀ (c : ℝ) f g x,
    prodForm (c • f) g x = c * prodForm f g x
  prodForm_add_right : ∀ f g₁ g₂ x,
    prodForm f (g₁ + g₂) x = prodForm f g₁ x + prodForm f g₂ x
  prodForm_smul_right : ∀ (c : ℝ) f g x,
    prodForm f (c • g) x = c * prodForm f g x
  prodForm_unit : ∀ x, prodForm B₁.trace B₂.trace x = B₁₂.trace x
  prodForm_pos : ∀ (e₁ : Effect B₁) (e₂ : Effect B₂) {x : V₁₂},
    B₁₂.cone x → 0 ≤ prodForm e₁.form e₂.form x

theorem BipartiteComposite.prodForm_sub_left {V₁ : Type u} {V₂ : Type v} {V₁₂ : Type w}
    [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup V₁₂] [Module ℝ V₁₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂} {B₁₂ : BaseNormSpace V₁₂}
    (C : BipartiteComposite B₁ B₂ B₁₂)
    (f₁ f₂ : V₁ →ₗ[ℝ] ℝ) (g : V₂ →ₗ[ℝ] ℝ) (x : V₁₂) :
    C.prodForm (f₁ - f₂) g x = C.prodForm f₁ g x - C.prodForm f₂ g x := by
  rw [sub_eq_add_neg, C.prodForm_add_left, ← neg_one_smul ℝ f₂, C.prodForm_smul_left]
  ring

theorem BipartiteComposite.prodForm_sub_right {V₁ : Type u} {V₂ : Type v} {V₁₂ : Type w}
    [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup V₁₂] [Module ℝ V₁₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂} {B₁₂ : BaseNormSpace V₁₂}
    (C : BipartiteComposite B₁ B₂ B₁₂)
    (f : V₁ →ₗ[ℝ] ℝ) (g₁ g₂ : V₂ →ₗ[ℝ] ℝ) (x : V₁₂) :
    C.prodForm f (g₁ - g₂) x = C.prodForm f g₁ x - C.prodForm f g₂ x := by
  rw [sub_eq_add_neg, C.prodForm_add_right, ← neg_one_smul ℝ g₂, C.prodForm_smul_right]
  ring

/-- Universal signed-observable cone bound derived from bilinearity, trace normalization, and
product-effect positivity (`prodForm_pos`): `|prodForm (2e - u₁) (2f - u₂) x| ≤ trace x`
for every `x ∈ B₁₂.cone`. -/
theorem BipartiteComposite.prodForm_signed_abs_le_unit {V₁ : Type u} {V₂ : Type v} {V₁₂ : Type w}
    [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup V₁₂] [Module ℝ V₁₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂} {B₁₂ : BaseNormSpace V₁₂}
    (C : BipartiteComposite B₁ B₂ B₁₂)
    (e : Effect B₁) (f : Effect B₂) {x : V₁₂} (hx : B₁₂.cone x) :
    |C.prodForm e.signedForm f.signedForm x| ≤ B₁₂.trace x := by
  have he_sum : e.form + e.complement.form = B₁.trace := by
    ext v
    rw [LinearMap.add_apply, Effect.complement_form, LinearMap.sub_apply]
    ring
  have hf_sum : f.form + f.complement.form = B₂.trace := by
    ext v
    rw [LinearMap.add_apply, Effect.complement_form, LinearMap.sub_apply]
    ring
  have he_diff : e.form - e.complement.form = e.signedForm := by
    ext v
    rw [LinearMap.sub_apply, Effect.complement_form, LinearMap.sub_apply, e.signedForm_apply]
    ring
  have hf_diff : f.form - f.complement.form = f.signedForm := by
    ext v
    rw [LinearMap.sub_apply, Effect.complement_form, LinearMap.sub_apply, f.signedForm_apply]
    ring
  have h11 : 0 ≤ C.prodForm e.form f.form x := C.prodForm_pos e f hx
  have h10 : 0 ≤ C.prodForm e.form f.complement.form x := C.prodForm_pos e f.complement hx
  have h01 : 0 ≤ C.prodForm e.complement.form f.form x := C.prodForm_pos e.complement f hx
  have h00 : 0 ≤ C.prodForm e.complement.form f.complement.form x :=
    C.prodForm_pos e.complement f.complement hx
  have htot :
      C.prodForm e.form f.form x + C.prodForm e.form f.complement.form x +
      C.prodForm e.complement.form f.form x + C.prodForm e.complement.form f.complement.form x =
      B₁₂.trace x := by
    calc
      C.prodForm e.form f.form x + C.prodForm e.form f.complement.form x +
          C.prodForm e.complement.form f.form x +
          C.prodForm e.complement.form f.complement.form x
          = C.prodForm e.form (f.form + f.complement.form) x +
            C.prodForm e.complement.form (f.form + f.complement.form) x := by
        rw [C.prodForm_add_right, C.prodForm_add_right]
        ring
      _ = C.prodForm (e.form + e.complement.form) (f.form + f.complement.form) x := by
        rw [C.prodForm_add_left]
      _ = C.prodForm B₁.trace B₂.trace x := by rw [he_sum, hf_sum]
      _ = B₁₂.trace x := C.prodForm_unit x
  have hsig :
      C.prodForm e.signedForm f.signedForm x =
      C.prodForm e.form f.form x - C.prodForm e.form f.complement.form x -
      C.prodForm e.complement.form f.form x + C.prodForm e.complement.form f.complement.form x := by
    calc
      C.prodForm e.signedForm f.signedForm x
          = C.prodForm (e.form - e.complement.form) (f.form - f.complement.form) x := by
        rw [← he_diff, ← hf_diff]
      _ = C.prodForm e.form (f.form - f.complement.form) x -
          C.prodForm e.complement.form (f.form - f.complement.form) x :=
        C.prodForm_sub_left _ _ _ _
      _ = C.prodForm e.form f.form x - C.prodForm e.form f.complement.form x -
          C.prodForm e.complement.form f.form x +
          C.prodForm e.complement.form f.complement.form x := by
        rw [C.prodForm_sub_right, C.prodForm_sub_right]
        ring
  rw [hsig, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Universal signed-observable state bound (`|prodForm (2e - u₁) (2f - u₂) s| ≤ 1`),
derived directly from bilinearity, `prodForm_unit`, and `prodForm_pos`. -/
theorem BipartiteComposite.prodForm_signed_abs_le_one {V₁ : Type u} {V₂ : Type v} {V₁₂ : Type w}
    [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup V₁₂] [Module ℝ V₁₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂} {B₁₂ : BaseNormSpace V₁₂}
    (C : BipartiteComposite B₁ B₂ B₁₂)
    (e : Effect B₁) (f : Effect B₂) (s : State B₁₂) :
    |C.prodForm e.signedForm f.signedForm s.val| ≤ 1 := by
  have h := C.prodForm_signed_abs_le_unit e f s.pos
  rwa [s.unit_one] at h

/-- Linear CHSH functional `A₀⊗B₀ + A₀⊗B₁ + A₁⊗B₀ - A₁⊗B₁` for signed observables
`Aᵢ = 2aᵢ - u₁`, `Bⱼ = 2bⱼ - u₂`. -/
def BipartiteComposite.chshForm {V₁ : Type u} {V₂ : Type v} {V₁₂ : Type w}
    [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup V₁₂] [Module ℝ V₁₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂} {B₁₂ : BaseNormSpace V₁₂}
    (C : BipartiteComposite B₁ B₂ B₁₂)
    (a₀ a₁ : Effect B₁) (b₀ b₁ : Effect B₂) : V₁₂ →ₗ[ℝ] ℝ :=
  C.prodForm a₀.signedForm b₀.signedForm +
  C.prodForm a₀.signedForm b₁.signedForm +
  C.prodForm a₁.signedForm b₀.signedForm -
  C.prodForm a₁.signedForm b₁.signedForm

/-- Operational CHSH expectation value of effects `(a₀, a₁)` and `(b₀, b₁)` on bipartite state `s`. -/
def BipartiteComposite.chshValue {V₁ : Type u} {V₂ : Type v} {V₁₂ : Type w}
    [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup V₁₂] [Module ℝ V₁₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂} {B₁₂ : BaseNormSpace V₁₂}
    (C : BipartiteComposite B₁ B₂ B₁₂)
    (a₀ a₁ : Effect B₁) (b₀ b₁ : Effect B₂) (s : State B₁₂) : ℝ :=
  C.chshForm a₀ a₁ b₀ b₁ s.val

/-- **Tier +1 Predicate 3 (`CHSHBounded`):**
Every bipartite state in `States` obeys the Bell-CHSH bound `|CHSH| ≤ 2` across all local
binary effects `(a₀, a₁)` and `(b₀, b₁)`. -/
def CHSHBounded {V₁ : Type u} {V₂ : Type v} {V₁₂ : Type w}
    [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup V₁₂] [Module ℝ V₁₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂} {B₁₂ : BaseNormSpace V₁₂}
    (C : BipartiteComposite B₁ B₂ B₁₂) (States : State B₁₂ → Prop) : Prop :=
  ∀ s, States s → ∀ a₀ a₁ b₀ b₁, |C.chshValue a₀ a₁ b₀ b₁ s| ≤ 2

/-- Universal algebraic CHSH ceiling `|CHSH| ≤ 4` for arbitrary states in any `BipartiteComposite`. -/
theorem chsh_le_four {V₁ : Type u} {V₂ : Type v} {V₁₂ : Type w}
    [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup V₁₂] [Module ℝ V₁₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂} {B₁₂ : BaseNormSpace V₁₂}
    (C : BipartiteComposite B₁ B₂ B₁₂)
    (a₀ a₁ : Effect B₁) (b₀ b₁ : Effect B₂) (s : State B₁₂) :
    |C.chshValue a₀ a₁ b₀ b₁ s| ≤ 4 := by
  have h00 := C.prodForm_signed_abs_le_one a₀ b₀ s
  have h01 := C.prodForm_signed_abs_le_one a₀ b₁ s
  have h10 := C.prodForm_signed_abs_le_one a₁ b₀ s
  have h11 := C.prodForm_signed_abs_le_one a₁ b₁ s
  rw [abs_le] at h00 h01 h10 h11 ⊢
  simp only [BipartiteComposite.chshValue, BipartiteComposite.chshForm,
    LinearMap.sub_apply, LinearMap.add_apply]
  exact ⟨by linarith, by linarith⟩

/-- Elementary real CHSH inequality: for `x₀, x₁, y₀, y₁ ∈ [-1, 1]`,
`|x₀ * y₀ + x₀ * y₁ + x₁ * y₀ - x₁ * y₁| ≤ 2`. -/
theorem abs_chsh_four_le_two {x₀ x₁ y₀ y₁ : ℝ}
    (hx₀ : |x₀| ≤ 1) (hx₁ : |x₁| ≤ 1) (hy₀ : |y₀| ≤ 1) (hy₁ : |y₁| ≤ 1) :
    |x₀ * y₀ + x₀ * y₁ + x₁ * y₀ - x₁ * y₁| ≤ 2 := by
  have hfac : x₀ * y₀ + x₀ * y₁ + x₁ * y₀ - x₁ * y₁ = x₀ * (y₀ + y₁) + x₁ * (y₀ - y₁) := by ring
  rw [hfac]
  have htri : |x₀ * (y₀ + y₁) + x₁ * (y₀ - y₁)| ≤ |y₀ + y₁| + |y₀ - y₁| :=
    calc
      |x₀ * (y₀ + y₁) + x₁ * (y₀ - y₁)|
          ≤ |x₀ * (y₀ + y₁)| + |x₁ * (y₀ - y₁)| := abs_add_le _ _
      _ = |x₀| * |y₀ + y₁| + |x₁| * |y₀ - y₁| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |y₀ + y₁| + 1 * |y₀ - y₁| :=
        add_le_add
          (mul_le_mul_of_nonneg_right hx₀ (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hx₁ (abs_nonneg _))
      _ = |y₀ + y₁| + |y₀ - y₁| := by ring
  have hy0b := abs_le.mp hy₀
  have hy1b := abs_le.mp hy₁
  have hsum : |y₀ + y₁| + |y₀ - y₁| ≤ 2 := by
    rcases le_total 0 (y₀ + y₁) with hp | hp <;> rcases le_total 0 (y₀ - y₁) with hm | hm
    · rw [abs_of_nonneg hp, abs_of_nonneg hm]; linarith
    · rw [abs_of_nonneg hp, abs_of_nonpos hm]; linarith
    · rw [abs_of_nonpos hp, abs_of_nonneg hm]; linarith
    · rw [abs_of_nonpos hp, abs_of_nonpos hm]; linarith
  exact htri.trans hsum

/-- **Universal Product-State CHSH Bound (`chsh_le_two_of_product_state`):**
Every product state `C.prodState s₁ s₂` in any `BipartiteComposite` obeys `|CHSH| ≤ 2`. -/
theorem chsh_le_two_of_product_state {V₁ : Type u} {V₂ : Type v} {V₁₂ : Type w}
    [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup V₁₂] [Module ℝ V₁₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂} {B₁₂ : BaseNormSpace V₁₂}
    (C : BipartiteComposite B₁ B₂ B₁₂)
    (s₁ : State B₁) (s₂ : State B₂)
    (a₀ a₁ : Effect B₁) (b₀ b₁ : Effect B₂) :
    |C.chshValue a₀ a₁ b₀ b₁ (C.prodState s₁ s₂)| ≤ 2 := by
  simp only [BipartiteComposite.chshValue, BipartiteComposite.chshForm,
    LinearMap.sub_apply, LinearMap.add_apply, C.prodForm_prodState]
  exact abs_chsh_four_le_two
    (a₀.abs_signedForm_state s₁) (a₁.abs_signedForm_state s₁)
    (b₀.abs_signedForm_state s₂) (b₁.abs_signedForm_state s₂)

/-- **Universal Convex-Product (Separable) CHSH Bound (`chsh_le_two_of_convex_product`):**
Any finite convex combination of product states in any `BipartiteComposite` obeys `|CHSH| ≤ 2`. -/
theorem chsh_le_two_of_convex_product {V₁ : Type u} {V₂ : Type v} {V₁₂ : Type w}
    [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup V₁₂] [Module ℝ V₁₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂} {B₁₂ : BaseNormSpace V₁₂}
    (C : BipartiteComposite B₁ B₂ B₁₂)
    {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i : ι, w i = 1)
    (s₁ : ι → State B₁) (s₂ : ι → State B₂)
    (s : State B₁₂)
    (hs : s.val = ∑ i : ι, w i • (C.prodState (s₁ i) (s₂ i)).val)
    (a₀ a₁ : Effect B₁) (b₀ b₁ : Effect B₂) :
    |C.chshValue a₀ a₁ b₀ b₁ s| ≤ 2 := by
  have heval : C.chshValue a₀ a₁ b₀ b₁ s =
      ∑ i : ι, w i * C.chshValue a₀ a₁ b₀ b₁ (C.prodState (s₁ i) (s₂ i)) := by
    simp only [BipartiteComposite.chshValue, hs, map_sum, map_smul, smul_eq_mul]
  rw [heval]
  calc
    |∑ i : ι, w i * C.chshValue a₀ a₁ b₀ b₁ (C.prodState (s₁ i) (s₂ i))|
        ≤ ∑ i : ι, |w i * C.chshValue a₀ a₁ b₀ b₁ (C.prodState (s₁ i) (s₂ i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, w i * |C.chshValue a₀ a₁ b₀ b₁ (C.prodState (s₁ i) (s₂ i))| := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (hw i)]
    _ ≤ ∑ i : ι, w i * 2 :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left
          (chsh_le_two_of_product_state C (s₁ i) (s₂ i) a₀ a₁ b₀ b₁) (hw i)
    _ = (∑ i : ι, w i) * 2 := (Finset.sum_mul _ _ _).symm
    _ = 2 := by rw [hsum, one_mul]

/-- A bipartite state is operationally separable when it is a finite convex combination of
product states `C.prodState (s₁ i) (s₂ i)`. -/
def IsSeparableState {V₁ : Type u} {V₂ : Type v} {V₁₂ : Type w}
    [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup V₁₂] [Module ℝ V₁₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂} {B₁₂ : BaseNormSpace V₁₂}
    (C : BipartiteComposite B₁ B₂ B₁₂) (s : State B₁₂) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (s₁ : Fin n → State B₁) (s₂ : Fin n → State B₂),
    (∀ i, 0 ≤ w i) ∧ (∑ i : Fin n, w i = 1) ∧
    s.val = ∑ i : Fin n, w i • (C.prodState (s₁ i) (s₂ i)).val

/-- Every separable bipartite state in any `BipartiteComposite` satisfies `CHSHBounded`. -/
theorem chsh_le_two_of_separable {V₁ : Type u} {V₂ : Type v} {V₁₂ : Type w}
    [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup V₁₂] [Module ℝ V₁₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂} {B₁₂ : BaseNormSpace V₁₂}
    (C : BipartiteComposite B₁ B₂ B₁₂) :
    CHSHBounded C (IsSeparableState C) := by
  rintro s ⟨n, w, s₁, s₂, hw, hsum, hs⟩ a₀ a₁ b₀ b₁
  exact chsh_le_two_of_convex_product C w hw hsum s₁ s₂ s hs a₀ a₁ b₀ b₁

/-- Binary convex mixture preserves the CHSH `≤ 2` bound. -/
theorem chsh_le_two_of_mixState {V₁ : Type u} {V₂ : Type v} {V₁₂ : Type w}
    [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup V₁₂] [Module ℝ V₁₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂} {B₁₂ : BaseNormSpace V₁₂}
    (C : BipartiteComposite B₁ B₂ B₁₂)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {ρ σ : State B₁₂} {a₀ a₁ : Effect B₁} {b₀ b₁ : Effect B₂}
    (hρ : |C.chshValue a₀ a₁ b₀ b₁ ρ| ≤ 2) (hσ : |C.chshValue a₀ a₁ b₀ b₁ σ| ≤ 2) :
    |C.chshValue a₀ a₁ b₀ b₁ (mixState lam h0 h1 ρ σ)| ≤ 2 := by
  have heval : C.chshValue a₀ a₁ b₀ b₁ (mixState lam h0 h1 ρ σ) =
      (1 - lam) * C.chshValue a₀ a₁ b₀ b₁ ρ + lam * C.chshValue a₀ a₁ b₀ b₁ σ := by
    rw [BipartiteComposite.chshValue, mixState_val, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, BipartiteComposite.chshValue, BipartiteComposite.chshValue]
  rw [heval]
  calc
    |(1 - lam) * C.chshValue a₀ a₁ b₀ b₁ ρ + lam * C.chshValue a₀ a₁ b₀ b₁ σ|
        ≤ |(1 - lam) * C.chshValue a₀ a₁ b₀ b₁ ρ| + |lam * C.chshValue a₀ a₁ b₀ b₁ σ| :=
      abs_add_le _ _
    _ = (1 - lam) * |C.chshValue a₀ a₁ b₀ b₁ ρ| + lam * |C.chshValue a₀ a₁ b₀ b₁ σ| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg h0]
    _ ≤ (1 - lam) * 2 + lam * 2 :=
      add_le_add
        (mul_le_mul_of_nonneg_left hρ (sub_nonneg.mpr h1))
        (mul_le_mul_of_nonneg_left hσ h0)
    _ = 2 := by ring

/-! ## Section 5: Tier +1 Predicate 4 — State Broadcasting & Universal No-Broadcasting Obstruction -/

/-- A positive unit map `Φ : PositiveUnitMap B B₂` broadcasts every state in `Fam` when
both bipartite marginals recover `s` identically. -/
def Broadcasts {V : Type u} {V₂ : Type v}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup V₂] [Module ℝ V₂]
    {B : BaseNormSpace V} {B₂ : BaseNormSpace V₂}
    (C : BipartiteComposite B B B₂) (Fam : State B → Prop)
    (Φ : PositiveUnitMap B B₂) : Prop :=
  ∀ s : State B, Fam s →
    C.margLeft.applyState (Φ.applyState s) = s ∧
    C.margRight.applyState (Φ.applyState s) = s

/-- **Tier +1 Predicate 4 (`StateBroadcastable`):**
A state family `Fam` is broadcastable when there exists a positive unit map `Φ` broadcasting `Fam`. -/
def StateBroadcastable {V : Type u} {V₂ : Type v}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup V₂] [Module ℝ V₂]
    {B : BaseNormSpace V} {B₂ : BaseNormSpace V₂}
    (C : BipartiteComposite B B B₂) (Fam : State B → Prop) : Prop :=
  ∃ Φ : PositiveUnitMap B B₂, Broadcasts C Fam Φ

/-- Pure-marginal uniqueness predicate: every bipartite state whose left and right marginals both
equal `s` must coincide with the product state `C.prodState s s`. -/
def UniqueProductMarginal {V : Type u} {V₂ : Type v}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup V₂] [Module ℝ V₂]
    {B : BaseNormSpace V} {B₂ : BaseNormSpace V₂}
    (C : BipartiteComposite B B B₂) (s : State B) : Prop :=
  ∀ ρ : State B₂,
    C.margLeft.applyState ρ = s → C.margRight.applyState ρ = s → ρ = C.prodState s s

/-- **Universal No-Cloning Obstruction (`no_cloning_of_product_dist_expansion`):**
Whenever cloning two states strictly expands operational base distance, no positive unit map
`Φ` can clone both states — immediate 4-line corollary of `PositiveUnitMap.baseDist_dpi`. -/
theorem no_cloning_of_product_dist_expansion {V : Type u} {V₂ : Type v}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup V₂] [Module ℝ V₂]
    {B : BaseNormSpace V} {B₂ : BaseNormSpace V₂}
    (C : BipartiteComposite B B B₂)
    (Φ : PositiveUnitMap B B₂)
    {s₁ s₂ : State B}
    (hexpand : B.baseDist s₁.val s₂.val <
      B₂.baseDist (C.prodState s₁ s₁).val (C.prodState s₂ s₂).val) :
    ¬ (Φ.applyState s₁ = C.prodState s₁ s₁ ∧ Φ.applyState s₂ = C.prodState s₂ s₂) := by
  rintro ⟨h1, h2⟩
  have hdpi := Φ.baseDist_dpi s₁ s₂
  rw [h1, h2] at hdpi
  linarith

/-- **Universal No-Broadcasting Obstruction (`no_broadcasting_of_dist_expansion`):**
If `s₁, s₂` belong to `Fam`, have unique product marginals, and satisfy strict product-distance
expansion `baseDist s₁ s₂ < baseDist (s₁ ⊗ s₁) (s₂ ⊗ s₂)`, then NO positive unit map `Φ` can
broadcast `Fam` — proved directly from `PositiveUnitMap.baseDist_dpi`. -/
theorem no_broadcasting_of_dist_expansion {V : Type u} {V₂ : Type v}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup V₂] [Module ℝ V₂]
    {B : BaseNormSpace V} {B₂ : BaseNormSpace V₂}
    (C : BipartiteComposite B B B₂) (Fam : State B → Prop)
    (Φ : PositiveUnitMap B B₂)
    {s₁ s₂ : State B} (hs₁ : Fam s₁) (hs₂ : Fam s₂)
    (huniq₁ : UniqueProductMarginal C s₁) (huniq₂ : UniqueProductMarginal C s₂)
    (hexpand : B.baseDist s₁.val s₂.val <
      B₂.baseDist (C.prodState s₁ s₁).val (C.prodState s₂ s₂).val) :
    ¬ Broadcasts C Fam Φ := by
  intro hB
  have h1 : Φ.applyState s₁ = C.prodState s₁ s₁ :=
    huniq₁ (Φ.applyState s₁) (hB s₁ hs₁).1 (hB s₁ hs₁).2
  have h2 : Φ.applyState s₂ = C.prodState s₂ s₂ :=
    huniq₂ (Φ.applyState s₂) (hB s₂ hs₂).1 (hB s₂ hs₂).2
  exact no_cloning_of_product_dist_expansion C Φ hexpand ⟨h1, h2⟩

theorem not_stateBroadcastable_of_dist_expansion {V : Type u} {V₂ : Type v}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup V₂] [Module ℝ V₂]
    {B : BaseNormSpace V} {B₂ : BaseNormSpace V₂}
    (C : BipartiteComposite B B B₂) (Fam : State B → Prop)
    {s₁ s₂ : State B} (hs₁ : Fam s₁) (hs₂ : Fam s₂)
    (huniq₁ : UniqueProductMarginal C s₁) (huniq₂ : UniqueProductMarginal C s₂)
    (hexpand : B.baseDist s₁.val s₂.val <
      B₂.baseDist (C.prodState s₁ s₁).val (C.prodState s₂ s₂).val) :
    ¬ StateBroadcastable C Fam := by
  rintro ⟨Φ, hB⟩
  exact no_broadcasting_of_dist_expansion C Fam Φ hs₁ hs₂ huniq₁ huniq₂ hexpand hB

/-! ## Section 6: General Finite-Outcome POVMs & Joint POVM Compatibility -/

/-- General finite-outcome operational measurement (POVM) on a `BaseNormSpace`: a finite family of
effects summing pointwise to `B.trace`. -/
structure FinitePOVM {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (κ : Type v) [Fintype κ] where
  effect : κ → Effect B
  sum_eq_unit : ∀ x : V, ∑ k : κ, (effect k).form x = B.trace x

/-- Canonical 2-outcome POVM induced by a binary effect `e` (`true ↦ e`, `false ↦ u - e`). -/
def FinitePOVM.ofBinary {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (e : Effect B) : FinitePOVM B Bool where
  effect b := cond b e e.complement
  sum_eq_unit x := by
    rw [Fintype.sum_bool]
    simp [Effect.complement_form]

/-- Finite-outcome POVM induced by an `OperationalInstrument B κ`. -/
def FinitePOVM.ofInstrument {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} {κ : Type v} [Fintype κ]
    (I : OperationalInstrument B κ) : FinitePOVM B κ where
  effect k := I.branchEffect k
  sum_eq_unit x := I.sum_preserves_unit x

/-- Heisenberg-picture pullback of a finite-outcome POVM along a `PositiveUnitMap`. -/
def FinitePOVM.pullback {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂} {κ : Type w} [Fintype κ]
    (Φ : PositiveUnitMap B₁ B₂) (M : FinitePOVM B₂ κ) : FinitePOVM B₁ κ where
  effect k := (M.effect k).pullback Φ
  sum_eq_unit x := by
    change ∑ k : κ, (M.effect k).form (Φ.map x) = B₁.trace x
    rw [M.sum_eq_unit (Φ.map x), Φ.preserves_trace]

/-- **General Finite-Outcome POVM Compatibility (`JointPOVMCompatible`):**
Two finite-outcome POVMs `M₁` (outcomes `κ₁`) and `M₂` (outcomes `κ₂`) are jointly measurable
when a positive linear functional table `G : κ₁ × κ₂ → (V →ₗ[ℝ] ℝ)` recovers both `M₁` and `M₂`
as exact finite-sum marginals. -/
def JointPOVMCompatible {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) {κ₁ : Type v} {κ₂ : Type w} [Fintype κ₁] [Fintype κ₂]
    (M₁ : FinitePOVM B κ₁) (M₂ : FinitePOVM B κ₂) : Prop :=
  ∃ G : κ₁ × κ₂ → (V →ₗ[ℝ] ℝ),
    (∀ ab x, B.cone x → 0 ≤ G ab x) ∧
    (∀ a x, ∑ b : κ₂, G (a, b) x = (M₁.effect a).form x) ∧
    (∀ b x, ∑ a : κ₁, G (a, b) x = (M₂.effect b).form x)

theorem jointPOVMCompatible_symm {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} {κ₁ : Type v} {κ₂ : Type w} [Fintype κ₁] [Fintype κ₂]
    {M₁ : FinitePOVM B κ₁} {M₂ : FinitePOVM B κ₂}
    (h : JointPOVMCompatible B M₁ M₂) : JointPOVMCompatible B M₂ M₁ := by
  rcases h with ⟨G, hpos, hm1, hm2⟩
  exact ⟨fun ba => G (ba.2, ba.1), fun ba x hx => hpos (ba.2, ba.1) x hx, hm2, hm1⟩

theorem jointPOVMCompatible_self {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} {κ : Type v} [Fintype κ] (M : FinitePOVM B κ) :
    JointPOVMCompatible B M M := by
  classical
  refine ⟨fun ab => if ab.1 = ab.2 then (M.effect ab.1).form else 0, ?_, ?_, ?_⟩
  · intro ab x hx
    by_cases hEq : ab.1 = ab.2
    · simp only [hEq, ↓reduceIte]
      exact (M.effect ab.2).nonneg_on_pos hx
    · simp [hEq]
  · intro a x
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hmem
      exact absurd (Finset.mem_univ a) hmem
  · intro b x
    rw [Finset.sum_eq_single b]
    · simp
    · intro a _ ha
      simp [ha]
    · intro hmem
      exact absurd (Finset.mem_univ b) hmem

theorem jointPOVMCompatible_pullback {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    {κ₁ : Type w} {κ₂ : Type w} [Fintype κ₁] [Fintype κ₂]
    (Φ : PositiveUnitMap B₁ B₂) {M₁ : FinitePOVM B₂ κ₁} {M₂ : FinitePOVM B₂ κ₂}
    (h : JointPOVMCompatible B₂ M₁ M₂) :
    JointPOVMCompatible B₁ (M₁.pullback Φ) (M₂.pullback Φ) := by
  rcases h with ⟨G, hpos, hm1, hm2⟩
  exact ⟨fun ab => (G ab).comp Φ.map,
    fun ab x hx => hpos ab (Φ.map x) (Φ.maps_cone hx),
    fun a x => hm1 a (Φ.map x),
    fun b x => hm2 b (Φ.map x)⟩

/-- Binary effect compatibility `BinaryEffectCompatible B e f` is exact finite-outcome POVM
compatibility on the canonical 2-outcome POVMs `FinitePOVM.ofBinary e` and `ofBinary f`. -/
theorem binaryEffectCompatible_iff_jointPOVMCompatible {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} (e f : Effect B) :
    BinaryEffectCompatible B e f ↔
      JointPOVMCompatible B (FinitePOVM.ofBinary e) (FinitePOVM.ofBinary f) := by
  constructor
  · rintro ⟨g, hpos, he1, he0, hf1, hf0⟩
    refine ⟨g, hpos, ?_, ?_⟩
    · intro a x
      cases a <;> rw [Fintype.sum_bool]
      · simpa [FinitePOVM.ofBinary, Effect.complement_form] using he0 x
      · simpa [FinitePOVM.ofBinary] using he1 x
    · intro b x
      cases b <;> rw [Fintype.sum_bool]
      · simpa [FinitePOVM.ofBinary, Effect.complement_form] using hf0 x
      · simpa [FinitePOVM.ofBinary] using hf1 x
  · rintro ⟨G, hpos, hm1, hm2⟩
    refine ⟨G, hpos, ?_, ?_, ?_, ?_⟩
    · intro x; simpa [Fintype.sum_bool, FinitePOVM.ofBinary] using hm1 true x
    · intro x; simpa [Fintype.sum_bool, FinitePOVM.ofBinary, Effect.complement_form] using hm1 false x
    · intro x; simpa [Fintype.sum_bool, FinitePOVM.ofBinary] using hm2 true x
    · intro x; simpa [Fintype.sum_bool, FinitePOVM.ofBinary, Effect.complement_form] using hm2 false x

/-- **General Finite-Outcome Information-Disturbance Theorem
(`jointPOVMCompatible_of_nonDisturbing_instrument`):**
In any `BaseNormSpace`, ANY non-disturbing finite-outcome `OperationalInstrument B κ₁` renders its
induced POVM `FinitePOVM.ofInstrument I` jointly compatible with EVERY finite-outcome POVM
`M : FinitePOVM B κ₂` via sequential composition `(M.effect b).form ∘ I.branch a`. -/
theorem jointPOVMCompatible_of_nonDisturbing_instrument {V : Type u} [AddCommGroup V] [Module ℝ V]
    {B : BaseNormSpace V} {κ₁ : Type v} {κ₂ : Type w} [Fintype κ₁] [Fintype κ₂]
    {I : OperationalInstrument B κ₁} (hND : InstrumentNonDisturbing B I)
    (M : FinitePOVM B κ₂) :
    JointPOVMCompatible B (FinitePOVM.ofInstrument I) M := by
  refine ⟨fun ab => (M.effect ab.2).form.comp (I.branch ab.1), ?_, ?_, ?_⟩
  · intro ab x hx
    exact (M.effect ab.2).nonneg_on_pos (I.maps_pos ab.1 hx)
  · intro a x
    change ∑ b : κ₂, (M.effect b).form (I.branch a x) = B.trace (I.branch a x)
    exact M.sum_eq_unit (I.branch a x)
  · intro b x
    have hnd := nonDisturbing_eval_eq_on_vec hND (M.effect b) x
    change ∑ a : κ₁, (M.effect b).form (I.branch a x) = (M.effect b).form x
    rw [← map_sum]
    simpa [OperationalInstrument.totalChannel, LinearMap.sum_apply] using hnd

end OperationalSpace
