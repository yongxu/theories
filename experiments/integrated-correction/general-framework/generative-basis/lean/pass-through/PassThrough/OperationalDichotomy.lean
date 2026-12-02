import OperationalSpace.Base
import OperationalSpace.Models.ClassicalL2
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Operational Residual Pass-Through Dichotomy (`PassThrough.OperationalDichotomy`)

PT1, 2 December 2026. Substrate-universal operational pass-through theorems over
`OperationalSpace.Base` (`BaseNormSpace`, `OperationalChannel`, `baseNorm_dpi`,
`contractive_iter`) and `OperationalSpace.Models.ClassicalL2`, plus the general normed
bi-Lipschitz residual twin (`x + g(x)` on any `SeminormedAddCommGroup E`).

Every declaration is named and non-private, uses no `lemma`, `class`, `opaque`, `sorry`,
`admit`, `axiom`, `unsafe`, `native_decide`, or unnamed `instance`, imports neither
`QuantumOperatorLayer` nor `UniversalKernel`, contains zero disallowed market words,
and depends only on Lean's three standard axioms via Mathlib.

## Main Results

1. **Operational Residual Channel & Sharp 1-Step Sensitivity (`residualChannel`,
   `residualChannel_baseDist_lower`, `residualChannel_baseDist_upper`):**
   For any `OperationalChannel B B` (`Ψ`) and mixing weight `lam ∈ [0, 1]`, the residual
   layer `Φ := (1 - lam) • Id + lam • Ψ` is an `OperationalChannel B B` satisfying
   `(1 - 2 * lam) * B.baseDist x y ≤ B.baseDist (Φ.map x) (Φ.map y) ≤ B.baseDist x y`.
2. **Exact Attainment & Collapse at `lam = 1/2` (`bitFlip_residual_attains_lower`,
   `bitFlip_half_collapses`):**
   On `classicalBaseNormSpace Bool`, the bit-flip channel attains equality in the
   `(1 - 2 * lam)` lower bound for every `lam ∈ [0, 1/2]` and collapses to `0` at `lam = 1/2`.
3. **Depth-Uniform Pass-Through Floor vs. Contractive Bottleneck Collapse
   (`residualStack_baseDist_uniform_floor`, `operational_passthrough_dichotomy`):**
   Via the finite Weierstrass inequality `prod_one_sub_ge_one_sub_sum`, any finite stack of
   residual layers with `0 ≤ λ_k ≤ 1/2` and `∑ λ_k ≤ Λ < 1/2` satisfies
   `(1 - 2 * Λ) * B.baseDist x y ≤ B.baseDist (stack.map x) (stack.map y)` uniformly for all
   depths `L`, whereas any `γ`-contractive stack (`0 ≤ γ < 1`) falls below every `ε > 0` for
   all `L ≥ L_crit`.
4. **Normed Bi-Lipschitz Residual Twin & Cancellation Wall (`residualVec_bilipschitz_lower`,
   `residualVec_bilipschitz_upper`, `residualVecStack_uniform_floor`, `residual_cancellation_wall`):**
   On any `SeminormedAddCommGroup E`, residual maps `x ↦ x + g_k x` with `Lip(g_k) ≤ β_k ≤ 1`
   and `∑ β_k ≤ B < 1` satisfy two-sided bi-Lipschitz bounds and keep `(1 - B) * ‖x - y‖`
   across arbitrary depth `L`, whereas at `β = 1`, `g(x) = -x` is `1`-Lipschitz and cancels
   distinguishability to `0` in one step.
-/

namespace PassThrough

open scoped BigOperators
open OperationalSpace

universe u

/-! ## Section 1: Operational Residual Channels & Sharp 1-Step Sensitivity -/

/-- Residual convex-combination channel `(1 - lam) • Id + lam • Ψ` on a `BaseNormSpace V`. -/
def residualChannel {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (Ψ : OperationalChannel B B)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) : OperationalChannel B B where
  map := (1 - lam) • LinearMap.id + lam • Ψ.map
  maps_pos := fun hx =>
    B.pos_add (B.pos_smul (sub_nonneg.mpr h1) hx) (B.pos_smul h0 (Ψ.maps_pos hx))
  preserves_unit := fun x => by
    change B.unit ((1 - lam) • x + lam • Ψ.map x) = B.unit x
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Ψ.preserves_unit x]
    ring

theorem residualChannel_apply {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (Ψ : OperationalChannel B B)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (x : V) :
    (residualChannel B Ψ lam h0 h1).map x = (1 - lam) • x + lam • Ψ.map x :=
  rfl

/-- Upper base-distance DPI for any operational residual channel. -/
theorem residualChannel_baseDist_upper {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (Ψ : OperationalChannel B B)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (x y : V) :
    B.baseDist ((residualChannel B Ψ lam h0 h1).map x)
      ((residualChannel B Ψ lam h0 h1).map y) ≤ B.baseDist x y :=
  (residualChannel B Ψ lam h0 h1).baseDist_vec_dpi x y

/-- Reverse triangle inequality for `BaseNormSpace.baseNorm`:
`baseNorm a - baseNorm b ≤ baseNorm (a + b)`. -/
theorem baseNorm_sub_le_add {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (a b : V) :
    B.baseNorm a - B.baseNorm b ≤ B.baseNorm (a + b) := by
  have h1 : a = (a + b) + (-b) := (add_neg_cancel_right a b).symm
  have hle := B.baseNorm_add_le (a + b) (-b)
  rw [← h1, B.baseNorm_neg] at hle
  linarith

/-- **Sharp 1-Step Residual Lower Sensitivity Bound (`residualChannel_baseDist_lower`):**
`(1 - 2 * lam) * B.baseDist x y ≤ B.baseDist (Φ_lam.map x) (Φ_lam.map y)`. -/
theorem residualChannel_baseDist_lower {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (Ψ : OperationalChannel B B)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (x y : V) :
    (1 - 2 * lam) * B.baseDist x y ≤
      B.baseDist ((residualChannel B Ψ lam h0 h1).map x)
        ((residualChannel B Ψ lam h0 h1).map y) := by
  unfold BaseNormSpace.baseDist
  have hdiff : (residualChannel B Ψ lam h0 h1).map x - (residualChannel B Ψ lam h0 h1).map y =
      (1 - lam) • (x - y) + lam • (Ψ.map (x - y)) := by
    rw [residualChannel_apply, residualChannel_apply, add_sub_add_comm, ← smul_sub, ← smul_sub,
      map_sub]
  rw [hdiff]
  have hrev := baseNorm_sub_le_add B ((1 - lam) • (x - y)) (lam • Ψ.map (x - y))
  rw [B.baseNorm_smul_nonneg (sub_nonneg.mpr h1), B.baseNorm_smul_nonneg h0] at hrev
  have hdpi : B.baseNorm (Ψ.map (x - y)) ≤ B.baseNorm (x - y) := Ψ.baseNorm_dpi (x - y)
  have hmul : lam * B.baseNorm (Ψ.map (x - y)) ≤ lam * B.baseNorm (x - y) :=
    mul_le_mul_of_nonneg_left hdpi h0
  linarith

/-! ## Section 2: Exact Attainment & Collapse on Classical Bit-Flip -/

/-- Bit-flip operational channel on `classicalBaseNormSpace Bool`: swaps `true` and `false`. -/
def bitFlipChannel :
    OperationalChannel (OperationalSpace.Models.ClassicalL2.classicalBaseNormSpace Bool)
      (OperationalSpace.Models.ClassicalL2.classicalBaseNormSpace Bool) where
  map :=
    { toFun := fun f b => f (!b)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  maps_pos := fun hf b => hf (!b)
  preserves_unit := fun f => by
    simp [OperationalSpace.Models.ClassicalL2.classicalBaseNormSpace,
      OperationalSpace.Models.ClassicalL2.classicalUnit]
    ring

/-- Classical Dirac state at `b : Bool`. -/
def boolDirac (b : Bool) :
    State (OperationalSpace.Models.ClassicalL2.classicalBaseNormSpace Bool) :=
  OperationalSpace.Models.ClassicalL2.classicalDiracState b

/-- On `Bool`, the two Dirac states have base distance `1`. -/
theorem boolDirac_baseDist_eq_one :
    (OperationalSpace.Models.ClassicalL2.classicalBaseNormSpace Bool).baseDist
      (boolDirac true).val (boolDirac false).val = 1 := by
  unfold BaseNormSpace.baseDist
  rw [OperationalSpace.Models.ClassicalL2.classical_baseNorm_eq_l1, Fintype.sum_bool]
  simp [boolDirac, OperationalSpace.Models.ClassicalL2.classicalDiracState,
    OperationalSpace.Models.ClassicalL2.classicalDiracVec]
  norm_num

/-- **Exact 1-Step Attainment (`bitFlip_residual_attains_lower`):**
For `0 ≤ lam ≤ 1/2`, the residual bit-flip channel achieves exact equality
`baseDist = (1 - 2 * lam) * baseDist`. -/
theorem bitFlip_residual_attains_lower (lam : ℝ) (h0 : 0 ≤ lam) (hHalf : lam ≤ 1 / 2) :
    let B := OperationalSpace.Models.ClassicalL2.classicalBaseNormSpace Bool
    let Φ := residualChannel B bitFlipChannel lam h0 (by linarith)
    B.baseDist (Φ.map (boolDirac true).val) (Φ.map (boolDirac false).val) =
      (1 - 2 * lam) * B.baseDist (boolDirac true).val (boolDirac false).val := by
  intro B Φ
  have h1 : B.baseDist (boolDirac true).val (boolDirac false).val = 1 := boolDirac_baseDist_eq_one
  rw [h1, mul_one]
  unfold BaseNormSpace.baseDist
  rw [OperationalSpace.Models.ClassicalL2.classical_baseNorm_eq_l1, Fintype.sum_bool]
  have hF : Φ.map (boolDirac true).val false - Φ.map (boolDirac false).val false = -(1 - 2 * lam) := by
    simp [Φ, residualChannel_apply, bitFlipChannel, boolDirac,
      OperationalSpace.Models.ClassicalL2.classicalDiracState,
      OperationalSpace.Models.ClassicalL2.classicalDiracVec]
    ring
  have hT : Φ.map (boolDirac true).val true - Φ.map (boolDirac false).val true = 1 - 2 * lam := by
    simp [Φ, residualChannel_apply, bitFlipChannel, boolDirac,
      OperationalSpace.Models.ClassicalL2.classicalDiracState,
      OperationalSpace.Models.ClassicalL2.classicalDiracVec]
    ring
  simp only [Pi.sub_apply]
  rw [hT, hF, abs_neg, abs_of_nonneg (by linarith)]
  ring

/-- **Exact Cancellation Collapse at `λ = 1/2` (`bitFlip_half_collapses`):**
At `lam = 1/2`, `residualChannel B bitFlipChannel (1/2)` sends `boolDirac true` and
`boolDirac false` to zero base distance. -/
theorem bitFlip_half_collapses :
    let B := OperationalSpace.Models.ClassicalL2.classicalBaseNormSpace Bool
    let Φ := residualChannel B bitFlipChannel (1 / 2) (by norm_num) (by norm_num)
    B.baseDist (Φ.map (boolDirac true).val) (Φ.map (boolDirac false).val) = 0 := by
  intro B Φ
  have h := bitFlip_residual_attains_lower (1 / 2) (by norm_num) (le_refl (1 / 2))
  dsimp at h
  rw [h]
  norm_num

/-! ## Section 3: Depth-`L` Residual Stack, Weierstrass Bound, & Operational Dichotomy -/

/-- A single residual operational layer `Φ_k = (1 - lam) • Id + lam • channel` with `0 ≤ lam ≤ 1/2`. -/
structure ResidualLayer {V : Type u} [AddCommGroup V] [Module ℝ V] (B : BaseNormSpace V) where
  channel : OperationalChannel B B
  lam : ℝ
  lam_nonneg : 0 ≤ lam
  lam_le_half : lam ≤ 1 / 2

/-- Operational channel induced by a single `ResidualLayer`. -/
def ResidualLayer.toChannel {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (L : ResidualLayer B) : OperationalChannel B B :=
  residualChannel B L.channel L.lam L.lam_nonneg (by linarith [L.lam_le_half])

/-- Sequential composition of a finite list of `ResidualLayer B`s (applied left-to-right). -/
def composeResidualStack {V : Type u} [AddCommGroup V] [Module ℝ V] (B : BaseNormSpace V) :
    List (ResidualLayer B) → OperationalChannel B B
  | [] => OperationalChannel.id B
  | layer :: rest => (composeResidualStack B rest).comp layer.toChannel

theorem composeResidualStack_nil {V : Type u} [AddCommGroup V] [Module ℝ V] (B : BaseNormSpace V) :
    composeResidualStack B [] = OperationalChannel.id B :=
  rfl

theorem composeResidualStack_cons {V : Type u} [AddCommGroup V] [Module ℝ V] (B : BaseNormSpace V)
    (layer : ResidualLayer B) (rest : List (ResidualLayer B)) :
    composeResidualStack B (layer :: rest) = (composeResidualStack B rest).comp layer.toChannel :=
  rfl

/-- Elementary Weierstrass product inequality: for weights `w_k ∈ [0, 1]`,
`1 - ∑ w_k ≤ ∏ (1 - w_k)`. -/
theorem prod_one_sub_ge_one_sub_sum :
    ∀ (ws : List ℝ), (∀ w ∈ ws, 0 ≤ w ∧ w ≤ 1) →
      1 - ws.sum ≤ (ws.map (fun t => 1 - t)).prod
  | [], _ => by simp
  | w :: rest, hw => by
      have hw0 : 0 ≤ w ∧ w ≤ 1 := hw w (by simp)
      have hrest : ∀ u ∈ rest, 0 ≤ u ∧ u ≤ 1 := fun u hu => hw u (by simp [hu])
      have ih := prod_one_sub_ge_one_sub_sum rest hrest
      have hprod_nn : 0 ≤ (rest.map (fun t => 1 - t)).prod := by
        apply List.prod_nonneg
        intro y hy
        rcases List.mem_map.mp hy with ⟨u, hu, rfl⟩
        linarith [(hrest u hu).2]
      have h1w : 0 ≤ 1 - w := sub_nonneg.mpr hw0.2
      simp only [List.sum_cons, List.map_cons, List.prod_cons]
      have hmul : (1 - w) * (1 - rest.sum) ≤ (1 - w) * (rest.map (fun t => 1 - t)).prod :=
        mul_le_mul_of_nonneg_left ih h1w
      have hgap : 1 - (w + rest.sum) ≤ (1 - w) * (1 - rest.sum) := by
        have hws : 0 ≤ w * rest.sum :=
          mul_nonneg hw0.1 (List.sum_nonneg fun u hu => (hrest u hu).1)
        linarith
      exact le_trans hgap hmul

/-- Depth-`L` multiplicative lower bound on `baseDist` for a residual stack. -/
theorem residualStack_baseDist_lower_prod {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) :
    ∀ (layers : List (ResidualLayer B)) (x y : V),
      (layers.map (fun l => 1 - 2 * l.lam)).prod * B.baseDist x y ≤
        B.baseDist ((composeResidualStack B layers).map x)
          ((composeResidualStack B layers).map y)
  | [], x, y => by simp [composeResidualStack_nil, OperationalChannel.id]
  | layer :: rest, x, y => by
      rw [composeResidualStack_cons]
      have hih := residualStack_baseDist_lower_prod B rest
        (layer.toChannel.map x) (layer.toChannel.map y)
      have hstep := residualChannel_baseDist_lower B layer.channel layer.lam layer.lam_nonneg
        (by linarith [layer.lam_le_half]) x y
      have hprod_nn : 0 ≤ (rest.map (fun l => 1 - 2 * l.lam)).prod := by
        apply List.prod_nonneg
        intro t ht
        rcases List.mem_map.mp ht with ⟨l, _, rfl⟩
        linarith [l.lam_le_half]
      have hmul := mul_le_mul_of_nonneg_left hstep hprod_nn
      calc
        ((layer :: rest).map (fun l => 1 - 2 * l.lam)).prod * B.baseDist x y
            = (rest.map (fun l => 1 - 2 * l.lam)).prod * ((1 - 2 * layer.lam) * B.baseDist x y) := by
              simp only [List.map_cons, List.prod_cons]
              ring
        _ ≤ (rest.map (fun l => 1 - 2 * l.lam)).prod *
              B.baseDist (layer.toChannel.map x) (layer.toChannel.map y) := hmul
        _ ≤ B.baseDist ((composeResidualStack B rest).map (layer.toChannel.map x))
              ((composeResidualStack B rest).map (layer.toChannel.map y)) := hih

/-- **Depth-Uniform Residual Pass-Through Floor (`residualStack_baseDist_uniform_floor`):**
Whenever `∑_{k=0}^{L-1} λ_k ≤ Λ`, every depth-`L` residual stack obeys
`(1 - 2 * Λ) * B.baseDist x y ≤ B.baseDist (stack.map x) (stack.map y)`. -/
theorem residualStack_baseDist_uniform_floor {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (layers : List (ResidualLayer B)) {Λ : ℝ}
    (hSum : (layers.map (fun l => l.lam)).sum ≤ Λ) (x y : V) :
    (1 - 2 * Λ) * B.baseDist x y ≤
      B.baseDist ((composeResidualStack B layers).map x)
        ((composeResidualStack B layers).map y) := by
  let ws : List ℝ := layers.map (fun l => 2 * l.lam)
  have hws : ∀ w ∈ ws, 0 ≤ w ∧ w ≤ 1 := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨l, _, rfl⟩
    exact ⟨by linarith [l.lam_nonneg], by linarith [l.lam_le_half]⟩
  have hWeier := prod_one_sub_ge_one_sub_sum ws hws
  have hsumEq : ws.sum = 2 * (layers.map (fun l => l.lam)).sum := by
    clear hWeier hSum hws
    induction layers with
    | nil => simp [ws]
    | cons l rest ih =>
        simp only [ws, List.map_cons, List.sum_cons] at ih ⊢
        linarith
  have hprodEq : (ws.map (fun t => 1 - t)).prod = (layers.map (fun l => 1 - 2 * l.lam)).prod := by
    simp [ws, List.map_map, Function.comp_def]
  rw [hsumEq, hprodEq] at hWeier
  have hcoef : 1 - 2 * Λ ≤ (layers.map (fun l => 1 - 2 * l.lam)).prod := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcoef (B.baseDist_nonneg x y)
  exact le_trans hmul (residualStack_baseDist_lower_prod B layers x y)

/-- **Operational Residual Pass-Through Dichotomy (`operational_passthrough_dichotomy`):**
1. Any residual stack with total mixing `∑ λ_k ≤ Λ < 1/2` preserves base distinguishability
   at least `(1 - 2 * Λ) * d₀ > 0` uniformly across all depths `L`.
2. Any strictly contractive bottleneck `Φ_bot` with rate `γ ∈ [0, 1)` collapses base
   distinguishability below any threshold `ε > 0` for all depths `L ≥ L_crit`. -/
theorem operational_passthrough_dichotomy {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) (layers : List (ResidualLayer B)) {Λ : ℝ}
    (hSum : (layers.map (fun l => l.lam)).sum ≤ Λ) (hΛ : Λ < 1 / 2)
    {ρ σ : State B} (hSep : 0 < B.baseDist ρ.val σ.val)
    {botMap : OperationalSpace.AdmissibleMap (State B) (State B)} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hBot : IsContractiveMap B.stateDistinguishability B.stateDistinguishability γ botMap) :
    (0 < (1 - 2 * Λ) * B.baseDist ρ.val σ.val ∧
      (1 - 2 * Λ) * B.baseDist ρ.val σ.val ≤
        B.baseDist ((composeResidualStack B layers).applyState ρ).val
          ((composeResidualStack B layers).applyState σ).val) ∧
    (∀ ε : ℝ, 0 < ε → ∃ L_crit : ℕ, ∀ L : ℕ, L_crit ≤ L →
      B.baseDist (Nat.iterate botMap.apply L ρ).val
        (Nat.iterate botMap.apply L σ).val < ε) := by
  refine ⟨⟨mul_pos (by linarith) hSep, residualStack_baseDist_uniform_floor B layers hSum ρ.val σ.val⟩,
    fun ε hε => ?_⟩
  have hRatio : 0 < ε / B.baseDist ρ.val σ.val := div_pos hε hSep
  obtain ⟨L_crit, hPow⟩ := exists_pow_lt_of_lt_one hRatio hγ1
  refine ⟨L_crit, fun L hL => ?_⟩
  have hIter := contractive_iter hγ0 hBot L ρ σ
  have hPowL : γ ^ L ≤ γ ^ L_crit := pow_le_pow_of_le_one hγ0 hγ1.le hL
  have hLt : γ ^ L * B.baseDist ρ.val σ.val < ε := by
    have h1 : γ ^ L_crit * B.baseDist ρ.val σ.val < ε :=
      (lt_div_iff₀ hSep).mp hPow
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hPowL hSep.le) h1
  exact lt_of_le_of_lt hIter hLt

/-! ## Section 4: Normed / Euclidean Bi-Lipschitz Residual Twin & Cancellation Wall -/

/-- Residual vector block `x ↦ x + g x` on any `SeminormedAddCommGroup E`. -/
def residualVecMap {E : Type u} [SeminormedAddCommGroup E] (g : E → E) (x : E) : E :=
  x + g x

/-- Global Lipschitz bound `‖g x - g y‖ ≤ β * ‖x - y‖`. -/
def IsLipBound {E : Type u} [SeminormedAddCommGroup E] (β : ℝ) (g : E → E) : Prop :=
  ∀ x y : E, ‖g x - g y‖ ≤ β * ‖x - y‖

/-- Normed residual block paired with Lipschitz bound `0 ≤ β ≤ 1`. -/
structure ResidualVecLayer (E : Type u) [SeminormedAddCommGroup E] where
  branch : E → E
  beta : ℝ
  beta_nonneg : 0 ≤ beta
  beta_le_one : beta ≤ 1
  lip : IsLipBound beta branch

/-- Sequential composition of normed residual blocks `x ↦ x + g_k x`. -/
def applyVecStack {E : Type u} [SeminormedAddCommGroup E] :
    List (ResidualVecLayer E) → E → E
  | [], x => x
  | layer :: rest, x => applyVecStack rest (residualVecMap layer.branch x)

/-- 1-step bi-Lipschitz lower sensitivity bound for `x + g x`:
`(1 - β) * ‖x - y‖ ≤ ‖(x + g x) - (y + g y)‖`. -/
theorem residualVec_bilipschitz_lower {E : Type u} [SeminormedAddCommGroup E]
    (g : E → E) {β : ℝ} (hLip : IsLipBound β g) (x y : E) :
    (1 - β) * ‖x - y‖ ≤ ‖residualVecMap g x - residualVecMap g y‖ := by
  unfold residualVecMap
  have hDiff : (x + g x) - (y + g y) = (x - y) + (g x - g y) := add_sub_add_comm x (g x) y (g y)
  rw [hDiff]
  have hTri : ‖x - y‖ ≤ ‖(x - y) + (g x - g y)‖ + ‖g x - g y‖ := by
    have hEq : x - y = ((x - y) + (g x - g y)) - (g x - g y) :=
      (add_sub_cancel_right (x - y) (g x - g y)).symm
    calc
      ‖x - y‖ = ‖((x - y) + (g x - g y)) - (g x - g y)‖ := congrArg norm hEq
      _ ≤ ‖(x - y) + (g x - g y)‖ + ‖g x - g y‖ := norm_sub_le _ _
  have hG := hLip x y
  linarith

/-- 1-step upper Lipschitz bound for `x + g x`:
`‖(x + g x) - (y + g y)‖ ≤ (1 + β) * ‖x - y‖`. -/
theorem residualVec_bilipschitz_upper {E : Type u} [SeminormedAddCommGroup E]
    (g : E → E) {β : ℝ} (hLip : IsLipBound β g) (x y : E) :
    ‖residualVecMap g x - residualVecMap g y‖ ≤ (1 + β) * ‖x - y‖ := by
  unfold residualVecMap
  have hDiff : (x + g x) - (y + g y) = (x - y) + (g x - g y) := add_sub_add_comm x (g x) y (g y)
  rw [hDiff]
  have hTri : ‖(x - y) + (g x - g y)‖ ≤ ‖x - y‖ + ‖g x - g y‖ := norm_add_le _ _
  have hG := hLip x y
  linarith

/-- Depth-`L` multiplicative lower bound for normed residual stacks. -/
theorem residualVecStack_lower_prod {E : Type u} [SeminormedAddCommGroup E] :
    ∀ (layers : List (ResidualVecLayer E)) (x y : E),
      (layers.map (fun l => 1 - l.beta)).prod * ‖x - y‖ ≤
        ‖applyVecStack layers x - applyVecStack layers y‖
  | [], x, y => by simp [applyVecStack]
  | layer :: rest, x, y => by
      have hih := residualVecStack_lower_prod rest
        (residualVecMap layer.branch x) (residualVecMap layer.branch y)
      have hstep := residualVec_bilipschitz_lower layer.branch layer.lip x y
      have hprod_nn : 0 ≤ (rest.map (fun l => 1 - l.beta)).prod := by
        apply List.prod_nonneg
        intro t ht
        rcases List.mem_map.mp ht with ⟨l, _, rfl⟩
        linarith [l.beta_le_one]
      have hmul := mul_le_mul_of_nonneg_left hstep hprod_nn
      calc
        ((layer :: rest).map (fun l => 1 - l.beta)).prod * ‖x - y‖
            = (rest.map (fun l => 1 - l.beta)).prod * ((1 - layer.beta) * ‖x - y‖) := by
              simp only [List.map_cons, List.prod_cons]
              ring
        _ ≤ (rest.map (fun l => 1 - l.beta)).prod *
              ‖residualVecMap layer.branch x - residualVecMap layer.branch y‖ := hmul
        _ ≤ ‖applyVecStack rest (residualVecMap layer.branch x) -
              applyVecStack rest (residualVecMap layer.branch y)‖ := hih

/-- **Normed Bi-Lipschitz Depth-Uniform Pass-Through Floor (`residualVecStack_uniform_floor`):**
For any stack of `x ↦ x + g_k x` with `∑ β_k ≤ B`, distinguishability stays at least
`(1 - B) * ‖x - y‖` across arbitrary depth `L`. -/
theorem residualVecStack_uniform_floor {E : Type u} [SeminormedAddCommGroup E]
    (layers : List (ResidualVecLayer E)) {Bbound : ℝ}
    (hSum : (layers.map (fun l => l.beta)).sum ≤ Bbound) (x y : E) :
    (1 - Bbound) * ‖x - y‖ ≤ ‖applyVecStack layers x - applyVecStack layers y‖ := by
  let ws : List ℝ := layers.map (fun l => l.beta)
  have hws : ∀ w ∈ ws, 0 ≤ w ∧ w ≤ 1 := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨l, _, rfl⟩
    exact ⟨l.beta_nonneg, l.beta_le_one⟩
  have hWeier := prod_one_sub_ge_one_sub_sum ws hws
  have hprodEq : (ws.map (fun t => 1 - t)).prod = (layers.map (fun l => 1 - l.beta)).prod := by
    simp [ws, List.map_map, Function.comp_def]
  rw [hprodEq] at hWeier
  have hcoef : 1 - Bbound ≤ (layers.map (fun l => 1 - l.beta)).prod := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcoef (norm_nonneg (x - y))
  exact le_trans hmul (residualVecStack_lower_prod layers x y)

/-- **Residual Cancellation Wall (`residual_cancellation_wall`):**
When the Lipschitz bound relaxes to `β = 1`, `g(x) := -x` is `1`-Lipschitz and collapses
`residualVecMap g x - residualVecMap g y = 0` in a single layer. -/
theorem residual_cancellation_wall {E : Type u} [SeminormedAddCommGroup E] :
    let cancelBranch : E → E := fun x => -x
    IsLipBound 1 cancelBranch ∧
    ∀ x y : E, ‖residualVecMap cancelBranch x - residualVecMap cancelBranch y‖ = 0 := by
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · have hEq : -x - (-y) = -(x - y) := by
      rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, neg_sub]
    rw [hEq, norm_neg, one_mul]
  · simp [residualVecMap]

end PassThrough
