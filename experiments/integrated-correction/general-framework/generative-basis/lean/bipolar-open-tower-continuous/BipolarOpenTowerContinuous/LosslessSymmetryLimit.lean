import Mathlib.Tactic
import OperationalSpace.Base
import OperationalSpace.WillemsDissipative
import OperationalSpace.DPIAsDissipation

/-!
# Lossless Symmetry Limit & Strict Contraction Obstruction (`BipolarOpenTowerContinuous.SymmetryLimit`)

AI-written (Row `BOT2`, 7 December 2026). Continuous/operational lift of
`BipolarOpenTower.GroupSliceDegeneration` onto `OperationalSpace.Base`, `OperationalSpace.Willems`,
and `OperationalSpace.DPIAsDissipation` (`Std 3` axioms via Mathlib: `propext`, `Classical.choice`,
`Quot.sound`; zero `sorry`, zero `admit`, zero `axiom`, zero `private`, zero `lemma`, zero `class`,
zero unnamed `instance`).

Formalizes:
1. **`InvertibleChannel` & `baseDist` Isometry (`invertible_channel_is_baseDist_isometry`,
   `invertible_channel_state_isometry`):**
   Every two-sided invertible pair of `PositiveUnitMap`s preserves `baseDist` identically on vectors
   and normalized states via two-sided `baseDist_vec_dpi` / `baseDist_dpi`, corresponding to exact
   storage conservation in `OperationalSpace.DPIAsDissipation.channelPairSystem`.
2. **Groupoid / Group Closure Laws (`InvertibleChannel.id`, `comp`, `symm`, `comp_assoc`,
   `symm_comp_cancel`, `comp_symm_cancel`):**
   Proves identity, composition, inversion, associativity, and two-sided inverse cancellation on
   `InvertibleChannel`.
3. **Strict Contraction Obstruction (`strict_contraction_breaks_channel_inverse`,
   `mixState_breaks_channel_inverse`, `mixChannel_breaks_invertible_witness`):**
   Any strictly contracting state map (in particular `mixState` / `mixChannel` with `0 < lam ≤ 1`
   on states with `0 < baseDist ρ.val σ.val`) cannot admit any `PositiveUnitMap` left inverse,
   instantiated concretely on `ℝ × ℝ` (`baseDist (1, 0) (0, 1) = 1`).

Not proved and outside this module (`AGENTS.md` Rule 2 limitations): empirical identification of
reversible/unitary channels or convex mixing noise in physical or neural systems, or recovery bounds
when approximate inverse channels fail exact two-sided cancellation.
-/

namespace BipolarOpenTowerContinuous.SymmetryLimit

open OperationalSpace

universe u v w z

/-! ## 1. Extensionality & Invertible Operational Channels -/

/-- Extensionality for `OperationalSpace.PositiveUnitMap`: agreement on the underlying linear map
determines the channel. -/
theorem positiveUnitMap_ext
    {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    {Φ Ψ : PositiveUnitMap B₁ B₂} (h : ∀ x : V₁, Φ.map x = Ψ.map x) :
    Φ = Ψ := by
  cases Φ with
  | mk m₁ c₁ t₁ =>
    cases Ψ with
    | mk m₂ c₂ t₂ =>
      have hm : m₁ = m₂ := LinearMap.ext h
      subst hm
      rfl

/-- Two-sided invertible operational channel: a pair of `PositiveUnitMap`s `(fwd, bwd)` that are
pointwise two-sided inverses on the carrier vector spaces. -/
structure InvertibleChannel
    {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    (B₁ : BaseNormSpace V₁) (B₂ : BaseNormSpace V₂) where
  fwd : PositiveUnitMap B₁ B₂
  bwd : PositiveUnitMap B₂ B₁
  left_inv : ∀ x : V₁, bwd.map (fwd.map x) = x
  right_inv : ∀ y : V₂, fwd.map (bwd.map y) = y

/-- Extensionality for `InvertibleChannel`: two invertible channels with matching `fwd` and `bwd`
linear actions are equal. -/
theorem InvertibleChannel.ext
    {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    {C₁ C₂ : InvertibleChannel B₁ B₂}
    (hfwd : ∀ x : V₁, C₁.fwd.map x = C₂.fwd.map x)
    (hbwd : ∀ y : V₂, C₁.bwd.map y = C₂.bwd.map y) :
    C₁ = C₂ := by
  cases C₁ with
  | mk f₁ b₁ l₁ r₁ =>
    cases C₂ with
    | mk f₂ b₂ l₂ r₂ =>
      have hf : f₁ = f₂ := positiveUnitMap_ext hfwd
      have hb : b₁ = b₂ := positiveUnitMap_ext hbwd
      subst hf
      subst hb
      rfl

/-- Forward followed by backward state application returns the original normalized state. -/
theorem InvertibleChannel.applyState_left_inv
    {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (C : InvertibleChannel B₁ B₂) (ρ : State B₁) :
    C.bwd.applyState (C.fwd.applyState ρ) = ρ :=
  State.ext (C.left_inv ρ.val)

/-- Backward followed by forward state application returns the original normalized state. -/
theorem InvertibleChannel.applyState_right_inv
    {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (C : InvertibleChannel B₁ B₂) (σ : State B₂) :
    C.fwd.applyState (C.bwd.applyState σ) = σ :=
  State.ext (C.right_inv σ.val)

/-! ## 2. Exact `baseDist` Isometry via Two-Sided DPI -/

/-- **Vector-Level Operational Isometry (`invertible_channel_is_baseDist_isometry`):**
every `InvertibleChannel` preserves `baseDist` identically on vectors via two-sided
`PositiveUnitMap.baseDist_vec_dpi`. -/
theorem invertible_channel_is_baseDist_isometry
    {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (C : InvertibleChannel B₁ B₂) (x y : V₁) :
    B₂.baseDist (C.fwd.map x) (C.fwd.map y) = B₁.baseDist x y := by
  apply le_antisymm (C.fwd.baseDist_vec_dpi x y)
  have hBwd := C.bwd.baseDist_vec_dpi (C.fwd.map x) (C.fwd.map y)
  rwa [C.left_inv x, C.left_inv y] at hBwd

/-- **State-Level Operational Isometry (`invertible_channel_state_isometry`):**
every `InvertibleChannel` preserves `baseDist` identically on normalized states via two-sided
`PositiveUnitMap.baseDist_dpi`. -/
theorem invertible_channel_state_isometry
    {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (C : InvertibleChannel B₁ B₂) (ρ σ : State B₁) :
    B₂.baseDist (C.fwd.applyState ρ).val (C.fwd.applyState σ).val =
      B₁.baseDist ρ.val σ.val := by
  apply le_antisymm (C.fwd.baseDist_dpi ρ σ)
  have hBwd := C.bwd.baseDist_dpi (C.fwd.applyState ρ) (C.fwd.applyState σ)
  change B₁.baseDist (C.bwd.map (C.fwd.map ρ.val)) (C.bwd.map (C.fwd.map σ.val)) ≤
    B₂.baseDist (C.fwd.applyState ρ).val (C.fwd.applyState σ).val at hBwd
  rwa [C.left_inv ρ.val, C.left_inv σ.val] at hBwd

/-- On any endo-`InvertibleChannel`, the zero-supply pair system of `DPIAsDissipation` has zero
storage change along every step (`storage (step p) = storage p`). -/
theorem invertible_channel_conserves_pair_storage
    {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (C : InvertibleChannel B B) (x y : V) :
    (OperationalSpace.DPIAsDissipation.channelPairSystem (fun _ : Unit => C.fwd)).storage
        (C.fwd.map x, C.fwd.map y) =
      (OperationalSpace.DPIAsDissipation.channelPairSystem (fun _ : Unit => C.fwd)).storage (x, y) :=
  invertible_channel_is_baseDist_isometry C x y

/-! ## 3. Group / Groupoid Closure Laws for `InvertibleChannel` -/

/-- Identity invertible channel on `B`. -/
def InvertibleChannel.id {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : BaseNormSpace V) : InvertibleChannel B B where
  fwd := PositiveUnitMap.id B
  bwd := PositiveUnitMap.id B
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Sequential composition of invertible channels `B₁ → B₂ → B₃`. -/
def InvertibleChannel.comp
    {V₁ : Type u} {V₂ : Type v} {V₃ : Type w}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup V₃] [Module ℝ V₃]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂} {B₃ : BaseNormSpace V₃}
    (C₂ : InvertibleChannel B₂ B₃) (C₁ : InvertibleChannel B₁ B₂) :
    InvertibleChannel B₁ B₃ where
  fwd := C₂.fwd.comp C₁.fwd
  bwd := C₁.bwd.comp C₂.bwd
  left_inv := fun x => by
    change C₁.bwd.map (C₂.bwd.map (C₂.fwd.map (C₁.fwd.map x))) = x
    rw [C₂.left_inv, C₁.left_inv]
  right_inv := fun z => by
    change C₂.fwd.map (C₁.fwd.map (C₁.bwd.map (C₂.bwd.map z))) = z
    rw [C₁.right_inv, C₂.right_inv]

/-- Inverse of an invertible channel obtained by swapping `fwd` and `bwd`. -/
def InvertibleChannel.symm
    {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (C : InvertibleChannel B₁ B₂) : InvertibleChannel B₂ B₁ where
  fwd := C.bwd
  bwd := C.fwd
  left_inv := C.right_inv
  right_inv := C.left_inv

/-- Associativity of `InvertibleChannel.comp`. -/
theorem InvertibleChannel.comp_assoc
    {V₁ : Type u} {V₂ : Type v} {V₃ : Type w} {V₄ : Type z}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    [AddCommGroup V₃] [Module ℝ V₃] [AddCommGroup V₄] [Module ℝ V₄]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    {B₃ : BaseNormSpace V₃} {B₄ : BaseNormSpace V₄}
    (C₃ : InvertibleChannel B₃ B₄) (C₂ : InvertibleChannel B₂ B₃)
    (C₁ : InvertibleChannel B₁ B₂) :
    (C₃.comp C₂).comp C₁ = C₃.comp (C₂.comp C₁) :=
  InvertibleChannel.ext (fun _ => rfl) (fun _ => rfl)

/-- Left-inverse cancellation `C.symm.comp C = InvertibleChannel.id B₁`. -/
theorem InvertibleChannel.symm_comp_cancel
    {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (C : InvertibleChannel B₁ B₂) :
    C.symm.comp C = InvertibleChannel.id B₁ :=
  InvertibleChannel.ext (fun x => C.left_inv x) (fun x => C.left_inv x)

/-- Right-inverse cancellation `C.comp C.symm = InvertibleChannel.id B₂`. -/
theorem InvertibleChannel.comp_symm_cancel
    {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (C : InvertibleChannel B₁ B₂) :
    C.comp C.symm = InvertibleChannel.id B₂ :=
  InvertibleChannel.ext (fun y => C.right_inv y) (fun y => C.right_inv y)

/-! ## 4. Strict Contraction Breaks Channel Invertibility -/

/-- **Strict Contraction Obstruction (`strict_contraction_breaks_channel_inverse`):**
any state transformation `f : State B₁ → State B₂` that strictly contracts operational `baseDist`
on a pair `(ρ, σ)` cannot admit a `PositiveUnitMap` left inverse `Ψ : PositiveUnitMap B₂ B₁`
recovering `ρ` and `σ`. -/
theorem strict_contraction_breaks_channel_inverse
    {V₁ : Type u} {V₂ : Type v}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (f : State B₁ → State B₂) {ρ σ : State B₁}
    (hStrict : B₂.baseDist (f ρ).val (f σ).val < B₁.baseDist ρ.val σ.val) :
    ¬ ∃ Ψ : PositiveUnitMap B₂ B₁, Ψ.applyState (f ρ) = ρ ∧ Ψ.applyState (f σ) = σ := by
  rintro ⟨Ψ, hρ, hσ⟩
  have hDpi := Ψ.baseDist_dpi (f ρ) (f σ)
  rw [hρ, hσ] at hDpi
  linarith

/-- Anchor convex mixing `ρ ↦ mixState lam h0 h1 ρ σ₀` with `0 < lam ≤ 1` strictly contracts any
pair `(ρ, σ)` of positive `baseDist` and therefore cannot admit a `PositiveUnitMap` left inverse. -/
theorem mixState_breaks_channel_inverse
    {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (lam : ℝ) (hPos : 0 < lam) (h1 : lam ≤ 1) (σ₀ ρ σ : State B)
    (hDistPos : 0 < B.baseDist ρ.val σ.val) :
    ¬ ∃ Ψ : PositiveUnitMap B B,
      Ψ.applyState (mixState lam (le_of_lt hPos) h1 ρ σ₀) = ρ ∧
      Ψ.applyState (mixState lam (le_of_lt hPos) h1 σ σ₀) = σ := by
  refine strict_contraction_breaks_channel_inverse
    (fun τ => mixState lam (le_of_lt hPos) h1 τ σ₀) ?_
  rw [baseDist_mixState_eq lam (le_of_lt hPos) h1 ρ σ σ₀]
  have hLt : (1 - lam) * B.baseDist ρ.val σ.val < 1 * B.baseDist ρ.val σ.val :=
    mul_lt_mul_of_pos_right (by linarith) hDistPos
  linarith

/-- Underlying linear map `x ↦ (1 - lam) • x + (lam * B.trace x) • σ₀.val` realizing convex
anchor mixing as a genuine `PositiveUnitMap B B`. -/
def mixLinear {V : Type u} [AddCommGroup V] [Module ℝ V] (B : BaseNormSpace V)
    (lam : ℝ) (σ₀ : State B) : V →ₗ[ℝ] V where
  toFun x := (1 - lam) • x + (lam * B.trace x) • σ₀.val
  map_add' x y := by
    rw [map_add, mul_add, smul_add, add_smul]
    abel
  map_smul' c x := by
    rw [RingHom.id_apply, map_smul, smul_eq_mul, smul_add, smul_smul, smul_smul, smul_smul]
    congr 1
    · exact congrArg (· • x) (by ring)
    · exact congrArg (· • σ₀.val) (by ring)

/-- Convex anchor mixing packaged as a `PositiveUnitMap B B`. -/
def mixChannel {V : Type u} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (σ₀ : State B) :
    PositiveUnitMap B B where
  map := mixLinear B lam σ₀
  maps_cone {x} hx := by
    change B.cone ((1 - lam) • x + (lam * B.trace x) • σ₀.val)
    exact B.cone_add
      (B.cone_smul (sub_nonneg.mpr h1) hx)
      (B.cone_smul (mul_nonneg h0 (B.trace_nonneg hx)) σ₀.pos)
  preserves_trace x := by
    change B.trace ((1 - lam) • x + (lam * B.trace x) • σ₀.val) = B.trace x
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, σ₀.unit_one]
    ring

/-- Elementary real positive/negative decomposition `x = max x 0 - max (-x) 0`. -/
theorem real_pos_sub_neg (x : ℝ) : x = max x 0 - max (-x) 0 := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]

/-- Concrete two-state base-norm space on `ℝ × ℝ` (nonnegative quadrant cone, additive trace). -/
def pairBaseNormSpace : BaseNormSpace (ℝ × ℝ) where
  cone v := 0 ≤ v.1 ∧ 0 ≤ v.2
  cone_zero := ⟨le_rfl, le_rfl⟩
  cone_add hx hy := ⟨add_nonneg hx.1 hy.1, add_nonneg hx.2 hy.2⟩
  cone_smul hc hx := ⟨mul_nonneg hc hx.1, mul_nonneg hc hx.2⟩
  generating v :=
    ⟨(max v.1 0, max v.2 0), (max (-v.1) 0, max (-v.2) 0),
      ⟨le_max_right _ _, le_max_right _ _⟩,
      ⟨le_max_right _ _, le_max_right _ _⟩,
      Prod.ext (real_pos_sub_neg v.1) (real_pos_sub_neg v.2)⟩
  trace := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ
  trace_nonneg hv := add_nonneg hv.1 hv.2

/-- First basis state `(1, 0)` in `pairBaseNormSpace`. -/
def basisStateZero : State pairBaseNormSpace where
  val := (1, 0)
  pos := ⟨by norm_num, le_rfl⟩
  unit_one := by change (1 : ℝ) + 0 = 1; norm_num

/-- Second basis state `(0, 1)` in `pairBaseNormSpace`. -/
def basisStateOne : State pairBaseNormSpace where
  val := (0, 1)
  pos := ⟨le_rfl, by norm_num⟩
  unit_one := by change (0 : ℝ) + 1 = 1; norm_num

/-- **Concrete Mixing Channel Non-Invertibility Witness (`mixChannel_breaks_invertible_witness`):**
on `pairBaseNormSpace`, `mixChannel (1 / 2) ... basisStateZero` strictly halves `baseDist` between
`basisStateZero` and `basisStateOne` (`1 ↦ 1 / 2`) and cannot be the forward map of any
`InvertibleChannel pairBaseNormSpace pairBaseNormSpace`. -/
theorem mixChannel_breaks_invertible_witness :
    let Φ := mixChannel (1 / 2) (by norm_num) (by norm_num) basisStateZero
    pairBaseNormSpace.baseDist basisStateZero.val basisStateOne.val = 1 ∧
    pairBaseNormSpace.baseDist (Φ.applyState basisStateZero).val (Φ.applyState basisStateOne).val =
      (1 / 2 : ℝ) ∧
    ¬ ∃ C : InvertibleChannel pairBaseNormSpace pairBaseNormSpace, C.fwd = Φ := by
  dsimp only
  let Φ := mixChannel (1 / 2) (by norm_num) (by norm_num) basisStateZero
  have hDiff : basisStateZero.val - basisStateOne.val = ((1 : ℝ), (-1 : ℝ)) := by
    ext <;> simp [basisStateZero, basisStateOne]
  have hLe2 : pairBaseNormSpace.baseSeminorm ((1 : ℝ), (-1 : ℝ)) ≤ 2 := by
    have h := pairBaseNormSpace.baseSeminorm_le_of_split
      basisStateZero.pos basisStateOne.pos hDiff.symm
    change pairBaseNormSpace.baseSeminorm (1, -1) ≤ ((1 : ℝ) + 0) + (0 + 1) at h
    linarith
  have hGe2 : (2 : ℝ) ≤ pairBaseNormSpace.baseSeminorm ((1 : ℝ), (-1 : ℝ)) := by
    refine pairBaseNormSpace.le_baseSeminorm fun p q hp hq hEq => ?_
    have h1 : (1 : ℝ) = p.1 - q.1 := congrArg Prod.fst hEq
    have h2 : (-1 : ℝ) = p.2 - q.2 := congrArg Prod.snd hEq
    change (2 : ℝ) ≤ (p.1 + p.2) + (q.1 + q.2)
    linarith [hp.1, hp.2, hq.1, hq.2]
  have hDist1 : pairBaseNormSpace.baseDist basisStateZero.val basisStateOne.val = 1 := by
    unfold BaseNormSpace.baseDist
    rw [hDiff, le_antisymm hLe2 hGe2]
    norm_num
  have hApply : ∀ τ : State pairBaseNormSpace,
      Φ.applyState τ = mixState (1 / 2) (by norm_num) (by norm_num) τ basisStateZero := by
    intro τ
    apply State.ext
    change (1 - (1 / 2 : ℝ)) • τ.val + ((1 / 2 : ℝ) * pairBaseNormSpace.trace τ.val) •
        basisStateZero.val =
      (1 - (1 / 2 : ℝ)) • τ.val + (1 / 2 : ℝ) • basisStateZero.val
    rw [τ.unit_one, mul_one]
  have hDistHalf :
      pairBaseNormSpace.baseDist (Φ.applyState basisStateZero).val (Φ.applyState basisStateOne).val =
        (1 / 2 : ℝ) := by
    rw [hApply basisStateZero, hApply basisStateOne,
      baseDist_mixState_eq (1 / 2) (by norm_num) (by norm_num) basisStateZero basisStateOne
        basisStateZero,
      hDist1]
    norm_num
  refine ⟨hDist1, hDistHalf, ?_⟩
  rintro ⟨C, hFwd⟩
  have hIso := invertible_channel_state_isometry C basisStateZero basisStateOne
  rw [hFwd] at hIso
  linarith

end BipolarOpenTowerContinuous.SymmetryLimit
