import OperationalSpace.SimplexBase
import ProbabilityCore.ClassicalRecovery
import ObservationalChannels.ObservationalFidelity
import Becoming.HandoffOptionEntry

/-!
# Classical Simplex Readout Instruments, Bipartite CHSH, Broadcasting & Option-Value DPI (`ObservationalChannels.ClassicalL2`)

Layer-2 classical operational model moved from `OperationalSpace.Models.ClassicalL2`.
Base simplex space and Dirac compatibility live in `OperationalSpace.SimplexBase`, while
`FinDist` / `FinKernel` equivalences and TV-DPI live in `ProbabilityCore.ClassicalRecovery`.
This file hosts:
- `classicalReadoutInstrument`, `l2_projective_instrument_nondisturbing`
- `classicalBipartiteComposite`, `l2_bipartite_chsh_bounded`
- `classicalBroadcastChannel`, `l2_universal_broadcastable`
- `coarsePushChannel`, `optSurplus`, `handoffOptionEntry_netVec_baseNorm_bridge`
-/

namespace OperationalSpace.Models.ClassicalL2

open scoped BigOperators
open OperationalSpace
open OperationalSpace.SimplexBase
open ProbabilityCore.ClassicalRecovery

export OperationalSpace.SimplexBase (
  real_eq_pos_sub_neg abs_eq_pos_add_neg classicalUnit classicalUnit_apply
  classicalBaseNormSpace classical_baseSeminorm_eq_l1 classical_isSeparated
  classicalDiracVec classicalDiracState vec_eq_sum_dirac linearMap_classical_eq_sum
  classicalWeightForm l2_all_effects_joint_compatible
)

export ProbabilityCore.ClassicalRecovery (
  finDistToState stateToFinDist stateToFinDist_finDistToState finDistToState_stateToFinDist
  classical_baseDist_eq_tvDist finKernelChannel finKernelChannel_applyState
  l2_kernel_tv_dpi_via_baseSeminorm
)

/-- Classical projective readout instrument `branch k f u := if obs u = k then f u else 0`
induced by any finite observation map `obs : U → κ`. -/
def classicalReadoutInstrument {U κ : Type*} [Fintype U] [Fintype κ] [DecidableEq κ]
    (obs : U → κ) : OperationalInstrument (classicalBaseNormSpace U) κ where
  branch k :=
    { toFun := fun f u => if obs u = k then f u else 0
      map_add' := fun f g => funext fun u => by
        simp only [Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c f => funext fun u => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  maps_pos k f hf u := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs
    · exact hf u
    · exact le_rfl
  sum_preserves_unit f := by
    change ∑ k : κ, ∑ u : U, (if obs u = k then f u else 0) = ∑ u : U, f u
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp

/-- The non-selective average channel of `classicalReadoutInstrument obs` is the identity map. -/
theorem classicalReadoutInstrument_totalChannel_apply {U κ : Type*}
    [Fintype U] [Fintype κ] [DecidableEq κ] (obs : U → κ) (f : U → ℝ) :
    (classicalReadoutInstrument obs).totalChannel.map f = f := by
  funext u
  change (∑ k : κ, (classicalReadoutInstrument obs).branch k) f u = f u
  rw [LinearMap.sum_apply, Finset.sum_apply]
  change (∑ k : κ, if obs u = k then f u else 0) = f u
  simp

/-- **Tier +1 Property 2 (`l2_projective_instrument_nondisturbing`):**
Every classical projective readout instrument is completely non-disturbing across all effects
and normalized states. -/
theorem l2_projective_instrument_nondisturbing {U κ : Type*}
    [Fintype U] [Fintype κ] [DecidableEq κ] (obs : U → κ) :
    InstrumentNonDisturbing (classicalBaseNormSpace U) (classicalReadoutInstrument obs) := by
  intro e s
  have hst : (classicalReadoutInstrument obs).totalChannel.applyState s = s :=
    State.ext (classicalReadoutInstrument_totalChannel_apply obs s.val)
  rw [hst]

/-- Left marginalization channel `U × V → U` on `classicalBaseNormSpace`. -/
def classicalMargLeft (U V : Type*) [Fintype U] [Fintype V] :
    PositiveUnitMap (classicalBaseNormSpace (U × V)) (classicalBaseNormSpace U) where
  map :=
    { toFun := fun f u => ∑ v : V, f (u, v)
      map_add' := fun f g => funext fun u => Finset.sum_add_distrib
      map_smul' := fun c f => funext fun u => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
  maps_cone hf u := Finset.sum_nonneg fun v _ => hf (u, v)
  preserves_trace f := by
    change (∑ u : U, ∑ v : V, f (u, v)) = ∑ uv : U × V, f uv
    exact (Fintype.sum_prod_type f).symm

/-- Right marginalization channel `U × V → V` on `classicalBaseNormSpace`. -/
def classicalMargRight (U V : Type*) [Fintype U] [Fintype V] :
    PositiveUnitMap (classicalBaseNormSpace (U × V)) (classicalBaseNormSpace V) where
  map :=
    { toFun := fun f v => ∑ u : U, f (u, v)
      map_add' := fun f g => funext fun v => Finset.sum_add_distrib
      map_smul' := fun c f => funext fun v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
  maps_cone hf v := Finset.sum_nonneg fun u _ => hf (u, v)
  preserves_trace f := by
    change (∑ v : V, ∑ u : U, f (u, v)) = ∑ uv : U × V, f uv
    rw [Finset.sum_comm]
    exact (Fintype.sum_prod_type f).symm

/-- Classical independent product state `s₁ ⊗ s₂` on `U × V`. -/
def classicalProdState {U V : Type*} [Fintype U] [Fintype V]
    (s₁ : State (classicalBaseNormSpace U)) (s₂ : State (classicalBaseNormSpace V)) :
    State (classicalBaseNormSpace (U × V)) where
  val uv := s₁.val uv.1 * s₂.val uv.2
  pos uv := mul_nonneg (s₁.pos uv.1) (s₂.pos uv.2)
  unit_one := by
    change ∑ uv : U × V, s₁.val uv.1 * s₂.val uv.2 = 1
    rw [Fintype.sum_prod_type]
    calc
      ∑ u : U, ∑ v : V, s₁.val u * s₂.val v
          = ∑ u : U, s₁.val u * ∑ v : V, s₂.val v :=
            Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ u : U, s₁.val u := by
            refine Finset.sum_congr rfl fun u _ => ?_
            have h2 : ∑ v : V, s₂.val v = 1 := s₂.unit_one
            rw [h2, mul_one]
      _ = 1 := s₁.unit_one

/-- Coordinate-free bilinear product functional `(φ ⊗ ψ)(f) := φ (u ↦ ψ (v ↦ f (u, v)))`. -/
def classicalProdForm {U V : Type*}
    (φ : (U → ℝ) →ₗ[ℝ] ℝ) (ψ : (V → ℝ) →ₗ[ℝ] ℝ) : (U × V → ℝ) →ₗ[ℝ] ℝ where
  toFun f := φ (fun u => ψ (fun v => f (u, v)))
  map_add' f g := by
    have hfun : (fun u => ψ (fun v => (f + g) (u, v))) =
        (fun u => ψ (fun v => f (u, v))) + (fun u => ψ (fun v => g (u, v))) := by
      funext u
      exact ψ.map_add (fun v => f (u, v)) (fun v => g (u, v))
    rw [hfun, map_add]
  map_smul' c f := by
    have hfun : (fun u => ψ (fun v => (c • f) (u, v))) =
        c • (fun u => ψ (fun v => f (u, v))) := by
      funext u
      exact ψ.map_smul c (fun v => f (u, v))
    rw [hfun, map_smul]
    rfl

/-- Canonical classical `BipartiteComposite` on `U × V → ℝ`. -/
def classicalBipartiteComposite (U V : Type*) [Fintype U] [Fintype V] :
    BipartiteComposite (classicalBaseNormSpace U) (classicalBaseNormSpace V)
      (classicalBaseNormSpace (U × V)) where
  margLeft := classicalMargLeft U V
  margRight := classicalMargRight U V
  prodState := classicalProdState
  margLeft_prod s₁ s₂ := by
    apply State.ext
    funext u
    change ∑ v : V, s₁.val u * s₂.val v = s₁.val u
    rw [← Finset.mul_sum]
    have h2 : ∑ v : V, s₂.val v = 1 := s₂.unit_one
    rw [h2, mul_one]
  margRight_prod s₁ s₂ := by
    apply State.ext
    funext v
    change ∑ u : U, s₁.val u * s₂.val v = s₂.val v
    rw [← Finset.sum_mul]
    have h1 : ∑ u : U, s₁.val u = 1 := s₁.unit_one
    rw [h1, one_mul]
  prodForm := classicalProdForm
  prodForm_prodState φ ψ s₁ s₂ := by
    change φ (fun u => ψ (fun v => s₁.val u * s₂.val v)) = φ s₁.val * ψ s₂.val
    have hinner : (fun u => ψ (fun v => s₁.val u * s₂.val v)) = (ψ s₂.val) • s₁.val := by
      funext u
      have hrow : (fun v => s₁.val u * s₂.val v) = s₁.val u • s₂.val := rfl
      rw [hrow, map_smul, smul_eq_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hinner, map_smul, smul_eq_mul, mul_comm]
  prodForm_add_left f₁ f₂ g x := rfl
  prodForm_smul_left c f g x := rfl
  prodForm_add_right f g₁ g₂ x := by
    change f (fun u => (g₁ + g₂) (fun v => x (u, v))) =
      f (fun u => g₁ (fun v => x (u, v))) + f (fun u => g₂ (fun v => x (u, v)))
    have hfun : (fun u => (g₁ + g₂) (fun v => x (u, v))) =
        (fun u => g₁ (fun v => x (u, v))) + (fun u => g₂ (fun v => x (u, v))) := rfl
    rw [hfun, map_add]
  prodForm_smul_right c f g x := by
    change f (fun u => (c • g) (fun v => x (u, v))) = c * f (fun u => g (fun v => x (u, v)))
    have hfun : (fun u => (c • g) (fun v => x (u, v))) =
        c • (fun u => g (fun v => x (u, v))) := rfl
    rw [hfun, map_smul, smul_eq_mul]
  prodForm_unit x := by
    change (∑ u : U, ∑ v : V, x (u, v)) = ∑ uv : U × V, x uv
    exact (Fintype.sum_prod_type x).symm
  prodForm_pos e₁ e₂ x hx := by
    change 0 ≤ e₁.form (fun u => e₂.form (fun v => x (u, v)))
    refine e₁.nonneg_on_pos fun u => ?_
    exact e₂.nonneg_on_pos fun v => hx (u, v)

/-- **Tier +1 Property 3 (`l2_bipartite_chsh_bounded`):**
Every classical bipartite state on `U × V` decomposes as a convex combination of Dirac product
states and therefore satisfies `|CHSH| ≤ 2` across all local binary effects. -/
theorem l2_bipartite_chsh_bounded (U V : Type*) [Fintype U] [Fintype V] :
    CHSHBounded (classicalBipartiteComposite U V) (fun _ => True) := by
  classical
  intro s _ a₀ a₁ b₀ b₁
  have hs : s.val = ∑ uv : U × V, s.val uv •
      ((classicalBipartiteComposite U V).prodState
        (classicalDiracState uv.1) (classicalDiracState uv.2)).val := by
    funext p
    rcases p with ⟨u₀, v₀⟩
    rw [Finset.sum_apply]
    change s.val (u₀, v₀) = ∑ uv : U × V,
      s.val uv * ((if u₀ = uv.1 then (1 : ℝ) else 0) * (if v₀ = uv.2 then (1 : ℝ) else 0))
    rw [Finset.sum_eq_single (u₀, v₀)]
    · simp
    · intro uv _ huv
      by_cases hu : u₀ = uv.1
      · have hv : v₀ ≠ uv.2 := fun hv => huv (Prod.ext hu.symm hv.symm)
        simp [hv]
      · simp [hu]
    · intro hmem
      exact absurd (Finset.mem_univ (u₀, v₀)) hmem
  exact chsh_le_two_of_convex_product (classicalBipartiteComposite U V)
    s.val s.pos s.unit_one
    (fun uv => classicalDiracState uv.1) (fun uv => classicalDiracState uv.2)
    s hs a₀ a₁ b₀ b₁

/-- Classical universal diagonal copying / broadcasting channel `U → U × U`. -/
def classicalBroadcastChannel (U : Type*) [Fintype U] [DecidableEq U] :
    PositiveUnitMap (classicalBaseNormSpace U) (classicalBaseNormSpace (U × U)) where
  map :=
    { toFun := fun f uv => if uv.1 = uv.2 then f uv.1 else 0
      map_add' := fun f g => funext fun uv => by
        simp only [Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c f => funext fun uv => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  maps_cone hf uv := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs
    · exact hf uv.1
    · exact le_rfl
  preserves_trace f := by
    change ∑ uv : U × U, (if uv.1 = uv.2 then f uv.1 else 0) = ∑ u : U, f u
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp

/-- **Tier +1 Property 4 (`l2_universal_broadcastable`):**
Classical probability supports universal state broadcasting across all states via
`classicalBroadcastChannel U`. -/
theorem l2_universal_broadcastable (U : Type*) [Fintype U] [DecidableEq U] :
    Broadcasts (classicalBipartiteComposite U U) (fun _ => True)
      (classicalBroadcastChannel U) := by
  intro s _
  constructor
  · apply State.ext
    funext u
    change ∑ v : U, (if u = v then s.val u else 0) = s.val u
    simp
  · apply State.ext
    funext v
    change ∑ u : U, (if u = v then s.val u else 0) = s.val v
    simp

/-! ## Section 4: `Becoming.HandoffOptionEntry` Join — Option-Value Loss as Exact Base-Norm DPI -/

/-- Deterministic coarse-graining pushforward `g_* : (O → ℝ) → (Z → ℝ)` realized as an
`PositiveUnitMap` between classical base-norm spaces. -/
def coarsePushChannel {O Z : Type*} [Fintype O] [Fintype Z] [DecidableEq Z] (g : O → Z) :
    PositiveUnitMap (classicalBaseNormSpace O) (classicalBaseNormSpace Z) where
  map :=
    { toFun := fun f z => ∑ o : O, if g o = z then f o else 0
      map_add' := fun f₁ f₂ => funext fun z => by
        simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun o _ => ?_
        split_ifs <;> ring
      map_smul' := fun c f => funext fun z => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun o _ => ?_
        split_ifs <;> ring }
  maps_cone hf z := Finset.sum_nonneg fun o _ => by
    split_ifs
    · exact hf o
    · exact le_rfl
  preserves_trace f := by
    change ∑ z : Z, ∑ o : O, (if g o = z then f o else 0) = ∑ o : O, f o
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    simp

/-- Clipped optimal threshold-decision surplus `∑ o, max (v o) 0` for a signed payoff vector `v`. -/
def optSurplus {O : Type*} [Fintype O] (v : O → ℝ) : ℝ :=
  ∑ o : O, max (v o) 0

/-- Exact pointwise algebraic identity `2 * max x 0 = |x| + x`. -/
theorem two_mul_max_zero (x : ℝ) : 2 * max x 0 = |x| + x := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, abs_of_nonneg hx]; ring
  · rw [max_eq_right hx, abs_of_nonpos hx]; ring

/-- Doubled clipped surplus equals `baseNorm v + unit v` on `classicalBaseNormSpace O`. -/
theorem two_mul_optSurplus_eq_baseNorm_add_unit {O : Type*} [Fintype O] (v : O → ℝ) :
    2 * optSurplus v =
      (classicalBaseNormSpace O).baseSeminorm v + (classicalBaseNormSpace O).trace v := by
  unfold optSurplus
  rw [classical_baseSeminorm_eq_l1]
  change 2 * ∑ o : O, max (v o) 0 = (∑ o : O, |v o|) + ∑ o : O, v o
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun o _ => two_mul_max_zero (v o)

/-- **Exact Base-Norm DPI Identity for Option-Value Loss (`optionValue_loss_eq_half_baseNorm_drop`):**
For ANY finite observation coarsening `g : O → Z` and ANY signed net-payoff vector `v : O → ℝ`,
twice the option-value coarsening loss equals the exact base-norm drop `‖v‖₁ - ‖g_* v‖₁`. -/
theorem optionValue_loss_eq_half_baseNorm_drop {O Z : Type*} [Fintype O] [Fintype Z] [DecidableEq Z]
    (g : O → Z) (v : O → ℝ) :
    2 * (optSurplus v - optSurplus ((coarsePushChannel g).map v)) =
      (classicalBaseNormSpace O).baseSeminorm v -
        (classicalBaseNormSpace Z).baseSeminorm ((coarsePushChannel g).map v) := by
  have hFine := two_mul_optSurplus_eq_baseNorm_add_unit v
  have hCoarse := two_mul_optSurplus_eq_baseNorm_add_unit ((coarsePushChannel g).map v)
  have hUnit : (classicalBaseNormSpace Z).trace ((coarsePushChannel g).map v) =
      (classicalBaseNormSpace O).trace v :=
    (coarsePushChannel g).preserves_trace v
  linarith

/-- **Core Kernel II Derivation of Option-Value Monotonicity (`coarse_graining_optSurplus_le_via_baseSeminorm_dpi`):**
Option-value monotonicity under coarse-graining follows in two lines directly from
`PositiveUnitMap.baseSeminorm_dpi`. -/
theorem coarse_graining_optSurplus_le_via_baseSeminorm_dpi {O Z : Type*}
    [Fintype O] [Fintype Z] [DecidableEq Z] (g : O → Z) (v : O → ℝ) :
    optSurplus ((coarsePushChannel g).map v) ≤ optSurplus v := by
  have hId := optionValue_loss_eq_half_baseNorm_drop g v
  have hDpi := (coarsePushChannel g).baseSeminorm_dpi v
  linarith

/-- Pointwise cast bridge between `Nat` truncated subtraction in `Becoming.HandoffOptionEntry`
and real `max (a - b) 0`. -/
theorem nat_sub_cast_eq_max_sub (a b : Nat) :
    ((a - b : Nat) : ℝ) = max ((a : ℝ) - (b : ℝ)) 0 := by
  rcases le_total b a with hba | hab
  · rw [Nat.cast_sub hba, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr hba))]
  · rw [Nat.sub_eq_zero_of_le hab, Nat.cast_zero,
      max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr hab))]

/-- **Exact Join with `Becoming.HandoffOptionEntry` (`handoffOptionEntry_netVec_baseNorm_bridge`):**
For the signed payoff vector `v_o = D * P_o - k * T_o` from `Becoming.HandoffOptionEntry.posMass`
and `totMass`, clipped `Nat` cell optima cast identically to `max (v o) 0`, and twice the
coarse-graining option-value loss equals the exact Core Kernel II base-norm drop
`baseNorm v - baseNorm ((coarsePushChannel g).map v)`. -/
theorem handoffOptionEntry_netVec_baseNorm_bridge {W O Z : Type}
    [Fintype O] [Fintype Z] [DecidableEq Z]
    (ws : List (W × Nat)) (eqO : O → O → Bool) (f : W → O) (g : O → Z) (Q : W → Bool)
    (k D : Nat) :
    let v : O → ℝ := fun o =>
      (D : ℝ) * (Becoming.HandoffOptionEntry.posMass ws eqO f Q o : ℝ) -
        (k : ℝ) * (Becoming.HandoffOptionEntry.totMass ws eqO f o : ℝ)
    (∀ o : O,
      ((D * Becoming.HandoffOptionEntry.posMass ws eqO f Q o -
        k * Becoming.HandoffOptionEntry.totMass ws eqO f o : Nat) : ℝ) = max (v o) 0) ∧
    2 * (optSurplus v - optSurplus ((coarsePushChannel g).map v)) =
      (classicalBaseNormSpace O).baseSeminorm v -
        (classicalBaseNormSpace Z).baseSeminorm ((coarsePushChannel g).map v) ∧
    optSurplus ((coarsePushChannel g).map v) ≤ optSurplus v := by
  intro v
  refine ⟨fun o => ?_, optionValue_loss_eq_half_baseNorm_drop g v,
    coarse_graining_optSurplus_le_via_baseSeminorm_dpi g v⟩
  rw [nat_sub_cast_eq_max_sub, Nat.cast_mul, Nat.cast_mul]


end OperationalSpace.Models.ClassicalL2
