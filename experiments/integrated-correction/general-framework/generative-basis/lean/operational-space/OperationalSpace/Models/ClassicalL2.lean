import OperationalSpace.Base
import OperationalSpace.Classicality
import ObservationalFidelity
import Becoming.HandoffOptionEntry

/-!
# Core Kernel II — Model A: Classical Finite Probability (`OperationalSpace.Models.ClassicalL2`)

AI-written (Core Kernel II, 28 November 2026). Instantiates finite classical probability
(`ObservationalFidelity.FinDist`, `ObservationalFidelity.FinKernel`) directly as Model A
of `OperationalSpace.Base` and `OperationalSpace.Classicality` (with zero upward imports
into `UniversalKernel.*` and zero quantum/Cholesky detours):

1. **Base-Norm Realization (`classicalBaseNormSpace`, `classical_baseNorm_eq_l1`,
   `classical_isSeparated`):**
   On `(U → ℝ)` with cone `Pos f := ∀ u, 0 ≤ f u` and unit `unit f := ∑ u, f u`, the
   intrinsic split base-norm equals the exact `ℓ¹` norm `∑ u, |f u|` and is separated.
2. **Exact State & Metric Equivalence (`finDistToState`, `stateToFinDist`,
   `classical_baseDist_eq_tvDist`):**
   Bijective state correspondence with `ObservationalFidelity.FinDist U` identifying
   `(classicalBaseNormSpace U).baseDist` identically with `ObservationalFidelity.tvDist`.
3. **Markov Kernel Lift & Direct Universal DPI (`finKernelChannel`,
   `l2_kernel_tv_dpi_via_baseNorm`):**
   Every finite stochastic kernel `K : ObservationalFidelity.FinKernel U V` lifts to an
   `OperationalChannel` agreeing on states with `pushKernel K`, deriving classical TV data
   processing in two lines directly from `OperationalChannel.baseDist_dpi`.
4. **All Four Matrix-Free Tier +1 Classicality Properties:**
   - `l2_all_effects_joint_compatible`: every pair of classical effects is `JointEffectCompatible`.
   - `l2_projective_instrument_nondisturbing`: every classical readout instrument is
     `InstrumentNonDisturbing`.
   - `l2_bipartite_chsh_bounded`: every bipartite classical state on `classicalBipartiteComposite`
     obeys `CHSHBounded` (`|CHSH| ≤ 2`) as a convex combination of Dirac product states.
   - `l2_universal_broadcastable`: diagonal copying `classicalBroadcastChannel` satisfies
     `StateBroadcastable` across all classical states.

All declarations are named and non-private, use no `lemma`, `class`, `opaque`, `sorry`, `admit`,
`axiom`, `unsafe`, `native_decide`, or unnamed `instance`, contain zero disallowed market words,
and depend only on Lean's three standard axioms via Mathlib.
-/

namespace OperationalSpace.Models.ClassicalL2

open scoped BigOperators
open OperationalSpace

/-! ## Section 1: Classical Base-Norm Space, `ℓ¹` Characterization & Separation -/

/-- Elementary positive/negative part decomposition `x = max x 0 - max (-x) 0`. -/
theorem real_eq_pos_sub_neg (x : ℝ) : x = max x 0 - max (-x) 0 := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]

/-- Elementary absolute-value identity `|x| = max x 0 + max (-x) 0`. -/
theorem abs_eq_pos_add_neg (x : ℝ) : |x| = max x 0 + max (-x) 0 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero]
  · rw [abs_of_nonpos hx, max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_add]

/-- Summation unit functional `f ↦ ∑ u, f u` on finite real functions `U → ℝ`. -/
def classicalUnit (U : Type*) [Fintype U] : (U → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ u : U, f u
  map_add' f g := Finset.sum_add_distrib
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

theorem classicalUnit_apply {U : Type*} [Fintype U] (f : U → ℝ) :
    classicalUnit U f = ∑ u : U, f u :=
  rfl

/-- Classical finite-dimensional base-norm space `(U → ℝ)` with nonnegative cone `∀ u, 0 ≤ f u`
and summation unit functional `∑ u, f u`. -/
def classicalBaseNormSpace (U : Type*) [Fintype U] : BaseNormSpace (U → ℝ) where
  Pos f := ∀ u : U, 0 ≤ f u
  pos_zero _ := le_rfl
  pos_add hf hg u := add_nonneg (hf u) (hg u)
  pos_smul hc hf u := mul_nonneg hc (hf u)
  generating f :=
    ⟨fun u => max (f u) 0, fun u => max (-f u) 0,
     fun _ => le_max_right _ _, fun _ => le_max_right _ _,
     funext fun u => real_eq_pos_sub_neg (f u)⟩
  unit := classicalUnit U
  unit_nonneg hf := Finset.sum_nonneg fun u _ => hf u

/-- **Exact `ℓ¹` Characterization (`classical_baseNorm_eq_l1`):**
On `classicalBaseNormSpace U`, the intrinsic split base-norm equals `∑ u, |f u|`. -/
theorem classical_baseNorm_eq_l1 {U : Type*} [Fintype U] (f : U → ℝ) :
    (classicalBaseNormSpace U).baseNorm f = ∑ u : U, |f u| := by
  apply le_antisymm
  · let p : U → ℝ := fun u => max (f u) 0
    let q : U → ℝ := fun u => max (-f u) 0
    have hp : (classicalBaseNormSpace U).Pos p := fun _ => le_max_right _ _
    have hq : (classicalBaseNormSpace U).Pos q := fun _ => le_max_right _ _
    have hEq : f = p - q := funext fun u => real_eq_pos_sub_neg (f u)
    have hle := (classicalBaseNormSpace U).baseNorm_le_of_split hp hq hEq
    have hsum : (classicalBaseNormSpace U).unit p + (classicalBaseNormSpace U).unit q =
        ∑ u : U, |f u| := by
      change (∑ u : U, max (f u) 0) + (∑ u : U, max (-f u) 0) = ∑ u : U, |f u|
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => (abs_eq_pos_add_neg (f u)).symm
    rwa [hsum] at hle
  · refine (classicalBaseNormSpace U).le_baseNorm fun p q hp hq hEq => ?_
    change ∑ u : U, |f u| ≤ (∑ u : U, p u) + (∑ u : U, q u)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    have hu : f u = p u - q u := congrFun hEq u
    rw [hu]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hp u), abs_of_nonneg (hq u)])

/-- `classicalBaseNormSpace U` is separated: `baseNorm f = 0 → f = 0`. -/
theorem classical_isSeparated (U : Type*) [Fintype U] :
    (classicalBaseNormSpace U).IsSeparated := by
  intro f hf
  rw [classical_baseNorm_eq_l1] at hf
  have hall : ∀ u ∈ (Finset.univ : Finset U), |f u| = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun u _ => abs_nonneg (f u)).mp hf
  funext u
  exact abs_eq_zero.mp (hall u (Finset.mem_univ u))

/-! ## Section 2: Exact State Equivalence & Direct Markov-Kernel TV-DPI -/

/-- Canonical embedding `ObservationalFidelity.FinDist U → State (classicalBaseNormSpace U)`. -/
def finDistToState {U : Type*} [Fintype U] (p : ObservationalFidelity.FinDist U) :
    State (classicalBaseNormSpace U) where
  val := p.w
  pos := p.nonneg
  unit_one := p.sum_eq_one

/-- Canonical inverse `State (classicalBaseNormSpace U) → ObservationalFidelity.FinDist U`. -/
def stateToFinDist {U : Type*} [Fintype U] (s : State (classicalBaseNormSpace U)) :
    ObservationalFidelity.FinDist U where
  w := s.val
  nonneg := s.pos
  sum_eq_one := s.unit_one

theorem stateToFinDist_finDistToState {U : Type*} [Fintype U]
    (p : ObservationalFidelity.FinDist U) :
    stateToFinDist (finDistToState p) = p :=
  ObservationalFidelity.FinDist.ext fun _ => rfl

theorem finDistToState_stateToFinDist {U : Type*} [Fintype U]
    (s : State (classicalBaseNormSpace U)) :
    finDistToState (stateToFinDist s) = s :=
  State.ext rfl

/-- Exact metric identification: classical `baseDist` coincides identically with `tvDist`. -/
theorem classical_baseDist_eq_tvDist {U : Type*} [Fintype U]
    (p q : ObservationalFidelity.FinDist U) :
    (classicalBaseNormSpace U).baseDist (finDistToState p).val (finDistToState q).val =
      ObservationalFidelity.tvDist p q := by
  unfold BaseNormSpace.baseDist
  rw [classical_baseNorm_eq_l1]
  rfl

/-- Lift any finite Markov kernel `K : ObservationalFidelity.FinKernel U V` directly to an
`OperationalChannel (classicalBaseNormSpace U) (classicalBaseNormSpace V)`. -/
noncomputable def finKernelChannel {U V : Type*} [Fintype U] [Fintype V]
    (K : ObservationalFidelity.FinKernel U V) :
    OperationalChannel (classicalBaseNormSpace U) (classicalBaseNormSpace V) where
  map :=
    { toFun := fun f v => ∑ u : U, f u * (K u).w v
      map_add' := fun f g => funext fun v => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f => funext fun v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  maps_pos := fun hf v =>
    Finset.sum_nonneg fun u _ => mul_nonneg (hf u) ((K u).nonneg v)
  preserves_unit := fun f => by
    change ∑ v : V, ∑ u : U, f u * (K u).w v = ∑ u : U, f u
    rw [Finset.sum_comm]
    calc
      ∑ u : U, ∑ v : V, f u * (K u).w v
          = ∑ u : U, f u * ∑ v : V, (K u).w v :=
            Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ u : U, f u :=
            Finset.sum_congr rfl fun u _ => by rw [(K u).sum_eq_one, mul_one]

/-- On normalized states, `finKernelChannel K` agrees identically with `pushKernel K`. -/
theorem finKernelChannel_applyState {U V : Type*} [Fintype U] [Fintype V]
    (K : ObservationalFidelity.FinKernel U V) (p : ObservationalFidelity.FinDist U) :
    (finKernelChannel K).applyState (finDistToState p) =
      finDistToState (ObservationalFidelity.pushKernel K p) :=
  State.ext rfl

/-- **Board Rule 9 Flagship (`l2_kernel_tv_dpi_via_baseNorm`):**
Classical Markov-kernel TV data processing proved in two lines directly from the universal
base-norm DPI (`OperationalChannel.baseDist_dpi`), with zero quantum/Cholesky detour. -/
theorem l2_kernel_tv_dpi_via_baseNorm {U V : Type*} [Fintype U] [Fintype V]
    (K : ObservationalFidelity.FinKernel U V) (p q : ObservationalFidelity.FinDist U) :
    ObservationalFidelity.tvDist (ObservationalFidelity.pushKernel K p)
      (ObservationalFidelity.pushKernel K q) ≤ ObservationalFidelity.tvDist p q := by
  rw [← classical_baseDist_eq_tvDist, ← classical_baseDist_eq_tvDist,
    ← finKernelChannel_applyState, ← finKernelChannel_applyState]
  exact (finKernelChannel K).baseDist_dpi (finDistToState p) (finDistToState q)

/-! ## Section 3: All Four Matrix-Free Tier +1 Classicality Laws on `L2` -/

/-- Point-mass indicator vector `u' ↦ if u' = u then 1 else 0` on a finite carrier `U`. -/
def classicalDiracVec {U : Type*} [DecidableEq U] (u : U) : U → ℝ :=
  fun u' => if u' = u then 1 else 0

/-- Normalized Dirac point-mass state at `u : U` in `classicalBaseNormSpace U`. -/
def classicalDiracState {U : Type*} [Fintype U] [DecidableEq U] (u : U) :
    State (classicalBaseNormSpace U) where
  val := classicalDiracVec u
  pos u' := by
    dsimp only [classicalDiracVec]
    split_ifs <;> norm_num
  unit_one := by
    change ∑ u' : U, (if u' = u then (1 : ℝ) else 0) = 1
    simp

/-- Expansion of any function `f : U → ℝ` in the classical Dirac basis. -/
theorem vec_eq_sum_dirac {U : Type*} [Fintype U] [DecidableEq U] (f : U → ℝ) :
    f = ∑ u : U, f u • classicalDiracVec u := by
  funext u₀
  rw [Finset.sum_apply]
  change f u₀ = ∑ u : U, f u * (if u₀ = u then (1 : ℝ) else 0)
  rw [Finset.sum_eq_single u₀]
  · simp
  · intro u _ hu
    simp [Ne.symm hu]
  · intro hmem
    exact absurd (Finset.mem_univ u₀) hmem

/-- Every linear functional `φ : (U → ℝ) →ₗ[ℝ] ℝ` evaluates as a weighted sum against its
values on Dirac basis vectors. -/
theorem linearMap_classical_eq_sum {U : Type*} [Fintype U] [DecidableEq U]
    (φ : (U → ℝ) →ₗ[ℝ] ℝ) (x : U → ℝ) :
    φ x = ∑ u : U, x u * φ (classicalDiracVec u) := by
  conv_lhs => rw [vec_eq_sum_dirac x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul, smul_eq_mul]

/-- Weighted summation functional `x ↦ ∑ u, x u * w u`. -/
def classicalWeightForm {U : Type*} [Fintype U] (w : U → ℝ) : (U → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ u : U, x u * w u
  map_add' x y := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

/-- **Tier +1 Property 1 (`l2_all_effects_joint_compatible`):**
Every pair of classical effects `e, f : Effect (classicalBaseNormSpace U)` admits a 4-outcome
positive joint refinement via pointwise multiplication of their `[0, 1]` response weights. -/
theorem l2_all_effects_joint_compatible {U : Type*} [Fintype U]
    (e f : Effect (classicalBaseNormSpace U)) :
    JointEffectCompatible (classicalBaseNormSpace U) e f := by
  classical
  let we : U → ℝ := fun u => e.form (classicalDiracVec u)
  let wf : U → ℝ := fun u => f.form (classicalDiracVec u)
  have hwe : ∀ u, 0 ≤ we u ∧ we u ≤ 1 := fun u => e.eval_bounds (classicalDiracState u)
  have hwf : ∀ u, 0 ≤ wf u ∧ wf u ≤ 1 := fun u => f.eval_bounds (classicalDiracState u)
  let g : Bool × Bool → ((U → ℝ) →ₗ[ℝ] ℝ) := fun ab =>
    cond ab.1
      (cond ab.2
        (classicalWeightForm fun u => we u * wf u)
        (classicalWeightForm fun u => we u * (1 - wf u)))
      (cond ab.2
        (classicalWeightForm fun u => (1 - we u) * wf u)
        (classicalWeightForm fun u => (1 - we u) * (1 - wf u)))
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · intro ab x hx
    rcases ab with ⟨a, b⟩
    cases a <;> cases b
    · exact Finset.sum_nonneg fun u _ =>
        mul_nonneg (hx u) (mul_nonneg (sub_nonneg.mpr (hwe u).2) (sub_nonneg.mpr (hwf u).2))
    · exact Finset.sum_nonneg fun u _ =>
        mul_nonneg (hx u) (mul_nonneg (sub_nonneg.mpr (hwe u).2) (hwf u).1)
    · exact Finset.sum_nonneg fun u _ =>
        mul_nonneg (hx u) (mul_nonneg (hwe u).1 (sub_nonneg.mpr (hwf u).2))
    · exact Finset.sum_nonneg fun u _ =>
        mul_nonneg (hx u) (mul_nonneg (hwe u).1 (hwf u).1)
  · intro x
    change (∑ u : U, x u * (we u * wf u)) + (∑ u : U, x u * (we u * (1 - wf u))) = e.form x
    rw [← Finset.sum_add_distrib, linearMap_classical_eq_sum e.form x]
    exact Finset.sum_congr rfl fun u _ => by ring
  · intro x
    change (∑ u : U, x u * ((1 - we u) * wf u)) +
        (∑ u : U, x u * ((1 - we u) * (1 - wf u))) =
      (∑ u : U, x u) - e.form x
    rw [← Finset.sum_add_distrib, linearMap_classical_eq_sum e.form x, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  · intro x
    change (∑ u : U, x u * (we u * wf u)) + (∑ u : U, x u * ((1 - we u) * wf u)) = f.form x
    rw [← Finset.sum_add_distrib, linearMap_classical_eq_sum f.form x]
    exact Finset.sum_congr rfl fun u _ => by ring
  · intro x
    change (∑ u : U, x u * (we u * (1 - wf u))) +
        (∑ u : U, x u * ((1 - we u) * (1 - wf u))) =
      (∑ u : U, x u) - f.form x
    rw [← Finset.sum_add_distrib, linearMap_classical_eq_sum f.form x, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring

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
    OperationalChannel (classicalBaseNormSpace (U × V)) (classicalBaseNormSpace U) where
  map :=
    { toFun := fun f u => ∑ v : V, f (u, v)
      map_add' := fun f g => funext fun u => Finset.sum_add_distrib
      map_smul' := fun c f => funext fun u => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
  maps_pos hf u := Finset.sum_nonneg fun v _ => hf (u, v)
  preserves_unit f := by
    change (∑ u : U, ∑ v : V, f (u, v)) = ∑ uv : U × V, f uv
    exact (Fintype.sum_prod_type f).symm

/-- Right marginalization channel `U × V → V` on `classicalBaseNormSpace`. -/
def classicalMargRight (U V : Type*) [Fintype U] [Fintype V] :
    OperationalChannel (classicalBaseNormSpace (U × V)) (classicalBaseNormSpace V) where
  map :=
    { toFun := fun f v => ∑ u : U, f (u, v)
      map_add' := fun f g => funext fun v => Finset.sum_add_distrib
      map_smul' := fun c f => funext fun v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
  maps_pos hf v := Finset.sum_nonneg fun u _ => hf (u, v)
  preserves_unit f := by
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
    OperationalChannel (classicalBaseNormSpace U) (classicalBaseNormSpace (U × U)) where
  map :=
    { toFun := fun f uv => if uv.1 = uv.2 then f uv.1 else 0
      map_add' := fun f g => funext fun uv => by
        simp only [Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c f => funext fun uv => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  maps_pos hf uv := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs
    · exact hf uv.1
    · exact le_rfl
  preserves_unit f := by
    change ∑ uv : U × U, (if uv.1 = uv.2 then f uv.1 else 0) = ∑ u : U, f u
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp

/-- **Tier +1 Property 4 (`l2_universal_broadcastable`):**
Classical probability supports universal state broadcasting across all states via
`classicalBroadcastChannel U`. -/
theorem l2_universal_broadcastable (U : Type*) [Fintype U] [DecidableEq U] :
    StateBroadcastable (classicalBipartiteComposite U U) (fun _ => True)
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
`OperationalChannel` between classical base-norm spaces. -/
def coarsePushChannel {O Z : Type*} [Fintype O] [Fintype Z] [DecidableEq Z] (g : O → Z) :
    OperationalChannel (classicalBaseNormSpace O) (classicalBaseNormSpace Z) where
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
  maps_pos hf z := Finset.sum_nonneg fun o _ => by
    split_ifs
    · exact hf o
    · exact le_rfl
  preserves_unit f := by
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
      (classicalBaseNormSpace O).baseNorm v + (classicalBaseNormSpace O).unit v := by
  unfold optSurplus
  rw [classical_baseNorm_eq_l1]
  change 2 * ∑ o : O, max (v o) 0 = (∑ o : O, |v o|) + ∑ o : O, v o
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun o _ => two_mul_max_zero (v o)

/-- **Exact Base-Norm DPI Identity for Option-Value Loss (`optionValue_loss_eq_half_baseNorm_drop`):**
For ANY finite observation coarsening `g : O → Z` and ANY signed net-payoff vector `v : O → ℝ`,
twice the option-value coarsening loss equals the exact base-norm drop `‖v‖₁ - ‖g_* v‖₁`. -/
theorem optionValue_loss_eq_half_baseNorm_drop {O Z : Type*} [Fintype O] [Fintype Z] [DecidableEq Z]
    (g : O → Z) (v : O → ℝ) :
    2 * (optSurplus v - optSurplus ((coarsePushChannel g).map v)) =
      (classicalBaseNormSpace O).baseNorm v -
        (classicalBaseNormSpace Z).baseNorm ((coarsePushChannel g).map v) := by
  have hFine := two_mul_optSurplus_eq_baseNorm_add_unit v
  have hCoarse := two_mul_optSurplus_eq_baseNorm_add_unit ((coarsePushChannel g).map v)
  have hUnit : (classicalBaseNormSpace Z).unit ((coarsePushChannel g).map v) =
      (classicalBaseNormSpace O).unit v :=
    (coarsePushChannel g).preserves_unit v
  linarith

/-- **Core Kernel II Derivation of Option-Value Monotonicity (`coarse_graining_optSurplus_le_via_baseNorm_dpi`):**
Option-value monotonicity under coarse-graining follows in two lines directly from
`OperationalChannel.baseNorm_dpi`. -/
theorem coarse_graining_optSurplus_le_via_baseNorm_dpi {O Z : Type*}
    [Fintype O] [Fintype Z] [DecidableEq Z] (g : O → Z) (v : O → ℝ) :
    optSurplus ((coarsePushChannel g).map v) ≤ optSurplus v := by
  have hId := optionValue_loss_eq_half_baseNorm_drop g v
  have hDpi := (coarsePushChannel g).baseNorm_dpi v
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
      (classicalBaseNormSpace O).baseNorm v -
        (classicalBaseNormSpace Z).baseNorm ((coarsePushChannel g).map v) ∧
    optSurplus ((coarsePushChannel g).map v) ≤ optSurplus v := by
  intro v
  refine ⟨fun o => ?_, optionValue_loss_eq_half_baseNorm_drop g v,
    coarse_graining_optSurplus_le_via_baseNorm_dpi g v⟩
  rw [nat_sub_cast_eq_max_sub, Nat.cast_mul, Nat.cast_mul]

end OperationalSpace.Models.ClassicalL2
