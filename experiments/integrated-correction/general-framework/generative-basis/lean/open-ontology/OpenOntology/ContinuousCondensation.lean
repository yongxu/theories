import UniversalKernel.Base
import UniversalKernel.UniversalLaws
import ObservationalFidelity
import ScaleIrreducibility.ContinuousMargin
import GenerativeViability.ContinuousFEPBridge
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Continuous & Stochastic Scale Condensation, Slow Manifolds, & Fixed-Dimension Walls (`OpenOntology.ContinuousCondensation`)

AI-written (Track A `#23 OpenOntology`, 28 November 2026). Strictly `L2` Mathlib layer
(ZERO `QuantumOperatorLayer` or `UniversalKernel.Instances` imports), formalizing:

1. **Approximate Stochastic Condensation (`ApproxCondensation`) & `δ = 0` Recovery:**
   - `ApproxCondensation`: approximate stochastic lumpability of micro kernel `K` onto macro
     kernel `L` along `f : U → O` with projected-distribution macro Dobrushin contraction
     `lamMacro ∈ [0, 1)` and row defect bound `δ ≥ 0` (explicitly NOT intra-fiber micro mixing,
     as witnessed by `approxCondensation_allows_persistent_hidden_micro_identity`).
   - `diracKernel`, `diracKernel_pushforward`, `approxCondensation_deterministic_iff_commutes`.
   - `approxCondensation_zero_recovers_exact`: setting `C.δ = 0` recovers zero `rowDefect`, exact
     pushforward commutation `pushforward f (K u) = L (f u)`, and `FiniteKrylov.FiberLumpable`.
2. **Spectral-Gap / Contractive Slow-Manifold Tube Transfer & Sharpness Witnesses:**
   - `condFinDistMetric`, `coupledCondMetric`, `approxCondensation_coupled_tube`,
     `approxCondensation_macro_contractive_tube`, and `approxCondensation_transfers_viability_kernel`
     (wrapping `ObservationalFidelity.kernelMetricLaxSim` + `kernel_contraction_tube_via_metricLaxSim`
     with explicit leakage slack premise `C.δ ≤ (1 - C.lamMacro) * Δ`).
   - `FastSlowManifold`, `FastSlowManifold.FastTubeState`, `FastSlowManifold.coupledOrbit`,
     `FastSlowManifold.condMacroTube`, `FastSlowManifold.coupledMacroTube`,
     `fastSlow_induces_macro_contractive_tube`, and `fastSlow_exact_decay_to_manifold` (exact
     geometric decay to `0` on the slow manifold when `δFast = 0`).
   - Concrete rational 2D witnesses `linearFastSlowWitness` + `linearFastSlow_certifies_viability`
     and `exactLinearFastSlowWitness` + `exactLinearFastSlow_decays_and_certifies`.
   - Sharpness / necessity counterexamples `noncontractive_fast_mode_never_decays_witness`
     (`lamFast = 1` never decays) and `leakage_excess_escapes_tube_witness` (`δ > (1 - α) * Δ`
     escapes the `Δ`-tube in finite steps, both scalar and stochastic).
3. **Quantitative Headroom-Gated Dimension Growth & Fixed-Dimension Blindness Wall:**
   - `reserveStep`, `reserveOrbit`, `reserveOrbit_eq`, `headroom_gated_dimension_growth_iff`,
     `dimension_growth_rescues_viability_kernel`.
   - `exists_kernel_mode_of_linear_proj` & `fixed_dim_linear_projection_blindness_wall`: every
     `d`-dimensional linear projection `P : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ)` admits a nonzero
     kernel mode `v` and explicit functional `g x := (v ⬝ᵥ x) / (v ⬝ᵥ v)` breaking every `< 1 / 2`
     `ApproxSummary` through `P`, while `(P x, g x)` restores `0`-tolerance exactness.
   - `ModeState`, `modeCoarseProj`, `modeMicroKernel`, `modeSafeState`, `modeActiveState`,
     `modeViable`, `fixed_dim_stochastic_blindness_and_mode_escape`: `0`-TV split +
     `OplaxHistory.FiberViabilitySplit` + uniform `≥ 1 / 2` `rowDefect` lower bound for every
     fixed-`d` macro kernel `L`, escaped to `0` `rowDefect` and `tvDist = 1` upon adding the mode.

Every declaration depends only on Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`, zero `private`, zero `lemma`/`class`/unnamed `instance`,
and zero forbidden market words.
-/

namespace OpenOntology.ContinuousCondensation

open scoped BigOperators
open ObservationalFidelity
open UniversalKernel

/-! ## Section 1: Approximate Stochastic Condensation (`ApproxCondensation`) & `δ = 0` Recovery -/

/-- Approximate stochastic scale condensation of micro kernel `K` onto macro kernel `L`
along projection `f : U → O`, with projected-distribution macro Dobrushin contraction rate
`lamMacro ∈ [0, 1)` and coarse-to-micro lumpability defect bound `δ ≥ 0`.
Note: `hMacroContract` governs macro-distribution contraction on `FinDist O`, NOT intra-fiber
micro mixing (see `approxCondensation_allows_persistent_hidden_micro_identity`). -/
structure ApproxCondensation {U O : Type*} [Fintype U] [Fintype O]
    (f : U → O) (K : FinKernel U U) (L : FinKernel O O) where
  lamMacro : ℝ
  δ : ℝ
  hLamNonneg : 0 ≤ lamMacro
  hLamLtOne : lamMacro < 1
  hDeltaNonneg : 0 ≤ δ
  hMacroContract : ∀ o o', tvDist (L o) (L o') ≤ lamMacro
  hRowDefect : ∀ u, rowDefect f K L u ≤ δ

/-- Deterministic map lifted to a Dirac finite Markov kernel. -/
noncomputable def diracKernel {X Y : Type*} [Fintype Y] [DecidableEq Y]
    (g : X → Y) : FinKernel X Y :=
  fun x => diracDist (g x)

theorem diracKernel_pushforward {U O : Type*} [Fintype U] [DecidableEq U]
    [Fintype O] [DecidableEq O] (f : U → O) (g : U → U) (u : U) :
    pushforward f (diracKernel g u) = diracDist (f (g u)) := by
  refine FinDist.ext fun o => ?_
  dsimp only [pushforward, FiniteProb.pushforward, diracKernel, diracDist, FiniteProb.diracDist]
  rw [Finset.sum_eq_single (g u)]
  · by_cases h : f (g u) = o
    · rw [if_pos h, if_pos rfl, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  · intro v _ hv
    simp [hv]
  · intro hmem
    exact absurd (Finset.mem_univ (g u)) hmem

/-- Exact `L2 → L1` recovery on deterministic kernels: zero `rowDefect` iff exact diagram commutation. -/
theorem approxCondensation_deterministic_iff_commutes {U O : Type*} [Fintype U] [DecidableEq U]
    [Fintype O] [DecidableEq O] (f : U → O) (microStep : U → U) (macroStep : O → O) :
    (∀ u, rowDefect f (diracKernel microStep) (diracKernel macroStep) u = 0) ↔
      (∀ u, f (microStep u) = macroStep (f u)) := by
  rw [rowDefect_eq_zero_iff_pushforward]
  refine forall_congr' fun u => ?_
  rw [diracKernel_pushforward]
  dsimp only [diracKernel]
  constructor
  · intro hEq
    have hw := congrArg (fun p : FinDist O => p.w (f (microStep u))) hEq
    by_contra hNe
    dsimp only [diracDist, FiniteProb.diracDist] at hw
    rw [if_pos rfl, if_neg hNe] at hw
    norm_num at hw
  · intro hComm
    rw [hComm]

/-- **Zero-Defect Exact Condensation Recovery (`approxCondensation_zero_recovers_exact`):**
When `C.δ = 0`, `ApproxCondensation` recovers: (1) zero `rowDefect` everywhere, (2) exact
pushforward commutation `f_*(K u) = L (f u)`, and (3) `FiniteKrylov.FiberLumpable`. -/
theorem approxCondensation_zero_recovers_exact {U O : Type*} [Fintype U] [Fintype O]
    {f : U → O} {K : FinKernel U U} {L : FinKernel O O}
    (C : ApproxCondensation f K L) (hZero : C.δ = 0) :
    (∀ u, rowDefect f K L u = 0) ∧
    (∀ u, pushforward f (K u) = L (f u)) ∧
    FiniteKrylov.FiberLumpable f (fun (_ : Unit) u v => (K u).w v) := by
  have hRowZero : ∀ u, rowDefect f K L u = 0 := fun u =>
    le_antisymm (hZero ▸ C.hRowDefect u) (tvDist_nonneg _ _)
  have hPush : ∀ u, pushforward f (K u) = L (f u) :=
    (rowDefect_eq_zero_iff_pushforward f K L).mp hRowZero
  have hLump : FiniteKrylov.FiberLumpable f (fun (_ : Unit) u v => (K u).w v) :=
    (fiberLumpable_iff_exists_zero_rowDefect f (fun _ : Unit => K)).mpr
      ⟨fun _ => L, fun _ => hRowZero⟩
  exact ⟨hRowZero, hPush, hLump⟩

/-- **Projected Macro Contraction ≠ Intra-Fiber Micro Mixing
(`approxCondensation_allows_persistent_hidden_micro_identity`):**
On `U = Bool`, `O = Unit`, `f := fun _ => ()`, the identity micro kernel `K := diracKernel id`
and trivial macro kernel `L := diracKernel id` satisfy `ApproxCondensation f K L` with
`lamMacro = 0` and `δ = 0`, yet hidden micro states `false` and `true` never mix:
`tvDist (iterKernel K n (diracDist false)) (iterKernel K n (diracDist true)) = 1` for all `n`. -/
theorem approxCondensation_allows_persistent_hidden_micro_identity :
    let f : Bool → Unit := fun _ => ()
    let K : FinKernel Bool Bool := diracKernel id
    let L : FinKernel Unit Unit := diracKernel id
    (∃ C : ApproxCondensation f K L, C.lamMacro = 0 ∧ C.δ = 0) ∧
    (∀ n : ℕ,
      iterKernel K n (diracDist false) = diracDist false ∧
      iterKernel K n (diracDist true) = diracDist true ∧
      tvDist (iterKernel K n (diracDist false)) (iterKernel K n (diracDist true)) = 1) := by
  intro f K L
  have hPushId : ∀ p : FinDist Bool, pushKernel K p = p := by
    intro p
    refine FinDist.ext fun b => ?_
    dsimp only [pushKernel, K, diracKernel, diracDist, FiniteProb.diracDist, id_eq]
    rw [Finset.sum_eq_single b]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ b) h
  have hIterId : ∀ (n : ℕ) (p : FinDist Bool), iterKernel K n p = p := by
    intro n p
    induction n with
    | zero => rfl
    | succ n ih => rw [iterKernel, ih, hPushId]
  let hC : ApproxCondensation f K L :=
    { lamMacro := 0
      δ := 0
      hLamNonneg := le_rfl
      hLamLtOne := by norm_num
      hDeltaNonneg := le_rfl
      hMacroContract := fun o o' => by
        cases o; cases o'; rw [tvDist_self]
      hRowDefect := fun u => by
        unfold rowDefect
        rw [diracKernel_pushforward]
        exact le_of_eq (tvDist_self _) }
  refine ⟨⟨hC, rfl, rfl⟩, fun n => ⟨hIterId n _, hIterId n _, ?_⟩⟩
  rw [hIterId n _, hIterId n _, tvDist_diracDist_eq]
  simp [diracDist, FiniteProb.diracDist]

/-! ## Section 2: Spectral-Gap / Contractive Slow-Manifold Tube Transfer & Sharpness Witnesses -/

/-- Local pure-`L2` TV `Distinguishability (FinDist O)` (avoids upward import of `UniversalKernel.Instances`). -/
noncomputable def condFinDistMetric (O : Type*) [Fintype O] :
    Distinguishability (FinDist O) where
  dist := tvDist
  dist_nonneg := tvDist_nonneg
  dist_self := tvDist_self
  dist_symm := tvDist_symm
  dist_triangle := tvDist_triangle

/-- Coupled micro-macro pseudometric measuring macro-component TV distance on `FinDist U × FinDist O`. -/
noncomputable def coupledCondMetric (U O : Type*) [Fintype U] [Fintype O] :
    Distinguishability (FinDist U × FinDist O) where
  dist s₁ s₂ := tvDist s₁.2 s₂.2
  dist_nonneg s₁ s₂ := tvDist_nonneg s₁.2 s₂.2
  dist_self s := tvDist_self s.2
  dist_symm s₁ s₂ := tvDist_symm s₁.2 s₂.2
  dist_triangle s₁ s₂ s₃ := tvDist_triangle s₁.2 s₂.2 s₃.2

/-- **Coupled Micro-Macro `ContractiveTube` (`approxCondensation_coupled_tube`):**
Using `step (p, lam) := (pushKernel K p, pushKernel L lam)` and `ref (p, lam) := (p, pushforward f p)`,
`metric.dist s (ref s) = tvDist lam (pushforward f p) = tvDist (pushforward f p) lam`, so
`tvDist_pushKernel_dobrushin_step` yields a direct `UniversalKernel.ContractiveTube` with
`α = C.lamMacro`, `ε = C.δ`, certifying eternal tube containment via `ContractiveTube.certifies_kernel`. -/
noncomputable def approxCondensation_coupled_tube {U O : Type*} [Fintype U] [Fintype O]
    {f : U → O} {K : FinKernel U U} {L : FinKernel O O}
    (C : ApproxCondensation f K L) (R : ℝ) (hClosed : C.lamMacro * R + C.δ ≤ R) :
    ContractiveTube (FinDist U × FinDist O) where
  metric := coupledCondMetric U O
  step s := (pushKernel K s.1, pushKernel L s.2)
  ref s := (s.1, pushforward f s.1)
  viable s := tvDist (pushforward f s.1) s.2 ≤ R
  α := C.lamMacro
  ε := C.δ
  radius := R
  hAlphaNonneg := C.hLamNonneg
  hAlphaLtOne := C.hLamLtOne
  hEpsNonneg := C.hDeltaNonneg
  hRadiusClosed := hClosed
  hStepContract s := by
    change tvDist (pushKernel L s.2) (pushforward f (pushKernel K s.1)) ≤
      C.lamMacro * tvDist s.2 (pushforward f s.1) + C.δ
    rw [tvDist_symm (pushKernel L s.2) (pushforward f (pushKernel K s.1)),
      tvDist_symm s.2 (pushforward f s.1)]
    have hstep := tvDist_pushKernel_dobrushin_step f K L C.hLamNonneg C.hMacroContract s.1 s.2
    have hsum : ∑ u : U, s.1.w u * rowDefect f K L u ≤ C.δ :=
      (Finset.sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (C.hRowDefect u) (s.1.nonneg u)).trans_eq
        (by rw [← Finset.sum_mul, s.1.sum_eq_one, one_mul])
    linarith
  hTubeSound s hs := by
    change tvDist s.2 (pushforward f s.1) ≤ R at hs
    rwa [tvDist_symm] at hs

/-- **Macro-Space `ContractiveTube` (`approxCondensation_macro_contractive_tube`):**
Around any reference macro distribution `lamRef` with drift `δRef := tvDist (pushKernel L lamRef) lamRef`,
`C` builds a `UniversalKernel.ContractiveTube (FinDist O)` certifying `Viability.Kernel` on
the condensed macro space `FinDist O`. -/
noncomputable def approxCondensation_macro_contractive_tube {U O : Type*} [Fintype U] [Fintype O]
    {f : U → O} {K : FinKernel U U} {L : FinKernel O O}
    (C : ApproxCondensation f K L) (lamRef : FinDist O)
    (viableMacro : FinDist O → Prop) (R : ℝ)
    (hClosed : C.lamMacro * R + tvDist (pushKernel L lamRef) lamRef ≤ R)
    (hSound : ∀ lam, tvDist lam lamRef ≤ R → viableMacro lam) :
    ContractiveTube (FinDist O) where
  metric := condFinDistMetric O
  step := pushKernel L
  ref _ := lamRef
  viable := viableMacro
  α := C.lamMacro
  ε := tvDist (pushKernel L lamRef) lamRef
  radius := R
  hAlphaNonneg := C.hLamNonneg
  hAlphaLtOne := C.hLamLtOne
  hEpsNonneg := tvDist_nonneg _ _
  hRadiusClosed := hClosed
  hStepContract lam := by
    change tvDist (pushKernel L lam) lamRef ≤
      C.lamMacro * tvDist lam lamRef + tvDist (pushKernel L lamRef) lamRef
    have htri := tvDist_triangle (pushKernel L lam) (pushKernel L lamRef) lamRef
    have hdob := tvDist_pushKernel_dobrushin L C.hMacroContract lam lamRef
    linarith
  hTubeSound := hSound

/-- **MetricLaxSim Viability Kernel Transfer (`approxCondensation_transfers_viability_kernel`):**
Wraps `ObservationalFidelity.kernelMetricLaxSim` + `kernel_contraction_tube_via_metricLaxSim`
(cf. `GenerativeViability.viable_kernel_via_slack_refinement`): any macro certificate `cert` on `L`
lifts to `Becoming.Viability.Kernel` on micro `K` whenever the leakage slack bound
`C.δ ≤ (1 - C.lamMacro) * Δ` holds. -/
theorem approxCondensation_transfers_viability_kernel {U O : Type*} [Fintype U] [Fintype O]
    {f : U → O} {K : FinKernel U U} {L : FinKernel O O}
    (C : ApproxCondensation f K L)
    {guardQ invQ : FinDist O → Prop}
    {guardS : FinDist U → Prop}
    (cert : Becoming.Viability.Certificate
      (Becoming.Assurance.ofMap (fun lam (_ : Unit) => pushKernel L lam))
      guardQ invQ)
    (Δ d₀ : ℝ) (hd0 : 0 ≤ d₀) (hd0Le : d₀ ≤ Δ) (hSlack : C.δ ≤ (1 - C.lamMacro) * Δ)
    (hguard : ∀ lam p, guardQ lam → tvDist (pushforward f p) lam ≤ Δ → guardS p)
    {p₀ : FinDist U} (lam₀ : FinDist O)
    (dist0 : tvDist (pushforward f p₀) lam₀ ≤ d₀)
    (init : invQ lam₀) :
    Becoming.Viability.Kernel (detProcess (pushKernel K)) guardS p₀ :=
  GenerativeViability.viable_kernel_via_slack_refinement
    f K L C.hLamNonneg C.hLamLtOne C.hDeltaNonneg C.hMacroContract C.hRowDefect
    cert Δ d₀ hd0 hd0Le hSlack hguard lam₀ dist0 init

/-- Continuous spectral-gap fast-slow system on `Macro × Fast` with slow manifold `manifold : Macro → Fast`,
fast-mode contraction `lamFast < 1`, residual `δFast ≥ 0`, slow-macro contraction `lamSlow < 1`,
residual `δSlow ≥ 0`, and Lipschitz coupling `lipCouple ≥ 0`. -/
structure FastSlowManifold (Macro Fast : Type*) where
  dMacro : Distinguishability Macro
  dFast : Distinguishability Fast
  slowStep : Macro → Fast → Macro
  fastStep : Macro → Fast → Fast
  condMacroStep : Macro → Macro
  manifold : Macro → Fast
  macroRef : Macro → Macro
  lamFast : ℝ
  δFast : ℝ
  lamSlow : ℝ
  δSlow : ℝ
  lipCouple : ℝ
  lipRef : ℝ
  hLamFastNonneg : 0 ≤ lamFast
  hLamFastLtOne : lamFast < 1
  hDeltaFastNonneg : 0 ≤ δFast
  hLamSlowNonneg : 0 ≤ lamSlow
  hLamSlowLtOne : lamSlow < 1
  hDeltaSlowNonneg : 0 ≤ δSlow
  hLipCoupleNonneg : 0 ≤ lipCouple
  hLipRefNonneg : 0 ≤ lipRef
  hFastContract : ∀ x y,
    dFast.dist (fastStep x y) (manifold (slowStep x y)) ≤
      lamFast * dFast.dist y (manifold x) + δFast
  hSlowCouple : ∀ x y,
    dMacro.dist (slowStep x y) (condMacroStep x) ≤ lipCouple * dFast.dist y (manifold x)
  hCondContract : ∀ x,
    dMacro.dist (condMacroStep x) (macroRef (condMacroStep x)) ≤
      lamSlow * dMacro.dist x (macroRef x) + δSlow
  hRefLip : ∀ x₁ x₂,
    dMacro.dist (macroRef x₁) (macroRef x₂) ≤ lipRef * dMacro.dist x₁ x₂

/-- Subtype of micro states inside the closed fast-mode tube `dFast(y, manifold x) ≤ RFast`. -/
abbrev FastSlowManifold.FastTubeState {Macro Fast : Type*}
    (M : FastSlowManifold Macro Fast) (RFast : ℝ) : Type _ :=
  { s : Macro × Fast // M.dFast.dist s.2 (M.manifold s.1) ≤ RFast }

/-- Emergent `ContractiveTube` on the condensed macro space `Macro`. -/
def FastSlowManifold.condMacroTube {Macro Fast : Type*} (M : FastSlowManifold Macro Fast)
    (viableMacro : Macro → Prop) (RSlow : ℝ)
    (hClosed : M.lamSlow * RSlow + M.δSlow ≤ RSlow)
    (hSound : ∀ x, M.dMacro.dist x (M.macroRef x) ≤ RSlow → viableMacro x) :
    ContractiveTube Macro where
  metric := M.dMacro
  step := M.condMacroStep
  ref := M.macroRef
  viable := viableMacro
  α := M.lamSlow
  ε := M.δSlow
  radius := RSlow
  hAlphaNonneg := M.hLamSlowNonneg
  hAlphaLtOne := M.hLamSlowLtOne
  hEpsNonneg := M.hDeltaSlowNonneg
  hRadiusClosed := hClosed
  hStepContract := M.hCondContract
  hTubeSound := hSound

/-- Coupled fast-slow macro `ContractiveTube` on `FastTubeState M RFast` with effective perturbation
`εEff := M.δSlow + (1 + M.lipRef) * M.lipCouple * RFast`. -/
def FastSlowManifold.coupledMacroTube {Macro Fast : Type*} (M : FastSlowManifold Macro Fast)
    (viableMacro : Macro → Prop) (RFast RSlow : ℝ)
    (hRFastNonneg : 0 ≤ RFast)
    (hFastClosed : M.lamFast * RFast + M.δFast ≤ RFast)
    (hSlowClosed : M.lamSlow * RSlow + (M.δSlow + (1 + M.lipRef) * M.lipCouple * RFast) ≤ RSlow)
    (hSound : ∀ x, M.dMacro.dist x (M.macroRef x) ≤ RSlow → viableMacro x) :
    ContractiveTube (M.FastTubeState RFast) where
  metric :=
    { dist := fun s₁ s₂ => M.dMacro.dist s₁.1.1 s₂.1.1
      dist_nonneg := fun s₁ s₂ => M.dMacro.dist_nonneg s₁.1.1 s₂.1.1
      dist_self := fun s => M.dMacro.dist_self s.1.1
      dist_symm := fun s₁ s₂ => M.dMacro.dist_symm s₁.1.1 s₂.1.1
      dist_triangle := fun s₁ s₂ s₃ => M.dMacro.dist_triangle s₁.1.1 s₂.1.1 s₃.1.1 }
  step s :=
    ⟨(M.slowStep s.1.1 s.1.2, M.fastStep s.1.1 s.1.2), by
      have h1 := M.hFastContract s.1.1 s.1.2
      have h2 := mul_le_mul_of_nonneg_left s.2 M.hLamFastNonneg
      linarith⟩
  ref s :=
    ⟨(M.macroRef s.1.1, M.manifold (M.macroRef s.1.1)), by
      rw [M.dFast.dist_self]
      exact hRFastNonneg⟩
  viable s := viableMacro s.1.1
  α := M.lamSlow
  ε := M.δSlow + (1 + M.lipRef) * M.lipCouple * RFast
  radius := RSlow
  hAlphaNonneg := M.hLamSlowNonneg
  hAlphaLtOne := M.hLamSlowLtOne
  hEpsNonneg :=
    add_nonneg M.hDeltaSlowNonneg
      (mul_nonneg (mul_nonneg (by linarith [M.hLipRefNonneg]) M.hLipCoupleNonneg) hRFastNonneg)
  hRadiusClosed := hSlowClosed
  hStepContract s := by
    let x := s.1.1
    let y := s.1.2
    let x' := M.slowStep x y
    let xc := M.condMacroStep x
    change M.dMacro.dist x' (M.macroRef x') ≤
      M.lamSlow * M.dMacro.dist x (M.macroRef x) +
        (M.δSlow + (1 + M.lipRef) * M.lipCouple * RFast)
    have ht1 : M.dMacro.dist x' (M.macroRef x') ≤
        M.dMacro.dist x' xc + M.dMacro.dist xc (M.macroRef x') :=
      M.dMacro.dist_triangle x' xc (M.macroRef x')
    have ht2 : M.dMacro.dist xc (M.macroRef x') ≤
        M.dMacro.dist xc (M.macroRef xc) + M.dMacro.dist (M.macroRef xc) (M.macroRef x') :=
      M.dMacro.dist_triangle xc (M.macroRef xc) (M.macroRef x')
    have hCoup : M.dMacro.dist x' xc ≤ M.lipCouple * RFast :=
      (M.hSlowCouple x y).trans (mul_le_mul_of_nonneg_left s.2 M.hLipCoupleNonneg)
    have hRef : M.dMacro.dist (M.macroRef xc) (M.macroRef x') ≤ M.lipRef * (M.lipCouple * RFast) := by
      have h1 := M.hRefLip xc x'
      rw [M.dMacro.dist_symm xc x'] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hCoup M.hLipRefNonneg)
    have hCond := M.hCondContract x
    nlinarith [ht1, ht2, hCoup, hRef, hCond]
  hTubeSound s hs := hSound s.1.1 hs

/-- **Spectral-Gap Slow-Manifold Tube Transfer (`fastSlow_induces_macro_contractive_tube`):**
Certifies eternal `Becoming.Viability.Kernel` BOTH on the condensed macro process `condMacroStep`
AND on the full coupled fast-slow process restricted to `FastTubeState M RFast`. -/
theorem fastSlow_induces_macro_contractive_tube {Macro Fast : Type*}
    (M : FastSlowManifold Macro Fast) (viableMacro : Macro → Prop)
    (RFast RSlow : ℝ) (hRFastNonneg : 0 ≤ RFast)
    (hFastClosed : M.lamFast * RFast + M.δFast ≤ RFast)
    (hSlowClosed : M.lamSlow * RSlow + (M.δSlow + (1 + M.lipRef) * M.lipCouple * RFast) ≤ RSlow)
    (hSound : ∀ x, M.dMacro.dist x (M.macroRef x) ≤ RSlow → viableMacro x) :
    (∀ x₀ : Macro, M.dMacro.dist x₀ (M.macroRef x₀) ≤ RSlow →
      Becoming.Viability.Kernel (detProcess M.condMacroStep) viableMacro x₀) ∧
    (∀ s₀ : M.FastTubeState RFast, M.dMacro.dist s₀.1.1 (M.macroRef s₀.1.1) ≤ RSlow →
      Becoming.Viability.Kernel
        (detProcess (M.coupledMacroTube viableMacro RFast RSlow
          hRFastNonneg hFastClosed hSlowClosed hSound).step)
        (fun s => viableMacro s.1.1) s₀) := by
  have hCondClosed : M.lamSlow * RSlow + M.δSlow ≤ RSlow := by
    have hExtra : 0 ≤ (1 + M.lipRef) * M.lipCouple * RFast :=
      mul_nonneg (mul_nonneg (by linarith [M.hLipRefNonneg]) M.hLipCoupleNonneg) hRFastNonneg
    linarith
  refine ⟨fun x₀ hx₀ => (M.condMacroTube viableMacro RSlow hCondClosed hSound).certifies_kernel hx₀,
          fun s₀ hs₀ => (M.coupledMacroTube viableMacro RFast RSlow
            hRFastNonneg hFastClosed hSlowClosed hSound).certifies_kernel hs₀⟩

/-- Real absolute-value metric packaged as a `Distinguishability ℝ`. -/
noncomputable def realAbsDistinguishability : Distinguishability ℝ where
  dist x y := |x - y|
  dist_nonneg _ _ := abs_nonneg _
  dist_self x := by simp
  dist_symm x y := abs_sub_comm x y
  dist_triangle x y z := abs_sub_le x y z

/-- Non-vacuous concrete 2D spectral-gap witness (`Macro = ℝ, Fast = ℝ`):
`slowStep x y = (1/2)x + (1/4)y`, `fastStep x y = (1/4)y + 1/8`, `manifold _ = 0`, `macroRef _ = 0`,
with `RFast = 1/6`, `RSlow = 1/12`. -/
noncomputable def linearFastSlowWitness : FastSlowManifold ℝ ℝ where
  dMacro := realAbsDistinguishability
  dFast := realAbsDistinguishability
  slowStep x y := (1 / 2 : ℝ) * x + (1 / 4 : ℝ) * y
  fastStep _ y := (1 / 4 : ℝ) * y + (1 / 8 : ℝ)
  condMacroStep x := (1 / 2 : ℝ) * x
  manifold _ := 0
  macroRef _ := 0
  lamFast := 1 / 4
  δFast := 1 / 8
  lamSlow := 1 / 2
  δSlow := 0
  lipCouple := 1 / 4
  lipRef := 0
  hLamFastNonneg := by norm_num
  hLamFastLtOne := by norm_num
  hDeltaFastNonneg := by norm_num
  hLamSlowNonneg := by norm_num
  hLamSlowLtOne := by norm_num
  hDeltaSlowNonneg := by norm_num
  hLipCoupleNonneg := by norm_num
  hLipRefNonneg := by norm_num
  hFastContract _ y := by
    change |(1 / 4 : ℝ) * y + (1 / 8 : ℝ) - 0| ≤ (1 / 4 : ℝ) * |y - 0| + (1 / 8 : ℝ)
    rw [sub_zero, sub_zero]
    calc |(1 / 4 : ℝ) * y + (1 / 8 : ℝ)|
        ≤ |(1 / 4 : ℝ) * y| + |(1 / 8 : ℝ)| := abs_add_le _ _
      _ = (1 / 4 : ℝ) * |y| + (1 / 8 : ℝ) := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  hSlowCouple x y := by
    change |(1 / 2 : ℝ) * x + (1 / 4 : ℝ) * y - (1 / 2 : ℝ) * x| ≤ (1 / 4 : ℝ) * |y - 0|
    rw [sub_zero, show (1 / 2 : ℝ) * x + (1 / 4 : ℝ) * y - (1 / 2 : ℝ) * x = (1 / 4 : ℝ) * y by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  hCondContract x := by
    change |(1 / 2 : ℝ) * x - 0| ≤ (1 / 2 : ℝ) * |x - 0| + 0
    rw [sub_zero, sub_zero, add_zero, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  hRefLip _ _ := by
    change |(0 : ℝ) - 0| ≤ 0 * |_ - _|
    simp

theorem linearFastSlow_certifies_viability :
    (∀ x₀ : ℝ, |x₀| ≤ 1 / 12 →
      Becoming.Viability.Kernel (detProcess linearFastSlowWitness.condMacroStep)
        (fun x => |x| ≤ 1 / 12) x₀) ∧
    (∀ s₀ : linearFastSlowWitness.FastTubeState (1 / 6), |s₀.1.1| ≤ 1 / 12 →
      Becoming.Viability.Kernel
        (detProcess (linearFastSlowWitness.coupledMacroTube
          (fun x => |x| ≤ 1 / 12) (1 / 6) (1 / 12) (by norm_num)
          (by change (1 / 4 : ℝ) * (1 / 6) + 1 / 8 ≤ 1 / 6; norm_num)
          (by change (1 / 2 : ℝ) * (1 / 12) + (0 + (1 + 0) * (1 / 4) * (1 / 6)) ≤ 1 / 12; norm_num)
          (fun x hx => by simpa [linearFastSlowWitness, realAbsDistinguishability] using hx)).step)
        (fun s => |s.1.1| ≤ 1 / 12) s₀) := by
  have hMain := fastSlow_induces_macro_contractive_tube linearFastSlowWitness
    (fun x => |x| ≤ 1 / 12) (1 / 6) (1 / 12) (by norm_num)
    (by change (1 / 4 : ℝ) * (1 / 6) + 1 / 8 ≤ 1 / 6; norm_num)
    (by change (1 / 2 : ℝ) * (1 / 12) + (0 + (1 + 0) * (1 / 4) * (1 / 6)) ≤ 1 / 12; norm_num)
    (fun x hx => by simpa [linearFastSlowWitness, realAbsDistinguishability] using hx)
  refine ⟨fun x₀ hx₀ => hMain.1 x₀ (by simpa [linearFastSlowWitness, realAbsDistinguishability] using hx₀),
          fun s₀ hs₀ => hMain.2 s₀ (by simpa [linearFastSlowWitness, realAbsDistinguishability] using hs₀)⟩

/-- Coupled `n`-step fast-slow orbit `(x_n, y_n)` for any `FastSlowManifold`. -/
def FastSlowManifold.coupledOrbit {Macro Fast : Type*}
    (M : FastSlowManifold Macro Fast) (x₀ : Macro) (y₀ : Fast) : ℕ → Macro × Fast
  | 0 => (x₀, y₀)
  | n + 1 =>
    let s := M.coupledOrbit x₀ y₀ n
    (M.slowStep s.1 s.2, M.fastStep s.1 s.2)

/-- **Exact Zero-Residual Slow-Manifold Convergence (`fastSlow_exact_decay_to_manifold`):**
When `M.δFast = 0`, the fast-mode distance to the slow manifold contracts geometrically at rate
`M.lamFast ^ n` along every coupled orbit and decays below every positive threshold `ε > 0`. -/
theorem fastSlow_exact_decay_to_manifold {Macro Fast : Type*}
    (M : FastSlowManifold Macro Fast) (hZero : M.δFast = 0) (x₀ : Macro) (y₀ : Fast) :
    (∀ n : ℕ,
      M.dFast.dist (M.coupledOrbit x₀ y₀ n).2 (M.manifold (M.coupledOrbit x₀ y₀ n).1) ≤
        M.lamFast ^ n * M.dFast.dist y₀ (M.manifold x₀)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      M.dFast.dist (M.coupledOrbit x₀ y₀ n).2 (M.manifold (M.coupledOrbit x₀ y₀ n).1) < ε) := by
  have hGeom : ∀ n : ℕ,
      M.dFast.dist (M.coupledOrbit x₀ y₀ n).2 (M.manifold (M.coupledOrbit x₀ y₀ n).1) ≤
        M.lamFast ^ n * M.dFast.dist y₀ (M.manifold x₀) := by
    intro n
    induction n with
    | zero => simp [FastSlowManifold.coupledOrbit]
    | succ n ih =>
      dsimp only [FastSlowManifold.coupledOrbit]
      have hStep := M.hFastContract (M.coupledOrbit x₀ y₀ n).1 (M.coupledOrbit x₀ y₀ n).2
      rw [hZero, add_zero] at hStep
      have hMul := mul_le_mul_of_nonneg_left ih M.hLamFastNonneg
      rw [pow_succ']
      linarith
  refine ⟨hGeom, fun ε hε => ?_⟩
  let d₀ := M.dFast.dist y₀ (M.manifold x₀)
  have hd₀ : 0 ≤ d₀ := M.dFast.dist_nonneg y₀ (M.manifold x₀)
  by_cases hLam0 : M.lamFast = 0
  · refine ⟨1, fun n hn => ?_⟩
    have hPow0 : M.lamFast ^ n = 0 := by
      rw [hLam0, zero_pow (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))]
    have hLe := hGeom n
    rw [hPow0, zero_mul] at hLe
    linarith
  · have hLamPos : 0 < M.lamFast := lt_of_le_of_ne M.hLamFastNonneg (Ne.symm hLam0)
    let r : ℝ := 1 / M.lamFast - 1
    have hrPos : 0 < r := by
      dsimp only [r]
      have hGt : (1 : ℝ) < 1 / M.lamFast := (one_lt_div hLamPos).mpr M.hLamFastLtOne
      linarith
    have hOnePlus : (1 + r) * M.lamFast = 1 := by
      dsimp only [r]
      field_simp [hLamPos.ne']
      ring
    have hBern : ∀ m : ℕ, 1 + (m : ℝ) * r ≤ (1 + r) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ]
        push_cast
        have hNonneg : 0 ≤ (m : ℝ) * r * r :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hrPos.le) hrPos.le
        nlinarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((d₀ / ε) / r)
    refine ⟨N, fun n hn => ?_⟩
    have hNReal : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hDenPos : 0 < 1 + (n : ℝ) * r := by
      have hNr : 0 ≤ (n : ℝ) * r := mul_nonneg (Nat.cast_nonneg n) hrPos.le
      linarith
    have hProdLe : (1 + (n : ℝ) * r) * M.lamFast ^ n ≤ 1 := by
      have hPowNonneg : 0 ≤ M.lamFast ^ n := pow_nonneg M.hLamFastNonneg n
      calc (1 + (n : ℝ) * r) * M.lamFast ^ n
          ≤ (1 + r) ^ n * M.lamFast ^ n := mul_le_mul_of_nonneg_right (hBern n) hPowNonneg
        _ = ((1 + r) * M.lamFast) ^ n := (mul_pow (1 + r) M.lamFast n).symm
        _ = 1 := by rw [hOnePlus, one_pow]
    have hLamBound : M.lamFast ^ n ≤ 1 / (1 + (n : ℝ) * r) := by
      rw [le_div_iff₀ hDenPos]
      linarith
    have hStrictDen : d₀ / ε < 1 + (n : ℝ) * r := by
      have h1 : d₀ / ε < (N : ℝ) * r := (div_lt_iff₀ hrPos).mp hN
      have h2 : (N : ℝ) * r ≤ (n : ℝ) * r := mul_le_mul_of_nonneg_right hNReal hrPos.le
      linarith
    have hScaled : M.lamFast ^ n * d₀ < ε := by
      have h1 : M.lamFast ^ n * d₀ ≤ d₀ / (1 + (n : ℝ) * r) := by
        calc M.lamFast ^ n * d₀
            ≤ (1 / (1 + (n : ℝ) * r)) * d₀ := mul_le_mul_of_nonneg_right hLamBound hd₀
          _ = d₀ / (1 + (n : ℝ) * r) := by ring
      have h2 : d₀ / (1 + (n : ℝ) * r) < ε := by
        rw [div_lt_iff₀ hDenPos]
        have h3 : d₀ < (1 + (n : ℝ) * r) * ε := (div_lt_iff₀ hε).mp hStrictDen
        linarith
      linarith
    exact lt_of_le_of_lt (hGeom n) hScaled

/-- Zero-residual exact 2D fast-slow witness (`fastStep x y = (1/4) y`, `δFast = 0`, `manifold _ = 0`),
demonstrating genuine asymptotic decay to the slow manifold `y = 0`. -/
noncomputable def exactLinearFastSlowWitness : FastSlowManifold ℝ ℝ where
  dMacro := realAbsDistinguishability
  dFast := realAbsDistinguishability
  slowStep x y := (1 / 2 : ℝ) * x + (1 / 4 : ℝ) * y
  fastStep _ y := (1 / 4 : ℝ) * y
  condMacroStep x := (1 / 2 : ℝ) * x
  manifold _ := 0
  macroRef _ := 0
  lamFast := 1 / 4
  δFast := 0
  lamSlow := 1 / 2
  δSlow := 0
  lipCouple := 1 / 4
  lipRef := 0
  hLamFastNonneg := by norm_num
  hLamFastLtOne := by norm_num
  hDeltaFastNonneg := le_rfl
  hLamSlowNonneg := by norm_num
  hLamSlowLtOne := by norm_num
  hDeltaSlowNonneg := le_rfl
  hLipCoupleNonneg := by norm_num
  hLipRefNonneg := le_rfl
  hFastContract _ y := by
    change |(1 / 4 : ℝ) * y - 0| ≤ (1 / 4 : ℝ) * |y - 0| + 0
    rw [sub_zero, sub_zero, add_zero, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  hSlowCouple x y := by
    change |(1 / 2 : ℝ) * x + (1 / 4 : ℝ) * y - (1 / 2 : ℝ) * x| ≤ (1 / 4 : ℝ) * |y - 0|
    rw [sub_zero, show (1 / 2 : ℝ) * x + (1 / 4 : ℝ) * y - (1 / 2 : ℝ) * x = (1 / 4 : ℝ) * y by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  hCondContract x := by
    change |(1 / 2 : ℝ) * x - 0| ≤ (1 / 2 : ℝ) * |x - 0| + 0
    rw [sub_zero, sub_zero, add_zero, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  hRefLip _ _ := by
    change |(0 : ℝ) - 0| ≤ 0 * |_ - _|
    simp

/-- Concrete instantiation of `fastSlow_exact_decay_to_manifold` + `fastSlow_induces_macro_contractive_tube`
on `exactLinearFastSlowWitness` (`δFast = 0`, `RFast = 1`, `RSlow = 1/2`). -/
theorem exactLinearFastSlow_decays_and_certifies :
    exactLinearFastSlowWitness.δFast = 0 ∧
    (∀ (x₀ y₀ : ℝ) (n : ℕ),
      |(exactLinearFastSlowWitness.coupledOrbit x₀ y₀ n).2| ≤ (1 / 4 : ℝ) ^ n * |y₀|) ∧
    (∀ (x₀ y₀ ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(exactLinearFastSlowWitness.coupledOrbit x₀ y₀ n).2| < ε) ∧
    (∀ s₀ : exactLinearFastSlowWitness.FastTubeState 1, |s₀.1.1| ≤ 1 / 2 →
      Becoming.Viability.Kernel
        (detProcess (exactLinearFastSlowWitness.coupledMacroTube
          (fun x => |x| ≤ 1 / 2) 1 (1 / 2) (by norm_num)
          (by change (1 / 4 : ℝ) * 1 + 0 ≤ 1; norm_num)
          (by change (1 / 2 : ℝ) * (1 / 2) + (0 + (1 + 0) * (1 / 4) * 1) ≤ 1 / 2; norm_num)
          (fun x hx => by simpa [exactLinearFastSlowWitness, realAbsDistinguishability] using hx)).step)
        (fun s => |s.1.1| ≤ 1 / 2) s₀) := by
  have hTube := (fastSlow_induces_macro_contractive_tube exactLinearFastSlowWitness
    (fun x => |x| ≤ 1 / 2) 1 (1 / 2) (by norm_num)
    (by change (1 / 4 : ℝ) * 1 + 0 ≤ 1; norm_num)
    (by change (1 / 2 : ℝ) * (1 / 2) + (0 + (1 + 0) * (1 / 4) * 1) ≤ 1 / 2; norm_num)
    (fun x hx => by simpa [exactLinearFastSlowWitness, realAbsDistinguishability] using hx)).2
  refine ⟨rfl, ?_, ?_, fun s₀ hs₀ =>
    hTube s₀ (by simpa [exactLinearFastSlowWitness, realAbsDistinguishability] using hs₀)⟩
  · intro x₀ y₀ n
    have h := (fastSlow_exact_decay_to_manifold exactLinearFastSlowWitness rfl x₀ y₀).1 n
    simpa [exactLinearFastSlowWitness, realAbsDistinguishability] using h
  · intro x₀ y₀ ε hε
    obtain ⟨N, hN⟩ := (fastSlow_exact_decay_to_manifold exactLinearFastSlowWitness rfl x₀ y₀).2 ε hε
    exact ⟨N, fun n hn => by simpa [exactLinearFastSlowWitness, realAbsDistinguishability] using hN n hn⟩

/-- Non-contractive (`lamFast = 1`) coupled fast-slow step preserving the fast coordinate `y` verbatim. -/
noncomputable def noncontractiveFastStep (s : ℝ × ℝ) : ℝ × ℝ :=
  ((1 / 2 : ℝ) * s.1 + (1 / 4 : ℝ) * s.2, s.2)

/-- **Sharpness Witness 1 (`noncontractive_fast_mode_never_decays_witness`, backing `lamFast < 1`):**
At `lamFast = 1`, `noncontractiveFastStep` satisfies `|y' - 0| = 1 * |y - 0|`, yet starting at `(0, 1)`
the fast distance stays `= 1` forever (`¬ ∃ N, |y_N - 0| < 1`), while the slow coordinate drifts
away from `0` to `(1 / 2) * (1 - (1 / 2)^n)`. -/
theorem noncontractive_fast_mode_never_decays_witness :
    (∀ x y : ℝ, |(noncontractiveFastStep (x, y)).2 - 0| = 1 * |y - 0|) ∧
    (∀ n : ℕ,
      (Nat.iterate noncontractiveFastStep n (0, 1)).2 = 1 ∧
      |(Nat.iterate noncontractiveFastStep n (0, 1)).2 - 0| = 1 ∧
      (Nat.iterate noncontractiveFastStep n (0, 1)).1 = (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ n)) ∧
    ¬ (∃ N : ℕ, |(Nat.iterate noncontractiveFastStep N (0, 1)).2 - 0| < 1) := by
  have hIter : ∀ n : ℕ,
      Nat.iterate noncontractiveFastStep n (0, 1) =
        ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ n), 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, noncontractiveFastStep]
      congr 1
      ring
  refine ⟨fun x y => by simp [noncontractiveFastStep], fun n => ?_, ?_⟩
  · rw [hIter n]
    exact ⟨rfl, by norm_num, rfl⟩
  · rintro ⟨N, hLt⟩
    rw [hIter N] at hLt
    norm_num at hLt

/-- 1D scalar contractive step `x ↦ (1 / 2) x + 1` with `α = 1 / 2`, `δ = 1`, exceeding the
slack bound `(1 - α) * Δ = 1 / 2` for target tube radius `Δ = 1`. -/
noncomputable def leakageExcessStep (x : ℝ) : ℝ := (1 / 2 : ℝ) * x + 1

/-- **Sharpness Witness 2 (`leakage_excess_escapes_tube_witness`, backing `δ ≤ (1 - α) * Δ`):**
1. *(Scalar tube escape):* With `α = 1 / 2`, `δ = 1`, `Δ = 1`, the slack bound fails
   (`(1 - 1 / 2) * 1 < 1`), and starting at `x₀ = 0` inside the tube (`|0| ≤ 1`), step `n = 2`
   hits `3 / 2 > 1`, refuting `Becoming.Viability.Kernel (detProcess leakageExcessStep) (fun x => |x| ≤ 1) 0`.
2. *(Stochastic `ApproxCondensation` escape):* With `lamMacro = 1 / 2`, `δ = 1 / 2`, `Δ = 1 / 4`,
   the slack bound fails (`(1 - 1 / 2) * (1 / 4) < 1 / 2`), and `sharpBoolKernel (1 / 2) (1 / 2)`
   escapes the `Δ`-tube at `n = 1` (`tvDist = 1 / 2 > 1 / 4`). -/
theorem leakage_excess_escapes_tube_witness :
    ((1 - (1 / 2 : ℝ)) * 1 < 1 ∧
     (∀ x : ℝ, |leakageExcessStep x - 0| ≤ (1 / 2 : ℝ) * |x - 0| + 1) ∧
     (∀ n : ℕ, Nat.iterate leakageExcessStep n 0 = 2 * (1 - (1 / 2 : ℝ) ^ n)) ∧
     Nat.iterate leakageExcessStep 2 0 = 3 / 2 ∧
     (1 : ℝ) < |Nat.iterate leakageExcessStep 2 0| ∧
     ¬ Becoming.Viability.Kernel (detProcess leakageExcessStep) (fun x => |x| ≤ 1) 0) ∧
    (let f : Unit → Bool := fun _ => false
     let K : FinKernel Unit Unit := fun _ => diracDist ()
     let L : FinKernel Bool Bool := sharpBoolKernel (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
     ∃ C : ApproxCondensation f K L,
       C.lamMacro = 1 / 2 ∧ C.δ = 1 / 2 ∧
       (1 - C.lamMacro) * (1 / 4 : ℝ) < C.δ ∧
       tvDist (pushforward f (iterKernel K 0 (diracDist ()))) (iterKernel L 0 (diracDist false)) = 0 ∧
       (1 / 4 : ℝ) <
         tvDist (pushforward f (iterKernel K 1 (diracDist ()))) (iterKernel L 1 (diracDist false))) := by
  have hIter : ∀ n : ℕ, Nat.iterate leakageExcessStep n 0 = 2 * (1 - (1 / 2 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, leakageExcessStep]
      ring
  have hStep2 : Nat.iterate leakageExcessStep 2 0 = 3 / 2 := by
    rw [hIter 2]; norm_num
  have hReach2 : Becoming.Reach (detProcess leakageExcessStep) 0 (3 / 2) := by
    have h1 : Becoming.Reach (detProcess leakageExcessStep) 0 1 :=
      Becoming.Reach.of_step (a := ()) (by change (1 : ℝ) = (1 / 2 : ℝ) * 0 + 1; norm_num)
    have h2 : Becoming.Reach (detProcess leakageExcessStep) 1 (3 / 2) :=
      Becoming.Reach.of_step (a := ()) (by change (3 / 2 : ℝ) = (1 / 2 : ℝ) * 1 + 1; norm_num)
    exact Becoming.Reach.trans h1 h2
  have hNotKernel : ¬ Becoming.Viability.Kernel (detProcess leakageExcessStep) (fun x => |x| ≤ 1) 0 := by
    intro hK
    have hLe := hK (3 / 2) hReach2
    norm_num at hLe
  have hSharp := sharp_oplax_dobrushin_attainment (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨by norm_num, fun x => ?_, hIter, hStep2, by rw [hStep2]; norm_num, hNotKernel⟩, ?_⟩
  · rw [sub_zero, sub_zero, leakageExcessStep]
    calc |(1 / 2 : ℝ) * x + 1|
        ≤ |(1 / 2 : ℝ) * x| + |1| := abs_add_le _ _
      _ = (1 / 2 : ℝ) * |x| + 1 := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_one]
  · let f : Unit → Bool := fun _ => false
    let K : FinKernel Unit Unit := fun _ => diracDist ()
    let L : FinKernel Bool Bool := sharpBoolKernel (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨{ lamMacro := 1 / 2
              δ := 1 / 2
              hLamNonneg := by norm_num
              hLamLtOne := by norm_num
              hDeltaNonneg := by norm_num
              hMacroContract := hSharp.1
              hRowDefect := fun u => by cases u; exact le_of_eq hSharp.2.2.1 },
      rfl, rfl, by norm_num, ?_, ?_⟩
    · have h0 := hSharp.2.2.2.2 0
      simpa using h0
    · have h1 := hSharp.2.2.2.2 1
      have hVal : tvDist (pushforward f (iterKernel K 1 (diracDist ()))) (iterKernel L 1 (diracDist false)) = 1 / 2 := by
        simpa using (h1.trans (by norm_num : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ 1) / (1 - 1 / 2) = 1 / 2))
      linarith

/-! ## Section 3: Quantitative Headroom-Gated Dimension Growth & Fixed-Dimension Blindness Wall -/

/-- Deterministic real reserve update `r ↦ r + renew - totalDraw`. -/
def reserveStep (renew totalDraw r : ℝ) : ℝ := r + renew - totalDraw

/-- `n`-step reserve orbit under constant `renew` and `totalDraw`. -/
def reserveOrbit (renew totalDraw r₀ : ℝ) : ℕ → ℝ
  | 0 => r₀
  | n + 1 => reserveStep renew totalDraw (reserveOrbit renew totalDraw r₀ n)

theorem reserveOrbit_eq (renew totalDraw r₀ : ℝ) :
    ∀ n : ℕ, reserveOrbit renew totalDraw r₀ n = r₀ + (n : ℝ) * (renew - totalDraw)
  | 0 => by simp [reserveOrbit]
  | n + 1 => by
    rw [reserveOrbit, reserveOrbit_eq renew totalDraw r₀ n, reserveStep]
    push_cast
    ring

theorem reserveOrbit_reach (renew totalDraw r₀ : ℝ) :
    ∀ n : ℕ, Becoming.Reach (detProcess (reserveStep renew totalDraw)) r₀
      (reserveOrbit renew totalDraw r₀ n)
  | 0 => Becoming.Reach.refl _ r₀
  | n + 1 =>
    Becoming.Reach.trans
      (reserveOrbit_reach renew totalDraw r₀ n)
      (Becoming.Reach.of_step (a := ()) rfl)

/-- **Quantitative Headroom-Gated Dimension Growth (`headroom_gated_dimension_growth_iff`):**
Exact real-valued biconditionals governing when expanding a continuous ontology by `Δd : ℕ`
features (per-dimension overhead `cDim`, `ΔifaceDraw := (Δd : ℝ) * cDim`, one-shot acquisition
draw `acqDraw`) lowers steady-state burden strictly, clears the transition reserve cone, and
achieves post-expansion renewal sustainability. -/
theorem headroom_gated_dimension_growth_iff
    (res floor renew burden₀ burden₁ ifaceDraw₀ cDim acqDraw : ℝ) (Δd : ℕ) :
    let ΔifaceDraw : ℝ := (Δd : ℝ) * cDim
    (burden₁ + (ifaceDraw₀ + ΔifaceDraw) < burden₀ + ifaceDraw₀ ↔
      ΔifaceDraw < burden₀ - burden₁) ∧
    (floor ≤ res + renew - (acqDraw + burden₁ + (ifaceDraw₀ + ΔifaceDraw)) ↔
      acqDraw + ΔifaceDraw ≤ (res + renew - floor) - (burden₁ + ifaceDraw₀)) ∧
    (burden₁ + (ifaceDraw₀ + ΔifaceDraw) ≤ renew ↔
      ΔifaceDraw ≤ renew - burden₁ - ifaceDraw₀) := by
  dsimp only
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩,
          ⟨fun h => by linarith, fun h => by linarith⟩,
          ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- **Constructive Viability Rescue by Headroom-Gated Dimension Growth (`dimension_growth_rescues_viability_kernel`):**
If fixed-dimension draw strictly exceeds renewal (`renew < burden₀ + ifaceDraw₀`), EVERY initial reserve
`res₀` breaches `floor` in finite time (not in `Viability.Kernel`); whereas whenever the headroom-gated
expansion clears the transition cone and renewal balance, the post-expansion reserve enters
`Becoming.Viability.Kernel` forever. -/
theorem dimension_growth_rescues_viability_kernel
    (res₀ floor renew burden₀ burden₁ ifaceDraw₀ ΔifaceDraw acqDraw : ℝ)
    (hDrain₀ : renew < burden₀ + ifaceDraw₀)
    (hCone : floor + acqDraw + burden₁ + (ifaceDraw₀ + ΔifaceDraw) ≤ res₀ + renew)
    (hSustain : burden₁ + (ifaceDraw₀ + ΔifaceDraw) ≤ renew) :
    (∃ n : ℕ, reserveOrbit renew (burden₀ + ifaceDraw₀) res₀ n < floor) ∧
    ¬ Becoming.Viability.Kernel
        (detProcess (reserveStep renew (burden₀ + ifaceDraw₀)))
        (fun r => floor ≤ r) res₀ ∧
    Becoming.Viability.Kernel
      (detProcess (reserveStep renew (burden₁ + (ifaceDraw₀ + ΔifaceDraw))))
      (fun r => floor ≤ r)
      (res₀ + renew - (acqDraw + burden₁ + (ifaceDraw₀ + ΔifaceDraw))) := by
  let δ : ℝ := burden₀ + ifaceDraw₀ - renew
  have hδPos : 0 < δ := sub_pos.mpr hDrain₀
  obtain ⟨n, hn⟩ := exists_nat_gt ((res₀ - floor) / δ)
  have hBreachN : reserveOrbit renew (burden₀ + ifaceDraw₀) res₀ n < floor := by
    rw [reserveOrbit_eq]
    have hmul : res₀ - floor < (n : ℝ) * δ := (div_lt_iff₀ hδPos).mp hn
    dsimp only [δ] at hmul
    linarith
  have hNotKernel : ¬ Becoming.Viability.Kernel
      (detProcess (reserveStep renew (burden₀ + ifaceDraw₀)))
      (fun r => floor ≤ r) res₀ := by
    intro hK
    have hLe := hK (reserveOrbit renew (burden₀ + ifaceDraw₀) res₀ n)
      (reserveOrbit_reach renew (burden₀ + ifaceDraw₀) res₀ n)
    linarith
  have hCert : Becoming.Viability.Certificate
      (detProcess (reserveStep renew (burden₁ + (ifaceDraw₀ + ΔifaceDraw))))
      (fun r => floor ≤ r) (fun r => floor ≤ r) := by
    refine ⟨fun _ hr => hr, ?_⟩
    intro r _ r' hstep hr
    have hr' : r' = reserveStep renew (burden₁ + (ifaceDraw₀ + ΔifaceDraw)) r := hstep
    rw [hr', reserveStep]
    linarith
  have hInit : floor ≤ res₀ + renew - (acqDraw + burden₁ + (ifaceDraw₀ + ΔifaceDraw)) := by
    linarith
  exact ⟨⟨n, hBreachN⟩, hNotKernel, hCert.kernel hInit⟩

/-- **General `d`-Dimensional Linear Projection Kernel Wall (`exists_kernel_mode_of_linear_proj`):**
Every linear map `P : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ)` has a nonzero orthogonal active mode
`v ≠ 0` in `ker P`, collapsing `x` and `x + c • v` identically for all `x, c`. -/
theorem exists_kernel_mode_of_linear_proj (d : ℕ)
    (P : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ)) :
    ∃ v : Fin (d + 1) → ℝ, v ≠ 0 ∧ P v = 0 ∧
      ∀ (x : Fin (d + 1) → ℝ) (c : ℝ), P (x + c • v) = P x := by
  have hRankNull := LinearMap.finrank_range_add_finrank_ker P
  have hDom : Module.finrank ℝ (Fin (d + 1) → ℝ) = d + 1 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hCod : Module.finrank ℝ (Fin d → ℝ) = d := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hRangeLe : Module.finrank ℝ (LinearMap.range P) ≤ d :=
    (Submodule.finrank_le (LinearMap.range P)).trans_eq hCod
  have hKerPos : 0 < Module.finrank ℝ (LinearMap.ker P) := by
    omega
  have hKerNeBot : LinearMap.ker P ≠ ⊥ := by
    intro hBot
    rw [hBot, finrank_bot] at hKerPos
    exact Nat.lt_irrefl 0 hKerPos
  obtain ⟨v, hvMem, hvNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKerNeBot
  have hPv : P v = 0 := LinearMap.mem_ker.mp hvMem
  refine ⟨v, hvNe, hPv, fun x c => ?_⟩
  rw [map_add, map_smul, hPv, smul_zero, add_zero]

/-- **Linear Approximation Blindness vs. `(d + 1)`-Dim Exact Recovery (`fixed_dim_linear_projection_blindness_wall`):**
For ANY `d : ℕ` and ANY `d`-dim linear projection `P : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ)`,
there exists a nonzero active mode `v ∈ ker P` and explicit linear functional
`g x := (v ⬝ᵥ x) / (v ⬝ᵥ v)` with `g 0 = 0`, `g v = 1`, such that NO `ApproxSummary` factoring
through `P` achieves tolerance `ε < 1 / 2`, whereas appending the 1D coordinate `fun x => (P x, g x)`
recovers exact `ApproxSummary` at tolerance `0`. -/
theorem fixed_dim_linear_projection_blindness_wall (d : ℕ)
    (P : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ)) :
    ∃ (v : Fin (d + 1) → ℝ) (g : (Fin (d + 1) → ℝ) → ℝ),
      v ≠ 0 ∧ P v = 0 ∧ g 0 = 0 ∧ g v = 1 ∧
      (∀ {ε : ℝ}, ε < 1 / 2 →
        ¬ Becoming.ScaleIrreducibility.ContinuousMargin.ApproxSummary
            (fun (_ : Unit) x => g x) P ε) ∧
      Becoming.ScaleIrreducibility.ContinuousMargin.ApproxSummary
        (fun (_ : Unit) x => g x) (fun x => (P x, g x)) 0 := by
  obtain ⟨v, hvNe, hPv, _⟩ := exists_kernel_mode_of_linear_proj d P
  have hDotPos : 0 < v ⬝ᵥ v := by
    have hEx : ∃ i : Fin (d + 1), v i ≠ 0 := by
      by_contra hAll
      apply hvNe
      ext i
      by_contra hi
      exact hAll ⟨i, hi⟩
    obtain ⟨i₀, hi₀⟩ := hEx
    have hSqPos : 0 < v i₀ * v i₀ := mul_self_pos.mpr hi₀
    have hLe : v i₀ * v i₀ ≤ ∑ i : Fin (d + 1), v i * v i :=
      Finset.single_le_sum (f := fun i => v i * v i)
        (fun i _ => mul_self_nonneg (v i)) (Finset.mem_univ i₀)
    exact lt_of_lt_of_le hSqPos hLe
  let g : (Fin (d + 1) → ℝ) → ℝ := fun x => (v ⬝ᵥ x) / (v ⬝ᵥ v)
  have hg0 : g 0 = 0 := by
    simp [g]
  have hgv : g v = 1 := div_self hDotPos.ne'
  have hP0 : P 0 = P v := by
    rw [map_zero, hPv]
  refine ⟨v, g, hvNe, hPv, hg0, hgv, ?_, ?_⟩
  · intro ε hεHalf hApprox
    have hDiam := (Becoming.ScaleIrreducibility.ContinuousMargin.approxSummary_iff_fiber_diameter
      (fun (_ : Unit) x => g x) P ε).mp hApprox 0 v hP0 ()
    rw [hg0, hgv] at hDiam
    norm_num at hDiam
    linarith
  · refine ⟨fun _ pq => pq.2, fun _ x => ?_⟩
    simp

/-- Micro state `(tracked d features, visible live bit, orthogonal active mode)` for any `d : ℕ`. -/
abbrev ModeState (d : ℕ) : Type := (Fin d → Bool) × Bool × Bool

def modeCoarseProj (d : ℕ) (s : ModeState d) : (Fin d → Bool) × Bool := (s.1, s.2.1)

noncomputable def modeMicroKernel (d : ℕ) : FinKernel (ModeState d) (ModeState d) :=
  fun s =>
    if s.2.1 && s.2.2 then diracDist (s.1, false, true)
    else diracDist s

def modeSafeState (d : ℕ) : ModeState d := (fun _ => false, true, false)

def modeActiveState (d : ℕ) : ModeState d := (fun _ => false, true, true)

def modeViable (d : ℕ) (s : ModeState d) : Prop :=
  Becoming.Viability.Kernel
    (detProcess (fun s : ModeState d =>
      if s.2.1 && s.2.2 then (s.1, false, true) else s))
    (fun s => s.2.1 = true) s

/-- **Fixed-Dimension Stochastic Blindness Wall & Mode-Addition Escape (`fixed_dim_stochastic_blindness_and_mode_escape`):**
For EVERY `d : ℕ`:
1. `modeSafeState d` and `modeActiveState d` have `tvDist = 0` under `modeCoarseProj d`;
2. `FiberViabilitySplit (modeCoarseProj d) (modeViable d)` holds (`modeSafeState` stays live forever;
   `modeActiveState` collapses in 1 step);
3. EVERY macro kernel `L` on `(Fin d → Bool) × Bool` suffers
   `∃ u, 1 / 2 ≤ rowDefect (modeCoarseProj d) (modeMicroKernel d) L u`;
4. Appending the orthogonal active mode (`id : ModeState d → ModeState d`) drops `rowDefect` to `0`
   uniformly (`∀ u, rowDefect id (modeMicroKernel d) (modeMicroKernel d) u = 0`) and lifts `tvDist` to `1`. -/
theorem fixed_dim_stochastic_blindness_and_mode_escape (d : ℕ) :
    tvDist
      (pushforward (modeCoarseProj d) (diracDist (modeSafeState d)))
      (pushforward (modeCoarseProj d) (diracDist (modeActiveState d))) = 0 ∧
    Becoming.OplaxHistory.FiberViabilitySplit (modeCoarseProj d) (modeViable d) ∧
    (∀ L : FinKernel ((Fin d → Bool) × Bool) ((Fin d → Bool) × Bool),
      ∃ u : ModeState d, (1 / 2 : ℝ) ≤ rowDefect (modeCoarseProj d) (modeMicroKernel d) L u) ∧
    (∀ u : ModeState d,
      rowDefect id (modeMicroKernel d) (modeMicroKernel d) u = 0) ∧
    tvDist
      (pushforward id (diracDist (modeSafeState d)))
      (pushforward id (diracDist (modeActiveState d))) = 1 := by
  have hPushDirac : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (f : A → B) (a : A), pushforward f (diracDist a) = diracDist (f a) := by
    intro A B _ _ _ _ f a
    refine FinDist.ext fun b => ?_
    dsimp only [pushforward, FiniteProb.pushforward, diracDist, FiniteProb.diracDist]
    rw [Finset.sum_eq_single a]
    · by_cases h : f a = b
      · rw [if_pos h, if_pos rfl, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h)]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hZeroTV : tvDist
      (pushforward (modeCoarseProj d) (diracDist (modeSafeState d)))
      (pushforward (modeCoarseProj d) (diracDist (modeActiveState d))) = 0 := by
    rw [hPushDirac, hPushDirac]
    have hSame : modeCoarseProj d (modeSafeState d) = modeCoarseProj d (modeActiveState d) := rfl
    rw [hSame, tvDist_self]
  have hSafeViable : modeViable d (modeSafeState d) := by
    have hCert : Becoming.Viability.Certificate
        (detProcess (fun s : ModeState d => if s.2.1 && s.2.2 then (s.1, false, true) else s))
        (fun s => s.2.1 = true) (fun s => s = modeSafeState d) := by
      refine ⟨fun s hs => by subst hs; rfl, ?_⟩
      intro s _ s' hstep hs
      subst hs
      have hstep' : s' = (if (modeSafeState d).2.1 && (modeSafeState d).2.2
          then ((modeSafeState d).1, false, true) else modeSafeState d) := hstep
      simpa [modeSafeState] using hstep'
    exact hCert.kernel rfl
  have hActiveNotViable : ¬ modeViable d (modeActiveState d) := by
    intro hK
    have hStep : Becoming.Reach
        (detProcess (fun s : ModeState d => if s.2.1 && s.2.2 then (s.1, false, true) else s))
        (modeActiveState d) (fun _ => false, false, true) :=
      Becoming.Reach.of_step (a := ()) rfl
    have hLive := hK _ hStep
    exact Bool.noConfusion hLive
  have hSplit : Becoming.OplaxHistory.FiberViabilitySplit (modeCoarseProj d) (modeViable d) :=
    ⟨modeSafeState d, modeActiveState d, rfl, hSafeViable, hActiveNotViable⟩
  have hRowWall : ∀ L : FinKernel ((Fin d → Bool) × Bool) ((Fin d → Bool) × Bool),
      ∃ u : ModeState d, (1 / 2 : ℝ) ≤ rowDefect (modeCoarseProj d) (modeMicroKernel d) L u := by
    intro L
    let pSafe := pushforward (modeCoarseProj d) (modeMicroKernel d (modeSafeState d))
    let pAct := pushforward (modeCoarseProj d) (modeMicroKernel d (modeActiveState d))
    have hpSafe : pSafe = diracDist (fun _ => false, true) := by
      change pushforward (modeCoarseProj d) (diracDist (modeSafeState d)) =
        diracDist (fun _ => false, true)
      rw [hPushDirac]
      rfl
    have hpAct : pAct = diracDist (fun _ => false, false) := by
      change pushforward (modeCoarseProj d) (diracDist (fun _ => false, false, true)) =
        diracDist (fun _ => false, false)
      rw [hPushDirac]
      rfl
    have hDistOne : tvDist pSafe pAct = 1 := by
      rw [hpSafe, hpAct, tvDist_diracDist_eq]
      simp [diracDist, FiniteProb.diracDist]
    have hTri := tvDist_triangle pSafe (L (modeCoarseProj d (modeSafeState d))) pAct
    have hSymm : tvDist (L (modeCoarseProj d (modeSafeState d))) pAct =
        tvDist pAct (L (modeCoarseProj d (modeActiveState d))) := by
      change tvDist (L (modeCoarseProj d (modeSafeState d))) pAct =
        tvDist pAct (L (modeCoarseProj d (modeSafeState d)))
      exact tvDist_symm _ _
    have hSumGe : (1 : ℝ) ≤
        rowDefect (modeCoarseProj d) (modeMicroKernel d) L (modeSafeState d) +
        rowDefect (modeCoarseProj d) (modeMicroKernel d) L (modeActiveState d) := by
      change (1 : ℝ) ≤ tvDist pSafe (L (modeCoarseProj d (modeSafeState d))) +
        tvDist pAct (L (modeCoarseProj d (modeActiveState d)))
      linarith
    by_cases h0 : (1 / 2 : ℝ) ≤ rowDefect (modeCoarseProj d) (modeMicroKernel d) L (modeSafeState d)
    · exact ⟨modeSafeState d, h0⟩
    · exact ⟨modeActiveState d, by linarith⟩
  have hPushId : ∀ p : FinDist (ModeState d), pushforward id p = p := by
    intro p
    refine FinDist.ext fun y => ?_
    simp only [pushforward, FiniteProb.pushforward, id_eq]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ y) h
  have hIdZero : ∀ u : ModeState d,
      rowDefect id (modeMicroKernel d) (modeMicroKernel d) u = 0 := by
    intro u
    unfold rowDefect
    simp only [id_eq, hPushId, tvDist_self]
  have hIdSep : tvDist
      (pushforward id (diracDist (modeSafeState d)))
      (pushforward id (diracDist (modeActiveState d))) = 1 := by
    rw [hPushId, hPushId, tvDist_diracDist_eq]
    have hNe : modeActiveState d ≠ modeSafeState d := by
      intro h
      exact Bool.noConfusion (congrArg (fun s : ModeState d => s.2.2) h)
    simp only [diracDist, FiniteProb.diracDist, if_neg hNe, sub_zero]
  exact ⟨hZeroTV, hSplit, hRowWall, hIdZero, hIdSep⟩

end OpenOntology.ContinuousCondensation
