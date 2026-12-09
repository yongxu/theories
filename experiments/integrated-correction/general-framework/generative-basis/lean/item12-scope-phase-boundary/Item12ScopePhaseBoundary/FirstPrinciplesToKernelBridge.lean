import Mathlib.Tactic
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Viability
import Becoming.RuleCapture
import Becoming.ClosedCapture
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Item12ScopePhaseBoundary.ContinuousStochasticNucleation
import Item12ScopePhaseBoundary.ContinuousVolterraOpenCarriers
import Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket
import Item12ScopePhaseBoundary.MicroscopicMarkovNucleation
import Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation
import Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching

/-!
# First-Principles to Core Kernel `L2 -> L1` Bridge (`Item12ScopePhaseBoundary.FirstPrinciplesToKernelBridge`)

Row `IT12H`, Pillar 4 (`L2` Mathlib Std-3 module: `{propext, Classical.choice, Quot.sound}`,
zero `sorry`/`admit`/`axiom`/`lemma`/`private`/`class`/`instance`, zero restricted-word
identifiers, zero market vocabulary, zero `ReflexiveEpistemicGame` / `TransitionEscape` imports).

Connects the three first-principles L2 modules (`CoordinateFreeSpectralBlanket` +
`CheegerAndPlasticityBifurcation`, `ContinuousTimeVolterraAndBranching`, and
`MicroscopicMarkovNucleation` + `ContinuousStochasticNucleation`) directly into the `0`-axiom
Core Kernel I (`Becoming.Kernel.Modal`, `Becoming.Viability`, `Becoming.ClosedCapture`,
`Becoming.FinitePrefixFirewall`, and `Becoming.EvaluativeIndependence`):

1. **Spectral Blanket `obsB` -> `Becoming.Kernel.Modal.Closed` / `quotRel` / `FiberSplit` Quotient Bridge:**
   - Constructs the macro-quotient observable `obsB W B : (V → ℝ) → ℝ`, lazy Markov step
     relation `lazyMarkovStepRel W`, and quotient image `lazyMarkovQuotRel W B := quotRel (obsB W B) (lazyMarkovStepRel W)`.
   - Proves that exact zero-conductance blankets (`conductance W B = 0`) yield exact
     `obsB`-invariance under `markovStep` and `lazyIter`, `Kernel.Modal.Closed (lazyMarkovStepRel W)`,
     and strictly functional `quotRel` (`quotRel_functional_iff`).
   - Proves that positive-conductance blankets (`0 < conductance W B`) produce an explicit
     `Becoming.Kernel.Modal.FiberSplit (obsB W B) (macroStableAt W B thresh)` witness separating
     `fun _ => 1` from `indSet B` across the same `obsB`-fiber (`not_closed_of_fiberSplit`,
     `fiberSplit_refutes_reads_off`, `fiberSplit_refutes_closed_cert`), and links both regimes to
     `CheegerAndPlasticityBifurcation.subcritical_plasticity_symmetry_breaking` on `Fin 4`.
2. **Continuous-Time Volterra Safe Window `W*_cont` -> `Becoming.Kernel.Modal.Gfp` / `Viability.Kernel`:**
   - Defines the continuous-time sampling process `volterraTimeProcess : Generative.Process ℝ ℝ`
     and viability guard `volterraViableAt init floor s d K`.
   - Proves that for exponentially damped memory kernels `expKernelCont K₀ lam` with truncation
     window `W ≥ minSafeWindowCont K₀ lam dMax margin` and safe truncated headroom, the nonnegative
     time domain `{t | 0 ≤ t}` is `PostFixed (guardBoxOp ...)` and a `Becoming.Viability.Certificate`,
     embedding into `Becoming.Kernel.Modal.Gfp` and `Becoming.Viability.Kernel`.
   - Contrasts singular `powerLawKernel c α` (`0 < α < 1`), where `powerLaw_matched_balance_collapse_wall`
     forces a one-step finite-time breach of `Modal.Gfp` and `Viability.Kernel` at `t = 0`, paired
     with `cont_nonMarkovian_truncation_fiberSplit` / `powerLaw_any_window_fiberSplit`.
3. **Microscopic Markov Metastable Nucleation -> `Becoming.ClosedCapture` Escape & Pocket Viability:**
   - Connects `MicroscopicMarkovNucleation.living_temp_window_sufficient` and
     `ContinuousStochasticNucleation.membrane_tension_reduction_lowers_barrier` directly to
     `ContinuousStochasticNucleation.living_noise_window_iff` (proving `nucleationNoiseFloor ≤ 1 / livingTempCeiling`
     and `1 / livingTempFloor = disruptionNoiseCeiling`).
   - Bridges microscopic escape/retention thresholds to `Becoming.ClosedCapture`: under `Unread`
     or frozen sub-floor escape (`β ≥ frozenTempThreshold`), `ClosedCapture.lock_outlives_loss`
     preserves self-sealing blind capture indefinitely while loss accrues; once microscopic reverse
     threshold clears the loss-channel readout, `ClosedCapture.turned_by_loss` and
     `ClosedCapture.Thinned.read_in_time_turns` break capture lock.
   - Packages a semipermeable `Becoming.Viability.Kernel` pocket process (`MarkovPocketState`)
     joining outer shielding, inner airgap protection against `ClosedCapture` capture, and the
     microscopic living temperature window to compound past critical mass.
4. **Master Unification (`FirstPrinciplesGrandUnificationWitness`, `验 ⊭`, `独 ⊭`):**
   - Unites all three cross-layer bridges with `FinitePrefixFirewall` (`验 ⊭`) and
     `Becoming.Kernel.Modal.ParamIndep.cannot_entail` (`独 ⊭`).

## Limitations & Failure Walls
All theorems hold inside the formalized finite-graph Markov, continuous-time Volterra integral,
finite-state birth-death Metropolis, and discrete `ClosedCapture` / `Viability` models. Empirical
correspondence with physical membranes, neural circuits, or deployed AI systems remains outside
these proofs (Rule 2 boundary); finite passing traces never certify eternal viability (`验 ⊭`),
positive conductance induces `FiberSplit`, singular power-law tails breach `Modal.Gfp`, frozen/blind
regimes preserve `ClosedCapture` lock, and dynamical unification never entails normative care (`独 ⊭`).
-/

set_option genInjectivity false

namespace Item12ScopePhaseBoundary.FirstPrinciplesToKernelBridge

open Filter Topology
open Becoming
open Becoming.RuleCapture (CarrierCounts)
open Becoming.Kernel.Modal
open Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket
open Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation
open Item12ScopePhaseBoundary.ContinuousTimeVolterraAndBranching
open Item12ScopePhaseBoundary.ContinuousStochasticNucleation
open Item12ScopePhaseBoundary.MicroscopicMarkovNucleation

/-! ## Section 1: Spectral Blanket `obsB` -> `Modal.Closed` / `quotRel` / `FiberSplit` Quotient Bridge -/

/-- One-step lazy Markov transition relation on vertex observables `V → ℝ`. -/
def lazyMarkovStepRel {V : Type*} [Fintype V] (W : V → V → ℝ) (x y : V → ℝ) : Prop :=
  y = lazyStep W x

/-- Quotient image of `lazyMarkovStepRel W` along the block-average map `obsB W B`. -/
def lazyMarkovQuotRel {V : Type*} [Fintype V] (W : V → V → ℝ) (B : Finset V) (k k' : ℝ) : Prop :=
  quotRel (obsB W B) (lazyMarkovStepRel W) k k'

/-- Fiber equivalence on `V → ℝ` induced by `obsB W B`. -/
def blanketQuotEq {V : Type*} [Fintype V] (W : V → V → ℝ) (B : Finset V) (x y : V → ℝ) : Prop :=
  obsB W B x = obsB W B y

/-- One-step lazy persistence predicate: `obsB W B (lazyStep W x)` meets threshold `thresh`. -/
def macroStableAt {V : Type*} [Fintype V] (W : V → V → ℝ) (B : Finset V) (thresh : ℝ)
    (x : V → ℝ) : Prop :=
  thresh ≤ obsB W B (lazyStep W x)

/-- Threshold predicate reading directly off the quotient observable `obsB W B`. -/
def macroThreshold {V : Type*} [Fintype V] (W : V → V → ℝ) (B : Finset V) (thresh : ℝ)
    (x : V → ℝ) : Prop :=
  thresh ≤ obsB W B x

theorem obsB_const_one {V : Type*} [Fintype V] {W : V → V → ℝ} {B : Finset V}
    (hVol : 0 < vol W B) :
    obsB W B (fun _ => (1 : ℝ)) = 1 := by
  unfold obsB vol
  have hNum : ∑ u ∈ B, deg W u * (1 : ℝ) = ∑ u ∈ B, deg W u := by
    refine Finset.sum_congr rfl fun u _ => mul_one _
  rw [hNum]
  exact div_self hVol.ne'

theorem cutFlux_eq_zero_of_conductance_zero {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} {B : Finset V} (hVol : 0 < vol W B) (hCond : conductance W B = 0) :
    cutFlux W B = 0 := by
  unfold conductance at hCond
  have hMul : (cutFlux W B / vol W B) * vol W B = 0 * vol W B := congrArg (· * vol W B) hCond
  rw [div_mul_cancel₀ _ hVol.ne', zero_mul] at hMul
  exact hMul

theorem zero_conductance_cut_edges_zero {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hNonneg : ∀ u v, 0 ≤ W u v) {B : Finset V}
    (hVol : 0 < vol W B) (hCond : conductance W B = 0) :
    ∀ u ∈ B, ∀ v ∈ Bᶜ, W u v = 0 := by
  have hFlux : cutFlux W B = 0 := cutFlux_eq_zero_of_conductance_zero hVol hCond
  unfold cutFlux at hFlux
  have hOuter : ∀ u ∈ B, ∑ v ∈ Bᶜ, W u v = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
      Finset.sum_nonneg fun v _ => hNonneg u v).mp hFlux
  intro u hu v hv
  exact (Finset.sum_eq_zero_iff_of_nonneg fun w _ => hNonneg u w).mp (hOuter u hu) v hv

/-- **Zero-Conductance Exact Macro-Autonomy (`zero_conductance_obsB_lazyStep_eq`):**
When `conductance W B = 0` and `0 < vol W B`, `obsB W B` is strictly invariant under `markovStep`,
`lazyStep`, and every iterate `lazyIter W t`. -/
theorem zero_conductance_obsB_lazyStep_eq {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {B : Finset V} (hVol : 0 < vol W B) (hCond : conductance W B = 0) (x : V → ℝ) :
    obsB W B (markovStep W x) = obsB W B x ∧
    obsB W B (lazyStep W x) = obsB W B x ∧
    ∀ t : ℕ, obsB W B (lazyIter W t x) = obsB W B x := by
  have hEdges := zero_conductance_cut_edges_zero hNonneg hVol hCond
  have hStep : ∀ z : V → ℝ, obsB W B (markovStep W z) = obsB W B z := by
    intro z
    have hDiff := obsB_markovStep_sub_obsB hSymm hNonneg B z
    have hSumZero : ∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * (z v - z u) = 0 := by
      refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
      rw [hEdges u hu v hv, zero_mul]
    rw [hSumZero, zero_div] at hDiff
    linarith
  have hLazy : ∀ z : V → ℝ, obsB W B (lazyStep W z) = obsB W B z := by
    intro z
    have hL := obsB_lazyStep_sub_obsB (W := W) B z
    rw [hStep z, sub_self, mul_zero] at hL
    linarith
  have hIter : ∀ t : ℕ, obsB W B (lazyIter W t x) = obsB W B x := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      unfold lazyIter
      rw [hLazy (lazyIter W k x), ih]
  exact ⟨hStep x, hLazy x, hIter⟩

/-- **Zero-Conductance Blanket -> `Becoming.Kernel.Modal.Closed` & Functional `quotRel`:**
Exact leakage-free blankets (`conductance W B = 0`) make every `obsB`-factored predicate
`Modal.Closed` under `lazyMarkovStepRel W`, make `lazyMarkovQuotRel W B` strictly functional via
`Kernel.Modal.quotRel_functional_iff`, and collapse quotient dynamics to identity. -/
theorem zero_conductance_modal_closed_and_quotRel {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {B : Finset V} (hVol : 0 < vol W B) (hCond : conductance W B = 0) :
    (∀ thresh : ℝ, Closed (lazyMarkovStepRel W) (macroThreshold W B thresh)) ∧
    (∀ (P : (V → ℝ) → Prop),
      Closed (blanketQuotEq W B) P → Closed (lazyMarkovStepRel W) P) ∧
    (∀ k y z : ℝ, lazyMarkovQuotRel W B k y → lazyMarkovQuotRel W B k z → y = z) ∧
    (∀ k k' : ℝ, lazyMarkovQuotRel W B k k' → k = k') := by
  have hEq : ∀ x : V → ℝ, obsB W B (lazyStep W x) = obsB W B x :=
    fun x => (zero_conductance_obsB_lazyStep_eq hSymm hNonneg hVol hCond x).2.1
  have hClosedThresh : ∀ thresh : ℝ, Closed (lazyMarkovStepRel W) (macroThreshold W B thresh) := by
    intro thresh x hx y hStep
    unfold lazyMarkovStepRel at hStep
    unfold macroThreshold at *
    rw [hStep, hEq x]
    exact hx
  have hClosedLift : ∀ (P : (V → ℝ) → Prop),
      Closed (blanketQuotEq W B) P → Closed (lazyMarkovStepRel W) P := by
    intro P hQuot x hx y hStep
    unfold lazyMarkovStepRel at hStep
    refine hQuot x hx y ?_
    unfold blanketQuotEq
    rw [hStep, hEq x]
  have hFunc : ∀ k y z : ℝ, lazyMarkovQuotRel W B k y → lazyMarkovQuotRel W B k z → y = z := by
    unfold lazyMarkovQuotRel
    refine (quotRel_functional_iff (obsB W B) (lazyMarkovStepRel W)).mpr ?_
    intro s s' hObs t t' hStep hStep'
    unfold lazyMarkovStepRel at hStep hStep'
    rw [hStep, hStep', hEq s, hEq s', hObs]
  have hId : ∀ k k' : ℝ, lazyMarkovQuotRel W B k k' → k = k' := by
    rintro k k' ⟨s, t, hs, hStep, ht⟩
    unfold lazyMarkovStepRel at hStep
    rw [← hs, ← ht, hStep, hEq s]
  exact ⟨hClosedThresh, hClosedLift, hFunc, hId⟩

/-- **Positive Conductance (`0 < conductance W B`) Explicit `FiberSplit` Witness:**
Whenever `0 < conductance W B` (and `0 < vol W B`), `fun _ => 1` and `indSet B` share the exact
same macro-quotient `obsB W B = 1`, yet `lazyStep` preserves `obsB = 1` on `fun _ => 1` while
leaking `conductance W B / 2` on `indSet B`. Thus `macroStableAt W B (1 - conductance W B / 4)`
witnesses `Becoming.Kernel.Modal.FiberSplit (obsB W B)` and refutes all fiber-closed monitors. -/
theorem positive_conductance_obsB_fiberSplit {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {B : Finset V} (hVol : 0 < vol W B) (hCondPos : 0 < conductance W B) :
    let thresh := 1 - conductance W B / 4
    FiberSplit (obsB W B) (macroStableAt W B thresh) ∧
    ¬ Closed (blanketQuotEq W B) (macroStableAt W B thresh) ∧
    (¬ ∃ monitor : ℝ → Prop, ∀ x, macroStableAt W B thresh x ↔ monitor (obsB W B x)) ∧
    (∀ cert : (V → ℝ) → Prop,
      Closed (blanketQuotEq W B) cert →
      ¬ ((∀ x, macroStableAt W B thresh x → cert x) ∧
         (∀ x, cert x → macroStableAt W B thresh x))) := by
  intro thresh
  have hObs1 : obsB W B (fun _ => (1 : ℝ)) = 1 := obsB_const_one hVol
  have hObs2 : obsB W B (indSet B) = 1 := obsB_indSet_eq_one hVol
  have hSameFib : obsB W B (fun _ => (1 : ℝ)) = obsB W B (indSet B) := by rw [hObs1, hObs2]
  have hMarkov1 : obsB W B (markovStep W (fun _ => (1 : ℝ))) = 1 := by
    have hDiff := obsB_markovStep_sub_obsB hSymm hNonneg B (fun _ => (1 : ℝ))
    have hZero : ∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * ((1 : ℝ) - 1) = 0 := by
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by ring
    rw [hZero, zero_div, hObs1] at hDiff
    linarith
  have hLazy1 : obsB W B (lazyStep W (fun _ => (1 : ℝ))) = 1 := by
    have hL := obsB_lazyStep_sub_obsB (W := W) B (fun _ => (1 : ℝ))
    rw [hObs1, hMarkov1, sub_self, mul_zero] at hL
    linarith
  have hMarkov2 : obsB W B (markovStep W (indSet B)) = 1 - conductance W B := by
    have hLeak := indSet_leakage_eq_conductance hSymm hNonneg hVol
    linarith
  have hLazy2 : obsB W B (lazyStep W (indSet B)) = 1 - conductance W B / 2 := by
    have hL := obsB_lazyStep_sub_obsB (W := W) B (indSet B)
    rw [hObs2, hMarkov2] at hL
    linarith
  have hYes : macroStableAt W B thresh (fun _ => (1 : ℝ)) := by
    unfold macroStableAt
    rw [hLazy1]
    dsimp [thresh]
    linarith
  have hNo : ¬ macroStableAt W B thresh (indSet B) := by
    unfold macroStableAt
    rw [hLazy2]
    dsimp [thresh]
    linarith
  have hSplit : FiberSplit (obsB W B) (macroStableAt W B thresh) :=
    ⟨fun _ => 1, indSet B, hSameFib, hYes, hNo⟩
  exact ⟨hSplit, not_closed_of_fiberSplit hSplit, fiberSplit_refutes_reads_off hSplit,
    fun cert hClosed => fiberSplit_refutes_closed_cert hSplit cert hClosed⟩

/-- Named Prop-witness (`Gate 3b`) unifying zero-conductance quotient closure,
positive-conductance `FiberSplit`, and subcritical plasticity convergence on `Fin 4`. -/
structure SpectralQuotientBridgeWitness : Prop where
  zero_cut_closed :
    ∀ thresh : ℝ,
      Closed (lazyMarkovStepRel (plasticityStep twoClusterBlock 2 0 twoClusterKernel))
        (macroThreshold (plasticityStep twoClusterBlock 2 0 twoClusterKernel) twoClusterBlock thresh)
  zero_cut_quot_id :
    ∀ k k' : ℝ,
      lazyMarkovQuotRel (plasticityStep twoClusterBlock 2 0 twoClusterKernel)
        twoClusterBlock k k' → k = k'
  positive_cut_fiber_split :
    FiberSplit (obsB twoClusterKernel twoClusterBlock)
      (macroStableAt twoClusterKernel twoClusterBlock (1 - conductance twoClusterKernel twoClusterBlock / 4))
  plasticity_drift_vanishes :
    Filter.Tendsto
      (fun t => conductance (plasticityIter twoClusterBlock 2 1 uniformKernel t) twoClusterBlock)
      Filter.atTop (nhds 0)

/-- **Concrete `Fin 4` Spectral Quotient Phase Transition:**
1. At `τ = 0`, one Hebbian plasticity step `plasticityStep twoClusterBlock 2 0 twoClusterKernel`
   eliminates cross-cut flux (`conductance = 0`), establishing `Modal.Closed` and identity `quotRel`.
2. At positive conductance `conductance twoClusterKernel twoClusterBlock = 1 / 11`, `obsB` exhibits
   an explicit `FiberSplit` witness against `macroStableAt`.
3. Under subcritical plasticity (`κ = 2, τ = 1`) from permutation-symmetric `uniformKernel`,
   conductance converges to `0`. -/
theorem fin4_spectral_quotient_bridge_witness : SpectralQuotientBridgeWitness := by
  have hVals := twoClusterKernel_values
  let W0 := plasticityStep twoClusterBlock 2 0 twoClusterKernel
  have hSymm0 : ∀ u v, W0 u v = W0 v u := plasticityStep_symm twoClusterBlock 2 0 twoClusterKernel_symm
  have hNonneg0 : ∀ u v, 0 ≤ W0 u v :=
    plasticityStep_nonneg twoClusterBlock (by norm_num) (by norm_num) twoClusterKernel_nonneg
  have hCut0 : cutFlux W0 twoClusterBlock = 0 := by
    have hEq := cutFlux_plasticityIter twoClusterBlock 2 0 twoClusterKernel 1
    change cutFlux W0 twoClusterBlock = 0 ^ 1 * cutFlux twoClusterKernel twoClusterBlock at hEq
    rw [hEq]
    norm_num
  have hVol0 : 0 < vol W0 twoClusterBlock := by
    have hIntra0 : intraVol W0 twoClusterBlock = 2 * intraVol twoClusterKernel twoClusterBlock := by
      have hEq := intraVol_plasticityIter twoClusterBlock 2 0 twoClusterKernel 1
      change intraVol W0 twoClusterBlock = (2 : ℝ) ^ 1 * intraVol twoClusterKernel twoClusterBlock at hEq
      rw [hEq]
      norm_num
    have hIntraPos : 0 < intraVol twoClusterKernel twoClusterBlock := by
      have hVolEq := vol_eq_intraVol_add_cutFlux twoClusterKernel twoClusterBlock
      linarith [hVolEq, hVals.1, hVals.2.2.1]
    rw [vol_eq_intraVol_add_cutFlux, hCut0, hIntra0]
    linarith
  have hCond0 : conductance W0 twoClusterBlock = 0 := by
    unfold conductance
    rw [hCut0, zero_div]
  have hClosed := zero_conductance_modal_closed_and_quotRel hSymm0 hNonneg0 hVol0 hCond0
  have hSplit := (positive_conductance_obsB_fiberSplit (B := twoClusterBlock)
    twoClusterKernel_symm twoClusterKernel_nonneg
    (by linarith [hVals.1]) (by linarith [hVals.2.2.2])).1
  have hBif := fin4_cheeger_and_plasticity_bifurcation_witness.subcritical_bifurcation
  exact {
    zero_cut_closed := hClosed.1
    zero_cut_quot_id := hClosed.2.2.2
    positive_cut_fiber_split := hSplit
    plasticity_drift_vanishes := hBif
  }

/-! ## Section 2: Continuous-Time Volterra Safe Window `W*_cont` -> `Modal.Gfp` / `Viability` -/

/-- Continuous-time forward sampling process over nonnegative time increments `δ ≥ 0`. -/
def volterraTimeProcess : _root_.Generative.Process ℝ ℝ where
  step t δ t' := 0 ≤ δ ∧ t' = t + δ

/-- Continuous-time Volterra reserve viability guard (`floor ≤ volterraReserveCont`). -/
def volterraViableAt (init floor : ℝ) (s d K : ℝ → ℝ) (t : ℝ) : Prop :=
  floor ≤ volterraReserveCont init s d K t

/-- Nonnegative time half-line `{t : ℝ | 0 ≤ t}` serving as the invariant safe-window basin. -/
def nonnegativeTimeBasin (t : ℝ) : Prop :=
  0 ≤ t

/-- **Safe Continuous Volterra Window -> `PostFixed`, `Modal.Gfp`, and `Viability.Kernel`:**
Whenever `W ≥ minSafeWindowCont K₀ lam dMax margin` and the `[0, min W t]`-truncated Volterra
reserve stays at least `margin` above `floor` for all `t ≥ 0`, `nonnegativeTimeBasin` is a
post-fixed point of `guardBoxOp (procStepRel volterraTimeProcess) (volterraViableAt ...)`, a
`Becoming.Viability.Certificate`, and embeds every `t ≥ 0` into `Modal.Gfp` and `Viability.Kernel`. -/
theorem expKernelCont_safe_window_in_gfp_and_viability
    {K₀ lam dMax margin init floor W : ℝ} {s d : ℝ → ℝ}
    (hK₀ : 0 < K₀) (hLam : 0 < lam) (hdMax : 0 < dMax) (hMargin : 0 < margin)
    (hW : 0 ≤ W) (hSafe : minSafeWindowCont K₀ lam dMax margin ≤ W)
    (hBound : ∀ u, d u ≤ dMax)
    (hIntPiece : ∀ t : ℝ, 0 ≤ t →
      IntervalIntegrable
        (fun τ => expKernelCont K₀ lam τ * d (t - τ)) MeasureTheory.volume 0 (min W t) ∧
      IntervalIntegrable
        (fun τ => expKernelCont K₀ lam τ * d (t - τ)) MeasureTheory.volume (min W t) t)
    (hTruncViable : ∀ t : ℝ, 0 ≤ t →
      floor + margin ≤ apparentReserveCont init s d t -
        truncatedEchoCont (expKernelCont K₀ lam) d W t) :
    PostFixed
      (guardBoxOp (procStepRel volterraTimeProcess)
        (volterraViableAt init floor s d (expKernelCont K₀ lam)))
      nonnegativeTimeBasin ∧
    Becoming.Viability.Certificate volterraTimeProcess
      (volterraViableAt init floor s d (expKernelCont K₀ lam)) nonnegativeTimeBasin ∧
    (∀ t : ℝ, 0 ≤ t →
      Gfp (guardBoxOp (procStepRel volterraTimeProcess)
        (volterraViableAt init floor s d (expKernelCont K₀ lam))) t ∧
      Becoming.Viability.Kernel volterraTimeProcess
        (volterraViableAt init floor s d (expKernelCont K₀ lam)) t) := by
  have hSafeAll : ∀ t : ℝ, 0 ≤ t →
      volterraViableAt init floor s d (expKernelCont K₀ lam) t :=
    expKernelCont_safe_truncation_restored hK₀ hLam hdMax hMargin hW hSafe hBound hIntPiece
      hTruncViable
  have hPost : PostFixed
      (guardBoxOp (procStepRel volterraTimeProcess)
        (volterraViableAt init floor s d (expKernelCont K₀ lam)))
      nonnegativeTimeBasin := by
    intro t ht
    refine ⟨hSafeAll t ht, ?_⟩
    rintro t' ⟨δ, hδ, rfl⟩
    unfold nonnegativeTimeBasin at *
    linarith
  have hCert : Becoming.Viability.Certificate volterraTimeProcess
      (volterraViableAt init floor s d (expKernelCont K₀ lam)) nonnegativeTimeBasin :=
    ⟨hSafeAll, fun t _ t' ⟨hδ, hEq⟩ ht => by unfold nonnegativeTimeBasin at *; linarith⟩
  have hGfp : ∀ t : ℝ, 0 ≤ t →
      Gfp (guardBoxOp (procStepRel volterraTimeProcess)
        (volterraViableAt init floor s d (expKernelCont K₀ lam))) t ∧
      Becoming.Viability.Kernel volterraTimeProcess
        (volterraViableAt init floor s d (expKernelCont K₀ lam)) t := by
    intro t ht
    have hg := gfp_greatest hPost t ht
    exact ⟨hg, Becoming.Viability.kernel_iff_gfp.mpr hg⟩
  exact ⟨hPost, hCert, hGfp⟩

/-- **Singular Power-Law Echo Breaches `Modal.Gfp` and `Viability.Kernel`:**
Under singular power-law kernel `powerLawKernel c α` (`0 < α < 1`, `c > 0`) and sustained demand
`d₀ ≤ d u` with matched instantaneous flow `s = d`, `t = 0` escapes outside the viability guard in a
single forward step `δ = powerLawCollapseTime init floor c α d₀ > 0`, refuting both `Modal.Gfp`
and `Becoming.Viability.Kernel` at `t = 0`. -/
theorem powerLaw_collapse_breaches_gfp_and_viability
    {init floor c α d₀ : ℝ} {s d : ℝ → ℝ}
    (hInit : floor ≤ init) (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) (hd₀ : 0 < d₀)
    (hMatch : ∀ τ, s τ = d τ) (hDraw : ∀ u, d₀ ≤ d u) (hContD : Continuous d) :
    ¬ Gfp (guardBoxOp (procStepRel volterraTimeProcess)
        (volterraViableAt init floor s d (powerLawKernel c α))) 0 ∧
    ¬ Becoming.Viability.Kernel volterraTimeProcess
        (volterraViableAt init floor s d (powerLawKernel c α)) 0 := by
  have hWall := powerLaw_matched_balance_collapse_wall hInit hc hα0 hα1 hd₀ hMatch hDraw hContD
  let T_collapse := powerLawCollapseTime init floor c α d₀
  have hTpos : 0 < T_collapse := hWall.1
  have hBreach : ¬ volterraViableAt init floor s d (powerLawKernel c α) T_collapse := by
    unfold volterraViableAt
    linarith [hWall.2.2]
  have hStep : procStepRel volterraTimeProcess 0 T_collapse :=
    ⟨T_collapse, hTpos.le, by ring⟩
  have hNotGfp : ¬ Gfp (guardBoxOp (procStepRel volterraTimeProcess)
      (volterraViableAt init floor s d (powerLawKernel c α))) 0 := by
    intro hGfp0
    have hPost := gfp_postfixed (guardBoxOp_mono (procStepRel volterraTimeProcess)
      (volterraViableAt init floor s d (powerLawKernel c α))) 0 hGfp0
    exact hBreach (gfp_postfixed (guardBoxOp_mono (procStepRel volterraTimeProcess)
      (volterraViableAt init floor s d (powerLawKernel c α))) T_collapse
      (hPost.2 T_collapse hStep)).1
  have hNotKern : ¬ Becoming.Viability.Kernel volterraTimeProcess
      (volterraViableAt init floor s d (powerLawKernel c α)) 0 :=
    fun hK => hNotGfp (Becoming.Viability.kernel_iff_gfp.mp hK)
  exact ⟨hNotGfp, hNotKern⟩

/-- Named Prop-witness (`Gate 3b`) contrasting the exponential `W ≥ W*_cont` `Modal.Gfp` viability
basin with singular power-law `Modal.Gfp` breach and continuous non-Markovian `FiberSplit`. -/
structure VolterraGfpBasinWitness : Prop where
  exp_safe_window_exact : minSafeWindowCont 1 1 1 (Real.exp (-1)) = 1
  exp_safe_in_gfp :
    ∀ t : ℝ, 0 ≤ t →
      Gfp (guardBoxOp (procStepRel volterraTimeProcess)
        (volterraViableAt 10 5 (fun _ => 1) (fun _ => 1) (expKernelCont 1 1))) t
  exp_safe_in_viability_kernel :
    ∀ t : ℝ, 0 ≤ t →
      Becoming.Viability.Kernel volterraTimeProcess
        (volterraViableAt 10 5 (fun _ => 1) (fun _ => 1) (expKernelCont 1 1)) t
  power_law_breaches_gfp :
    ¬ Gfp (guardBoxOp (procStepRel volterraTimeProcess)
      (volterraViableAt 10 5 (fun _ => 1) (fun _ => 1) (powerLawKernel 1 (1 / 2)))) 0
  power_law_any_window_fiber_split :
    ∀ W : ℝ, 0 ≤ W → ∃ t : ℝ, W + 1 ≤ t ∧
      FiberSplit (contWindowProj t W)
        (contHistoryViable 10 5 (tailRampHistory t W 1 1) (powerLawKernel 1 (1 / 2)) t)

/-- Concrete continuous-time Volterra `Modal.Gfp` / `Viability` dichotomy (`init = 10`, `floor = 5`,
unit balanced flow `s = d = 1`): `expKernelCont 1 1` with `W = 1 ≥ W*_cont = 1` inhabits
`Modal.Gfp` and `Viability.Kernel` for all `t ≥ 0`, while `powerLawKernel 1 (1/2)` breaches
`Modal.Gfp` at `t = 0` and suffers `FiberSplit` for every finite window `W ≥ 0`. -/
theorem concrete_volterra_gfp_basin_witness : VolterraGfpBasinWitness := by
  have hWExact : minSafeWindowCont 1 1 1 (Real.exp (-1)) = 1 :=
    expKernelCont_safe_window_witness.1
  have hIntPiece : ∀ t : ℝ, 0 ≤ t →
      IntervalIntegrable
        (fun τ => expKernelCont 1 1 τ * (1 : ℝ)) MeasureTheory.volume 0 (min 1 t) ∧
      IntervalIntegrable
        (fun τ => expKernelCont 1 1 τ * (1 : ℝ)) MeasureTheory.volume (min 1 t) t := by
    intro t _
    have hCont : Continuous (fun τ : ℝ => expKernelCont 1 1 τ * (1 : ℝ)) :=
      (expKernelCont_continuous 1 1).mul continuous_const
    exact ⟨hCont.intervalIntegrable 0 (min 1 t), hCont.intervalIntegrable (min 1 t) t⟩
  have hTruncViable : ∀ t : ℝ, 0 ≤ t →
      (5 : ℝ) + Real.exp (-1) ≤
        apparentReserveCont 10 (fun _ => 1) (fun _ => 1) t -
          truncatedEchoCont (expKernelCont 1 1) (fun _ => 1) 1 t := by
    intro t ht
    have hApp : apparentReserveCont 10 (fun _ => 1) (fun _ => 1) t = 10 := by
      unfold apparentReserveCont apparentNetBalanceCont
      simp
    have hTruncLe : truncatedEchoCont (expKernelCont 1 1) (fun _ => 1) 1 t ≤ 1 := by
      unfold truncatedEchoCont
      dsimp only
      have hEq := expKernelCont_tail_integral_eq (K₀ := 1) (lam := 1) (dMax := 1) one_pos 0 (min 1 t)
      rw [mul_zero, Real.exp_zero] at hEq
      rw [hEq]
      have hExpPos : 0 < Real.exp (-1 * min 1 t) := Real.exp_pos _
      linarith
    have hExpLt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hExpGfp := expKernelCont_safe_window_in_gfp_and_viability
    (K₀ := 1) (lam := 1) (dMax := 1) (margin := Real.exp (-1)) (init := 10) (floor := 5) (W := 1)
    (s := fun _ => 1) (d := fun _ => 1)
    one_pos one_pos one_pos (Real.exp_pos _) zero_le_one hWExact.le
    (fun _ => le_rfl) hIntPiece hTruncViable
  have hPowBreach := powerLaw_collapse_breaches_gfp_and_viability
    (init := 10) (floor := 5) (c := 1) (α := 1 / 2) (d₀ := 1)
    (s := fun _ => 1) (d := fun _ => 1)
    (by norm_num) one_pos (by norm_num) (by norm_num) one_pos
    (fun _ => rfl) (fun _ => le_rfl) continuous_const
  exact {
    exp_safe_window_exact := hWExact
    exp_safe_in_gfp := fun t ht => (hExpGfp.2.2 t ht).1
    exp_safe_in_viability_kernel := fun t ht => (hExpGfp.2.2 t ht).2
    power_law_breaches_gfp := hPowBreach.1
    power_law_any_window_fiber_split :=
      continuousTime_volterra_branching_master_witness.cont_nonMarkovian_fiber_split
  }

/-! ## Section 3: Microscopic Markov Nucleation -> `ClosedCapture` Escape & Pocket Viability -/

/-- Whenever the microscopic living temperature window `(β_min, β_max)` holds at `β = 1 / ε`
with `((N : ℝ) + 1) ^ 2 * p_nuc < 1`, the continuous CNT noise floors satisfy
`nucleationNoiseFloor ΔF_fwd p_nuc ≤ 1 / livingTempCeiling N ΔF_fwd p_nuc` and
`1 / livingTempFloor ΔF_rev p_disrupt = disruptionNoiseCeiling ΔF_rev p_disrupt`,
so every temperature in `(β_min, β_max)` lands inside `ContinuousStochasticNucleation`'s
two-sided living noise window (`living_noise_window_iff`). -/
theorem micro_temp_window_implies_cnt_living_noise_window
    {N : ℕ} {ΔF_fwd ΔF_rev p_nuc p_disrupt ε : ℝ}
    (hFwdPos : 0 < ΔF_fwd) (hRevPos : 0 < ΔF_rev)
    (hpn0 : 0 < p_nuc) (hpnSmall : ((N : ℝ) + 1) ^ 2 * p_nuc < 1)
    (hpd0 : 0 < p_disrupt) (hpd1 : p_disrupt < 1) (hε : 0 < ε)
    (hLow : livingTempFloor ΔF_rev p_disrupt < 1 / ε)
    (hHigh : 1 / ε < livingTempCeiling N ΔF_fwd p_nuc) :
    (nucleationNoiseFloor ΔF_fwd p_nuc < ε ∧
      ε < disruptionNoiseCeiling ΔF_rev p_disrupt) ∧
    (p_nuc < arrheniusRate ΔF_fwd ε ∧ arrheniusRate ΔF_rev ε < p_disrupt) := by
  have hPolyGe : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    nlinarith
  have hpn1 : p_nuc < 1 := by nlinarith
  have hProdPos : 0 < ((N : ℝ) + 1) ^ 2 * p_nuc := by positivity
  have hLogLe : Real.log p_nuc ≤ Real.log (((N : ℝ) + 1) ^ 2 * p_nuc) :=
    Real.log_le_log hpn0 (by nlinarith)
  have hNegLogPosCeil : 0 < -Real.log (((N : ℝ) + 1) ^ 2 * p_nuc) :=
    neg_pos.mpr (Real.log_neg hProdPos hpnSmall)
  have hNegLogLe : -Real.log (((N : ℝ) + 1) ^ 2 * p_nuc) ≤ -Real.log p_nuc := by linarith
  have hCeilPos : 0 < livingTempCeiling N ΔF_fwd p_nuc :=
    div_pos hNegLogPosCeil hFwdPos
  have hFloorPos : 0 < livingTempFloor ΔF_rev p_disrupt :=
    livingTempFloor_pos hRevPos hpd0 hpd1
  have hNoiseWin := (living_temp_window_iff_noise_window hε hFloorPos hCeilPos).mp ⟨hLow, hHigh⟩
  have hFloorEq : 1 / livingTempFloor ΔF_rev p_disrupt = disruptionNoiseCeiling ΔF_rev p_disrupt := by
    unfold livingTempFloor disruptionNoiseCeiling
    rw [one_div_div]
  have hNucFloorLe : nucleationNoiseFloor ΔF_fwd p_nuc ≤ 1 / livingTempCeiling N ΔF_fwd p_nuc := by
    unfold nucleationNoiseFloor livingTempCeiling
    rw [one_div_div]
    exact div_le_div_of_nonneg_left hFwdPos.le hNegLogPosCeil hNegLogLe
  have hMinLt : nucleationNoiseFloor ΔF_fwd p_nuc < ε := lt_of_le_of_lt hNucFloorLe hNoiseWin.1
  have hMaxGt : ε < disruptionNoiseCeiling ΔF_rev p_disrupt := hFloorEq ▸ hNoiseWin.2
  exact ⟨⟨hMinLt, hMaxGt⟩, (living_noise_window_iff hpn0 hpn1 hpd0 hpd1 hε).mpr ⟨hMinLt, hMaxGt⟩⟩

/-- **Membrane Tension Reduction Unlocks Both Microscopic & Macroscopic Living Windows:**
Reducing surface tension `σ₂ < σ₁` lowers `ΔF*(σ₂) < ΔF*(σ₁)`, raising the microscopic
living temperature ceiling `livingTempCeiling N ΔF*(σ₁) p_nuc < livingTempCeiling N ΔF*(σ₂) p_nuc`
and unlocking the CNT living noise window whenever `σ₂` enters the living window. -/
theorem membrane_reduction_bridges_micro_and_cnt_windows
    {d N : ℕ} {σ₁ σ₂ Δf ΔF_rev p_nuc p_disrupt ε : ℝ}
    (hd : 2 ≤ d) (hσ₂ : 0 < σ₂) (hσLt : σ₂ < σ₁) (hΔf : 0 < Δf) (hRevPos : 0 < ΔF_rev)
    (hpn0 : 0 < p_nuc) (hpnSmall : ((N : ℝ) + 1) ^ 2 * p_nuc < 1)
    (hpd0 : 0 < p_disrupt) (hpd1 : p_disrupt < 1) (hε : 0 < ε)
    (hLow : livingTempFloor ΔF_rev p_disrupt < 1 / ε)
    (hHigh2 : 1 / ε < livingTempCeiling N (barrierHeight d σ₂ Δf) p_nuc) :
    barrierHeight d σ₂ Δf < barrierHeight d σ₁ Δf ∧
    livingTempCeiling N (barrierHeight d σ₁ Δf) p_nuc <
      livingTempCeiling N (barrierHeight d σ₂ Δf) p_nuc ∧
    p_nuc < arrheniusRate (barrierHeight d σ₂ Δf) ε ∧
    arrheniusRate ΔF_rev ε < p_disrupt := by
  have hBar2Pos : 0 < barrierHeight d σ₂ Δf := barrierHeight_pos hd hσ₂ hΔf
  have hBarLt : barrierHeight d σ₂ Δf < barrierHeight d σ₁ Δf :=
    membrane_tension_reduction_lowers_barrier hd hσ₂ hΔf hσLt
  have hProdPos : 0 < ((N : ℝ) + 1) ^ 2 * p_nuc := by positivity
  have hNegLogPos : 0 < -Real.log (((N : ℝ) + 1) ^ 2 * p_nuc) :=
    neg_pos.mpr (Real.log_neg hProdPos hpnSmall)
  have hCeilLt :
      livingTempCeiling N (barrierHeight d σ₁ Δf) p_nuc <
        livingTempCeiling N (barrierHeight d σ₂ Δf) p_nuc := by
    unfold livingTempCeiling
    exact div_lt_div_of_pos_left hNegLogPos hBar2Pos hBarLt
  have hWin := (micro_temp_window_implies_cnt_living_noise_window
    hBar2Pos hRevPos hpn0 hpnSmall hpd0 hpd1 hε hLow hHigh2).2
  exact ⟨hBarLt, hCeilLt, hWin.1, hWin.2⟩

/-- Loss-channel readout triggered when accrued loss `p.2` clears a microscopic threshold `N_loss`
(calibrated against microscopic reverse survival `microEscapeRate β (reversedPotential U) < p_disrupt`
and forward nucleation clearance `p_nuc < microEscapeRate β U`). -/
def microTriggeredLossRead
    {A : Type} (hBlind : A → CarrierCounts → CarrierCounts)
    (hOpen : CarrierCounts) (N_loss : ℕ) (clearOk : Bool)
    (p : A × ℕ) (g : CarrierCounts) : CarrierCounts :=
  if clearOk then (if N_loss ≤ p.2 then hOpen else hBlind p.1 g) else hBlind p.1 g

/-- **Self-Sealing Blind Lock vs. Microscopic-Threshold `ClosedCapture` Escape:**
1. When the readout ignores the beyond-share loss (`clearOk = false`, e.g. frozen below threshold
   `β ≥ frozenTempThreshold ΔF_fwd p_nuc`), the `Unread` joined loop remains permanently
   `RuleCapture.Locked` (`ClosedCapture.lock_outlives_loss`) while loss accrues `b + t`.
2. When microscopic metastable clearance holds (`p_nuc < microEscapeRate β U` and
   `microEscapeRate β (reversedPotential U) < p_disrupt`) and opens loss-channel readout
   (`clearOk = true` with `¬ favours hOpen`), once accrued loss crosses `N_loss`,
   `ClosedCapture.turned_by_loss` breaks the capture lock at `r + 1`. -/
theorem markov_nucleation_breaks_closed_capture_lock
    {N : ℕ} {U : Fin (N + 1) → ℝ} {β ΔF_fwd ΔF_rev p_nuc p_disrupt : ℝ}
    (hN : 0 < N) (hFwdPos : 0 < ΔF_fwd) (hRevPos : 0 < ΔF_rev)
    (hpn0 : 0 < p_nuc) (hpn1 : p_nuc < 1) (hpd0 : 0 < p_disrupt) (hpd1 : p_disrupt < 1)
    {mFwd : Fin N} {kFwd : Fin (N + 1)} (hkFwd : kFwd.val ≤ mFwd.val)
    (hFwdLow : ΔF_fwd ≤ U mFwd.castSucc - U kFwd)
    (hFwdHigh : ∀ (m : Fin N) (k : Fin (N + 1)), k.val ≤ m.val → U m.castSucc - U k ≤ ΔF_fwd)
    {mRev : Fin N} {kRev : Fin (N + 1)} (hkRev : kRev.val ≤ mRev.val)
    (hRevLow : ΔF_rev ≤ reversedPotential U mRev.castSucc - reversedPotential U kRev)
    (hLow : livingTempFloor ΔF_rev p_disrupt < β)
    (hHigh : β < livingTempCeiling N ΔF_fwd p_nuc)
    {β_freeze : ℝ} (hFreeze : frozenTempThreshold ΔF_fwd p_nuc ≤ β_freeze)
    {fA : CarrierCounts → CarrierCounts → CarrierCounts}
    {fB : CarrierCounts × ℕ → CarrierCounts → ℕ}
    {hA : CarrierCounts → CarrierCounts → CarrierCounts}
    (hRaises : RuleCapture.Raises CarrierCounts.order CarrierCounts.favours fA)
    (hMono : RuleCapture.ReadsShare CarrierCounts.order CarrierCounts.order hA)
    (hAccrues : ClosedCapture.Accrues fB)
    {a : CarrierCounts} {b : ℕ} {g : CarrierCounts}
    (hLocked : RuleCapture.Locked CarrierCounts.order CarrierCounts.favours hA (a, g))
    {N_loss : ℕ} {hOpen : CarrierCounts} (hDisfav : ¬ CarrierCounts.favours hOpen)
    {reads : ℕ → Bool} {r : ℕ} (hReadAt : reads r = true) (hPast : N_loss ≤ b + r) :
    (microEscapeRate β_freeze U ≤ p_nuc ∧
      ∀ t : ℕ,
        b + t ≤ (Pace.paced (ClosedCapture.join fA fB)
          (microTriggeredLossRead hA hOpen N_loss false) reads ((a, b), g) t).1.2 ∧
        RuleCapture.Locked CarrierCounts.order CarrierCounts.favours hA
          ((Pace.paced (ClosedCapture.join fA fB)
              (microTriggeredLossRead hA hOpen N_loss false) reads ((a, b), g) t).1.1,
           (Pace.paced (ClosedCapture.join fA fB)
              (microTriggeredLossRead hA hOpen N_loss false) reads ((a, b), g) t).2)) ∧
    (p_nuc < microEscapeRate β U ∧
      microEscapeRate β (reversedPotential U) < p_disrupt ∧
      ¬ CarrierCounts.favours
        (Pace.paced (ClosedCapture.join fA fB)
          (microTriggeredLossRead hA hOpen N_loss true) reads ((a, b), g) (r + 1)).2) := by
  have hTrap := frozen_wall_escape_trapped hFwdPos hpn0 hpn1 hkFwd hFwdLow hFreeze
  have hWin := living_temp_window_sufficient hFwdPos hRevPos hpn0 hpd0 hpd1 hN
    hFwdHigh hkRev hRevLow hLow hHigh
  have hBlindEq : microTriggeredLossRead hA hOpen N_loss false = ClosedCapture.joinRead hA := by
    funext p g'
    rfl
  have hBlindLock : ∀ t : ℕ,
      b + t ≤ (Pace.paced (ClosedCapture.join fA fB)
        (microTriggeredLossRead hA hOpen N_loss false) reads ((a, b), g) t).1.2 ∧
      RuleCapture.Locked CarrierCounts.order CarrierCounts.favours hA
        ((Pace.paced (ClosedCapture.join fA fB)
            (microTriggeredLossRead hA hOpen N_loss false) reads ((a, b), g) t).1.1,
         (Pace.paced (ClosedCapture.join fA fB)
            (microTriggeredLossRead hA hOpen N_loss false) reads ((a, b), g) t).2) := by
    intro t
    rw [hBlindEq]
    have hOut := ClosedCapture.lock_outlives_loss (b := b) (reads := reads) hRaises hMono
      (fun hLe hFav => CarrierCounts.upper hLe hFav) hAccrues hLocked t
    exact ⟨hOut.1, hOut.2.1⟩
  have hTurns : ∀ (p : CarrierCounts × ℕ) (g' : CarrierCounts),
      N_loss ≤ p.2 → ¬ CarrierCounts.favours (microTriggeredLossRead hA hOpen N_loss true p g') := by
    intro p g' hLe
    unfold microTriggeredLossRead
    rw [if_pos rfl, if_pos hLe]
    exact hDisfav
  have hEsc := ClosedCapture.turned_by_loss (fA := fA) (a := a) (g := g)
    hAccrues hTurns hReadAt hPast
  exact ⟨⟨hTrap, hBlindLock⟩, ⟨hWin.2.1, hWin.2.2, hEsc⟩⟩

/-- Semipermeable local nucleation pocket state combining mass, reserve, outer boundary shield,
and inner airgap shield against `ClosedCapture` inward capture. -/
structure SemipermeablePocketState where
  localMass : ℕ
  pocketReserve : ℕ
  outerShield : Bool
  innerAirgap : Bool
  captureShare : CarrierCounts
  captureRule : CarrierCounts

/-- One-step deterministic transition of a semipermeable pocket parameterized by microscopic
metastable clearance (`nucleates : Bool` for `p_nuc < microEscapeRate β U` and `retains : Bool` for
`microEscapeRate β (reversedPotential U) < p_disrupt`). -/
def pocketStep (rMin : ℕ) (nucleates retains : Bool)
    (s : SemipermeablePocketState) : SemipermeablePocketState :=
  let viable := s.outerShield && s.innerAirgap && decide (rMin ≤ s.pocketReserve) && nucleates && retains
  { localMass := if viable then s.localMass + 1 else s.localMass
    pocketReserve := if s.outerShield && !decide (s.pocketReserve < rMin)
      then s.pocketReserve else s.pocketReserve - 1
    outerShield := s.outerShield
    innerAirgap := s.innerAirgap
    captureShare := if s.innerAirgap then s.captureShare
      else CarrierCounts.select s.captureShare s.captureRule
    captureRule := if s.innerAirgap then s.captureRule else CarrierCounts.hi }

/-- Deterministic `Generative.Process` for `pocketStep`. -/
def pocketProcess (rMin : ℕ) (nucleates retains : Bool) :
    _root_.Generative.Process SemipermeablePocketState Unit where
  step s _ s' := s' = pocketStep rMin nucleates retains s

/-- Iterated `t`-step orbit of `pocketStep`. -/
def pocketOrbit (rMin : ℕ) (nucleates retains : Bool)
    (s₀ : SemipermeablePocketState) : ℕ → SemipermeablePocketState
  | 0 => s₀
  | t + 1 => pocketStep rMin nucleates retains (pocketOrbit rMin nucleates retains s₀ t)

theorem pocketOrbit_innerAirgap_false (rMin : ℕ) (nucleates retains : Bool)
    (s₀ : SemipermeablePocketState) (hFalse : s₀.innerAirgap = false) :
    ∀ t : ℕ, (pocketOrbit rMin nucleates retains s₀ t).innerAirgap = false
  | 0 => hFalse
  | t + 1 => by
    unfold pocketOrbit pocketStep
    exact pocketOrbit_innerAirgap_false rMin nucleates retains s₀ hFalse t

/-- **Semipermeable Pocket `Viability.Kernel` & Mass Compounding from Microscopic Window:**
When `β` lies inside the microscopic living temperature window `(β_min, β_max)` (so `nucleates = true`
and `retains = true`), and both `outerShield = true` and `innerAirgap = true` hold with
`floor ≤ rMin ≤ s₀.pocketReserve`:
1. `s₀` lies inside `Becoming.Viability.Kernel` and `Becoming.Kernel.Modal.Gfp` for reserve
   viability and capture-free `captureShare` / `captureRule` invariance;
2. `localMass` compounds strictly above `kCrit` within `kCrit` steps;
3. Breaching `innerAirgap = false` locks the unshielded capture sub-loop under `ClosedCapture` and
   stalls `localMass` permanently. -/
theorem markov_pocket_viability_and_backflow_dichotomy
    {N : ℕ} {U : Fin (N + 1) → ℝ} {β ΔF_fwd ΔF_rev p_nuc p_disrupt : ℝ}
    (hN : 0 < N) (hFwdPos : 0 < ΔF_fwd) (hRevPos : 0 < ΔF_rev)
    (hpn0 : 0 < p_nuc) (hpd0 : 0 < p_disrupt) (hpd1 : p_disrupt < 1)
    (hFwdHigh : ∀ (m : Fin N) (k : Fin (N + 1)), k.val ≤ m.val → U m.castSucc - U k ≤ ΔF_fwd)
    {mRev : Fin N} {kRev : Fin (N + 1)} (hkRev : kRev.val ≤ mRev.val)
    (hRevLow : ΔF_rev ≤ reversedPotential U mRev.castSucc - reversedPotential U kRev)
    (hLow : livingTempFloor ΔF_rev p_disrupt < β)
    (hHigh : β < livingTempCeiling N ΔF_fwd p_nuc)
    (floor rMin kCrit : ℕ) (hFl : floor ≤ rMin) (s₀ : SemipermeablePocketState)
    (hOuter : s₀.outerShield = true) (hInner : s₀.innerAirgap = true)
    (hRes : rMin ≤ s₀.pocketReserve) :
    (p_nuc < microEscapeRate β U ∧
      microEscapeRate β (reversedPotential U) < p_disrupt) ∧
    Becoming.Viability.Kernel (pocketProcess rMin true true)
      (fun s => floor ≤ s.pocketReserve ∧ s.captureShare = s₀.captureShare ∧
        s.captureRule = s₀.captureRule) s₀ ∧
    Gfp (guardBoxOp (procStepRel (pocketProcess rMin true true))
      (fun s => floor ≤ s.pocketReserve ∧ s.captureShare = s₀.captureShare ∧
        s.captureRule = s₀.captureRule)) s₀ ∧
    (kCrit ≤ (pocketOrbit rMin true true s₀ kCrit).localMass) ∧
    (∀ t : ℕ, (pocketOrbit rMin true true { s₀ with innerAirgap := false } t).localMass =
      s₀.localMass) := by
  have hWin := living_temp_window_sufficient hFwdPos hRevPos hpn0 hpd0 hpd1 hN
    hFwdHigh hkRev hRevLow hLow hHigh
  let inv : SemipermeablePocketState → Prop := fun s =>
    s.outerShield = true ∧ s.innerAirgap = true ∧ rMin ≤ s.pocketReserve ∧
    s.captureShare = s₀.captureShare ∧ s.captureRule = s₀.captureRule
  have hStepInv : ∀ s, inv s → inv (pocketStep rMin true true s) := by
    intro s ⟨ho, hi, hr, hcs, hcr⟩
    have hNotLt : ¬ s.pocketReserve < rMin := Nat.not_lt.mpr hr
    unfold pocketStep
    dsimp [inv]
    simp [ho, hi, hNotLt, hr, hcs, hcr]
  have hCert : Becoming.Viability.Certificate (pocketProcess rMin true true)
      (fun s => floor ≤ s.pocketReserve ∧ s.captureShare = s₀.captureShare ∧
        s.captureRule = s₀.captureRule) inv := by
    refine ⟨fun _ ⟨_, _, hr, hcs, hcr⟩ => ⟨Nat.le_trans hFl hr, hcs, hcr⟩, ?_⟩
    intro s _ s' hStep hs
    rw [hStep]
    exact hStepInv s hs
  have hKern : Becoming.Viability.Kernel (pocketProcess rMin true true)
      (fun s => floor ≤ s.pocketReserve ∧ s.captureShare = s₀.captureShare ∧
        s.captureRule = s₀.captureRule) s₀ :=
    hCert.kernel ⟨hOuter, hInner, hRes, rfl, rfl⟩
  have hGfp : Gfp (guardBoxOp (procStepRel (pocketProcess rMin true true))
      (fun s => floor ≤ s.pocketReserve ∧ s.captureShare = s₀.captureShare ∧
        s.captureRule = s₀.captureRule)) s₀ :=
    Becoming.Viability.kernel_iff_gfp.mp hKern
  have hMassGrow : ∀ t : ℕ,
      inv (pocketOrbit rMin true true s₀ t) ∧
      s₀.localMass + t ≤ (pocketOrbit rMin true true s₀ t).localMass := by
    intro t
    induction t with
    | zero => exact ⟨⟨hOuter, hInner, hRes, rfl, rfl⟩, Nat.le_refl _⟩
    | succ k ih =>
      have hInvNext := hStepInv _ ih.1
      have hM : (pocketOrbit rMin true true s₀ (k + 1)).localMass =
          (pocketOrbit rMin true true s₀ k).localMass + 1 := by
        change (pocketStep rMin true true (pocketOrbit rMin true true s₀ k)).localMass =
          (pocketOrbit rMin true true s₀ k).localMass + 1
        unfold pocketStep
        simp [ih.1.1, ih.1.2.1, ih.1.2.2.1]
      refine ⟨hInvNext, ?_⟩
      rw [hM, ← Nat.add_assoc]
      exact Nat.succ_le_succ ih.2
  have hComp : kCrit ≤ (pocketOrbit rMin true true s₀ kCrit).localMass :=
    Nat.le_trans (Nat.le_add_left kCrit s₀.localMass) (hMassGrow kCrit).2
  have hBackflowStall : ∀ t : ℕ,
      (pocketOrbit rMin true true { s₀ with innerAirgap := false } t).localMass =
        s₀.localMass := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      have hInF := pocketOrbit_innerAirgap_false rMin true true
        { s₀ with innerAirgap := false } rfl k
      unfold pocketOrbit pocketStep
      simp [hInF, ih]
  exact ⟨⟨hWin.2.1, hWin.2.2⟩, hKern, hGfp, hComp, hBackflowStall⟩

/-- Named Prop-witness (`Gate 3b`) unifying the microscopic Markov -> `ClosedCapture` escape &
pocket `Viability.Kernel` bridge on `concretePotentialN2`. -/
structure MarkovClosedCaptureEscapeWitness : Prop where
  micro_to_cnt_window :
    (nucleationNoiseFloor 1 (Real.exp (-8)) < (1 / 3 : ℝ) ∧
      (1 / 3 : ℝ) < disruptionNoiseCeiling 2 (Real.exp (-4))) ∧
    (Real.exp (-8) < arrheniusRate 1 (1 / 3) ∧ arrheniusRate 2 (1 / 3) < Real.exp (-4))
  closed_capture_blind_stays_locked :
    ∀ t : ℕ,
      t ≤ (ClosedCapture.Beyond.closed t).1.2 ∧
      RuleCapture.Locked CarrierCounts.order CarrierCounts.favours ClosedCapture.Beyond.closedRead
        ((ClosedCapture.Beyond.closed t).1.1, (ClosedCapture.Beyond.closed t).2)
  closed_capture_in_time_turns :
    ∀ k : ℕ,
      RuleCapture.Locked (RuleCapture.reverse CarrierCounts.order) CarrierCounts.disfavours
        (ClosedCapture.Drawn.poolRead CarrierCounts.hi CarrierCounts.lo)
        ((ClosedCapture.Thinned.inTime (1 + (1 + k))).1.1,
         (ClosedCapture.Thinned.inTime (1 + (1 + k))).2)
  micro_threshold_breaks_blind_lock :
    ∀ (r : ℕ), 1 ≤ r →
      ¬ CarrierCounts.favours
        (Pace.paced (ClosedCapture.join CarrierCounts.select ClosedCapture.Beyond.lossStep)
          (microTriggeredLossRead ClosedCapture.Beyond.closedRead CarrierCounts.lo 1 true)
          (fun _ => true) ((CarrierCounts.twoToOne, 0), CarrierCounts.hi) (r + 1)).2
  pocket_kernel_and_backflow_wall :
    Becoming.Viability.Kernel (pocketProcess 4 true true)
      (fun s => 2 ≤ s.pocketReserve ∧ s.captureShare = CarrierCounts.twoToOne ∧
        s.captureRule = CarrierCounts.hi)
      ⟨0, 4, true, true, CarrierCounts.twoToOne, CarrierCounts.hi⟩ ∧
    (3 ≤ (pocketOrbit 4 true true ⟨0, 4, true, true, CarrierCounts.twoToOne, CarrierCounts.hi⟩ 3).localMass) ∧
    (∀ t : ℕ, (pocketOrbit 4 true true
      ⟨0, 4, true, false, CarrierCounts.twoToOne, CarrierCounts.hi⟩ t).localMass = 0)

/-- Concrete `N = 2` (`U = [0, 1, -1]`, `β = 3`, `ε = 1/3`) witness linking microscopic Markov
nucleation to CNT living noise window, `ClosedCapture` escape, and pocket `Viability.Kernel`. -/
theorem concrete_markov_closed_capture_escape_witness :
    MarkovClosedCaptureEscapeWitness := by
  have hFloor : livingTempFloor 2 (Real.exp (-4)) < 3 := by
    unfold livingTempFloor
    rw [Real.log_exp]
    norm_num
  have hLogLt : Real.log (9 : ℝ) < 5 := by
    have h9 : (9 : ℝ) < Real.exp 5 := by linarith [thirty_two_le_exp_five]
    calc Real.log (9 : ℝ) < Real.log (Real.exp 5) := Real.log_lt_log (by norm_num) h9
      _ = 5 := Real.log_exp 5
  have hCeil : 3 < livingTempCeiling 2 1 (Real.exp (-8)) := by
    unfold livingTempCeiling
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    norm_num
    linarith
  have hpnSmall : ((2 : ℝ) + 1) ^ 2 * Real.exp (-8) < 1 := by
    have h9 : ((2 : ℝ) + 1) ^ 2 < Real.exp 5 := by linarith [thirty_two_le_exp_five]
    have hProd : ((2 : ℝ) + 1) ^ 2 * Real.exp (-8) < Real.exp 5 * Real.exp (-8) :=
      mul_lt_mul_of_pos_right h9 (Real.exp_pos _)
    have hExpEq : Real.exp 5 * Real.exp (-8) = Real.exp (-3) := by
      rw [← Real.exp_add]
      norm_num
    have hLt1 : Real.exp (-3) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hCnt := micro_temp_window_implies_cnt_living_noise_window
    (N := 2) (ΔF_fwd := 1) (ΔF_rev := 2) (p_nuc := Real.exp (-8)) (p_disrupt := Real.exp (-4))
    (ε := 1 / 3) one_pos (by norm_num) (Real.exp_pos _) hpnSmall
    (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by norm_num)) (by norm_num)
    (by linarith [hFloor])
    (by linarith [hCeil])
  have hBreak : ∀ (r : ℕ), 1 ≤ r →
      ¬ CarrierCounts.favours
        (Pace.paced (ClosedCapture.join CarrierCounts.select ClosedCapture.Beyond.lossStep)
          (microTriggeredLossRead ClosedCapture.Beyond.closedRead CarrierCounts.lo 1 true)
          (fun _ => true) ((CarrierCounts.twoToOne, 0), CarrierCounts.hi) (r + 1)).2 := by
    intro r hr
    have hM := markov_nucleation_breaks_closed_capture_lock
      (N := 2) (U := concretePotentialN2) (β := 3) (ΔF_fwd := 1) (ΔF_rev := 2)
      (p_nuc := Real.exp (-8)) (p_disrupt := Real.exp (-4))
      (by decide) one_pos (by norm_num) (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by norm_num))
      (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by norm_num))
      (mFwd := ⟨1, by decide⟩) (kFwd := ⟨0, by decide⟩) (by decide)
      concretePotentialN2_fwd_low concretePotentialN2_fwd_high
      (mRev := ⟨1, by decide⟩) (kRev := ⟨0, by decide⟩) (by decide)
      concretePotentialN2_rev_low hFloor hCeil (β_freeze := 9)
      (by unfold frozenTempThreshold; rw [Real.log_exp]; norm_num)
      CarrierCounts.raises (fun _ _ _ _ _ => CarrierCounts.order.refl CarrierCounts.hi)
      (fun _ _ => Nat.le_refl _)
      (show RuleCapture.Locked CarrierCounts.order CarrierCounts.favours
        ClosedCapture.Beyond.closedRead (CarrierCounts.twoToOne, CarrierCounts.hi) from
        ⟨show 1 ≤ 4 by decide, CarrierCounts.order.refl CarrierCounts.hi⟩)
      (N_loss := 1) (hOpen := CarrierCounts.lo) (show ¬ (4 ≤ 1) by decide)
      (b := 0) (reads := fun _ => true) (r := r) rfl (by omega)
    exact hM.2.2.2
  have hPocket := markov_pocket_viability_and_backflow_dichotomy
    (N := 2) (U := concretePotentialN2) (β := 3) (ΔF_fwd := 1) (ΔF_rev := 2)
    (p_nuc := Real.exp (-8)) (p_disrupt := Real.exp (-4))
    (by decide) one_pos (by norm_num) (Real.exp_pos _) (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (by norm_num))
    concretePotentialN2_fwd_high (mRev := ⟨1, by decide⟩) (kRev := ⟨0, by decide⟩) (by decide)
    concretePotentialN2_rev_low hFloor hCeil 2 4 3 (by decide)
    ⟨0, 4, true, true, CarrierCounts.twoToOne, CarrierCounts.hi⟩ rfl rfl (Nat.le_refl 4)
  exact {
    micro_to_cnt_window := hCnt
    closed_capture_blind_stays_locked := fun t =>
      ⟨(ClosedCapture.Beyond.closed_locked t).1, (ClosedCapture.Beyond.closed_locked t).2.1⟩
    closed_capture_in_time_turns := fun k => (ClosedCapture.Thinned.inTime_turned k).1
    micro_threshold_breaks_blind_lock := hBreak
    pocket_kernel_and_backflow_wall := ⟨hPocket.2.1, hPocket.2.2.2.1, hPocket.2.2.2.2⟩
  }

/-! ## Section 4: Master Unification Theorem (`验 ⊭`, `独 ⊭`, & `FirstPrinciplesGrandUnificationWitness`) -/

/-- Unified dynamical parameter bundle combining spectral blanket conductance, continuous-time
exponential Volterra safe window, and microscopic Markov metastable living temperature window. -/
structure FirstPrinciplesDynParams where
  conductanceBound : ℝ
  volterraWindow : ℝ
  volterraSafeMin : ℝ
  microBeta : ℝ
  microBetaFloor : ℝ
  microBetaCeil : ℝ

/-- Unified first-principles dynamical law (`ParamIndep` with respect to `care : Bool` toward
uncoupled outsiders). -/
def firstPrinciplesUnifiedDynamicsLaw (p : FirstPrinciplesDynParams) (_ : Bool) : Prop :=
  0 ≤ p.conductanceBound ∧ p.volterraSafeMin ≤ p.volterraWindow ∧
    p.microBetaFloor < p.microBeta ∧ p.microBeta < p.microBetaCeil

noncomputable def canonicalFirstPrinciplesDyn : FirstPrinciplesDynParams where
  conductanceBound := 1 / 10
  volterraWindow := 1
  volterraSafeMin := minSafeWindowCont 1 1 1 (Real.exp (-1))
  microBeta := 3
  microBetaFloor := livingTempFloor 2 (Real.exp (-4))
  microBetaCeil := livingTempCeiling 2 1 (Real.exp (-8))

theorem canonicalFirstPrinciplesDyn_holds :
    firstPrinciplesUnifiedDynamicsLaw canonicalFirstPrinciplesDyn false := by
  have hW : minSafeWindowCont 1 1 1 (Real.exp (-1)) ≤ 1 :=
    expKernelCont_safe_window_witness.1.le
  have hFloor : livingTempFloor 2 (Real.exp (-4)) < 3 := by
    unfold livingTempFloor
    rw [Real.log_exp]
    norm_num
  have hLogLt : Real.log (9 : ℝ) < 5 := by
    have h9 : (9 : ℝ) < Real.exp 5 := by linarith [thirty_two_le_exp_five]
    calc Real.log (9 : ℝ) < Real.log (Real.exp 5) := Real.log_lt_log (by norm_num) h9
      _ = 5 := Real.log_exp 5
  have hCeil : 3 < livingTempCeiling 2 1 (Real.exp (-8)) := by
    unfold livingTempCeiling
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    norm_num
    linarith
  unfold firstPrinciplesUnifiedDynamicsLaw
  dsimp [canonicalFirstPrinciplesDyn]
  exact ⟨by norm_num, hW, hFloor, hCeil⟩

/-- **`独 ⊭` (`first_principles_unified_evaluative_nonentailment`):**
Simultaneous realization of all three first-principles dynamical bridges is
`Becoming.Kernel.Modal.ParamIndep` of evaluative inclusion `care : Bool`, and by
`ParamIndep.cannot_entail` never entails `Target care := (care = true)`. -/
theorem first_principles_unified_evaluative_nonentailment :
    ∃ (Dyn : Type) (dynLaw : Dyn → Bool → Prop) (d₀ : Dyn) (Target : Bool → Prop),
      ParamIndep dynLaw ∧
        dynLaw d₀ false ∧
        ¬ Target false ∧
        Target true ∧
        ¬ (∀ d' care, dynLaw d' care → Target care) := by
  let Target : Bool → Prop := fun care => care = true
  have hInd : ParamIndep firstPrinciplesUnifiedDynamicsLaw := fun _ _ _ h => h
  have hHold := canonicalFirstPrinciplesDyn_holds
  have hNoEnt := ParamIndep.cannot_entail (law := firstPrinciplesUnifiedDynamicsLaw) hInd
    (Target := Target) (d := canonicalFirstPrinciplesDyn) (v := false) hHold (v₀ := false)
    (show ¬ Target false from Bool.noConfusion)
  exact ⟨FirstPrinciplesDynParams, firstPrinciplesUnifiedDynamicsLaw,
    canonicalFirstPrinciplesDyn, Target, hInd, hHold, Bool.noConfusion, rfl, hNoEnt⟩

/-- **`验 ⊭` (`first_principles_unified_prefix_noncertification`):**
Named Prop bundling finite-prefix non-certification (`Becoming.FinitePrefixFirewall`) across
all three first-principles pillars (spectral kernel prefixes, continuous-time Volterra prefixes,
and microscopic Markov inverse-temperature prefixes). -/
structure FirstPrinciplesPrefixNoncertification (T_nat : ℕ) (T_real : ℝ) : Prop where
  spectral_prefix_noncert :
    ∀ cert : (ℕ → Fin 4 → Fin 4 → ℝ) → Prop,
      Closed (fun a b => kernelPrefix T_nat a = kernelPrefix T_nat b) cert →
      ¬ ((∀ tr, eternalSpectralBlanket twoClusterBlock (1 / 10) tr → cert tr) ∧
          (∀ tr, cert tr → eternalSpectralBlanket twoClusterBlock (1 / 10) tr))
  volterra_prefix_noncert :
    ∀ cert : (ℝ → ℝ × ℝ) → Prop,
      Closed (fun a b => contTracePrefix T_real a = contTracePrefix T_real b) cert →
      ¬ ((∀ tr, eternalVolterraContViable 1 1 (powerLawKernel 1 (1 / 2)) tr → cert tr) ∧
         (∀ tr, cert tr → eternalVolterraContViable 1 1 (powerLawKernel 1 (1 / 2)) tr))
  markov_prefix_noncert :
    ∀ cert : (ℕ → ℝ) → Prop,
      Closed (fun a b => markovTracePrefix T_nat a = markovTracePrefix T_nat b) cert →
      ¬ ((∀ tr, eternalNucleationViable concretePotentialN2 (Real.exp (-8)) (Real.exp (-4)) tr → cert tr) ∧
         (∀ tr, cert tr → eternalNucleationViable concretePotentialN2 (Real.exp (-8)) (Real.exp (-4)) tr))

theorem first_principles_prefix_noncertification_holds (T_nat : ℕ) (T_real : ℝ) :
    FirstPrinciplesPrefixNoncertification T_nat T_real := by
  exact {
    spectral_prefix_noncert := cheeger_bifurcation_finite_prefix_wall T_nat
    volterra_prefix_noncert := (contVolterra_finite_prefix_wall T_real).2
    markov_prefix_noncert :=
      microscopic_markov_concrete_n2_witness.prefix_noncert T_nat
  }

/-- **Grand First-Principles Unification Witness (`FirstPrinciplesGrandUnificationWitness`, `Gate 3b`):**
Unites all three cross-layer bridges (`L2` first principles -> `L0/L1` Core Kernel I) together with
the dual boundaries `验 ⊭` (`FinitePrefixFirewall`) and `独 ⊭` (`ParamIndep.cannot_entail`). -/
structure FirstPrinciplesGrandUnificationWitness (T_nat : ℕ) (T_real : ℝ) : Prop where
  spectral_quotient_bridge : SpectralQuotientBridgeWitness
  volterra_gfp_basin_bridge : VolterraGfpBasinWitness
  markov_closed_capture_bridge : MarkovClosedCaptureEscapeWitness
  cheeger_plasticity_master :
    CheegerPlasticityMasterWitness (Fin 4) uniformKernel twoClusterBlock 2 1 (1 / 2)
  volterra_branching_master : ContinuousTimeVolterraBranchingMasterWitness
  microscopic_markov_master :
    MicroscopicMarkovNucleationWitness 2 concretePotentialN2 1 2 (Real.exp (-8)) (Real.exp (-4)) 3
  prefix_noncertification : FirstPrinciplesPrefixNoncertification T_nat T_real
  evaluative_nonentailment :
    ∃ (Dyn : Type) (dynLaw : Dyn → Bool → Prop) (d₀ : Dyn) (Target : Bool → Prop),
      ParamIndep dynLaw ∧ dynLaw d₀ false ∧ ¬ Target false ∧ Target true ∧
        ¬ (∀ d' care, dynLaw d' care → Target care)

/-- **Master Theorem (`first_principles_grand_unification_master`):**
Constructively inhabits `FirstPrinciplesGrandUnificationWitness T_nat T_real` for every discrete
horizon `T_nat : ℕ` and continuous horizon `T_real : ℝ`. -/
theorem first_principles_grand_unification_master (T_nat : ℕ) (T_real : ℝ) :
    FirstPrinciplesGrandUnificationWitness T_nat T_real where
  spectral_quotient_bridge := fin4_spectral_quotient_bridge_witness
  volterra_gfp_basin_bridge := concrete_volterra_gfp_basin_witness
  markov_closed_capture_bridge := concrete_markov_closed_capture_escape_witness
  cheeger_plasticity_master := fin4_cheeger_and_plasticity_bifurcation_witness
  volterra_branching_master := continuousTime_volterra_branching_master_witness
  microscopic_markov_master := microscopic_markov_concrete_n2_witness
  prefix_noncertification := first_principles_prefix_noncertification_holds T_nat T_real
  evaluative_nonentailment := first_principles_unified_evaluative_nonentailment

end Item12ScopePhaseBoundary.FirstPrinciplesToKernelBridge
