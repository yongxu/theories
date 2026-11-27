import QuantumOperatorLayer.BellBlindness
import QuantumOperatorLayer.IncompatibleObservables
import Becoming.EvaluativeIndependence
import ObservationalFidelity

/-!
# Three-Layer Evaluative Independence Bridge (`EvaluativeFirewallBridge`)

AI-written (27 November 2026). Joins Layer 1 (`Becoming.EvaluativeIndependence`),
Layer 2 (`ObservationalFidelity` and `ℝ`-valued discounting/risk rules), and Layer 3
(`QuantumOperatorLayer.BellBlindness` and `QuantumOperatorLayer.IncompatibleObservables`):

1. **Arbitrary-Factor Real Geometric Myopia (`RealPositiveWeight`, `RealWindowDominated`):**
   - `real_geometric_positive_yet_arbitrarily_myopic`: for ANY multiplier `K > 0`, geometric weights
     `w t := (1 / (K + 2)) ^ t` are strictly positive on `ℝ` for every `t : Nat`, yet weight `1` at
     `t = 0` strictly outweighs `K * ∑_{k = 0}^{N - 1} w (k + 1)` for every finite window `N`.
   - `real_exponential_discounting_positive_yet_myopic`: `K = 1` specialization at rate `1 / 2`
     from `t = 2` onward (`∑ k < N, (1 / 2) ^ (k + 2) < 1 / 2`).
2. **Real Stochastic Risk Reversal & Zero-TV Coupled Blindness (`finDistExpected`, `finDistFloor`):**
   - `real_stochastic_expected_vs_floor_reversal`: bridges `ObservationalFidelity.fairBool` directly onto
     permutation-invariant `TwoOutcomeLottery`, proves `5` vs `3` real expectations and `0 < 3` floors,
     and establishes BOTH non-entailment directions (`risk_attitude_not_entails_both`) even under
     `StrictOrder` and `StochasticDominanceMonotone`.
   - `classical_zero_tv_coupled_value_blind`: instantiates `CoupledValueSystem` on `C2FinState` with
     macro projection `obs := c2FinProj`, proving `tvDist = 0` and `FiberViabilitySplit c2FinProj c2FinViable`
     coexist with identical endogenous value/action trajectories from `c2FinInPhase` and `c2FinAntiPhase`.
3. **Quantum Local-Marginal Coupled Blindness (`quantum_local_marginal_coupled_value_blind`):**
   - Instantiates `CoupledValueSystem` on `DensityState (Fin 2 × Fin 2)` with `obs ρ := partialTraceB ρ.mat`,
     proving trajectory blindness and `quantum_local_marginal_cannot_split_bell_action` (impossible to
     emit opposite `Bool` actions on `bellPhiPlus` vs `bellPhiMinus` at any step `t`) despite
     `traceDist bellPhiPlus bellPhiMinus = 1` and `(bellPhiPlus.mat * bellPhiMinus.mat).trace = 0`.
4. **Genuine Quantum POVM-to-Firewall Join (`quantum_incompatible_povm_and_evaluative_firewall`):**
   - Joins `pauli_xz_no_joint_povm` directly with `Independent.entails_iff_universal` and
     `Independent.cannot_entail` instantiated on physical qubit density states (`DensityState (Fin 2)`)
     and quantum context-indexed valuations (`Bool → DensityState (Fin 2) → Prop`), showing no global
     joint-POVM outcome distribution exists AND physical density constraints leave quantum evaluative
     valuations unentailed.
5. **Complete Cross-Layer Synthesis (`three_layer_evaluative_independence_synthesis`):**
   - Unites every theorem advertised above across `L1`, `L2`, and `L3`.
-/

namespace QuantumOperatorLayer

open scoped BigOperators

/-! ## Section 1: Layer 2 Real Geometric Myopia, Risk-Attitude Reversal, & Zero-TV Coupled Blindness -/

/-- Every discrete time step carries strictly positive real weight. -/
def RealPositiveWeight (w : Nat → ℝ) : Prop :=
  ∀ t : Nat, (0 : ℝ) < w t

/-- Step `0` outweighs `K` times the `N`-step future window starting at `T + 1`. -/
def RealWindowDominated (w : Nat → ℝ) (T N : Nat) (K : ℝ) : Prop :=
  K * (∑ k ∈ Finset.range N, w (T + 1 + k)) < w 0

/-- Exact finite geometric sum formula for `(1 / (K + 2)) ^ (k + 1)`. -/
theorem geometric_tail_bound_of_pos (K : ℝ) (hK : 0 < K) (N : Nat) :
    let r : ℝ := 1 / (K + 2)
    ∑ k ∈ Finset.range N, r ^ (k + 1) = (1 - r ^ N) / (K + 1) := by
  intro r
  have hr1 : 1 - r = (K + 1) * r := by
    dsimp [r]
    field_simp [show K + 2 ≠ 0 by linarith]
    ring
  have hK1 : K + 1 ≠ 0 := by linarith
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    calc (1 - r ^ N) / (K + 1) + r ^ (N + 1)
        = (1 - r ^ N + (K + 1) * r ^ (N + 1)) / (K + 1) := by field_simp [hK1]
      _ = (1 - r ^ N + ((K + 1) * r) * r ^ N) / (K + 1) := by
        rw [pow_succ' r N]
        ring
      _ = (1 - r ^ N + (1 - r) * r ^ N) / (K + 1) := by rw [← hr1]
      _ = (1 - r * r ^ N) / (K + 1) := by ring
      _ = (1 - r ^ (N + 1)) / (K + 1) := by rw [← pow_succ' r N]

/-- **Arbitrary-Factor Real Geometric Myopia (`L2`):**
    For ANY real multiplier `K > 0`, geometric discounting at rate `r = 1 / (K + 2)` assigns
    strictly positive real weight `r ^ t > 0` at EVERY `t : Nat`, yet for every finite future window
    length `N`, `K * ∑_{k = 0}^{N - 1} w (1 + k) < w 0 = 1`. -/
theorem real_geometric_positive_yet_arbitrarily_myopic (K : ℝ) (hK : 0 < K) :
    let w : Nat → ℝ := fun t => (1 / (K + 2)) ^ t
    RealPositiveWeight w ∧ ∀ N : Nat, RealWindowDominated w 0 N K := by
  intro w
  have hrpos : (0 : ℝ) < 1 / (K + 2) := div_pos one_pos (by linarith)
  have hpos : RealPositiveWeight w := fun t => pow_pos hrpos t
  refine ⟨hpos, fun N => ?_⟩
  unfold RealWindowDominated
  change K * (∑ k ∈ Finset.range N, (1 / (K + 2)) ^ (1 + k)) < (1 / (K + 2)) ^ 0
  have hcomm : (∑ k ∈ Finset.range N, (1 / (K + 2)) ^ (1 + k)) =
      ∑ k ∈ Finset.range N, (1 / (K + 2)) ^ (k + 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.add_comm 1 k]
  rw [hcomm, geometric_tail_bound_of_pos K hK N, pow_zero]
  have hrpowPos : 0 < (1 / (K + 2)) ^ N := pow_pos hrpos N
  have hNumLt : 1 - (1 / (K + 2)) ^ N < 1 := by linarith
  have hFracLt : (1 - (1 / (K + 2)) ^ N) / (K + 1) < 1 / (K + 1) :=
    div_lt_div_of_pos_right hNumLt (by linarith)
  have hKLt : K / (K + 1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hMul : K * ((1 - (1 / (K + 2)) ^ N) / (K + 1)) < K * (1 / (K + 1)) :=
    mul_lt_mul_of_pos_left hFracLt hK
  have hEq : K * (1 / (K + 1)) = K / (K + 1) := by ring
  linarith

/-- Exact closed form for the finite geometric tail sum from `t = 2` to `t = N + 1`:
    `∑ k ∈ Finset.range N, (1 / 2) ^ (k + 2) = 1 / 2 - (1 / 2) ^ (N + 1)`. -/
theorem exp_half_tail_sum (N : Nat) :
    ∑ k ∈ Finset.range N, ((1 : ℝ) / 2) ^ (k + 2) =
      (1 : ℝ) / 2 - ((1 : ℝ) / 2) ^ (N + 1) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : ((1 : ℝ) / 2) ^ (N + 2) = ((1 : ℝ) / 2) ^ (N + 1) * ((1 : ℝ) / 2) :=
      pow_succ ((1 : ℝ) / 2) (N + 1)
    rw [hpow]
    ring

/-- **Real Exponential Discounting Positive Yet Myopic (`L2`):**
    Geometric weights `(1 / 2) ^ t` satisfy `RealPositiveWeight` and `RealWindowDominated` at `T = 1`
    and `K = 1` (`∑ k < N, (1 / 2) ^ (k + 2) < 1 / 2`). -/
theorem real_exponential_discounting_positive_yet_myopic :
    RealPositiveWeight (fun t : Nat => ((1 : ℝ) / 2) ^ t) ∧
    (∀ N : Nat, RealWindowDominated (fun t : Nat => ((1 : ℝ) / 2) ^ t) 1 N 1) := by
  have hpos : RealPositiveWeight (fun t : Nat => ((1 : ℝ) / 2) ^ t) :=
    fun t => pow_pos (by norm_num) t
  refine ⟨hpos, fun N => ?_⟩
  unfold RealWindowDominated
  change 1 * (∑ k ∈ Finset.range N, ((1 : ℝ) / 2) ^ (1 + 1 + k)) < ((1 : ℝ) / 2) ^ 0
  have hcomm : (∑ k ∈ Finset.range N, ((1 : ℝ) / 2) ^ (1 + 1 + k)) =
      ∑ k ∈ Finset.range N, ((1 : ℝ) / 2) ^ (k + 2) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    omega
  rw [hcomm, one_mul, exp_half_tail_sum N, pow_zero]
  have hN : 0 < ((1 : ℝ) / 2) ^ (N + 1) := hpos (N + 1)
  linarith

/-- Real-valued expectation of a symmetric `TwoOutcomeLottery` over an arbitrary `FinDist Bool`. -/
noncomputable def finDistExpected (μ : ObservationalFidelity.FinDist Bool)
    (a : Becoming.EvaluativeIndependence.TwoOutcomeLottery) : ℝ :=
  ∑ b : Bool, μ.w b *
    (if b then (Becoming.EvaluativeIndependence.lotteryMax a : ℝ)
     else (Becoming.EvaluativeIndependence.lotteryMin a : ℝ))

/-- Real-valued worst-case floor of a symmetric `TwoOutcomeLottery`. -/
def finDistFloor (a : Becoming.EvaluativeIndependence.TwoOutcomeLottery) : ℝ :=
  (Becoming.EvaluativeIndependence.lotteryMin a : ℝ)

/-- **Real Stochastic Expected vs. Floor Reversal (`L2`):**
    Bridges `ObservationalFidelity.fairBool` directly onto permutation-invariant `TwoOutcomeLottery`
    (`finDistExpected` = `5` vs `3`, `finDistFloor` = `0 < 3`) and establishes BOTH non-entailment
    directions (`risk_attitude_not_entails_both`) even under `StrictOrder` and
    `StochasticDominanceMonotone`. -/
theorem real_stochastic_expected_vs_floor_reversal :
    (Becoming.EvaluativeIndependence.StrictOrder Becoming.EvaluativeIndependence.ExpectedBetter ∧
      Becoming.EvaluativeIndependence.StrictOrder Becoming.EvaluativeIndependence.LexiFloorBetter ∧
      Becoming.EvaluativeIndependence.StochasticDominanceMonotone
        Becoming.EvaluativeIndependence.ExpectedBetter ∧
      Becoming.EvaluativeIndependence.StochasticDominanceMonotone
        Becoming.EvaluativeIndependence.LexiFloorBetter ∧
      Becoming.EvaluativeIndependence.ExpectedBetter
        Becoming.EvaluativeIndependence.riskyLottery
        Becoming.EvaluativeIndependence.safeLottery ∧
      Becoming.EvaluativeIndependence.FloorBetter
        Becoming.EvaluativeIndependence.safeLottery
        Becoming.EvaluativeIndependence.riskyLottery ∧
      Becoming.EvaluativeIndependence.LexiFloorBetter
        Becoming.EvaluativeIndependence.safeLottery
        Becoming.EvaluativeIndependence.riskyLottery) ∧
    (finDistExpected ObservationalFidelity.fairBool Becoming.EvaluativeIndependence.riskyLottery = 5 ∧
      finDistExpected ObservationalFidelity.fairBool Becoming.EvaluativeIndependence.safeLottery = 3 ∧
      finDistFloor Becoming.EvaluativeIndependence.riskyLottery <
        finDistFloor Becoming.EvaluativeIndependence.safeLottery) ∧
    (∀ {D : Type} (law : D → Prop) {d : D},
      law d →
      ¬ (∀ d' (pref : Becoming.EvaluativeIndependence.TwoOutcomeLottery →
            Becoming.EvaluativeIndependence.TwoOutcomeLottery → Prop),
          law d' →
          Becoming.EvaluativeIndependence.StrictOrder pref →
          Becoming.EvaluativeIndependence.StochasticDominanceMonotone pref →
          pref Becoming.EvaluativeIndependence.riskyLottery
            Becoming.EvaluativeIndependence.safeLottery) ∧
      ¬ (∀ d' (pref : Becoming.EvaluativeIndependence.TwoOutcomeLottery →
            Becoming.EvaluativeIndependence.TwoOutcomeLottery → Prop),
          law d' →
          Becoming.EvaluativeIndependence.StrictOrder pref →
          Becoming.EvaluativeIndependence.StochasticDominanceMonotone pref →
          pref Becoming.EvaluativeIndependence.safeLottery
            Becoming.EvaluativeIndependence.riskyLottery)) := by
  have hRev := Becoming.EvaluativeIndependence.stochastic_risk_attitude_reversal
  refine ⟨⟨hRev.1, hRev.2.1, hRev.2.2.1, hRev.2.2.2.1, hRev.2.2.2.2.1, hRev.2.2.2.2.2.1,
      hRev.2.2.2.2.2.2.1⟩, ?_,
    fun {_} law {_} holds => Becoming.EvaluativeIndependence.risk_attitude_not_entails_both holds⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold finDistExpected
    simp [ObservationalFidelity.fairBool, Becoming.EvaluativeIndependence.riskyLottery,
      Becoming.EvaluativeIndependence.lotteryMin, Becoming.EvaluativeIndependence.lotteryMax]
    norm_num
  · unfold finDistExpected
    simp [ObservationalFidelity.fairBool, Becoming.EvaluativeIndependence.safeLottery,
      Becoming.EvaluativeIndependence.lotteryMin, Becoming.EvaluativeIndependence.lotteryMax]
  · unfold finDistFloor
    simp [Becoming.EvaluativeIndependence.riskyLottery, Becoming.EvaluativeIndependence.safeLottery,
      Becoming.EvaluativeIndependence.lotteryMin]

/-- Endogenous coupled value system on classical `ObservationalFidelity.C2FinState` whose
    observation is macro projection `c2FinProj`. -/
def classicalC2MacroSystem {V Act : Type}
    (policy : Bool → V → Act)
    (upd : V → Bool → V)
    (dynStep : ObservationalFidelity.C2FinState → Act → ObservationalFidelity.C2FinState) :
    Becoming.EvaluativeIndependence.CoupledValueSystem
      ObservationalFidelity.C2FinState V Bool Act where
  obs := ObservationalFidelity.c2FinProj
  act s v := policy (ObservationalFidelity.c2FinProj s) v
  update := upd
  step := dynStep

/-- **Classical Zero-TV Coupled-Value Blindness (`L2`):**
    Instantiating `CoupledValueSystem` on `ObservationalFidelity.C2FinState` with `obs := c2FinProj`,
    for ANY `(V, v₀, Act, policy, upd)` and `c2FinProj`-preserving step, the macro-projected Dirac
    laws have `tvDist = 0`, `FiberViabilitySplit c2FinProj c2FinViable` holds, yet the coupled
    endogenous value and action trajectories from `c2FinInPhase` and `c2FinAntiPhase` are identical
    for all `t : Nat`. -/
theorem classical_zero_tv_coupled_value_blind {V Act : Type}
    (v₀ : V)
    (policy : Bool → V → Act)
    (upd : V → Bool → V)
    (dynStep : ObservationalFidelity.C2FinState → Act → ObservationalFidelity.C2FinState)
    (hStep : ∀ s₁ s₂ a,
      ObservationalFidelity.c2FinProj s₁ = ObservationalFidelity.c2FinProj s₂ →
      ObservationalFidelity.c2FinProj (dynStep s₁ a) = ObservationalFidelity.c2FinProj (dynStep s₂ a)) :
    (ObservationalFidelity.tvDist
        (ObservationalFidelity.pushforward ObservationalFidelity.c2FinProj
          (ObservationalFidelity.diracDist ObservationalFidelity.c2FinInPhase))
        (ObservationalFidelity.pushforward ObservationalFidelity.c2FinProj
          (ObservationalFidelity.diracDist ObservationalFidelity.c2FinAntiPhase)) = 0 ∧
      Becoming.OplaxHistory.FiberViabilitySplit
        ObservationalFidelity.c2FinProj ObservationalFidelity.c2FinViable) ∧
    (∀ t : Nat,
      (Becoming.EvaluativeIndependence.coupledOrbit
        (classicalC2MacroSystem policy upd dynStep) ObservationalFidelity.c2FinInPhase v₀ t).2 =
      (Becoming.EvaluativeIndependence.coupledOrbit
        (classicalC2MacroSystem policy upd dynStep) ObservationalFidelity.c2FinAntiPhase v₀ t).2 ∧
      (classicalC2MacroSystem policy upd dynStep).act
        (Becoming.EvaluativeIndependence.coupledOrbit
          (classicalC2MacroSystem policy upd dynStep) ObservationalFidelity.c2FinInPhase v₀ t).1
        (Becoming.EvaluativeIndependence.coupledOrbit
          (classicalC2MacroSystem policy upd dynStep) ObservationalFidelity.c2FinInPhase v₀ t).2 =
      (classicalC2MacroSystem policy upd dynStep).act
        (Becoming.EvaluativeIndependence.coupledOrbit
          (classicalC2MacroSystem policy upd dynStep) ObservationalFidelity.c2FinAntiPhase v₀ t).1
        (Becoming.EvaluativeIndependence.coupledOrbit
          (classicalC2MacroSystem policy upd dynStep) ObservationalFidelity.c2FinAntiPhase v₀ t).2) := by
  have hL2 := ObservationalFidelity.zero_tv_does_not_prevent_fiber_viability_split
  refine ⟨⟨hL2.2.1, hL2.2.2.2.1⟩, fun t => ?_⟩
  have hInit : ObservationalFidelity.c2FinProj ObservationalFidelity.c2FinInPhase =
      ObservationalFidelity.c2FinProj ObservationalFidelity.c2FinAntiPhase := rfl
  have hInv := Becoming.EvaluativeIndependence.coupled_orbit_invariant_beyond_obs
    (classicalC2MacroSystem policy upd dynStep)
    (classicalC2MacroSystem policy upd dynStep)
    (fun s₁ s₂ => ObservationalFidelity.c2FinProj s₁ = ObservationalFidelity.c2FinProj s₂)
    (fun _ _ h => h)
    (fun _ _ v h => by dsimp [classicalC2MacroSystem]; rw [h])
    rfl
    (fun s₁ s₂ a h => hStep s₁ s₂ a h)
    hInit v₀ t
  exact ⟨hInv.2.1, hInv.2.2.2⟩

/-! ## Section 2: Layer 3 Quantum Local-Marginal Coupled Value Blindness & Genuine POVM Join -/

/-- Endogenous coupled value system on bipartite `Fin 2 × Fin 2` density states whose
    observation is subsystem-`A` local marginal `partialTraceB ρ.mat` and whose actions and
    value updates read only that local marginal. -/
noncomputable def quantumLocalMarginalSystem {V Act : Type}
    (policy : Matrix (Fin 2) (Fin 2) ℂ → V → Act)
    (upd : V → Matrix (Fin 2) (Fin 2) ℂ → V)
    (dynStep : DensityState (Fin 2 × Fin 2) → Act → DensityState (Fin 2 × Fin 2)) :
    Becoming.EvaluativeIndependence.CoupledValueSystem
      (DensityState (Fin 2 × Fin 2)) V (Matrix (Fin 2) (Fin 2) ℂ) Act where
  obs ρ := partialTraceB ρ.mat
  act ρ v := policy (partialTraceB ρ.mat) v
  update := upd
  step := dynStep

/-- **Quantum Local-Marginal Coupled-Value Blindness (`L3`):**
    Instantiating `Becoming.EvaluativeIndependence.CoupledValueSystem` on `DensityState (Fin 2 × Fin 2)`
    with `obs ρ := partialTraceB ρ.mat`, for ANY endogenous value type `V`, initial value `v₀`,
    action type `Act`, local policy `policy`, update rule `upd`, and `partialTraceB`-preserving
    transition `dynStep`, the coupled value trajectories and actions from `bellPhiPlus` and
    `bellPhiMinus` coincide for every `t : Nat`, while globally `traceDist bellPhiPlus bellPhiMinus = 1`
    and `(bellPhiPlus.mat * bellPhiMinus.mat).trace = 0`. -/
theorem quantum_local_marginal_coupled_value_blind {V Act : Type}
    (v₀ : V)
    (policy : Matrix (Fin 2) (Fin 2) ℂ → V → Act)
    (upd : V → Matrix (Fin 2) (Fin 2) ℂ → V)
    (dynStep : DensityState (Fin 2 × Fin 2) → Act → DensityState (Fin 2 × Fin 2))
    (hStep : ∀ ρ₁ ρ₂ a, partialTraceB ρ₁.mat = partialTraceB ρ₂.mat →
      partialTraceB (dynStep ρ₁ a).mat = partialTraceB (dynStep ρ₂ a).mat) :
    (∀ t : Nat,
      partialTraceB (Becoming.EvaluativeIndependence.coupledOrbit
        (quantumLocalMarginalSystem policy upd dynStep) bellPhiPlus v₀ t).1.mat =
      partialTraceB (Becoming.EvaluativeIndependence.coupledOrbit
        (quantumLocalMarginalSystem policy upd dynStep) bellPhiMinus v₀ t).1.mat ∧
      (Becoming.EvaluativeIndependence.coupledOrbit
        (quantumLocalMarginalSystem policy upd dynStep) bellPhiPlus v₀ t).2 =
      (Becoming.EvaluativeIndependence.coupledOrbit
        (quantumLocalMarginalSystem policy upd dynStep) bellPhiMinus v₀ t).2 ∧
      (quantumLocalMarginalSystem policy upd dynStep).act
        (Becoming.EvaluativeIndependence.coupledOrbit
          (quantumLocalMarginalSystem policy upd dynStep) bellPhiPlus v₀ t).1
        (Becoming.EvaluativeIndependence.coupledOrbit
          (quantumLocalMarginalSystem policy upd dynStep) bellPhiPlus v₀ t).2 =
      (quantumLocalMarginalSystem policy upd dynStep).act
        (Becoming.EvaluativeIndependence.coupledOrbit
          (quantumLocalMarginalSystem policy upd dynStep) bellPhiMinus v₀ t).1
        (Becoming.EvaluativeIndependence.coupledOrbit
          (quantumLocalMarginalSystem policy upd dynStep) bellPhiMinus v₀ t).2) ∧
    traceDist bellPhiPlus bellPhiMinus = 1 ∧
    (bellPhiPlus.mat * bellPhiMinus.mat).trace = 0 := by
  have hBell := bell_local_marginals_blind_and_global_orthogonal
  have hInit : partialTraceB bellPhiPlus.mat = partialTraceB bellPhiMinus.mat :=
    hBell.2.2.1.trans hBell.2.2.2.1.symm
  refine ⟨fun t => ?_, hBell.2.2.2.2.2.2.2.2.2.2.2.2, hBell.2.2.2.2.2.2.2.2.2.2.1⟩
  have hInv := Becoming.EvaluativeIndependence.coupled_orbit_invariant_beyond_obs
    (quantumLocalMarginalSystem policy upd dynStep)
    (quantumLocalMarginalSystem policy upd dynStep)
    (fun ρ₁ ρ₂ => partialTraceB ρ₁.mat = partialTraceB ρ₂.mat)
    (fun _ _ h => h)
    (fun _ _ v h => by dsimp [quantumLocalMarginalSystem]; rw [h])
    rfl
    (fun ρ₁ ρ₂ a h => hStep ρ₁ ρ₂ a h)
    hInit v₀ t
  exact ⟨hInv.1, hInv.2.1, hInv.2.2.2⟩

/-- Stationary specialization of `quantum_local_marginal_coupled_value_blind` (`dynStep ρ _ := ρ`). -/
theorem quantum_local_marginal_stationary_coupled_value_blind {V Act : Type}
    (v₀ : V)
    (policy : Matrix (Fin 2) (Fin 2) ℂ → V → Act)
    (upd : V → Matrix (Fin 2) (Fin 2) ℂ → V) :
    (∀ t : Nat,
      (Becoming.EvaluativeIndependence.coupledOrbit
        (quantumLocalMarginalSystem policy upd (fun ρ _ => ρ)) bellPhiPlus v₀ t).2 =
      (Becoming.EvaluativeIndependence.coupledOrbit
        (quantumLocalMarginalSystem policy upd (fun ρ _ => ρ)) bellPhiMinus v₀ t).2 ∧
      (quantumLocalMarginalSystem policy upd (fun ρ _ => ρ)).act
        (Becoming.EvaluativeIndependence.coupledOrbit
          (quantumLocalMarginalSystem policy upd (fun ρ _ => ρ)) bellPhiPlus v₀ t).1
        (Becoming.EvaluativeIndependence.coupledOrbit
          (quantumLocalMarginalSystem policy upd (fun ρ _ => ρ)) bellPhiPlus v₀ t).2 =
      (quantumLocalMarginalSystem policy upd (fun ρ _ => ρ)).act
        (Becoming.EvaluativeIndependence.coupledOrbit
          (quantumLocalMarginalSystem policy upd (fun ρ _ => ρ)) bellPhiMinus v₀ t).1
        (Becoming.EvaluativeIndependence.coupledOrbit
          (quantumLocalMarginalSystem policy upd (fun ρ _ => ρ)) bellPhiMinus v₀ t).2) ∧
    traceDist bellPhiPlus bellPhiMinus = 1 ∧
    (bellPhiPlus.mat * bellPhiMinus.mat).trace = 0 := by
  have h := quantum_local_marginal_coupled_value_blind v₀ policy upd (fun ρ _ => ρ)
    (fun _ _ _ hEq => hEq)
  exact ⟨fun t => ⟨(h.1 t).2.1, (h.1 t).2.2⟩, h.2.1, h.2.2⟩

/-- **Quantum Local-Marginal Opposite-Action Impossibility (`L3`):**
    No subsystem-`A` local coupled system can emit opposite boolean protection actions on
    `bellPhiPlus` vs. `bellPhiMinus` at any step `t : Nat` (so any task needing opposite responses to
    these globally orthogonal states cannot be solved locally). -/
theorem quantum_local_marginal_cannot_split_bell_action {V : Type}
    (v₀ : V)
    (policy : Matrix (Fin 2) (Fin 2) ℂ → V → Bool)
    (upd : V → Matrix (Fin 2) (Fin 2) ℂ → V)
    (dynStep : DensityState (Fin 2 × Fin 2) → Bool → DensityState (Fin 2 × Fin 2))
    (hStep : ∀ ρ₁ ρ₂ a, partialTraceB ρ₁.mat = partialTraceB ρ₂.mat →
      partialTraceB (dynStep ρ₁ a).mat = partialTraceB (dynStep ρ₂ a).mat) (t : Nat) :
    ¬ ((quantumLocalMarginalSystem policy upd dynStep).act
          (Becoming.EvaluativeIndependence.coupledOrbit
            (quantumLocalMarginalSystem policy upd dynStep) bellPhiPlus v₀ t).1
          (Becoming.EvaluativeIndependence.coupledOrbit
            (quantumLocalMarginalSystem policy upd dynStep) bellPhiPlus v₀ t).2 = true ∧
       (quantumLocalMarginalSystem policy upd dynStep).act
          (Becoming.EvaluativeIndependence.coupledOrbit
            (quantumLocalMarginalSystem policy upd dynStep) bellPhiMinus v₀ t).1
          (Becoming.EvaluativeIndependence.coupledOrbit
            (quantumLocalMarginalSystem policy upd dynStep) bellPhiMinus v₀ t).2 = false) := by
  intro ⟨hPlus, hMinus⟩
  have hSame := ((quantum_local_marginal_coupled_value_blind v₀ policy upd dynStep hStep).1 t).2.2
  rw [hPlus, hMinus] at hSame
  exact Bool.noConfusion hSame

/-- Physical qubit density-operator law on `DensityState (Fin 2)`. -/
def PhysicalQubitLaw (ρ : DensityState (Fin 2)) : Prop :=
  IsHermitian ρ.mat ∧ IsPosSemidef ρ.mat ∧ ρ.mat.trace = 1

theorem ket0_satisfies_physicalQubitLaw : PhysicalQubitLaw ket0State :=
  ⟨ket0State.isHermitian, ket0State.psd, ket0State.trace_one⟩

/-- **Quantum Incompatible POVM & Evaluative Firewall (`L3`):**
    Genuinely joins operator-algebraic contextuality (`pauli_xz_no_joint_povm`) with
    `Becoming.EvaluativeIndependence.Independent` instantiated directly on qubit `DensityState (Fin 2)`
    and quantum context-indexed valuations `qsig : Bool → DensityState (Fin 2) → Prop`:
    1. Pauli `(Z, X)` admits no global joint POVM `G : Bool × Bool → Matrix (Fin 2) (Fin 2) ℂ`.
    2. For ANY quantum context-indexed evaluative target `Target : (Bool → DensityState (Fin 2) → Prop) → Prop`
       that admits a counter-valuation `q₀`, `PhysicalQubitLaw` leaves `Target` universally
       unentailed (directly instantiating `Independent.entails_iff_universal` and `Independent.cannot_entail`
       on `ket0State`), and context-indexed quantum continuation (`∀ c ρ, qsig c ρ`) cannot be
       derived from `PhysicalQubitLaw`.
    3. Contrasts cleanly with the finite classical `TriangleContext` sheaf obstruction. -/
theorem quantum_incompatible_povm_and_evaluative_firewall :
    (¬ ∃ G : Bool × Bool → Matrix (Fin 2) (Fin 2) ℂ,
        (∀ ab, IsPosSemidef (G ab)) ∧
        G (true, true) + G (true, false) = projZ0 ∧
        G (false, true) + G (false, false) = projZ1 ∧
        G (true, true) + G (false, true) = projXPlus ∧
        G (true, false) + G (false, false) = projXMinus) ∧
    (∀ (Target : (Bool → DensityState (Fin 2) → Prop) → Prop),
        (∀ ρ qsig, PhysicalQubitLaw ρ → Target qsig) ↔ ∀ qsig, Target qsig) ∧
    (¬ ∀ (ρ : DensityState (Fin 2)) (qsig : Bool → DensityState (Fin 2) → Prop),
        PhysicalQubitLaw ρ → ∀ c ρ', qsig c ρ') ∧
    ((∀ c : Becoming.EvaluativeIndependence.TriangleContext,
        ∃ assign : Becoming.EvaluativeIndependence.TriVar → Bool,
          Becoming.EvaluativeIndependence.LocalContextValid c assign) ∧
      ¬ ∃ g : Becoming.EvaluativeIndependence.TriVar → Bool,
        Becoming.EvaluativeIndependence.GlobalSection g) := by
  have ind : Becoming.EvaluativeIndependence.Independent
      (D := DensityState (Fin 2)) (V := Bool → DensityState (Fin 2) → Prop)
      (fun ρ _ => PhysicalQubitLaw ρ) :=
    Becoming.EvaluativeIndependence.independent_of_dynamics PhysicalQubitLaw
  refine ⟨pauli_xz_no_joint_povm, ?_, ?_,
    Becoming.EvaluativeIndependence.triangle_each_context_has_local_section,
    Becoming.EvaluativeIndependence.triangle_no_global_section⟩
  · intro Target
    exact ind.entails_iff_universal
      (d := ket0State) (v := fun _ _ => True) ket0_satisfies_physicalQubitLaw
  · exact ind.cannot_entail
      (Target := fun qsig : Bool → DensityState (Fin 2) → Prop => ∀ c ρ', qsig c ρ')
      (d := ket0State) (v := fun _ _ => True)
      ket0_satisfies_physicalQubitLaw
      (v₀ := fun _ _ => False)
      (fun hall => hall true ket0State)

/-! ## Section 3: Three-Layer Evaluative Independence Synthesis (`L1` / `L2` / `L3`) -/

/-- **Three-Layer Evaluative Independence Synthesis (`L1` / `L2` / `L3`):**
    Unites core theorems across all three formal semantic layers:
    - **Layer 1 (`L1`):** universal parameter independence (`Independent.entails_iff_universal`),
      arbitrary-`(T, N, K)` window-sum myopia (`nonWindowMyopic_not_entails`), both directions of
      mixed-course aggregation (`aggregation_rule_not_entails_both`), constructive six-rung scope
      sweet spot (`rungAffectedVeto`), and `PopulationScopeModel` yield trichotomy (`<` and `>`).
    - **Layer 2 (`L2`):** arbitrary-factor real geometric discounting myopia
      (`real_geometric_positive_yet_arbitrarily_myopic`), classical zero-TV + `FiberViabilitySplit`
      coupled-value blindness on `C2FinState` (`classical_zero_tv_coupled_value_blind`), and both
      directions of real stochastic risk-attitude non-entailment (`real_stochastic_expected_vs_floor_reversal`).
    - **Layer 3 (`L3`):** Bell local-marginal coupled-value blindness and action equality despite
      `traceDist = 1` and orthogonality, Pauli `(Z, X)` joint-POVM impossibility joined to qubit
      `PhysicalQubitLaw` evaluative firewall, and Bell non-separability. -/
theorem three_layer_evaluative_independence_synthesis :
    -- Layer 1: Universal independence, arbitrary-K window myopia, mixed non-entailment, scope sweet spot, & population trichotomy
    ((∀ {D V : Type} (law : D → V → Prop) (Target : V → Prop) {d : D} {v : V},
        Becoming.EvaluativeIndependence.Independent law → law d v →
        ((∀ d' v', law d' v' → Target v') ↔ ∀ v', Target v')) ∧
      (∀ {D Pos F : Type} (law : D → Prop) {d : D} (T N K : Nat), law d →
        ¬ (∀ d' (w : Pos → Nat → F → Nat),
            law d' →
            Becoming.EvaluativeIndependence.PositiveWeight w →
            Becoming.EvaluativeIndependence.NonWindowMyopic w T N K)) ∧
      (∀ {D : Type} (law : D → Prop) {d : D}, law d →
        ¬ (∀ d' (ord : Becoming.EvaluativeIndependence.TwoPartyProfile →
              Becoming.EvaluativeIndependence.TwoPartyProfile → Prop),
            law d' →
            Becoming.EvaluativeIndependence.StrictOrder ord →
            Becoming.EvaluativeIndependence.StrictParetoMonotone ord →
            ord Becoming.EvaluativeIndependence.courseA Becoming.EvaluativeIndependence.courseB) ∧
        ¬ (∀ d' (ord : Becoming.EvaluativeIndependence.TwoPartyProfile →
              Becoming.EvaluativeIndependence.TwoPartyProfile → Prop),
            law d' →
            Becoming.EvaluativeIndependence.StrictOrder ord →
            Becoming.EvaluativeIndependence.StrictParetoMonotone ord →
            ord Becoming.EvaluativeIndependence.courseB Becoming.EvaluativeIndependence.courseA)) ∧
      (∀ {Pos F : Type} (rel_return : F → F → Prop) (center : Pos → F)
          (affected : Pos → Nat → F → Prop),
        (∃ p t f, ¬ Becoming.EvaluativeIndependence.ReachesAlong rel_return (center p) f ∧
          ¬ affected p t f) →
        Becoming.EvaluativeIndependence.ScopeLt
          (Becoming.EvaluativeIndependence.rungAffectedVeto rel_return center affected)
          Becoming.EvaluativeIndependence.rungUnrestricted ∧
        (∀ p t f, affected p t f →
          Becoming.EvaluativeIndependence.rungAffectedVeto rel_return center affected p t f)) ∧
      (∀ m : Becoming.EvaluativeIndependence.PopulationScopeModel,
        (m.wideYield < m.narrowYield ↔ m.mediatedReturn < m.careOutlay) ∧
        (m.narrowYield < m.wideYield ↔ m.careOutlay < m.mediatedReturn))) ∧
    -- Layer 2: Arbitrary-K real geometric myopia, classical zero-TV coupled blindness, & real risk reversals
    ((∀ K : ℝ, 0 < K →
        RealPositiveWeight (fun t : Nat => (1 / (K + 2)) ^ t) ∧
        ∀ N : Nat, RealWindowDominated (fun t : Nat => (1 / (K + 2)) ^ t) 0 N K) ∧
      ((ObservationalFidelity.tvDist
            (ObservationalFidelity.pushforward ObservationalFidelity.c2FinProj
              (ObservationalFidelity.diracDist ObservationalFidelity.c2FinInPhase))
            (ObservationalFidelity.pushforward ObservationalFidelity.c2FinProj
              (ObservationalFidelity.diracDist ObservationalFidelity.c2FinAntiPhase)) = 0 ∧
          Becoming.OplaxHistory.FiberViabilitySplit
            ObservationalFidelity.c2FinProj ObservationalFidelity.c2FinViable) ∧
        (∀ {V Act : Type} (v₀ : V)
          (policy : Bool → V → Act)
          (upd : V → Bool → V)
          (dynStep : ObservationalFidelity.C2FinState → Act → ObservationalFidelity.C2FinState),
          (∀ s₁ s₂ a,
            ObservationalFidelity.c2FinProj s₁ = ObservationalFidelity.c2FinProj s₂ →
            ObservationalFidelity.c2FinProj (dynStep s₁ a) =
              ObservationalFidelity.c2FinProj (dynStep s₂ a)) →
          ∀ t : Nat,
            (Becoming.EvaluativeIndependence.coupledOrbit
              (classicalC2MacroSystem policy upd dynStep)
              ObservationalFidelity.c2FinInPhase v₀ t).2 =
            (Becoming.EvaluativeIndependence.coupledOrbit
              (classicalC2MacroSystem policy upd dynStep)
              ObservationalFidelity.c2FinAntiPhase v₀ t).2 ∧
            (classicalC2MacroSystem policy upd dynStep).act
              (Becoming.EvaluativeIndependence.coupledOrbit
                (classicalC2MacroSystem policy upd dynStep)
                ObservationalFidelity.c2FinInPhase v₀ t).1
              (Becoming.EvaluativeIndependence.coupledOrbit
                (classicalC2MacroSystem policy upd dynStep)
                ObservationalFidelity.c2FinInPhase v₀ t).2 =
            (classicalC2MacroSystem policy upd dynStep).act
              (Becoming.EvaluativeIndependence.coupledOrbit
                (classicalC2MacroSystem policy upd dynStep)
                ObservationalFidelity.c2FinAntiPhase v₀ t).1
              (Becoming.EvaluativeIndependence.coupledOrbit
                (classicalC2MacroSystem policy upd dynStep)
                ObservationalFidelity.c2FinAntiPhase v₀ t).2)) ∧
      (∀ {D : Type} (law : D → Prop) {d : D}, law d →
        ¬ (∀ d' (pref : Becoming.EvaluativeIndependence.TwoOutcomeLottery →
              Becoming.EvaluativeIndependence.TwoOutcomeLottery → Prop),
            law d' →
            Becoming.EvaluativeIndependence.StrictOrder pref →
            Becoming.EvaluativeIndependence.StochasticDominanceMonotone pref →
            pref Becoming.EvaluativeIndependence.riskyLottery
              Becoming.EvaluativeIndependence.safeLottery) ∧
        ¬ (∀ d' (pref : Becoming.EvaluativeIndependence.TwoOutcomeLottery →
              Becoming.EvaluativeIndependence.TwoOutcomeLottery → Prop),
            law d' →
            Becoming.EvaluativeIndependence.StrictOrder pref →
            Becoming.EvaluativeIndependence.StochasticDominanceMonotone pref →
            pref Becoming.EvaluativeIndependence.safeLottery
              Becoming.EvaluativeIndependence.riskyLottery))) ∧
    -- Layer 3: Bell local-marginal coupled blindness, Pauli joint-POVM & qubit firewall, Bell non-separability
    ((∀ {V Act : Type} (v₀ : V)
        (policy : Matrix (Fin 2) (Fin 2) ℂ → V → Act)
        (upd : V → Matrix (Fin 2) (Fin 2) ℂ → V)
        (dynStep : DensityState (Fin 2 × Fin 2) → Act → DensityState (Fin 2 × Fin 2)),
        (∀ ρ₁ ρ₂ a, partialTraceB ρ₁.mat = partialTraceB ρ₂.mat →
          partialTraceB (dynStep ρ₁ a).mat = partialTraceB (dynStep ρ₂ a).mat) →
        (∀ t : Nat,
          (Becoming.EvaluativeIndependence.coupledOrbit
            (quantumLocalMarginalSystem policy upd dynStep) bellPhiPlus v₀ t).2 =
          (Becoming.EvaluativeIndependence.coupledOrbit
            (quantumLocalMarginalSystem policy upd dynStep) bellPhiMinus v₀ t).2 ∧
          (quantumLocalMarginalSystem policy upd dynStep).act
            (Becoming.EvaluativeIndependence.coupledOrbit
              (quantumLocalMarginalSystem policy upd dynStep) bellPhiPlus v₀ t).1
            (Becoming.EvaluativeIndependence.coupledOrbit
              (quantumLocalMarginalSystem policy upd dynStep) bellPhiPlus v₀ t).2 =
          (quantumLocalMarginalSystem policy upd dynStep).act
            (Becoming.EvaluativeIndependence.coupledOrbit
              (quantumLocalMarginalSystem policy upd dynStep) bellPhiMinus v₀ t).1
            (Becoming.EvaluativeIndependence.coupledOrbit
              (quantumLocalMarginalSystem policy upd dynStep) bellPhiMinus v₀ t).2)) ∧
      traceDist bellPhiPlus bellPhiMinus = 1 ∧
      (bellPhiPlus.mat * bellPhiMinus.mat).trace = 0 ∧
      (¬ ∃ G : Bool × Bool → Matrix (Fin 2) (Fin 2) ℂ,
          (∀ ab, IsPosSemidef (G ab)) ∧
          G (true, true) + G (true, false) = projZ0 ∧
          G (false, true) + G (false, false) = projZ1 ∧
          G (true, true) + G (false, true) = projXPlus ∧
          G (true, false) + G (false, false) = projXMinus) ∧
      (¬ ∀ (ρ : DensityState (Fin 2)) (qsig : Bool → DensityState (Fin 2) → Prop),
          PhysicalQubitLaw ρ → ∀ c ρ', qsig c ρ') ∧
      ¬ IsSeparable bellPhiPlus) := by
  have hQ := quantum_incompatible_povm_and_evaluative_firewall
  have hR := real_stochastic_expected_vs_floor_reversal
  refine ⟨⟨fun {_ _} _ _ {_ _} ind holds => ind.entails_iff_universal holds,
    fun {_ _ _} _ {_} T N K holds =>
      Becoming.EvaluativeIndependence.nonWindowMyopic_not_entails holds T N K,
    fun {_} _ {_} holds =>
      Becoming.EvaluativeIndependence.aggregation_rule_not_entails_both holds,
    fun {_ _} rel_return center affected hBy =>
      Becoming.EvaluativeIndependence.affectedVeto_strictly_weaker_yet_blocks_one_way_harm
        rel_return center affected hBy,
    fun m => ⟨m.yield_trichotomy.1, m.yield_trichotomy.2.2⟩⟩,
    ⟨real_geometric_positive_yet_arbitrarily_myopic,
     ⟨(classical_zero_tv_coupled_value_blind () (fun _ _ => ()) (fun _ _ => ())
        (fun s _ => s) (fun _ _ _ h => h)).1,
      fun {_ _} v₀ policy upd dynStep hStep =>
        (classical_zero_tv_coupled_value_blind v₀ policy upd dynStep hStep).2⟩,
     hR.2.2⟩,
    ⟨fun {_ _} v₀ policy upd dynStep hStep t =>
      let h := quantum_local_marginal_coupled_value_blind v₀ policy upd dynStep hStep
      ⟨(h.1 t).2.1, (h.1 t).2.2⟩,
     bell_traceDist_eq_one, bell_trace_mul_zero, hQ.1, hQ.2.2.1, bell_not_separable⟩⟩

end QuantumOperatorLayer
