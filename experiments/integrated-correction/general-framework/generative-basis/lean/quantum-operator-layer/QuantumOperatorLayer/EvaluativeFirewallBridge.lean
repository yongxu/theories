import QuantumOperatorLayer.BellBlindness
import QuantumOperatorLayer.IncompatibleObservables
import Becoming.EvaluativeIndependence
import ObservationalFidelity

/-!
# Cross-Layer Evaluative Independence Bridge (`EvaluativeFirewallBridge`)

AI-written (27 November 2026). Joins Layer 1 (`Becoming.EvaluativeIndependence`),
Layer 2 (`ObservationalFidelity` and `ℝ`-valued discounting/risk rules), and Layer 3
(`QuantumOperatorLayer.BellBlindness` and `QuantumOperatorLayer.IncompatibleObservables`):

1. **Real Geometric Myopia & `Nat`-vs.-`ℝ` Weight Granularity Contrast (`RealPositiveWeight`, `RealWindowDominated`):**
   - `real_geometric_positive_yet_arbitrarily_myopic`: for ANY horizon `T : Nat` and real
     multiplier `K > 0`, geometric weights `w t := (1 / (K + 2)) ^ t` satisfy `RealPositiveWeight`
     on `ℝ` and `RealWindowDominated w T N K` for EVERY finite window length `N` (with explicit
     finite tail bound `(1 - r ^ N) / (K + 1) < 1 / (K + 1)`).
   - `real_myopia_not_entails`: over positive real weights, no satisfiable dynamics-only law entails
     `∃ N, 1 ≤ N ∧ RealNonWindowMyopic w T N K`.
   - `nat_vs_real_weight_myopia_separation`: matched `(T, K)` with `1 ≤ K` weight-granularity
     contrast between `Nat`-valued weights on `Pos → Nat → F → Nat` (`1 ≤ w` forces some `1 ≤ N` to
     break domination) and real geometric weights `(1 / (K + 2)) ^ t` on `Nat → ℝ` (where one
     geometric weighting dominates every `1 ≤ N`).
2. **Real Fair-Coin Stochastic Risk Reversal & Zero-TV Coupled Blindness (`fairLotteryExpected`, `fairLotteryFloor`):**
   - `fairLotteryExpected_lt_iff_expectedBetter`: bridges `ObservationalFidelity.fairBool` expectation
     directly onto `Becoming.EvaluativeIndependence.ExpectedBetter` (`<` iff `<`).
   - `real_stochastic_expected_vs_floor_reversal`: computes `5` vs `3` real expectations and `0 < 3`
     floors on `riskyLottery` vs `safeLottery` and establishes BOTH non-entailment directions under
     `StrictOrder`, `SwapInvariant`, and `StochasticDominanceMonotone`.
   - `classical_zero_tv_coupled_value_blind`: instantiates `CoupledValueSystem` (structurally
     factored through `obs := c2FinProj`) on `C2FinState`, proving `tvDist = 0` and
     `FiberViabilitySplit` coexist with identical value and action orbits from `c2FinInPhase` and
     `c2FinAntiPhase`.
3. **Quantum Local-Marginal Coupled Blindness (`quantum_local_marginal_coupled_value_blind`):**
   - Instantiates `CoupledValueSystem` (structurally factored through `obs ρ := partialTraceB ρ.mat`)
     on `DensityState (Fin 2 × Fin 2)`. Under `hStep` (`dynStep` preserving `partialTraceB` equality
     under common actions), proves trajectory blindness and `quantum_local_marginal_cannot_split_bell_action`
     (neither opposite boolean split `(true, false)` nor `(false, true)` occurs at any step `t`)
     despite `traceDist bellPhiPlus bellPhiMinus = 1` and `(bellPhiPlus.mat * bellPhiMinus.mat).trace = 0`.
4. **Quantum Incompatible-POVM vs. Commuting Classical Contrast & Qubit Firewall (`quantum_incompatible_povm_and_evaluative_firewall`):**
   - For ANY qubit law `law : DensityState (Fin 2) → Prop` satisfied at some state `ρ₀` (`holds : law ρ₀`):
     1) **What breaks under non-commutation:** unrestricted Pauli `(Z, X)` admit no joint PSD POVM
        (`pauli_xz_no_joint_povm`) and `pauliZ` Lüders measurement disturbs `pauliX` on `|+⟩⟨+|`;
     2) **What commutes classically:** classical queries on `FinDist V` commute, admit an exact
        joint Born law, and have non-disturbing Lüders measurement;
     3) **What stays invariant (`Independent`):** `law` entails any target over quantum
        context-indexed valuations `qsig : Bool → DensityState (Fin 2) → Prop` iff `Target` holds
        universally, and leaves unrestricted quantum continuation `(∀ c ρ', qsig c ρ')` unentailed.
5. **Selected Cross-Layer Synthesis (`three_layer_evaluative_independence_synthesis`):**
   - Selected conjunction across `L1`, `L2`, and `L3` (explicitly noting projected sub-conclusions).
-/

namespace QuantumOperatorLayer

open scoped BigOperators

/-! ## Section 1: Real Geometric Myopia, `Nat` vs. `ℝ` Weight Separation, Risk Reversal, & Zero-TV Blindness -/

/-- Every discrete time step carries strictly positive real weight. -/
def RealPositiveWeight (w : Nat → ℝ) : Prop :=
  ∀ t : Nat, (0 : ℝ) < w t

/-- Step `0` outweighs `K` times the `N`-step future window starting at `T + 1`. -/
def RealWindowDominated (w : Nat → ℝ) (T N : Nat) (K : ℝ) : Prop :=
  K * (∑ k ∈ Finset.range N, w (T + 1 + k)) < w 0

/-- Non-window-myopic condition over real-valued weightings. -/
def RealNonWindowMyopic (w : Nat → ℝ) (T N : Nat) (K : ℝ) : Prop :=
  ¬ RealWindowDominated w T N K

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

/-- **Arbitrary-Horizon, Arbitrary-Factor Real Geometric Myopia:**
    For ANY horizon `T : Nat` and ANY real multiplier `K > 0`, geometric discounting at rate
    `r = 1 / (K + 2)` assigns strictly positive real weight `r ^ t > 0` at EVERY `t : Nat`, yet
    ONE single weighting satisfies `RealWindowDominated w T N K` for EVERY finite future window `N`. -/
theorem real_geometric_positive_yet_arbitrarily_myopic (T : Nat) (K : ℝ) (hK : 0 < K) :
    let w : Nat → ℝ := fun t => (1 / (K + 2)) ^ t
    RealPositiveWeight w ∧ ∀ N : Nat, RealWindowDominated w T N K := by
  intro w
  have hrpos : (0 : ℝ) < 1 / (K + 2) := div_pos one_pos (by linarith)
  have hrle1 : (1 / (K + 2) : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hpos : RealPositiveWeight w := fun t => pow_pos hrpos t
  refine ⟨hpos, fun N => ?_⟩
  unfold RealWindowDominated
  change K * (∑ k ∈ Finset.range N, (1 / (K + 2)) ^ (T + 1 + k)) < (1 / (K + 2)) ^ 0
  have hfactor :
      (∑ k ∈ Finset.range N, (1 / (K + 2)) ^ (T + 1 + k)) =
        (1 / (K + 2)) ^ T * ∑ k ∈ Finset.range N, (1 / (K + 2)) ^ (k + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hexp : T + 1 + k = T + (k + 1) := by omega
    rw [hexp, pow_add]
  rw [hfactor, geometric_tail_bound_of_pos K hK N, pow_zero]
  have hrpowT_le1 : (1 / (K + 2)) ^ T ≤ 1 := pow_le_one₀ (le_of_lt hrpos) hrle1
  have hrpowN_le1 : (1 / (K + 2)) ^ N ≤ 1 := pow_le_one₀ (le_of_lt hrpos) hrle1
  have hTailNonneg : 0 ≤ (1 - (1 / (K + 2)) ^ N) / (K + 1) :=
    div_nonneg (by linarith) (by linarith)
  have hMulTail : (1 / (K + 2)) ^ T * ((1 - (1 / (K + 2)) ^ N) / (K + 1)) ≤
      1 * ((1 - (1 / (K + 2)) ^ N) / (K + 1)) :=
    mul_le_mul_of_nonneg_right hrpowT_le1 hTailNonneg
  have hMulLe : K * ((1 / (K + 2)) ^ T * ((1 - (1 / (K + 2)) ^ N) / (K + 1))) ≤
      K * ((1 - (1 / (K + 2)) ^ N) / (K + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hK)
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

/-- Over everywhere-positive real weightings, no satisfiable dynamics-only law entails
    `∃ N : Nat, 1 ≤ N ∧ RealNonWindowMyopic w T N K`. -/
theorem real_myopia_not_entails {D : Type} {law : D → Prop} {d : D} (holds : law d)
    (T : Nat) (K : ℝ) (hK : 0 < K) :
    ¬ (∀ d' (w : Nat → ℝ),
        law d' → RealPositiveWeight w → ∃ N : Nat, 1 ≤ N ∧ RealNonWindowMyopic w T N K) := by
  have ind : Becoming.EvaluativeIndependence.Independent (D := D) (V := Nat → ℝ)
      (fun d' _ => law d') :=
    Becoming.EvaluativeIndependence.independent_of_dynamics law
  have hw := real_geometric_positive_yet_arbitrarily_myopic T K hK
  have fails :
      ¬ (RealPositiveWeight (fun t => (1 / (K + 2)) ^ t) →
          ∃ N : Nat, 1 ≤ N ∧ RealNonWindowMyopic (fun t => (1 / (K + 2)) ^ t) T N K) := by
    intro imp
    rcases imp hw.1 with ⟨N, _, hNonMyopic⟩
    exact hNonMyopic (hw.2 N)
  intro entails
  exact ind.cannot_entail
    (Target := fun w => RealPositiveWeight w →
      ∃ N : Nat, 1 ≤ N ∧ RealNonWindowMyopic w T N K)
    (v := fun t => (1 / (K + 2)) ^ t)
    holds fails (fun d' w h => entails d' w h)

/-- **`Nat`-Weight vs. Real-Geometric-Weight Granularity Contrast (Matched `(T, K)`):**
    For matched `(T, K)` with `1 ≤ K` (and inhabited `p : Pos`, `f : F`):
    - Over `Nat`-valued positive weights on `Pos → Nat → F → Nat` (`1 ≤ w` step-size granularity),
      EVERY positive weighting admits some `1 ≤ N` defeating `WindowDominated w T N K`;
    - Over `ℝ`-valued weights on `Nat → ℝ`, ONE geometric weighting `(1 / ((K : ℝ) + 2)) ^ t`
      satisfies `RealPositiveWeight` and `RealWindowDominated w T N (K : ℝ)` for EVERY `1 ≤ N`. -/
theorem nat_vs_real_weight_myopia_separation {Pos F : Type} (p : Pos) (f : F)
    (T K : Nat) (hK : 1 ≤ K) :
    (∀ w : Pos → Nat → F → Nat,
        Becoming.EvaluativeIndependence.PositiveWeight w →
        ∃ N : Nat, 1 ≤ N ∧ Becoming.EvaluativeIndependence.NonWindowMyopic w T N K) ∧
    (∃ w : Nat → ℝ,
        RealPositiveWeight w ∧
        ∀ N : Nat, 1 ≤ N → RealWindowDominated w T N (K : ℝ)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hw := real_geometric_positive_yet_arbitrarily_myopic T (K : ℝ) hKpos
  exact ⟨fun _ hpos =>
      Becoming.EvaluativeIndependence.nat_positive_weight_has_nonempty_nonWindowMyopic
        p f T K hK hpos,
    ⟨fun t => (1 / ((K : ℝ) + 2)) ^ t, hw.1, fun N _ => hw.2 N⟩⟩

/-- True `fairBool` expected continuation value `(1/2) * a.first + (1/2) * a.second`. -/
noncomputable def fairLotteryExpected (a : Becoming.EvaluativeIndependence.TwoOutcomeLottery) : ℝ :=
  ∑ b : Bool, ObservationalFidelity.fairBool.w b *
    (if b then (a.second : ℝ) else (a.first : ℝ))

/-- Real-valued worst-case floor of a symmetric `TwoOutcomeLottery`. -/
def fairLotteryFloor (a : Becoming.EvaluativeIndependence.TwoOutcomeLottery) : ℝ :=
  (Becoming.EvaluativeIndependence.lotteryMin a : ℝ)

theorem fairLotteryExpected_eq_half_sum (a : Becoming.EvaluativeIndependence.TwoOutcomeLottery) :
    fairLotteryExpected a = ((a.first : ℝ) + (a.second : ℝ)) / 2 := by
  unfold fairLotteryExpected
  simp [ObservationalFidelity.fairBool]
  ring

/-- **L2-to-L1 Risk Expectation Bridge:** comparing `fairLotteryExpected` in `ℝ` under
    `ObservationalFidelity.fairBool` is equivalent to `Becoming.EvaluativeIndependence.ExpectedBetter`. -/
theorem fairLotteryExpected_lt_iff_expectedBetter
    (a b : Becoming.EvaluativeIndependence.TwoOutcomeLottery) :
    fairLotteryExpected b < fairLotteryExpected a ↔
      Becoming.EvaluativeIndependence.ExpectedBetter a b := by
  rw [fairLotteryExpected_eq_half_sum a, fairLotteryExpected_eq_half_sum b]
  unfold Becoming.EvaluativeIndependence.ExpectedBetter Becoming.EvaluativeIndependence.SumBetter
  rw [Becoming.EvaluativeIndependence.lotteryMin_add_lotteryMax a,
    Becoming.EvaluativeIndependence.lotteryMin_add_lotteryMax b]
  constructor
  · intro h
    exact_mod_cast (by linarith : (b.first : ℝ) + (b.second : ℝ) < (a.first : ℝ) + (a.second : ℝ))
  · intro h
    have hr : (b.first : ℝ) + (b.second : ℝ) < (a.first : ℝ) + (a.second : ℝ) := by
      exact_mod_cast h
    linarith

/-- **Real Stochastic Expected vs. Floor Reversal (`L2`):**
    Bridges `ObservationalFidelity.fairBool` (`fairLotteryExpected` = `5` vs `3`, equivalent to
    `ExpectedBetter`) against `fairLotteryFloor` (`0 < 3`) on `riskyLottery` vs `safeLottery`,
    and establishes BOTH non-entailment directions under `StrictOrder`, `SwapInvariant`, and
    `StochasticDominanceMonotone`. -/
theorem real_stochastic_expected_vs_floor_reversal :
    (Becoming.EvaluativeIndependence.StrictOrder Becoming.EvaluativeIndependence.ExpectedBetter ∧
      Becoming.EvaluativeIndependence.StrictOrder Becoming.EvaluativeIndependence.LexiFloorBetter ∧
      Becoming.EvaluativeIndependence.SwapInvariant Becoming.EvaluativeIndependence.ExpectedBetter ∧
      Becoming.EvaluativeIndependence.SwapInvariant Becoming.EvaluativeIndependence.LexiFloorBetter ∧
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
    (fairLotteryExpected Becoming.EvaluativeIndependence.riskyLottery = 5 ∧
      fairLotteryExpected Becoming.EvaluativeIndependence.safeLottery = 3 ∧
      fairLotteryFloor Becoming.EvaluativeIndependence.riskyLottery <
        fairLotteryFloor Becoming.EvaluativeIndependence.safeLottery ∧
      (∀ a b, fairLotteryExpected b < fairLotteryExpected a ↔
        Becoming.EvaluativeIndependence.ExpectedBetter a b)) ∧
    (∀ {D : Type} (law : D → Prop) {d : D},
      law d →
      ¬ (∀ d' (pref : Becoming.EvaluativeIndependence.TwoOutcomeLottery →
            Becoming.EvaluativeIndependence.TwoOutcomeLottery → Prop),
          law d' →
          Becoming.EvaluativeIndependence.StrictOrder pref →
          Becoming.EvaluativeIndependence.SwapInvariant pref →
          Becoming.EvaluativeIndependence.StochasticDominanceMonotone pref →
          pref Becoming.EvaluativeIndependence.riskyLottery
            Becoming.EvaluativeIndependence.safeLottery) ∧
      ¬ (∀ d' (pref : Becoming.EvaluativeIndependence.TwoOutcomeLottery →
            Becoming.EvaluativeIndependence.TwoOutcomeLottery → Prop),
          law d' →
          Becoming.EvaluativeIndependence.StrictOrder pref →
          Becoming.EvaluativeIndependence.SwapInvariant pref →
          Becoming.EvaluativeIndependence.StochasticDominanceMonotone pref →
          pref Becoming.EvaluativeIndependence.safeLottery
            Becoming.EvaluativeIndependence.riskyLottery)) := by
  have hRev := Becoming.EvaluativeIndependence.stochastic_risk_attitude_reversal
  refine ⟨⟨hRev.1, hRev.2.1, hRev.2.2.1, hRev.2.2.2.1, hRev.2.2.2.2.1, hRev.2.2.2.2.2.1,
      hRev.2.2.2.2.2.2.1, hRev.2.2.2.2.2.2.2.1, hRev.2.2.2.2.2.2.2.2.1⟩, ?_,
    fun {_} law {_} holds => Becoming.EvaluativeIndependence.risk_attitude_not_entails_both holds⟩
  refine ⟨?_, ?_, ?_, fairLotteryExpected_lt_iff_expectedBetter⟩
  · rw [fairLotteryExpected_eq_half_sum]
    norm_num [Becoming.EvaluativeIndependence.riskyLottery]
  · rw [fairLotteryExpected_eq_half_sum]
    norm_num [Becoming.EvaluativeIndependence.safeLottery]
  · unfold fairLotteryFloor
    simp [Becoming.EvaluativeIndependence.riskyLottery, Becoming.EvaluativeIndependence.safeLottery,
      Becoming.EvaluativeIndependence.lotteryMin, Becoming.EvaluativeIndependence.pairMin]

/-- Endogenous coupled value system on classical `ObservationalFidelity.C2FinState` whose
    observation is macro projection `c2FinProj` (actions structurally factored via `policy`). -/
def classicalC2MacroSystem {V Act : Type}
    (pol : Bool → V → Act)
    (upd : V → Bool → V)
    (dynStep : ObservationalFidelity.C2FinState → Act → ObservationalFidelity.C2FinState) :
    Becoming.EvaluativeIndependence.CoupledValueSystem
      ObservationalFidelity.C2FinState V Bool Act where
  obs := ObservationalFidelity.c2FinProj
  policy := pol
  update := upd
  step := dynStep

/-- **Classical Zero-TV Coupled-Value Blindness (`L2`):**
    Instantiating `CoupledValueSystem` on `ObservationalFidelity.C2FinState` with `obs := c2FinProj`,
    for ANY `(V, v₀, Act, pol, upd)` and `c2FinProj`-preserving step, `tvDist = 0` and
    `FiberViabilitySplit c2FinProj c2FinViable` coexist with identical coupled endogenous value
    and action trajectories from `c2FinInPhase` and `c2FinAntiPhase` for all `t : Nat`. -/
theorem classical_zero_tv_coupled_value_blind {V Act : Type}
    (v₀ : V)
    (pol : Bool → V → Act)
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
        (classicalC2MacroSystem pol upd dynStep) ObservationalFidelity.c2FinInPhase v₀ t).2 =
      (Becoming.EvaluativeIndependence.coupledOrbit
        (classicalC2MacroSystem pol upd dynStep) ObservationalFidelity.c2FinAntiPhase v₀ t).2 ∧
      (classicalC2MacroSystem pol upd dynStep).act
        (Becoming.EvaluativeIndependence.coupledOrbit
          (classicalC2MacroSystem pol upd dynStep) ObservationalFidelity.c2FinInPhase v₀ t).1
        (Becoming.EvaluativeIndependence.coupledOrbit
          (classicalC2MacroSystem pol upd dynStep) ObservationalFidelity.c2FinInPhase v₀ t).2 =
      (classicalC2MacroSystem pol upd dynStep).act
        (Becoming.EvaluativeIndependence.coupledOrbit
          (classicalC2MacroSystem pol upd dynStep) ObservationalFidelity.c2FinAntiPhase v₀ t).1
        (Becoming.EvaluativeIndependence.coupledOrbit
          (classicalC2MacroSystem pol upd dynStep) ObservationalFidelity.c2FinAntiPhase v₀ t).2) := by
  have hL2 := ObservationalFidelity.zero_tv_does_not_prevent_fiber_viability_split
  refine ⟨⟨hL2.2.1, hL2.2.2.2.1⟩, fun t => ?_⟩
  have hInit : ObservationalFidelity.c2FinProj ObservationalFidelity.c2FinInPhase =
      ObservationalFidelity.c2FinProj ObservationalFidelity.c2FinAntiPhase := rfl
  have hInv := Becoming.EvaluativeIndependence.coupled_orbit_invariant_beyond_obs
    (classicalC2MacroSystem pol upd dynStep)
    (classicalC2MacroSystem pol upd dynStep)
    (fun s₁ s₂ => ObservationalFidelity.c2FinProj s₁ = ObservationalFidelity.c2FinProj s₂)
    (fun _ _ h => h) rfl rfl
    (fun s₁ s₂ a h => hStep s₁ s₂ a h)
    hInit v₀ t
  exact ⟨hInv.2.1, hInv.2.2.2⟩

/-! ## Section 2: Quantum Local-Marginal Blindness & Commuting-vs.-Noncommuting Dual Wall (`L3`) -/

/-- Endogenous coupled value system on bipartite `Fin 2 × Fin 2` density states whose
    observation is subsystem-`A` local marginal `partialTraceB ρ.mat` and whose actions (`policy`)
    and value updates read only that local marginal. -/
noncomputable def quantumLocalMarginalSystem {V Act : Type}
    (pol : Matrix (Fin 2) (Fin 2) ℂ → V → Act)
    (upd : V → Matrix (Fin 2) (Fin 2) ℂ → V)
    (dynStep : DensityState (Fin 2 × Fin 2) → Act → DensityState (Fin 2 × Fin 2)) :
    Becoming.EvaluativeIndependence.CoupledValueSystem
      (DensityState (Fin 2 × Fin 2)) V (Matrix (Fin 2) (Fin 2) ℂ) Act where
  obs ρ := partialTraceB ρ.mat
  policy := pol
  update := upd
  step := dynStep

/-- **Quantum Local-Marginal Coupled-Value Blindness (`L3`):**
    Instantiating `CoupledValueSystem` on `DensityState (Fin 2 × Fin 2)` with
    `obs ρ := partialTraceB ρ.mat`, for ANY `(V, v₀, Act, pol, upd)` and `dynStep` preserving
    `partialTraceB` equality under common actions (`hStep`), the coupled value trajectories and actions from
    `bellPhiPlus` and `bellPhiMinus` coincide for every `t : Nat`, while globally
    `traceDist bellPhiPlus bellPhiMinus = 1` and `(bellPhiPlus.mat * bellPhiMinus.mat).trace = 0`. -/
theorem quantum_local_marginal_coupled_value_blind {V Act : Type}
    (v₀ : V)
    (pol : Matrix (Fin 2) (Fin 2) ℂ → V → Act)
    (upd : V → Matrix (Fin 2) (Fin 2) ℂ → V)
    (dynStep : DensityState (Fin 2 × Fin 2) → Act → DensityState (Fin 2 × Fin 2))
    (hStep : ∀ ρ₁ ρ₂ a, partialTraceB ρ₁.mat = partialTraceB ρ₂.mat →
      partialTraceB (dynStep ρ₁ a).mat = partialTraceB (dynStep ρ₂ a).mat) :
    (∀ t : Nat,
      partialTraceB (Becoming.EvaluativeIndependence.coupledOrbit
        (quantumLocalMarginalSystem pol upd dynStep) bellPhiPlus v₀ t).1.mat =
      partialTraceB (Becoming.EvaluativeIndependence.coupledOrbit
        (quantumLocalMarginalSystem pol upd dynStep) bellPhiMinus v₀ t).1.mat ∧
      (Becoming.EvaluativeIndependence.coupledOrbit
        (quantumLocalMarginalSystem pol upd dynStep) bellPhiPlus v₀ t).2 =
      (Becoming.EvaluativeIndependence.coupledOrbit
        (quantumLocalMarginalSystem pol upd dynStep) bellPhiMinus v₀ t).2 ∧
      (quantumLocalMarginalSystem pol upd dynStep).act
        (Becoming.EvaluativeIndependence.coupledOrbit
          (quantumLocalMarginalSystem pol upd dynStep) bellPhiPlus v₀ t).1
        (Becoming.EvaluativeIndependence.coupledOrbit
          (quantumLocalMarginalSystem pol upd dynStep) bellPhiPlus v₀ t).2 =
      (quantumLocalMarginalSystem pol upd dynStep).act
        (Becoming.EvaluativeIndependence.coupledOrbit
          (quantumLocalMarginalSystem pol upd dynStep) bellPhiMinus v₀ t).1
        (Becoming.EvaluativeIndependence.coupledOrbit
          (quantumLocalMarginalSystem pol upd dynStep) bellPhiMinus v₀ t).2) ∧
    traceDist bellPhiPlus bellPhiMinus = 1 ∧
    (bellPhiPlus.mat * bellPhiMinus.mat).trace = 0 := by
  have hBell := bell_local_marginals_blind_and_global_orthogonal
  have hInit : partialTraceB bellPhiPlus.mat = partialTraceB bellPhiMinus.mat :=
    hBell.2.2.1.trans hBell.2.2.2.1.symm
  refine ⟨fun t => ?_, hBell.2.2.2.2.2.2.2.2.2.2.2.2, hBell.2.2.2.2.2.2.2.2.2.2.1⟩
  have hInv := Becoming.EvaluativeIndependence.coupled_orbit_invariant_beyond_obs
    (quantumLocalMarginalSystem pol upd dynStep)
    (quantumLocalMarginalSystem pol upd dynStep)
    (fun ρ₁ ρ₂ => partialTraceB ρ₁.mat = partialTraceB ρ₂.mat)
    (fun _ _ h => h) rfl rfl
    (fun ρ₁ ρ₂ a h => hStep ρ₁ ρ₂ a h)
    hInit v₀ t
  exact ⟨hInv.1, hInv.2.1, hInv.2.2.2⟩

/-- Stationary specialization of `quantum_local_marginal_coupled_value_blind` (`dynStep ρ _ := ρ`). -/
theorem quantum_local_marginal_stationary_coupled_value_blind {V Act : Type}
    (v₀ : V)
    (pol : Matrix (Fin 2) (Fin 2) ℂ → V → Act)
    (upd : V → Matrix (Fin 2) (Fin 2) ℂ → V) :
    (∀ t : Nat,
      (Becoming.EvaluativeIndependence.coupledOrbit
        (quantumLocalMarginalSystem pol upd (fun ρ _ => ρ)) bellPhiPlus v₀ t).2 =
      (Becoming.EvaluativeIndependence.coupledOrbit
        (quantumLocalMarginalSystem pol upd (fun ρ _ => ρ)) bellPhiMinus v₀ t).2 ∧
      (quantumLocalMarginalSystem pol upd (fun ρ _ => ρ)).act
        (Becoming.EvaluativeIndependence.coupledOrbit
          (quantumLocalMarginalSystem pol upd (fun ρ _ => ρ)) bellPhiPlus v₀ t).1
        (Becoming.EvaluativeIndependence.coupledOrbit
          (quantumLocalMarginalSystem pol upd (fun ρ _ => ρ)) bellPhiPlus v₀ t).2 =
      (quantumLocalMarginalSystem pol upd (fun ρ _ => ρ)).act
        (Becoming.EvaluativeIndependence.coupledOrbit
          (quantumLocalMarginalSystem pol upd (fun ρ _ => ρ)) bellPhiMinus v₀ t).1
        (Becoming.EvaluativeIndependence.coupledOrbit
          (quantumLocalMarginalSystem pol upd (fun ρ _ => ρ)) bellPhiMinus v₀ t).2) ∧
    traceDist bellPhiPlus bellPhiMinus = 1 ∧
    (bellPhiPlus.mat * bellPhiMinus.mat).trace = 0 := by
  have h := quantum_local_marginal_coupled_value_blind v₀ pol upd (fun ρ _ => ρ)
    (fun _ _ _ hEq => hEq)
  exact ⟨fun t => ⟨(h.1 t).2.1, (h.1 t).2.2⟩, h.2.1, h.2.2⟩

/-- **Quantum Local-Marginal Opposite-Action Impossibility (`L3`):**
    No subsystem-`A` local coupled system whose dynamics `dynStep` preserves `partialTraceB` equality
    under common actions (`hStep`) can emit opposite boolean protection actions—either
    `(true, false)` or `(false, true)`—on `bellPhiPlus` vs. `bellPhiMinus` at any step `t : Nat`. -/
theorem quantum_local_marginal_cannot_split_bell_action {V : Type}
    (v₀ : V)
    (pol : Matrix (Fin 2) (Fin 2) ℂ → V → Bool)
    (upd : V → Matrix (Fin 2) (Fin 2) ℂ → V)
    (dynStep : DensityState (Fin 2 × Fin 2) → Bool → DensityState (Fin 2 × Fin 2))
    (hStep : ∀ ρ₁ ρ₂ a, partialTraceB ρ₁.mat = partialTraceB ρ₂.mat →
      partialTraceB (dynStep ρ₁ a).mat = partialTraceB (dynStep ρ₂ a).mat) (t : Nat) :
    ¬ (((quantumLocalMarginalSystem pol upd dynStep).act
          (Becoming.EvaluativeIndependence.coupledOrbit
            (quantumLocalMarginalSystem pol upd dynStep) bellPhiPlus v₀ t).1
          (Becoming.EvaluativeIndependence.coupledOrbit
            (quantumLocalMarginalSystem pol upd dynStep) bellPhiPlus v₀ t).2 = true ∧
       (quantumLocalMarginalSystem pol upd dynStep).act
          (Becoming.EvaluativeIndependence.coupledOrbit
            (quantumLocalMarginalSystem pol upd dynStep) bellPhiMinus v₀ t).1
          (Becoming.EvaluativeIndependence.coupledOrbit
            (quantumLocalMarginalSystem pol upd dynStep) bellPhiMinus v₀ t).2 = false) ∨
      ((quantumLocalMarginalSystem pol upd dynStep).act
          (Becoming.EvaluativeIndependence.coupledOrbit
            (quantumLocalMarginalSystem pol upd dynStep) bellPhiPlus v₀ t).1
          (Becoming.EvaluativeIndependence.coupledOrbit
            (quantumLocalMarginalSystem pol upd dynStep) bellPhiPlus v₀ t).2 = false ∧
       (quantumLocalMarginalSystem pol upd dynStep).act
          (Becoming.EvaluativeIndependence.coupledOrbit
            (quantumLocalMarginalSystem pol upd dynStep) bellPhiMinus v₀ t).1
          (Becoming.EvaluativeIndependence.coupledOrbit
            (quantumLocalMarginalSystem pol upd dynStep) bellPhiMinus v₀ t).2 = true)) := by
  intro hSplit
  have hSame := ((quantum_local_marginal_coupled_value_blind v₀ pol upd dynStep hStep).1 t).2.2
  rcases hSplit with ⟨hPlus, hMinus⟩ | ⟨hPlus, hMinus⟩ <;> rw [hPlus, hMinus] at hSame <;>
    exact Bool.noConfusion hSame

/-- **Commuting vs. Non-Commuting Measurement Contrast & Qubit Parameter-Independence Firewall (`L3`):**
    Unites what changes under operator non-commutation with what stays invariant for any satisfiable
    qubit law `law : DensityState (Fin 2) → Prop` holding at `ρ₀` (`holds : law ρ₀`):
    1. **What breaks under non-commutation:** Pauli `(Z, X)` admit NO joint PSD POVM recovering
       `(projZ0, projZ1)` and `(projXPlus, projXMinus)` (`pauli_xz_no_joint_povm`), and ideal
       `pauliZ` Lüders measurement strictly disturbs `pauliX` on `|+⟩⟨+|` (`1 ≠ 0`);
    2. **What commutes classically (`L2` / commuting sector):** unrestricted classical queries
       commute, admit exact joint Born distributions, and preserve diagonal states under Lüders;
    3. **Parameter-independence biconditional (`Independent`):** `law` entails any target over
       quantum valuations `qsig : Bool → DensityState (Fin 2) → Prop` iff `Target` holds
       universally;
    4. **Unrestricted continuation unentailed:** `law` cannot entail `(∀ c ρ', qsig c ρ')`. -/
theorem quantum_incompatible_povm_and_evaluative_firewall
    {law : DensityState (Fin 2) → Prop} {ρ₀ : DensityState (Fin 2)} (holds : law ρ₀) :
    ((¬ ∀ ρ : DensityState (Fin 2), law ρ →
        ∃ G : Bool × Bool → Matrix (Fin 2) (Fin 2) ℂ,
          (∀ ab, IsPosSemidef (G ab)) ∧
          G (true, true) + G (true, false) = projZ0 ∧
          G (false, true) + G (false, false) = projZ1 ∧
          G (true, true) + G (false, true) = projXPlus ∧
          G (true, false) + G (false, false) = projXMinus) ∧
      (pauliX * plusState.mat).trace = 1 ∧
      (pauliX * (ludersChannel pauliZProj pauliZProj_isOrthoProjFamily).apply plusState.mat).trace = 0) ∧
    (∀ {V O₁ O₂ : Type} [Fintype V] [DecidableEq V] [Fintype O₁] [DecidableEq O₁]
        [Fintype O₂] [DecidableEq O₂]
        (q₁ : V → O₁) (q₂ : V → O₂) (μ : ObservationalFidelity.FinDist V),
      (∀ o₁ o₂, classicalProj q₁ o₁ * classicalProj q₂ o₂ =
        classicalProj q₂ o₂ * classicalProj q₁ o₁) ∧
      commutingJointDist (classicalProj q₁) (classicalProj_isOrthoProjFamily q₁)
        (classicalProj q₂) (classicalProj_isOrthoProjFamily q₂)
        (classicalProj_comm q₁ q₂) (diagDensity μ) =
        ObservationalFidelity.pushforward (fun v => (q₁ v, q₂ v)) μ ∧
      (ludersChannel (classicalProj q₁) (classicalProj_isOrthoProjFamily q₁)).apply
        (diagDensity μ).mat = (diagDensity μ).mat) ∧
    (∀ (Target : (Bool → DensityState (Fin 2) → Prop) → Prop),
        (∀ ρ qsig, law ρ → Target qsig) ↔ ∀ qsig, Target qsig) ∧
    (¬ ∀ (ρ : DensityState (Fin 2)) (qsig : Bool → DensityState (Fin 2) → Prop),
        law ρ → ∀ c ρ', qsig c ρ') := by
  have ind : Becoming.EvaluativeIndependence.Independent
      (D := DensityState (Fin 2)) (V := Bool → DensityState (Fin 2) → Prop)
      (fun ρ _ => law ρ) :=
    Becoming.EvaluativeIndependence.independent_of_dynamics law
  refine ⟨⟨fun entails => pauli_xz_no_joint_povm (entails ρ₀ holds),
      pauli_luders_disturbs_x.1, pauli_luders_disturbs_x.2.1⟩,
    fun q₁ q₂ μ => classical_vs_quantum_incompatibility_contrast.1 q₁ q₂ μ,
    fun Target => ind.entails_iff_universal (d := ρ₀) (v := fun _ _ => True) holds,
    ind.cannot_entail
      (Target := fun qsig : Bool → DensityState (Fin 2) → Prop => ∀ c ρ', qsig c ρ')
      (d := ρ₀) (v := fun _ _ => True) holds
      (v₀ := fun _ _ => False) (fun hall => hall true ρ₀)⟩

/-! ## Section 3: Selected Cross-Layer Synthesis (`L1` / `L2` / `L3`) -/

/-- **Selected Cross-Layer Evaluative Independence Synthesis (`L1` / `L2` / `L3`):**
    Selected cross-layer synthesis combining:
    - **Layer 1 (`L1`):**
      1) `Independent.entails_iff_universal`,
      2) `nonWindowMyopic_not_entails`,
      3) `aggregation_rule_not_entails_both` and `bothSupported_preference_not_entails`,
      4) `risk_attitude_not_entails_both`,
      5) `affected_strictly_weaker_yet_counts_every_dependent`, and
      6) `ScopeContinuationModel.continuation_trichotomy`.
    - **Layer 2 (`L2` & `Nat` vs. `ℝ` weight granularity):**
      1) `nat_vs_real_weight_myopia_separation` on matched `(T, K)` (`1 ≤ K`, `1 ≤ N`),
      2) `real_myopia_not_entails` for `∃ N, 1 ≤ N ∧ RealNonWindowMyopic w T N K`,
      3) `classical_zero_tv_coupled_value_blind` (`tvDist = 0` + `FiberViabilitySplit` + coupled
         `C2FinState` orbit blindness), and
      4) numerical `5` vs `3` expectations, `<->` bridge to `ExpectedBetter`, and both
         `SwapInvariant` risk non-entailment directions from `real_stochastic_expected_vs_floor_reversal`.
    - **Layer 3 (`L3`):**
      1) value- and action-trajectory conclusions of `quantum_local_marginal_coupled_value_blind` +
         symmetric `quantum_local_marginal_cannot_split_bell_action` (both under marginal-preserving
         dynamics `hStep`) despite `traceDist = 1` and orthogonality,
      2) `quantum_incompatible_povm_and_evaluative_firewall` (non-commuting Pauli no-joint-POVM +
         Lüders disturbance, commuting classical joint-Born / non-disturbance, qubit `Independent`
         biconditional, and unrestricted continuation unentailed), and
      3) `¬ IsSeparable bellPhiPlus`. -/
theorem three_layer_evaluative_independence_synthesis :
    -- Layer 1 selected core theorems
    ((∀ {D V : Type} (law : D → V → Prop) (Target : V → Prop) {d : D} {v : V},
        Becoming.EvaluativeIndependence.Independent law → law d v →
        ((∀ d' v', law d' v' → Target v') ↔ ∀ v', Target v')) ∧
      (∀ {D Pos F : Type} (law : D → Prop) {d : D} (T N K : Nat), law d →
        ¬ (∀ d' (w : Pos → Nat → F → Nat),
            law d' →
            Becoming.EvaluativeIndependence.PositiveWeight w →
            Becoming.EvaluativeIndependence.NonWindowMyopic w T N K)) ∧
      ((∀ {D : Type} (law : D → Prop) {d : D}, law d →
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
        (∀ {D : Type} (law : D → Prop) {d : D}, law d →
          (∀ a b, Becoming.EvaluativeIndependence.BothSupported b →
            ¬ Becoming.EvaluativeIndependence.BothSupported a →
            Becoming.EvaluativeIndependence.LeximinBetter b a) ∧
          ¬ (∀ d' (ord : Becoming.EvaluativeIndependence.TwoPartyProfile →
                Becoming.EvaluativeIndependence.TwoPartyProfile → Prop),
              law d' →
              Becoming.EvaluativeIndependence.StrictOrder ord →
              Becoming.EvaluativeIndependence.StrictParetoMonotone ord →
              ∀ a b, Becoming.EvaluativeIndependence.BothSupported b →
                ¬ Becoming.EvaluativeIndependence.BothSupported a → ord b a))) ∧
      (∀ {D : Type} (law : D → Prop) {d : D}, law d →
        ¬ (∀ d' (pref : Becoming.EvaluativeIndependence.TwoOutcomeLottery →
              Becoming.EvaluativeIndependence.TwoOutcomeLottery → Prop),
            law d' →
            Becoming.EvaluativeIndependence.StrictOrder pref →
            Becoming.EvaluativeIndependence.SwapInvariant pref →
            Becoming.EvaluativeIndependence.StochasticDominanceMonotone pref →
            pref Becoming.EvaluativeIndependence.riskyLottery
              Becoming.EvaluativeIndependence.safeLottery) ∧
        ¬ (∀ d' (pref : Becoming.EvaluativeIndependence.TwoOutcomeLottery →
              Becoming.EvaluativeIndependence.TwoOutcomeLottery → Prop),
            law d' →
            Becoming.EvaluativeIndependence.StrictOrder pref →
            Becoming.EvaluativeIndependence.SwapInvariant pref →
            Becoming.EvaluativeIndependence.StochasticDominanceMonotone pref →
            pref Becoming.EvaluativeIndependence.safeLottery
              Becoming.EvaluativeIndependence.riskyLottery)) ∧
      (∀ {Pos F : Type} (rel_return : F → F → Prop) (center : Pos → F)
          (affected : Pos → Nat → F → Prop),
        (∃ p t f, ¬ Becoming.EvaluativeIndependence.ReachesAlong rel_return (center p) f ∧
          ¬ affected p t f) →
        Becoming.EvaluativeIndependence.ScopeLt
          (Becoming.EvaluativeIndependence.rungAffected rel_return center affected)
          Becoming.EvaluativeIndependence.rungUnrestricted ∧
        (∀ p t f, affected p t f →
          Becoming.EvaluativeIndependence.rungAffected rel_return center affected p t f)) ∧
      (∀ m : Becoming.EvaluativeIndependence.ScopeContinuationModel,
        (m.wideContinuation < m.narrowContinuation ↔ m.feedbackSupport < m.downstreamSupport) ∧
        (m.wideContinuation = m.narrowContinuation ↔ m.feedbackSupport = m.downstreamSupport) ∧
        (m.narrowContinuation < m.wideContinuation ↔ m.downstreamSupport < m.feedbackSupport))) ∧
    -- Layer 2 selected theorems (Nat vs real geometric weight myopia, real myopia non-entailment, classical zero-TV coupled blindness, & real risk bridge + reversals)
    ((∀ {Pos F : Type} (_p : Pos) (_f : F) (T K : Nat), 1 ≤ K →
        (∀ w : Pos → Nat → F → Nat,
          Becoming.EvaluativeIndependence.PositiveWeight w →
          ∃ N : Nat, 1 ≤ N ∧ Becoming.EvaluativeIndependence.NonWindowMyopic w T N K) ∧
        (∃ w : Nat → ℝ, RealPositiveWeight w ∧
          ∀ N : Nat, 1 ≤ N → RealWindowDominated w T N (K : ℝ))) ∧
      (∀ {D : Type} (law : D → Prop) {d : D} (T : Nat) (K : ℝ), law d → 0 < K →
        ¬ (∀ d' (w : Nat → ℝ), law d' → RealPositiveWeight w →
            ∃ N : Nat, 1 ≤ N ∧ RealNonWindowMyopic w T N K)) ∧
      ((ObservationalFidelity.tvDist
            (ObservationalFidelity.pushforward ObservationalFidelity.c2FinProj
              (ObservationalFidelity.diracDist ObservationalFidelity.c2FinInPhase))
            (ObservationalFidelity.pushforward ObservationalFidelity.c2FinProj
              (ObservationalFidelity.diracDist ObservationalFidelity.c2FinAntiPhase)) = 0 ∧
          Becoming.OplaxHistory.FiberViabilitySplit
            ObservationalFidelity.c2FinProj ObservationalFidelity.c2FinViable) ∧
        (∀ {V Act : Type} (v₀ : V)
          (pol : Bool → V → Act)
          (upd : V → Bool → V)
          (dynStep : ObservationalFidelity.C2FinState → Act → ObservationalFidelity.C2FinState),
          (∀ s₁ s₂ a,
            ObservationalFidelity.c2FinProj s₁ = ObservationalFidelity.c2FinProj s₂ →
            ObservationalFidelity.c2FinProj (dynStep s₁ a) =
              ObservationalFidelity.c2FinProj (dynStep s₂ a)) →
          ∀ t : Nat,
            (Becoming.EvaluativeIndependence.coupledOrbit
              (classicalC2MacroSystem pol upd dynStep)
              ObservationalFidelity.c2FinInPhase v₀ t).2 =
            (Becoming.EvaluativeIndependence.coupledOrbit
              (classicalC2MacroSystem pol upd dynStep)
              ObservationalFidelity.c2FinAntiPhase v₀ t).2 ∧
            (classicalC2MacroSystem pol upd dynStep).act
              (Becoming.EvaluativeIndependence.coupledOrbit
                (classicalC2MacroSystem pol upd dynStep)
                ObservationalFidelity.c2FinInPhase v₀ t).1
              (Becoming.EvaluativeIndependence.coupledOrbit
                (classicalC2MacroSystem pol upd dynStep)
                ObservationalFidelity.c2FinInPhase v₀ t).2 =
            (classicalC2MacroSystem pol upd dynStep).act
              (Becoming.EvaluativeIndependence.coupledOrbit
                (classicalC2MacroSystem pol upd dynStep)
                ObservationalFidelity.c2FinAntiPhase v₀ t).1
              (Becoming.EvaluativeIndependence.coupledOrbit
                (classicalC2MacroSystem pol upd dynStep)
                ObservationalFidelity.c2FinAntiPhase v₀ t).2)) ∧
      (fairLotteryExpected Becoming.EvaluativeIndependence.riskyLottery = 5 ∧
        fairLotteryExpected Becoming.EvaluativeIndependence.safeLottery = 3 ∧
        fairLotteryFloor Becoming.EvaluativeIndependence.riskyLottery <
          fairLotteryFloor Becoming.EvaluativeIndependence.safeLottery ∧
        (∀ a b, fairLotteryExpected b < fairLotteryExpected a ↔
          Becoming.EvaluativeIndependence.ExpectedBetter a b)) ∧
      (∀ {D : Type} (law : D → Prop) {d : D}, law d →
        ¬ (∀ d' (pref : Becoming.EvaluativeIndependence.TwoOutcomeLottery →
              Becoming.EvaluativeIndependence.TwoOutcomeLottery → Prop),
            law d' →
            Becoming.EvaluativeIndependence.StrictOrder pref →
            Becoming.EvaluativeIndependence.SwapInvariant pref →
            Becoming.EvaluativeIndependence.StochasticDominanceMonotone pref →
            pref Becoming.EvaluativeIndependence.riskyLottery
              Becoming.EvaluativeIndependence.safeLottery) ∧
        ¬ (∀ d' (pref : Becoming.EvaluativeIndependence.TwoOutcomeLottery →
              Becoming.EvaluativeIndependence.TwoOutcomeLottery → Prop),
            law d' →
            Becoming.EvaluativeIndependence.StrictOrder pref →
            Becoming.EvaluativeIndependence.SwapInvariant pref →
            Becoming.EvaluativeIndependence.StochasticDominanceMonotone pref →
            pref Becoming.EvaluativeIndependence.safeLottery
              Becoming.EvaluativeIndependence.riskyLottery))) ∧
    -- Layer 3 selected theorems (Bell blindness + action impossibility, commuting vs non-commuting contrast & qubit firewall, Bell non-separability)
    ((∀ {V Act : Type} (v₀ : V)
        (pol : Matrix (Fin 2) (Fin 2) ℂ → V → Act)
        (upd : V → Matrix (Fin 2) (Fin 2) ℂ → V)
        (dynStep : DensityState (Fin 2 × Fin 2) → Act → DensityState (Fin 2 × Fin 2)),
        (∀ ρ₁ ρ₂ a, partialTraceB ρ₁.mat = partialTraceB ρ₂.mat →
          partialTraceB (dynStep ρ₁ a).mat = partialTraceB (dynStep ρ₂ a).mat) →
        (∀ t : Nat,
          (Becoming.EvaluativeIndependence.coupledOrbit
            (quantumLocalMarginalSystem pol upd dynStep) bellPhiPlus v₀ t).2 =
          (Becoming.EvaluativeIndependence.coupledOrbit
            (quantumLocalMarginalSystem pol upd dynStep) bellPhiMinus v₀ t).2 ∧
          (quantumLocalMarginalSystem pol upd dynStep).act
            (Becoming.EvaluativeIndependence.coupledOrbit
              (quantumLocalMarginalSystem pol upd dynStep) bellPhiPlus v₀ t).1
            (Becoming.EvaluativeIndependence.coupledOrbit
              (quantumLocalMarginalSystem pol upd dynStep) bellPhiPlus v₀ t).2 =
          (quantumLocalMarginalSystem pol upd dynStep).act
            (Becoming.EvaluativeIndependence.coupledOrbit
              (quantumLocalMarginalSystem pol upd dynStep) bellPhiMinus v₀ t).1
            (Becoming.EvaluativeIndependence.coupledOrbit
              (quantumLocalMarginalSystem pol upd dynStep) bellPhiMinus v₀ t).2)) ∧
      (∀ {V : Type} (v₀ : V)
        (pol : Matrix (Fin 2) (Fin 2) ℂ → V → Bool)
        (upd : V → Matrix (Fin 2) (Fin 2) ℂ → V)
        (dynStep : DensityState (Fin 2 × Fin 2) → Bool → DensityState (Fin 2 × Fin 2)),
        (∀ ρ₁ ρ₂ a, partialTraceB ρ₁.mat = partialTraceB ρ₂.mat →
          partialTraceB (dynStep ρ₁ a).mat = partialTraceB (dynStep ρ₂ a).mat) →
        ∀ t : Nat,
          ¬ (((quantumLocalMarginalSystem pol upd dynStep).act
                (Becoming.EvaluativeIndependence.coupledOrbit
                  (quantumLocalMarginalSystem pol upd dynStep) bellPhiPlus v₀ t).1
                (Becoming.EvaluativeIndependence.coupledOrbit
                  (quantumLocalMarginalSystem pol upd dynStep) bellPhiPlus v₀ t).2 = true ∧
             (quantumLocalMarginalSystem pol upd dynStep).act
                (Becoming.EvaluativeIndependence.coupledOrbit
                  (quantumLocalMarginalSystem pol upd dynStep) bellPhiMinus v₀ t).1
                (Becoming.EvaluativeIndependence.coupledOrbit
                  (quantumLocalMarginalSystem pol upd dynStep) bellPhiMinus v₀ t).2 = false) ∨
            ((quantumLocalMarginalSystem pol upd dynStep).act
                (Becoming.EvaluativeIndependence.coupledOrbit
                  (quantumLocalMarginalSystem pol upd dynStep) bellPhiPlus v₀ t).1
                (Becoming.EvaluativeIndependence.coupledOrbit
                  (quantumLocalMarginalSystem pol upd dynStep) bellPhiPlus v₀ t).2 = false ∧
             (quantumLocalMarginalSystem pol upd dynStep).act
                (Becoming.EvaluativeIndependence.coupledOrbit
                  (quantumLocalMarginalSystem pol upd dynStep) bellPhiMinus v₀ t).1
                (Becoming.EvaluativeIndependence.coupledOrbit
                  (quantumLocalMarginalSystem pol upd dynStep) bellPhiMinus v₀ t).2 = true))) ∧
      traceDist bellPhiPlus bellPhiMinus = 1 ∧
      (bellPhiPlus.mat * bellPhiMinus.mat).trace = 0 ∧
      (∀ (law : DensityState (Fin 2) → Prop) {ρ₀ : DensityState (Fin 2)}, law ρ₀ →
        ((¬ ∀ ρ : DensityState (Fin 2), law ρ →
            ∃ G : Bool × Bool → Matrix (Fin 2) (Fin 2) ℂ,
              (∀ ab, IsPosSemidef (G ab)) ∧
              G (true, true) + G (true, false) = projZ0 ∧
              G (false, true) + G (false, false) = projZ1 ∧
              G (true, true) + G (false, true) = projXPlus ∧
              G (true, false) + G (false, false) = projXMinus) ∧
          (pauliX * plusState.mat).trace = 1 ∧
          (pauliX * (ludersChannel pauliZProj pauliZProj_isOrthoProjFamily).apply plusState.mat).trace = 0) ∧
        (∀ {V O₁ O₂ : Type} [Fintype V] [DecidableEq V] [Fintype O₁] [DecidableEq O₁]
            [Fintype O₂] [DecidableEq O₂]
            (q₁ : V → O₁) (q₂ : V → O₂) (μ : ObservationalFidelity.FinDist V),
          (∀ o₁ o₂, classicalProj q₁ o₁ * classicalProj q₂ o₂ =
            classicalProj q₂ o₂ * classicalProj q₁ o₁) ∧
          commutingJointDist (classicalProj q₁) (classicalProj_isOrthoProjFamily q₁)
            (classicalProj q₂) (classicalProj_isOrthoProjFamily q₂)
            (classicalProj_comm q₁ q₂) (diagDensity μ) =
            ObservationalFidelity.pushforward (fun v => (q₁ v, q₂ v)) μ ∧
          (ludersChannel (classicalProj q₁) (classicalProj_isOrthoProjFamily q₁)).apply
            (diagDensity μ).mat = (diagDensity μ).mat) ∧
        (∀ (Target : (Bool → DensityState (Fin 2) → Prop) → Prop),
            (∀ ρ qsig, law ρ → Target qsig) ↔ ∀ qsig, Target qsig) ∧
        (¬ ∀ (ρ : DensityState (Fin 2)) (qsig : Bool → DensityState (Fin 2) → Prop),
            law ρ → ∀ c ρ', qsig c ρ')) ∧
      ¬ IsSeparable bellPhiPlus) := by
  have hR := real_stochastic_expected_vs_floor_reversal
  refine ⟨⟨fun {_ _} _ _ {_ _} ind holds => ind.entails_iff_universal holds,
    fun {_ _ _} _ {_} T N K holds =>
      Becoming.EvaluativeIndependence.nonWindowMyopic_not_entails holds T N K,
    ⟨fun {_} _ {_} holds =>
      Becoming.EvaluativeIndependence.aggregation_rule_not_entails_both holds,
     fun {_} _ {_} holds =>
      Becoming.EvaluativeIndependence.bothSupported_preference_not_entails holds⟩,
    fun {_} _ {_} holds =>
      Becoming.EvaluativeIndependence.risk_attitude_not_entails_both holds,
    fun {_ _} rel_return center affected hBy =>
      Becoming.EvaluativeIndependence.affected_strictly_weaker_yet_counts_every_dependent
        rel_return center affected hBy,
    fun m => m.continuation_trichotomy⟩,
    ⟨fun {_ _} p f T K hK => nat_vs_real_weight_myopia_separation p f T K hK,
     fun {_} law {_} T K holds hK => real_myopia_not_entails holds T K hK,
     ⟨(classical_zero_tv_coupled_value_blind () (fun _ _ => ()) (fun _ _ => ())
        (fun s _ => s) (fun _ _ _ h => h)).1,
      fun {_ _} v₀ pol upd dynStep hStep =>
        (classical_zero_tv_coupled_value_blind v₀ pol upd dynStep hStep).2⟩,
     hR.2.1,
     hR.2.2⟩,
    ⟨fun {_ _} v₀ pol upd dynStep hStep t =>
      let h := quantum_local_marginal_coupled_value_blind v₀ pol upd dynStep hStep
      ⟨(h.1 t).2.1, (h.1 t).2.2⟩,
     fun {_} v₀ pol upd dynStep hStep t =>
      quantum_local_marginal_cannot_split_bell_action v₀ pol upd dynStep hStep t,
     bell_traceDist_eq_one,
     bell_trace_mul_zero,
     fun law {_} holds => quantum_incompatible_povm_and_evaluative_firewall holds,
     bell_not_separable⟩⟩

end QuantumOperatorLayer
