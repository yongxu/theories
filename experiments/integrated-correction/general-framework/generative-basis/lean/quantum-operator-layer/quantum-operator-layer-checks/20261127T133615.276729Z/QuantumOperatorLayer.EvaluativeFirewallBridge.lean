import QuantumOperatorLayer.BellBlindness
import QuantumOperatorLayer.IncompatibleObservables
import Becoming.EvaluativeIndependence
import ObservationalFidelity

/-!
# Three-Layer Evaluative Independence Bridge (`EvaluativeFirewallBridge`)

AI-written (27 November 2026). Joins Layer 1 (`Becoming.EvaluativeIndependence`),
Layer 2 (`ObservationalFidelity` and `ℝ`-valued discounting/risk rules), and Layer 3
(`QuantumOperatorLayer.BellBlindness` and `QuantumOperatorLayer.IncompatibleObservables`):

1. **Real Geometric Myopia & L1 vs. L2 Periodic Table Contrast (`RealPositiveWeight`, `RealWindowDominated`):**
   - `real_geometric_positive_yet_arbitrarily_myopic`: for ANY multiplier `K > 0`, geometric weights
     `w t := (1 / (K + 2)) ^ t` satisfy `RealPositiveWeight` on `ℝ` and `RealWindowDominated w 0 N K`
     for EVERY finite window length `N`.
   - `real_exponential_discounting_positive_yet_myopic`: separate rate-`1 / 2` geometric witness from
     `t = 2` onward (`T = 1`, `K = 1`) proving both `RealWindowDominated ... 1 N 1` and the exact
     `∑ k < N, (1 / 2) ^ (k + 2) < 1 / 2` tail bound.
   - `real_myopia_not_entails` & `l1_nat_vs_l2_real_myopia_separation`: machine-checked Periodic
     Table contrast between `L1` (`Nat`, where no single positive weighting dominates all `N`) and
     `L2` (`ℝ`, where a single positive geometric weighting dominates all `N` for any `K > 0`), plus
     non-entailment of uniform non-myopia from satisfiable dynamics laws.
2. **Real Fair-Coin Stochastic Risk Reversal & Zero-TV Coupled Blindness (`fairLotteryExpected`, `fairLotteryFloor`):**
   - `fairLotteryExpected_lt_iff_expectedBetter`: bridges `ObservationalFidelity.fairBool` expectation
     directly onto `Becoming.EvaluativeIndependence.ExpectedBetter` (`<` iff `<`).
   - `real_stochastic_expected_vs_floor_reversal`: computes `5` vs `3` real expectations and `0 < 3`
     floors on `riskyLottery` vs `safeLottery` and establishes BOTH non-entailment directions under
     `StrictOrder`, `SwapInvariant`, and `StochasticDominanceMonotone`.
   - `classical_zero_tv_coupled_value_blind`: instantiates `CoupledValueSystem` on `C2FinState` with
     `obs := c2FinProj`, proving `tvDist = 0` and `FiberViabilitySplit` coexist with identical
     coupled value/action trajectories from `c2FinInPhase` and `c2FinAntiPhase`.
3. **Quantum Local-Marginal Coupled Blindness (`quantum_local_marginal_coupled_value_blind`):**
   - Instantiates `CoupledValueSystem` on `DensityState (Fin 2 × Fin 2)` with `obs ρ := partialTraceB ρ.mat`,
     proving trajectory blindness and `quantum_local_marginal_cannot_split_bell_action` despite
     `traceDist bellPhiPlus bellPhiMinus = 1` and `(bellPhiPlus.mat * bellPhiMinus.mat).trace = 0`.
4. **Quantum Incompatible-POVM & Qubit Parameter-Independence Dual Wall (`quantum_incompatible_povm_and_evaluative_firewall`):**
   - For ANY qubit law `law : DensityState (Fin 2) → Prop` holding at some state `ρ₀` (`holds : law ρ₀`):
     1) **Non-commuting measurement obstruction (`pauli_xz_no_joint_povm`):** `law` cannot entail
        the existence of a single joint PSD POVM `G : Bool × Bool → Matrix (Fin 2) (Fin 2) ℂ`
        recovering the Pauli-`Z` (`projZ0`, `projZ1`) and Pauli-`X` (`projXPlus`, `projXMinus`)
        projector marginals;
     2) **Qubit parameter-independence firewall (`Independent`):** `law` entails any target over
        quantum context-indexed valuations `qsig : Bool → DensityState (Fin 2) → Prop` iff `Target`
        holds universally, and leaves unrestricted quantum continuation unentailed (proved at `holds`);
     3) **Finite CSP contrast:** `TriangleContext` local pairwise assignments vs. no global assignment.
5. **Exact Cross-Layer Synthesis (`three_layer_evaluative_independence_synthesis`):**
   - 1-to-1 synthesis matching every stated conjunct across `L1`, `L2`, and `L3`.
-/

namespace QuantumOperatorLayer

open scoped BigOperators

/-! ## Section 1: Layer 2 Real Geometric Myopia, L1/L2 Contrast, Risk Reversal, & Zero-TV Blindness -/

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

/-- **Arbitrary-Factor Real Geometric Myopia (`L2`):**
    For ANY real multiplier `K > 0`, geometric discounting at rate `r = 1 / (K + 2)` assigns
    strictly positive real weight `r ^ t > 0` at EVERY `t : Nat`, yet ONE single weighting satisfies
    `RealWindowDominated w 0 N K` for EVERY finite future window length `N`. -/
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

/-- **Rate-`1/2` Real Geometric Witness (`L2`):**
    Separate rate-`1/2` geometric witness from `t = 2` onward (`T = 1`, `K = 1`) proving strict
    positivity everywhere, `RealWindowDominated ... 1 N 1`, and `∑ k < N, (1 / 2) ^ (k + 2) < 1 / 2`. -/
theorem real_exponential_discounting_positive_yet_myopic :
    RealPositiveWeight (fun t : Nat => ((1 : ℝ) / 2) ^ t) ∧
    (∀ N : Nat, RealWindowDominated (fun t : Nat => ((1 : ℝ) / 2) ^ t) 1 N 1) ∧
    (∀ N : Nat, ∑ k ∈ Finset.range N, ((1 : ℝ) / 2) ^ (k + 2) < (1 : ℝ) / 2) := by
  have hpos : RealPositiveWeight (fun t : Nat => ((1 : ℝ) / 2) ^ t) :=
    fun t => pow_pos (by norm_num) t
  have htail : ∀ N : Nat, ∑ k ∈ Finset.range N, ((1 : ℝ) / 2) ^ (k + 2) < (1 : ℝ) / 2 := by
    intro N
    rw [exp_half_tail_sum N]
    have hN : 0 < ((1 : ℝ) / 2) ^ (N + 1) := hpos (N + 1)
    linarith
  refine ⟨hpos, fun N => ?_, htail⟩
  unfold RealWindowDominated
  change 1 * (∑ k ∈ Finset.range N, ((1 : ℝ) / 2) ^ (1 + 1 + k)) < ((1 : ℝ) / 2) ^ 0
  have hcomm : (∑ k ∈ Finset.range N, ((1 : ℝ) / 2) ^ (1 + 1 + k)) =
      ∑ k ∈ Finset.range N, ((1 : ℝ) / 2) ^ (k + 2) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    omega
  rw [hcomm, one_mul, pow_zero]
  exact lt_trans (htail N) (by norm_num)

/-- No satisfiable dynamics-only law entails uniform real non-window-myopia even over everywhere-positive
    real weightings. -/
theorem real_myopia_not_entails {D : Type} {law : D → Prop} {d : D} (holds : law d)
    (K : ℝ) (hK : 0 < K) :
    ¬ (∀ d' (w : Nat → ℝ),
        law d' → RealPositiveWeight w → ∀ N : Nat, RealNonWindowMyopic w 0 N K) := by
  have ind : Becoming.EvaluativeIndependence.Independent (D := D) (V := Nat → ℝ)
      (fun d' _ => law d') :=
    Becoming.EvaluativeIndependence.independent_of_dynamics law
  have hw := real_geometric_positive_yet_arbitrarily_myopic K hK
  have fails :
      ¬ (RealPositiveWeight (fun t => (1 / (K + 2)) ^ t) →
          ∀ N : Nat, RealNonWindowMyopic (fun t => (1 / (K + 2)) ^ t) 0 N K) :=
    fun imp => imp hw.1 0 (hw.2 0)
  intro entails
  exact ind.cannot_entail
    (Target := fun w => RealPositiveWeight w → ∀ N : Nat, RealNonWindowMyopic w 0 N K)
    (v := fun t => (1 / (K + 2)) ^ t)
    holds fails (fun d' w h => entails d' w h)

/-- **L1 (`Nat`) vs. L2 (`ℝ`) Periodic-Table Myopia Separation:**
    In `L1` (`Nat`), NO single positive weighting `w` can dominate arbitrarily long future windows
    for all `N` (`nat_positive_weight_not_uniformly_window_dominated`), whereas in `L2` (`ℝ`), for
    every `K > 0`, ONE single everywhere-positive geometric weighting dominates ALL finite windows `N`. -/
theorem l1_nat_vs_l2_real_myopia_separation {Pos F : Type} (p : Pos) (f : F) (T : Nat) :
    (∀ w : Pos → Nat → F → Nat,
        Becoming.EvaluativeIndependence.PositiveWeight w →
        ¬ ∀ N : Nat, Becoming.EvaluativeIndependence.WindowDominated w T N 1) ∧
    (∀ K : ℝ, 0 < K →
        ∃ w : Nat → ℝ, RealPositiveWeight w ∧ ∀ N : Nat, RealWindowDominated w 0 N K) :=
  ⟨fun w hpos hall =>
     Becoming.EvaluativeIndependence.nat_positive_weight_not_uniformly_window_dominated
       p f T hpos (hall (w p 0 f + 1)),
   fun K hK => ⟨fun t => (1 / (K + 2)) ^ t, real_geometric_positive_yet_arbitrarily_myopic K hK⟩⟩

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
  unfold Becoming.EvaluativeIndependence.ExpectedBetter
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
    for ANY `(V, v₀, Act, policy, upd)` and `c2FinProj`-preserving step, `tvDist = 0` and
    `FiberViabilitySplit c2FinProj c2FinViable` coexist with identical coupled endogenous value
    and action trajectories from `c2FinInPhase` and `c2FinAntiPhase` for all `t : Nat`. -/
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

/-! ## Section 2: Layer 3 Quantum Local-Marginal Coupled Value Blindness & Dual Quantum Wall -/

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
    Instantiating `CoupledValueSystem` on `DensityState (Fin 2 × Fin 2)` with
    `obs ρ := partialTraceB ρ.mat`, for ANY `(V, v₀, Act, policy, upd)` and
    `partialTraceB`-preserving `dynStep`, the coupled value trajectories and actions from
    `bellPhiPlus` and `bellPhiMinus` coincide for every `t : Nat`, while globally
    `traceDist bellPhiPlus bellPhiMinus = 1` and `(bellPhiPlus.mat * bellPhiMinus.mat).trace = 0`. -/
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
    `bellPhiPlus` vs. `bellPhiMinus` at any step `t : Nat`. -/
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

/-- **Quantum Dual Obstruction (`L3`, Polymorphic over Any Satisfiable Qubit Law `law`):**
    For ANY predicate `law : DensityState (Fin 2) → Prop` satisfied by some state `ρ₀` (`holds : law ρ₀`):
    1. **POVM Marginal Obstruction (`pauli_xz_no_joint_povm`):** `law` cannot entail the existence
       of a single joint PSD POVM `G : Bool × Bool → Matrix (Fin 2) (Fin 2) ℂ` recovering both
       Pauli-`Z` (`projZ0`, `projZ1`) and Pauli-`X` (`projXPlus`, `projXMinus`) projector marginals;
    2. **Evaluative Parameter Firewall (`Independent`):** `law` entails any target over quantum
       context-indexed valuations `qsig : Bool → DensityState (Fin 2) → Prop` iff `Target` holds
       universally, and cannot entail universal quantum continuation `(∀ c ρ', qsig c ρ')`;
    3. **Finite CSP Contrast:** `TriangleContext` local pairwise assignments vs. no global assignment. -/
theorem quantum_incompatible_povm_and_evaluative_firewall
    {law : DensityState (Fin 2) → Prop} {ρ₀ : DensityState (Fin 2)} (holds : law ρ₀) :
    (¬ ∀ ρ : DensityState (Fin 2), law ρ →
        ∃ G : Bool × Bool → Matrix (Fin 2) (Fin 2) ℂ,
          (∀ ab, IsPosSemidef (G ab)) ∧
          G (true, true) + G (true, false) = projZ0 ∧
          G (false, true) + G (false, false) = projZ1 ∧
          G (true, true) + G (false, true) = projXPlus ∧
          G (true, false) + G (false, false) = projXMinus) ∧
    (∀ (Target : (Bool → DensityState (Fin 2) → Prop) → Prop),
        (∀ ρ qsig, law ρ → Target qsig) ↔ ∀ qsig, Target qsig) ∧
    (¬ ∀ (ρ : DensityState (Fin 2)) (qsig : Bool → DensityState (Fin 2) → Prop),
        law ρ → ∀ c ρ', qsig c ρ') ∧
    ((∀ c : Becoming.EvaluativeIndependence.TriangleContext,
        ∃ assign : Becoming.EvaluativeIndependence.TriVar → Bool,
          Becoming.EvaluativeIndependence.LocalContextValid c assign) ∧
      ¬ ∃ g : Becoming.EvaluativeIndependence.TriVar → Bool,
        Becoming.EvaluativeIndependence.GlobalSection g) := by
  have ind : Becoming.EvaluativeIndependence.Independent
      (D := DensityState (Fin 2)) (V := Bool → DensityState (Fin 2) → Prop)
      (fun ρ _ => law ρ) :=
    Becoming.EvaluativeIndependence.independent_of_dynamics law
  refine ⟨fun entails => pauli_xz_no_joint_povm (entails ρ₀ holds), ?_, ?_,
    Becoming.EvaluativeIndependence.triangle_each_context_has_local_section,
    Becoming.EvaluativeIndependence.triangle_no_global_section⟩
  · intro Target
    exact ind.entails_iff_universal (d := ρ₀) (v := fun _ _ => True) holds
  · exact ind.cannot_entail
      (Target := fun qsig : Bool → DensityState (Fin 2) → Prop => ∀ c ρ', qsig c ρ')
      (d := ρ₀) (v := fun _ _ => True) holds
      (v₀ := fun _ _ => False) (fun hall => hall true ρ₀)

/-! ## Section 3: Three-Layer Evaluative Independence Synthesis (`L1` / `L2` / `L3`) -/

/-- **Three-Layer Evaluative Independence Synthesis (`L1` / `L2` / `L3`):**
    Exact 1-to-1 synthesis uniting every core theorem across all three layers:
    - **Layer 1 (`L1`):** universal `Independent.entails_iff_universal`, arbitrary-`(T, N, K)` window
      myopia (`nonWindowMyopic_not_entails`), both mixed-course directions
      (`aggregation_rule_not_entails_both`), non-trivial `rungAffected` separation, and
      `ScopeContinuationModel.continuation_trichotomy` (`<`, `=`, `>`).
    - **Layer 2 (`L2`):** `l1_nat_vs_l2_real_myopia_separation`, `real_myopia_not_entails`,
      `classical_zero_tv_coupled_value_blind` (both `tvDist = 0` + `FiberViabilitySplit` and
      coupled `C2FinState` orbit blindness), and `real_stochastic_expected_vs_floor_reversal`
      (`fairLotteryExpected` = `5` vs `3`, `<->` bridge to `ExpectedBetter`, and both `SwapInvariant`
      non-entailment directions).
    - **Layer 3 (`L3`):** Bell local-marginal coupled blindness and opposite-action impossibility despite
      `traceDist = 1` and orthogonality, `quantum_incompatible_povm_and_evaluative_firewall` (for any
      satisfiable qubit law `law`: no joint Pauli `(Z, X)` POVM, exact `Target` biconditional, and no
      unrestricted quantum continuation), and Bell non-separability. -/
theorem three_layer_evaluative_independence_synthesis :
    -- Layer 1: Universal independence, arbitrary-K window myopia, mixed non-entailment, intermediate rung, & scope trichotomy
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
          (Becoming.EvaluativeIndependence.rungAffected rel_return center affected)
          Becoming.EvaluativeIndependence.rungUnrestricted ∧
        (∀ p t f, affected p t f →
          Becoming.EvaluativeIndependence.rungAffected rel_return center affected p t f)) ∧
      (∀ m : Becoming.EvaluativeIndependence.ScopeContinuationModel,
        (m.wideContinuation < m.narrowContinuation ↔ m.feedbackSupport < m.downstreamSupport) ∧
        (m.wideContinuation = m.narrowContinuation ↔ m.feedbackSupport = m.downstreamSupport) ∧
        (m.narrowContinuation < m.wideContinuation ↔ m.downstreamSupport < m.feedbackSupport))) ∧
    -- Layer 2: L1/L2 myopia separation, real myopia non-entailment, classical zero-TV coupled blindness, & real risk bridge + reversals
    ((∀ {Pos F : Type} (p : Pos) (f : F) (T : Nat),
        (∀ w : Pos → Nat → F → Nat,
          Becoming.EvaluativeIndependence.PositiveWeight w →
          ¬ Becoming.EvaluativeIndependence.WindowDominated w T (w p 0 f + 1) 1) ∧
        (∀ K : ℝ, 0 < K →
          ∃ w : Nat → ℝ, RealPositiveWeight w ∧ ∀ N : Nat, RealWindowDominated w 0 N K)) ∧
      (∀ {D : Type} (law : D → Prop) {d : D} (K : ℝ), law d → 0 < K →
        ¬ (∀ d' (w : Nat → ℝ), law d' → RealPositiveWeight w →
            ∀ N : Nat, RealNonWindowMyopic w 0 N K)) ∧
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
    -- Layer 3: Bell local-marginal coupled blindness & action impossibility, dual qubit POVM & firewall laws, Bell non-separability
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
      (∀ {V : Type} (v₀ : V)
        (policy : Matrix (Fin 2) (Fin 2) ℂ → V → Bool)
        (upd : V → Matrix (Fin 2) (Fin 2) ℂ → V)
        (dynStep : DensityState (Fin 2 × Fin 2) → Bool → DensityState (Fin 2 × Fin 2)),
        (∀ ρ₁ ρ₂ a, partialTraceB ρ₁.mat = partialTraceB ρ₂.mat →
          partialTraceB (dynStep ρ₁ a).mat = partialTraceB (dynStep ρ₂ a).mat) →
        ∀ t : Nat,
          ¬ ((quantumLocalMarginalSystem policy upd dynStep).act
                (Becoming.EvaluativeIndependence.coupledOrbit
                  (quantumLocalMarginalSystem policy upd dynStep) bellPhiPlus v₀ t).1
                (Becoming.EvaluativeIndependence.coupledOrbit
                  (quantumLocalMarginalSystem policy upd dynStep) bellPhiPlus v₀ t).2 = true ∧
             (quantumLocalMarginalSystem policy upd dynStep).act
                (Becoming.EvaluativeIndependence.coupledOrbit
                  (quantumLocalMarginalSystem policy upd dynStep) bellPhiMinus v₀ t).1
                (Becoming.EvaluativeIndependence.coupledOrbit
                  (quantumLocalMarginalSystem policy upd dynStep) bellPhiMinus v₀ t).2 = false)) ∧
      traceDist bellPhiPlus bellPhiMinus = 1 ∧
      (bellPhiPlus.mat * bellPhiMinus.mat).trace = 0 ∧
      (∀ (law : DensityState (Fin 2) → Prop) {ρ₀ : DensityState (Fin 2)}, law ρ₀ →
        (¬ ∀ ρ : DensityState (Fin 2), law ρ →
            ∃ G : Bool × Bool → Matrix (Fin 2) (Fin 2) ℂ,
              (∀ ab, IsPosSemidef (G ab)) ∧
              G (true, true) + G (true, false) = projZ0 ∧
              G (false, true) + G (false, false) = projZ1 ∧
              G (true, true) + G (false, true) = projXPlus ∧
              G (true, false) + G (false, false) = projXMinus) ∧
        (∀ (Target : (Bool → DensityState (Fin 2) → Prop) → Prop),
            (∀ ρ qsig, law ρ → Target qsig) ↔ ∀ qsig, Target qsig) ∧
        (¬ ∀ (ρ : DensityState (Fin 2)) (qsig : Bool → DensityState (Fin 2) → Prop),
            law ρ → ∀ c ρ', qsig c ρ')) ∧
      ¬ IsSeparable bellPhiPlus) := by
  have hR := real_stochastic_expected_vs_floor_reversal
  refine ⟨⟨fun {_ _} _ _ {_ _} ind holds => ind.entails_iff_universal holds,
    fun {_ _ _} _ {_} T N K holds =>
      Becoming.EvaluativeIndependence.nonWindowMyopic_not_entails holds T N K,
    fun {_} _ {_} holds =>
      Becoming.EvaluativeIndependence.aggregation_rule_not_entails_both holds,
    fun {_ _} rel_return center affected hBy =>
      Becoming.EvaluativeIndependence.affected_strictly_weaker_yet_counts_every_dependent
        rel_return center affected hBy,
    fun m => m.continuation_trichotomy⟩,
    ⟨fun {_ _} p f T =>
      ⟨fun w hpos =>
        Becoming.EvaluativeIndependence.nat_positive_weight_not_uniformly_window_dominated p f T hpos,
       fun K hK => (l1_nat_vs_l2_real_myopia_separation p f T).2 K hK⟩,
     fun {_} law {_} K holds hK => real_myopia_not_entails holds K hK,
     ⟨(classical_zero_tv_coupled_value_blind () (fun _ _ => ()) (fun _ _ => ())
        (fun s _ => s) (fun _ _ _ h => h)).1,
      fun {_ _} v₀ policy upd dynStep hStep =>
        (classical_zero_tv_coupled_value_blind v₀ policy upd dynStep hStep).2⟩,
     hR.2.1,
     hR.2.2⟩,
    ⟨fun {_ _} v₀ policy upd dynStep hStep t =>
      let h := quantum_local_marginal_coupled_value_blind v₀ policy upd dynStep hStep
      ⟨(h.1 t).2.1, (h.1 t).2.2⟩,
     fun {_} v₀ policy upd dynStep hStep t =>
      quantum_local_marginal_cannot_split_bell_action v₀ policy upd dynStep hStep t,
     bell_traceDist_eq_one,
     bell_trace_mul_zero,
     fun law {_} holds =>
      let hQ := quantum_incompatible_povm_and_evaluative_firewall holds
      ⟨hQ.1, hQ.2.1, hQ.2.2.1⟩,
     bell_not_separable⟩⟩

end QuantumOperatorLayer
