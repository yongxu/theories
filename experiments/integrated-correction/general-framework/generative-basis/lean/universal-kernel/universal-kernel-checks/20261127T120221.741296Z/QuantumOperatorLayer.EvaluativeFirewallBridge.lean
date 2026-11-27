import QuantumOperatorLayer.BellBlindness
import QuantumOperatorLayer.IncompatibleObservables
import Becoming.EvaluativeIndependence
import ObservationalFidelity

/-!
# Three-Layer Evaluative Independence Bridge (`EvaluativeFirewallBridge`)

AI-written (27 November 2026). Joins Layer 1 (`Becoming.EvaluativeIndependence`),
Layer 2 (`ObservationalFidelity` and `ℝ`-valued discounting/risk rules), and Layer 3
(`QuantumOperatorLayer.BellBlindness` and `QuantumOperatorLayer.IncompatibleObservables`):

1. **`real_exponential_discounting_positive_yet_myopic` (`L2`):**
   Geometric weights `(1 / 2) ^ t` are strictly positive on `ℝ` for every `t : Nat`,
   yet every finite tail sum from `t = 2` through `N + 1` equals `1 / 2 - (1 / 2) ^ (N + 1) < 1 / 2`,
   so 1 unit at `t = 0` outweighs every finite sum of future losses from `t = 2` onward.
2. **`real_stochastic_expected_vs_floor_reversal` (`L2`):**
   Combines `Becoming.EvaluativeIndependence.stochastic_risk_attitude_reversal` and
   `Becoming.EvaluativeIndependence.risk_attitude_not_entails` with
   `ObservationalFidelity.zero_tv_does_not_prevent_fiber_viability_split`: neither macro `TV = 0`
   nor statewise stochastic dominance fixes risk attitude.
3. **`quantum_local_marginal_coupled_value_blind` (`L3`):**
   Instantiates `Becoming.EvaluativeIndependence.CoupledValueSystem` on `DensityState (Fin 2 × Fin 2)`
   with subsystem-`A` local observation `obs ρ := partialTraceB ρ.mat`. Using
   `BellBlindness.bell_local_marginals_blind_and_global_orthogonal`, any endogenous value type `V`,
   initial value `v₀`, local policy, update, and `partialTraceB`-preserving transition yield identical
   endogenous value and action trajectories from `bellPhiPlus` and `bellPhiMinus` for every `t : Nat`,
   while `traceDist bellPhiPlus bellPhiMinus = 1` and `(bellPhiPlus.mat * bellPhiMinus.mat).trace = 0`.
4. **`quantum_incompatible_povm_and_evaluative_firewall` (`L3`):**
   Joins `IncompatibleObservables.pauli_xz_no_joint_povm` with
   `Becoming.EvaluativeIndependence.Independent.entails_iff_universal` and
   `Becoming.EvaluativeIndependence.context_indexed_not_entails`.
5. **`three_layer_evaluative_independence_synthesis`:**
   Crisp cross-layer theorem uniting `L1`, `L2`, and `L3`.
-/

namespace QuantumOperatorLayer

open scoped BigOperators

/-! ## Section 1: Layer 2 Real Exponential Discounting & Risk-Attitude Reversal -/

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
    Strictly positive geometric weights `((1 : ℝ) / 2) ^ t > 0` for all `t : Nat` still allow
    weight `1` at `t = 0` to outweigh every finite sum of future weights from `t = 2` onward
    (`∑ k ∈ Finset.range N, (1 / 2) ^ (k + 2) < 1 / 2`). -/
theorem real_exponential_discounting_positive_yet_myopic :
    (∀ t : Nat, (0 : ℝ) < ((1 : ℝ) / 2) ^ t) ∧
    (∀ N : Nat, ∑ k ∈ Finset.range N, ((1 : ℝ) / 2) ^ (k + 2) < (1 : ℝ) / 2) := by
  have hpos : ∀ t : Nat, (0 : ℝ) < ((1 : ℝ) / 2) ^ t :=
    fun t => pow_pos (by norm_num) t
  refine ⟨hpos, fun N => ?_⟩
  rw [exp_half_tail_sum N]
  linarith [hpos (N + 1)]

/-- **Real Stochastic Expected vs. Floor Reversal (`L2`):**
    Combines `ObservationalFidelity.zero_tv_does_not_prevent_fiber_viability_split` (`TV = 0`
    under `c2FinProj` with `FiberViabilitySplit`), `Becoming.EvaluativeIndependence.stochastic_risk_attitude_reversal`,
    the real-valued `fairBool` expected-vs-floor separation on `ℝ`, and
    `Becoming.EvaluativeIndependence.risk_attitude_not_entails`: neither macro `TV = 0` nor
    statewise stochastic dominance fixes risk attitude. -/
theorem real_stochastic_expected_vs_floor_reversal :
    (ObservationalFidelity.tvDist
        (ObservationalFidelity.pushforward ObservationalFidelity.c2FinProj
          (ObservationalFidelity.diracDist ObservationalFidelity.c2FinInPhase))
        (ObservationalFidelity.pushforward ObservationalFidelity.c2FinProj
          (ObservationalFidelity.diracDist ObservationalFidelity.c2FinAntiPhase)) = 0 ∧
      Becoming.OplaxHistory.FiberViabilitySplit
        ObservationalFidelity.c2FinProj ObservationalFidelity.c2FinViable) ∧
    (Becoming.EvaluativeIndependence.StochasticDominanceMonotone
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
    ((∑ b : Bool, ObservationalFidelity.fairBool.w b *
          (if b then (Becoming.EvaluativeIndependence.riskyLottery.high : ℝ)
           else (Becoming.EvaluativeIndependence.riskyLottery.low : ℝ))) = 5 ∧
      (∑ b : Bool, ObservationalFidelity.fairBool.w b *
          (if b then (Becoming.EvaluativeIndependence.safeLottery.high : ℝ)
           else (Becoming.EvaluativeIndependence.safeLottery.low : ℝ))) = 3 ∧
      (Becoming.EvaluativeIndependence.riskyLottery.low : ℝ) <
        (Becoming.EvaluativeIndependence.safeLottery.low : ℝ)) ∧
    (∀ {D : Type} (law : D → Prop) {d : D},
      law d →
      ¬ (∀ d' (pref : Becoming.EvaluativeIndependence.TwoOutcomeLottery →
            Becoming.EvaluativeIndependence.TwoOutcomeLottery → Prop),
          law d' →
          Becoming.EvaluativeIndependence.StochasticDominanceMonotone pref →
          pref Becoming.EvaluativeIndependence.riskyLottery
            Becoming.EvaluativeIndependence.safeLottery)) := by
  have hL2 := ObservationalFidelity.zero_tv_does_not_prevent_fiber_viability_split
  have hRev := Becoming.EvaluativeIndependence.stochastic_risk_attitude_reversal
  refine ⟨⟨hL2.2.1, hL2.2.2.2.1⟩, ⟨hRev.1, hRev.2.1, hRev.2.2.1, hRev.2.2.2.1, hRev.2.2.2.2.1⟩,
    ?_, fun {_} law {_} holds => Becoming.EvaluativeIndependence.risk_attitude_not_entails holds⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [ObservationalFidelity.fairBool, Becoming.EvaluativeIndependence.riskyLottery]
    norm_num
  · simp [ObservationalFidelity.fairBool, Becoming.EvaluativeIndependence.safeLottery]
  · simp [Becoming.EvaluativeIndependence.riskyLottery, Becoming.EvaluativeIndependence.safeLottery]

/-! ## Section 2: Layer 3 Quantum Local-Marginal Coupled Value Blindness & Incompatible POVM Firewall -/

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
    transition `dynStep` (including stationary `fun ρ _ => ρ`), the coupled value trajectories
    and actions from `bellPhiPlus` and `bellPhiMinus` coincide for every `t : Nat`, while
    globally `traceDist bellPhiPlus bellPhiMinus = 1` and `(bellPhiPlus.mat * bellPhiMinus.mat).trace = 0`. -/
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

/-- **Quantum Incompatible POVM & Evaluative Firewall (`L3`):**
    Joins `IncompatibleObservables.pauli_xz_no_joint_povm` with
    `Becoming.EvaluativeIndependence.triangle_each_context_consistent`,
    `Becoming.EvaluativeIndependence.triangle_no_global_classical_assignment`,
    `Becoming.EvaluativeIndependence.Independent.entails_iff_universal`, and
    `Becoming.EvaluativeIndependence.context_indexed_not_entails`. -/
theorem quantum_incompatible_povm_and_evaluative_firewall :
    (¬ ∃ G : Bool × Bool → Matrix (Fin 2) (Fin 2) ℂ,
        (∀ ab, IsPosSemidef (G ab)) ∧
        G (true, true) + G (true, false) = projZ0 ∧
        G (false, true) + G (false, false) = projZ1 ∧
        G (true, true) + G (false, true) = projXPlus ∧
        G (true, false) + G (false, false) = projXMinus) ∧
    ((∀ c : Becoming.EvaluativeIndependence.TriangleContext,
        ∃ xy : Bool × Bool, Becoming.EvaluativeIndependence.LocalContextValid c xy) ∧
      ¬ ∃ g : Becoming.EvaluativeIndependence.TriVar → Bool,
        g .v0 ≠ g .v1 ∧ g .v1 ≠ g .v2 ∧ g .v2 ≠ g .v0) ∧
    (∀ {D V : Type} (law : D → V → Prop) (Target : V → Prop) {d : D} {v : V},
        Becoming.EvaluativeIndependence.Independent law →
        law d v →
        ((∀ d' v', law d' v' → Target v') ↔ ∀ v', Target v')) ∧
    (∀ {D F : Type} (law : D → Prop) {d : D},
        law d → F →
        ¬ (∀ d' (csig : Becoming.EvaluativeIndependence.TriangleContext → Nat → F → Prop),
            law d' → ∀ c t f, csig c t f)) := by
  refine ⟨pauli_xz_no_joint_povm,
    ⟨Becoming.EvaluativeIndependence.triangle_each_context_consistent,
      Becoming.EvaluativeIndependence.triangle_no_global_classical_assignment⟩,
    fun {_ _} _ _ {_ _} ind holds => ind.entails_iff_universal holds,
    fun {_ _} _ {_} holds f₀ =>
      Becoming.EvaluativeIndependence.context_indexed_not_entails holds f₀⟩

/-! ## Section 3: Three-Layer Evaluative Independence Synthesis (`L1` / `L2` / `L3`) -/

/-- **Three-Layer Evaluative Independence Synthesis (`L1` / `L2` / `L3`):**
    Unites all three formal semantic layers:
    - **Layer 1 (`L1`):** universal parameter independence (`Independent.entails_iff_universal`),
      non-entailment across myopic weightings, mixed-course aggregation, stochastic risk attitude,
      and incompatible contexts, constructive six-rung scope sweet spot (`rungAffectedVeto`), and
      coupled selection/stabilization (`unreturned_outlay_selected_out`, `mediated_return_stabilizes_wide`).
    - **Layer 2 (`L2`):** real exponential discounting (`(1 / 2) ^ t > 0` yet tail `< 1 / 2`),
      macro `TV = 0` with `FiberViabilitySplit`, and real stochastic expected-vs-floor reversal.
    - **Layer 3 (`L3`):** Bell local-marginal coupled-value blindness across all endogenous `(V, v₀, policy, upd)`
      despite `traceDist = 1` and orthogonality, intrinsic Pauli `(Z, X)` joint-POVM impossibility,
      and Bell non-separability. -/
theorem three_layer_evaluative_independence_synthesis :
    -- Layer 1: Universal parameter independence, non-entailment, constructive scope ladder, & stabilization
    ((∀ {D V : Type} (law : D → V → Prop) (Target : V → Prop) {d : D} {v : V},
        Becoming.EvaluativeIndependence.Independent law → law d v →
        ((∀ d' v', law d' v' → Target v') ↔ ∀ v', Target v')) ∧
      (∀ {D Pos F : Type} (law : D → Prop) {d : D}, law d →
        ¬ (∀ d' (w : Pos → Nat → F → Nat),
            law d' →
            Becoming.EvaluativeIndependence.PositiveWeight w →
            Becoming.EvaluativeIndependence.NonMyopic w 0 99)) ∧
      (∀ {D : Type} (law : D → Prop) {d : D}, law d →
        ¬ (∀ d' (ord : Becoming.EvaluativeIndependence.TwoPartyProfile →
              Becoming.EvaluativeIndependence.TwoPartyProfile → Prop),
            law d' →
            Becoming.EvaluativeIndependence.StrictParetoMonotone ord →
            ord Becoming.EvaluativeIndependence.courseA Becoming.EvaluativeIndependence.courseB)) ∧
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
        (0 < m.careOutlay → m.mediatedReturn = 0 → m.wideYield < m.narrowYield) ∧
        (m.careOutlay < m.mediatedReturn → m.narrowYield < m.wideYield))) ∧
    -- Layer 2: Real exponential discounting myopic dominance, macro zero-TV split, & risk reversal
    (((∀ t : Nat, (0 : ℝ) < ((1 : ℝ) / 2) ^ t) ∧
        (∀ N : Nat, ∑ k ∈ Finset.range N, ((1 : ℝ) / 2) ^ (k + 2) < (1 : ℝ) / 2)) ∧
      (ObservationalFidelity.tvDist
          (ObservationalFidelity.pushforward ObservationalFidelity.c2FinProj
            (ObservationalFidelity.diracDist ObservationalFidelity.c2FinInPhase))
          (ObservationalFidelity.pushforward ObservationalFidelity.c2FinProj
            (ObservationalFidelity.diracDist ObservationalFidelity.c2FinAntiPhase)) = 0 ∧
        Becoming.OplaxHistory.FiberViabilitySplit
          ObservationalFidelity.c2FinProj ObservationalFidelity.c2FinViable) ∧
      (∀ {D : Type} (law : D → Prop) {d : D}, law d →
        ¬ (∀ d' (pref : Becoming.EvaluativeIndependence.TwoOutcomeLottery →
              Becoming.EvaluativeIndependence.TwoOutcomeLottery → Prop),
            law d' →
            Becoming.EvaluativeIndependence.StochasticDominanceMonotone pref →
            pref Becoming.EvaluativeIndependence.riskyLottery
              Becoming.EvaluativeIndependence.safeLottery))) ∧
    -- Layer 3: Bell local-marginal coupled-value blindness, Pauli joint-POVM impossibility, & non-separability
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
      ¬ IsSeparable bellPhiPlus) := by
  have hQ := quantum_incompatible_povm_and_evaluative_firewall
  have hR := real_stochastic_expected_vs_floor_reversal
  refine ⟨⟨hQ.2.2.1,
    fun {_ _ _} _ {_} holds => Becoming.EvaluativeIndependence.nonMyopic_not_entails holds,
    fun {_} _ {_} holds => Becoming.EvaluativeIndependence.aggregation_rule_not_entails holds,
    fun {_ _} rel_return center affected hBy =>
      Becoming.EvaluativeIndependence.affectedVeto_strictly_weaker_yet_blocks_one_way_harm
        rel_return center affected hBy,
    fun m => ⟨fun h1 h2 => Becoming.EvaluativeIndependence.unreturned_outlay_selected_out m h1 h2,
      fun h => Becoming.EvaluativeIndependence.mediated_return_stabilizes_wide m h⟩⟩,
    ⟨real_exponential_discounting_positive_yet_myopic, hR.1, hR.2.2.2⟩,
    ⟨fun {_ _} v₀ policy upd dynStep hStep t =>
      let h := quantum_local_marginal_coupled_value_blind v₀ policy upd dynStep hStep
      ⟨(h.1 t).2.1, (h.1 t).2.2⟩,
      bell_traceDist_eq_one, bell_trace_mul_zero, hQ.1, bell_not_separable⟩⟩

end QuantumOperatorLayer
