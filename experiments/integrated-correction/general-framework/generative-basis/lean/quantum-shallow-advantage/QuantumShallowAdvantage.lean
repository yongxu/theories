import QuantumShallowAdvantage.ClassicalLightCone
import QuantumShallowAdvantage.MerminPeresL1
import QuantumShallowAdvantage.GHZQuantumPrimitives
import QuantumShallowAdvantage.QNC0GridProtocol
import QuantumShallowAdvantage.RandomizedSeparation
import QuantumShallowAdvantage.NoisyCSSMerminPeres
import Becoming.FinitePrefixFirewall
import OperationalSpace.Base

/-!
# BGK1 & BGK2 Root Barrel: Unconditional & Noisy `QNC^0` Separation (`QuantumShallowAdvantage`)

Integrates the BGK1 submodules and the BGK2 noisy rotated-surface CSS Mermin-Peres extension
with Becoming's L0/L1 firewalls:
1. **Unconditional `QNC^0` vs. Randomized `NC^0` Master Theorem (`bgk_headline_separation`):**
   - Lower layer (`ClassicalLightCone`, `0` axioms): deterministic classical circuits of depth `d`,
     fan-in `K`, and unbounded fan-out win at most `3 * |Valid| + 27 * K^d * L^6`.
   - Quantum layer (`GHZQuantumPrimitives`, `QNC0GridProtocol`): our explicit `depth = 5`,
     2D nearest-neighbor quantum circuit `bgkGridCircuit` achieves exact Born winning probability `1`
     on every valid instance `spec : ValidGridSpec L` and `GHZPromise x₁ x₂ x₃`, grounded in the
     maximally mixed single-qubit marginal (`partialTraceB ghzDensity.mat = (1/2) • 1`).
   - Separation (`RandomizedSeparation`): randomized `NC^0` mixtures suffer the ceiling
     `3/4 + 27 * K^d * L^4 / (4 * (L - 1)^2 * (L - 2)^2 * (L - 3))`, staying strictly below `7/8`
     for `1728 * K^d + 6 ≤ L`, forcing classical depth `d ≥ log (L / 1728) / log K = Ω(log L)`.
2. **Firewall 1 — Model–World Boundary (`bgk_finite_grid_prefix_wall`,
   `bgk_sound_monitor_passes_hardware_collapse`):**
   Finite grid fidelity benchmarks (`prefixTrace T`) cannot certify eternal fidelity or avoid
   passing delayed hardware collapse.
3. **Firewall 2 — Is–Ought Boundary (`bgk_evaluative_non_entails`,
   `bgk_cannot_entail_target`):**
   Descriptive circuit-complexity separation `BGKLaw` never entails `Becoming.Unrestricted` or
   an arbitrary evaluative target (`Dynamics ⊭ Orientation`).
4. **Complexity Boundary (`bgk_separation_cannot_entail_p_ne_bqp`):**
   An unconditional shallow-depth `QNC^0 ≠ NC^0` theorem holds invariantly across any Boolean
   world parameter modeling `P ≠ BQP` vs. `P = BQP`, and therefore never entails `P ≠ BQP`.
-/

namespace QuantumShallowAdvantage

/-! ## Section 1: Flagship Headline Separation & Marginal Blindness Master Summary -/

/-- **Flagship BGK Master Separation (`bgk_headline_separation`):**
For any classical depth `d` and fan-in `K` (`2 ≤ K`) and any grid size `L ≥ 1728 * K ^ d + 6`:
1. Every randomized depth-`d`, fan-in-`K`, unbounded-fan-out classical circuit fails to reach `7/8`
   average winning probability (`avgClassicalWinProb R < 7/8`) while obeying the concrete ceiling
   `3 / 4 + 27 * K^d * L^4 / (4 * (L - 1)^2 * (L - 2)^2 * (L - 3))`.
2. Any randomized circuit of depth `d'` and fan-in `K'` (`2 ≤ K'`) achieving `≥ 7/8` must obey
   the logarithmic depth lower bound `Real.log ((L : ℝ) / 1728) / Real.log (K' : ℝ) ≤ d'`.
3. Every valid 2D-grid instance and GHZ promise triple is solved with exact Born probability `1`
   by the constant-depth (`depth = 5`), 2D-local quantum protocol `bgkGridCircuit`. -/
theorem bgk_headline_separation (K d : Nat) (L : Nat) (hL : 1728 * K ^ d + 6 ≤ L) :
    (∀ m (R : RandomizedGridCircuit L K d m),
      avgClassicalWinProb R ≤
        (3 / 4 : ℝ) +
          (27 * (K : ℝ) ^ d * (L : ℝ) ^ 4) /
            (4 * (((L : ℝ) - 1) ^ 2 * ((L : ℝ) - 2) ^ 2 * ((L : ℝ) - 3))) ∧
      avgClassicalWinProb R < (7 / 8 : ℝ)) ∧
    (∀ K' d' m', 2 ≤ K' → ∀ (R' : RandomizedGridCircuit L K' d' m'),
      (7 / 8 : ℝ) ≤ avgClassicalWinProb R' →
      Real.log ((L : ℝ) / 1728) / Real.log (K' : ℝ) ≤ (d' : ℝ)) ∧
    (∀ (spec : ValidGridSpec L) (x₁ x₂ x₃ : Bool),
      GHZPromise x₁ x₂ x₃ →
      (bgkGridCircuit L spec x₁ x₂ x₃).depth = 5 ∧
      (∀ lay ∈ (bgkGridCircuit L spec x₁ x₂ x₃).layers, PairwiseDisjoint lay.gates) ∧
      (∀ lay ∈ (bgkGridCircuit L spec x₁ x₂ x₃).layers, ∀ g ∈ lay.gates, GateIsGridLocal g) ∧
      bgkGridWinProb L spec x₁ x₂ x₃ = 1) := by
  have hSep := bgk_unconditional_qnc0_vs_nc0_separation K d L hL
  refine ⟨fun m R => ⟨bgk_randomized_nc0_upper_bound (by omega) R, hSep.1 m R⟩,
          fun K' d' m' hK' R' hWin => bgk_classical_depth_log_lower_bound (by omega) hK' R' hWin,
          hSep.2⟩

/-- **Marginal-Blindness Anchor (`bgk_ghz_marginal_blindness`):**
Re-exports the exact partial-trace link from `QuantumOperatorLayer.PartialTrace`: every qubit
marginal of the BGK GHZ seed statevector `ghzDensity` is maximally mixed `(1/2) • 1`. -/
theorem bgk_ghz_marginal_blindness :
    QuantumOperatorLayer.partialTraceB ghzDensity.mat = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  ghzDensity_single_marginal_maximally_mixed

/-! ## Section 2: Firewall 1 — Model–World Boundary (Finite Benchmarks `⊭` Eternal Fidelity) -/

/-- Horizon-`T` prefix projection of an infinite hardware benchmark fidelity trace. -/
def prefixTrace (T : Nat) (tr : Nat → Bool) : Nat → Bool :=
  fun t => if decide (t < T) then tr t else false

/-- Eternal hardware fidelity across all future steps / lattice scales. -/
def AlwaysFidelitous (tr : Nat → Bool) : Prop :=
  ∀ t : Nat, tr t = true

/-- Ideal drift-free trace. -/
def idealHardware : Nat → Bool := fun _ => true

/-- Adversarial hardware trace agreeing with `idealHardware` on steps `< T` and failing at step `T`. -/
def collapseAfterHardware (T : Nat) : Nat → Bool :=
  fun t => decide (t < T)

theorem ideal_collapse_prefix_agree (T : Nat) :
    prefixTrace T idealHardware = prefixTrace T (collapseAfterHardware T) := by
  funext t
  unfold prefixTrace idealHardware collapseAfterHardware
  cases decide (t < T) <;> simp

theorem idealHardware_alwaysFidelitous : AlwaysFidelitous idealHardware :=
  fun _ => rfl

theorem collapseAfterHardware_fails (T : Nat) : ¬ AlwaysFidelitous (collapseAfterHardware T) := by
  intro hAll
  have hFalse : collapseAfterHardware T T = true := hAll T
  have hLt : T < T := of_decide_eq_true hFalse
  exact Nat.lt_irrefl T hLt

/-- **Firewall 1 (`bgk_finite_grid_prefix_wall`):**
Any certificate factoring through horizon-`T` hardware fidelity benchmarks (`prefixTrace T`)
either falsely certifies delayed hardware collapse (`collapseAfterHardware T`) or refuses to
certify `idealHardware`; no finite-horizon test can be both complete and sound. -/
theorem bgk_finite_grid_prefix_wall (T : Nat) (cert : (Nat → Bool) → Prop)
    (hClosed : Becoming.Kernel.Modal.Closed
      (fun a b => prefixTrace T a = prefixTrace T b) cert) :
    ((∀ tr, cert tr → AlwaysFidelitous tr) → ¬ cert idealHardware) ∧
    ((∀ tr, AlwaysFidelitous tr → cert tr) → cert (collapseAfterHardware T)) ∧
    ¬ ((∀ tr, AlwaysFidelitous tr → cert tr) ∧ (∀ tr, cert tr → AlwaysFidelitous tr)) :=
  Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier
    (Agree := fun a b => prefixTrace T a = prefixTrace T b)
    (ideal_collapse_prefix_agree T)
    idealHardware_alwaysFidelitous (collapseAfterHardware_fails T) cert hClosed

/-- **No-Green-Light Monitor Theorem (`bgk_sound_monitor_passes_hardware_collapse`):**
Every sound finite-prefix hardware monitor (`refutes : (Nat → Bool) → Bool`) passes delayed
collapse `collapseAfterHardware T`. -/
theorem bgk_sound_monitor_passes_hardware_collapse (T : Nat) (refutes : (Nat → Bool) → Bool)
    (hSound : ∀ tr, AlwaysFidelitous tr → refutes (prefixTrace T tr) = false) :
    refutes (prefixTrace T (collapseAfterHardware T)) = false :=
  Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad prefixTrace T (ideal_collapse_prefix_agree T)
    idealHardware_alwaysFidelitous refutes hSound

/-! ## Section 3: Firewall 2 — Is–Ought Boundary & Complexity-Boundary Non-Entailment -/

/-- Circuit specification parameter `(K, d)` for descriptive BGK separation laws. -/
structure BGKSystem : Type where
  K : Nat
  d : Nat

/-- Descriptive separation law asserted of a circuit parameter `(K, d)`. -/
def BGKLaw (s : BGKSystem) : Prop :=
  ∀ L, 1728 * s.K ^ s.d + 6 ≤ L →
    ∀ m (R : RandomizedGridCircuit L s.K s.d m), avgClassicalWinProb R < (7 / 8 : ℝ)

/-- Canonical realized BGK circuit system `(K = 2, d = 3)`. -/
def bgkWitnessSystem : BGKSystem := ⟨2, 3⟩

theorem bgkWitnessSystem_holds : BGKLaw bgkWitnessSystem :=
  fun L hL => (bgk_unconditional_qnc0_vs_nc0_separation 2 3 L hL).1

/-- Evaluative-independence witness pairing the true BGK separation theorem `BGKLaw` with an
adverse evaluation falsifying `Becoming.Unrestricted`. -/
def bgkEvaluativeWitness : OperationalSpace.MetaethicalFirewallWitness Unit Unit BGKSystem where
  Law := BGKLaw
  d := bgkWitnessSystem
  holds := bgkWitnessSystem_holds
  p := ()
  f := ()
  adverseEval := fun _ _ _ => False
  notUnrestricted := fun h => h ((), 0, ())

/-- **Firewall 2 (`bgk_evaluative_non_entails`):**
The unconditional `QNC^0` vs. `NC^0` theorem `BGKLaw` does not entail `Becoming.Unrestricted`,
via `OperationalSpace.metaethical_firewall_universal`. -/
theorem bgk_evaluative_non_entails :
    ¬ (∀ s' (sig : Unit → Nat → Unit → Prop), BGKLaw s' → Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted bgkEvaluativeWitness.adverseEval :=
  OperationalSpace.metaethical_firewall_universal bgkEvaluativeWitness

/-- **Normative Target Non-Entailment (`bgk_cannot_entail_target`):**
If `Target s v₀` fails at any evaluation `v₀ : V`, `BGKLaw` cannot entail `Target`. -/
theorem bgk_cannot_entail_target {V : Type} (Target : BGKSystem → V → Prop) (v₀ : V)
    (hFail : ¬ Target bgkWitnessSystem v₀) :
    ¬ (∀ s v, BGKLaw s → Target s v) := by
  have hInd : Becoming.Kernel.Modal.ParamIndep (fun (s : BGKSystem) (_ : V) => BGKLaw s) :=
    fun _ _ _ h => h
  exact hInd.cannot_entail_dep (v := v₀) bgkWitnessSystem_holds hFail

/-- **Complexity-Boundary Non-Entailment (`QNC^0 ≠ NC^0 ⊭ P ≠ BQP`):**
Evaluating `BGKLaw` against any Boolean world-parameter `pNeBQP : Bool` modeling whether
`P ≠ BQP` holds (`true`) or fails (`false`), the shallow separation theorem is invariant in
`pNeBQP` and therefore cannot entail `pNeBQP = true`. -/
theorem bgk_separation_cannot_entail_p_ne_bqp :
    ¬ (∀ s (pNeBQP : Bool), BGKLaw s → pNeBQP = true) := by
  have hInd : Becoming.Kernel.Modal.ParamIndep (fun (s : BGKSystem) (_ : Bool) => BGKLaw s) :=
    fun _ _ _ h => h
  exact hInd.cannot_entail (v := true) bgkWitnessSystem_holds (v₀ := false) Bool.noConfusion

/-- **BGK2 Master Separation Package (`bgk2_headline_noisy_css_separation`):**
    Combines the randomized `8/9` Mermin-Peres LHV ceiling, exact noiseless 4-qubit
    `{CNOT, H, Z-meas}` Born win `= 1`, odd-`d = 2t + 1` rotated-surface `[[d^2, 1, d]]`
    decoded noisy CSS game win lower bound `>= 91/100 > 8/9` at `q0 = 1/40`,
    and the explicit scope-label Firewalls against 3D RHG and `P != BQP`. -/
theorem bgk2_headline_noisy_css_separation :
    (∀ rng : RandomizedMPStrategy, mpRandomizedAvgWinProb rng ≤ (8 : ℝ) / 9) ∧
    (∀ r c : MPIdx, mpQuantumQueryWinProb r c = 1) ∧
    fourPatchLowWeightProb 3 1 ((1 : ℝ) / 40) ≥ (91 : ℝ) / 100 ∧
    (∀ r c : MPIdx, (8 : ℝ) / 9 < fourPatchDecodedGameWinProb r c 1 ((1 : ℝ) / 40)) ∧
    ¬ (∀ w : BGK2Witness, BGK2NoisyLaw w → w.provesFull3DRHGFaultTolerance = true) ∧
    ¬ (∀ w : BGK2Witness, BGK2NoisyLaw w → w.establishesPNeBQP = true) :=
  ⟨mp_randomized_lhv_le_eight_ninths,
   mp_quantum_win_prob_one,
   noisy_css_d3_beats_eight_ninths_at_q0.1,
   noisy_css_d3_beats_eight_ninths_at_q0.2.1,
   bgk2_code_capacity_prep_not_entails_full_rhg,
   bgk2_noisy_separation_not_entails_p_ne_bqp⟩

end QuantumShallowAdvantage
