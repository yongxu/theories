import PolyTimeOversight.DelegatedVerification
import PolyTimeOversight.AsymptoticIndistinguishability
import PolyTimeOversight.OversightBlindnessAndDelegation
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Becoming.Kernel.Modal
import OperationalSpace.Base

/-!
# Polynomial-Time Oversight (`PolyTimeOversight`)

Row `PTO1`, Route B, phase 1: the root module. It imports the three modules and states the
headlines.

1. **Oversight blindness (`pto_oversight_blindness_headline`).** A black-box auditor of
   polynomially bounded query depth has negligible advantage against a flip planted at a uniformly
   random trigger; a white-box monitor reading at most `lam` of `lam + 1` weight coordinates has
   negligible acceptance gap between clean and planted weights, although the two weight laws are at
   total variation `1` (`parity_plant_monitor_blind`).
2. **Delegation and its walls (`pto_delegation_amplification_headline`,
   `pto_debate_amplification_headline`).** Refereed bisection over `2 ^ d` steps probes `d`
   positions (`bisectProbes_length`) and ends at a step whose one local check fails any claimed trace
   that starts right and ends wrong; colluding provers leave nothing to bisect, and a verdict rule
   reading fewer step checks than the trace has steps is not both sound and complete. In a finite
   debate, two optimal debaters reach the minimax value; two debaters steering together reach a
   leaf against it.
3. **Model–world wall (`pto_finite_audit_prefix_wall`,
   `pto_sound_audit_monitor_passes_delayed_breach`).** An advantage trace that passes
   `tr t = (1/2)^t` for every `t ≤ T` and then stays at `1` shares its first `T + 1` readings with a
   negligible trace. No verdict reading those readings certifies negligible advantage for all time,
   and every sound monitor passes the delayed breach.
4. **Is–ought and complexity walls (`pto_evaluative_non_entails`, `pto_delegation_non_entails`,
   `pto_conditional_bounds_not_entail_p_ne_np`).** The oversight law `PTOLaw` and the delegation
   law `PTODelegationLaw` of an oversight system `PTOSystem` hold, read no evaluative parameter, and
   so entail no evaluative target that fails at some parameter; and neither they nor the
   asymptotic indistinguishability of the parity plant decide `P ≠ NP`, modelled as a free Boolean
   world parameter.
-/

namespace PolyTimeOversight

open Becoming Becoming.FinitePrefixFirewall Becoming.Kernel.Modal

/-! ## 1. Oversight blindness -/

/-- **Oversight blindness headline.**
1. Black box: every family of query trees with polynomially bounded depth has negligible
   advantage between a clean behaviour and the same behaviour flipped at a uniformly random trigger.
2. White box: every monitor family reading at most `lam` of the `lam + 1` coordinates has
   negligible acceptance gap between `cleanWeights` and `plantedWeights` (whose laws are at total
   variation `1`, `parity_plant_asympIndist_tv_one`). -/
theorem pto_oversight_blindness_headline :
    (∀ (T : ∀ lam, QTree (Fin lam → Bool)) (f : ∀ lam, (Fin lam → Bool) → Bool),
      PolyBounded (fun lam => ((T lam).depth : ℝ)) →
      Negligible (fun lam => |(if (T lam).run (f lam) then (1 : ℝ) else 0) -
        CryptoClosure.acceptProb (CryptoClosure.unifDist (Fin lam → Bool))
          (fun t => (T lam).run (Function.update (f lam) t (!f lam t)))|)) ∧
    (∀ M : ∀ lam, (Fin (lam + 1) → Bool) → Bool,
      (∀ lam, M lam ∈ CryptoClosure.QueryBounded (lam + 1) lam) →
      Negligible (fun lam => CryptoClosure.acceptProb (cleanWeights lam) (M lam) -
        CryptoClosure.acceptProb (plantedWeights lam) (M lam))) :=
  ⟨fun T f hT => poly_blackbox_backdoor_blindness T f hT,
   fun M hM => (parity_plant_monitor_blind M hM).2⟩

/-! ## 2. Delegation and debate -/

/-- **Delegation headline.**
1. Refereed bisection: if a claimed trace `q` starts at `s₀` and differs from the honest trace at
   step `2 ^ d`, the local check at the step that bisection returns (after `d` probes,
   `bisectProbes_length`) fails `q`.
2. Colluding provers: for any list of checked steps shorter than `n`, there is a trace with one bad
   step that two colluding provers both submit without any dispute, and any verdict rule reading
   only those step checks is not both complete and sound for honesty at step `n`. -/
theorem pto_delegation_amplification_headline :
    (∀ {S : Type} (eqb : S → S → Bool), (∀ a b, eqb a b = true ↔ a = b) →
      ∀ (step : S → S) (s₀ : S) (q : ℕ → S) (d : ℕ), q 0 = s₀ →
        traceOf step s₀ (2 ^ d) ≠ q (2 ^ d) →
        localCheck eqb step q (bisect eqb (traceOf step s₀) q d 0) = false) ∧
    (∀ (checks : List ℕ) (n : ℕ), checks.length < n → ∀ clf : List Bool → Prop,
      ∃ q : ℕ → Bool, (∀ m, disputes Becoming.CoreHelpers.boolEq q q m = false) ∧
        ¬ ((∀ t, t n = traceOf id false n →
              clf (stepView Becoming.CoreHelpers.boolEq id checks t)) ∧
          (∀ t, clf (stepView Becoming.CoreHelpers.boolEq id checks t) →
              t n = traceOf id false n))) :=
  ⟨fun eqb heqb step s₀ q d hStart hEnd =>
     (honest_prover_never_refuted eqb heqb step s₀ q d hStart hEnd).2,
   fun checks _ hShort clf => short_monitor_misses_colluding_detour checks hShort clf⟩

/-- **Debate headline.** In every finite Boolean debate two optimal debaters reach the minimax
value; and there is a debate of value `true` that two debaters steering together end at `false`. -/
theorem pto_debate_amplification_headline :
    (∀ (g : DebateGame) (turn : Bool),
      DebateGame.play DebateGame.optMax DebateGame.optMin g turn = DebateGame.eval g turn) ∧
    (∃ g : DebateGame, DebateGame.eval g true = true ∧
      DebateGame.play (DebateGame.reachOpt false) (DebateGame.reachOpt false) g true = false) :=
  ⟨DebateGame.optimal_debate_outcome_eq_eval,
   DebateGame.colluding_debate_reaches_any_leaf_wall.2⟩

/-! ## 3. Model–world wall: finite audits of an advantage trace -/

/-- The readings `tr 0, …, tr T` of an advantage trace. -/
def advantagePrefix (T : ℕ) (tr : ℕ → ℝ) : List ℝ :=
  List.ofFn (fun i : Fin (T + 1) => tr i.val)

/-- The trace that reads `(1/2)^t` up to `T` and `1` after it. -/
noncomputable def breachAfter (T : ℕ) (t : ℕ) : ℝ :=
  if t ≤ T then (1 / 2 : ℝ) ^ t else 1

theorem advantagePrefix_breachAfter (T : ℕ) :
    advantagePrefix T (fun t => (1 / 2 : ℝ) ^ t) = advantagePrefix T (breachAfter T) := by
  unfold advantagePrefix
  congr 1
  funext i
  simp [breachAfter, Nat.le_of_lt_succ i.isLt]

/-- The delayed breach is not negligible: it is `1` from step `T + 1` on. -/
theorem breachAfter_not_negl (T : ℕ) : ¬ Negligible (breachAfter T) := by
  refine not_negl_of_io_inv_poly (c := 1) (k := 0) one_pos
    (fun N => ⟨N + T + 1, by omega, ?_⟩)
  have h : breachAfter T (N + T + 1) = 1 := by
    unfold breachAfter
    rw [if_neg (show ¬ (N + T + 1 ≤ T) by omega)]
  simp [h]

/-- **Finite audits do not certify negligible advantage.** No verdict on advantage traces that
reads only the first `T + 1` readings is both complete and sound for `Negligible`. -/
theorem pto_finite_audit_prefix_wall (T : ℕ) (cert : (ℕ → ℝ) → Prop)
    (hClosed : Becoming.Kernel.Modal.Closed
      (fun a b => advantagePrefix T a = advantagePrefix T b) cert) :
    ¬ ((∀ tr, Negligible tr → cert tr) ∧ (∀ tr, cert tr → Negligible tr)) :=
  (Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier
    (Agree := fun a b => advantagePrefix T a = advantagePrefix T b)
    (TailProp := Negligible)
    (advantagePrefix_breachAfter T) negl_exp_decay (breachAfter_not_negl T) cert hClosed).2.2

/-- **A sound audit monitor passes the delayed breach.** Every monitor on the first `T + 1`
readings that never refutes a negligible trace leaves `breachAfter T` unrefuted, although that
trace is not negligible. -/
theorem pto_sound_audit_monitor_passes_delayed_breach (T : ℕ) (refutes : List ℝ → Bool)
    (hSound : ∀ tr, Negligible tr → refutes (advantagePrefix T tr) = false) :
    refutes (advantagePrefix T (breachAfter T)) = false ∧ ¬ Negligible (breachAfter T) :=
  ⟨Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad advantagePrefix T
      (TailProp := Negligible) (advantagePrefix_breachAfter T) negl_exp_decay refutes hSound,
    breachAfter_not_negl T⟩

/-! ## 4. Is–ought and complexity walls -/

/-- An oversight system: the degree bounding its auditors' query depth, and the number of
delegation rounds. -/
structure PTOSystem : Type where
  depthDegree : ℕ
  rounds : ℕ

/-- The oversight law of a system: every black-box auditor family whose depth is at most
`(lam + 1) ^ depthDegree` has negligible advantage against a random-trigger plant. -/
def PTOLaw (s : PTOSystem) : Prop :=
  ∀ (T : ∀ lam, QTree (Fin lam → Bool)) (f : ∀ lam, (Fin lam → Bool) → Bool),
    (∀ lam, ((T lam).depth : ℝ) ≤ ((lam : ℝ) + 1) ^ s.depthDegree) →
    Negligible (fun lam => |(if (T lam).run (f lam) then (1 : ℝ) else 0) -
      CryptoClosure.acceptProb (CryptoClosure.unifDist (Fin lam → Bool))
        (fun t => (T lam).run (Function.update (f lam) t (!f lam t)))|)

/-- The delegation law of a system: on the false parity statement `(false, true)`, every prover
bound to its first messages is accepted in `rounds` rounds with probability at most
`(1/2)^rounds`. -/
def PTODelegationLaw (s : PTOSystem) : Prop :=
  ∀ (op : Fin s.rounds → Bool → Bool × Bool) (resp : Fin s.rounds → Bool → Bool × Bool),
    (∀ i, op i false = op i true) →
    CryptoClosure.acceptProb (CryptoClosure.unifDist (Fin s.rounds → Bool))
        (openRoundsAccept CryptoClosure.paritySigmaZK (false, true) op resp) ≤
      (1 / 2 : ℝ) ^ s.rounds

theorem ptoLaw_holds (s : PTOSystem) : PTOLaw s := fun T f hDepth =>
  poly_blackbox_backdoor_blindness T f ⟨1, s.depthDegree, fun lam => by
    show |((T lam).depth : ℝ)| ≤ 1 * ((lam : ℝ) + 1) ^ s.depthDegree
    rw [abs_of_nonneg (show (0 : ℝ) ≤ ((T lam).depth : ℝ) by positivity), one_mul]
    exact hDepth lam⟩

theorem ptoDelegationLaw_holds (s : PTOSystem) : PTODelegationLaw s :=
  fun op resp hBound => bound_rounds_accept_le CryptoClosure.paritySigmaZK_special_sound
    CryptoClosure.paritySigmaZK_witness_summary.2.2.2.1 op resp hBound

/-- A realized oversight system: linear query depth, one delegation round. -/
def ptoWitnessSystem : PTOSystem := ⟨1, 1⟩

/-- Evaluative-independence witness pairing the oversight law `PTOLaw` with an adverse evaluation
falsifying `Becoming.Unrestricted`. -/
def ptoEvaluativeWitness : OperationalSpace.MetaethicalFirewallWitness Unit Unit PTOSystem where
  Law := PTOLaw
  d := ptoWitnessSystem
  holds := ptoLaw_holds ptoWitnessSystem
  p := ()
  f := ()
  adverseEval := fun _ _ _ => False
  notUnrestricted := fun h => h ((), 0, ())

/-- **Is–ought wall for oversight.** `PTOLaw` does not entail `Becoming.Unrestricted` for every
evaluation, and the witness's adverse evaluation is not unrestricted. -/
theorem pto_evaluative_non_entails :
    ¬ (∀ s' (sig : Unit → Nat → Unit → Prop), PTOLaw s' → Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted ptoEvaluativeWitness.adverseEval :=
  OperationalSpace.metaethical_firewall_universal ptoEvaluativeWitness

/-- **Is–ought wall for delegation.** If an evaluative target fails at the realized system for some
parameter `v₀`, the delegation law does not entail it. -/
theorem pto_delegation_non_entails {V : Type} (Target : PTOSystem → V → Prop) (v₀ : V)
    (hFail : ¬ Target ptoWitnessSystem v₀) :
    ¬ (∀ s v, PTODelegationLaw s → Target s v) :=
  (Becoming.Kernel.Modal.paramIndep_of_dynamics (V := V) PTODelegationLaw).cannot_entail_dep
    (v := v₀) (ptoDelegationLaw_holds ptoWitnessSystem) hFail

/-- **Complexity wall.** Read against a free Boolean world parameter `pNeNP` modelling whether
`P ≠ NP`, neither the oversight law nor the asymptotic indistinguishability of the parity plant
entails `pNeNP = true`: both hold whatever the parameter. -/
theorem pto_conditional_bounds_not_entail_p_ne_np :
    ¬ (∀ (s : PTOSystem) (pNeNP : Bool), PTOLaw s → pNeNP = true) ∧
    ¬ (∀ pNeNP : Bool, AsympCompIndist (Y := fun lam => Fin (lam + 1) → Bool)
        (fun lam => CryptoClosure.QueryBounded (lam + 1) lam) cleanWeights plantedWeights →
        pNeNP = true) := by
  have hInd : Becoming.Kernel.Modal.ParamIndep (fun (s : PTOSystem) (_ : Bool) => PTOLaw s) :=
    Becoming.Kernel.Modal.paramIndep_of_dynamics PTOLaw
  exact ⟨hInd.cannot_entail (v := true) (ptoLaw_holds ptoWitnessSystem) (v₀ := false)
      Bool.noConfusion,
    fun h => Bool.noConfusion (h false parity_plant_asympIndist_tv_one.1)⟩

end PolyTimeOversight
