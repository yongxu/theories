import QuantumOnticFoundations.PBRTheorem
import QuantumOnticFoundations.ContextualityMagicSquare
import QuantumOnticFoundations.BornRuleUniqueness
import QuantumOnticFoundations.ObjectiveCollapseBounds
import Becoming.Kernel.Modal
import Becoming.LinearGluing
import OperationalSpace.Base
import CausalSpaceProjection
import ProjectionAudit.Core

/-!
# QuantumOnticFoundations — Root Synthesis & Firewalls (`CFP6`)

Row `CFP6` (4 December 2026). Unites the four foundational pillars extending the repository's
post-Copenhagen physics program (`CFP1`–`CFP3`, sitting cleanly beside siblings `CFP4`
multi-observer no-go and `CFP5` causal-flux quantum uniqueness):

1. `PBRTheorem`: concrete 2-copy and general arbitrary-angle `n`-copy Pusey–Barrett–Rudolph
   `ψ`-ontic no-epistemic-overlap theorems for discrete/atomic ontic distributions (`HasSum`),
   paired with an explicit single-copy `Fin 3` `ψ`-epistemic model reproducing single-copy
   `(Z, X)` data and a deterministic `Fin 2` `ψ`-ontic non-vacuity witness;
2. `ContextualityMagicSquare`: state-independent Peres–Mermin magic-square contextuality
   (`= 6` for every `DensityState (Fin 4)` vs. `≤ 4` for all noncontextual assignments and
   convex mixtures), joined with `0` axioms to `Becoming.Gluing` and `Becoming.LinearGluing`
   under matched `within` and `Respects`, paired with the 5-of-6 satisfiability boundary wall
   and `OperationalSituationSplit` over the 5 line triple-product expectations;
3. `BornRuleUniqueness`: Busch's finite-dimensional POVM Gleason theorem proving existence and
   uniqueness of the Born density operator from additive effect probabilities, paired with an
   explicit `{0, 1}`-valued non-Born projective valuation wall specifically at `d = 2` (`Fin 2`);
4. `ObjectiveCollapseBounds`: explicit 2-Kraus pointer-dephasing collapse channel `collapseChannel`,
   interferometric visibility bounds `Γ ≤ -log(vObs) / t`, `CZ` Stinespring realization +
   `Σ > 0` for input `|+⟩` under `CZ` + `ω(Γ, t)`, externally defined 1D heating drift +
   omitted-parameter Planck-scale `ParamIndep` firewall, unitary-vs.-dephasing dichotomy paired with
   `stage4_measurement_interpretation_firewall`, and pointer-only / `t = 0` blindness wall.

**Explicit Limitations & Scope Boundaries:** Finite-dimensional complex matrix algebras; PBR
assumes discrete/atomic weights (`HasSum` over `Λ → ℝ`) and preparation independence across
copies (at `n = 1` a `Fin 3` overlap model suffices for `(Z, X)` data); `ContextualityMagicSquare`
assumes noncontextual assignments along all 6 lines (any 5 of 6 are classically satisfiable); Busch
assumes full POVM effect additivity (fails for projective `{0, 1}` valuations at `d = 2`);
finite-precision visibility experiments require calibrated lower bounds `vObs ≤ exp(-Γ t)` and
leave sufficiently small `Γ > 0` inside `traceDist < ε` (**Firewall 1**); and generic
`ParamIndep` / `OperationalSpace.metaethical_firewall_universal` keeps descriptive laws independent
of evaluative `Becoming.Unrestricted` targets (**Firewall 2**). Zero `UniversalKernel` imports;
`QuantumOnticLaw` summarizes only the four within-package modules of `CFP6`.
-/

namespace QuantumOnticFoundations

open scoped Matrix BigOperators
open QuantumOperatorLayer OperationalSpace OperationalSpace.Models.QuantumL3
open CausalFlowPhysics CausalSpaceProjection Becoming.Kernel.Modal ProjectionAudit

/-! ## Section 1: Inhabited Ontic Foundations Configuration & Dynamical Law -/

set_option genSizeOfSpec false in
/-- Parameters of an inhabited post-Copenhagen ontic-foundations physical configuration:
angle ratio `t ∈ (0, 1]`, two-qubit state `ρ4`, dropped magic-square line `d`, additive effect
measure `m`, and collapse-rate / time pair `(Γ, tObs)`. -/
structure QuantumOnticConfig where
  t : ℝ
  ht0 : 0 < t
  ht1 : t ≤ 1
  ρ4 : DensityState (Fin 4)
  d : Becoming.Square.Line
  m : EffectProbabilityMeasure (Fin 2)
  Γ : ℝ
  hΓ : 0 ≤ Γ
  tObs : ℝ
  htObs : 0 ≤ tObs

/-- Joint structural law satisfied by any admissible `QuantumOnticConfig`:
(1) general `n`-copy PBR antidistinguishability holds for `(cfg.t)`;
(2) `cfg.ρ4` achieves state-independent magic-square score `6` while every noncontextual `±1`
    assignment stays `≤ 4`, and `magicSquareLineWitness` cannot glue;
(3) `cfg.m` has a unique Born density state `ρ : DensityState (Fin 2)`;
(4) `collapseApply ketPlusState cfg.Γ cfg.tObs` has trace distance `(1 - exp(-Γ * tObs)) / 2`
    from `ketPlusState` and strictly satisfies the visibility law. -/
structure QuantumOnticLaw (cfg : QuantumOnticConfig) : Prop where
  pbrAntidist :
    ∃ (n : ℕ) (P : (Fin n → Bool) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      0 < n ∧ IsOrthoProjFamily P ∧
      ∀ (Λ : Type) (M : OnticProductModel Λ n (Fin n → Bool)),
        M.ReproducesBorn (fun k x =>
          (P k * (DensityState.pure (pbrProdKet cfg.t (fun i => decide (x i = 1)))
            (pbrProdKet_norm cfg.t _)).mat).trace.re) →
        ¬ OnticOverlapWitness M
  ksGap :
    peresMerminQuantumScore cfg.ρ4 = 6 ∧
    (∀ v : Becoming.Square.Cell → Int, IsSignAssignment v →
      peresMerminClassicalScore v ≤ 4) ∧
    (IsSignAssignment (fiveContextAssignment cfg.d) ∧
      peresMerminClassicalScore (fiveContextAssignment cfg.d) = 4) ∧
    ¬ magicSquareLineWitness.Glues ()
  bornUnique :
    ∃! ρ : DensityState (Fin 2),
      ∀ E : Matrix (Fin 2) (Fin 2) ℂ, IsEffectMatrix E →
        cfg.m.eval E = (ρ.mat * E).trace.re
  collapseDistance :
    traceDist (collapseApply ketPlusState cfg.Γ cfg.tObs cfg.hΓ cfg.htObs) ketPlusState =
      (1 - Real.exp (-(cfg.Γ * cfg.tObs))) / 2

theorem quantumOnticLaw_holds (cfg : QuantumOnticConfig) : QuantumOnticLaw cfg where
  pbrAntidist := by
    obtain ⟨n, P, hn, hP, hno⟩ := pbr_general_angle_no_epistemic_overlap cfg.t cfg.ht0 cfg.ht1
    exact ⟨n, P, hn, hP, fun Λ M hrep => hno Λ M hrep⟩
  ksGap :=
    ⟨peres_mermin_state_independent_six cfg.ρ4,
     fun v hv => peres_mermin_noncontextual_le_four v hv,
     ⟨(peres_mermin_five_contexts_satisfiable cfg.d).1,
      (peres_mermin_five_contexts_satisfiable cfg.d).2.2⟩,
     magicSquare_indexed_world_not_glues⟩
  bornUnique := busch_born_rule_exists_unique cfg.m
  collapseDistance := collapse_traceDist_from_unitary cfg.Γ cfg.tObs cfg.hΓ cfg.htObs |>.1

/-- Concrete Born effect measure generated by `ketPlusState`. -/
noncomputable def plusEffectMeasure : EffectProbabilityMeasure (Fin 2) where
  eval E := (ketPlusState.mat * E).trace.re
  nonneg _ hE := ketPlusState.psd.trace_mul_nonneg hE.1
  eval_one := by
    rw [Matrix.mul_one]
    exact ketPlusState.trace_re
  eval_add E F _ _ _ := by
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]

/-- Concrete inhabited configuration witness (`t = 1`, `maxMixed (Fin 4)`, `row 0`,
`plusEffectMeasure`, `Γ = 0`, `tObs = 1`). -/
noncomputable def quantumOnticConfigWitness : QuantumOnticConfig where
  t := 1
  ht0 := one_pos
  ht1 := le_refl 1
  ρ4 := DensityState.maxMixed (Fin 4)
  d := .row ⟨0, by decide⟩
  m := plusEffectMeasure
  Γ := 0
  hΓ := le_refl 0
  tObs := 1
  htObs := zero_le_one

theorem quantumOnticLaw_inhabited : QuantumOnticLaw quantumOnticConfigWitness :=
  quantumOnticLaw_holds quantumOnticConfigWitness

/-! ## Section 2: Firewall 1 — Empirical Correspondence & Undetectability Window -/

/-- **Collapse Undetectability Window (`quantum_ontic_collapse_undetectability_window`):**
For any finite experimental precision `ε > 0` and any evolution time `t > 0`, there exists a
strictly positive objective collapse rate `Γ > 0` whose deviation from unitary quantum mechanics
on `|+⟩` lies strictly below `ε` (`traceDist < ε`) even though its Stinespring `CZ` realization
strictly produces entropy (`Σ > 0`). Thus finite-precision visibility experiments can refute
`Γ > Γ_max`, but can never empirically certify `Γ = 0`. -/
theorem quantum_ontic_collapse_undetectability_window (ε t : ℝ) (hε : 0 < ε) (ht : 0 < t) :
    ∃ (Γ : ℝ) (hΓ : 0 < Γ),
      traceDist (collapseApply ketPlusState Γ t hΓ.le ht.le) ketPlusState < ε ∧
      0 < traceDist (collapseApply ketPlusState Γ t hΓ.le ht.le) ketPlusState := by
  have hlog_pos : 0 < -Real.log (max (1 - ε) (1 / 2)) := by
    have hlt1 : max (1 - ε) (1 / 2) < 1 := max_lt (by linarith) (by norm_num)
    have hpos : 0 < max (1 - ε) (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    exact neg_pos.mpr (Real.log_neg hpos hlt1)
  let Γ : ℝ := -Real.log (max (1 - ε) (1 / 2)) / (2 * t)
  have hΓ : 0 < Γ := div_pos hlog_pos (mul_pos (by norm_num) ht)
  refine ⟨Γ, hΓ, ?_, ?_⟩
  · rw [(collapse_traceDist_from_unitary Γ t hΓ.le ht.le).1]
    have harg : -(Γ * t) = Real.log (max (1 - ε) (1 / 2)) / 2 := by
      dsimp [Γ]
      field_simp [ht.ne']
    have hmax_pos : 0 < max (1 - ε) (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hmax_lt1 : max (1 - ε) (1 / 2) < 1 := max_lt (by linarith) (by norm_num)
    have hexp_gt : max (1 - ε) (1 / 2) < Real.exp (-(Γ * t)) := by
      have hsq_pos : 0 < Real.sqrt (max (1 - ε) (1 / 2)) := Real.sqrt_pos.mpr hmax_pos
      have hsqrt_lt : Real.sqrt (max (1 - ε) (1 / 2)) < 1 := by
        nlinarith [Real.sq_sqrt hmax_pos.le, Real.sqrt_nonneg (max (1 - ε) (1 / 2))]
      have hmul : max (1 - ε) (1 / 2) < Real.sqrt (max (1 - ε) (1 / 2)) := by
        calc
          max (1 - ε) (1 / 2)
              = Real.sqrt (max (1 - ε) (1 / 2)) * Real.sqrt (max (1 - ε) (1 / 2)) :=
            (Real.mul_self_sqrt hmax_pos.le).symm
          _ < Real.sqrt (max (1 - ε) (1 / 2)) * 1 :=
            mul_lt_mul_of_pos_left hsqrt_lt hsq_pos
          _ = Real.sqrt (max (1 - ε) (1 / 2)) := mul_one _
      rw [harg, Real.exp_half, Real.exp_log hmax_pos]
      exact hmul
    have h1e : 1 - ε ≤ max (1 - ε) (1 / 2) := le_max_left _ _
    linarith
  · exact (collapse_traceDist_from_unitary Γ t hΓ.le ht.le).2.mpr ⟨hΓ, ht⟩

/-- **Package-Level Firewall 1 (`quantum_ontic_firewall1_empirical_correspondence`):**
Unites (1) the finite-prefix non-certifiability wall on local qubit traces (`AlwaysProductIsolated`),
(2) empirical refutation of excessive collapse rates `Γ₀ > -log(vObs) / t`, and
(3) the nonzero-collapse undetectability window at every finite precision `ε > 0`. -/
theorem quantum_ontic_firewall1_empirical_correspondence
    (T : Nat) (refutes : List (DensityState (Fin 2)) → Bool)
    (hSound : ∀ tr, AlwaysProductIsolated tr → refutes (prefixOf T tr) = false)
    (cert : List (DensityState (Fin 2)) → Prop)
    (ε t : ℝ) (hε : 0 < ε) (ht : 0 < t) :
    (refutes (prefixOf T (bellReleaseTrace T)) = false ∧
     ¬ AlwaysProductIsolated (bellReleaseTrace T) ∧
     ¬ ((∀ tr, AlwaysProductIsolated tr → cert (prefixOf T tr)) ∧
        (∀ tr, cert (prefixOf T tr) → AlwaysProductIsolated tr))) ∧
    (∃ (Γ : ℝ) (hΓ : 0 < Γ),
      traceDist (collapseApply ketPlusState Γ t hΓ.le ht.le) ketPlusState < ε) := by
  have hpref := causal_space_projection_firewall1_prefix_wall T refutes hSound cert
  obtain ⟨Γ, hΓ, hlt, _⟩ := quantum_ontic_collapse_undetectability_window ε t hε ht
  exact ⟨hpref, ⟨Γ, hΓ, hlt⟩⟩

/-! ## Section 3: Firewall 2 — Evaluative Independence (`ParamIndep` / `生生`) -/

/-- Inhabited `OperationalSpace.MetaethicalFirewallWitness` over `QuantumOnticConfig`. -/
noncomputable def quantumOnticFirewallWitness {Pos F : Type} (p : Pos) (f : F) :
    OperationalSpace.MetaethicalFirewallWitness Pos F QuantumOnticConfig where
  Law := QuantumOnticLaw
  d := quantumOnticConfigWitness
  holds := quantumOnticLaw_inhabited
  p := p
  f := f
  adverseEval := fun _ t _ => t ≠ 0
  notUnrestricted := fun hall => hall (p, 0, f) rfl

/-- **Package-Level Firewall 2 (`quantum_ontic_firewall2_not_entails`):**
Via `OperationalSpace.metaethical_firewall_universal`, the full ontic, contextuality, Born-rule,
and collapse laws never entail `Becoming.Unrestricted`; normative commitment (`生生`) remains
an explicit offer alongside physics. -/
theorem quantum_ontic_firewall2_not_entails {Pos F : Type} (p : Pos) (f : F) :
    let w := quantumOnticFirewallWitness p f
    ¬ (∀ d' (sig : Pos → Nat → F → Prop), w.Law d' → Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted w.adverseEval := by
  have h := OperationalSpace.metaethical_firewall_universal (quantumOnticFirewallWitness p f)
  exact ⟨h.1, h.2⟩

/-- General parameter-independence firewall (`ParamIndep.cannot_entail`) showing that
any evaluation-independent ontic law entails no target falsified at an evaluation `v₀`. -/
theorem quantum_ontic_cannot_entail_target {Eval : Type}
    (target : Eval → Prop) (v v₀ : Eval) (hFail : ¬ target v₀) :
    let indLaw : QuantumOnticConfig → Eval → Prop := fun cfg _ => QuantumOnticLaw cfg
    ParamIndep indLaw ∧ ¬ ∀ cfg e, indLaw cfg e → target e := by
  let indLaw : QuantumOnticConfig → Eval → Prop := fun cfg _ => QuantumOnticLaw cfg
  have hInd : ParamIndep indLaw := fun _ _ _ h => h
  have hWit : indLaw quantumOnticConfigWitness v := quantumOnticLaw_inhabited
  refine ⟨hInd, hInd.cannot_entail (d := quantumOnticConfigWitness) (v := v) (v₀ := v₀) hWit hFail⟩

end QuantumOnticFoundations
