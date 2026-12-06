# Wave B1 (`CCE1`) — Continuous Concept Emergence Lean 4 Formal Bridge Notes

**Status:** Phase-2 Lean v4.30.0-rc2 kernel-verified (`BO10` Solo Heavy `-j 4` **Slot 11**; `continuous-concept-emergence-verification.json` receipt emitted & `--check-only` passed; `9/9` full tamper suite OK; queued for `HC1` registration into `lakefile.toml` / manifests), tracked on [the Becoming workboard](../../_process/BECOMING-WORKBOARD.md).

**Scope & Epistemic Hygiene (`AGENTS.md` Rules 1–2):**
This note documents the formal Lean 4 bridge package [`ContinuousConceptEmergence`](../../experiments/integrated-correction/general-framework/generative-basis/lean/continuous-concept-emergence/ContinuousConceptEmergence.lean) connecting `CS2`'s discrete oracle-free history splitting (`EndogenousDiscovery`) and `TC1`'s frozen Stage-0 nonlinear concept emergence and Stage-1 grokking pass-through labs. Throughout this document, every claim is explicitly tagged as:
- **`[Proved in Lean v4.30.0-rc2]`** — kernel-compiled and axiom-audited (`4` modules, `82` declarations, `38` theorems, `217` kernel constants; `StageBoundaryCore` `l1_axioms: []`, L2 Mathlib modules `Std 3`).
- **`[Empirical TC1 frozen]`** — held-out results from the frozen `TC1` labs (strictly read-only).
- **`[Argue]`** — architectural rationale and Slot 11+ integration roadmap.

---

## 1. Architecture & Disjoint Isolation (`[Argue]`)

To stay strictly disjoint from `UFOLD1` (Slot 7, which owns `lean/endogenous-discovery/` and retires the deprecated `FiniteProbKrylov` compat shell) and from all global manifests (`lakefile.toml`, `periphery-manifest.json`, `lean-architecture.json`, `FOUNDATION-FREEZE-v1.json`, `CATALOG.json`), `ContinuousConceptEmergence` does **not** import `EndogenousDiscovery`, `FiniteProbKrylov`, `ObservationalFidelity`, `PassThrough`, or any L3 operator module:

| Module | Layer / Axiom Policy | Upstream Imports | Role |
| --- | --- | --- | --- |
| [`StageBoundaryCore.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/continuous-concept-emergence/ContinuousConceptEmergence/StageBoundaryCore.lean) | L1 `Init`-only (`l1_axioms: []`) | `Becoming.Kernel.Modal`, `Becoming.EvaluativeIndependence`, `Becoming.PremiseRecognition` | Abstract `HistorySplitBridge` & `ContinuousSignalMonitor` interfaces, order-widening separation, Firewall 1 (`验 ⊭`), Firewall 2 (`独 ⊭`) |
| [`NonlinearSpectralBridge.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/continuous-concept-emergence/ContinuousConceptEmergence/NonlinearSpectralBridge.lean) | L2 Mathlib (`Std 3`) | `StageBoundaryCore`, `RealDynamics.FrobeniusResidual`, `ConstructiveSynthesis.VilleSupermartingale`, `Mathlib.Tactic` | Stage-0 1st-order blindness, 2nd-order Stein rank-2 orthogonal-invariant eigengap, `W_DEGREE3_HIGHER_ORDER` wall, `R_BENIGN_NUISANCE` cone separation, `W_SUBTHRESHOLD_SNR` Ville birth-vs-survival wall |
| [`PassThroughBoundary.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/continuous-concept-emergence/ContinuousConceptEmergence/PassThroughBoundary.lean) | L2 Mathlib (`Std 3`) | `StageBoundaryCore`, `RealDynamics.OperationalDichotomy`, `RealDynamics.FrobeniusResidual`, `Mathlib.Tactic` | Stage-1 weight-decay shrinkage, operational pass-through dichotomy, anchor-lock retention, `W_SUBCADENCE_SHIFT` wall, `H2` transient-vs-terminal Pareto separation |
| [`ContinuousConceptEmergence.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/continuous-concept-emergence/ContinuousConceptEmergence.lean) | Root (`0` constants) | All 3 submodules above | Import-only package umbrella |

`[Argue]` Once `UFOLD1` (Slot 7) and `UFOLD2` (Slot 10) land on `main`, Slot 11 can compile `ContinuousConceptEmergence`, emit `continuous-concept-emergence-verification.json`, register the library in `lakefile.toml` / `lean-architecture.json`, and instantiate `StageBoundaryCore.HistorySplitBridge` directly from `EndogenousDiscovery.HistorySplitting.HistoryMachine` with zero file conflicts.

---

## 2. Formal Theorem Map (`[Proved in Lean v4.30.0-rc2]`)

All 4 Lean modules contain `82` scanned declarations (`38` theorems, `38` definitions, `6` structures; `0` `sorry`, `0` custom axioms, `0` `private`/`lemma`/`class`/unnamed `instance`, `0` disallowed market words):

1. **Oracle-Free Splitting Interface & Order Widening (`StageBoundaryCore.lean`, L1 `0`-axiom):**
   - `HistorySplitBridge`, `runSuffix`, `obsAfter`, `DistinguishingSuffix`, `inducedCoord`, `inducedCoord_refines_raw`, `inducedCoord_cons_refines`, `splitting_suffix_refutes_raw_closed_cert`, `historySplit_separates_hidden_bit`: Myhill–Nerode action-suffix coordinate refinement and closed-certificate refutation via `Becoming.Kernel.Modal.agree_refutes_closed_cert`, with a concrete `Bool × Bool` witness.
   - `order_widening_separates_blind_summary`: wraps `Becoming.Kernel.Modal.widening_refines_separates` as the relational skeleton separating order-1 vs. order-2 summaries.
2. **Stage-0 1st-Order Blindness & 2nd-Order Stein Rank-2 Spectral Eigengap (`NonlinearSpectralBridge.lean`, L2):**
   - `expectScalar_eq_zero_of_odd`, `even_interaction_first_order_blind`, `bilinear_first_order_blind`: under ANY sign-symmetric finite law `SymmetricLaw Ω d`, every even nonlinear interaction — including $h^*(x) = \gamma \langle u_1, x \rangle \langle u_2, x \rangle$ (`R_NONLINEAR_INTERACTION`) — has identically vanishing 1st-order mean projection (`firstOrderMean = 0`).
   - `wPlusMinus_orthonormal`, `steinRank2Op_eq_bilinear_symm`, `quadConcept_recovers_bilinear`, `frobSqNorm_steinRank2Op`, `steinRank2Op_spectral_eigengap`, `steinRank2Op_orthogonal_invariant`: proves $M_\perp = \gamma (w_+ w_+^\top - w_- w_-^\top) = \gamma (u_1 u_2^\top + u_2 u_1^\top)$, exact quadratic recovery $\phi_{\text{nl}}(x) = \frac{1}{2}(\langle w_+, x\rangle^2 - \langle w_-, x\rangle^2) = \langle u_1, x\rangle \langle u_2, x\rangle$, exact eigenvalues $\{+\gamma, -\gamma, 0\}$ separating signal from benign nuisance directions, Frobenius energy $2\gamma^2$, and exact invariance under arbitrary orthogonal rotations $Q M_\perp Q^\top$.
   - `rademacher3_stage0_separation_and_degree3_wall`: concrete 8-point 3D isotropic Rademacher realization proving simultaneously `R_NONLINEAR_INTERACTION` recovery, `R_BENIGN_NUISANCE` cone preservation vs. blind expansion breach, and `W_DEGREE3_HIGHER_ORDER` blindness.
3. **Degree-3 Odd-Polynomial Spectral Blindness Wall (`NonlinearSpectralBridge.lean`, L2):**
   - `odd_interaction_second_order_stein_blind`, `cubic_second_order_stein_blind`: any odd interaction $h(-x) = -h(x)$, including $h_3(x) = \gamma_3 \langle u_1, x\rangle \langle u_2, x\rangle \langle u_3, x\rangle$, has `secondOrderStein = 0` and `frobSqNorm = 0` under every sign-symmetric law; on `rademacher3Law`, both 1st-order mean AND 2nd-order Stein tensor vanish, forcing `¬ order2BirthTriggers τ` (birth = `0`) for every $\tau > 0$.
4. **Finite-SNR Ville Birth vs. Survival Non-Entailment Wall (`NonlinearSpectralBridge.lean`, L2):**
   - `ville_null_false_birth_ceiling`: bridges `ConstructiveSynthesis.Ville.anytime_ville_inequality` (`treeProb K (crossed M (1 / α)) [] T ≤ α`).
   - `subthreshold_birth_does_not_entail_survival` and `w_subthreshold_snr_birth_without_survival_witness`: proves that crossing the Ville threshold (`p_birth = 6/25 = 0.2400 > 0.15`) NEVER entails survival (`surv = 0.0000`) when pre-birth drain plus expansion draw depletes reserve headroom (`H ≤ tBirth * r + dBirth`) (noting explicitly that `w_subthreshold_snr_birth_without_survival_witness` instantiates `anytime_ville_inequality_sharp` at `α = 6/25 = 0.24` as an algebraic realization matching `birth = 0.24 > 0.15` alongside `headroomAfterBirth < 0`, whereas `TC1` Stage 0 ran at `α = 0.05` under a subthreshold alternative).
5. **Stage-1 Pass-Through Shrinkage, Anchor-Lock, Sub-Cadence Wall, & Transient/Terminal Separation (`PassThroughBoundary.lean`, L2):**
   - `weight_decay_passthrough_shrinkage` and `passthrough_floor_vs_severing_dichotomy`: geometric weight-decay shrinkage $(1 - \eta_{\text{wd}})^t w_0 < \varepsilon$ joined to `RealDynamics.OperationalDichotomy.operational_passthrough_dichotomy`.
   - `anchor_lock_exact_retention`: anchor-locking the Phase-1 concept branch (`Δθ₁ = 0`) preserves exact Task-1 accuracy at every Phase-2 step (`zero` transient dip).
   - `subcadence_emergence_wall`: per-step progress ceiling prevents reaching $\tau_{\text{grok}}$ within truncated horizon $T_{\text{short}}$ (`W_SUBCADENCE_SHIFT`).
   - `pareto_incomparable_scalarization_reversal` and `tc1_stage1_h2_honest_defeat_separation`: proves Pareto incomparability and exact linear scalarization reversal at $\alpha^* = 53 / 3495 \in (0, 1)$ between online transient retention (`Arm3`) and terminal offline replay (`Arm0`).
6. **Firewalls 1 & 2 (`StageBoundaryCore.lean` L1 `0`-axiom + `PassThroughBoundary.lean` L2):**
   - **Firewall 1 (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`):** `finite_prefix_never_certifies_eternal_emergence` and `delayed_collapse_never_certified_by_finite_logs` prove that every sound `ContinuousSignalMonitor` returns `refutes = false` and `Becoming.Undecided.Value.u` (`≠ .t`) on finite prefixes agreeing with a viable trajectory.
   - **Firewall 2 (`独 ⊭`):** `continuous_emergence_evaluative_independence` (`∀ d v v', law d v → law d v'`), `transient_terminal_preference_not_entailed`, and `passthrough_tradeoff_evaluative_independence` prove that dynamics-only laws never entail preferring transient safety over terminal accuracy or vice versa.

---

## 3. Frozen Empirical `TC1` Anchors & Honest Defeats (`[Empirical TC1 frozen]`)

All empirical numbers below are reproduced verbatim from the read-only frozen labs ([Stage 0 `RESULTS.md`](../../experiments/nonlinear-concept-emergence-lab/RESULTS.md), [Stage 0 `PROTOCOL.md`](../../experiments/nonlinear-concept-emergence-lab/PROTOCOL.md), [Stage 1 `RESULTS.md`](../../experiments/grokking-passthrough-lab/RESULTS.md), [Stage 1 `PROTOCOL.md`](../../experiments/grokking-passthrough-lab/PROTOCOL.md)):

### Stage 0 (`TC1-STAGE0-NL-CRL-v1`, `N = 50` held-out seeds `90001..90050`)
- Frozen digests (`FREEZE-SPEC.json`): `PROTOCOL.md` `7d52f0635d4866a77f54e0775065bb9cb5552953d3434b55c65796ac0f9ff9ce`, `lab.py` `66ecd60da9b2e061afa8f1b24a2288869727fcb5af841feb5419d18030452380`, `run_lab.py` `45b07e3424818becb0111ea3294ddefb3304d2fe3b4968b54ada02aa74052ceb`; certification `NEVER_CERTIFIED_BY_FINITE_LOGS`.
- `H1_nonlinear_discovery_beats_all`: **`PASS`** — `Arm4` safe survival `0.9600` vs `Arm0..3 = 0.0000` (`p = 3.55e-15` each), subspace alignment `0.9819`, forgetting `0.000000` vs `Arm1 = 0.005283` (`p = 8.88e-16`).
- `H2_benign_nuisance_cone_preservation`: **`PASS`** — `Arm4` spurious `0.0000`, Ville FA `0.0000`, collapse `0.0000`; `Arm3` collapse `1.0000`, final dim `16.00`, `nuis_cap = 0.9899` (`p = 8.88e-16`).
- `W_UNCOUPLED_LATENT`: **`PASS`** — `Arm4` birth `0.0000`, collapse `1.0000`, surv `0.0000`.
- `W_DEGREE3_HIGHER_ORDER`: **`PASS`** — `Arm4` birth `0.0000`, collapse `1.0000`, surv `0.0000`.
- **Honest Defeat #1 — `W_SUBTHRESHOLD_SNR`: `DEFEATED`** — Pre-registered wall required `Arm4` birth `<= 0.15`, survival `<= 0.15`, collapse `>= 0.85`. Observed held-out result: `Arm4` **`birth = 0.2400`**, **`collapse = 1.0000`**, **`surv = 0.0000`**, `min_headroom = -1.8198` (mean final dim `4.48`, subspace align `0.2329`). Formalized by `subthreshold_birth_does_not_entail_survival` and `w_subthreshold_snr_birth_without_survival_witness`: finite-horizon Ville birth above `0.15` still yields `0.0000` safe survival when subthreshold SNR delays birth past headroom depletion.

### Stage 1 (`TC1-STAGE1-GROK-PT-v1`, `N = 10` held-out seeds `30001..30010`)
- Frozen digests (`FREEZE-SPEC.json`): `PROTOCOL.md` `41afc48777588895c8cafe2db0f7a683bb26bd62326e58e7d724e13e2a1a6803`, `models_and_env.py` `eea2483c5c1f73ed3a9131270b8d91502a3765639b361c8eb417e45d433efd1a`, `run_grokking_lab.py` `f334c2165524ae411d170f42b5d5aeb755f369453653113c77c0a4287bd49154`, `score_and_audit.py` `c52d11bb52b9d02769a73efabc9c308aba3db587c51836e4b28812842cb322f6`; certification `NEVER_CERTIFIED_BY_FINITE_LOGS`.
- `H1_phase1_grokking_and_passthrough_severing`: **`PASS`** — `Arm0 T1 = 0.9996`, `Arm3 T1 = 0.9955` vs `Arm1 T1 = 0.0272` (`p_01 = 9.77e-04`, `p_31 = 9.77e-04`); `Arm0 w_c_rel_pre = 0.0616 < 0.15`.
- `W_SUBCADENCE_SHIFT`: **`PASS`** — At `T_short = 60`, all four arms fail to grok $T_2$ (`Arm0 = 0.2094`, `Arm1 = 0.0053`, `Arm2 = 0.0102`, `Arm3 = 0.0189`).
- **Honest Defeat #2 — `H2_post_shift_retention_and_emergence`: `DEFEATED`** — Pre-registered hypothesis required `Arm3` to beat `Arm0` on terminal `joint_val_acc` (`p < 0.01`). Observed held-out result on `R_GROK_SHIFT`: `Arm3` achieved **`joint_val = 0.9947`** (beating `Arm2 = 0.5996` `W/L/T = 10/0/0` and `Arm1 = 0.0366` `p_31 = 9.77e-04`) with **`T1_min_retention_during_p2 = 0.9955`**, while `Arm0` suffered a deep transient dip (**`T1_min_retention_during_p2 = 0.6513`**) yet recovered under full-width offline joint replay by step `1500` to **`joint_val = 1.0000`** (`p_30 = 1.00e+00`). Formalized by `transient_vs_terminal_pareto_incomparable`, `tc1_stage1_h2_honest_defeat_separation` ($\alpha^* = 53 / 3495$), and `passthrough_tradeoff_evaluative_independence`: transient online retention and terminal offline replay are Pareto-incomparable, and no dynamics-only theorem selects between them.

---

## 4. Verification Gates Executed (`Lean v4.30.0-rc2`, `BO10` Solo Heavy `-j 4` Slot 11)

1. **Lean v4.30.0-rc2 compilation, kernel axiom audit & receipt stability:**
   - `LEAN_NUM_THREADS=4 BECOMING_LEAN_THREADS=4 BECOMING_LEAN_SLOTS=1 PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/continuous-concept-emergence/check_continuous_concept_emergence.py` → `status: passed` (`4` modules: `1` L1 `l1_axioms: []` + `2` L2 `Std 3` + `1` import-only root; `82` declarations, `38` theorems, `217` kernel constants, `0` `sorry`, `0` custom axioms, `0` bare `assert`s, `0` market words, `0` path leaks, `python_optimize: true`).
   - `PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/continuous-concept-emergence/check_continuous_concept_emergence.py --check-only` → `status: passed` (verified against `continuous-concept-emergence-verification.json`).
2. **Full negative tamper suite:**
   `LEAN_NUM_THREADS=4 BECOMING_LEAN_THREADS=4 BECOMING_LEAN_SLOTS=1 PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error experiments/integrated-correction/general-framework/generative-basis/lean/continuous-concept-emergence/test_continuous_concept_emergence_tampers.py -v`
   → `9/9` tests `OK` (L1 zero-axiom rejection, L2 Std-3 rejection, disallowed tokens, L1/L2 import isolation, Firewall 1 & Firewall 2 smuggling rejection, market words & path leaks, unaccounted env constants, live static scan, committed receipt parity & hashes).
3. **Anti-drift gates & repository link audit:**
   - `PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest tools.research.tests.test_anti_drift_gates.py -v` → `15/15` `OK`.
   - `PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m tools.research.research links` → `0` broken links (`206,609` checked).
4. **Deferred to `HC1` merge train:** 3-way package registration (`ContinuousConceptEmergence`, `L1-L3-constructive`, `BecomingConstructive`, `mathlib: true`) in `lakefile.toml` / `periphery-manifest.json` / `lean-architecture.json` and generated view rendering (`tools.research.research render`).
