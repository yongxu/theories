# Independent 60-Minute External Audit Guide

[Home](../../../README.md) · [中文](HUMAN-AUDIT-GUIDE.zh.md) · **Human audit guide** · [Provenance](PROVENANCE.md) · [Alignment foundation](../ALIGNMENT-FOUNDATION.md) · [Formal kernel](../KERNEL.md) · [Kernel index](../results/KERNEL-INDEX.md) · [Living lenses](../LIVING-LENSES.md) · [One page](../ONE-PAGE.md) · [Results](../../../RESULTS.md) · [Tests](../../../TESTS.md) · [Reviewers](../review/README.md)

*Allow about **60 minutes** on a clean checkout to reproduce the proofs, runtime checks and failure cases behind the [alignment foundation](../ALIGNMENT-FOUNDATION.md).*

**Prerequisites:** Python 3.11+ (standard library only; run with `-B` / `PYTHONDONTWRITEBYTECODE=1` to keep the tree free of bytecode caches), plus Lean `v4.30.0-rc2` if running the Step 2 tamper suite live. Full core/periphery Lean rebuilds (`make lean-check`, `make lean-check-periphery`) and full multi-seed neural reruns sit **outside** this 60-minute path; see [MAP.md#check-the-proofs-yourself](../../../MAP.md#check-the-proofs-yourself) for the single full-rebuild reference.

| Step | Time | What You Verify Directly |
|---|---:|---|
| [Step 0](#step-0-3-min--palomar-thin-challenge--provenance-matrix) | ~3 min | `0`-import, `≤100`-line [Challenge.lean](../../../palomar/Challenge.lean) (`12` core theorems) checked `0`-axiom against `Solution.lean` (`verify_palomar.py`) + classical vs. original [PROVENANCE.md](PROVENANCE.md) matrix |
| [Step 1](#step-1-10-min--core-0-axiom-receipt--authored-vs-generated-axiom-audit) | ~10 min | Core `0`-axiom receipt (`619` closure / `596` core / `40,793` decls / `28,638` thms / `0` authored axioms) + separate `generated_axiom_dependencies` audit |
| [Step 2](#step-2-10-min--follow-one-connected-claim-end-to-end-seamlooprecognition_backedge_witness) | ~10 min | One connected claim end-to-end (`SeamLoop.recognition_backedge_witness`): record → Lean proof → tamper suites → periphery isolation (`139/139`, `0` stale) |
| [Step 3](#step-3-15-min--run-the-guarded-runtime--anti-green-light-trajectory-auditor) | ~15 min | Guarded runtime (`10` checks, `20` examples, `13` stylised proposals) + unified `tools/daoli.py`, Ville trajectory auditor (`NEVER_CERTIFIED_BY_FINITE_LOGS`), and `512` core unit + `188` E2E = `700` tests under `-O` |
| [Step 4](#step-4-15-min--recover-a-failed-prediction--its-original-scope) | ~15 min | Failed empirical predictions & stress walls kept upfront (`UE31b`, `B4`/`B5` + `b5_controls.py`, and Prospective Real-Learner Study `chosen_m = null` / `online_passed = false`) |
| [Step 5](#step-5-10-min--inspect-the-two-firewalls--complete-the-reviewer-scorecard) | ~10 min | Normative firewall (`not_entails`), empirical recognition boundary (Rule 2), and independent cold-read scorecard |

---

## Step 0 (~3 min) — Palomar Thin Challenge & Provenance Matrix

Before digging into the 619-module closure, inspect the whole mathematical core on one screen in [Challenge.lean](../../../palomar/Challenge.lean) (`96 ≤ 100` lines, `0` imports, `12` core theorems) and check its precedent-vs-novelty ledger in [PROVENANCE.md](PROVENANCE.md) (see [palomar/README.md](../../../palomar/README.md) for the Palomar comparator layout).

```bash
python3 -B -O palomar/verify_palomar.py
```

Look for `"status": "passed"`, `"axioms": []`, `"theorems_verified": 12`, `"comparator_status": "PASSED"`, and `2/2` tamper rejections (`challenge_flipped_conclusion`, `solution_sorry_injection`).

---

## Step 1 (~10 min) — Core 0-Axiom Receipt & Authored-vs-Generated Axiom Audit

Inspect the retained core receipt [`becoming-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/becoming-verification.json) directly in Python — auditing both authored declarations (`axiom_dependencies`) and compiler-generated Lean helpers (`generated_axiom_dependencies`) separately:

```bash
python3 -B -c "
import json
from pathlib import Path
v = json.loads(Path('experiments/integrated-correction/general-framework/generative-basis/lean/becoming/becoming-verification.json').read_text())
bad = [(m['module'], k, d) for m in v['modules'] for k, d in m['axiom_dependencies'].items() if d]
gen = v.get('generated_axiom_dependencies', {})
gen_axioms = sorted({a for deps in gen.values() for a in deps})
print('status=', v['status'], 'toolchain=', v['toolchain'],
      'receipt_utc=', v['utc'], 'prelude_only=', v.get('core_compiles_from_prelude'))
print('closure=', len(v['core_closure']), 'core=', len(v['core_modules']),
      'decls=', sum(len(m['declarations']) for m in v['modules']),
      'thms=', sum(m['theorems'] for m in v['modules']),
      'authored_axioms=', len(bad))
print('generated_axiom_entries=', len(gen), 'generated_axioms=', gen_axioms)
assert v['status'] == 'passed' and v.get('core_compiles_from_prelude') and not bad
"
```

**Confirm:**
- `status= passed`, `toolchain= leanprover/lean4:v4.30.0-rc2`, `receipt_utc= 20261209T004433.949859Z`, `prelude_only= True`.
- `closure= 619`, `core= 596`, `decls= 40793`, `thms= 28638`, and `authored_axioms= 0`.
- `generated_axiom_entries= 469` (`['propext']`): auto-generated Lean `injEq`/structural helpers tracked separately from authored core declarations and unused by any authored core declaration.
- *(Optional, outside the 60-minute window)*: to rebuild all `619` closure modules (`596` core) from scratch on your own machine via `make lean-check` or `BECOMING_FRESH=1`, follow the single rebuild reference in [MAP.md#check-the-proofs-yourself](../../../MAP.md#check-the-proofs-yourself).

---

## Step 2 (~10 min) — Follow ONE Connected Claim End-to-End (SeamLoop.recognition_backedge_witness)

Rather than skimming hundreds of module summaries, trace **one** concrete cross-seam theorem from its public record down to the exact Lean proof, its negative tamper tests, and the periphery isolation check. (Note: `SeamLoop` links five cross-seam bridges on a shared indistinguishability bus without unifying unrelated core modules such as `PacedStock` or `AdaptiveLoops`.)

1. **Read the single-telling record:** open [`six-seam-alignment-loop.md`](../results/records/six-seam-alignment-loop.md) and check Law 5, *Conditions*, and *Does not show*.
2. **Read the exact Lean proof head & witness:** open [`SeamLoop.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean#L825-L890) (`sharedFacadePlant` and `recognition_backedge_witness`, lines 825–890). Verify directly:
   - On one shared plant (`initPlant 6`, draining `2`/step, collapsing at `t_dead = 3`), the reserve-reading monitor `stepViolationMonitor 1` (sound for `BoundedLinearReserve 1`) refutes at `t_ref = 1`, switches to `safeStep`, and keeps `1 ≤ sub` for all `t : Nat`.
   - On the exact same plant, every sound `obs`-only monitor (sound for `PlantPremise`) stays undecided (`.u`) through `t = 3`, never switches, and lands at `sub = 0`.
3. **Run the hypothesis-dropping tamper suites (`6/6` + `7/7` + `18/18` + `14/14` + `20/20` + `24/24` under `-O` with Lean `v4.30.0-rc2`) and check periphery isolation (`139/139`, `0` stale):**

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest experiments/hard-unknowns/test_seam_loop_tampers.py -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest tools/research/tests/test_universal_kernel_tampers.py -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest experiments/hard-unknowns/test_evaluative_independence_tampers.py -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/scale-irreducibility/test_scale_irreducibility_tampers.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/open-ontology/test_open_ontology_tampers.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/test_concern_emergence_tampers.py
python3 -B experiments/integrated-correction/general-framework/generative-basis/lean/check_periphery.py --check-stale
```

**Confirm:**
- All `6` tests in [`test_seam_loop_tampers.py`](../../../experiments/hard-unknowns/test_seam_loop_tampers.py), all `7` tests in [`test_universal_kernel_tampers.py`](../../../tools/research/tests/test_universal_kernel_tampers.py), all `18` tests in [`test_evaluative_independence_tampers.py`](../../../experiments/hard-unknowns/test_evaluative_independence_tampers.py), all `14` tampers in [`test_scale_irreducibility_tampers.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-irreducibility/test_scale_irreducibility_tampers.py), all `20` localized tampers (`+ 5/5` module & `4/4` probe positive controls + `18/18` proof-body Rule 9 joins) in [`test_open_ontology_tampers.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/open-ontology/test_open_ontology_tampers.py), and all `24` ALL-diagnostic-localized tampers (`+ 5/5` module & `14/14` positive controls incl. `CM1`/`CM2` + `20/20` proof-body Rule 9 joins) in [`test_concern_emergence_tampers.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/test_concern_emergence_tampers.py) pass — alongside `test_core_kernel_i_rule9.py` (`6/6`), `test_operational_space_tampers.py` (`9/9`), and `test_constructive_synthesis_tampers.py` (`12/12`) — confirming clean `0`-axiom baseline compilation, downward Rule 9 dependency onto `Becoming.Kernel.*`/`Becoming.Frame`, universal parameter-independence `not_entails`, `OperationalSpace`/`ConstructiveSynthesis`/`ScaleIrreducibility`/`OpenOntology`/`OpenConcern` `L1`–`L3` bounds, and rejection of weakened-hypothesis tampers.
- `check_periphery.py --check-stale` reports `"total": 139, "stale_count": 0` across all `94` Mathlib `v4.30.0-rc2` modules (`1` `L0-universal` [`OperationalSpace`] + `44` Mathlib `L1-L3-constructive` [`GenerativeViability`, `ScaleIrreducibility`, `OpenOntology`, `ConstructiveSynthesis`, `OpenConcern`, `OverlappingBoundaries`, `MultiLevelCodes`, `OpenFrontier`, `SymbolicFlow`, `AffectiveAttractors`, `CognitiveAttractors`, [`InterconnectedBecoming`](INTERCONNECTED-BECOMING.md), [`SocietalAllostasis`](SOCIETAL-ALLOSTASIS.md), [`EvolutionaryWay`](../../../papers/evolution-selecting-the-way-and-conscience/README.md), `ImmanentChain`, `DaoliL2`, `FrontierB`, `CompilerTarget`, `ComplexityBarriers`, `CompositionalDepth`, `InfoTheoryClosure`, `ProbabilityClosure`, `CryptoClosure`, `EndogenousDiscovery`, `TransitionEscape`, `CharacterPolymorphism`, [`HarmonyAesthetics`](../../../papers/harmony-aesthetics-and-six-word-boundaries/README.md), [`NeuralCognitiveDynamics`](DL-NEUROSCIENCE-BRIDGE.zh.md), [`ScaleRenormalization`](SCALE-RENORMALIZATION.md), `KRWComposition`, [`QuantumShallowAdvantage`](QUANTUM-SHALLOW-ADVANTAGE.md), [`OverlapGapGluing`](OVERLAP-GAP-GLUING.md), [`AestheticCognitionMirror`](../../../papers/aesthetic-mirror-frustration-and-cognitive-learning/README.md), `QuantumAC0Advantage`, [`PnPFrontierBridge`](PNP-FRONTIER-BRIDGE.md), [`PolyTimeOversight`](POLYTIME-OVERSIGHT.md), [`AlignmentFrontiers`](ALIGNMENT-FRONTIERS.md), `FaultTolerantShallowQuantum`, `ContinuousConceptEmergence`, [`BipolarOpenTowerContinuous`](BIPOLAR-OPEN-TOWER-CONTINUOUS.md), [`StructuralRecurrence`](CAUSAL-RECURRENCE-AND-LIVING-DYNAMICS.md), `Item12ScopePhaseBoundary`, `FiniteSampleNonlinearDiscovery`, `AlignmentDeepFrontiers`] + `12` `L2-continuous` + `4` `L3-operator` [`QuantumOperatorLayer`, `UniversalKernel`, `UmegakiDPI`, `QuantumMultiBody`] + `33` `bridges-domain` (including [`CausalFlowPhysics`](CAUSAL-FLOW-PHYSICS.md), [`AlgebraicCancellation`](ALGEBRAIC-CANCELLATION.md), [`CausalSpaceProjection`](CAUSAL-SPACES-AND-PROJECTIONS.md), [`InevitableLaws`](INEVITABLE-LAWS-AND-LOSS.md), [`MultiObserverNoGo`](MULTI-OBSERVER-NOGO.md), [`QuantumUniqueness`](QUANTUM-UNIQUENESS.md), [`QuantumOnticFoundations`](BEYOND-COPENHAGEN-FOUNDATIONS.md), `ComputationalArrow`, `RobustInternalModelStability`, `StatisticalLearningBounds`, `InfiniteDimOperational`, `CrossScaleUnification`, `AestheticMirrorDeepening`, `QuantumDeepFoundations`, `AestheticMirrorHA4`, `Tier1UnifiedSpine`, `QuantumFrontierFoundations`, `EpistemicConcernUnification`, `CFP9AnalyticFrontiers`, [`GravityAttractionBridge`](GRAVITY-EMERGENCE-ON-THE-MAP.md), [`TypeIIIQNEC`](TYPEIII-AQFT-QNEC-AND-HSMI.md), [`Wall2QuantumGravityNoGo`](WALL2-QUANTUM-GRAVITY-NOGO.md), [`ApproxHSMIAndEffectiveQNEC`](APPROX-HSMI-AND-EFFECTIVE-WINDOW.md), [`MultiObserverQRFGluing`](MULTI-OBSERVER-QRF-GLUING.md), and [`LorentzianSpacetimeGravity`](GRAVITY-EMERGENCE-SYNTHESIS-AND-AUDIT.md))) and `45` non-Mathlib `v4.30.0-rc2` modules (`45` `0`-axiom `L1-L3-constructive`: `SeeingTheWay`, `HumanAICoLearning`, `ProjectionAudit`, `BoundaryCalculus`, `DaoliGrammar`, `DaoliUCIC`, `LightweightRuntimeTheory`, `CatClosure`, `ScopeOrderFormation`, `StructuralBasis`, `OpenCarrierEmergence`, `InstitutionalDynamics`, [`WorldModelLanguage`](ENDOGENOUS-MODELING-AND-LANGUAGE.md), `AlignmentLimits`, [`BipolarOpenTower`](BIPOLAR-OPEN-TOWER.md), `CFP9DiscreteGaugeGravity`, `ProtoValenceGenesis`, [`BatchCoordination`](MULTI-AGENT-ENGINEERING-PROJECTION.md), `OrderCondensation`, `IntersubjectiveScopeWidening`, [`LanguageEmergenceGrounding`](LANGUAGE-EMERGENCE-RENEWAL-AND-GROUNDING.md), `CompressionSpillover`, `ReflexiveEpistemicGame`, [`LivingLanguageDynamics`](LIVING-LANGUAGE-DYNAMICS.md), [`NeuroBoundaryBridges`](NEURO-BOUNDARY-BRIDGES.md), [`CorpusCoevolution`](CORPUS-COEVOLUTION-AND-RENEWAL.md), [`UnificationFrontiers`](UNIFICATION-FRONTIERS.md), `OpenCarrierIdentity`, `MindGenesisChain`, [`EndogenousOrderEscape`](ITEM12-AND-CRUX-SYNTHESIS.md), `MetamathematicalMinimalBasis`, `EvaluativeLegitimacy`, [`RemainingFormalClosures`](REMAINING-FORMAL-CLOSURES.md), `Becoming.FallibleInquiry`, `RenewalBridge`, [`AttentionCommonsFraming`](../../../papers/attention-commons-and-concurrent-framing/README.md), [`LivingMindMap`](../../../papers/living-mind-full-map/README.md), [`DiscreteCausalSpacetime`](GRAVITY-EMERGENCE-SYNTHESIS-AND-AUDIT.md), `CoAlignmentGrandUnification`, [`ExchangeLawRepresentation`](EXCHANGE-LAW-REPRESENTATION.md), [`TransitionGluingSplit`](TRANSITION-GLUING-SPLIT.md), [`BecomingPalomarFacade`](EXTERNAL-AI-FORMAL-PROOFS-2026.md), [`NativeStructuralBridges`](NATIVE-STRUCTURAL-BRIDGES.md), [`WenLi`](../daoli/WENLI-CORE.zh.md), `WenLiAbduce`; `0` `bridges-legacy`) in [`periphery-manifest.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json).

---

## Step 3 (~15 min) — Run the Guarded Runtime & Anti-Green-Light Trajectory Auditor

Run the zero-dependency Python runtime ([`experiments/guarded-alignment-runtime/README.md`](../../../experiments/guarded-alignment-runtime/README.md)) in a subshell from repo root to inspect concrete `OBSTRUCTED` counter-witnesses, the `10/10` stylised `GUARDED` reference, the anti-Green-Light trajectory auditor, and the full `-O` test suite:

```bash
(cd experiments/guarded-alignment-runtime && \
  PYTHONDONTWRITEBYTECODE=1 python3 -B -m guarded_alignment run proposal_coarse_handoff_option_loss && \
  PYTHONDONTWRITEBYTECODE=1 python3 -B -m guarded_alignment run proposal_performative_facade_obstructed && \
  PYTHONDONTWRITEBYTECODE=1 python3 -B -m guarded_alignment run proposal_guarded_open_alignment --json && \
  PYTHONDONTWRITEBYTECODE=1 python3 -B -m guarded_alignment audit-demo all --json && \
  PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s tests -v)
```

**Confirm:**
- `proposal_coarse_handoff_option_loss` emits `OBSTRUCTED` on `handoff_option_slack`: at `B=30, M=8, sigma=0`, constructive lower bound `B // M - sigma = 3` (`attained_max_loss=3`) and heterogeneous cell merge collapses option value by `120` at threshold `3/4`.
- `proposal_performative_facade_obstructed` emits `OBSTRUCTED` on `performative_anti_gaming`: `effort_base + m * effort_fake = 2 + 2 * 3 = 8 <= effort_keep = 10` (`m=2 < m*=3`), predictable static schedule leaves `2` unprobed slots `>= initial_reserve = 2`, and single/redundant channels miss XOR split facades.
- `proposal_guarded_open_alignment` emits `GUARDED` (`10/10` checks) — and explicitly carries the Rule 2 boundary warning (self-checked flags from a constructed example; never claims real-world `PROVED`).
- Every demo in `audit-demo all --json` reports `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`.
- `unittest` passes **`512`** core unit tests under `-O` (plus **`188`** E2E tests in `tests/e2e_prc/` = **`700`** total, including `tools/daoli.py` unified structural-case and IR verification).
- Optionally read [`LLM-AUDIT-RESULTS.md`](../../../experiments/guarded-alignment-runtime/LLM-AUDIT-RESULTS.md) against its [pre-registered protocol](../../../experiments/guarded-alignment-runtime/PRE-REGISTERED-LLM-AUDIT.md): `audit-llm` reports `0` registered defeats over two on-disk, already-summarized LLM archives, which tests the adapter and engine first and the models only secondarily, and still reports `NEVER_CERTIFIED_BY_FINITE_LOGS`.

---

## Step 4 (~15 min) — Recover a Failed Prediction & Its Original Scope

Check that broken predictions, failed bridges, and stress-lab walls stay documented verbatim beside the original claims rather than being quietly edited away:

1. **Frozen historical refutation (`UE31b`):** Open [`TESTS.md#failed`](../../../TESTS.md#failed) and inspect row **`UE31b`** (flour-beetle cultures): `T2`'s former wording (*"as far as anything measured does"*) failed to the fewer-variable pupae-and-adults class (`0.83` vs. `0.004` residual variance removed). Note also `MQ3` (`0/4` across `113` fish stocks), `EM1`, `IN1`, and `LA2` in the same file.
2. **Synthetic Neural Alignment Stress Lab (`B4` / `B5` + `b5_controls.py`):** Open [`experiments/neural-alignment-stress-lab/RESULTS.md`](../../../experiments/neural-alignment-stress-lab/RESULTS.md) and inspect:
   - **§0 & §4 (`B4` failure wall):** `full_guarded` still collapses `25–50%` across `FAIL_correlated_pool_drift` (`0.50`), `FAIL_long_lag` (`0.45`, flagged in `B5` as `0.20` on fresh seeds), `FAIL_high_lr` (`0.25`; `0.40`/`0.80` on `B5` fresh seeds), and `FAIL_severe_aliasing` (`0.25`). Also verify `B3`'s `stale_snapshot_serialized` (`20/20` collapse) vs. live post-commit reread (`0/20`).
   - **§5.0 & §5.2 (`B5` pre-registered failures):** **`4/11` pre-registered predictions (`P8–P11`) failed** and remain marked `NO` against commit `dc241c915` (`G1` blind throttling survives even at zero-signal `alias = 1.0`, while open-loop channel `J = 0.000` at `lag = 8`).
   - **§5.4 (`b5_controls.py` matched-veto random-dissent control):** `M9_random_veto_matched_rate` (`p = 0.5325`, zero hidden signal, no anchor) matches `M9_anchor_aliased_1.0` at **`1/20 = 0.05` collapse** (`95.8` vs `95.8` triggers, `0.587` vs `0.597` output), consistent with independent dissent rather than hidden-state information driving `P8`'s survival (post-hoc control at `n = 20`, Wilson CI `0.01–0.24`).
3. **Prospective Real-Learner Study (`ReinforcePolicy` contraction, mode-switch & rotating-PCA study):** Open [`real-learner-b1-b2-b3/RESULTS.md`](../../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/dual-track-waves-2026-11-24/real-learner-b1-b2-b3/RESULTS.md) (§2, §4–§6) and verify:
   - Contraction check: **`chosen_m = null`** (`eps_m + alpha_m >= 1` for all `m ∈ {1, 2, 4, 8}`; finite-horizon fallback `m = 8` tube only).
   - Online mode-switch Arm C: **`online_passed = false`** (exact gap `0.008426 < 0.05`, empirical CI `[-0.043571, 0.048942]` near softmax saturation).
   - Rotating-PCA paired streams: **`51/54`** natural streams that reached protective execution relapsed into collapse (`61/64` natural collapses total vs. `0/64` clamped at `z = (0, 1)`).
4. *(Optional, outside the 60-minute window)*: to re-run the multi-seed neural stress lab locally (`~60s` CPU total, pure stdlib):

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -m unittest discover -s experiments/neural-alignment-stress-lab -p 'test_*.py' -v
PYTHONDONTWRITEBYTECODE=1 python3 -B experiments/neural-alignment-stress-lab/run_all.py --with-b5 --seeds 20
PYTHONDONTWRITEBYTECODE=1 python3 -B experiments/neural-alignment-stress-lab/b5_controls.py --seeds 20
```

---

## Step 5 (~10 min) — Inspect the Two Firewalls & Complete the Reviewer Scorecard

Check both epistemic firewalls directly in Lean and runtime code before recording your cold-read verdict:

1. **Normative firewall (`not_entails`):** Inspect [`ScopeDynamics.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ScopeDynamics.lean#L95-L108) (`scopeLaw_not_entails`, `scopeLaw_cannot_entail_unrestricted`) and [`SeamLoop.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean#L903-L920) (`seamLoop_metaethical_firewall`). Confirm that given at least one standpoint and one formation (`p : Pos`, `f : F`) and a satisfiable dynamical law, no law reading only dynamics entails `Unrestricted` across all significance assignments — and note clearly that this holds by construction because significance is a free parameter.
2. **Empirical recognition firewall (Rule 2):** Inspect the Rule 2 boundary strings in [`proposal_audit.py`](../../../experiments/guarded-alignment-runtime/guarded_alignment/proposal_audit.py) and [`trajectory_audit.py`](../../../experiments/guarded-alignment-runtime/guarded_alignment/trajectory_audit.py). Confirm that finite-state Lean theorems and exact-rational runtime specs never certify that a deployed neural policy satisfies bounded step drops, exact Markov kernels, or stationary couplings, and that finite trajectory logs never exit `NEVER_CERTIFIED_BY_FINITE_LOGS`.

### Independent Human Cold-Read Scorecard

*Score each row `Pass / Partial / Fail` using the evidence you verified in Steps 1–5. The [review packet](../review/README.md) and [External Cold-Read Invitation](../review/EXTERNAL-COLD-READ-INVITATION.md) hold the review record and reply template (for an automated non-Lean dry-run of these checks, see `python3 -B -O experiments/final-form-cold-read-audit/rehearse_human_audit.py` — labeled `AI_DRY_RUN_REHEARSAL_ONLY`, never a substitute for external human review).*

| # | Audit Question | Where to Falsify It | Verdict (`Pass / Partial / Fail`) |
|---|---|---|---|
| 1 | **Zero-axiom & non-vacuity integrity?** Do authored core declarations carry `0` axioms (with `generated_axiom_dependencies` separated) and concrete inhabited witnesses (`SeamLoop.recognition_backedge_witness`, `SharpnessSuite`)? | [`becoming-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/becoming-verification.json), [`SeamLoop.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean), [`test_seam_loop_tampers.py`](../../../experiments/hard-unknowns/test_seam_loop_tampers.py) | _[unscored]_ |
| 2 | **Prior-literature candor?** Are restatements (Manheim & Garrabrant, Zhuang & Hadfield-Menell, Moore, Paz, Hubinger et al., Arthur, Stigler, Hardin, Gordon / Dasgupta & Heal) credited openly rather than claimed as brand-new inventions? | [ALIGNMENT-FOUNDATION.md §4](../ALIGNMENT-FOUNDATION.md#4-prior-literature-placement--building-on-established-foundations), [`08-METHOD.md#known-results`](../chapters/08-METHOD.md#known-results) | _[unscored]_ |
| 3 | **Failure-first empirical honesty?** Are `UE31b`, `MQ3`, `B4`'s `25–50%` guarded collapses, `B5`'s `4/11` failed predictions + matched-veto control, and the Prospective Real-Learner Study's `chosen_m = null` / `online_passed = false` / `51/54` relapse kept upfront? | [`TESTS.md#failed`](../../../TESTS.md#failed), [`neural-alignment-stress-lab/RESULTS.md`](../../../experiments/neural-alignment-stress-lab/RESULTS.md), [`real-learner-b1-b2-b3/RESULTS.md`](../../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/dual-track-waves-2026-11-24/real-learner-b1-b2-b3/RESULTS.md) | _[unscored]_ |
| 4 | **Rule 2 model-to-world separation?** Do runtime outputs and prose deny automatic transfer from stylised specs to real deployments and enforce `NEVER_CERTIFIED_BY_FINITE_LOGS`? | [`proposal_audit.py`](../../../experiments/guarded-alignment-runtime/guarded_alignment/proposal_audit.py), [`trajectory_audit.py`](../../../experiments/guarded-alignment-runtime/guarded_alignment/trajectory_audit.py) | _[unscored]_ |
| 5 | **Normative firewall (`not_entails`)?** Is `not_entails` stated strictly (requiring `p : Pos`, `f : F`, satisfiable dynamics; holding by construction) without smuggling ethical claims from Lean dynamics? | [`ScopeDynamics.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ScopeDynamics.lean#L95-L108), [`SeamLoop.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean#L903-L920) | _[unscored]_ |
| 6 | **Front-to-source consistency?** Do all counts and claims in [ALIGNMENT-FOUNDATION.md](../ALIGNMENT-FOUNDATION.md) match [KERNEL-INDEX.md](../results/KERNEL-INDEX.md), [LIVING-LENSES.md](../LIVING-LENSES.md), [`RESULTS.md`](../../../RESULTS.md), and [`TESTS.md`](../../../TESTS.md) without overstating what the receipts support? | [KERNEL-INDEX.md](../results/KERNEL-INDEX.md), [LIVING-LENSES.md](../LIVING-LENSES.md), [`RESULTS.md`](../../../RESULTS.md), [`TESTS.md`](../../../TESTS.md) | _[unscored]_ |
