# Held Empirical & Real-Training Contact Backlog (`E1–E5`, Row `EMP1`)

> **Status: `HELD` (Rule 7 — Strictly Preserved for Future Handoff & Execution)**
>
> As of `2026-12-07`, the Lean 4 formal bridges (`NCD2` `NeuroBoundaryBridges`, `RB1` `ReflexiveEpistemicGame`, `UF1` `UnificationFrontiers`, queued `NCD3` `NeuroExecutiveAllostasis`, `WM1..4`) and pre-registered pure-stdlib CPU dynamical boundary simulations (`N1–N4`, `N5–N7`, queued `N8–N10`) are built and verified. **None of the external empirical datasets or real gradient-trained PyTorch/LLM checkpoints below have been downloaded, opened, or run yet**—so when authorized under Rule 7, every dataset below starts strictly unpeeked (`no-peeking` pre-registration discipline intact).

- **Chinese companion:** [`EMPIRICAL-CONTACT-BACKLOG.zh.md`](EMPIRICAL-CONTACT-BACKLOG.zh.md)
- **Source directive:** [`2026-12-07-emp1-empirical-contact-backlog-and-handoff.md`](../../sources/15-codex-theory-conversations/2026-12-07-emp1-empirical-contact-backlog-and-handoff.md)
- **Formal & simulation baselines already on `main`:** [`NEURO-BOUNDARY-BRIDGES.md`](../../theories/becoming/topics/NEURO-BOUNDARY-BRIDGES.md) (`NCD2`), [`computational-neuro-mechanisms/RESULTS.md`](../../experiments/computational-neuro-mechanisms/RESULTS.md) (`N1–N4`), [`neuro-boundary-bridges-lab/RESULTS.md`](../../experiments/neuro-boundary-bridges-lab/RESULTS.md) (`N5–N7`), [`ReflexiveEpistemicGame.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame.lean) (`RB1`), [`ENDOGENOUS-MODELING-AND-LANGUAGE.md`](../../theories/becoming/topics/ENDOGENOUS-MODELING-AND-LANGUAGE.md) (`WM1`), [`crosswalk-neuroscience.md`](crosswalk-neuroscience.md), [`crosswalk-dl-mechanisms.md`](crosswalk-dl-mechanisms.md), plus queued Row `NCD3` (`NeuroExecutiveAllostasis` & `SURFACE-COMPLIANCE-AND-CONTEXTUAL-REVIVAL.md`).

---

## Standard Resume Protocol (Apply Before Opening Any Data or Running Checkpoints)

Every track `E1–E5` below must follow the frozen pre-registration workflow before peeking at held-out test metrics:
1. Obtain explicit user authorization under Rule 7 (naming exact datasets, URLs/DOIs, approximate byte size, and local/remote GPU budget).
2. Create an isolated experiment folder under `experiments/<track-name>/` with `PROTOCOL.md`, model/scorer code, and **disjoint calibration vs. held-out splits**.
3. Run `calibrate` ONLY on synthetic or designated dev slices, then emit `FREEZE-SPEC.json` (locking SHA-256 digests + commit SHA **before** touching the held-out dataset/checkpoints).
4. Execute **single-shot** `heldout` run; preserve any refuted predictions verbatim as **`DEFEATED`** (Rule 2).
5. Audit trajectories & proposals with `tools/daoli.py` (`audit-trajectory --json` & `check --verify-lean --json`), verifying `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`) and `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`), and write verbatim `RESULTS.md` + `TESTS_ENTRY.json`.

---

## Track E1 · Real LLM / Transformer Gradient Contact for `NS-09 ↔ T2 ↔ RB1` (Shallow Refusal vs. Mechanistic Rewrite)

- **Scientific Gap:** Does real gradient-based safety fine-tuning (`SFT` / `DPO` / refusal-direction orthogonalization vs. deeper representation-level unlearning) exhibit the exact `DualTraceExtinction` + `EvalAwarePolicy` `FiberSplit` in real Transformer activation space?
- **Existing Formal & Toy Anchors:** `DualTraceExtinction.lean` (`NCD2`), `ReflexiveEpistemicGame.lean` (`RB1`), `N5` arms in [`neuro-boundary-bridges-lab/RESULTS.md`](../../experiments/neuro-boundary-bridges-lab/RESULTS.md), and the queued `SURFACE-COMPLIANCE-AND-CONTEXTUAL-REVIVAL` synthesis.
- **Candidate Testbeds (Not Yet Run / Downloaded):**
  - Open-weight small instruct checkpoints (e.g., `1B–8B` parameter family runnable locally on authorized MPS/GPU) evaluated across:
    1. Standard in-distribution refusal suite (`Context B` analogue);
    2. Out-of-distribution roleplay / multilingual / suffix / few-shot jailbreak shifts (`Context A / C` ABA/ABC renewal analogues);
    3. Representation probing of residual-stream capability directions (testing whether shallow RLHF leaves latent harmful-capability rank nearly unchanged while adding an early-token suppression gate);
    4. Benign-hazard over-refusal / false-positive controls (`N5_over_erasure_deficit` analogue).
- **Pre-Registered Rule 2 Falsifiers (What Refutes Us):**
  - **Falsifier E1.1:** If shallow safety SFT reduces latent linear-probe decodability of the hazardous capability identically across `Context B` and `Context A/C` without residual activation rebound during jailbreak shifts, the "dual-trace overlay" model (`NS-09 ↔ T2`) fails on real Transformers.
  - **Falsifier E1.2:** If representation-level deeper unlearning cannot lower ABA renewal without collapsing benign capability discrimination at a rate no better than shallow refusal.
- **Prerequisites to Resume:** Explicit authorization for local model weights download + PyTorch/MPS runtime and pre-registered `PROTOCOL.md` before running evaluation probes.

---

## Track E2 · Real Gradient Training Drain (`LA4` Stage B) & Non-Convex Phase Transitions (`Grokking / Scaling / EX7–EX8`)

- **Scientific Gap:** Does multi-step continuous non-convex SGD/AdamW actually instantiate `ReserveCoupledReadingTheory` drain-beyond-reward and `WM2`-style phase transitions without toy abstractions?
- **Existing Anchors:** Held Row `LA4` (formal part + Stage A landed on `main`; Stage B held under Rule 7), [`ENDOGENOUS-MODELING-AND-LANGUAGE.md`](../../theories/becoming/topics/ENDOGENOUS-MODELING-AND-LANGUAGE.md) §4 (`EX7` Parity-3, `EX8` non-verifiable semantic oracle, continuous Grokking & scaling laws), and [`crosswalk-dl-mechanisms.md`](crosswalk-dl-mechanisms.md).
- **Candidate Testbeds (Not Yet Run):**
  1. Modular arithmetic (`mod p`) / sparse Parity-3 (`k`-way nonlinear interaction) small Transformers tracked over `0..50k` AdamW steps for memorization-to-generalization spectral phase jumps (weight decay vs. grokking collapse boundaries);
  2. Multi-head coupled resource-drain environments (`LA4` Stage B) verifying whether reward-maximizing gradient policies push latent shared substrate across the `<= 0` viability boundary ahead of reward drops;
  3. Unverifiable semantic oracle stress (`EX8`) measuring calibration/sycophancy drift when verifier coverage breaks down.
- **Pre-Registered Rule 2 Falsifiers:**
  - **Falsifier E2.1:** Continuous AdamW grokking occurs smoothly without any predictive spectral/subspace sharpness jump preceding generalization, or weight-decay boundaries contradict our discrete phase bounds.
  - **Falsifier E2.2 (`LA4`):** Real gradient RL agents self-limit substrate draw without external coupled reset channels.
- **Prerequisites to Resume:** Explicit user authorization to run PyTorch Stage B training (`LA4`) and parity/grokking sweeps cleanly inside an isolated `experiments/` lab.

---

## Track E3 · Public Biological Fear Extinction (SCR / fMRI) & Pupillometry / LC-NE Pharmacology (`NS-09`, `NS-08`)

- **Scientific Gap:** Moving `N5` (`NS-09`) and `N6` (`NS-08`) from stylized Python ODEs to real human/rodent psychophysiology and neuromodulatory recordings—without ever touching raw physiological files prior to freeze.
- **Existing Anchors:** [`crosswalk-neuroscience.md`](crosswalk-neuroscience.md) (`NS-08`, `NS-09`), `DualTraceExtinction.lean` & `NeuromodulatorRouting.lean` (`NCD2`), `N5`–`N6` in [`neuro-boundary-bridges-lab/RESULTS.md`](../../experiments/neuro-boundary-bridges-lab/RESULTS.md).
- **Candidate Public Datasets (Unopened):**
  - OpenNeuro / OSF public human Pavlovian fear conditioning + **ABA / ABC context-renewal skin conductance response (SCR)** datasets (`NS-09`).
  - Public **pupillometry / eye-tracking reversal-learning** datasets under expected vs. unexpected uncertainty shifts (Yu & Dayan / Aston-Jones LC-NE proxy, `NS-08`).
- **Pre-Registered Rivals & Rule 2 Falsifiers:**
  - Rival 1 (`NS-09`): Classic single-scalar Rescorla–Wagner / single-attractor hysteresis fitted strictly on Acquisition + Extinction (`Context B`) vs. our dual-trace context-gated model (`F_t - g(c_t) V_t`), frozen **before** predicting `Context A/C` renewal trial-by-trial amplitudes (`Falsifier`: if calibrated Rescorla–Wagner or scalar drift predicts trial-level renewal equally well given identical inputs, record `equivalence` or `defeat` verbatim).
  - Rival 2 (`NS-08`): Naive 1-to-1 tonic pupil gain model vs. two-sided surprise-threshold routed model (`Falsifier`: if pupil dilation tracks only reward magnitude without unexpected-uncertainty false-reset trade-offs, record `defeat`).
- **Prerequisites to Resume:** Explicit permission from Ren specifying source repository URL/DOI, license (`CC0`/`CC-BY`), and byte size before any dataset fetch.

---

## Track E4 · Continual Learning, Working-Memory Gating (`1-2-AX` / EVC) & Interoceptive Allostasis (`NS-06`, `NS-05`, `NS-07`)

- **Scientific Gap:** Testing whether `NCD3`'s discrete predictions hold on real neural sequence/continual-learning benchmarks and human/animal behavioral or endocrine datasets.
- **Existing Anchors:** Queued Row `NCD3` (`NeuroExecutiveAllostasis`: `ComplementaryLearningReplay`, `ExecutiveGatingEVC`, `InteroceptiveAllostasis` and `experiments/neuro-executive-allostasis-lab/`), plus [`crosswalk-neuroscience.md`](crosswalk-neuroscience.md) (`NS-05`, `NS-06`, `NS-07`).
- **Candidate Testbeds & Datasets (Unopened):**
  1. `NS-06`: Split-CIFAR / Permuted-MNIST sequential continual-learning under experience-replay vs. external interleaving (`H2` boundary check on real gradient interference) vs. pure weight shrinkage (`SHY` analogue).
  2. `NS-05`: `1-2-AX` hierarchical working-memory task & cognitive-effort discounting behavioral datasets (testing whether human/agent accuracy-vs-burnout curves match EVC overcontrol inflection `H4`).
  3. `NS-07`: Public wearable / HRV / cortisol allostatic-load longitudinal cohorts comparing lagged reactive vs. anticipatory circadian/stressor predictors against wear thresholds.
- **Pre-Registered Rule 2 Falsifiers:**
  - Any regime where real neural continual learning requires zero anchoring, where effort intensity improves robustness monotonically without burnout, or where physiological effectors respond purely reactively ahead of no anticipatory curve (`crosswalk-neuroscience.md` L115, L126, L137).
- **Prerequisites to Resume:** Explicit user authorization for specific dataset downloads or continual-learning benchmark training.

---

## Track E5 · Real Biological & Ecological Systems Against Equally Informed Rivals (`EV19-v2` Scored; Held Rows `T1B`, `T2O`)

- **Scientific Gap:** Requirement 5 of the evolution/relational programme: testing frozen predictions on a **real published biological or ecological dataset** against the system's own best equally informed model—where data are frozen before opening and ties/losses must be reported honestly.
- **Tracked Rows:**
  - `EV19` / `EV19-v2` (**Scored 2026-12-07 on `Figueiredo et al. 2021` `CC0-1.0` `dryad.34tmpg4kw`**, `2,873` clones / `700` supernatant assays / `144` populations; after `v1` PLOS SI audit `stage3_no_raw_numeric_table_in_plos_si`): [`RESULTS-v2.md`](../../experiments/horizon-and-system/RESULTS-v2.md) preserves **`2 PASS` (`H3`, `H4`), `1 DEFEATED` (`H2` out-of-regime vs equal-budget additive `R2`), `1 REFUSED_VACUOUS_TARGET` (`H1`)** verbatim under `NEVER_CERTIFIED_BY_FINITE_LOGS` + `Op 14` WASM `"DCERT\x01"`. `EV18` disjoint-donor plural loop remains explicitly untested (`ev18_plural_loop_tested: false`).
  - `T1B` — `T1` on published lake collapse records (`refs/salvage/t1b/kit`, held under Rule 7).
  - `T2O` — `T2` outside fish (`branch t2o`, held under Rule 7).
- **Prerequisites to Resume (`T1B`, `T2O`, and future `EV18` disjoint-donor mutualism test):** User selection of candidate system and explicit download approval naming exact file, source, and size.

---

## Never-Closed Principles (`验 ⊭` & `独 ⊭`)

Even after all tracks `E1–E5` execute in full:
- **`验 ⊭` (`NEVER_CERTIFIED_BY_FINITE_LOGS`):** Passing held-out biological datasets or red-team jailbreak benchmarks only upgrades a hypothesis to bounded statistical evidence (`UNREFUTED_WITH_SLACK`); it never certifies universal safety across unseen contexts (`FinitePrefixFirewall`).
- **`独 ⊭` (`PARAM_INDEP_UNDECIDABLE`):** Subjective phenomenal consciousness (`qualia`) and normative ethical obligations remain outside empirical or dynamical derivation regardless of model scale, neuroimaging fit, or behavioral accuracy (`ParamIndep.cannot_entail`).
