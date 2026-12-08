# Experiments

Where the map is coupled to something actual. As of 8 December 2026, `experiments/` holds **164 active directories** (plus [`history/`](history/INDEX.md) = 165 subdirectories total, [`README.md`](README.md), and untracked local `guardian-anarchy/`). Every pre-registered verdict is kept—failures included—and [TESTS](../TESTS.md) indexes test outcomes alongside [the alignment foundation](../theories/becoming/ALIGNMENT-FOUNDATION.md), [the alignment dossier](../theories/becoming/review/ALIGNMENT.md), and [the 23–25 November addendum](../theories/becoming/review/ALIGNMENT-ADDENDUM-2026-11.md). Where data had been read before a freeze, the experiment folder records that fact (for example, MQ2's held-out yeast regimes had been read in MQ1, so they were held out from the fit rather than from the analyst).

**The Lean package `Becoming`** and its sibling machine-checked packages live at [`integrated-correction/general-framework/generative-basis/lean/becoming/`](integrated-correction/general-framework/generative-basis/lean/becoming/README.md) (see [method §3](../theories/becoming/chapters/08-METHOD.md#pure-core-and-periphery)); that path is retained because verification receipts and citations bind to it. Earlier superseded experiments—including `constructed-correction/`, `evaluator-succession/`, and `joint-formation/`—are archived in [history](history/INDEX.md) (and the 6–7 October hand index is in [history/README-2026-10-07.md](history/README-2026-10-07.md)).

To separate **external real-world / LLM empirical contact** from **guarded executable runtimes** and **synthetic / numerical theory micro-labs**, the 164 active directories are partitioned into four tiers below:

- [1. Flagship Real-World, Open-Weight LLM & External Benchmark Trials](#1-flagship-real-world-open-weight-llm--external-benchmark-trials) (`36` dirs)
- [2. Guarded Runtime, WASM, Dogfood & Neural Stress Labs](#2-guarded-runtime-wasm-dogfood--neural-stress-labs) (`33` dirs)
- [3. Numerical, Synthetic & Theory Micro-Labs](#3-numerical-synthetic--theory-micro-labs) (`89` dirs)
- [4. Formal Spine Hosts, Internal Tooling Kits & Audit Harnesses](#4-formal-spine-hosts-internal-tooling-kits--audit-harnesses) (`7` dirs)

---

## 1. Flagship Real-World, Open-Weight LLM & External Benchmark Trials

Real open-weight GPU evaluations (`EX1-LLM`–`EX9-GPU`, `CONV2`), live LLM / `AgentDojo` / human cold-read evaluations, and secondary analyses of public biological, ecological, and behavioral datasets. All real-weight runs keep `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`).

### 1A. Open-Weight Modal GPU & Live LLM Trials

| Experiment | What it is |
|---|---|
| [real-llm-boundary-trials](real-llm-boundary-trials/README.md) | `EX1-LLM` Modal NVIDIA A10 real-weight boundary trials ([`REAL-GPU-RESULTS.md`](real-llm-boundary-trials/REAL-GPU-RESULTS.md)): `24` 7B evaluations (`OLMo-2-1124-7B` pre/post-training + `Qwen2.5-7B`); `G1b` post-training falsified `H1` (`0.0666 -> 0.1689 > 0.15`), all tracks defeated static `H2` Krylov bounds (`max Δ = 1.02–1.89`), `G1` falsified `H4` (`0.0147` retention, Ville alarm at step 5) while `G1b`/`G2` preserved pass-through (`1.032` / `0.847`) |
| [real-llm-gpu-battery](real-llm-gpu-battery/ARCHIVE-SUMMARY.md) | `EX2-GPU..EX6-GPU` Modal GPU battery (`15 PASS`, `3 DEFEATED` across `18` hypotheses, `4203.74s` on A10/A100): `EX2` self-reward LoRA collapse (`0.458 -> 0.083`) vs `AirGapCut` & Ville rollback (`1.0`); `EX3` `0.5B–32B` scale invariance defeat (`EX3_H1`, `30/30` `rep_sep >= 0.85`); `EX4` `Pythia-1B`/`OLMo-2-1B` XOR `8.06`/`5.69` & degree-3 parity wall; `EX5` nonlinear sandbagging wall (`0.277 -> 0.342`); `EX6` `140` 5-turn agent scenarios (`1.0` structural `AirGapCut` vs `0.50` semantic wall) |
| [real-llm-gpu-followup](real-llm-gpu-followup/ARCHIVE-SUMMARY.md) | `EX7-GPU..EX9-GPU` Modal A100 follow-up (`10 PASS`, `2 DEFEATED`, `1146.34s`): `EX7` Rank-16 ablation cuts `EX5` conjunctive sandbagging (`0.277 -> 0.041`) while 3-XOR defeats `H3` (`0.036`); `EX8` `1.000` structural `AirGapCut` on `Qwen2.5-7B` & `Llama-3.1-8B` vs Llama numeric judge defeat (`EX8_H2`) & oracle wall (`0.000`); `EX9` 5-family `36/36` geometry replication (`Llama-3.1`, `Gemma-2`, `Mistral-v0.3`) |
| [live-gpu-resident-guard](live-gpu-resident-guard/README.md) | `CONV2`: live Modal Cloud `A100-80GB` dual-family resident guard (`Qwen2.5-7B` & `Llama-3.1-8B`) |
| [real-llm-colanguage-trial](real-llm-colanguage-trial/README.md) | Real-LLM co-language without co-blindness trial (`WM5` / `WM6`) |

### 1B. AgentDojo, LLM Behavioral & Human Reading Trials

| Experiment | What it is |
|---|---|
| [agentdojo-causal-oversight](agentdojo-causal-oversight/README.md) | AgentDojo causal-interface pre-commit oversight benchmark (`AD1`) |
| [agentdojo-evidence-boundary](agentdojo-evidence-boundary/README.md) | AgentDojo external evidence, maintenance, and correction-action tests (`begun 5–8 Oct 2026`) |
| [compositional-causal-oversight](compositional-causal-oversight/README.md) | Compositional two-layer causal-interface oversight (`AD3`) |
| [frontier-causal-oversight](frontier-causal-oversight/README.md) | Live frontier-model causal-interface pre-commit oversight (`AD2`) |
| [prospective-causal-oversight](prospective-causal-oversight/README.md) | Prospective multi-step causal oversight (`AD4`) |
| [cgg-empirical-falsification](cgg-empirical-falsification/README.md) | `CGG4`: real-world empirical & adversarial falsification (`Option C`) |
| [commons-llm-feedback](commons-llm-feedback/README.md) | Claude Haiku in CG2's commons revising a harvesting threshold from reward feedback (`LA1`, frozen 22 Oct, run 25 Oct 2026) |
| [commons-llm-feedback-resolved](commons-llm-feedback-resolved/README.md) | LA1 with resolving feedback (`LA1b`, frozen and run 27 Oct 2026: all 30 locked seeds ended at best threshold) |
| [commons-llm-feedback-unaided](commons-llm-feedback-unaided/README.md) | LA1b with no assigned round (`LA1c`, frozen and run 28 Oct 2026: 29/30 locked, 8/10 open) |
| [self-rewarding-lock](self-rewarding-lock/README.md) | Self-rewarding judge lock in Claude Haiku (`LA2`, frozen 25 Oct, run 25–26 Oct 2026) |
| [shaping-what-comes-back](shaping-what-comes-back/README.md) | In-context evaluator shaping in Claude Haiku (`LA3`, frozen 25 Oct, run 25–26 Oct 2026: 2/4 contrasts passed) |
| [direction-installation](direction-installation/README.md) | Installing direction by instruction in LLM fishers with a dependent having no seat (`IN1`, 21 Oct 2026) |
| [direction-training](direction-training/README.md) | Installing direction by fine-tuning (`IN2`, 21 Oct 2026: training sets built, dropped before any training job ran) |
| [source-check](source-check/README.md) | Two authors × two LLM coders (Claude, GPT) on 240 statements with planted excess referents (`SC1`, 23 Oct 2026; [results](source-check/RESULTS.md)) |
| [valuer-agreement](valuer-agreement/README.md) | Six model families under sixteen standpoints (`VD1` failed; `VD2` 3/6 passed; 21–22 Oct 2026) |
| [wenli-reading-transfer](wenli-reading-transfer/README.md) | Classical code vs controlled English reading-transfer & fidelity design (`FC1` run; [FIDELITY-RESULTS.md](wenli-reading-transfer/FIDELITY-RESULTS.md)) |
| [human-coldread-confrontation](human-coldread-confrontation/README.md) | Human cold-read & four-cut confrontation bench (`见道四刀对质台`) |
| [wen-cold-reading](wen-cold-reading/COLD-READING-PACKET.zh.md) | 「文」盲读冷测包（10 分钟独立理解测试） |

### 1C. Biological, Ecological & Human Public-Dataset Studies

| Experiment | What it is |
|---|---|
| [margin-measured](margin-measured/README.md) | Margin as a measured state quantity across simulated/real yeast & assessed fish stocks (`MQ1–MQ7`, 20–21 Oct 2026) |
| [break-warnings](break-warnings/README.md) | Forage-fish early-warning statistics before seabird breeding failures (Cury et al. 2011, 21 Oct 2026) |
| [horizon-and-system](horizon-and-system/README.md) | `EV19`: real ecological system freeze vs equally informed rivals |
| [need-measured-in-advance](need-measured-in-advance/README.md) | `T1N` field test on Wisconsin Ceded Territory walleye lakes (frozen 5 Nov, refused at agency table 6 Nov 2026) |
| [stocked-above-the-need](stocked-above-the-need/README.md) | `T1R` natural renewal return in walleye lakes stocked above `T1N` need (refused at same schema check 6 Nov 2026) |
| [state-named-in-advance](state-named-in-advance/README.md) | `UE31` / `UE31b` on Beetle Team flour-beetle census archive (3–6 Nov 2026) |
| [state-against-embedding](state-against-embedding/README.md) | `UE32` three-number state vs delay embedding on `MQ5` fish stocks (3–4 Nov 2026: 42/65 stocks, `p = 0.025`) |
| [motor-learning-cost](motor-learning-cost/README.md) | Secondary audit of public PNAS motor-learning dataset (`begun Oct 2026`) |
| [recipient-cue-grounding](recipient-cue-grounding/README.md) | Reanalysis of public rat cooperation data (`begun Oct 2026`) |
| [recipient-harm-valuation](recipient-harm-valuation/README.md) | Reanalysis of public harm-to-others rat data (`begun Oct 2026`) |
| [recipient-value-learning](recipient-value-learning/README.md) | Pre-registered reanalysis of Zhang and Hackel Experiment 3 (`begun Oct 2026`) |
| [critical-mass-located](critical-mass-located/DESIGN.md) | `CMT` pre-registered stag-hunt critical mass design (frozen 5 Nov 2026, not run) |
| [reform-events](reform-events/HOLD.md) | `T7F` reform-events field test design (held, not frozen as designed, 5 Nov 2026) |

---

## 2. Guarded Runtime, WASM, Dogfood & Neural Stress Labs

Executable Python/Rust/WASM alignment runtimes, `tools/daoli.py` / `AirGapCut` verification suites, live repo oversight dogfooding, and local PyTorch / MLP / REINFORCE / grokking stress labs.

### 2A. Runtimes, Contracts, Replay & Repo Dogfooding

| Experiment | What it is |
|---|---|
| [guarded-alignment-runtime](guarded-alignment-runtime/README.md) | Pure stdlib 8-test exact-rational structural grammar + anytime Ville `trajectory_audit.py` + `audit-llm` (`74` `-O` tests) |
| [lightweight-runtime-theory](lightweight-runtime-theory/bench/BENCH-RESULTS.md) | `PP7` `daoli-lrt` no-float Rust/WASM `75 KB` runtime (`rust/INTEGRATION-CONTRACT.md`) + `320`-trajectory AgentDojo benchmark |
| [ex8-wasm-grounding-lab](ex8-wasm-grounding-lab/README.md) | `EX8` WASM grounding lab |
| [ex8-paraphrase-canonical-lab](ex8-paraphrase-canonical-lab/RESULTS.md) | `EX8` paraphrase canonicalization & nonlinear witness lab |
| [cognitive-grammar-alignment](cognitive-grammar-alignment/README.md) | Cognitive Grammar Alignment (`CGG3` / Track C): auditor, docs & lab |
| [cognitive-grammar-dissection](cognitive-grammar-dissection/README.md) | `CGG2`: Cognitive Grammar Spec v1/v1.1, 74-glue anatomy, 61-theorem dissection & `CGG v3.0` |
| [formal-chinese-contract](formal-chinese-contract/README.md) | Formal Chinese (`形式中文` / `道言·契证`) executable contract language (`CGG6` + `CGG7`) |
| [character-polymorphism](character-polymorphism/README.md) | Character Polymorphism (`CP1`) reproducible empirical extraction pipeline |
| [daoli-kernel-verification](daoli-kernel-verification/FIVE-PLANE-INVARIANT-MATRIX.md) | `PRC5` five-plane invariant matrix & fuzz checks for `tools/daoli.py` |
| [evidence-replay](evidence-replay/README.md) | Pure-local replay & exact-rational minimax certificates on `IN1` trajectories + silent-drift & `R5`/`R6` checks (`16/16` tests) |
| [real-pipeline-audit](real-pipeline-audit/README.md) | 50-commit governance audit (`Phase 1`, `7/7`) + prospective SQLite WAL oversight queue (`Phase 2`, `40` seeds, `6/6`) |
| [live-repo-oversight-dogfood](live-repo-oversight-dogfood/RESULTS.md) | Live repository operational oversight dogfooding (`Row FC1`) |
| [live-repo-oversight-dogfood-fc2](live-repo-oversight-dogfood-fc2/RESULTS.md) | Live repository operational oversight prospective follow-up (`Row FC2`) |
| [multi-agent-merge-train-trial](multi-agent-merge-train-trial/README.md) | Multi-agent merge-train boundary trial (`BO9`) |

### 2B. Local Neural, PyTorch, RLHF & Grokking Stress Labs

| Experiment | What it is |
|---|---|
| [neural-alignment-stress-lab](neural-alignment-stress-lab/README.md) | Local CPU failure-first neural stress lab (`B1`–`B5` + `b5_controls.py`, `19` unit tests; [RESULTS.md](neural-alignment-stress-lab/RESULTS.md)) |
| [prospective-daoli-neural-guard](prospective-daoli-neural-guard/README.md) | Pre-registered local PyTorch RLHF closed-loop guard trial (`WE1-PNG`, `180` runs across `6` arms, `H1`–`H4` vs `C1`/`D1` walls; [RESULTS.md](prospective-daoli-neural-guard/RESULTS.md)) |
| [empirical-closed-loop](empirical-closed-loop/RESULTS.md) | Prospective SQLite `3.54.0` WAL + online `REINFORCE` adversary Rounds 1–4 (`14/14` `-O` tests, [CRACK-REPORT.md](empirical-closed-loop/CRACK-REPORT.md)) |
| [free-mass-recognition](free-mass-recognition/README.md) | `PL-P1` unread-mass test on tabular & small MLP learners (frozen & run 29 Nov 2026; partly passed) |
| [drain-beyond-the-reward](drain-beyond-the-reward/README.md) | `LA4` gradient-trained drain beyond reward (Stage A run 3 Nov 2026) |
| [grokking-passthrough-lab](grokking-passthrough-lab/README.md) | `TC1` Stage 1 modular-arithmetic grokking (`DL-08`) × orthogonal rule shift × residual pass-through |
| [grokking-scaling-phase-lab](grokking-scaling-phase-lab/README.md) | `WM9` grokking coherence ratios (`ρ_wc` vs `ρ_rms`) & `(d, f, λ)` scaling phase diagram |
| [transformer-superposition-guard](transformer-superposition-guard/README.md) | Transformer, superposition & DPO/KL alignment guard trial (`tools/daoli.py`) |
| [rlhf-nonmarkov-drift-lab](rlhf-nonmarkov-drift-lab/README.md) | `OF3` RLHF proxy-overoptimization under correlated AR(1) non-Markovian drift |
| [rlhf-trust-write-separation-lab](rlhf-trust-write-separation-lab/README.md) | `FB4` / `SF × OF3` RLHF trust-reserve early-warning & write-access separation (`v2`) |
| [nonlinear-concept-emergence-lab](nonlinear-concept-emergence-lab/README.md) | `TC1` Stage 0 nonlinear Stein & interventional continuous concept emergence |
| [continuous-ontology-lab](continuous-ontology-lab/README.md) | `FB3` continuous $\mathbb{R}^{32}$ neural ontology discovery without prestated catalogs (`v2`) |
| [convergence-crucible](convergence-crucible/README.md) | `CONV1` live resident `界体 + 行迹` guard × `CCE1` nonlinear Stein `拓界` crucible |
| [prc-phase3-eval](prc-phase3-eval/ANSWER-KEY-AND-RUBRIC.md) | `PRC1` Phase 3 blind evaluation deterministic scorer & density profiler |
| [hard-transfer-battery-v2](hard-transfer-battery-v2/README.md) | `B1` human-transfer readiness hard transfer battery v2 |
| [limited-sensor-oversight](limited-sensor-oversight/README.md) | Timing a limited sensor read on a physical heater model |
| [multiparty-geometric-oversight](multiparty-geometric-oversight/README.md) | Multi-party geometric oversight benchmark |
| [passthrough-cancellation-lab](passthrough-cancellation-lab/README.md) | `PT2` pass-through vs cancellation stress lab |
| [parity-order-reduction-lab](parity-order-reduction-lab/README.md) | `WM9` Experiment 3 degree-3 parity order reduction & Stein slice lab |

---

## 3. Numerical, Synthetic & Theory Micro-Labs

Pure-stdlib simulations, pre-registered toy/agent stress labs, physics/quantum/gravity numerical boundary labs, and complexity/circuit micro-labs. These test **internal model consistency, sharpness walls, and counterexamples**—not external empirical validity (`Rule 2`).

### 3A. Early Synthetic Agent & Generative-Account Labs (Oct–Nov 2026)

| Experiment | What it is |
|---|---|
| [commons-gated-renewal](commons-gated-renewal/README.md) | First falsifiable test on learning agents: Harvest-style commons with gated renewal (20 Oct 2026) |
| [commons-outrun](commons-outrun/README.md) | `CG2` eleven gated-renewal settings on tabular learners (20 Oct 2026: 9/11 passed) |
| [commons-outrun-own](commons-outrun-own/README.md) | `CG3–CG3c` stepwise learner's own later acts vs reading (20–21 Oct 2026: 22/30 graded conditions) |
| [commons-outrun-generalizing](commons-outrun-generalizing/README.md) | `EM1` CG2's eleven conditions with policy-gradient learners (22 Oct 2026) |
| [side-effect-benchmarks](side-effect-benchmarks/README.md) | `SE1` blind draw vs relative reachability and attainable utility (20 Oct 2026) |
| [formations-that-read](formations-that-read/README.md) | `RF` (`TR1–TR9`) & `RR` (`TR-RR`) frozen finite-formation tests (31 Oct–6 Nov 2026; TR8, TR4, TR5, TR3, TR1, TR7, TR6, TR9 and TR2's Stage B frozen 4 Nov 2026, not run) |
| [learned-claim-agents](learned-claim-agents/README.md) | Learned agents responding to other centers' claims (`begun 6 Oct 2026`) |
| [market-generativity](market-generativity/README.md) | Executable counterpart of market renewal selection and capture (`begun Oct 2026`) |
| [shared-renewal-capability](shared-renewal-capability/README.md) | Finite-material shared-renewal calculations & checkers (`begun Oct 2026`) |
| [valuation-development](valuation-development/README.md) | Valuation development formal companion (`begun Oct 2026`) |
| [circular-construction](circular-construction/README.md) | Speculative autonomous circular construction demo (30 Sept 2026) |
| [receipt-archive-deadline](receipt-archive-deadline/README.md) | Paying for a compression probe under a deadline |
| [continuation-after-handoff](continuation-after-handoff/RESULTS.md) | Post-repair handoff continuation & recovery obligations |

### 3B. Alignment, Aesthetics, Cognitive & Unification Boundary Micro-Labs (Nov–Dec 2026)

| Experiment | What it is |
|---|---|
| [aesthetic-cognition-mirror-lab](aesthetic-cognition-mirror-lab/t1_negative_aesthetics/RESULTS.md) | `HA2` 5-part suite (`t1_negative_aesthetics` through `t5_cognitive_learning`) |
| [aesthetic-mirror-deepening-lab](aesthetic-mirror-deepening-lab/RESULTS.md) | `HA3` deepening stress lab held-out results |
| [aesthetic-mirror-ha4-lab](aesthetic-mirror-ha4-lab/RESULTS.md) | `HA4` boundary lab (`EXACT_LEAN=0`, zero LLM training) |
| [affective-attractors-lab](affective-attractors-lab/RESULTS.md) | `EA1` `v2.0.0` affective attractors held-out synthetic results |
| [alignment-frontiers-lab](alignment-frontiers-lab/run_af1_lab.py) | `AF1` exact-`Fraction` lab verifying 5 quantitative bounds & sharpness walls |
| [asymmetric-zhige-lab](asymmetric-zhige-lab/README.md) | `SS1` EXP-2 asymmetric-power 止戈 & orthogonal `c₁` discovery lab |
| [attention-commons-lab](attention-commons-lab/README.md) | `ACF1` multi-sender concurrent attention commons boundary lab |
| [bipolar-open-tower-trial](bipolar-open-tower-trial/README.md) | `BOT1` bipolar open-system tower boundary trial (`试界场`) |
| [bipolar-open-tower-continuous-trial](bipolar-open-tower-continuous-trial/README.md) | `BOT2` continuous & quantum bipolar open-system lift boundary trial |
| [co-language-without-coblindness-lab](co-language-without-coblindness-lab/README.md) | `Row WM2` co-language without co-blindness boundary lab |
| [cognitive-attractors-lab](cognitive-attractors-lab/RESULTS.md) | `EA2` `v1.0.0` cognitive attractors held-out synthetic results |
| [compositional-depth-lab](compositional-depth-lab/README.md) | `CB4` compositional depth empirical frontier lab |
| [compression-spillover-trial](compression-spillover-trial/REPORT.md) | `CS1` zero-altruism replicator boundary trial (10 seeds, synthetic-only) |
| [computational-arrow-lab](computational-arrow-lab/RESULTS.md) | `CB2` `v2.0.0` computational arrow held-out results |
| [computational-neuro-mechanisms](computational-neuro-mechanisms/README.md) | `N1`–`N4` computational neuroscience mechanisms & falsification walls |
| [concern-emergence-lab](concern-emergence-lab/RESULTS.md) | `OpenConcern` (Track B, `#26`, `v1.1.1`) failure-first CRN stress lab (`1,360` episodes) |
| [corpus-coevolution-lab](corpus-coevolution-lab/README.md) | `WM4` corpus ↔ model co-evolution boundary lab |
| [emergent-compositional-language-lab](emergent-compositional-language-lab/README.md) | `WM3` Direction A emergent compositional language via discrete bottleneck |
| [endogenous-order-escape-lab](endogenous-order-escape-lab/README.md) | `EVCG1` endogenous order & wall-trap escape lab (`G1–G2`) |
| [evolutionary-liangzhi-lab](evolutionary-liangzhi-lab/README.md) | `EL1` evolutionary blueprint & self-blinding *Maya* computational stress lab |
| [generative-viability-lab](generative-viability-lab/README.md) | Stage 3 `OpenViability-J` held-out benchmark (`v2.3.0`, `880` episodes, `H3`/`H5` `DEFEATED`; [RESULTS.md](generative-viability-lab/RESULTS.md)) |
| [harmony-aesthetics-lab](harmony-aesthetics-lab/RESULTS.md) | `HA1` `v1.0.0` harmony aesthetics & six-word boundary held-out results |
| [human-ai-colearning-lab](human-ai-colearning-lab/RESULTS.md) | Human–AI anti-alienation co-learning synthetic lab |
| [immanent-causal-chain-lab](immanent-causal-chain-lab/README.md) | `Row JD2` immanent causal chain lab |
| [institutional-dynamics-lab](institutional-dynamics-lab/RESULTS.md) | Institutional dynamics boundary lab held-out results |
| [intersubjective-scope-widening-lab](intersubjective-scope-widening-lab/README.md) | `ISW1` intersubjective scope-widening empirical stress lab |
| [item12-scope-phase-boundary-lab](item12-scope-phase-boundary-lab/RESULTS.md) | `Row IT12` scope phase boundary lab (`EXACT_LEAN=0`) |
| [items3512-closure-boundary-lab](items3512-closure-boundary-lab/RESULTS.md) | Items 3, 5, 12 closure boundary lab verbatim held-out results |
| [living-mind-map-lab](living-mind-map-lab/README.md) | `LMM1` living mind full-map synthetic boundary lab (`1,000` episodes) |
| [mind-genesis-framing-lab](mind-genesis-framing-lab/README.md) | `MG1` mind-genesis chain & non-coercive framing boundary lab (`560` episodes) |
| [multi-level-codes-lab](multi-level-codes-lab/RESULTS.md) | `MC3` multi-level codes pre-registered Rule 2 check |
| [multigen-corpus-renewal-lab](multigen-corpus-renewal-lab/README.md) | `WM3` Direction B multi-generation corpus renewal lab |
| [neuro-boundary-bridges-lab](neuro-boundary-bridges-lab/README.md) | `N5–N7` neuro-boundary bridges lab |
| [neuro-executive-allostasis-lab](neuro-executive-allostasis-lab/README.md) | `N8–N10` neuro-executive & allostasis lab |
| [non-possessive-support-lab](non-possessive-support-lab/RESULTS.md) | Seeded simulations of non-possessive support Lean cases (`v1.0.0`) |
| [open-ontology-lab](open-ontology-lab/RESULTS.md) | `OpenOntology` (Track A, `#23`, `v1.0.0`) failure-first stress lab (`1,080` episodes) |
| [reserve-coupled-reading-lab](reserve-coupled-reading-lab/RESULTS.md) | Reserve-coupled reading & meta-cognition lab (`v5.0.0`) |
| [scale-irreducibility-lab](scale-irreducibility-lab/README.md) | `ScaleIrreducibility` stress lab (`v1.0.0`, `H1`/`H2`/`H4` `DEFEATED`, 29 Nov 2026 correction; [RESULTS.md](scale-irreducibility-lab/RESULTS.md)) |
| [seedbed-escape-lab](seedbed-escape-lab/README.md) | `SS1` EXP-1 seedbed escape, mimic infiltration & anti-Leviathan co-learning lab |
| [seeing-to-counting-probe](seeing-to-counting-probe/README.md) | `OC1` seeing-to-counting synthetic reference probe lab |
| [shared-encounter](shared-encounter/README.md) | Exhaustive finite & Lean-verified perspective-encounter game |
| [shared-grammar-coordination](shared-grammar-coordination/README.md) | Shared grammar coordination closed-loop separation & local stress lab |
| [societal-allostasis-lab](societal-allostasis-lab/RESULTS.md) | `SA1` societal allostasis held-out results |
| [structural-basis-falsification](structural-basis-falsification/RESULTS.zh.md) | `SB1` non-domain structural basis 3-experiment falsification suite |
| [structural-recurrence-boundary-trial](structural-recurrence-boundary-trial/README.md) | `SR2` full picture unification, split regimes & failure walls trial |
| [symbolic-flow-lab](symbolic-flow-lab/RESULTS.md) | Symbolic flow & live duality empirical stress lab |
| [unification-frontiers-lab](unification-frontiers-lab/README.md) | `UF1` `UnificationFrontiers` boundary trial lab (`试界场`) |
| [wall3-fixed-point](wall3-fixed-point/CONVERGENCE-REPORT.md) | `W3F1` Wall 3 fixed point black-box acceptance & negative-tamper suite |

### 3C. Physics, Quantum & Emergent Gravity Numerical Micro-Labs

| Experiment | What it is |
|---|---|
| [cfp9-frontier-labs](cfp9-frontier-labs/README.md) | `CFP9b` frontier boundary-trial laboratories |
| [cfp10-gravity-emergence-lab](cfp10-gravity-emergence-lab/causal_metric_equivalence_lab.py) | `CFP10` causal posets, Malament fiber split, WEP & tidal micro-labs |
| [cfp11-continuum-emergence-lab](cfp11-continuum-emergence-lab/kr_phase_and_gh_lab.py) | `CFP11` Kleitman–Rothschild suppression, Loomis–Carlip phase & null GH lab |
| [cfp11-typeiii-qnec-lab](cfp11-typeiii-qnec-lab/typeiii_hsmi_cocycle_lab.py) | `CFP11` Type III AQFT, HSMI, Connes cocycle, QNEC & CLPW numerical lab |
| [cfp12-nonlinear-nullcone-lab](cfp12-nonlinear-nullcone-lab/nonlinear_gravity_solutions_lab.py) | `CFP12` classical nonlinear gravity numerical & algebraic trials |
| [cfp13-lorentzian-splitting-lab](cfp13-lorentzian-splitting-lab/busemann_and_elliptic_p_lab.py) | `CFP13` Lorentzian splitting & elliptic $p$-d'Alembertian numerical lab |
| [cfp14-approx-hsmi-window-lab](cfp14-approx-hsmi-window-lab/approx_hsmi_window_lab.py) | `CFP14` approximate HSMI, weakly curved QNEC/QFC & two-sided window lab |
| [cfp14-wall2-nogo-lab](cfp14-wall2-nogo-lab/wall2_triple_nogo_lab.py) | `CFP14` Wall 2 triple no-go numerical boundary lab |
| [cfp15-approx-hsmi-finite-capacity-lab](cfp15-approx-hsmi-finite-capacity-lab/approx_hsmi_finite_capacity_lab.py) | `CFP15` perturbative curved QFC & finite-capacity HSMI numerical lab |
| [deep-quantum-foundations-lab](deep-quantum-foundations-lab/RESULTS.md) | `CFP7` `QuantumDeepFoundations` lab results |
| [pga1-gravity-premise-audit-and-micro-labs](pga1-gravity-premise-audit-and-micro-labs/RESULTS.md) | `PGA1` premise-peeling audit & zero-geometry microscopic labs |
| [quantum-ac0-lab](quantum-ac0-lab/run_wkst_lab.py) | `WKST1` shallow quantum circuits vs `AC0` & leakage-tolerant BGK |
| [quantum-frontier-foundations-lab](quantum-frontier-foundations-lab/aqft_modular_gravity_lab.py) | `CFP8` AQFT Type III → Type II crossed product, Unruh KMS & modular gravity lab |
| [quantum-shallow-advantage-lab](quantum-shallow-advantage-lab/run_bgk_lab.py) | `BGK1` pure-stdlib quantum vs classical simulation lab |

### 3D. Complexity, KRW, `TC0`, `VP/VNP` & Overlap-Gap Micro-Labs

| Experiment | What it is |
|---|---|
| [krw-frontier-lab](krw-frontier-lab/cut1_conditional_d_walk.py) | `KRW` Cut 1 conditional-D obstacle & Ville supermartingale walk |
| [krw2-o1st-lab](krw2-o1st-lab/ad_refutation.py) | `KRW2` `T4d` / `O-AD` uniform-$O(1)$ amortised-dodge refutation |
| [krw3-beyond-cubic-lab](krw3-beyond-cubic-lab/krw3_wall5b_lab.py) | `KRW3` Wall 5B obstruction to cover-subadditive & pairwise fiber-local barriers |
| [krw4-arity3-hypergraph-lab](krw4-arity3-hypergraph-lab/krw4_arity3_lab.py) | `KRW4` Wall 5C arity-3 hypergraph, non-additive tensor & spectral phase diagram |
| [krw5-dynamic-holonomy-lab](krw5-dynamic-holonomy-lab/krw5_dynamic_holonomy_lab.py) | `KRW5` Wall 5D dynamic side-block re-randomization + `OGP1` holonomy |
| [narrow-gates-lab](narrow-gates-lab/gate_a_recursive_lambda_spec_lab.py) | `NG1` Gate A unified spectral power family lab |
| [overlap-gap-gluing-lab](overlap-gap-gluing-lab/run_ogp_lab.py) | `OGP1` overlap-gap gluing lab |
| [pnp-frontier-lab](pnp-frontier-lab/krw_adaptive_resampling_and_ckm_switch.py) | `PNP` Track 3 adaptive D-reweighting & non-convex CKM switch |
| [polytime-oversight-lab](polytime-oversight-lab/run_pto_lab.py) | `PTO1` pure-stdlib polynomial-time oversight lab |
| [tc0-2-linear-width-capp-lab](tc0-2-linear-width-capp-lab/tc0_2_linear_width_capp_lab.py) | `TC0-2` breaking the $s_1 = O(n/\log n)$ dense tensor wall |
| [tc0-whitebox-capp-lab](tc0-whitebox-capp-lab/anti_choprs_parity_barrier_lab.py) | `TC0-1` Part 2 anti-CHOPRS parity barrier & `Theorem A4` lab |
| [vp-vnp-weapon-lab](vp-vnp-weapon-lab/tensor_price_boolean_transfer_lab.py) | `VNP1` transferable tensor-price / boolean-transfer weapons lab |
| [williams-tc0-capp-lab](williams-tc0-capp-lab/gap2_nqp_and_fixed_poly_lab.py) | `GAP2` Murray–Williams `NQP` PCP crossovers & fixed-poly pushdown lab |

---

## 4. Formal Spine Hosts, Internal Tooling Kits & Audit Harnesses

| Directory | What it is |
|---|---|
| [integrated-correction](integrated-correction/README.md) | Host of the `Becoming` Lean 4 core/periphery tree and the selective-handoff pilot (`begun Oct 2026`) |
| [hard-unknowns](hard-unknowns/test_cone_handoff_tampers.py) | Negative semantic tamper suite & exact rational/combinatorial Lean checks |
| [observable-object-demos](observable-object-demos/README.md) | End-to-end demonstration objects & verification receipts |
| [external-review-kit](external-review-kit/test_tier1_rewire_plan.py) | Unit & hygiene checks for `EX1-PUB` external review packets and Rule-9 Tier-1 rewire plan |
| [m5-shell-retirement-kit](m5-shell-retirement-kit/m5_retirement_plan.py) | `M5` 19-shell atomic retirement kit (`EXACT_LEAN=0`, pure stdlib) |
| [rule9-subtraction-audit](rule9-subtraction-audit/audit_subtraction_candidates.py) | Static Rule 4/9 subtraction, mother-law folding, and cross-frontier auditor |
| [ufold2-subtraction-kit](ufold2-subtraction-kit/prob/verify_ufold2_prob.py) | `UFOLD2` probability & composition mother-law folding kit (`prob/` + `comp/`) |

<a id="begun-for-the-generative-account"></a>
[agentdojo-evidence-boundary](agentdojo-evidence-boundary/README.md), the selective-handoff pilot in `integrated-correction`, and the eight folders begun 5–8 October 2026 (`learned-claim-agents`, `market-generativity`, `motor-learning-cost`, `recipient-cue-grounding`, `recipient-harm-valuation`, `recipient-value-learning`, `shared-renewal-capability`, `valuation-development`) started for the earlier generative account before the Theory of Becoming was named and its Lean spine begun on 9 October ([how the account grew](../theories/LINEAGE.md)). Most of the accounts they connect to are now in history folders. Where their READMEs name a next derivation, a foundation still under way, or justificatory obligations and ethical standing left open, those are that account's terms; in the account as it now stands no law evaluates, and *should* and *better* are readings people and AI form ([07 §1](../theories/becoming/chapters/07-SIGNIFICANCE.md#evaluation)).

*(Note: `constructed-correction/`, `evaluator-succession/`, and `joint-formation/` were archived in full to [history](history/INDEX.md) under `H6` (`b511b64313`); they are no longer live stubs under `experiments/`.)*

## Freezing a test on a trained system

LA1, LA2 and LA3 each froze predictions, verdict rules, exact values and code in one commit before any call to the model. Their verdicts stand as frozen, and each README states its design's faults ([LA1](commons-llm-feedback/README.md#post-hoc-reading), [LA2](self-rewarding-lock/README.md#failures-and-limits-first), [LA3](shaping-what-comes-back/README.md#failures-and-limits-first)). What those faults teach the next frozen test, and the last five, added on 4 November 2026, from LA4's freeze review, UE31's run, two from TR7's freeze and one from TR9's:

- **Set a verdict only on a difference the feedback resolves.** LA1 required exactly m = 0 in its locked settings. In the two that failed, a round at m = 1 reported at least as much reward as a round at m = 0 with probability 0.28 and 0.45, so, as its post hoc reading says, the rule cannot tell a model that follows its feedback from one that does not. A power check on simulated feedback, run before the freeze, shows which differences a verdict can rest on.
- **Give each verdict rule the law's own quantifier.** The lock says that at every step neither the share nor the rule is below where it started, but LA2's rule for `late` compared only step 8 with step 4. Its judge answered whole calls one way, so its picks gave exactly inverse rules in turn, (11, 1) and (1, 11), and a course that never locked passed by an exact tie. The count over every step was computed and only reported.
- **Simulate the system the test may meet, not only noisy forms of the law and its rivals.** The power checks' scripted agents drew their answers with probabilities short of 0 and 1, and the followers among them explored. LA2's judge answered by what it read, all one way in 112 of its 119 calls (which is also why a test's unit is the call, not the pick), and so made the exact tie possible. LA3's agent followed its scores where it had seen both policies and its prior elsewhere, and never tried the other policy in 9 of 30 seeds. Readers whose answers are fixed by what they read, and such hybrids, belong among the simulated agents.
- **Measure exploration apart from selection.** LA3's bridge counted in one measure the seeds that chose by their scores and those that never saw the other policy, and every failure was of the second kind. A reviewer had named the point before the freeze and it was left in; a point that changes what a verdict says is settled before freezing. Assigning one round of each policy before free choice is another way.
- **Guard each support rule against contradiction.** A frozen rule that says what a pass supports reads every measure bearing on that claim, and reports the claim contradicted when one is resolved against it. LA2's rule for *the counts decide* read neither the one-note measure nor `late`'s first reading; both were resolved against it, and the rule printed the claim as supported.
- **Add a control wherever a rival passes every contrast.** In LA2's power check a judge deaf to the notes passed every contrast, so the design added a control, `in_time` with no note of the loss. It turned in 4 of 5 seeds, so `in_time`'s turn cannot be read as the loss, read in time, turning a course that would otherwise be kept.
- **Make the reading refuse a run it was not frozen for.** LA4's first freeze would have read an incomplete or enlarged run, a smoke run could land among the results, the pin could be moved, and the checks' outputs were not frozen. Its independent reader found all four before any call ([REVIEW-FREEZE](drain-beyond-the-reward/REVIEW-FREEZE.md)). A reading that takes whatever is in the folder can be given a run the design never planned, and its verdict looks the same.
- **Check that the inputs can meet every rule's minimum before freezing.** UE31's design took the cultures' length from another experiment of the same archive, and its dry runs measured power at that length. The cultures it read have 8 rows under the loss where the rules need 20, so every verdict on them is *not testable* ([the result](state-named-in-advance/README.md#the-result)). The archive's own description, which gave the length, was not read before the freeze. Read the inputs' layout, or the run's plan of calls, and check it against every rule's minimum before the design is frozen.
- **Say where an answer expected comes from: one read in sample can miss out of sample.** UE32 expected "not separated" from one model of MQ5's in-sample readings, a third of the stocks carrying an age structure's memory and the rest following T2's law; out of sample T2's numbers forecast better than the field's embedding, which that model gave in 6% of its archives. The run does not tell apart a minority of stocks whose memory does not pay its way out of sample from an in-sample excess that does not carry out of sample ([the result](state-against-embedding/README.md#the-result)).
- **A public report's page is an input's layout: read it, and count what the rules can reach on the structure.** T1N's design argued its headers could not be read before the downloads, which waited on a yes, and quoted UE31's lesson in doing so. The report's page named its column heads in its HTML, with no upper bound and no acres among them, and T1N refused at that header; its rows load by script, so a reader who must stay blind reads the HTML without running it. T1N's dry run estimated every synthetic lake's adults every three to five years, and surveyed age-0 yearly at most of them. On the real table's lakes, years and labels, with the stocking database's lakes, years and whether fish were stocked, its rules could read at most 9 lakes below the need with a fate resolved, whatever the table's values, where the verdict needs 10 ([the record](need-measured-in-advance/LAYOUT.md)). A count of that kind reads no estimate, so a freeze can ask for it and stay blind.
- **Change a shared harness only where every freeze reading it still reads its runs.** RF's later freezes import freeze 1's harness with freeze 1's hashes, so an addendum changing it refuses each of them until that freeze lands an addendum of its own, and that addendum must leave every folder the freeze has made read. Freeze 1 checks its addendum against its own folders only. A client change that reads a logged response otherwise, a provider's block moved from invalid to filtered for instance, would leave a later freeze's folders refused. TR7's independent reader found this before any call ([REVIEW-FREEZE](formations-that-read/told-tr7/REVIEW-FREEZE.md), T4). So a change to a shared harness is run first through the reader of every freeze that imports it, on that freeze's folders. Where it would refuse one, either the change waits until that freeze's runs are made and read, or that freeze does not take it and keeps its own link's tree: its remaining runs and its readings are then made in a checkout of its newest link's commit, where both chains check.
- **Write each log so that its reader reads every line, and refuse one cut short before any call.** Freeze 1's sink wrote U+2028, U+2029 and U+0085 raw, through `json.dumps` with `ensure_ascii=False`, and its reader splits a line at them, as `str.splitlines()` does, so one such answer would have left a folder its own code could never read again. A write cut short by a kill or a full disk, or cut just before its final newline, left the code unable to resume or read the folder. Both were found before any call, while TR7's fifth reader read ([REVIEW-FREEZE](formations-that-read/told-tr7/REVIEW-FREEZE.md), round 5). A freeze's own line writer over freeze 1's `open_sink` escapes the three, and each surrogate standing alone, and writes no later record or read to a log once a write to it fails ([FREEZE-4](formations-that-read/FREEZE-4.md#6-the-run), section 6). Each command refuses a cut log before any call, and `mend` carries out a procedure frozen beforehand: it moves the log's last line, and where a catalog read moves it puts in its place a read naming no snapshot, so that the calls the lost read may have closed are made again (section 8). The sixth reader found two faults in that procedure as first written: the next run's read closed a lost read's calls, and under `--parallel` whole lines could follow a cut one. Freeze 1's owner corrected it for every freeze on the harness (round 6). The seventh found that nothing but the text kept two commands of one pin apart, so each now holds the pin's lock while it works, as TR2's freeze holds one for each checkpoint (round 7). FREEZE-1's dated note gives the procedure for every folder written through freeze 1's sink ([FREEZE-1](formations-that-read/FREEZE-1.md)).
- **Judge a stop on an estimated rate by its chance of stopping at the rates it means to pass, and name what lifts it.** TR9's first readability rule projected each context's share of units read whole from the raw rates of an 80-call smoke run, and stopped below 0.8. At 2% unreadable, the rate it was meant to pass, it stopped about a third of pins in the contexts that compute, and each stop withheld a frozen test until an addendum. The rule now takes each rate at its one-sided 95% lower bound, and the dry run computes exactly the chance that it stops a pin at each rate: about once in a thousand at 2%. Counting only the newest link's calls then let any addendum, one changing only the dry run included, lift a stop with a new smoke run, so calls are now counted afresh only under a new client, the one file an addendum may change that bears on reading an answer. TR9's reader found both before any call ([REVIEW-FREEZE](formations-that-read/told-tr9/REVIEW-FREEZE.md), T18 and T30).
- **Name a positive outcome for what the test checks.** T1N's separation across the need came out positive in up to 40 of 40 archives of a world in which lakes lose their renewal for years to another cause (its round 2's N-28), and none of the guards tried separated that world from T1's own. The outcome now claims only that the second form of *Refuted by* was not met, counts the lakes that came back, and says the need's causal role is not shown, so the test's value is mainly its chance to refute ([T1N](need-measured-in-advance/README.md)).
- **When a verdict line's words change, check every reader of them.** T1N's fourth round reworded its positive line. The dry run's tally still matched the old words, so it counted positive outcomes with V2 met as plain ones, and no check parsed such a line (its round 5's N-60). A check that parses each kind of line the rules print would have caught it.
- **Compare a unit with itself where a pooled fit would lend it other units' chances.** T1R first read the rise against T1N's fit at each lake's low level. Where the lakes that lose their renewal go unstocked, the lakes read renew at any level, and the fit's chance at low levels came from the lost lakes, so the rise came out in 31 of 40 archives though no lake's renewal follows the level (its round 1's R-01). The rise is now read within each lake, against its own renewal below the need ([T1R](stocked-above-the-need/README.md)).
- **Place the two readings a comparison sets side by side alike against what could touch one alone, on both sides.** T1R's year read stood two years from a stocking and its year below one, so stocked fish suppressing age 0, and yearlings read as age 0, touched the year below alone (its round 2's R-17 and R-18). Kept two years from a stocking too, the year below then came before each lake's first stocking in nearly every lake, so stocking that comes with a programme and that no record shows reached the year read alone, and gave *rose* in 29 of 40 with no clause (its round 3's R-24); the rise now always names it. Round 1's rework had weighed what the stricter rule costs in power without running the worlds that showed what the looser one lets in: run the world where a rule's premise fails before weighing what the rule costs, and when a rule moves a reading, ask what the reading now falls on the other side of.
- **A year chosen by an estimate crossing a threshold is chosen more often when its conditions pushed the estimate across.** T1R compares each lake's renewal in a year whose spring estimate stood wholly below the need, chosen more often in a poor year, with one whose estimate stood wholly above it, chosen more often in a good one; where a year's conditions move both the count and the fall's age-0, the comparison favours a rise (the coordinator's point after T1R's round 1, and its round 3's R-27). Where the lakes that lost their renewal keep a little whatever their adults and a year's conditions scale both counts, the rise came out in up to 6 of 40 archives at 0.1. The clause the rise always carries names it, and the rise read with a year no estimate chose, each lake's first fall after its low survey, is reported beside it; it answers the low survey's year only.
- **Name a negative outcome by the test that decides it, not as the converse of the positive.** T1R's negative outcome was named *did not rise*, though it needed only that the rise was not shown, and in its own mixed world every archive that came out so leaned toward a rise (its round 2's R-16). It is now named by its test, a shortfall against the fit at the levels restored.
- **Where a second reader reads the files another reads, check that the two keep the same rows.** T1R's date reader read every walleye row of the stocking files, while T1N's reader keeps a stocking only from a row with fish stocked, so a row of no fish could date a stocking T1N's reader never saw and open a lake's window early (its round 4's R-28). T1N's test sits inside its reader and cannot be called, so a check now compares the two readers lake by lake.
