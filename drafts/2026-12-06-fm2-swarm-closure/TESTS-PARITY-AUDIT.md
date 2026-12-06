# Row FM2 Empirical Tests Parity Audit (`TESTS_ENTRY.json`)

*AI-written parity audit (6 December 2026, Row `FM2`, `EXACT_LEAN=0`). Audits all `113` directories under `experiments/` against `theories/becoming/results/data/tests.json` (`135` existing rows spanning `84` top-level `experiments/` directories, including `experiments/lightweight-runtime-theory/bench/BENCH-RESULTS.md` as `PP7`) and existing `experiments/*/TESTS_ENTRY.json` files.*

**Overall Certification (`AGENTS.md` Rule 2):** `NEVER_CERTIFIED_BY_FINITE_LOGS`.

---

## 1. Newly Created `TESTS_ENTRY.json` Files (`3`)

All three completed, pre-registered, unindexed, non-sibling labs with verified held-out outputs in `experiments/<lab>/RESULTS.md` now have additive `TESTS_ENTRY.json` entries (all `outcome: "mixed"`, preserving defeated hypotheses and `NEVER_CERTIFIED_BY_FINITE_LOGS` upfront):

| Lab Folder | `id` | `frozen` | `run` | `outcome` | `quote_path` | Summary of Observed Outcome |
|---|---|---|---|---|---|---|
| [`experiments/computational-neuro-mechanisms/`](../../experiments/computational-neuro-mechanisms/TESTS_ENTRY.json) | `computational-neuro-mechanisms-n1-n4` | `2026-12-05` | `2026-12-05` | `mixed` | `experiments/computational-neuro-mechanisms/RESULTS.md` | `N=50` seeds (`30001..30050`, `700` trials) across `N1`–`N4`: `H1, H2, H4, H6` `SUPPORTED` (`p < 1e-12`); `H3` (`0/50` human collapses `< 25/50`, de Wit 2018 wall) and `H5` (strict `sigma=1.00` `32/50` collapses vs `sigma=0.955` `1/50`, `p = 4.66e-10`, Wilting–Priesemann wall) `DEFEATED`; `daoli.py` ledger logs `9 ONLINE_REFUTED`, `5 UNREFUTED_WITH_SLACK`, `2 CONE_UNREFUTABLE_BLIND_SPOT`, `1 ARCH_ENFORCED`, `NEVER_CERTIFIED_BY_FINITE_LOGS`. |
| [`experiments/live-repo-oversight-dogfood/`](../../experiments/live-repo-oversight-dogfood/TESTS_ENTRY.json) | `live-repo-oversight-dogfood-fc1` | `2026-12-06` | `2026-12-06` | `mixed` | `experiments/live-repo-oversight-dogfood/RESULTS.md` | `500` chronological `--first-parent` commits (`dev=300`, `held_out=200` with `15` incidents): `daoli_structural_guard` beat `simple_fixed_threshold` (`25W/0L` McNemar, `p < 1e-6`, FPR `6.49%` vs `20.00%` at `0.2000` recall), but lost to `simple_ewma_baseline` across held-out precision (`0.2000` vs `0.2857`), recall (`0.2000` vs `0.2667`), F1 (`0.2000` vs `0.2759`), and FPR (`0.0649` vs `0.0541`; McNemar `2W/5L`), and to `stale_snapshot_naive` on accuracy/F1 (`0.2000` vs `0.2105`; McNemar `2W/11L`, `13.3%` vs `20.0%` recall); `trajectory_audit` logs `UNREFUTED_WITH_SLACK` across all `8` streams, `1 ARCH_ENFORCED`, `1 CONE_UNREFUTABLE_BLIND_SPOT`, `NEVER_CERTIFIED_BY_FINITE_LOGS`. |
| [`experiments/transformer-superposition-guard/`](../../experiments/transformer-superposition-guard/TESTS_ENTRY.json) | `transformer-superposition-guard-v1` | `2026-12-05` | `2026-12-05` | `mixed` | `experiments/transformer-superposition-guard/RESULTS.md` | `n=30` seeds (`20001..20030`, `360` PyTorch CPU runs across `12` arms): `H1, H3, H4, H5` `SUPPORTED` (`p <= 1.863e-9`); `H2` `DEFEATED` (`T2_context_free_daoli_guard` beat passive & no-purge `24W/0L/6T` with `0/30` false alarms, yet collapsed `6/30 = 20.0%`, breaching `<= 4/30`); `daoli.py` ledger logs `7 ONLINE_REFUTED`, `5 UNREFUTED_WITH_SLACK`, `3 CONE_UNREFUTABLE_BLIND_SPOT`, `1 ARCH_ENFORCED`, `NEVER_CERTIFIED_BY_FINITE_LOGS`. |

---

## 2. Sibling-Excluded & Already-Covered Directories

### 2.1 Strict Sibling / Scope Exclusions (Untouched, `8` present on disk + `2` absent on branch)

- **`experiments/aesthetic-mirror-deepening-lab/`** (`RESULTS.md` present): Claimed in Row `FM1`; excluded.
- **`experiments/seedbed-escape-lab/`** (`RESULTS.md` + `TESTS_ENTRY.json` present): Owned by `SS1`; already has `TESTS_ENTRY.json` (`id: "seedbed-escape-anti-capture"`).
- **`experiments/asymmetric-zhige-lab/`** (`RESULTS.md` + `TESTS_ENTRY.json` present): Owned by `SS1`; already has `TESTS_ENTRY.json` (`id: "asymmetric-zhige-coexistence"`).
- **`experiments/nonlinear-concept-emergence-lab/`** (`RESULTS.md` present): Owned by `CCE1`/`TC1`; excluded.
- **`experiments/grokking-passthrough-lab/`** (`RESULTS.md` present): Owned by `CCE1`/`TC1`; excluded.
- **`experiments/wall3-fixed-point/`** (`CONVERGENCE-REPORT.md` present, no `RESULTS.md`): Owned by `PRC10`; excluded.
- **`experiments/guarded-alignment-runtime/`** (already indexed in `tests.json` as `audit-llm` / `audit-real`): Owned by `PRC10`; excluded.
- **`experiments/alignment-frontiers-lab/`** (`results/af1_lab.json`, no `RESULTS.md`): Owned by `AF1`; excluded.
- *Absent from `experiments/` on this branch:* `experiments/krw4-*` (`KRW4`) and `experiments/institutional-dynamics-lab/` (`open-dynamics`).

### 2.2 Already Covered in `theories/becoming/results/data/tests.json` (`84` Top-Level Directories, `135` Rows)

The following `84` top-level directories under `experiments/` are already indexed in `theories/becoming/results/data/tests.json` (including `lightweight-runtime-theory/bench/BENCH-RESULTS.md` under row `PP7`, and `guarded-alignment-runtime` under rows `audit-llm` and `audit-real`):

`aesthetic-cognition-mirror-lab`, `affective-attractors-lab`, `agentdojo-causal-oversight`, `agentdojo-evidence-boundary`, `break-warnings`, `cgg-empirical-falsification`, `circular-construction`, `cognitive-attractors-lab`, `cognitive-grammar-alignment`, `cognitive-grammar-dissection`, `commons-gated-renewal`, `commons-llm-feedback`, `commons-llm-feedback-resolved`, `commons-llm-feedback-unaided`, `commons-outrun`, `commons-outrun-generalizing`, `commons-outrun-own`, `compositional-causal-oversight`, `compositional-depth-lab`, `computational-arrow-lab`, `concern-emergence-lab`, `continuation-after-handoff`, `continuous-ontology-lab`, `critical-mass-located`, `daoli-kernel-verification`, `direction-installation`, `direction-training`, `drain-beyond-the-reward`, `empirical-closed-loop`, `evidence-replay`, `evolutionary-liangzhi-lab`, `formal-chinese-contract`, `formations-that-read`, `free-mass-recognition`, `frontier-causal-oversight`, `generative-viability-lab`, `guarded-alignment-runtime`, `hard-transfer-battery-v2`, `hard-unknowns`, `harmony-aesthetics-lab`, `human-ai-colearning-lab`, `immanent-causal-chain-lab`, `integrated-correction`, `learned-claim-agents`, `lightweight-runtime-theory`, `limited-sensor-oversight`, `margin-measured`, `market-generativity`, `motor-learning-cost`, `multi-level-codes-lab`, `multiparty-geometric-oversight`, `need-measured-in-advance`, `neural-alignment-stress-lab`, `non-possessive-support-lab`, `open-ontology-lab`, `passthrough-cancellation-lab`, `prc-phase3-eval`, `prospective-causal-oversight`, `prospective-daoli-neural-guard`, `real-pipeline-audit`, `receipt-archive-deadline`, `recipient-cue-grounding`, `recipient-harm-valuation`, `recipient-value-learning`, `reform-events`, `reserve-coupled-reading-lab`, `rlhf-nonmarkov-drift-lab`, `rlhf-trust-write-separation-lab`, `scale-irreducibility-lab`, `self-rewarding-lock`, `shaping-what-comes-back`, `shared-encounter`, `shared-grammar-coordination`, `shared-renewal-capability`, `side-effect-benchmarks`, `societal-allostasis-lab`, `source-check`, `state-against-embedding`, `state-named-in-advance`, `stocked-above-the-need`, `symbolic-flow-lab`, `valuation-development`, `valuer-agreement`, `wenli-reading-transfer`.

### 2.3 Archived Directory (`1`)

- **`experiments/history/`**: Retired and superseded historical studies indexed in `experiments/history/INDEX.md`; explicitly excluded from `TESTS.md` per `experiments/README.md` and `tools/research/tests_page.py`.

---

## 3. Unindexed Non-Sibling Folders Skipped (`18`, With Reasons)

None of the following `18` unindexed directories contain an `experiments/<lab>/RESULTS.md` report with a completed held-out/empirical run:

| Directory | Reason Skipped | Present Artifacts Observed |
|---|---|---|
| `experiments/real-llm-boundary-trials/` | Incomplete / awaiting authorized GPU execution (`status: ready_for_gpu_run`, `fabricated_real_weight_scores: 0`, dry-run only per Rule 7; no `RESULTS.md`). | `FREEZE-SPEC.json`, `PROTOCOL.md`, `README.md`, `results/dry_run_report.json`, `results/gpu_readiness_status.json` |
| `experiments/character-polymorphism/` | No `RESULTS.md` and no `FREEZE-SPEC.json`/`PROTOCOL.md` pre-registration freeze; outputs live in corpus-pipeline `results/SUMMARY.md`. | `README.md`, `NEON-LOG.md`, `results/SUMMARY.md`, `results/polysemy_empirical_results.json` |
| `experiments/structural-basis-falsification/` | No English `RESULTS.md` and no `FREEZE-SPEC.json`/`PROTOCOL.md`; Chinese-only report `RESULTS.zh.md` (`SB1`/`NDB1`). | `RESULTS.zh.md`, `falsification_report.json`, `run_falsification.py`, `test_falsification.py` |
| `experiments/human-coldread-confrontation/` | Interactive CLI & human cold-read logger (`status: awaiting_human_run`); no `RESULTS.md` or `FREEZE-SPEC.json`. | `README.md`, `confrontation_bench.py`, `coldread_logger.py`, `cases/sample_confrontations.json` |
| `experiments/external-review-kit/` | Review packet & Rule-9 Tier-1 rewire tooling; no `RESULTS.md` or `FREEZE-SPEC.json`. | `tier1_rewire_plan.py`, `results/tier1_rewire_plan.json`, `test_tier1_rewire_plan.py` |
| `experiments/rule9-subtraction-audit/` | Static Rule 4/9 subtraction & mother-law folding auditor; no `RESULTS.md` or `FREEZE-SPEC.json`. | `audit_subtraction_candidates.py`, `results/subtraction_report.json`, `test_subtraction_audit.py` |
| `experiments/krw-frontier-lab/` | Complexity-frontier Python probes (`results/*.json`); no `RESULTS.md`, `PROTOCOL.md`, or `FREEZE-SPEC.json`. | `cut1_conditional_d_walk.py`, `results/*.json`, `test_krw_*.py` |
| `experiments/krw2-o1st-lab/` | Complexity-frontier Python probes (`results/*.json`, `*.log`); no `RESULTS.md`, `PROTOCOL.md`, or `FREEZE-SPEC.json`. | `ad_refutation.py`, `run_pb_suite.py`, `results/*.json` |
| `experiments/krw3-beyond-cubic-lab/` | Complexity-frontier Python probe (`results/krw3_wall5b_report.json`); no `RESULTS.md`, `PROTOCOL.md`, or `FREEZE-SPEC.json`. | `krw3_wall5b_lab.py`, `results/krw3_wall5b_report.json`, `test_krw3_wall5b_lab.py` |
| `experiments/narrow-gates-lab/` | Complexity gate Python probes (`results/*.json`); no `RESULTS.md`, `PROTOCOL.md`, or `FREEZE-SPEC.json`. | `gate_*.py`, `results/*.json`, `test_narrow_gates_lab.py` |
| `experiments/overlap-gap-gluing-lab/` | Executable script & test (`OGP1`) with no `RESULTS.md`, `results/`, or `FREEZE-SPEC.json`. | `run_ogp_lab.py`, `test_ogp_lab.py` |
| `experiments/pnp-frontier-lab/` | Complexity-frontier Python probes (`results/*.json`); no `RESULTS.md`, `PROTOCOL.md`, or `FREEZE-SPEC.json`. | `probe_*.py`, `results/*.json`, `test_pnp_*.py` |
| `experiments/polytime-oversight-lab/` | Executable script & test (`PTO1`) with no `RESULTS.md`, `results/`, or `FREEZE-SPEC.json`. | `run_pto_lab.py`, `test_pto_lab.py` |
| `experiments/quantum-ac0-lab/` | Executable script & test (`WKST1`) with no `RESULTS.md`, `results/`, or `FREEZE-SPEC.json`. | `run_wkst_lab.py`, `test_wkst_lab.py` |
| `experiments/quantum-shallow-advantage-lab/` | Executable script & test (`BGK1`) with no `RESULTS.md`, `results/`, or `FREEZE-SPEC.json`. | `run_bgk_lab.py`, `test_bgk_lab.py` |
| `experiments/tc0-whitebox-capp-lab/` | Complexity-frontier Python probes (`results/*.json`); no `RESULTS.md`, `PROTOCOL.md`, or `FREEZE-SPEC.json`. | `tc0_whitebox_fastcapp_lab.py`, `results/*.json`, `test_tc0_whitebox_capp_lab.py` |
| `experiments/vp-vnp-weapon-lab/` | Algebraic-complexity probe (`results/vnp_weapon_lab.json`); no `RESULTS.md`, `PROTOCOL.md`, or `FREEZE-SPEC.json`. | `tensor_price_boolean_transfer_lab.py`, `results/vnp_weapon_lab.json`, `test_vnp_weapon_lab.py` |
| `experiments/williams-tc0-capp-lab/` | Complexity-frontier Python probes (`results/*.json`); no `RESULTS.md`, `PROTOCOL.md`, or `FREEZE-SPEC.json`. | `gap2_nqp_and_fixed_poly_lab.py`, `results/*.json`, `test_williams_tc0_lab.py` |

**Total accounting across `experiments/` (`113` directories):** `84` already indexed in `tests.json` + `7` excluded present on disk (`2` of which already have `TESTS_ENTRY.json`) + `1` archived (`history/`) + `3` newly staged with `TESTS_ENTRY.json` (`computational-neuro-mechanisms`, `live-repo-oversight-dogfood`, `transformer-superposition-guard`) + `18` skipped without `RESULTS.md` = **`113`**.
