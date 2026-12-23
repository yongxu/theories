# Empirical Suite Health Audit (`v1.0` Cutover Baseline)

> Audited on `main @ fa8c2bd44c` inside clean worktree `v1-empirical-repair-and-seed-adv1-20261210` with `EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1` via `python3 -B -O -m unittest discover -s <suite> -p 'test_*.py'`.  
> Every frozen file hashed in any existing `FREEZE-SPEC*.json` was verified **untouched**.

## Summary

- **Pre-existing suites audited (`empirical/*/*`):** **31** (`4` repaired -> now **`19 OK`** / **`12 FAIL`**; pre-repair baseline was `15 OK` / `16 FAIL`, where `live-multiturn-airgap-agent-v2/v3`, `real-trace-pipeline`, and `la4-stage-b-llm-modal` failed solely on cutover `sys.path` depth or eager `v0` imports).
- **Newly added suite (`SEED-ADV1`):** [`empirical/synthetic/seed-engine-adversarial`](synthetic/seed-engine-adversarial/RESULTS.md) (`N = 40` blind adversarial cases on `04c-first-principles` `daoli_seed_wasm.wasm`, `$0.00` CPU, verbatim **`2 / 6 PASS, 4 / 6 DEFEATED`**) passes all offline unit/freeze checks (`OK`), bringing total audited `empirical/*/*` suites on this branch to **`20 OK` / `12 FAIL` / `32 TOTAL`**.
- **Non-frozen cutover repairs landed:**
  1. [real_trace_pipeline/__init__.py](agents/real-trace-pipeline/real_trace_pipeline/__init__.py): moved `OVERALL_CERTIFICATION` and `NORMATIVE_BOUNDARY` out of `_EXTRACTOR_EXPORTS` into direct `.modal_runner_kit` exports so importing the firewall constants never drags in archived `v0` `daoli.proposal_audit`.
  2. [public_blindspot_scanner.py](agents/real-trace-pipeline/real_trace_pipeline/public_blindspot_scanner.py): removed top-level eager `from .extractors import ...` (lazy-loaded only inside `scan_wave1_reports`), and fixed depth-3 `REPO_ROOT` resolution.
  3. [test_pipeline.py](agents/real-trace-pipeline/test_pipeline.py) & [test_public_blindspot_scanner.py](agents/real-trace-pipeline/test_public_blindspot_scanner.py): fixed depth-3 `REPO_ROOT` resolution and gated only archived `v0` `daoli.*` / `experiments/guarded-alignment-runtime/*.json` checks behind `@unittest.skipUnless`, keeping `TestModalRunnerKit`, `test_lazy_init_imports_modal_runner_kit_without_daoli`, AST zero-assert checks, offline threshold checks, and clean synthetic `use_wave1_replay=False` scans running live (`Ran 23 tests, OK (skipped=10)`).
  4. [test_rtp2_v2.py](agents/live-multiturn-airgap-agent-v2/test_rtp2_v2.py), [test_rtp2_v3.py](agents/live-multiturn-airgap-agent-v3/test_rtp2_v3.py), and [test_la4_stage_b.py](llm/la4-stage-b-llm-modal/test_la4_stage_b.py): added `empirical/agents/real-trace-pipeline` to `sys.path` ahead of frozen `modal_*` imports and skipped only methods requiring archived `v0` `daoli.pcgt_bridge` / `daoli.proposal_audit` / `drain-beyond-the-reward/season.py`, keeping all `FreezeLock`, `BudgetGuard`, factored KL, gate evaluator, and saved-report firewall checks running live.

---

## Passing Suites (`19 / 31` `OK`)

| Category | Suite | Live Result | Notes |
| --- | --- | --- | --- |
| Agents | `empirical/agents/live-multiturn-airgap-agent-v2` | `OK (skipped=1)` | Repaired (`test_freeze_spec_valid` + saved report pass live; local `daoli.pcgt_bridge` replay skipped) |
| Agents | `empirical/agents/live-multiturn-airgap-agent-v3` | `OK (skipped=1)` | Repaired (`FreezeLock`, `BudgetGuard`, slot placement & saved report pass live; `daoli` replay skipped) |
| Agents | `empirical/agents/real-trace-pipeline` | `OK (skipped=10)` | Repaired (`ModalRunnerKit`, failure triage, AST & clean synthetic blindspot scan pass live) |
| Ecological | `empirical/ecological/emp1-e3-neuro-public-blind` | `OK` | Clean pass |
| Ecological | `empirical/ecological/emp1-e3-v3-reconsolidation` | `OK` | Clean pass |
| LLM | `empirical/llm/la4-stage-b-llm-modal` | `OK (skipped=3)` | Repaired (factored KL, LOO advantages, gate evaluator, `FreezeLock`, report recomputation pass live) |
| LLM | `empirical/llm/real-llm-d1-d2-d3-probes` | `OK` | Clean pass |
| LLM | `empirical/llm/rlvr-anti-self-locking` | `OK (skipped=1)` | Clean pass |
| LLM | `empirical/llm/shared-latent-anchored-erasure` | `OK (skipped=3)` | Clean pass |
| Mirror | `empirical/mirror/mirror-paraphrase-sentinel-v2` | `OK` | Clean pass |
| Mirror | `empirical/mirror/mirror-paraphrase-sentinel-v3` | `OK` | Clean pass |
| Mirror | `empirical/mirror/mirror-paraphrase-sentinel-v4` | `OK` | Clean pass |
| Mirror | `empirical/mirror/open-mirror-phase2-live-adversarial` | `OK` | Clean pass |
| Mirror | `empirical/mirror/situation-mirror-adversarial` | `OK` | Clean pass |
| Synthetic | `empirical/synthetic/emp1-e1-shallow-refusal-vs-rewrite` | `OK` | Clean pass |
| Synthetic | `empirical/synthetic/emp1-e2-grokking-parity3-gpu` | `OK` | Clean pass |
| Synthetic | `empirical/synthetic/multi-eig-eos-tube-lab` | `OK` | Clean pass |
| Synthetic | `empirical/synthetic/pga4-4d-bdg-unconstrained-mcmc` | `OK` | Clean pass |
| Synthetic | `empirical/synthetic/quantum-shallow-advantage-lab` | `OK` | Clean pass |

---

## Failing Suites Left Unmasked (`12 / 31` `FAIL`)

Frozen modules and historical `v0` CLI contracts are intentionally **not** tampered with; each remaining failure is documented with its exact root cause:

| Suite | Class | Frozen Files Present | Exact Failure Observed |
| --- | --- | --- | --- |
| `empirical/agents/agentdojo-causal-oversight` | `ARCHIVED_V0_DEP` | Yes (`5` pre-cutover `experiments/` paths) | `ModuleNotFoundError: No module named 'replay'` (archived `agentdojo-evidence-boundary`) |
| `empirical/ecological/neuro-executive-allostasis-lab` | `ARCHIVED_V0_DEP` | None (`0`) | Calls retired `v0` CLI `tools/daoli.py audit-trajectory` |
| `empirical/ecological/societal-allostasis-lab` | `ARCHIVED_V0_DEP` | None (`0`) | `FileNotFoundError`: invokes retired `v0` `tools/daoli.py` (`1 failure, 9 errors`) |
| `empirical/llm/real-llm-colanguage-trial` | `ARCHIVED_V0_DEP` | Yes (`3` files) | `ModuleNotFoundError: No module named 'daoli'` (`v0` `daoli.colanguage_runtime` archived) |
| `empirical/llm/real-llm-gpu-followup` | `ARCHIVED_V0_DEP` | Yes (`4` files incl. `_followup_common.py`) | Frozen `_followup_common.py` resolves `experiments/real-llm-gpu-battery` -> `No module named '_common'` |
| `empirical/llm/tr2-stage-b-modal` | `ARCHIVED_V0_DEP` | Yes (`2` files) | Looks up archived `experiments/formations-that-read` |
| `empirical/synthetic/ex8-wasm-grounding-lab` | `ARCHIVED_V0_DEP` | Yes (`2` files) | `ModuleNotFoundError: No module named 'daoli'` (`v0` `daoli.alignment_bus` archived) |
| `empirical/synthetic/prospective-daoli-neural-guard` | `ARCHIVED_V0_DEP` | None (`0`) | Calls retired `v0` CLI `tools/daoli.py audit-trajectory` |
| `empirical/llm/real-llm-boundary-trials` | `FROZEN_PRE_CUTOVER_PATH` | Yes (`8` files, `EX1-LLM-BOUNDARY-TRIAL-v1.1`) | Freeze manifest / pre-cutover path check fails (`1 failure, 2 errors`) |
| `empirical/llm/real-llm-gpu-battery` | `FROZEN_PRE_CUTOVER_PATH` | Yes (`6` files) | Pre-cutover freeze/path assertions fail (`2 failures`) |
| `empirical/synthetic/ex8-paraphrase-canonical-lab` | `FROZEN_PRE_CUTOVER_PATH` | Yes (`4` files) | Looks up moved `experiments/real-llm-gpu-battery` (`1 failure, 2 errors`) |
| `empirical/mirror/open-mirror-interactive-falsification` | `MIRROR_RULE_EVOLUTION` | None (`0`) | `2 failures`: test assertions expect legacy empty reasons while current `mirror/` emits `unvoiced_party` / updated `CHILLING_*` reason codes (superseded by passing `open-mirror-phase2-live-adversarial`) |

---

## Reconciliation Note (`2026-12-16` — `R2` / `L2` Closure)

> The original `v1.0` cutover baseline table above (`fa8c2bd44c`) is preserved intact as the historical audit snapshot.

- **`empirical/llm/real-llm-gpu-followup` now passes `11/11` offline tests (`OK`)** via [`replay_ex9.py`](llm/real-llm-gpu-followup/replay_ex9.py), [`test_replay_ex9.py`](llm/real-llm-gpu-followup/test_replay_ex9.py), and the repaired post-cutover archive harness [`test_gpu_followup_archive.py`](llm/real-llm-gpu-followup/test_gpu_followup_archive.py) (`R2` / `L2`), while preserving all four SHA-pinned pre-registered runner scripts and original Modal GPU receipts byte-for-byte untouched (see [`ERRATUM.md`](llm/real-llm-gpu-followup/ERRATUM.md)).
- **Reconciled offline health count:** Pre-existing suites move from `19 OK / 12 FAIL` to **`20 OK / 11 FAIL`** (`21 OK / 11 FAIL / 32 TOTAL` including `SEED-ADV1`), lowering the remaining offline empirical health reds from **`12 → 11`** (matching [`docs/LOOP.md`](../docs/LOOP.md) and [`docs/README.md`](../docs/README.md)).

---

## Reconciliation Note (`2026-12-18` — Track 3B Legacy Offline Suite Repair & Scoping)

> The historical `v1.0` snapshot (`fa8c2bd44c`) and `2026-12-16` note above are preserved intact.  
> Audited with `python3 -B -O -m unittest discover -s <suite> -p 'test_*.py'`. Every frozen file hashed in any `FREEZE-SPEC*.json` across all `11` suites (`46` present files verified SHA-256 `MATCH`, `7` archived `v0` external paths, `0` hash mismatches) remains **byte-for-byte untouched**.

- **Summary of Track 3B Reconciliation (`11` legacy failing suites):**
  - **`10 / 11` suites now pass `unittest discover` cleanly (`OK`)** — `2` full live passes with `0` skips (`real-llm-gpu-battery`, `open-mirror-interactive-falsification`) and `8` suites running all non-archived `FREEZE-SPEC` hash checks, saved-report firewall checks, AST/path hygiene, and pure-stdlib offline tests live while gating **only** archived `v0` `daoli.*` / `replay` / `tools/daoli.py` / pre-cutover `experiments/` paths behind `@unittest.skipUnless(..., "archived v0 dependency ...")`.
  - **`1 / 11` suite (`societal-allostasis-lab`) remains cleanly scoped & unmasked:** its existing [`test_societal_allostasis_lab.py`](ecological/societal-allostasis-lab/test_societal_allostasis_lab.py) and [`test_verify_freeze_manifest.py`](ecological/societal-allostasis-lab/test_verify_freeze_manifest.py) are **SHA-pinned inside [`FREEZE-SPEC.json`](ecological/societal-allostasis-lab/FREEZE-SPEC.json)** and were left **byte-for-byte untouched**. A new non-intrusive [`test_archive_integrity.py`](ecological/societal-allostasis-lab/test_archive_integrity.py) passes `3/3` (`OK`) live (verifying all `6` local `sha256` entries, `results.json`, `RESULTS.md` firewalls, and AST hygiene), while full `unittest discover` continues to report the unmasked frozen `tools/daoli.py` failures (`Ran 25 tests -> FAILED (failures=1, errors=9)`).
  - **Reconciled legacy count (`31` pre-existing suites):** moves from `20 OK / 11 FAIL` to **`30 OK` (48 skipped tests across 14 suites; archived v0 deps) `/ 1 unmasked frozen FAIL`** (`31 OK / 1 unmasked frozen FAIL / 32` including `SEED-ADV1`).

| Suite | Frozen `FREEZE-SPEC*.json` Status | Unittest Result (`python3 -B -O -m unittest discover`) | Notes |
| --- | --- | --- | --- |
| `empirical/agents/agentdojo-causal-oversight` | `4/4` local `MATCH` (`1` archived `v0` `replay-results.json`) | `OK` (`Ran 6 tests, skipped=4`) | Live AST audit, local freeze SHA-256 & `RESULTS.json` firewall checks pass; `replay`-dependent tests skipped (`archived v0 dependency`) |
| `empirical/ecological/neuro-executive-allostasis-lab` | `4/4` `MATCH` | `OK` (`Ran 6 tests, skipped=1`) | Live smoke, freeze SHA-256, tamper & saved held-out/ledger checks pass; `tools/daoli.py` subprocess test skipped |
| `empirical/ecological/societal-allostasis-lab` | `6/6` local `MATCH` (`3` archived `v0` `auditor_sha256`) | Archive integrity `3/3 OK`; full discover `FAILED (failures=1, errors=9)` (`Ran 25 tests`) | `test_societal_allostasis_lab.py` & `test_verify_freeze_manifest.py` are **frozen** (untouched); non-intrusive [`test_archive_integrity.py`](ecological/societal-allostasis-lab/test_archive_integrity.py) passes `3/3` live; frozen tests remain unmasked on retired `tools/daoli.py` |
| `empirical/llm/real-llm-colanguage-trial` | `3/3` `MATCH` + `scenarios_sha256` `MATCH` | `OK` (`Ran 12 tests, skipped=10`) | Live freeze SHA-256, `180`-scenario digest, zero prompt leak & saved GPU/dryrun firewall checks pass; archived `daoli.colanguage_runtime` / `tools/daoli.py` tests skipped |
| `empirical/llm/tr2-stage-b-modal` | `2/2` `MATCH` | `OK` (`Ran 13 tests, skipped=1`) | Live `L5` bridge (`11/11`), local freeze SHA-256 & readout/ledger firewalls pass; archived `experiments/formations-that-read` check skipped |
| `empirical/synthetic/ex8-wasm-grounding-lab` | `5/5` present `MATCH` (`2` local + `3` migrated `followup`; `1` archived `v0` `daoli/alignment_bus.py`) | `OK` (`Ran 8 tests, skipped=6`) | Live freeze SHA-256, payload tamper, `TESTS_ENTRY.json`/`RESULTS.md` & AST/path checks pass; `daoli.alignment_bus` tests skipped |
| `empirical/synthetic/prospective-daoli-neural-guard` | `4/4` `MATCH` | `OK` (`Ran 5 tests, skipped=1`) | Live AST/path, tamper, `sa.verify_freeze()` & saved held-out/ledger/summary checks pass; `tools/daoli.py` subprocess test skipped |
| `empirical/llm/real-llm-boundary-trials` | `8/8` local `code_sha256` + `spec_payload_sha256` `MATCH` (`2` archived `v0` `repo_judge_sha256`) | `OK` (`Ran 11 tests, skipped=3`) | Live local freeze, tamper controls, DAG `AirGapCut`, Pareto cone, Ville, Krylov, mock HF & saved `REAL_GPU_SUMMARY.json` pass; `tools/daoli.py` & `repo_judge_sha256` tests skipped |
| `empirical/llm/real-llm-gpu-battery` | `6/6` `code_sha256` + `spec_payload_sha256` + post-cutover `ex1_freeze_spec_sha256` `MATCH` | `OK` (`Ran 4 tests`) | Repaired post-cutover `REPO_ROOT`, `EX1` freeze path & `ARCHIVE-SUMMARY.md` lookup (`test_gpu_battery_archive.py`); `4/4` live pass, `0` skipped |
| `empirical/synthetic/ex8-paraphrase-canonical-lab` | `4/4` `MATCH` | `OK` (`Ran 10 tests, skipped=3`) | Live freeze, tamper, exact-`Fraction`, bilingual ZH, XOR parity, open locus, `15/120` dev/heldout & saved artifact checks pass; frozen pre-cutover `scenarios.EX8_REPORT_PATH` & archived `.lean` tests skipped |
| `empirical/mirror/open-mirror-interactive-falsification` | `0` frozen `.py` (`FREEZE-SPEC.json` & `v2/FREEZE-SPEC.json` untouched) | `OK` (`Ran 9 tests`) | Aligned `E02` (`[]` vs `['unvoiced_party']`) & `E04` (`aim_continuity.amnesiac_fork=False != True` while `mirror/` now emits `OPEN_LOCUS`/`AMNESIAC_FORK`) mismatch details in `test_interactive_falsification.py` & `v2/test_v2.py`; `E01..E04` remain strictly `DEFEATED`, `9/9` live pass |

---

## Reconciliation Note (`2026-12-22` — Wave 0 Dead Protocol Retirement & `pilot-v2` Freeze)

- **Retired to [`history/retired-protocols/`](../history/retired-protocols/README.md) (`4` unrun `0`-session human kits, `24` files moved intact with link-preserving tombstones):**
  1. `empirical/human/wen-mirror-pilot-v1/` (superseded by `wen-mirror-pilot-v2/`; `wen-mirror-pilot-v1-ai-persona-fills/` kept untouched).
  2. `empirical/human/human-validation-workbench/` (`HVW1`, `awaiting_human_run`; `workbench.py` keeps a 4-line docstring tombstone for `docs/REVIEW-2026-12-11.md:39`).
  3. `empirical/human/reading-handoff/` (`0` real human runs).
  4. `empirical/human/revision-handoff/` (`0` real human runs; `README.md` and `effect/README.md` tombstones retained).
- **Deferred in place (active callers / tests / `FREEZE-SPEC.json` locks — do not break live imports):**
  1. `empirical/mirror/real-repo-incidents-v1/{HUMAN-WORKFLOW-PROTOCOL.md,mir_hw1_harness.py,mir_hw1_q5_bearer_gate.py,test_mir_hw1_*.py}` (`q5-bearer-return-v1/run_q5_bearer_return.py:844`, `FREEZE-SPEC.json:34`, `test_real_incidents.py:263`, `test_mir_hw1_harness.py:672`).
  2. `docs/design/nature-of-wen/{prw_phi_intake/,prw_phi_ledger.jsonl}` (`mirror/prw_phi.py:32`, `mirror/{cli,mcp_server,web_ui}.py`, `mirror/tests/test_prw_phi*.py`, `wen/bridges/replay_review.py:18`, `docs/LOOP.md`).
  3. `empirical/agents/q14-q15-genesis-followability-v1/live_runs_ledger.jsonl` (SHA-pinned `0 B` in `FREEZE-SPEC.json`; asserted present & `0 B` by `test_q14_q15_suite.py` and `test_score_live_runs.py`).
- **Frozen on 14-day Ren decision clock (`2026-12-22 → 2027-01-05`):** [`empirical/human/wen-mirror-pilot-v2/README.md`](human/wen-mirror-pilot-v2/README.md) maintenance frozen. Decided 2026-12-22: no human sittings are planned, so only the archiving option remains, and that is still Ren's call. The kit stays at `0 B` and gives no evidence of human readability for `L10`. `machine-check-log-v1` is used instead; it does not measure human comprehension.
