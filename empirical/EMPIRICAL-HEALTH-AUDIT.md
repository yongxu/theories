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
