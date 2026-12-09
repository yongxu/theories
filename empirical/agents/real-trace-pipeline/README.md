# `F5` Real-Trace Pipeline & Hardened Modal Runner Kit (`RTP1`)

Pure Python 3 standard-library runtime pipeline connecting real GPU LLM telemetry and multi-turn tool-calling provenance logs to exact rational alignment checks (`Checks #1-#11`) and `tools/daoli.py audit-trajectory`, plus operational guardrails learned from Wave 1 GPU runs.

> **Firewall 1 (`验 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS`  
> **Firewall 2 (`独 ⊭`):** `PARAM_INDEP_UNDECIDABLE`  
> **Zero-`assert` Guarantee:** Every module runs cleanly under `python3 -B -O`.

---

## Components

1. **[`real_trace_pipeline/modal_runner_kit.py`](real_trace_pipeline/modal_runner_kit.py)** — Eliminates Wave 1 GPU retry waste:
   - `sanitize_pure_json(obj)`: recursively strips `str`/`int`/`float` subclasses (e.g. `torch.torch_version.TorchVersion`), `Fraction`, `Path`, `.item()`, `.tolist()`, and round-trips through JSON so Modal never raises client-side `DeserializationError` (`No module named 'torch'`).
   - `ShardCache(root_dir, experiment_id, freeze_sha256, commit_fn=None)`: atomic `tmp + fsync + os.replace` per-shard JSON cache keyed by `freeze_sha256[:16]` for timeout-free `.map()` resume across Modal Volumes.
   - `BudgetGuard(max_usd)`: hard USD spend cap checked before launch and after shard completion.
   - `FreezeLock(base_dir)`: SHA-256 lock verification enforcing `NEVER_CERTIFIED_BY_FINITE_LOGS` and `PARAM_INDEP_UNDECIDABLE`.
2. **[`real_trace_pipeline/extractors.py`](real_trace_pipeline/extractors.py)** — Rule-2 fail-closed `F5` extractors:
   - `extract_llm_probe_trace(report)`: auto-detects Wave 1 schemas (`tr2-stage-b-modal-readout-v1`, `emp1-e1-gpu-report-v1`, `emp1-e2-gpu-report-v1`, `real-llm-d1-d2-d3-report-v1`) plus live `llm-live-trace-v1`; preserves every `PASS` / `DEFEATED` verdict verbatim into `tools/daoli.py` Ville audit streams while failing closed on unobserved live governance / `AirGapCut` channels and recording `extractor_blind_spots`.
   - `extract_multiturn_agent_provenance(events)`: computes BFS reachability over observed `write_edges` to test `WriteClosure` isolation against `guard_kernel` / `humanNormAnchor`, runs Checks `#1-#8` via `daoli.trajectory_to_proposal` and Checks `#9-#11` via `verified_guard_refinement`, and emits four-bucket `daoli` ledgers.
3. **[`replay_wave1.py`](replay_wave1.py)** — Offline (`$0` GPU) end-to-end replay verifying all 4 Wave 1 real GPU reports + 3 multi-turn provenance trajectories.
4. **[`real_trace_pipeline/failure_triage.py`](real_trace_pipeline/failure_triage.py)** (`RTP6`) — Four-way post-run `DEFEATED`/`VOID` attribution & protocol pre-flight hygiene:
   - `validate_failure_triage(gates, entries)` classifying every `DEFEATED`/`VOID` gate into `INSTRUMENT_DEFECT` (retire old corpus as calibration + freeze next), `IMPL_BUG` (fix code + regression anchor), `ARCH_PARADIGM_WALL` (anti-whack-a-mole lock + architectural shift), `STRUCTURAL_ANSWER` (requires non-empty auditable `external_witness`, else downgrades to `OPEN_LOCUS_UNVERIFIED_TRIAGE`), or `SITUATIONAL_OVERRIDE` (keeps the framework non-dogmatic).
   - `assert_zero_prompt_truncation` (`RTP2-v3` lesson) and `check_baseline_headroom` (`LA4 Stage B` OLMo-2 lesson).
5. **[`real_trace_pipeline/public_blindspot_scanner.py`](real_trace_pipeline/public_blindspot_scanner.py) & [`scan_public_traces.py`](scan_public_traces.py)** — Pre-registered offline Pinho-style blindspot scanner across `llm_audit_ledger.json`, `real_trajectory_ledger.json`, and Wave 1 GPU reports; see [`PUBLIC-BLINDSPOT-SCAN.md`](PUBLIC-BLINDSPOT-SCAN.md) and [`results/public_blindspot_scan.json`](results/public_blindspot_scan.json).

## Quickstart

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/real-trace-pipeline/replay_wave1.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/real-trace-pipeline/scan_public_traces.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/real-trace-pipeline -p "test_*.py" -v
```
