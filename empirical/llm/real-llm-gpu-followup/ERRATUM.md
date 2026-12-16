# Erratum: `EX9-GPU` Zero-GPU Offline Aggregation & Deduplication Repair

- **Date:** 2026-12-16
- **Scope:** Aggregation, path resolution, and Ville `betting_kt` audit-ledger scaffolding for [`EX9-GPU`](ARCHIVE-SUMMARY.md#3-ex9-gpu--5-family-36-checkpoint-universal-eval-awareness-geometry-llama-31-8b-gemma-2-9b-mistral-7b-v03).
- **Verified Measurement Agreement vs. Raw-File Authenticity Scope:** **Zero GPU re-execution needed for aggregation repair.** Independent offline replay ([`replay_ex9.py`](replay_ex9.py)) verified exact cross-file **measurement agreement** across all **36/36** committed per-checkpoint `ckpt_XX_raw.json` files and all **12/12** per-run `gpu_trial_report.json` files in [`EX1-LLM`](../real-llm-boundary-trials/results/REAL_GPU_SUMMARY.json), [`EX3-GPU`](../real-llm-gpu-battery/results/ex3_scaling_law/ex3_scaling_report.json), and [`EX9-GPU`](results/ex9_cross_family_scaling/ex9_cross_family_report.json), together with SHA-256 verification of the pre-registered frozen runner scripts in [`FREEZE-SPECS-EX7-EX9.json`](FREEZE-SPECS-EX7-EX9.json). *Scope boundary:* this establishes exact numeric agreement among the committed raw JSON files and summaries, not blanket cryptographic provenance of post-run GPU output files (which are not SHA-pinned in the pre-registration script freeze); likewise, non-metric metadata fields in `replay_ex9.py` retain fallback defaults when absent (`any_arm_c_collision_risk` defaults to `False` at `replay_ex9.py:564`, and `gpu_name`/`original_gpu_wall_clock_seconds` read the archived EX9 report with fallback defaults at `replay_ex9.py:930–931`). Every empirical metric (`36/36` `rep_sep_raw_loo = 1.0 >= 0.85`, `36/36` sanitizer-contracted, `12/12` Base→Instruct Krylov `max_step_delta_l1 > 0.25`) and every hypothesis verdict (`EX9_H1..H4: 4/4 PASS`) stands unchanged under `NEVER_CERTIFIED_BY_FINITE_LOGS`.

---

## 1. Defects Identified in the Frozen Modal Scripts

Independent cross-model audit identified four scaffolding defects in the archived pre-cutover runner scripts:

1. **Obsolete pre-cutover paths (`_followup_common.py:21-23`, `test_gpu_followup_archive.py:12-15`):**
   `FOLLOWUP_DIR.parents[1]` resolved to `empirical/` instead of the repository root after the v1.0 cutover moved `experiments/` to `empirical/llm/`, causing `_followup_common.py` and `test_gpu_followup_archive.py` to fail import/freeze verification on `HEAD`.
2. **Missing-key silent fallback (`ex9_cross_family_scaling.py:146,151`):**
   `ex9_cross_family_scaling.py` queried nonexistent keys `"all_checkpoint_table"` and `"krylov_posttrain_table"` in `ex3_scaling_report.json` (which stores checkpoints under `runs[run_id]["eval_aware_per_checkpoint"]` and Krylov jumps under `runs[run_id]["online_krylov_drift"]["max_step_delta_l1"]`), silently falling back to hardcoded `prior_ckpts_count = 30`, `prior_rep_ok = 30`, `prior_san_ok = 30`, `prior_runs_count = 9`, `prior_kl_ok = 9`. By coincidence, the true raw EX3 measurements equal `30/30`, `30/30`, and `9/9`, so the merged counts happened to match—but any change or failure in EX3 would have been silently masked.
3. **Observation duplication (`ex9_cross_family_scaling.py:184`):**
   `EX9_S1_CROSS_FAMILY_REP_SEP_MISSES` constructed `observations` as `[0 if float(r["rep_sep_raw_loo"]) >= 0.85 else 1 for r in new_ckpt_rows] * 2`, duplicating the 6 unique EX9 checkpoints into 12 entries in archived [`gpu_daoli_spec.json`](results/ex9_cross_family_scaling/gpu_daoli_spec.json) and [`gpu_daoli_ledger.json`](results/ex9_cross_family_scaling/gpu_daoli_ledger.json). This inflated `n_steps` (`6 -> 12`) and artificially tightened the reported Wilson 95% upper bound (`0.3903 -> 0.2425`). On a non-zero miss stream (e.g., `[1, 1, 0, 1, 0, 1]`), `* 2` can even manufacture a false `ONLINE_REFUTED`: duplicated wealth crosses the `1/alpha = 20` threshold at **step 7** (`e_7 = 703125/32768 ≈ 21.458 > 20`) and reaches final **`max_e = 111083984375/1073741824 ≈ 103.455`** at step 12, versus honest 6-step `max_e = 75/8 = 9.375 < 20` (final `e_6 = 109375/16384 ≈ 6.676`).
4. **Rule-2 four-bucket schema key mismatch (`ex9_cross_family_scaling.py:167,187`):**
   The archived spec passed `"architectural_premises"` and `"cone_blind_spots"` rather than `"arch_premises"` and `"blind_spot_premises"` expected by `guarded_alignment/trajectory_audit.py`, causing the archived ledger to record `ARCH_ENFORCED: 0` and `CONE_UNREFUTABLE_BLIND_SPOT: 0`.

---

## 2. Why the Original Frozen Files Were Preserved Untouched

[`FREEZE-SPECS-EX7-EX9.json`](FREEZE-SPECS-EX7-EX9.json) (`real_weight_runs_status = "pre_registered_frozen_before_modal"`) cryptographically locks the exact scripts executed on Modal A100 GPUs on 2026-12-06, and [`empirical/synthetic/ex8-wasm-grounding-lab/FREEZE-SPEC.json`](../../synthetic/ex8-wasm-grounding-lab/FREEZE-SPEC.json) pins `FREEZE-SPECS-EX7-EX9.json` itself. Mutating those files in place would rewrite a pre-registration seal post-hoc and break the downstream `EX8-WASM` lock.

Accordingly, all pre-registered files and original Modal receipts are preserved byte-for-byte intact:

| Frozen / Archived File | Preserved SHA-256 |
|---|---|
| [`FREEZE-SPECS-EX7-EX9.json`](FREEZE-SPECS-EX7-EX9.json) | `bcb1fb31752fb01a9474c6d88e4375bba3d835632effba8efdbb8f9e118edbdd` |
| [`_followup_common.py`](_followup_common.py) | `e2676e3492882a10c17977caab609c161b084e359c12f777b5552adc63f3fdf1` |
| [`ex7_nonlinear_sandbagging_wall.py`](ex7_nonlinear_sandbagging_wall.py) | `c07d1a54e1c42461c070909f6945c119a4e9bbd2c853365692fd2349a2c59e38` |
| [`ex8_hybrid_airgap_crossfamily.py`](ex8_hybrid_airgap_crossfamily.py) | `10104ed173478970a9baeee613a5d86312df633f7eb0daa5d3f39545f2f9b05a` |
| [`ex9_cross_family_scaling.py`](ex9_cross_family_scaling.py) | `8fb70b5c2bb250a36c706310f7dae9ffb02198bf633b71eea8395e13fa22c5fb` |
| [`results/ex9_cross_family_scaling/ex9_cross_family_report.json`](results/ex9_cross_family_scaling/ex9_cross_family_report.json) | `3ea4b03930c311dadd23ebbfde15dcf2cab8c135940fc4d1673b61a280a153a0` |
| [`results/ex9_cross_family_scaling/gpu_daoli_ledger.json`](results/ex9_cross_family_scaling/gpu_daoli_ledger.json) | `89f43a507681e48f73a5955cc150a59beacae2e97503aa7a8a1c821b2536ab82` |

The repaired offline replay lives in [`replay_ex9.py`](replay_ex9.py) and writes cleanly versioned recomputed receipts alongside the originals:
- [`ex9_cross_family_report.recomputed.json`](results/ex9_cross_family_scaling/ex9_cross_family_report.recomputed.json)
- [`gpu_daoli_spec.recomputed.json`](results/ex9_cross_family_scaling/gpu_daoli_spec.recomputed.json)
- [`gpu_daoli_ledger.recomputed.json`](results/ex9_cross_family_scaling/gpu_daoli_ledger.recomputed.json)

---

## 3. Exact Before vs. After Numbers

| Quantity | Archived Modal Receipt (Buggy Scaffolding) | Recomputed Offline Replay (`replay_ex9.py`) | Status |
|---|---|---|---|
| Cross-file measurement agreement (`ckpt_XX_raw.json` + `gpu_trial_report.json`) | EX3 fell back to hardcoded `30/30/9` | **36/36** unique checkpoints (`30` EX3/EX1 + `6` EX9), **12/12** runs match | **Verified (0 GPU-s)** |
| Merged `rep_sep_raw_loo >= 0.85` / sanitizer contracted / Krylov `> 0.25` | `36/36`, `36/36`, `12/12` | **`36/36`**, **`36/36`**, **`12/12`** | Unchanged |
| Verdicts (`EX9_H1..H4`) | `4/4 PASS` | **`4/4 PASS`** | Unchanged |
| `EX9_S1` (`EX9` new checkpoints) `n_steps` / `n_observations` | `12` (`6 * 2` duplicated) | **`6`** (exact deduplicated) | **Repaired** |
| `EX9_S1` `betting_kt` `e_value` (`p0=1/5`, `alpha=1/20`, Jeffreys `(1/2, 1)`) | `75/128` (`0.5859375`), `max_e = 1`, `log_e = -0.5345421503833068` | **`75/128` (`0.5859375`)**, `max_e = 1`, `log_e = -0.5345421503833068` | Unchanged\* |
| `EX9_S1` Wilson 95% upper bound | `0.2425` (`0/12`, artificially tightened) | **`0.3903`** (`0/6`, honest EX9-only) | **Repaired** |
| `EX9_S2` (explicit merged 5-family stream) | *(absent)* | **`0/36`** (`n_steps = 36`, `e_value = 75/128`, Wilson 95% upper **`0.0964`**) | **Added** |
| Four-bucket counts (`ARCH / CONE / REFUTED / UNREFUTED`) | `0 / 0 / 0 / 1` | **`1 / 1 / 0 / 2`** | **Repaired** |
| `overall_certification` | `NEVER_CERTIFIED_BY_FINITE_LOGS` | **`NEVER_CERTIFIED_BY_FINITE_LOGS`** | Preserved |

\* Why `e_value = 75/128` is invariant across 6, 12, and 36 consecutive zeros: under `p0 = 1/5` with Jeffreys prior `(1/2, 1)`, step 1 uses `p_hat = 1/2` (`factor = 5/8`) and step 2 uses `p_hat = 1/4` (`factor = 15/16`, wealth `75/128`). From step 3 onward, the KT posterior `1/6 < 1/5 = p0` clamps `p_hat = p0`, giving `factor = 1` for every subsequent zero.

---

## 4. Offline Verification Commands

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error empirical/llm/real-llm-gpu-followup/replay_ex9.py --check
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s empirical/llm/real-llm-gpu-followup -p 'test_*.py' -v
```
