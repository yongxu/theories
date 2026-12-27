# Erratum — `Q14-PROSPECTIVE-QOLD-BENCHMARK-V2` (2026-12-27)

> **Scope & Status:** Direct source inspection of the frozen [`evaluator.py`](evaluator.py) confirms two harness defects prior to any external run. This benchmark remains **`WEI`** (`0` external runs performed, `q14_positive_half_closed = false`).
>
> All `3/3` SHA-256 locks in [`FREEZE-SPEC.json`](FREEZE-SPEC.json) (`PROTOCOL.md`, `evaluator.py`, `test_evaluator.py`) remain **byte-unchanged**. [`RESULTS.md`](RESULTS.md) (explicitly excluded from `FREEZE-SPEC.json`) has only a top pointer note linking to this erratum; [`status.json`](status.json) (also excluded from `FREEZE-SPEC.json`) was regenerated to record `erratum_path = "empirical/external/q14-prospective-qold-benchmark-v2/ERRATUM.md"` and the updated `results_sha256` while preserving `overall_verdict = "WEI"`.

## Verified Defects in Frozen `evaluator.py`

1. **Unbound predictions and non-strict refinement check ([`evaluator.py:534-556, 749-767, 1173-1198`](evaluator.py#L534-L556)).**
   - `_parse_unit` (`evaluator.py:534-556`) parses `qold` and `qnew` into canonical keys (`qold_key`, `qnew_key`) and independently parses externally supplied binary integers `pred_qold`, `pred_qnew`, and optional `pred_maj`. No check verifies that `pred_qold` is measurable with respect to `qold_key` (constant on each `qold` equivalence class) or that `pred_qnew` is derived from or measurable with respect to `qnew_key`.
   - `_check_refinement` (`evaluator.py:749-767`) checks only the non-strict condition:
     ```python
     if ua["qold_key"] != ub["qold_key"] and ua["qnew_key"] == ub["qnew_key"]:
     ```
     It returns `pass: total_violations == 0` with **no** requirement that `qnew` strictly refines `qold` on any colliding pair. Consequently, the trivial identity assignment **`qnew := qold`** passes `_check_refinement` silently (`violation_count == 0`). (Likewise, `_analyze_colliding_pairs` at `evaluator.py:789-825` groups by `qold_key` and tests `k_success`/`n_trials` rates without verifying that `qnew_key` splits any colliding discordant pair.)
   - Step 6 (`H2`, `evaluator.py:1173-1198`) computes exact McNemar (`b`, `c`, `p_mcn`), `p_perm`, and `acc_qnew > acc_maj` / `acc_qnew > acc_qold` directly from the externally supplied `pred_qold` and `pred_qnew` arrays. Therefore, even when `qnew := qold` (zero refinement), an externally supplied `pred_qnew` array can pass both `_check_refinement` and `H2` without being bound to a readout of `qnew`.

2. **`extra_observers` keys can overwrite reserved observer names ([`evaluator.py:558-565, 695-710`](evaluator.py#L558-L565)).**
   - `_parse_unit` (`evaluator.py:558-565`) validates only that `extra_observers` keys are non-empty strings and values are binary `0`/`1`. It does **not** forbid the reserved keys `"OBS_MAJ"`, `"OBS_QOLD"`, or `"OBS_QNEW"`.
   - `_evaluate_observer_block` (`evaluator.py:695-710`) populates:
     ```python
     obs_preds: dict[str, list[int]] = {
         "OBS_MAJ": p_maj,
         "OBS_QOLD": p_qold,
         "OBS_QNEW": p_qnew,
     }
     ```
     and then overwrites `obs_preds[name]` for any `name` present in `u["extra_observers"]` for all units in the block. Supplying `"OBS_MAJ"`, `"OBS_QOLD"`, or `"OBS_QNEW"` inside `extra_observers` silently replaces that reserved observer's predictions in `accs`, `bal_accs`, gap calculations, and `qold_leaks`/`union_separates`/`union_beats_qold` verdicts across `H3_t_pre`, `NC3_QOLD_HIDDEN_READING_B_sentinel`, and `NC1_non_innovation` (and in `NC1`, `nc1_mcn` at `L1065-1071` continues reading the un-overwritten `nc1_block["preds_*"]` while comparing the overwritten `nc1_block["acc_*"]`).

## Explicit Status & Restrictions

- **(a) Frozen SHA-256 locks untouched:** All `3/3` locked files in [`FREEZE-SPEC.json`](FREEZE-SPEC.json) (`PROTOCOL.md`, `evaluator.py`, `test_evaluator.py`) remain byte-unchanged; `--check-freeze` reports `ok: true`, `mismatches: []`.
- **(b) `status.json` remains `WEI`:** [`status.json`](status.json) was regenerated solely to link `erratum_path = "empirical/external/q14-prospective-qold-benchmark-v2/ERRATUM.md"` and refresh `results_sha256`/`manifest_sha256`; it preserves `overall_verdict = "WEI"` with `0` external runs performed (`q14_positive_half_closed = false`).
- **(c) Hold on execution & reuse:** Do **not** launch benchmark v3 and do **not** reuse frozen `evaluator.py` on external data without first fixing both defects in a new versioned harness (binding predictions to readouts / enforcing strict refinement on `qNew` over `QOld`, and rejecting reserved observer keys in `extra_observers`) under Ren's authorization.
