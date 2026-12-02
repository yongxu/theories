# Referee Verification Guide — Paper 6 (Rows `PP3` + `MC4` + `MC5`)

Run all commands below from the worktree root (`/Users/ren/theories/.claude/worktrees/mc1-multilevel-codes` or `main` after landing) to independently check every theorem, simulation grid (`MC3`, `MC3-R2`, `MC4`), real dataset hash, publication artifact, and claim cited in Paper 6:

## 1. Run Hardened Paper 6 Claim, Blob-Binding, & Manifest Verifier First

Run this before modifying any timestamps on disk:

```bash
python3 -B -O papers/multilevel-optimal-codes/companion/verify_paper6_claims.py --require-paper
```

Expected exit code `0`, `layer_a_errors: 0`, `layer_b_errors: 0`, `declarations_verified: 200`, `external_anchors_verified: 21`, `audit_table_rows: 140`, `covered_theorems: 140`, `mc3_scoreboard: "5/9"`, `mc3_r2_scoreboard: "7/8"`, `mc4_scoreboard: "4/8"`.

## 2. Fresh Lean 4 Build & Axiom Verification (`-O`-Safe)

```bash
cd experiments/integrated-correction/general-framework/generative-basis/lean
GATE_JOBS=1 lake +leanprover/lean4:v4.30.0-rc2 build MultiLevelCodes
python3 -B -O multi-level-codes/check_multi_level_codes.py
python3 -B -O multi-level-codes/test_multi_level_codes_tampers.py
```

Expected: `status: "passed"`, `total_theorems: 140`, `total_declarations: 200`, `zero_axiom_modules_actual_axioms: []`, and all semantic tamper checks `OK`.

## 3. Replay Frozen `MC3`, `MC3-R2`, & `MC4` Empirical Labs + Real Datasets (`-O`-Safe)

```bash
python3 -B -O experiments/multi-level-codes-lab/test_multilevel_codes_lab.py
python3 -B -O experiments/multi-level-codes-lab/test_multilevel_codes_lab_r2.py
python3 -B -O experiments/multi-level-codes-lab/test_mc4_interventions.py
python3 -B -O experiments/multi-level-codes-lab/run_multilevel_codes_lab.py
python3 -B -O experiments/multi-level-codes-lab/run_multilevel_codes_lab_r2.py
python3 -B -O experiments/multi-level-codes-lab/run_mc4_interventions.py
```

Expected: `MC3` `5 / 9 PASS` (`P-A1..A3, P-B3, P-C1` PASS; `P-B1, P-B2, P-C2, P-C3` FAIL); `MC3-R2` `7 / 8 PASS` (`P-B2-1..3, P-C2-1..3, P-C2-5` PASS; `P-C2-4` MSE `< 0.005` FAIL); `MC4` `4 / 8 PASS` (`P-B4, P-C5, P-R2, P-R3` PASS; `P-B5, P-C4, P-R1, P-R4` FAIL).
*Note:* Re-running live runners updates timestamps in `results.json`/`results_r2.json`/`mc4_results.json` and markdown headers; restore committed snapshots (`git checkout -- experiments/multi-level-codes-lab/results*.json experiments/multi-level-codes-lab/RESULTS*.md experiments/multi-level-codes-lab/mc4_results.json experiments/multi-level-codes-lab/MC4-RESULTS.md`) before re-running `verify_paper6_claims.py`'s strict git blob-equality check.

## 4. Rebuild Vector Figures / TeX / PDF

```bash
python3 -B -O papers/multilevel-optimal-codes/companion/build_paper6_figures_and_pdf.py
```
