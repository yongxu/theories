# Referee Verification Guide — Paper 6 (Row `PP3` / `MC1`–`MC4`)

Run all commands below from the worktree root (`/Users/ren/theories/.claude/worktrees/mc1-multilevel-codes`) to independently check every theorem, simulation grid, real dataset hash, publication artifact, and claim cited in Paper 6:

## 1. Fresh Lean 4 Build & Axiom Verification (`-O`-Safe)

```bash
cd experiments/integrated-correction/general-framework/generative-basis/lean
lake +leanprover/lean4:v4.30.0-rc2 build MultiLevelCodes
python3 -B -O multi-level-codes/check_multi_level_codes.py
python3 -B -O multi-level-codes/test_multi_level_codes_tampers.py
```

Expected: `status: "passed"`, `total_theorems: 109`, `total_declarations: 158`, `zero_axiom_modules_actual_axioms: []`, and `Ran 3 tests ... OK`.

## 2. Re-Run Frozen `MC3` & `MC4` Empirical Labs + Real Datasets (`-O`-Safe)

```bash
python3 -B -O experiments/multi-level-codes-lab/test_multilevel_codes_lab.py
python3 -B -O experiments/multi-level-codes-lab/run_multilevel_codes_lab.py
python3 -B -O experiments/multi-level-codes-lab/test_mc4_interventions.py
python3 -B -O experiments/multi-level-codes-lab/run_mc4_interventions.py
```

Expected: `MC3` `5 / 9 PASS` (`P-A1..A3, P-B3, P-C1` PASS; `P-B1, P-B2, P-C2, P-C3` FAIL); `MC4` `4 / 8 PASS` (`P-B4, P-C5, P-R2, P-R3` PASS; `P-B5, P-C4, P-R1, P-R4` FAIL).

## 3. Rebuild Vector Figures / TeX / PDF & Run Hardened Paper 6 Verifier

```bash
python3 -B -O papers/multilevel-optimal-codes/companion/build_paper6_figures_and_pdf.py
python3 -B -O papers/multilevel-optimal-codes/companion/verify_paper6_claims.py --require-paper
```

Expected exit code `0`, `layer_a_errors: 0`, `layer_b_errors: 0`, `declarations_verified: 158`, `external_anchors_verified: 21`, `audit_table_rows: 109`, `covered_theorems: 109`, `mc3_scoreboard: "5/9"`, `mc4_scoreboard: "4/8"`.
