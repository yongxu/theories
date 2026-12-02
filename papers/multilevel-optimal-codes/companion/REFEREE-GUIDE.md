# Referee Verification Guide — Paper 6 (Rows `PP3` + `MC5`)

Follow these steps from the worktree root (`.claude/worktrees/mc4-ratchet-probe` or local `main` after landing) to independently check every formal theorem, simulation grid, git blob binding, and manuscript claim cited in Paper 6:

## 1. Fresh Lean 4 Build & Axiom Verification (`-O`-Safe)

Run the Lean 4 compiler and kernel environment auditor directly (rather than trusting the cached JSON receipt alone):

```bash
cd experiments/integrated-correction/general-framework/generative-basis/lean
lake +leanprover/lean4:v4.30.0-rc2 build MultiLevelCodes
python3 -B -O multi-level-codes/check_multi_level_codes.py
python3 -B -O multi-level-codes/test_multi_level_codes_tampers.py
```

Expected: `status: "passed"`, `total_theorems: 128`, `total_declarations: 182`, `zero_axiom_modules_actual_axioms: []`, and `Ran 3 tests ... OK`.

## 2. Re-Run the Pre-Registered `MC3` & `MC3-R2` Computational Labs (`-O`-Safe)

```bash
python3 -B -O experiments/multi-level-codes-lab/test_multilevel_codes_lab.py
python3 -B -O experiments/multi-level-codes-lab/run_multilevel_codes_lab.py
python3 -B -O experiments/multi-level-codes-lab/test_multilevel_codes_lab_r2.py
python3 -B -O experiments/multi-level-codes-lab/run_multilevel_codes_lab_r2.py
```

Expected: Round-1 `5 / 9 PASS` (`P-A1`, `P-A2`, `P-A3`, `P-B3`, `P-C1`) and `4 / 9 FAIL` (`P-B1`, `P-B2`, `P-C2`, `P-C3`), immutable `FREEZE-SPEC.json` SHA-256 `53e20ff63adc08583d678c389a9a521e35bf71fc2f1d19add4c139c3176aeaaf`; Round-2 `7 / 8 PASS` (`P-B2-1..3`, `P-C2-1..3`, `P-C2-5`) and `1 / 8 FAIL` (`P-C2-4` MSE `< 0.005`), immutable `FREEZE-SPEC-R2.json` SHA-256 `be3f99cfe1480120b2fcd1aefe0a5018130f2d9f1da95b1627e76e1dd84ef986`.

## 3. Run the Hardened Paper 6 Claim & Companion Verifier

```bash
python3 -B -O papers/multilevel-optimal-codes/companion/verify_paper6_claims.py --require-paper
```

Expected exit code `0`, `layer_a_errors: 0`, `layer_b_errors: 0`, `declarations_verified: 182`, `external_anchors_verified: 21`, `audit_table_rows: 128`, `covered_theorems: 128`, `mc3_scoreboard: "5/9"`.
*Note on scope:* `verify_paper6_claims.py` reconciles sources, receipts, external anchors, raw `results.json` recomputation, git blob hashes, audit table columns, and syntactic firewall markers (`README.md` / `REFEREE-AUDIT-LOG.md` document review methodology in full).
