# E2E Test Suite Ready (`PRC1`)

**Project:** Premise & Refutation Compiler & Highest-Information-Density Formal Language (`PRC1`)
**Branch:** `antigravity/prc1-compiler-20261203`
**Suite Path:** `experiments/guarded-alignment-runtime/tests/e2e_prc/` (`10` `.py` files, `188` `-B -O`-safe opaque-box tests, `0` `assert` statements, `0` banned tokens)

## Test Runner

```sh
cd experiments/guarded-alignment-runtime && \
  PYTHONDONTWRITEBYTECODE=1 BECOMING_JOBS=1 GATE_JOBS=1 \
  python3 -B -O -m unittest discover -s tests/e2e_prc -t . -p 'test_*.py' -q
```

## Coverage Summary

| Tier | Scope | Count |
|---|---|---|
| Tier 1 | Feature Coverage (`5` per feature `F1`–`F16`) | 80 |
| Tier 2 | Boundary, Negative & Tamper Rejection (`5` per feature `F1`–`F16`) | 80 |
| Tier 3 | Pairwise Cross-Feature Interactions (`15` area pairs + `5` `F#×F#`) | 20 |
| Tier 4 | Real-World End-to-End Scenarios (`T4-S01`–`T4-S08`) | 8 |
| **Total** | **Opaque-Box E2E Suite (`tests/e2e_prc/`)** | **188** |
