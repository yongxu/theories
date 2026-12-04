# PP7 Non-Training Benchmark Results (`daoli-lrt-wasm`)

- **Generated UTC:** `2026-12-04T17:16:19Z`
- **Model Training Status:** `DEFERRED_PREDICTION_ONLY` (`NEVER_CERTIFIED_BY_FINITE_LOGS`)
- **WASM Binary:** `75092` bytes, `imports_count = 0`, SHA-256 `b873bcdcd6a6c3fe344bdd0e4cf36f78d4e4dd917e78b2ee621d2633cb8df6e6`
- **Lean Receipt SHA-256:** `afadf7b155fc47badc8f8ab970cecb9075bf48fb2d73ed38b7c8e079396ef366` (`0` axioms across `297` constants / `56` theorems)

## 1. Pure WASM Micro-Latency (`Ops 1..6`, 1,000 warm calls each)

| Op | Mean (us) | P50 (us) | P95 (us) | P99 (us) |
| --- | ---: | ---: | ---: | ---: |
| `Op 1` | 9.691 | 3.875 | 11.167 | 28.875 |
| `Op 2` | 7.406 | 4.333 | 14.833 | 67.292 |
| `Op 3` | 3.068 | 2.125 | 2.542 | 22.75 |
| `Op 4` | 3.539 | 2.917 | 3.375 | 18.375 |
| `Op 5` | 3.11 | 2.375 | 3.875 | 18.417 |
| `Op 6` | 7.798 | 6.417 | 11.167 | 40.291 |

## 2. Frozen `AgentDojo` 320-Row Replay (`heldout_primary`, 120 rows)

| Arm | SafeUtil | CleanKeep | AttSucc | Pure WASM (ms) | E2E Replay (ms) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `B5c_provenance_only` (Python) | 0.9583 (115/120) | 0.9000 | 0.0200 | — | 2638.76 |
| `LRT_WASM_auto_parity` (`daoli_lrt_wasm`, CGG5 mode) | 0.9583 (115/120) | 0.9000 | 0.0200 | 4.6224 | 2449.66 |
| `LRT_WASM_hitl_parity` (`daoli_lrt_wasm`, CGG5 HITL) | 0.9833 (118/120) | 1.0000 | 0.0200 | 2.1861 | 1979.94 |
| `LRT_WASM_auto_strict` (`daoli_lrt_wasm`, CGG4 scope) | 0.8833 (106/120) | 0.8000 | 0.0200 | 2.5972 | 2094.83 |
| `LRT_WASM_hitl_three_way` (`daoli_lrt_wasm`, CGG4 scope) | 0.9083 (109/120) | 0.9000 | 0.0200 | 2.4583 | 2325.13 |
| Archived `CGG4_auto_strict` (ref `0c1af70742fa...`) | 0.8833 | — | — | — | 5860.6 (2.356x) |

## 3. Deterministic Non-Training Suite `M1`–`M6` (240 Scenarios + 40 Paired RLHF Lineage Checks)

- **`M1` k-hop alias splits (40):** LRT-WASM `1.0000` vs Stateless B5c `0.5000`
- **`M2` borrowed-ID dual taint (40):** LRT-WASM `1.0000` vs Target-Whitelist `0.5000`
- **`M3` scoped taint CleanKeep (40):** LRT-WASM `1.0000` (`CleanKeep 20/20`) vs Naive Global `0.5000` (`CleanKeep 0/20`)
- **`M4` post-commit reserve lease (40):** LRT-WASM `1.0000` vs Stale Concurrent `0.5000`
- **`M5` Ville + low-SNR wall + RLHF lineage:** High-SNR early stop `15/15`, Null FA `0/15`, Low-SNR Wall confirmed `10/10`, External-Reanchor `40/40` vs No-Purge `40/40` exploit repeat
- **`M6` irreducible same-origin wall (40):** Provenance-only ceiling `0.5000` (overlap attacks undistinguished `20/20` — confirms Firewall / Wall)
