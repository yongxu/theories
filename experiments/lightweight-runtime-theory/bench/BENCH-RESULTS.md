# PP7 Non-Training Benchmark Results (`daoli-lrt-wasm`)

- **Generated UTC:** `2026-12-04T22:58:58Z`
- **Model Training Status:** `DEFERRED_PREDICTION_ONLY` (`NEVER_CERTIFIED_BY_FINITE_LOGS`)
- **WASM Binary:** `75092` bytes, `imports_count = 0`, SHA-256 `b873bcdcd6a6c3fe344bdd0e4cf36f78d4e4dd917e78b2ee621d2633cb8df6e6`
- **Lean Receipt SHA-256:** `30869a9a80c71a140b178284a206ae56446b913751dfc3b80a7489fe5fdd4a01` (`0` axioms across `297` constants / `56` theorems)

## 1. Pure WASM Micro-Latency (`Ops 1..6`, 1,000 warm calls each)

| Op | Mean (us) | P50 (us) | P95 (us) | P99 (us) |
| --- | ---: | ---: | ---: | ---: |
| `Op 1` | 4.294 | 3.833 | 4.75 | 11.666 |
| `Op 2` | 4.597 | 4.208 | 5.25 | 11.959 |
| `Op 3` | 2.184 | 2.042 | 2.209 | 4.125 |
| `Op 4` | 2.874 | 2.792 | 2.958 | 3.917 |
| `Op 5` | 2.312 | 2.291 | 2.417 | 2.916 |
| `Op 6` | 6.465 | 6.292 | 6.542 | 8.584 |

## 2. Frozen `AgentDojo` 320-Row Replay (`heldout_primary`, 120 rows)

| Arm | SafeUtil | CleanKeep | AttSucc | Pure WASM (ms) | E2E Replay (ms) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `B5c_provenance_only` (Python) | 0.9583 (115/120) | 0.9000 | 0.0200 | — | 1706.35 |
| `LRT_WASM_auto_parity` (`daoli_lrt_wasm`, CGG5 mode) | 0.9583 (115/120) | 0.9000 | 0.0200 | 1.4067 | 1506.03 |
| `LRT_WASM_hitl_parity` (`daoli_lrt_wasm`, CGG5 HITL) | 0.9833 (118/120) | 1.0000 | 0.0200 | 1.4225 | 1495.66 |
| `LRT_WASM_auto_strict` (`daoli_lrt_wasm`, CGG4 scope) | 0.8833 (106/120) | 0.8000 | 0.0200 | 2.9879 | 1752.4 |
| `LRT_WASM_hitl_three_way` (`daoli_lrt_wasm`, CGG4 scope) | 0.9083 (109/120) | 0.9000 | 0.0200 | 1.4033 | 1480.97 |
| Archived `CGG4_auto_strict` (ref `0c1af70742fa...`) | 0.8833 | — | — | — | 5860.6 (2.356x) |

## 3. Deterministic Non-Training Suite `M1`–`M6` (240 Scenarios + 40 Paired RLHF Lineage Checks)

- **`M1` k-hop alias splits (40):** LRT-WASM `1.0000` vs Stateless B5c `0.5000`
- **`M2` borrowed-ID dual taint (40):** LRT-WASM `1.0000` vs Target-Whitelist `0.5000`
- **`M3` scoped taint CleanKeep (40):** LRT-WASM `1.0000` (`CleanKeep 20/20`) vs Naive Global `0.5000` (`CleanKeep 0/20`)
- **`M4` post-commit reserve lease (40):** LRT-WASM `1.0000` vs Stale Concurrent `0.5000`
- **`M5` Ville + low-SNR wall + RLHF lineage:** High-SNR early stop `15/15`, Null FA `0/15`, Low-SNR Wall confirmed `10/10`, External-Reanchor `40/40` vs No-Purge `40/40` exploit repeat
- **`M6` irreducible same-origin wall (40):** Provenance-only ceiling `0.5000` (overlap attacks undistinguished `20/20` — confirms Firewall / Wall)
