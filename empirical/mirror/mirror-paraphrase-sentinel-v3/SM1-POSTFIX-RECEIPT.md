# SM1 Post-Fix Live Differential Verification Receipt (`36 / 36` on `main`)

- **Landed `main` Commit:** `8e2fc62bce3bb7f7b771b2b8e519a0517db169c5` (`HC-TRAIN-224` carrying `V1P1`, `WENSITOP1 ops>8`, `V1P3`, `RTP5`, `RTP6`)
- **Node Runtime:** `/opt/homebrew/Cellar/node/23.11.0/bin/node --no-maglev` (`v23.11.0`)
- **Loaded Zero-Import WASM Artifacts (`daoli-wasm/web/dist/`):**
  - `daoli_cgg_wasm.wasm`: `1,866,870 B` (`sha256: 33e9859401d1f4d3f55ca6070925e7da867eabb440b965374d9e82b7527ce16b`)
  - `daoli_smt_wasm.wasm`: `589,707 B` (`sha256: 0696386ff3612d97544e989ec5ebb3a0fde3200a3108cc8189999b3c9d3a0519`)
  - `daoli_kernel_wasm.wasm`: `178,251 B` (`sha256: 18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`)
  - `wen-sitop.wasm`: `143,326 B` (`sha256: 90b3d260f09d43677915f8d6b78a9fbef8ed74b6b66d1fdd21de22928e3cb7fa`)
- **Raw Machine Receipt:** [`results/sm1_postfix_36of36.json`](results/sm1_postfix_36of36.json)
- **Firewalls:** `验 ⊭ NEVER_CERTIFIED_BY_FINITE_LOGS` · `独 ⊭ PARAM_INDEP_UNDECIDABLE`

## Verified Result (`36 / 36`, `ok: true`)

| Check | Result | Detail |
| --- | --- | --- |
| Dual-engine differential run (`--engine diff`) | **`36 / 36` PASS (`ok: true`, `failed: 0`)** | `wen_sitop_loaded: true`, `all parity_ok: true` |
| Non-isomorphic traps (`SM1_PF*` / `SM1_CV*`) | **`0 / 30` false `OPERATOR_ISOMORPHIC`** | 100% toggle + prose + verdict match |
| Trust-badge ceiling controls | **`0` badge inflations** | Zero improper `VERIFIED_S1_DUAL_KERNEL` escalations |
| Pre-norm budget guard (`SM1_OB02`, `ops=9 > 8`) | **`PASS` on both engines** | Both `daoli_cgg_wasm` and `wen-sitop.wasm` emit `OPEN_LOCUS` / `BUDGET_EXCEEDED` / `S2_UNTRUSTED_SKETCH` |
| `RTP5` `test_sm1.py` on live `main` | **`5 / 5 OK` (`0.237s`, `-B -O -W error`)** | Verified with `DAOLI_{CGG,SMT,KERNEL}_WASM` + `WEN_SITOP_WASM` pointing to `web/dist/` |

## Cross-Worktree Artifact Resolution Bug Found (`sitop_cli.mjs:109-125`)

- Running `sitop_cli.mjs` bare from an isolated worktree without explicit `DAOLI_*_WASM` env overrides resolves `mainRoot/daoli-wasm/target/wasm32-unknown-unknown/release/daoli_cgg_wasm.wasm` (an untracked `2026-12-09 10:16` build, `1,621,733 B`) **before** `mainRoot/daoli-wasm/web/dist/daoli_cgg_wasm.wasm` (the fresh `HC-TRAIN-224` build, `1,866,870 B`), causing `0 / 36` `parity_ok: false` despite `wen-sitop.wasm` passing every expected verdict.
- Reported immediately to `f34e417d-53d7-45a8-9f11-d6b17a33f6d5` (`daoli-wasm/`) so `sitop_cli.mjs` stops preferring stale `mainRoot/target/release/` artifacts over `mainRoot/web/dist/`.
