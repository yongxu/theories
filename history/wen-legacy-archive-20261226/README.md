# `wen/` Legacy Compatibility Archive (2026-12-26)

Archived intact per Ren's explicit A1 approval (`2026-12-26`), retiring all **16 Tier-3 legacy compatibility Rust crates** and legacy Wen 3.0 / early Wen 4.0 gates, scripts, tests, and workflows out of active `wen/` and `.github/` so only the active **14-crate** Tier-1 + Tier-2 native stack remains live (`13` workspace members in `wen/Cargo.toml` plus standalone `wen/crates/daoli-kernel-v2-wasm/`).

## Decoupling Performed Prior to Archival

1. **`daoli-core` → `daoli-seed`:** Vendored the `#![no_std]` zero-dep `json.rs` helper directly into `wen/crates/daoli-seed/src/json.rs` (`daoli-seed` now has zero crate dependencies).
2. **`daoli-smt` & `daoli-core::rat` → `daoli-wen-probe` / `daoli-wen-dong`:** Added pure `#![no_std]` + `alloc`, zero-float `ExactLinearRationalOracle` in `daoli-wen-probe::oracle` over `ExactRat`, eliminating `[dev-dependencies]` on `daoli-smt` and `daoli-core` in both `daoli-wen-probe` and `daoli-wen-dong`.
3. **`daoli-wen-skin-legacy` → `daoli-wen-dong` & `wen/atlas/`:** Migrated `daoli-wen-dong`'s `read_ask` transcript & golden tests onto active `daoli-wen-skin` native `.wenz` roundtrip, and froze the 58-keyword table into `wen/atlas/classical_keywords_snapshot.json` for `wen/atlas/scripts/atlas_tool.py`.
4. **Active `wen_witness_replay.py` preserved:** Moved live Tier-2 `daoli-seed` witness replayer `wen_witness_replay.py` from `wen/referee-py/` into `wen/bridge/wen_witness_replay.py` alongside `wen/bridge/seed_bridge.py`.

## Archive Manifest

| Directory | Original Path | Contents |
|---|---|---|
| `crates/` | `wen/crates/` | `14` retired Tier-3 crates: `daoli-wen-skin-legacy`, `daoli-wen4-goal`, `daoli-kernel`, `daoli-kernel-wasm`, `daoli-stage0`, `daoli-stage0-wasm`, `daoli-smt`, `daoli-smt-wasm`, `daoli-core`, `daoli-core-wasm`, `daoli-elab`, `daoli-elab-wasm`, `daoli-goal`, `daoli-spec` |
| `cgg/` | `wen/cgg/` | `2` retired Tier-3 crates (`daoli-cgg`, `daoli-cgg-wasm`), `INTEGRATION-CONTRACT.md`, `test_cgg_wasm.mjs`, and `tests/` |
| `lib/` | `wen/lib/` | Legacy `.wen4` library `理数基库.wen4` (eliminating `wen/lib/` vs `wen/library/` duplication) |
| `referee-py/` | `wen/referee-py/` | Retired v1 DCERT/frozen-kernel Python referee (`dcert_referee.py`, `test_referee_py.py`, `__init__.py`) |
| `bridge/` | `wen/bridge/` | Retired Wen 3.0 Python bridge modules (`FRONTDOOR.md`, `__init__.py`, `_test_support.py`, `analysis_wen4_bridge.py`, `faithful_scratchpad.py`, `frontdoor.py`, `online_monitor.py`, `wasm_backend.py`, `wasm_bridge_runner.mjs`, and 5 unrun `test_*.py` suites) |
| `scripts/` | `wen/scripts/` | Historical `phase4b_*` (6 files), `oracles/`, `cert_sources/`, `sitop_cli.mjs`, `wen3_repl.mjs`, `finite_cert.py`, `finite_rows.py`, `surface_cert.py`, `taint_cert.py`, `generate_extended_oracles.py`, and 7 retired Wen 3.0 proof oracle verifiers (`verify_phase4b_proofs.py`, `verify_kernel_soundness.py`, `verify_op_sim.py`, `verify_lean4_zero_axiom.py`, `verify_step4_lean.py`, `verify_elab_lean.py`, `verify_smt_lean.py`) |
| `tests/` | `wen/tests/` | Legacy runner `run_all.mjs`, `phase4b_live.mjs`, 3 legacy `.lean` fixtures (`delegated_umegaki.lean`, `finite_modal_oracle.lean`, `finite_modal_refutation.lean`), and 29 retired Wen 3.0 / v1 WASM & Web IDE `.mjs` tests |
| `spec/` | `wen/spec/` | Retired Wen 4.0 goal spec gate (`verify_wen4_spec.py`) |
| `runtime/` | `wen/runtime/` | Retired 7-WASM legacy host test (`test_daoli_host.mjs`; dead pre-cutover `test_wasm_client.py` removed) |
| `web/dist/` | `wen/web/dist/` | Frozen v1 micro-kernel binary `daoli_kernel_wasm.wasm` (`178,251 B`, SHA-256 `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`, preserved intact for provenance) |
| `docs/` | `wen/` | Obsolete root milestone notes (`STEP4.md`, `STEP5.md`, `STEP6A.md`, `STEP6B.md`, `WEN3-INTERACTIVE.md`, `WEN-SELF-VERIFICATION-ARCHITECTURE.zh.md`) |
| `github/workflows/` | `.github/workflows/` | Retired legacy CI workflow (`legacy.yml`) |
| `sexpr/` | `wen/` (archived 2026-12-27) | Losslessly archived `Lisp + 算子` S-expression front-end & Op 6 (`9,994` lines across `19` files): `crates/daoli-wen-skin/src/sexpr/` (`8` files, `8,132` lines), `crates/daoli-wen-skin/tests/{sexpr_phase1,sexpr_wen_roundtrip}.rs` (`622` lines), `crates/daoli-wen-native-wasm/src/sexpr.rs` (`583` lines), `crates/daoli-wen-m0/src/bin/wen_m0/cmd_sexpr.rs` (`383` lines), `crates/daoli-wen-m0/tests/sexpr_cli.rs` (`155` lines), and `examples/` (`6` `.swen` files, `119` lines) |
