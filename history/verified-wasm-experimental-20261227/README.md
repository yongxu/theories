# Archived Experimental Zero-Caller Verified WASM Modules (2026-12-27)

- **Archive date:** 2026-12-27
- **Salvage ref:** `refs/salvage/verified-wasm-experimental-20261227` (`218a66b2d4`)
- **Reason for extraction:** These 9 Lean modules (27,410 LOC), 4 emit/verify scripts, 2 manifests, and 1 unit test had **zero production runtime callers** and were not part of `wen/web/dist/` packaging. Retaining them in the live tree added build, CI, `[[declaration_contracts]]` (`45 -> 27`), `nanoda-v3` receipt, and maintenance overhead without serving any live runtime path.
- **Retained live runtime-wired WASM modules (100% untouched):**
  1. `Dao.Alignment.Runtime.VerdictWasmModule` (`daoli_verified_verdict.wasm`, `4,329 B`, cross-checked against Rust `daoli_verdict_wasm.wasm`)
  2. `Dao.Alignment.Runtime.GovExecWasmModule` (`daoli_verified_gov_exec.wasm`, `5,965 B`, authoritative governance runtime via `mirror/verifiers/gov_exec_wasm_runtime.py`)

## Archived contents (16 files)

Preserving repository-relative paths under `history/verified-wasm-experimental-20261227/`:

### Lean modules (9 files, 27,410 LOC)

- `formal/Dao/Alignment/Runtime/DcertWasmParser.lean` (9,300 LOC) — legacy `DCERT\x01` binary parser (`<= 32 KiB`, host-side SHA-256)
- `formal/Dao/Alignment/Runtime/XingWasmCore.lean` (2,540 LOC) — P3-A 4-bit wall lattice & `LevelNode`/`FlatNorm` core
- `formal/Dao/Alignment/Runtime/XingLevelWasm.lean` (2,837 LOC) — P3-A level DAG validator & normalization
- `formal/Dao/Alignment/Runtime/XingLevelDecWasm.lean` (1,736 LOC) — P3-A branch symbolic evaluator
- `formal/Dao/Alignment/Runtime/XingLevelApiWasm.lean` (3,009 LOC) — P3-A top-level universe-level API
- `formal/Dao/Alignment/Runtime/XingTmWasm.lean` (1,083 LOC) — P3-A `DTm` DAG layout & validator
- `formal/Dao/Alignment/Runtime/XingTmGateWasm.lean` (2,734 LOC) — P3-A term wall & prescan gates
- `formal/Dao/Alignment/Runtime/XingTypeWasm.lean` (2,562 LOC) — P3-A `Sort`/`Pi`/`Var`-of-`Sort` typing subset
- `formal/Dao/Alignment/Runtime/XingWasmModule.lean` (1,609 LOC) — P3-A assembled 32-fn / 20-export module (`5,858 B`)

### Emit/verify scripts (4 files)

- `wen/scripts/emit_verified_dcert_parser_wasm.py`
- `wen/scripts/verify_verified_dcert_parser_wasm.py`
- `wen/scripts/emit_verified_xing_wasm.py`
- `wen/scripts/verify_verified_xing_wasm.py`

### Manifests (2 files)

- `wen/spec/verified_dcert_parser_wasm_manifest.json` (SHA-256 `b81d237ec9867a0bb8589ecea52c7b16fcfe2e0c860e0797137e109ff90e5d2e`, `3,110 B`)
- `wen/spec/verified_xing_wasm_manifest.json` (SHA-256 `bc973ef86dd18a0389d73529760b6747ed69234d1cc5a2a27d0dc8af9a3d7e0c`, `5,858 B`)

### Unit tests (1 file)

- `mirror/tests/test_verified_dcert_parser_wasm.py`

## Historical design docs

- P3-A design notes remain in `docs/design/p3-verified-xing-wasm.zh.md` (with an archived status banner).
- Full pre-extraction tree state is preserved at `refs/salvage/verified-wasm-experimental-20261227` (`218a66b2d4`).
