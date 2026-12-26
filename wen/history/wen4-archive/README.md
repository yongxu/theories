# `wen/history/wen4-archive/` — Retired `(C)` Wen 4.0 Self-Hosted Execution & Compiler Stack Archive (Phase C-2)

> **Salvage & Provenance Anchor (`AGENTS.md` Rule 5)**:
> Before Phase C-2 retirement, the pre-move repository state was snapshotted to local immutable git ref:
> `refs/salvage/wen4-c2-pre-retirement-20261218` (`f4a48a235a026d51d921385d2369c63ab60a0db6`).
> Inspect any pre-retirement path via `git show refs/salvage/wen4-c2-pre-retirement-20261218:wen/<path>`.
>
> This archive lives strictly inside `wen/history/wen4-archive/` (zero new repository root entries, preserving the `v1.0` clean root layout verified by `formal/scripts/check_architecture.py`). See [`../wen3-archive/README.md`](../wen3-archive/README.md) for the earlier M6 Wen 3.0 bracketed stack archive.

## Retirement Rationale (`DE-28` & Phase C-1 → Phase C-2 Convergence)

Per [`30-wen4-vs-v5-disposition.zh.md`](../../../docs/design/nature-of-wen/30-wen4-vs-v5-disposition.zh.md), the `(C)` Wen 4.0 Turing execution compiler (`daoli-wen4-exec`) and self-hosted `立运曰` sources (`wen4-kernel/`, `wen4-compiler/`) carried silent clause-dropping and zero-fallback debt documented in [`../../spec/exec_noop_ledger.json`](../../spec/exec_noop_ledger.json) (`368 / 4,038` dropped clauses = `9.11%`, including `194 / 785` = `24.71%` in `wen4-kernel/` and `174 / 3,230` = `5.39%` in `wen4-compiler/`, plus `482` zero-fallback reads; [`DE-28`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)). While `stage1 == stage2 == stage3` established bytewise compiler self-consistency, byte equality alone never established semantic fidelity.

- **Phase C-1 (completed earlier):** [`mirror/wen/wen4_bridge/__init__.py`](../../../mirror/wen/wen4_bridge/__init__.py) Lock A was decoupled from `wen4_compiler_stage2.wasm` onto the standalone `#![no_std]` Rust micro-kernel [`daoli-verdict-wasm`](../../crates/daoli-verdict-wasm/src/lib.rs) ([`l4-lock-a-decoupling.zh.md`](../../../docs/design/l4-lock-a-decoupling.zh.md)), and native M2/M3 engine [`daoli-wen-m0`](../../crates/daoli-wen-m0/src/lib.rs) ([`38-native-m0-implementation.zh.md`](../../../docs/design/nature-of-wen/38-native-m0-implementation.zh.md)) was promoted to mandatory CI and `run_wen4_all.mjs`.
- **Phase C-2 (this archive):** With Lock A external consumers cleared and `daoli-wen4-goal` decoupled from `daoli-wen4-elab` filesystem source paths, the three retired `(C)` directories were cleanly moved via `git mv` into `wen/history/wen4-archive/`, reducing active `.wen4` modules from `68` to `56` (verified by [`../../tests/verify_m6_zero_western_gate.py`](../../tests/verify_m6_zero_western_gate.py)).

## Phase C-2 Replacement Table

| Retired `(C)` Archive Directory | Historical Role & Honest Debt (`exec_noop_ledger.json`) | Active Replacement |
|---|---|---|
| [`daoli-wen4-exec/`](daoli-wen4-exec/Cargo.toml) | Standalone `立运曰` → `wasm32` compiler (`ExecStmt::NoOp` / silent drops `368/4,038`, `482` zero-fallback reads) | [`../../crates/daoli-verdict-wasm/`](../../crates/daoli-verdict-wasm/src/lib.rs) (`L4` Lock A runtime verdict + `WireNodeCert`) & [`../../crates/daoli-wen-m0/`](../../crates/daoli-wen-m0/src/lib.rs) (native M2/M3 engine) |
| [`wen4-kernel/`](wen4-kernel/verify_wen4_kernel_src.py) | `6` self-hosted `.wen4` kernel modules (`75` routines, `785` clauses, `194` dropped = `24.71%`, `211` fallback reads) | [`../../crates/daoli-verdict-wasm/`](../../crates/daoli-verdict-wasm/src/lib.rs) (for `L4` runtime bitmask/cut verification) + [`../../crates/daoli-kernel-v2/`](../../crates/daoli-kernel-v2/src/lib.rs) + [`../../crates/daoli-wen-li/`](../../crates/daoli-wen-li/src/lib.rs) |
| [`wen4-compiler/`](wen4-compiler/verify_wen4_compiler_src.py) | `6` self-hosted `.wen4` 6-stage compiler modules (`141` routines, `3,230` clauses, `174` dropped = `5.39%`, `271` fallback reads) | [`../../crates/daoli-wen-m0/`](../../crates/daoli-wen-m0/src/lib.rs) + [`../../crates/daoli-verdict-wasm/`](../../crates/daoli-verdict-wasm/src/lib.rs) |

## Phase C-3 Archive (`refs/salvage/wen4-c3-pre-archive-20261222`)

Pre-move snapshot: `refs/salvage/wen4-c3-pre-archive-20261222` (`350d561c16cdaab9d6cf8cc539b1e0a9209190e9`). Both crates were moved intact via `git mv` into `wen/history/wen4-archive/crates/` and removed from `wen/Cargo.toml`:

| Retired Archive Directory | Historical Role | Active Replacement / Note |
|---|---|---|
| [`crates/daoli-wen4-elab/`](crates/daoli-wen4-elab/Cargo.toml) | Legacy `.wen4` proof elaborator (all 84 typed examples and source preserved intact) | [`../../crates/daoli-wen4-goal/`](../../../history/wen-legacy-archive-20261226/crates/daoli-wen4-goal/src/lib.rs) + native `daoli-wen-*` / `daoli-wen-m0` |
| [`crates/daoli-wen-port/`](crates/daoli-wen-port/Cargo.toml) | Measuring instrument porting `daoli-wen4-elab` declarations into native `daoli-wen-li` units (`daoli-wen-port-ledger` oracle retired from `wen/spec/gate_oracles.json`) | Frozen ledger baselines remain in `wen/spec/native_port_ledger.json` & `wen/spec/statement_fidelity_ledger.json` |

## Phase C-4 Archive (`refs/salvage/wen4-c4-m3-archive-20261222`)

Pre-move snapshot: `refs/salvage/wen4-c4-m3-archive-20261222` (`ad84de7ab41e4a4c6ea7ea3ed9420604fd3f68db`). All three Wen 4.0 M3 pure-bracketless `.wen4` directories (`15` modules, `155` certificates where only `2/155 = 1.29%` checked the written sentence in [`statement_fidelity_ledger.json`](../../spec/statement_fidelity_ledger.json)) were moved intact via `git mv` into `wen/history/wen4-archive/`, reducing active `.wen4` modules from `56` to `41` (`30` `wen4_corpus` + `10` `wen4_algebra_yu_corpus` + `1` `lib/理数基库.wen4`), verified by [`../../tests/verify_m6_zero_western_gate.py`](../../tests/verify_m6_zero_western_gate.py). The `wen4-m3-port-gate` step was removed from [`../../tests/run_wen4_all.mjs`](../../tests/run_wen4_all.mjs) and replaced on the live runner by `unified-workbench`.

| Retired Archive Directory | Historical Role & Honest Debt (`statement_fidelity_ledger.json`) | Active Replacement / Note |
|---|---|---|
| [`wen4-li/`](wen4-li/verify_wen4_port.py) | `6` M3 four-law `.wen4` modules (`72` certificates, `1/72` checked written sentence) + `verify_wen4_port.py` (relative paths updated to run in place under archive) | [`../../wen-native/`](../../wen-native/00_c0_bootstrap.wenz) (`30` pure units, `539` pure laws) + `.gwen` authoring surface (`daoli-wen-skin`) |
| [`wen4-meta/`](wen4-meta/层次代数.wen4) | `6` Wall-4 `理二 > 理一` `.wen4` modules (`60` certificates, `1/60` checked written sentence) | Retained as archived regression fixtures for `daoli-wen4-goal` (`wen4_goal_corpus.rs`) and `daoli-seed` (`wen4_live_engine_suite.rs`) |
| [`wen4-seed-spec/`](wen4-seed-spec/种机五律.wen4) | `3` Seed/Precond/FullGlyphDelta `.wen4` spec modules (`23` certificates, `0/23` checked written sentence) | [`../../crates/daoli-seed/`](../../crates/daoli-seed/Cargo.toml) (Mirror Lock B) + `daoli-wen-m0` / `daoli-wen-native-wasm` |

## Retained Anchors Outside Archive

- `wen/crates/daoli-kernel/` & `wen/web/dist/daoli_kernel_wasm.wasm` (frozen v1 dual-referee anchor, SHA-256 `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`)
- `wen/bridge/` (frozen legacy compatibility directory for `seed_bridge.py` and `lean_anchor_registry.json`)
- `wen/spec/exec_noop_ledger.json`, `wen/spec/statement_fidelity_ledger.json`, `wen/spec/elab_native_ledger.json`, `wen/spec/native_port_ledger.json` (frozen honest debt baselines)
