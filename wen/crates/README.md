# Crates

Inventory of all **14** active Rust packages under `wen/crates/` (`13` workspace members in [`wen/Cargo.toml`](../Cargo.toml) plus standalone [`daoli-kernel-v2-wasm`](daoli-kernel-v2-wasm/Cargo.toml)).

A plain `cargo build` or `cargo test` against [`wen/Cargo.toml`](../Cargo.toml) covers all **13** workspace members (`members` = `default-members`: all `8` Tier 1 active native crates plus `5` Tier 2 support crates). Use `-p <name>` for a single crate, or `--manifest-path wen/crates/daoli-kernel-v2-wasm/Cargo.toml` for the standalone WASM shell.

## Tier 1 — Active Native Wen Stack (8 crates)

Every crate here is part of the live native `.gwen` / `Xing` stack and runs on every push in `.github/workflows/ci.yml` (`wen-native-general` / `mirror-and-docs`) and [`run_wen4_all.mjs`](../tests/run_wen4_all.mjs).

| Crate | Workspace | What it does |
|---|---|---|
| [`daoli-wen-ti`](daoli-wen-ti/src/lib.rs) 体 | `wen/Cargo.toml` | Stores checked units under content-addressed `FaceId` / `RootId` and enforces the 4-bit join-only wall lattice (`理/验/愿/闻/运`). Knows nothing of logic. |
| [`daoli-wen-li`](daoli-wen-li/src/lib.rs) 理 | `wen/Cargo.toml` | `#![no_std]`, `#![forbid(unsafe_code)]`, zero-float dependent type checker `Xing` (`β + ζ + δ + ι + Π-η` via NbE). |
| [`daoli-wen-skin`](daoli-wen-skin/src/lib.rs) 皮 | `wen/Cargo.toml` | General Wen (`.gwen`) authoring compiler/printer (`classical::general`) and `.wenz` canonical interchange skin. |
| [`daoli-wen-dong`](daoli-wen-dong/src/lib.rs) 懂 | `wen/Cargo.toml` | Untrusted understanding engine (`telescope`, `usage`, `shift`, `ablate`, `recognize`, `situation`, `speak`, `probe_split`); every non-`未` answer carries a witness rechecked by `WenLiLaw`. |
| [`daoli-wen-m0`](daoli-wen-m0/src/lib.rs) | `wen/Cargo.toml` | Native dynamic heart CLI (`wen_m0`), workspaces, and governance over `--gwen` and `--wenz`. |
| [`daoli-wen-referee`](daoli-wen-referee/src/lib.rs) 证 | `wen/Cargo.toml` | Dual-key referee against `daoli-kernel-v2` and zero-axiom `import Init` Lean 4 cone exporter. |
| [`daoli-wen-native-wasm`](daoli-wen-native-wasm/src/lib.rs) | `wen/Cargo.toml` | Zero-import, zero-float 3-function WASM host (Ops `0..5`, including `OP_SITUATION_LOOP`) powering [`workbench.html`](../web/workbench.html) Views 1 (`文`), 2 (`懂`) & 5 (`环`). |
| [`daoli-wen-probe`](daoli-wen-probe/src/lib.rs) 探 | `wen/Cargo.toml` | `#![no_std]` + `alloc` runtime probes (`FocusStack`, `SitOpRoleFrame`, `GradableDriftTracker`, `SingleCharGrammarRegistry`), bounded 5-family finite-carrier counterexample synthesizer, and untrusted-oracle pure-`理` certifier (`ExactLinearRationalOracle`, `FiniteExhaustiveOracle`, `JsonCandidateOracle`). Strictly one-way dependency on `daoli-wen-skin`; zero legacy dev-dependencies. |

## Tier 2 — Active Cross-Check, Mirror AirGap & Trunk Support (6 crates)

These crates are not part of the Layer 0–2 native compiler itself, but live native workflows (`daoli-wen-referee`, `mirror/wen4_bridge.py`, `workbench.html` View 3 `隔`, and `wen/wen-native/` regeneration) actively rely on them.

| Crate | Workspace | Active consumers & boundary |
|---|---|---|
| [`daoli-verdict-wasm`](daoli-verdict-wasm/src/lib.rs) | `wen/Cargo.toml` | Standalone `#![no_std]` Mirror Lock A micro-kernel (`mirror/wen4_bridge.py`, [`workbench.html`](../web/workbench.html) View 3 `隔`, `ci.yml` push). Zero dependencies. |
| [`daoli-seed`](daoli-seed/src/lib.rs) | `wen/Cargo.toml` | Mirror Lock B core engine (`ci.yml` push `kernel-v2-and-seed`, `run_wen4_all.mjs`). Zero external crate dependencies (self-contained `#![no_std]` `json` module). |
| [`daoli-seed-wasm`](daoli-seed-wasm/src/lib.rs) | `wen/Cargo.toml` | Zero-import WASM shell for `daoli-seed` (`mirror/wen4_bridge.py` Lock B, [`workbench.html`](../web/workbench.html) View 3 `隔`, `build-wen-dist`). |
| [`daoli-kernel-v2`](daoli-kernel-v2/src/lib.rs) | `wen/Cargo.toml` | Independent second checker for `daoli-wen-referee` (also backs `daoli-kernel-v2-wasm` and `daoli-wen-core`; `ci.yml` push). |
| [`daoli-kernel-v2-wasm`](daoli-kernel-v2-wasm/Cargo.toml) | Own workspace | Zero-import WASM shell for `daoli-kernel-v2`, tested on push (`kernel-v2-wasm`) and used by `wen-core-3kernel-gate`. |
| [`daoli-wen-core`](daoli-wen-core/src/lib.rs) | `wen/Cargo.toml` | Trunk compiler/verifier for `wen/wen-core/*.wenc` → `wen/wen-native/00..04*.wenz` (`daoli-wen-skin` `[dev-dependencies]` `native_port_gates`, `run_wen4_all.mjs`, release lane). |

## Retired Tier-3 Legacy Compatibility Stack (16 crates — Archived 2026-12-26)

All **16** legacy compatibility crates (`daoli-wen-skin-legacy`, `daoli-wen4-goal`, `daoli-kernel`, `daoli-kernel-wasm`, `daoli-stage0`, `daoli-stage0-wasm`, `daoli-smt`, `daoli-smt-wasm`, `daoli-core`, `daoli-core-wasm`, `daoli-elab`, `daoli-elab-wasm`, `daoli-goal`, `daoli-spec`, `daoli-cgg`, `daoli-cgg-wasm`) along with legacy Wen 3.0 / early Wen 4.0 gates and `.github/workflows/legacy.yml` have been archived intact into [`history/wen-legacy-archive-20261226/`](../../history/wen-legacy-archive-20261226/README.md) per Ren's explicit A1 approval.
