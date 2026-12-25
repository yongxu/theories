# Crates

`cargo build` and `cargo test` in `wen/` cover the crates in the first two tables. Add `--workspace` for all of them, or `-p <name>` for one.

## The language as it is today

| Crate | What it does |
|---|---|
| [`daoli-wen-ti`](daoli-wen-ti/src/lib.rs) 体 | Stores checked units under the hash of their content. Knows nothing of logic. |
| [`daoli-wen-li`](daoli-wen-li/src/lib.rs) 理 | The type checker. |
| [`daoli-wen-skin`](daoli-wen-skin/src/lib.rs) 皮 | Reads `.gwen` and `.wenz` text and prints it back. The largest crate. |
| [`daoli-wen-dong`](daoli-wen-dong/src/lib.rs) 懂 | Works on checked units: what uses what, what breaks when a premise goes, how to say it. |
| [`daoli-wen-m0`](daoli-wen-m0/src/lib.rs) | The `wen_m0` command, workspaces and governance. |
| [`daoli-wen-referee`](daoli-wen-referee/src/lib.rs) 证 | Sends units to the second kernel and to Lean. |
| [`daoli-wen-native-wasm`](daoli-wen-native-wasm/src/lib.rs) | The language for the browser workbench. |

## What these and the mirror also rely on

| Crate | Used by |
|---|---|
| [`daoli-kernel-v2`](daoli-kernel-v2/src/lib.rs) | The referee, as an independent second checker. [`daoli-kernel-v2-wasm`](daoli-kernel-v2-wasm/Cargo.toml) is its WASM shell, with a workspace of its own. |
| [`daoli-wen-core`](daoli-wen-core/src/lib.rs) | The tests that generate `wen/wen-native` from the trunk in `wen/wen-core`. |
| [`daoli-verdict-wasm`](daoli-verdict-wasm/src/lib.rs) | The mirror's two-engine check, as the first engine. |
| [`daoli-seed`](daoli-seed/src/lib.rs), [`daoli-seed-wasm`](daoli-seed-wasm/src/lib.rs) | The same check, as the second engine. Written for Wen 4. |

## Earlier generations

Kept so that old results can be replayed. They take fixes and no new features.

| Crate | Still used by |
|---|---|
| [`daoli-core`](daoli-core/src/lib.rs) | `daoli-seed`, for JSON; tests of `daoli-wen-probe` and `daoli-wen-dong`, for exact fractions |
| [`daoli-wen-probe`](daoli-wen-probe/src/lib.rs) | Runtime probes (`FocusStack`, `SitOpRoleFrame`, `GradableDriftTracker`, `SingleCharGrammarRegistry`), bounded 5-family finite-carrier counterexample synthesizer, and untrusted-oracle pure-`理` certifier (`#![no_std]` + `alloc`, zero floats, zero `unsafe`). Strictly one-way dependency on `daoli-wen-skin`; `daoli-smt`/`daoli-core` live only in `[dev-dependencies]`. In `[workspace].members` only (not `default-members`). |
| [`daoli-wen-skin-legacy`](daoli-wen-skin-legacy/src/lib.rs) | Frozen bracketless classical signature skin (S0–S3), extracted from `daoli-wen-skin` with its own frozen snapshots of `tm.rs` and `engine.rs`. Used by `daoli-wen-dong` tests/examples (`read_ask_golden`, `read_ask`) and `classical_gates`. |
| [`daoli-smt`](daoli-smt/src/lib.rs), [`daoli-smt-wasm`](daoli-smt-wasm/src/lib.rs) | The same tests; the old `sitop` command, which one study runs on every push |
| [`daoli-cgg`](../cgg/daoli-cgg/src/lib.rs), [`daoli-cgg-wasm`](../cgg/daoli-cgg-wasm/src/lib.rs) | The same study |
| [`daoli-stage0`](daoli-stage0/src/lib.rs), [`daoli-stage0-wasm`](daoli-stage0-wasm/src/lib.rs) | The web bundle, to compile `wen-sitop.wasm` |
| [`daoli-kernel`](daoli-kernel/src/lib.rs), [`daoli-spec`](daoli-spec/src/lib.rs) | Only the crates in this table |
| [`daoli-elab`](daoli-elab/src/lib.rs), [`daoli-goal`](daoli-goal/src/lib.rs), and the shells [`daoli-elab-wasm`](daoli-elab-wasm/src/lib.rs), [`daoli-core-wasm`](daoli-core-wasm/src/lib.rs), [`daoli-kernel-wasm`](daoli-kernel-wasm/src/lib.rs) | Only the old web pages and suites |
| [`daoli-wen4-goal`](daoli-wen4-goal/src/lib.rs) | Only its own tests, which run on every push |
