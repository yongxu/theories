# Crates

Inventory of all **30** Rust packages under `wen/` (`28` in `wen/crates/` plus `2` in `wen/cgg/`).

A plain `cargo build` or `cargo test` against [`wen/Cargo.toml`](../Cargo.toml) covers the **12** `default-members` (`7` of the `8` active native crates in Tier 1—all except `daoli-wen-probe`—plus `5` of the `6` active support crates in Tier 2—all except `daoli-kernel-v2-wasm`, which has its own workspace manifest). Add `--workspace` to cover all `29` workspace members, or `-p <name>` for one crate.

## Tier 1 — Active Native Wen Stack (8 crates)

Every crate here is part of the live native `.gwen` / `Xing` stack and runs on every push in `.github/workflows/ci.yml` (`wen-native-general` / `mirror-and-docs`) and [`run_wen4_all.mjs`](../tests/run_wen4_all.mjs).

| Crate | Workspace | What it does |
|---|---|---|
| [`daoli-wen-ti`](daoli-wen-ti/src/lib.rs) 体 | `default-members` | Stores checked units under content-addressed `FaceId` / `RootId` and enforces the 4-bit join-only wall lattice (`理/验/愿/闻/运`). Knows nothing of logic. |
| [`daoli-wen-li`](daoli-wen-li/src/lib.rs) 理 | `default-members` | `#![no_std]`, `#![forbid(unsafe_code)]`, zero-float dependent type checker `Xing` (`β + ζ + δ + ι + Π-η` via NbE). |
| [`daoli-wen-skin`](daoli-wen-skin/src/lib.rs) 皮 | `default-members` | General Wen (`.gwen`) authoring compiler/printer (`classical::general`) and `.wenz` canonical interchange skin. |
| [`daoli-wen-dong`](daoli-wen-dong/src/lib.rs) 懂 | `default-members` | Untrusted understanding engine (`telescope`, `usage`, `shift`, `ablate`, `recognize`, `situation`, `speak`, `probe_split`); every non-`未` answer carries a witness rechecked by `WenLiLaw`. |
| [`daoli-wen-m0`](daoli-wen-m0/src/lib.rs) | `default-members` | Native dynamic heart CLI (`wen_m0`), workspaces, and governance over `--gwen` and `--wenz`. |
| [`daoli-wen-referee`](daoli-wen-referee/src/lib.rs) 证 | `default-members` | Dual-key referee against `daoli-kernel-v2` and zero-axiom `import Init` Lean 4 cone exporter. |
| [`daoli-wen-native-wasm`](daoli-wen-native-wasm/src/lib.rs) | `default-members` | Zero-import, zero-float 3-function WASM host (Ops `0..4`) powering [`workbench.html`](../web/workbench.html) Views 1 (`文`) & 2 (`懂`). |
| [`daoli-wen-probe`](daoli-wen-probe/src/lib.rs) 探 | `members` only | `#![no_std]` + `alloc` runtime probes (`FocusStack`, `SitOpRoleFrame`, `GradableDriftTracker`, `SingleCharGrammarRegistry`), bounded 5-family finite-carrier counterexample synthesizer, and untrusted-oracle pure-`理` certifier. Strictly one-way dependency on `daoli-wen-skin`; `daoli-smt`/`daoli-core` appear only in `[dev-dependencies]` (kept out of `default-members` for that reason, while tested on push in `ci.yml` `native-crates`). |

## Tier 2 — Active Cross-Check, Mirror AirGap & Trunk Support (6 crates)

These crates are not part of the Layer 0–2 native compiler itself, but live native workflows (`daoli-wen-referee`, `mirror/wen4_bridge.py`, `workbench.html` View 3 `隔`, and `wen/wen-native/` regeneration) actively rely on them.

| Crate | Workspace | Active consumers & boundary |
|---|---|---|
| [`daoli-verdict-wasm`](daoli-verdict-wasm/src/lib.rs) | `default-members` | Standalone `#![no_std]` Mirror Lock A micro-kernel (`mirror/wen4_bridge.py`, [`workbench.html`](../web/workbench.html) View 3 `隔`, `ci.yml` push). Zero dependency on the legacy stack. |
| [`daoli-seed`](daoli-seed/src/lib.rs) | `default-members` | Mirror Lock B core engine (`ci.yml` push `kernel-v2-and-seed`, `run_wen4_all.mjs`). Depends on `daoli-core` with `default-features = false` (zero-dep `json` only), decoupled from legacy `daoli-kernel` and Wen3 modules. |
| [`daoli-seed-wasm`](daoli-seed-wasm/src/lib.rs) | `default-members` | Zero-import WASM shell for `daoli-seed` (`mirror/wen4_bridge.py` Lock B, [`workbench.html`](../web/workbench.html) View 3 `隔`, `build-wen-dist`). |
| [`daoli-kernel-v2`](daoli-kernel-v2/src/lib.rs) | `default-members` | Independent second checker for `daoli-wen-referee` (also backs `daoli-kernel-v2-wasm`, `daoli-wen-core`, `daoli-wen4-goal`; `ci.yml` push). |
| [`daoli-kernel-v2-wasm`](daoli-kernel-v2-wasm/Cargo.toml) | Own workspace | Zero-import WASM shell for `daoli-kernel-v2`, tested on push (`kernel-v2-wasm`) and used by `wen-core-3kernel-gate`. |
| [`daoli-wen-core`](daoli-wen-core/src/lib.rs) | `default-members` | Trunk compiler/verifier for `wen/wen-native/00..04*.wenz` (`daoli-wen-skin` `[dev-dependencies]` `native_port_gates`, `run_wen4_all.mjs`, release lane). |

## Tier 3 — Frozen & Legacy Compatibility Stack (14 `wen/crates/` + 2 `wen/cgg/` = 16 crates)

Kept in `[workspace].members` only (not `default-members`); take fixes and no new features. Audit via [`retirement_inventory.py`](../scripts/retirement_inventory.py) confirms **0 unused crates** today—every crate below is still pinned by at least one live push CI check, `build-wen-dist`, `cutover_verify.py`, `mirror`, `atlas_tool.py`, or `legacy.yml`. Do not drop any crate here until its retirement prerequisites are satisfied per `AGENTS.md` `#one-library`.

| Crate | Pinning gates / consumers | Retirement prerequisites (`退役前提`) |
|---|---|---|
| [`daoli-wen-skin-legacy`](daoli-wen-skin-legacy/src/lib.rs) | Push `ci.yml` (`native-crates`), `run_wen4_all.mjs`, `daoli-wen-dong` dev-dep (`read_ask`/`read_ask_golden`), `wen/atlas/scripts/atlas_tool.py` Tab-6 (`src/lexer.rs`, `notation/trunk.tsv`). | Migrate `read_ask` golden tests and `atlas_tool.py` Tab-6 away from the frozen bracketless S0–S3 signature tables (or freeze a static JSON snapshot with Ren's sign-off). |
| [`daoli-wen4-goal`](daoli-wen4-goal/src/lib.rs) | Push `tests.toml` (`kernel-v2-and-seed`), `run_wen4_all.mjs`, `wen/spec/verify_wen4_spec.py` (asserts `引` & `dep_expr.rs`), `wen/spec/lean_anchor_registry.json`, `wen/web/wen4_workbench.mjs`. | Archive remaining Wen 4.0 spec/workbench gates (`verify_wen4_spec.py`, `wen4_workbench.html`) and clear its entries in `lean_anchor_registry.json` & `.github/ci/tests.toml`. |
| [`daoli-core`](daoli-core/src/lib.rs) | Production dep of `daoli-seed` (`default-features = false`, `json` only); dev-dep of `daoli-wen-probe` & `daoli-wen-dong` (`rat::Rat`); default-feature dep of legacy stack (`daoli-smt`, `daoli-cgg`, `daoli-elab`, `daoli-stage0`, `daoli-core-wasm`). | Replace `daoli-seed` Lock B (or extract shared `json`/`rat`) and retire all default-feature legacy consumers below. |
| [`daoli-kernel`](daoli-kernel/src/lib.rs) | Frozen micro-kernel source backing `daoli-kernel-wasm`, `daoli-core` (`legacy-stack`), `daoli-smt`, `daoli-cgg`, `daoli-elab`, `daoli-goal`, `daoli-stage0`; `legacy.yml`; `lean_anchor_registry.json`. | Unpin frozen v1 kernel replay (`cutover_verify.py` / `referee-py-suite`) and retire all Wen3 compatibility crates. |
| [`daoli-kernel-wasm`](daoli-kernel-wasm/src/lib.rs) | Push `build-wen-dist`, `copy_wasm.mjs`, `cutover_verify.py` (frozen `daoli_kernel_wasm.wasm` SHA-256), `run_wen4_all.mjs` (`referee-py-suite`), `legacy.yml`. | Explicit cutover decision retiring v1 frozen-kernel SHA-256 gate and `referee-py-suite`. |
| [`daoli-stage0`](daoli-stage0/src/lib.rs), [`daoli-stage0-wasm`](daoli-stage0-wasm/src/lib.rs) | Push `ci.yml` (`mirror-and-docs` → `build-wen-dist` → `copy_wasm.mjs` compiles `wen-sitop.wasm` for `mirror verify-golden --wasm`); `legacy.yml` 3-stage self-hosting. | Migrate `mirror verify-golden --wasm` off Wen3 `wen-sitop.wasm` onto native/verified WASM and retire `legacy.yml` self-hosting. |
| [`daoli-smt`](daoli-smt/src/lib.rs) | Push `ci.yml` (`daoli-wen-probe` & `daoli-wen-dong` dev-dep `QF_LRA` untrusted oracle tests); `daoli-cgg`, `daoli-elab`, `daoli-smt-wasm`; `legacy.yml`. | Move or replace the untrusted `QF_LRA` oracle backend used by `daoli-wen-probe`/`daoli-wen-dong` tests, and retire `daoli-cgg`/`daoli-elab`/`daoli-smt-wasm`. |
| [`daoli-smt-wasm`](daoli-smt-wasm/src/lib.rs), [`daoli-core-wasm`](daoli-core-wasm/src/lib.rs), [`daoli-elab-wasm`](daoli-elab-wasm/src/lib.rs) | Push `build-wen-dist` and `wen/web/copy_wasm.mjs` (`optional = false`); legacy web pages (`index.html`, `run_all.mjs`) & `.github/ci/tests.toml` manual lane. | Split legacy WASM packaging out of push `build-wen-dist` / `copy_wasm.mjs` and retire legacy `index.html` / `run_all.mjs`. |
| [`daoli-elab`](daoli-elab/src/lib.rs), [`daoli-goal`](daoli-goal/src/lib.rs), [`daoli-spec`](daoli-spec/src/lib.rs) | Transitive deps of `daoli-elab-wasm` & `daoli-cgg`; `legacy.yml` (`cargo test -p daoli-elab`, `-p daoli-cgg`); `.github/ci/tests.toml`. | Retire `daoli-elab-wasm`, `daoli-cgg`, and `legacy.yml` Wen3 compatibility suite. |
| [`daoli-cgg`](../cgg/daoli-cgg/src/lib.rs), [`daoli-cgg-wasm`](../cgg/daoli-cgg-wasm/src/lib.rs) | Push `build-wen-dist` + `copy_wasm.mjs`; push `ci.yml` `empirical/mirror/situation-mirror-adversarial/test_sm1.py`; `cutover_verify.py --with-cargo` (`cargo test -p daoli-cgg`); `legacy.yml`. | Migrate `test_sm1.py` / `cutover_verify.py --with-cargo` off `daoli-cgg` and retire `daoli-cgg-wasm` from `build-wen-dist`. |

> **Adjacent dead-file note**: [`wen/runtime/test_wasm_client.py`](../runtime/test_wasm_client.py) still imports the pre-cutover `daoli` package and is already recorded under `[[unrun]]` in `.github/ci/tests.toml`; retire it together with its `.github/ci/tests.toml` entry in a coordinated CI-registry edit.
