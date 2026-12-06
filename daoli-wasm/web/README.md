# Offline Seeing the Way IDE (`PRC8` v2)

Build the zero-import Rust WASM modules and the self-hosted Stage 2 compiler, copy them into `web/dist/`, and start the dependency-free loopback server:

```sh
export PATH="$HOME/.cargo/bin:$PATH" CARGO_BUILD_JOBS=2
cargo build --manifest-path daoli-wasm/Cargo.toml \
  -p daoli-core-wasm -p daoli-kernel-wasm -p daoli-stage0-wasm \
  -p daoli-elab-wasm -p daoli-smt-wasm -p daoli-cgg-wasm \
  --target wasm32-unknown-unknown --release
/opt/homebrew/Cellar/node/23.11.0/bin/node daoli-wasm/tests/test_bootstrap_phase4b.mjs
/opt/homebrew/Cellar/node/23.11.0/bin/node daoli-wasm/web/copy_wasm.mjs
/opt/homebrew/Cellar/node/23.11.0/bin/node daoli-wasm/web/serve_local.mjs
```

`copy_wasm.mjs` now requires all six release modules, including `daoli_cgg_wasm`. Only `wen-stage2` stays optional. The copies in `web/dist/` are generated and gitignored, so never commit them.

Open `http://127.0.0.1:8787`. All assets, SVG visualizers and WASM modules run locally under a strict CSP (`default-src 'self'`). The policy is sent as a header by `serve_local.mjs` and repeated in a `<meta>` tag. There are no npm packages, no CDN requests and no WASI imports.

## Seven workbench tabs

1. **`证 · Prove (文 1.0)`**: Elaborates Unified `文 1.0` in `daoli-elab`. This includes the M5.3 constructs `构/类/例`, `算` (via `daoli-smt`) and `化/得/链`. The emitted `DCERT\x01` is replayed independently in the frozen `daoli-kernel`. The tab toggles between `文 ⇄ 中文骨架 ⇄ EN ASCII` and exports 0-axiom `.lean` and `.dcert`.
   - A JSON `{ "entry", "modules", "cache"?, "guitu"? }` envelope compiles a multi-module `引` DAG. The worker returns `module_order`, `modules`, `goal_origin`, `kernel`, `lean4` and a reusable `cache`.
   - Projection reads `引` by position: at the top level it becomes `import` (`导入`), inside a `{ … }` block it becomes `intro`.
2. **`文 · Three surfaces`**: Live `daoli-core` tri-surface elaboration and printing.
3. **`公 · Dual referee`**: Finite modal refutation, independent kernel certificate replay and an SVG state-transition graph (`P` vs escape `¬P`), or the `PRC3` projection-loss audit.
4. **`索 · Symbolic SMT`**: Zero-float exact-rational `QF_LRA + Bool + EUF` solving and unbounded `PRC3` audits via `daoli-smt`.
5. **`监 · Observe & refute`**: The Target C / `FB4` four-observable monitor, with an SVG step chart and Rule 2 non-certification (`NEVER_CERTIFIED_BY_FINITE_LOGS`).
6. **`行 · Live compiler`**: Compiles and executes Unified `文` via **Stage 0 (Rust)** or **Stage 2 (self-hosted `wen-stage2.wasm`)**.
7. **`语 · Semantic CGG`** (new in v2): Sends output of the Chinese semantic compiler to `daoli-cgg`:
   - **Op 12** takes the `cgg-wall3-v1` `SemExpr` wire (`bridge_cgg.expr_to_cgg_wire`).
   - **Op 13** takes a `VerbSchema` spec (`bridge_cgg.verb_schema_to_cgg_spec`).
   - Either way the request goes through an independent Firewall 2 re-check, then Rule 2 `依然未知`, then `[U]` isolation, then `cgg_checker`, then a `daoli-kernel` DCERT.
   - The answer is one of `KERNEL_VERIFIED`, `UNDECIDED_UNMAPPED_YET`, `REJECTED_FW2`, `REJECTED_READING_U` or `KERNEL_REJECTED`.
   - A request is either `{ "op": 12 | 13, "payload": … }` or a flat payload. A flat payload's op is chosen by its `"kind"`: `"cgg-wall3-v1"` gives Op 12, and `"cgg-verb-schema-v1"` (or `"mode": "verb_schema"`) gives Op 13. Without a `kind`, its shape decides: `ast` means Op 12, and `verb` with `effects` means Op 13.

A kernel verification checks the lowered term only. It never certifies the world a sentence speaks of (`验 ⊭`), and dynamics never entail an orientation (`独 ⊭`).

Headless check: `/opt/homebrew/Cellar/node/23.11.0/bin/node daoli-wasm/tests/test_web_ide_v1.mjs`. This is stage 22 of `run_all.mjs`; it keeps every v1 assertion and adds the v2 ones.

See [`LANGUAGE.md`](../LANGUAGE.md), [`_process/PRC6-PHASE4-CONVERGENCE-PLAN.md`](../../_process/PRC6-PHASE4-CONVERGENCE-PLAN.md), [`tools/vscode-daoli/`](../../tools/vscode-daoli/README.md) and [`ARCHITECTURE.zh.md`](../../daoli/semantic_compiler/ARCHITECTURE.zh.md).
