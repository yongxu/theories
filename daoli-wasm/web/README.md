# Offline Seeing the Way IDE (`Unified 文 3.0 · Dual-Mirror Workbench`)

Build the zero-import Rust WASM modules, the self-hosted Stage 2 compiler, and self-hosted `wen-kernel.wasm`, copy them into `web/dist/`, and start the dependency-free loopback server:

```sh
export PATH="$HOME/.cargo/bin:$PATH" CARGO_BUILD_JOBS=2
cargo build --manifest-path daoli-wasm/Cargo.toml \
  -p daoli-core-wasm -p daoli-kernel-wasm -p daoli-stage0-wasm \
  -p daoli-elab-wasm -p daoli-smt-wasm -p daoli-cgg-wasm \
  --target wasm32-unknown-unknown --release
/opt/homebrew/Cellar/node/23.11.0/bin/node --no-maglev daoli-wasm/tests/test_bootstrap_phase4b.mjs
/opt/homebrew/Cellar/node/23.11.0/bin/node --no-maglev daoli-wasm/web/copy_wasm.mjs
/opt/homebrew/Cellar/node/23.11.0/bin/node --no-maglev daoli-wasm/web/serve_local.mjs
```

`copy_wasm.mjs` bundles all six release modules (including `daoli_cgg_wasm`, keeping frozen `daoli_kernel_wasm.wasm` SHA-256 `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9` untouched) plus self-hosted `wen-kernel.wasm` (valid WASM, 0 imports, 0 floats, recorded in `dist/manifest.json`). Only `wen-stage2` stays optional. The copies in `web/dist/` are generated and gitignored, so never commit them.

Open `http://127.0.0.1:8787`. All assets, SVG visualizers and WASM modules run locally under a strict CSP (`default-src 'self'`). The policy is sent as a header by `serve_local.mjs` and repeated in a `<meta>` tag. There are no npm packages, no CDN requests and no WASI imports.

## Chinese-Primary 3-Screen Living Workbench (Default Landing View)

On landing, the page opens into three clean Chinese-primary human screens with a top-right **`专业审计模式 / Audit Workbench`** toggle preserving all 9 specialist tabs below:

1. **屏一 · 问境与同异之镜**: Single-expression situation abduction & dual-expression comparison powered by `wen-sitop.wasm` (with dual-kernel / differential fallback), editable `骨架文` (`[S2]`), live `若...` hidden-variable toggles, strict 2-band epistemic separation (`句意归约映射 [S2 需人核对 / 验⊭]` vs 3-tier structural trust badges), 4 shared-rationality questions, clickable `core7_asm` / `DCERT` audit drawer, and 1-click 1-bit tamper rejection.
2. **屏二 · 自证之经**: Readable 《文理母经》 (`文 ⇄ 白话骨架 ⇄ EN` + `core7_asm` progressive hook) and a 1-click live offline 5-step browser self-proof (`wen-stage2 == wen-stage3`, `wen-sitop.wasm` replay, dual-kernel replay, `Sort (u+1)` + `Diagonal.gap_unsaid`, and 1-bit tamper injection).
3. **屏三 · 立言 · 实证 · 敞镜**: Distilled 《一体之言》 (`LIVING-SEED`), four real-world empirical walls with honest defeats preserved, 5-second `Open Mirror` CLI/MCP copy-paste snippets, plus a corner pure-local `feedback.jsonl` card (zero telemetry).

## Nine specialist audit tabs (behind `专业审计模式 / Audit Workbench`)

1. **`证 · Prove (文 3.0 Dual-Mirror)`**: Elaborates Unified `文 3.0` (`compress-v2`, `wen-becoming` Modal/Firewall, `wen-meta` Wall-4, M5.3 `构/类/例`, `算`, `化/得/链`) in `daoli-elab`. Replays every emitted `DCERT\x01` bundle independently on **BOTH** frozen Rust `daoli_kernel_wasm.wasm` v1.1 AND self-hosted Classical Wen `wen-kernel.wasm`, reporting `rust_verdict`, `wen_verdict`, `agree`, `goal_origin`, `dcert_sha256`, `dcert_bytes`, and live negative tamper injection controls (`checksum`, `root_goal`, `taint_drop`, `budget`). Toggles between `文 ⇄ 中文骨架 ⇄ EN ASCII` and exports 0-axiom `.lean` and `.dcert`.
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
8. **`镜 · 文言反推 (WenLi Op 8 → Op 17 → Op 7)`**: Unified three-stage `wenli-unified-pipeline-v1` workbench combining Stage 1 `daoli_elab_wasm` **Op 8** (`WENLI5` 28-glyph / 19-slot dispatch), Stage 2 `daoli_cgg_wasm` **Op 17** (`WENLI3` compositional Classical-Chinese abduction + cross-clause `NoErasure` discharge + 4-wall mode split), and Stage 3 `daoli_elab_wasm` **Op 7** (`WENLI4` `FiberIR` & single-authority `SealGate`). Includes an optional **Context** input, 10+ Classical Chinese presets, and live panels for Verdict (`定/略/缺/退/⊥`), Mode & Unified Sealability, Compositional Skeleton (`carriers`, `relations`), Discharged Witnesses (`信息未擦除`), Open Debts (`缺`) & `MetaFork` branches, 4-Wall Mode Split, Retired Witnesses (`退`) & Conflicts (`⊥`), Slot Dispatch (`Op 8`), and `SealGate` (`Op 7`).
9. **`典 · Rosetta & Kernel`**: Offline Rosetta lexicon & kernel band explorer (`dist/hover_docs.json` + `dist/kernel_packages.json`).

**Role in the 3-Tool Division:** `daoli-wasm/web/` is the offline, zero-import, zero-network **Proof & Verification IDE** for formal `.wen` / `.dcert` checking and pipeline inspection — complementing [`Open Mirror`](../../tools/non_sovereign_mirror/README.md) (daily human–AI mirror) and [`Thought Microscope / 思微镜`](../../tools/thought_microscope/README.md) (micro-level situation-operator microscope).

A kernel verification checks the lowered term only. It never certifies the world a sentence speaks of (`验 ⊭`), and dynamics never entail an orientation (`独 ⊭`).

Headless check: `/opt/homebrew/Cellar/node/23.11.0/bin/node daoli-wasm/tests/test_web_ide_v1.mjs`. This is stage 22 of `run_all.mjs`; it keeps every v1 assertion and adds the v2 ones.

See [`LANGUAGE.md`](../LANGUAGE.md), [`_process/PRC6-PHASE4-CONVERGENCE-PLAN.md`](../../_process/PRC6-PHASE4-CONVERGENCE-PLAN.md), [`tools/vscode-daoli/`](../../tools/vscode-daoli/README.md) and [`ARCHITECTURE.zh.md`](../../daoli/semantic_compiler/ARCHITECTURE.zh.md).
