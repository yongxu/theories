# Offline Seeing the Way IDE (`PRC6` v1)

Build the zero-import Rust WASM modules and self-hosted Stage 2 compiler, copy them into `web/dist/`, and start the dependency-free loopback server:

```sh
export PATH="$HOME/.cargo/bin:$PATH" CARGO_BUILD_JOBS=2
cargo build --manifest-path daoli-wasm/Cargo.toml \
  -p daoli-core-wasm -p daoli-kernel-wasm -p daoli-stage0-wasm \
  -p daoli-elab-wasm -p daoli-smt-wasm \
  --target wasm32-unknown-unknown --release
/opt/homebrew/Cellar/node/23.11.0/bin/node daoli-wasm/tests/test_bootstrap_phase4b.mjs
/opt/homebrew/Cellar/node/23.11.0/bin/node daoli-wasm/web/copy_wasm.mjs
/opt/homebrew/Cellar/node/23.11.0/bin/node daoli-wasm/web/serve_local.mjs
```

Open `http://127.0.0.1:8787`. All assets, SVG visualizers, and WASM modules run 100% locally under strict CSP (`default-src 'self'`; zero npm packages, zero CDN requests, zero WASI imports).

## Six Unified Workbench Tabs

1. **`证 · Prove (文 1.0)`**: Elaborates Unified `文 1.0` tactics (`序/型/函/律/证/引/施/确/分`) in `daoli-elab`, independently replays the emitted `DCERT\x01` in the frozen `daoli-kernel` micro-kernel, toggles live between `文 ⇄ 中文骨架 ⇄ EN ASCII`, and exports 0-axiom `.lean` and `.dcert`.
2. **`文 · Three surfaces`**: Live `daoli-core` Tri-Surface elaboration and printing.
3. **`公 · Dual referee`**: Finite modal refutation + independent kernel certificate replay + SVG state-transition graph (`P` vs escape `¬P`), or `PRC3` projection-loss audit.
4. **`索 · Symbolic SMT`**: Zero-float exact-rational `QF_LRA + Bool + EUF` solver & unbounded `PRC3` audits via `daoli-smt`.
5. **`监 · Observe & refute`**: Target C / `FB4` four-observable monitor with SVG step chart and Rule-2 non-certification discipline (`NEVER_CERTIFIED_BY_FINITE_LOGS`).
6. **`行 · Live compiler`**: Compiles and executes Unified `文` via either **Stage 0 (Rust)** or **Stage 2 (Self-Hosted `wen-stage2.wasm`)** — both compilers now support 100% of built-in examples including `Acc.rec` and `Shared DAG` (`promote`).

See [`LANGUAGE.md`](../LANGUAGE.md) and [`_process/PRC6-PHASE4-CONVERGENCE-PLAN.md`](../../_process/PRC6-PHASE4-CONVERGENCE-PLAN.md).
