# Offline playground

Build all three wrappers with the already installed Rust toolchain, copy them,
and start the dependency-free loopback server:

```sh
export PATH="$HOME/.cargo/bin:$PATH" CARGO_BUILD_JOBS=2
cargo build --manifest-path daoli-wasm/Cargo.toml \
  -p daoli-core-wasm -p daoli-kernel-wasm -p daoli-stage0-wasm \
  --target wasm32-unknown-unknown --release
/opt/homebrew/Cellar/node/23.11.0/bin/node daoli-wasm/web/copy_wasm.mjs
/opt/homebrew/Cellar/node/23.11.0/bin/node daoli-wasm/web/serve_local.mjs
```

To enable **Stage 2 (Self-Hosted 文)**, run the bootstrap harness after the Rust
build and before `copy_wasm.mjs`. The copy step includes the compiler from
`target/phase4b/wen-stage2.wasm` when available. Select the compiler on the
Live compiler tab. Stage 2 compiles executable 文 text to MVP or native tail-call WASM and reports
its ANF effects. The finite closure example runs with either compiler.

```sh
/opt/homebrew/Cellar/node/23.11.0/bin/node daoli-wasm/tests/test_bootstrap_phase4b.mjs
```

Open `http://127.0.0.1:8787`. All assets, fonts and WASM execute locally; there
are no npm packages, CDN requests or bundlers. HTTP is needed for ES module
workers, so opening `index.html` with `file://` is not sufficient.

The tabs cover the Step 4 logical Tri-Surface interface; finite Modal
refutations with actual independent-kernel certificate replay and Lean export;
PRC3 audits; Target C/FB4 observations; and Stage 0 compilation/execution.
The referee operation selector accepts a full PRC3 audit request. A PRC3 verdict
is displayed separately from a kernel-checked Modal certificate; arbitrary
projection audits are not silently reinterpreted as logical certificates.

The worker can be stopped and is automatically replaced after 30 seconds.
Ctrl/Cmd+Enter runs the current request. Source text remains in memory only.

`createHandler(readBytes)` is the same handler used by the browser and the
headless Node suite. It accepts `runtimeInput` (bytes or a UTF-8 string) and
`op` for executing a three-argument compiled entry. The core and kernel are
separate WebAssembly instances. `copy_wasm.mjs` validates zero imports before
copying and records hashes in the ignored `dist/manifest.json`.

`audit-example.json` is PA01 from the frozen PRC3 projection audit corpus
(`prc3-projection-audit/experiments/guarded-alignment-runtime/guarded_alignment/projection_audit_golden_v1.json`),
with expected-output fields removed. It is an example input, not a runtime oracle.

See [the executable language reference](../LANGUAGE.md) for Stage 0 syntax,
limits, integer semantics and the separation from logical proof admission.
