# 活文工作台 · Offline Living Wen Workbench

> **纯离线、零导入、零浮点、零遥测的浏览端工作台：照见两段表达的结构同异，运行自托管验证核，改证明证书 1 比特即拒收。**  
> **An offline, zero-import, zero-float, zero-telemetry browser workbench for structural comparison, self-hosted verification, and 1-bit tamper rejection.**

- **Default landing view (`ZH / EN` live toggle):** a calm **3-Screen Living Workbench** designed for direct inspection without specialist jargon.
- **Specialist Audit Workbench (top-right toggle):** preserves all 9 low-level proof, elaboration, SMT, monitoring, live compiler, semantic abduction, and Rosetta tabs behind a single toggle.
- **Two permanent firewalls:** `验 ⊭` (`NEVER_CERTIFIED_BY_FINITE_LOGS`) · `独 ⊭` (`NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`).

---

## 本地运行 · Local Quickstart

On a fresh clone, build the local WebAssembly bundles once from source using the authoritative Dual-WASM bootstrap (matching `.github/workflows/ci.yml`; the frozen micro-kernel `wen/web/dist/daoli_kernel_wasm.wasm` is tracked verbatim in Git and preserved untouched):

```bash
# 1. Build the 7 zero-import/zero-float WASM crates (incl. daoli-seed-wasm) and assemble wen/web/dist/
cargo build --manifest-path wen/Cargo.toml --release --target wasm32-unknown-unknown \
  -p daoli-kernel-wasm -p daoli-core-wasm -p daoli-stage0-wasm \
  -p daoli-elab-wasm -p daoli-smt-wasm -p daoli-cgg-wasm -p daoli-seed-wasm
node --no-maglev wen/web/copy_wasm.mjs

# 2. Emit & verify active Wen 4.0 self-hosted compiler stages (wen4_compiler_stage1/stage2.wasm + wen4_kernel.wasm; stage1 == stage2 == stage3)
cargo run --release --manifest-path wen/crates/daoli-wen4-exec/Cargo.toml --bin emit_wen4_dist
node --no-maglev wen/crates/daoli-wen4-exec/tests/verify_stage2_stage3.mjs

# Optional: rebuild archived Wen 3.0 self-hosted compiler stage2 == stage3 (wen-stage2.wasm, distinct from active Wen 4.0 wen4_compiler_stage2.wasm)
# node --no-maglev wen/tests/test_bootstrap_phase4b.mjs && node --no-maglev wen/web/copy_wasm.mjs
```

Serve `wen/web/` on loopback (`127.0.0.1`, default port `8787`, strict Content-Security-Policy with zero external requests):

```bash
node --no-maglev wen/web/serve_local.mjs
# Open http://127.0.0.1:8787/
# Custom port: PORT=8790 node --no-maglev wen/web/serve_local.mjs
```

Refresh compiled WebAssembly bundles in `wen/web/dist/` after editing `.wen` or Rust crates (`copy_wasm.mjs` preserves an intact tracked frozen micro-kernel `daoli_kernel_wasm.wasm`):

```bash
node --no-maglev wen/web/copy_wasm.mjs
```

---

## 主工作台三屏 · Three Primary Screens

1. **`一 · 问境与同异之镜` (Ask & Compare — Situation Mirror)**  
   Compare two everyday, classical, or technical statements side by side, inspect the guarded situation-operator refinement verdict (`OPERATOR_ISOMORPHIC`, `SAME_CORE_SHIFTED_HORIZON`, `STRICT_REFINEMENT`, `FIBER_SPLIT_HOMONYM`, `CO_INSTANTIATES_LAW`, or `OPEN_LOCUS`), toggle horizon premises live, and verify 1-bit tamper rejection directly in the browser.
2. **`二 · 自证之经` (Self-Verifying Canon)**  
   Inspect the six open, data-driven parent laws (`观盲`, `存耗`, `合阻`, `展开`, `缝环`, `验界`), verify the self-hosted zero-import/zero-float `wen-sitop.wasm` module, and cross-check proof certificates against the frozen micro-kernel `daoli_kernel_wasm.wasm`.
3. **`三 · 立言 · 实证 · 敞镜` (Orientation, Empirical Record & Open Mirror)**  
   Connects the formal workbench directly to the open normative stance ([`../../THEWAY.md`](../../THEWAY.md)), empirical record, and daily human–AI mirror ([`../../mirror/README.md`](../../mirror/README.md)).

### Specialist Audit Workbench (`专业审计模式 / Audit Workbench`)

Click the top-right toggle to inspect all 9 specialist tabs:
`证 · Prove` · `文 · Three surfaces` · `公 · Dual referee` · `索 · Symbolic SMT` · `监 · Observe & refute` · `行 · Live compiler` · `语 · Semantic CGG` · `镜 · 文言反推` · `典 · Rosetta & Kernel`.

### Zero-Story `04c` Seed Workbench ([`seed_workbench.html`](seed_workbench.html)) & Wen 4.0 Workbench ([`wen4_workbench.html`](wen4_workbench.html))

Coexists cleanly alongside the default 3-Screen Living Workbench (`index.html` / `living_workbench.mjs` untouched). Served at `http://127.0.0.1:8787/seed_workbench.html` under the same strict zero-external-URL CSP (`0` `innerHTML`, `0` inline styles, `0` hardcoded story rules), powered by `daoli_seed_wasm.wasm` (`277,600 B`, `0` imports, `0` floats, `canon_version: "04c-first-principles"` — refreshed by `node --no-maglev wen/web/copy_wasm.mjs` while keeping frozen `daoli_kernel_wasm.wasm` untouched), and paired with [`../bridge/seed_bridge.py`](../bridge/seed_bridge.py) (`205` LOC), `0`-TCB exact-`Fraction` replayer [`../referee-py/wen_witness_replay.py`](../referee-py/wen_witness_replay.py) (`197` LOC), and standalone `0`-axiom proof [`../proofs/SeedMachineSoundness.lean`](../proofs/SeedMachineSoundness.lean) (`72` theorems, `282/282` `[]`). Bracketless Wen 4.0 inspection is served alongside at [`wen4_workbench.html`](wen4_workbench.html).

### 诚实双账本 · Honest Statement-Fidelity & Execution Ledgers

Wen 4.0 tracks what the kernel and execution compiler actually verify vs. what remains unformalised or silently dropped in two live machine-generated ledgers:

- **Statement fidelity ([`../spec/statement_fidelity_ledger.json`](../spec/statement_fidelity_ledger.json)):** All 6 `wen4-kernel/` (`75` routines) and 6 `wen4-compiler/` (`141` routines) modules parse cleanly with **`0/6` syntax failures** (`daoli-wen4-elab`). Across the full checked corpus, **`84` theorems** are honestly typed (`checks_the_written_sentence`), while **`172` statements remain unformalised** (`148` skeletons + `24` templates) and stay explicitly tracked rather than inflated.
- **Execution drops & live WASM budget witnesses ([`../spec/exec_noop_ledger.json`](../spec/exec_noop_ledger.json)):** Repairs to `daoli-wen4-exec` (`求…为…`, call-statements, and `若…即返…`) reduced silent `立运曰` drops from **`458` to `434`** (`wen4-kernel`: `37.37% → 34.12%`, `260/762` clauses; `wen4-compiler`: `174/3230` = `5.39%`). Live 6-file `wen4-kernel/` WASM32 behavioral trace tests ([`../crates/daoli-wen4-exec/tests/kernel_clause_trace.rs`](../crates/daoli-wen4-exec/tests/kernel_clause_trace.rs)) verify visit-budget, depth-budget, and step-budget enforcement (`核层阶.wen4`, `核施域.wen4`, `核项归约.wen4`), while the remaining **`34.12%` kernel drops** stay openly recorded in the ledger.

---

## 离线无头验证 · Headless Verification Suites

Run from the repository root (`EXACT_LEAN=0` keeps Lean out of the loop):

```bash
# Archived Wen 3.0 stage2 == stage3 (wen-stage2.wasm) & wen-sitop.wasm zero-import/zero-float ABI
EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O wen/history/wen3-archive/wen-sitop/verify_wen_sitop.py
node --no-maglev wen/tests/test_wen_sitop_wasm.mjs

# Active Wen 4.0 self-hosted compiler fixed point (wen4_compiler_stage2.wasm == stage3)
node --no-maglev wen/crates/daoli-wen4-exec/tests/verify_stage2_stage3.mjs

# Unified Situation Mirror CLI (26 golden vectors + 6 tamper controls)
node --no-maglev wen/scripts/sitop_cli.mjs demo --engine wen-sitop
node --no-maglev wen/scripts/sitop_cli.mjs tamper-check --engine wen-sitop
node --no-maglev wen/tests/test_sitop_cli.mjs

# All 5 browser/worker E2E suites (3-screen Living Workbench + 9 specialist audit tabs)
node --no-maglev wen/tests/test_web_ide_living_v1.mjs
node --no-maglev wen/tests/test_web_ide_v1.mjs
node --no-maglev wen/tests/test_web_ide_v2.mjs
node --no-maglev wen/tests/test_web_ide_wen3.mjs
node --no-maglev wen/tests/test_web_ide_wenli_abduce.mjs
# Converged 04c-first-principles Seed Engine 7-Gate, 12/12 blind holdout, Seed Workbench & Python bridge/replayer suites
cargo test --manifest-path wen/Cargo.toml -p daoli-seed
cargo test --manifest-path wen/crates/daoli-wen4-exec/Cargo.toml --test kernel_clause_trace
node --no-maglev wen/tests/run_wen4_all.mjs --only m6-zero-western-gate
node --no-maglev wen/tests/test_seed_engine_7gates.mjs --require-wasm
node --no-maglev wen/tests/test_gate7_holdout.mjs
node --no-maglev wen/tests/test_seed_workbench.mjs
PYTHONDONTWRITEBYTECODE=1 python3 -B -O wen/bridge/test_seed_bridge_and_replayer.py
```

A kernel check verifies the lowered formal term only; it never certifies the open world (`验 ⊭`), and dynamics never entail a normative choice (`独 ⊭`).

See also: [Root Overview](../../README.md) · [Full-Picture Docs Map](../../docs/README.md) · [Alignment Ledger](../../docs/LOOP.md) · [Lean Bridges](../bridges/README.md) · [Language Guide](../LANGUAGE.md) · [Golden Vectors](../spec/wenli_sitop_golden_v1.json) · [Open Mirror](../../mirror/README.md) · [Living Essay](../../docs/LIVING-SEED.zh.md) · [Open Normative Stance](../../THEWAY.md)
