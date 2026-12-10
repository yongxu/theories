# Unified Wen 3.0 · Dual-Mirror Interactive Guide（双镜交互与离线冷读指南）

本指南提供两条零外网依赖、零 Lean 编译器的本地交互与离线验证入口：
1. **终端 REPL 与 M5 离线冷读验证器：** [`scripts/wen3_repl.mjs`](scripts/wen3_repl.mjs)
2. **离线双镜浏览器工作台：** [`web/serve_local.mjs`](web/serve_local.mjs)（[`web/README.md`](web/README.md)）

This quickstart covers both the zero-dependency terminal REPL / M5 offline cold-read verifier (`scripts/wen3_repl.mjs`) and the local loopback browser workbench (`web/serve_local.mjs`).

---

## 1. Dual-Mirror Verification Pipeline（双镜独立互验链）

Every Unified Wen 3.0 submission passes through the same independent triangle before acceptance:
1. **Elaboration & Independent Goal Framing:** `daoli_elab_wasm.wasm` elaborates source text and emits `DCERT\x01` alongside an independent `daoli-goal` frame (`goal_origin === "daoli-goal"`).
2. **Mirror A — Frozen Rust Kernel v1.1:** `daoli_kernel_wasm.wasm` (`178,251 B`, `0` imports, `0` floats, pinned SHA-256 `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`).
3. **Mirror B — Self-Hosted Classical Wen Kernel:** `wen-kernel.wasm` (`194,449 B`, compiled from [`wen-kernel/bundle.mjs`](history/wen3-archive/wen-kernel/bundle.mjs) via `wen-stage2.wasm`, `WebAssembly.validate === true`, `0` imports, `0` floats).
4. **Parity & Deterministic `op 2` Export:** Both kernels must agree on `op 1` (`root_id`, `stratum`, `sha256`, error code) and produce byte-identical `0`-axiom / `0`-`sorry` Lean 4 source on `op 2` when `stratum === "S1"`.

---

## 2. Terminal REPL & M5 Cold-Read CLI (`scripts/wen3_repl.mjs`)

Run with pinned Node 23 (`--no-maglev`, zero npm packages, zero Lean compiler invocations):

```sh
# 1) Interactive terminal REPL (文3> prompt)
node --no-maglev daoli-wasm/scripts/wen3_repl.mjs

# 2) Elaborate & dual-mirror verify inline Unified Wen 3.0
node --no-maglev daoli-wasm/scripts/wen3_repl.mjs --eval "序。 律 id (A 为 命) (h 为 A) 为 A 证 确 h。"

# 3) Verify an existing Wen becoming/meta module
node --no-maglev daoli-wasm/scripts/wen3_repl.mjs --file daoli-wasm/wen-becoming/验界.wen
node --no-maglev daoli-wasm/scripts/wen3_repl.mjs --file daoli-wasm/wen-meta/层次代数.wen

# 4) Live Dual-Mirror negative tamper demonstration (bad checksum, corrupted goal, truncated cert, swapped valid goal)
node --no-maglev daoli-wasm/scripts/wen3_repl.mjs --tamper-demo

# 5) M5 offline cold-read audit across wen-becoming/ + wen-meta/ + frozen SHA-256 + tamper controls (--json supported)
node --no-maglev daoli-wasm/scripts/wen3_repl.mjs --audit-m5
```

### Interactive REPL Commands（REPL 交互指令）

| Command | Action |
|---|---|
| `:help` | List REPL commands / 显示指令列表 |
| `:examples` | Print built-in Unified Wen 3.0 presets (`identity`, `modus_ponens`, `wall4_layer`) |
| `:preset <name>` | Elaborate & Dual-Mirror verify a built-in preset |
| `:load <path>` | Elaborate & Dual-Mirror verify a `.wen` file from disk |
| `:tamper` | Mutate the latest verified `.dcert`/`goal_dcert` and confirm identical rejection on both kernels |
| `:inspect` | Read-only inventory of [`wen-becoming/`](history/wen3-archive/wen-becoming/验界.wen) and [`wen-meta/`](history/wen3-archive/wen-meta/层次代数.wen) |
| `:audit` | Run the full offline M5 cold-read suite (`--audit-m5`) |
| `:boundaries` | Display Rule 2, `验 ⊭`, `独 ⊭`, and WASM memory-budget limits |
| `:quit` | Exit REPL |

---

## 3. Offline Dual-Mirror Browser Workbench (`web/serve_local.mjs`)

To launch the local browser workbench under strict offline CSP (`default-src 'self'`, zero CDN/npm/network calls):

```sh
node --no-maglev daoli-wasm/web/copy_wasm.mjs
node --no-maglev daoli-wasm/web/serve_local.mjs
# Open http://127.0.0.1:8787 (override port with PORT=8790 if needed)
```

In the browser workbench, [`web/serve_local.mjs`](web/serve_local.mjs) serves all static assets and WASM modules locally from `127.0.0.1` (`daoli_kernel_wasm.wasm`, `daoli_elab_wasm.wasm`, `daoli_core_wasm.wasm`, `daoli_smt_wasm.wasm`, `daoli_stage0_wasm.wasm`, `daoli_cgg_wasm.wasm`, and `wen-stage2.wasm` / `wen-kernel.wasm` when copied by [`web/copy_wasm.mjs`](web/copy_wasm.mjs)).

---

## 4. Automated Test & Honest Boundaries（测试与诚实边界）

Run the headless REPL + cold-read test suite:

```sh
node --no-maglev daoli-wasm/tests/test_wen3_repl.mjs
```

**Explicit Boundaries（不可越之界）：**
- **`NEVER_CERTIFIED_BY_FINITE_LOGS`（模世之界 `验 ⊭`）：** Kernel verification and finite offline tests check only the lowered formal term inside `DCERT\x01`; they never certify empirical reality or guarantee unbounded safety of an external system.
- **`独 ⊭`（律义之界）：** Purely dynamical / structural theorems never entail an evaluative orientation or normative choice (`ParamIndep.not_entails`).
- **WASM Memory Ceilings (`E-LIMIT:MEMORY_BUDGET`)：** Frozen `daoli_kernel_wasm.wasm` enforces a `16 MiB` heap ceiling and `daoli_elab_wasm.wasm` enforces a `128 MiB` arena ceiling; oversized inputs return explicit `E-LIMIT:MEMORY_BUDGET` errors rather than silently truncating.
