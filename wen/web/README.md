# 道理统一工作台 · Unified Offline Living Wen Workbench

> **纯离线、零导入、零浮点、零遥测的浏览端工作台：以统一的 `.gwen` 原生写作面直连单核 `daoli-wen-ti` / `daoli-wen-li`、`daoli-wen-dong` 与运行时隔墙门禁，绝不在 JS 中伪造通过。**  
> **An offline, zero-import, zero-float, zero-telemetry browser workbench over the single native kernel (`daoli-wen-ti` / `daoli-wen-li`), `daoli-wen-dong`, and `.gwen` authoring — zero JS-forged verdicts.**

- **Primary entry — Unified Offline 4-View Workbench ([`workbench.html`](workbench.html)):**
  - **一 · 文 Author & Compare:** compiles `.gwen` (General Wen) and runs G2 bundle drift comparison and G7 definition comparison (`daoli_wen_native_wasm` Ops 1 / 2 / 3).
  - **二 · 懂 Understand & Shift:** accepts `.gwen` authoring input (and compatibility `.wenz` IR) for telescope extraction, `shift::drop_entry`, and kernel-rechecked witness verification (`daoli_wen_native_wasm` Op 4).
  - **三 · 隔 Runtime AirGap:** invokes `daoli_verdict_wasm` (Mirror Lock A, `WireNodeCert`) and `daoli_seed_wasm` (Mirror Lock B) directly; missing local `.wasm` artifacts explicitly report `未`.
  - **四 · 镜 Receipt Inspector:** verifies `CheckedReceipt` / `TypedReceiptAuditResult` / `StatementReviewReceipt` structures with offline WebCrypto SHA-256, keeping `proof_object_status` and `statement_fidelity_status` orthogonal.
  - Includes a read-only drawer linking all **12 frozen single-topic specimen pages** untouched.
- **Two permanent firewalls:** `验 ⊭` (`NEVER_CERTIFIED_BY_FINITE_LOGS`) · `独 ⊭` (`NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`).

---

## 本地运行与快速开始 · Local Quickstart (`workbench.html`)

Build the local native WASM bundle (plus optional Mirror Lock A/B bundles for View 3 `隔`):

```bash
# Primary native workbench kernel (Ops 0..4, incl. .gwen in 文 and 懂 views)
cargo build --manifest-path wen/Cargo.toml -p daoli-wen-native-wasm \
  --release --target wasm32-unknown-unknown

# Optional View 3 (隔) WASM kernels (Lock A & Lock B)
cargo build --manifest-path wen/Cargo.toml --release --target wasm32-unknown-unknown \
  -p daoli-verdict-wasm -p daoli-seed-wasm

# Test native M2/M3 engine (daoli-wen-m0), native-wasm, and Lock A micro-kernel
cargo test --manifest-path wen/Cargo.toml -p daoli-wen-m0 -p daoli-wen-native-wasm -p daoli-verdict-wasm
```

Serve `wen/web/` on loopback (`127.0.0.1`, default port `8787`, strict Content-Security-Policy with zero external requests):

```bash
node --no-maglev wen/web/serve_local.mjs
# Open primary workbench: http://127.0.0.1:8787/workbench.html
# Custom port: PORT=8790 node --no-maglev wen/web/serve_local.mjs
```

To also refresh the legacy/compatibility WASM bundles tracked in `wen/web/dist/` (keeping the frozen micro-kernel `daoli_kernel_wasm.wasm` untouched):

```bash
cargo build --manifest-path wen/Cargo.toml --release --target wasm32-unknown-unknown \
  -p daoli-kernel-wasm -p daoli-core-wasm -p daoli-stage0-wasm \
  -p daoli-elab-wasm -p daoli-smt-wasm -p daoli-cgg-wasm -p daoli-seed-wasm -p daoli-verdict-wasm \
  -p daoli-wen-native-wasm
node --no-maglev wen/web/copy_wasm.mjs
```

---

## Legacy Workbenches & Frozen Specimens

These pages remain served verbatim for provenance, demos, and compatibility testing. They are **not** the primary authoring entry (`workbench.html` is).

### Legacy Workbenches (3)

- **[`index.html`](index.html)** — Legacy 3-Screen Living Workbench (`一 · 问境与同异之镜`, `二 · 自证之经`, `三 · 立言 · 实证 · 敞镜`) plus the 9-tab Specialist Audit Workbench toggle (backed by the frozen v1 dual-referee kernel `daoli_kernel_wasm.wasm` and legacy v1/Wen 3.0 WASM modules).
- **[`seed_workbench.html`](seed_workbench.html)** — Zero-story `04c` Seed Workbench powered by `daoli_seed_wasm.wasm` (`0` imports, `0` floats, `0` `innerHTML`), paired with [`../bridge/seed_bridge.py`](../bridge/seed_bridge.py), exact-`Fraction` replayer [`../referee-py/wen_witness_replay.py`](../referee-py/wen_witness_replay.py), and standalone zero-axiom proof [`../proofs/SeedMachineSoundness.lean`](../proofs/SeedMachineSoundness.lean).
- **[`wen4_workbench.html`](wen4_workbench.html)** — Legacy offline Wen 4.0 four-pane workbench (`daoli_seed_wasm.wasm` / `daoli_kernel_v2_wasm.wasm` preview, read-only 91-glyph Kangxi radical lens `/spec/kangxi_214_operators.json`, and C08/C09 countdown preview below).

<a id="countdown-preview"></a>
### Countdown Preview in Legacy `wen4_workbench.html`

打开[运轨预览](http://127.0.0.1:8787/wen4_workbench.html)，选「运·算器历步」，输入 10 和 2。现储从 10 到 8、6、4、2，最后一步返回 4。预览步数改为 4 时应暂停，改为 5 时才见返回值。换「运·更相减损运」，48、18、32 返回 6。把「返左器」改为「返零」，应明确拒绝预览。程序的限燃耗尽可能返回「缺」，预览步数用尽只表示还没看完。

纯 JavaScript 只认这两份原例。Seed 另能识别限定格式的改名，内部缩进也参与识别。旧二进制缺少程序说明时请在仓库根重新构建，刷新页面。[接口与证明范围](../README.md#countdown)。

```sh
cargo build --locked --manifest-path wen/Cargo.toml -p daoli-seed-wasm --release --target wasm32-unknown-unknown
cp wen/target/wasm32-unknown-unknown/release/daoli_seed_wasm.wasm wen/web/dist/
```

### Frozen Stage-0 Single-Topic Specimen Pages (12)

All 12 standalone specimen pages are preserved read-only and linked from the `专题标本 (12)` drawer in [`workbench.html`](workbench.html):

| Specimen Page | Topic | Companion Notes / Replay |
|---|---|---|
| [`reading.html`](reading.html) | 门牌与读法（可编辑读表、`只要`/`只有`、次序对照） | [`../../docs/design/REASON-IN-USE.zh.md#try`](../../docs/design/REASON-IN-USE.zh.md#try) · [`../examples/in-use/README.md#claim`](../examples/in-use/README.md#claim) · [`../examples/in-use/README.md#order`](../examples/in-use/README.md#order) · `python3 -B -m mirror reading --input-json wen/web/reading-doors.json` · [ReadingFromWen](../bridges/README.md) |
| [`revision.html`](revision.html) | 复核与交接（暂缓、旧票、交接记录、`brake`） | [`../../docs/design/CONCERN-AND-REVISION.zh.md#pause`](../../docs/design/CONCERN-AND-REVISION.zh.md#pause) · [`#review-continuation`](../../docs/design/CONCERN-AND-REVISION.zh.md#review-continuation) · [`#keep-choices`](../../docs/design/CONCERN-AND-REVISION.zh.md#keep-choices) · [`#before-verdict`](../../docs/design/CONCERN-AND-REVISION.zh.md#before-verdict) |
| [`use.html`](use.html) | 使用前复核（真实引文移位、删去反例） | [`../../docs/design/CONCERN-AND-REVISION.zh.md#at-use`](../../docs/design/CONCERN-AND-REVISION.zh.md#at-use) |
| [`citations.html`](citations.html) | 原问引文（旧行号与新版摘录） | [`../../docs/design/CONCERN-AND-REVISION.zh.md#named-citations`](../../docs/design/CONCERN-AND-REVISION.zh.md#named-citations) |
| [`write.html`](write.html) | 起笔（录音室 `?example=studio` 与取书 `?example=library#ask`） | [`../examples/in-use/README.md#writing`](../examples/in-use/README.md#writing) · [`../examples/in-use/README.md#ask`](../examples/in-use/README.md#ask) |
| [`method.html`](method.html) | 一名两用（跨场景复用问法） | [`../examples/in-use/README.md#method`](../examples/in-use/README.md#method) |
| [`reason.html`](reason.html) | 从记录认理（无预设问法反推） | [`../examples/in-use/README.md#discovery`](../examples/in-use/README.md#discovery) |
| [`trace.html`](trace.html) | 缺的那一问（同前缀分歧定位） | [`../examples/in-use/README.md#distinction`](../examples/in-use/README.md#distinction) |
| [`words.html`](words.html) | 名与实（多义词分辨与反例下载） | [`../examples/in-use/README.md#words`](../examples/in-use/README.md#words) |
| [`letters.html`](letters.html) | 用字写字（由旧词造新字） | [`../examples/in-use/README.md#letters`](../examples/in-use/README.md#letters) |
| [`across.html`](across.html) | 同字异用（跨载体迁移检验） | [`../examples/in-use/README.md#across`](../examples/in-use/README.md#across) |
| [`art.html`](art.html) | 一义数书（已归档：`carry` / `reading` / `rules` / `make` / `order`） | [`../history/wen-skin-art-archive/ART.zh.md`](../history/wen-skin-art-archive/ART.zh.md) |

### Honest Ledgers & Phase C-1..C-4 Archival Notes

- **Native M2/M3 engine & Lock A decoupling:** [`daoli-wen-m0`](../crates/daoli-wen-m0/src/lib.rs) is promoted in CI and `run_wen4_all.mjs`, while [`daoli-verdict-wasm`](../crates/daoli-verdict-wasm/src/lib.rs) decouples `mirror/wen4_bridge.py` Lock A from archived `(C)` `daoli-wen4-exec`. Archived crates and sources (`daoli-wen4-exec`, `wen4-kernel/`, `wen4-compiler/`, `daoli-wen4-elab`, `daoli-wen-port`, `wen4-li/`, `wen4-meta/`, `wen4-seed-spec/`) live under [`../history/wen4-archive/`](../history/wen4-archive/README.md).
- **Statement fidelity ([`../spec/statement_fidelity_ledger.json`](../spec/statement_fidelity_ledger.json)):** Across the checked Wen 4.0 corpus, **`84` theorems** are honestly typed (`checks_the_written_sentence`), while **`172` statements remain unformalised** (`148` skeletons + `24` templates).
- **Execution drops ([`../spec/exec_noop_ledger.json`](../spec/exec_noop_ledger.json)):** Historical `(C)` `daoli-wen4-exec` silent `立运曰` drops (`368 / 4,038` = `9.11%`, `482` zero-fallback reads) remain openly recorded in the frozen ledger.

---

## 离线无头验证 · Headless Verification Suites

Run focused checks from the repository root (`EXACT_LEAN=0` keeps Lean out of the loop):

```bash
# Native M2/M3 engine, native WASM host & decoupled Lock A micro-kernel
cargo test --manifest-path wen/Cargo.toml -p daoli-wen-m0 -p daoli-wen-native-wasm -p daoli-verdict-wasm
node --no-maglev wen/tests/run_wen4_all.mjs --only cargo-test-daoli-wen-m0-and-verdict

# Legacy browser/worker E2E suites (index.html 3-screen + 9 specialist audit tabs)
node --no-maglev wen/tests/test_web_ide_living_v1.mjs
node --no-maglev wen/tests/test_web_ide_v1.mjs
node --no-maglev wen/tests/test_web_ide_v2.mjs
node --no-maglev wen/tests/test_web_ide_wen3.mjs
node --no-maglev wen/tests/test_web_ide_wenli_abduce.mjs

# Legacy Seed Engine & Workbench suites
cargo test --manifest-path wen/Cargo.toml -p daoli-seed
node --no-maglev wen/tests/test_seed_engine_7gates.mjs --require-wasm
node --no-maglev wen/tests/test_gate7_holdout.mjs
node --no-maglev wen/tests/test_seed_workbench.mjs
PYTHONDONTWRITEBYTECODE=1 python3 -B -O wen/bridge/test_seed_bridge_and_replayer.py

# Archived Wen 3.0 ABI & Situation Mirror CLI
EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O wen/history/wen3-archive/wen-sitop/verify_wen_sitop.py
node --no-maglev wen/tests/test_wen_sitop_wasm.mjs
node --no-maglev wen/scripts/sitop_cli.mjs demo --engine wen-sitop
node --no-maglev wen/scripts/sitop_cli.mjs tamper-check --engine wen-sitop
node --no-maglev wen/tests/test_sitop_cli.mjs
```

A kernel check verifies the lowered formal term only; it never certifies the open world (`验 ⊭`), and dynamics never entail a normative choice (`独 ⊭`).

See also: [Wen Stack Overview](../README.md) · [Root Overview](../../README.md) · [Full-Picture Docs Map](../../docs/README.md) · [Alignment Ledger](../../docs/LOOP.md) · [Lean Bridges](../bridges/README.md) · [Language Guide](../LANGUAGE.md) · [Golden Vectors](../spec/wenli_sitop_golden_v1.json) · [Open Mirror](../../mirror/README.md) · [Living Essay](../../docs/LIVING-SEED.zh.md) · [Open Normative Stance](../../THEWAY.md)
