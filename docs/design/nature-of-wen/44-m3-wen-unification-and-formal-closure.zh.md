# 44 · 原生《文》M3 实装、`30/30` 跨核桥、Phase C-1 减负与形式化深水区收口

> **日期：** 2026-12-18  
> **定位：** 接续 [`43`](43-m2-workbench-prw-kit-and-rri3.zh.md)，通过 7 路独立 `share` 工作区并行推进并由双路只读对抗审阅（`0 P0 / 0 P1`）签收后，线性合入 `main` 并完成公共注册、Rust↔Python 实机联跑与总账同步。全轮零 GPU、零人工虚构计时（[`prw_phi_ledger.jsonl`](prw_phi_ledger.jsonl) 保持 `0` 字节）。

---

## 一、七路并行落地与实机合流成果

1. **最后 3 座 `stable_list` 跨核桥补齐（`20/23 → 23/23`，`27 → 30` 桥，[`wen/bridges/README.md`](../../../wen/bridges/README.md)）：**
   - 新增 [`ParamIndepNotEntails.lean`](../../../wen/bridges/ParamIndepNotEntails.lean)（`独不推义` ↔ `ParamIndep.notEntails`）、[`UnfoldsNeverReturns.lean`](../../../wen/bridges/UnfoldsNeverReturns.lean)（`展不归` ↔ `Unfolds.neverReturns`）与 [`MinimalCausalQuotientUniversal.lean`](../../../wen/bridges/MinimalCausalQuotientUniversal.lean)（`极小因果商` ↔ `minimalCausalQuotientUniversal`）；
   - 全部 `#[]` 零公理且通过 `WenBridges.Guard.run`（零 `Dao.*` 定理依赖），同步更新 [`stable_list.json`](../../../wen/bridges/stable_list.json)、[`bridges_ledger.json`](../../../wen/spec/bridges_ledger.json)（`3` verified / `6` usage differs / `19` grade c instance / `2` grade c weakening）与 [`mirror/receipt_adapters.py`](../../../mirror/verifiers/receipt_adapters/__init__.py) / [`test_thermometer.py`](../../../mirror/tests/test_thermometer.py)；`verify_bridges.py --check --no-regen` 实测 `30` 桥 `17` 份 `Dao` 源码全绿。
2. **Phase C-1：`daoli-wen4-exec` 主线降级与原生栈晋升（[`30-wen4-vs-v5-disposition.zh.md`](30-wen4-vs-v5-disposition.zh.md)）：**
   - [`.github/workflows/ci.yml`](../../../.github/workflows/ci.yml) 将 `daoli-wen-m0` 纳入主门并移除已由 `daoli-verdict-wasm` 取代的强依赖 `daoli-wen4-exec` / `wen4_compiler_stage2.wasm` 构建步；[`run_wen4_all.mjs`](../../../wen/tests/run_wen4_all.mjs) 新增 `cargo-test-daoli-wen-m0-and-verdict` 并将旧 `daoli-wen4-exec` 3 项步骤移入显式 `--with-legacy-wen4-exec`；同步更新 [`mirror/README.md`](../../../mirror/README.md) 与 [`wen/web/README.md`](../../../wen/web/README.md)，零断链、零遗漏 `gate_oracles.json` 守卫（余留 `daoli-wen4-elab` `(C-2)` 耦合留待后续退役）。
3. **原生《文》M3 内核引擎（[`wen/crates/daoli-wen-m0/`](../../../wen/crates/daoli-wen-m0/src/lib.rs)）：**
   - 新增 `#![no_std]` + `alloc` + `#![forbid(unsafe_code)]` 模块 [`governance.rs`](../../../wen/crates/daoli-wen-m0/src/governance.rs)（`m0-governance/v1`），完整镜像 [`SovereignGovernance.lean`](../../../formal/Dao/Alignment/Governance/GovState.lean) 的时钟免疫、带环守卫传递污名 `taint_set ∪ cleared_taints`、单调 `ReconciliationCut`、无条件日落与唯人解除 `HumanReauthorize`、一次性 `attempt_id` 与防重放 `ReceiptToken` 及 `Migrate` 空未决守恒；
   - [`workspace.rs`](../../../wen/crates/daoli-wen-m0/src/workspace.rs) 向后兼容接入 `governance`，[`wen_m0.rs`](../../../wen/crates/daoli-wen-m0/src/bin/wen_m0.rs) 新增 4 条一等子命令：`workspace gov-status`、`workspace gov-step`、`cover-check`（`CoverSite` + `ScopedCharts`）与 `genesis-probe`（黑箱 `discover_operator`）；[`m3_governance_and_cli_gates.rs`](../../../wen/crates/daoli-wen-m0/tests/m3_governance_and_cli_gates.rs) 全部通过。
4. **M3 碰撞提议器、统一工作台与实机集成（[`mirror/m3_proposer.py`](../../../mirror/wen/m3_proposer.py) · [`wen_workbench.py`](../../../mirror/wen/workbench.py) · [`cli.py`](../../../mirror/cli/__init__.py) · [`mcp_server.py`](../../../mirror/mcp_server.py) · [`web_ui.py`](../../../mirror/web_ui.py)）：**
   - `propose_narrowed_evolution` 仅在 `ReopenedQue` + 非空 `failed_items` 时生成受约束窄化 `.wenz` 与 `"m0-evolution-proposal/v1"`（硬锁 `"untrusted_source": true`），并经实时 `wen_m0 evolve` + `daoli-wen-referee` 验真；
   - CLI 新增 `mirror wen {cover-check, genesis-probe, gov-status, gov-step, propose-evolve}`，MCP 扩展至 `10` 工具（新增只读 `mirror_wen_cover_check`），Web UI 新增 `POST /api/wen/cover-check` 与 M3 卡片；[`test_m3_workbench.py`](../../../mirror/tests/test_m3_workbench.py) 含零 mock 实机 `wen_m0` 全回环回归测试。
5. **形式化深水区三大零公理新模块（全严格 `#[]`，`set_option genInjectivity false`，`core-isolated` + `Axioms.lean` 全通过）：**
   - [`Dao.Core.AdaptiveSerialSync`](../../../formal/Dao/Core/Communication/AdaptiveSerialSync.lean)（`180` 声明）：将 `NondetSerialSync` 升至有界自适应多轮 `DialogueTree`、构造 `adaptiveStrictlyBeatsBroadcastWitness`、证出分支时限充要边界与重叠噪声封堵，并通过 `Handoff.Covers` 保持自适应可恢复性；
   - [`Dao.Alignment.EndogenousLockIn`](../../../formal/Dao/Alignment/Theory/EndogenousLockIn.lean)（`132` 声明）：闭合 `Q4` 对称初态双人试验预算反馈锁定（`shockTriggersLockIn`）vs 高噪声/试验上限饱和消解（`highNoiseDissolvesLeadWitness` / `saturatedSearchPreventsLockIn`），嵌入 `CompoundingLockIn` 并以 `FiniteLog.splitPassesBad` 证出胜负计数盲区；
   - [`Dao.Alignment.MultiAgentCoSelection`](../../../formal/Dao/Alignment/Theory/MultiAgentCoSelection.lean)（`302` 声明）：同文件证成 `Q10` 忠实局部放大违约生态底线 vs 有界 co-alignment 与 `独 ⊭`、`Q13` 双重对称不灭 vs 首轮发言人破僵局（`rotatingAdoptFn` 在第 1 步将首轮发言人的符号锁死为双方共识，此后轮换仅切换 `speaker` 标签而不改变 `pair`，并非迭代式无主权协商收敛），以及 `Q15` 稳态「同」胜 vs 变境「和」存双向诚实分离。

---

## 二、聚焦与注册核验实况（合流并公共注册之后实测）

- **`formal/core-isolated`（零 Mathlib）：** `lake build` 通过（`70 jobs`）。
- **`formal`（`Dao.Test.Axioms` 全域扫查）：** `3457 jobs` 全通过——`8735 core, 138 meta, 2055 analysis, 272 learningZero, 496 learningMathlib, 6666 alignmentZero, 417 alignmentMathlib`；`strictZeroModules` 无 `.injEq` 豁免全通过；`formatPillarIndex` `220 [pillar] / 112 [refines]`。
- **跨核桥（30 桥）：** `verify_bridges.py --check --no-regen` 通过（`30/30` 桥、`23/23` `stable_list`、`17` 份 `Dao` 源码）。
- **Mirror 联合全测与 M3 实机回归：** `discover -s mirror/tests` `210 tests — OK`，随后增补 `test_live_rust_m3_cover_genesis_and_governance_roundtrip` 并复验 `33/33 OK`。
- *(其余阶段末全仓验收见主收口汇报实测记录。)*
