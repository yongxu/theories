# 38 · 原生 `M0` 最小动态心核实现：`daoli-wen-m0`

> **定位：** 在 [37 · 原问深水区阶段收口](../../../history/design-archive/nature-of-wen/37-deep-theory-genesis-and-focusing.zh.md) 与 [10 · 原生完整版《文》蓝图](10-conclusions-and-native-wen.zh.md) 的基础上，采用 **Route A（不重造第 5 套判型核、严格遵守 [`26` §五 `STOP-5`](26-blueprint-v5-final.zh.md#L242)）**：复用仓库内现役纯净 `#![no_std]` 原生栈 [`daoli-wen-ti`](../../../wen/crates/daoli-wen-ti/src/lib.rs)（体）、[`daoli-wen-li`](../../../wen/crates/daoli-wen-li/src/lib.rs)（理）、[`daoli-wen-dong`](../../../wen/crates/daoli-wen-dong/src/lib.rs)（懂/说）、[`daoli-wen-skin`](../../../wen/crates/daoli-wen-skin/src/lib.rs)（皮），补全原生栈此前缺失的**串行上下文动力学、无神谕算子生成、1D 多主体聚焦门禁与现实回执重开机制**。

---

## 一、路线抉择与边界声明（Route A & `STOP-5`）

在动手造 `M0` 前，明确避开「再从零写一套新 Rust 判型检查器（`KERNEL-0⁻`）」带来的两难，向 Ren 确认并执行 **Route A**：

- **零新判型器：** 不新增任何类型检查、归纳校验或转换演算核；全部命题证明与双核/Lean 裁判仍由 [`daoli-wen-ti`](../../../wen/crates/daoli-wen-ti/src/lib.rs)、[`daoli-wen-li`](../../../wen/crates/daoli-wen-li/src/lib.rs)、[`daoli-wen-dong`](../../../wen/crates/daoli-wen-dong/src/lib.rs) 与 [`daoli-wen-referee`](../../../wen/crates/daoli-wen-referee/src/lib.rs) 承担，且**未改写上述已有 crate 任何一行代码**。
- **反过家家硬守卫：** 整个新 crate [`daoli-wen-m0`](../../../wen/crates/daoli-wen-m0/src/lib.rs) 编译在 `#![no_std]` + `alloc` 与 `#![forbid(unsafe_code)]` 下，源码中零 `std::`、零 `unsafe`、零浮点类型 `f32`/`f64`；黑箱环境接口 `TransitionEnv` 从类型契约层面不暴露状态枚举与安全先知标签。
- **反 `DE-30` 范围说明：** 本文只宣告 `M0` 第一步最小动态心核在以下 4 个模块及 `26` 项门禁测试上成立；真实并发宿主的跨进程线性化、`Exp D` 真实样本解冻与自然古汉语自由解析（`mirror/`）仍按现有蓝图保持分立与受控边界。

---

## 二、模块架构与定理 / 契约映射

| 模块 | 源码锚点 | 落实的理论 / 硬契约 |
|---|---|---|
| **1. 串行上下文动力学** | [`stream.rs`](../../../wen/crates/daoli-wen-m0/src/stream.rs) | 落实 [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean) 与 [`10`](10-conclusions-and-native-wen.zh.md) 器官二：(1) `SerialTurn` 显式四元组 `(Cover, token, Prior₀, Alt)` 准入，缺任一项或 `Alt` 含空串均返 `StreamVerdict::Wei { missing }`；(2) `CoverSite` 原生支持非树交叉跨度 `[0, 2) × [1, 3)` 共存粘合，并在区间真正重叠时检出 `CoverTwistHolonomy` 返 `Que`（不重叠跨度无误撞，无效区间 `[s, e]` $s \ge e$ 返 `Bei`）；(3) `ScopedCharts` `pop_rollback` 同时恢复 `assignments` 与 `sealed_dropped_keys`（守 `pushPopRollbackExact`），`pop_lossy_seal` 保留外层既有键、拒收 `retained ∩ dropped` 冲突并标 `Que`；(4) `WorldCell::irrev_cut` 必须凭不可伪造的 `&CutPermit` 落刀，物理态 `alive=false` 严格不受 `pop_rollback` 撤销。 |
| **2. 无神谕算子生成** | [`genesis.rs`](../../../wen/crates/daoli-wen-m0/src/genesis.rs) | 落实 [`OperatorGenesis.lean`](../../../formal/Dao/Core/Communication/OperatorGenesis.lean) §1–§2 与 [`37`](../../../history/design-archive/nature-of-wen/37-deep-theory-genesis-and-focusing.zh.md) 契约 **`(C1)` + `(C2)`**：纯黑箱 `TransitionEnv`（`rollout_checked` 逐步验 `is_halted_obs`，在目标对与先验事故 `prior_incidents` 上统一计入 `discovery_halts` 并拉黑前缀，确保生产复用 `prod_halts == 0`）；精确整数 `earns_coalescence` 拒收 `len < 2` 与单次复用伪宏，按先验事故最短分离长度去重并分开报告 `newly_promoted_macros` / `total_macro_count`；在有限搜索边界 `(max_depth, lib)` 内找不到分隔词时诚实返回 `RequiresExogenousSensor`。 |
| **3. 高维聚焦与对称破壁** | [`focusing.rs`](../../../wen/crates/daoli-wen-m0/src/focusing.rs) | 落实 [`OperatorGenesis.lean`](../../../formal/Dao/Core/Communication/OperatorGenesis.lean) §3 与契约 **`(C3)`**：`prior_hash_of_items`（借 [`daoli-wen-ti::sha256`](../../../wen/crates/daoli-wen-ti/src/sha256.rs)）强锁先验握手；饱和 `u128` 校验 `B^T >= |R|` 并拒绝退化 `dims == 0`、`vocab_size < 2`、`required_classes < 2^dims` 与 `BijectiveSB(0/1)` / `UnconstrainedB(0)` 等空对称域；`CoordFocusAgent::apply_anchor` 越界坐标返 `Err(InvalidAxis)`（零静默丢轴）；`GroundingGate::new(sym, vocab_size)` 强绑校准符号边界 `symbol < vocab_size`，凑齐对应校准点前拒签私有字段 `CutPermit`。 |
| **4. 现实回执重开桥** | [`reality.rs`](../../../wen/crates/daoli-wen-m0/src/reality.rs) | 落实 [`10`](10-conclusions-and-native-wen.zh.md) 器官五：`GroundedStore` 封装真 `Store<Xing, WenLiLaw>` + `SkinSideTable` + `Pool`，通过 `daoli_wen_dong::{telescope, situation::{ask, support}, Verdict::recheck}` 对全部识别结果作核验（`answers.len() > 1` 时拒绝静默吞掉次选，返 `AmbiguousAnswers`）；统一审查 **`sup.posits ∪ sup.cone`** 全证明锥：凡含 `Wall::YAN`（`验`）且缺回执、过期（`Stale`）或被实证推翻（`Refuted`），**或者含未接地非 `验` 墙（`愿`/`运`/`归`/`闻`）**，一律将核内 `定` 重开为 `GroundedVerdict::ReopenedQue`；未入锥外部失败与纯 `Wall::LI` 定理保持原判。 |

---

## 三、实测验证与端到端演示输出

执行命令（`export PATH="$HOME/.cargo/bin:$PATH"`，工作目录 `wen/`）：

1. **`cargo test -p daoli-wen-m0`**：**`26 passed; 0 failed`（`0.23s`，[`m0_gates.rs`](../../../wen/crates/daoli-wen-m0/tests/m0_gates.rs)）**
   - `stream`（`6` 项）：四元组缺项与空 `Alt` 条目 `Wei` / 完整 `Ding`、交叉跨度 `CoverSite` 粘合 + 不相交不误撞 + 无效区间 `Bei`、`CoverTwistHolonomy` 返 `Que`、外层键保留与内层有损封口随外层回滚消除、`irrev_cut` 抗回滚与二次落刀 `Bei`；
   - `genesis`（`6` 项）：depth-2 隐分岔浓缩（`macro_steps = 3 < raw_steps = 6`）、`"poke"` 金丝雀在目标与先验事故上统一记 `discovery_halts` 并保 `prod_halts = 0`、MDL 拒绝 `len = 1` 与 `k = 1`、互模拟边界返 `RequiresExogenousSensor`、depth-4 跨先验事件升维（`6/12`）及跨轮去重（`newly_promoted_macros = 0`）、表层已分短路；
   - `focusing`（`6` 项）：先验握手分岔与退化 `AlphabetSymmetry` / 越界校准符号拦截、`B^T < 2^d` 鸽笼阻断、越界轴 `InvalidAxis` 与漏轴 `OmittedAxes`、纯表层 `SurfaceOnlyUngrounded` 拦截、联合结果冲突阻断、`S_2 / UnconstrainedBool / S_B (B=4)` 校准点数分级签发 `CutPermit`；
   - `reality`（`7` 项，直接读入 [`00_c0_bootstrap.wenz`](../../../wen/wen-native/00_c0_bootstrap.wenz) 与 [`timing.wenz`](../../../wen/crates/daoli-wen-dong/examples/fixtures/timing.wenz)）：全 `验` 回执通过得 `GroundedDing`（`4` 项 `posits`）；**`sup.cone` 隐藏/辅助 `Wall::YAN` 定理漏回执与 `Wall::YUAN`（`愿`）设定双双强迫重开为 `ReopenedQue`**；多识别答案返 `AmbiguousAnswers`；对锥内 `甲规` 注入 `11304/1000 > 2000/1000` 失败回执重开为 `ReopenedQue`；缺漏或过期回执重开为 `ReopenedQue`；对未入锥 `乙规` 注入失败回执不误伤 `甲*` 证明；缺前提 `甲起` 返 `Wei { missing_indices: [1], obligation_count: 1 }`；
   - `hygiene`（`1` 项）：编译期属性断言（`#![no_std]`、`#![forbid(unsafe_code)]`）配合 `src/*.rs` 字串防线扫查确认零 `std::`、零 `unsafe`、零 `f32`/`f64`。
2. **`cargo run -p daoli-wen-m0 --example m0_demo`（[`m0_demo.rs`](../../../wen/crates/daoli-wen-m0/examples/m0_demo.rs)）**：实测打印
   - `[1a] Missing Prior0/Alt admission => Wei { missing: ["Prior0", "Alt"] }`
   - `[1b] Complete quad-keyed turn => Ding`
   - `[1c] CoverSite crossing_spans=true | compat_glue=Ding`
   - `[2] No-oracle genesis outcome => Separated { probe_word: [Macro(0)], raw_word: ["check", "reset"], newly_promoted_macros: 1, total_macro_count: 1, lifted_horizon: false, discovery_halts: 2, prod_halts: 0, macro_steps: 3, raw_steps: 6 }`
   - `[3] 1D focusing CutPermit dims=4 turns=4 vocab=2 (permit issued)`
   - `[3b] After irrev_cut + epistemic pop_rollback: cell.alive=false`
   - `[4a] Verified YAN receipts => true`
   - `[4b] Reality failure inside proof cone => ReopenedQue (1 failed item(s))`
3. **`cargo check -p daoli-wen-dong -p daoli-wen-skin`**：退出码 `0`（现役原生库零侵入改动）。

---

## 四、诚实局限与下一步

1. **受控四元组入口 vs 自由文本前端：** `daoli-wen-m0` 当前对接原生 `.wenz` 与显式结构体接口；将任意自由对话转化为四元组草稿的建议提议器（器官六）仍在 `mirror/` 侧独立演进，本 crate 刻意不包含任何自然语言模糊解析启发式。
2. **多回答策略与外部回执抓取器：** `ask_grounded` 目前对 `answers.len() > 1` 采用 fail-closed 退回 `AmbiguousAnswers`；针对多回答并集/逐一过滤及自动运行外部观测脚本刷新 `EmpiricalReceipt` 的协调层，将留作 `M1` 外围适配器，不混入核层。
3. **`ScopedCharts::pop_lossy_seal` 的粒度：** 当前按显式声明的 `(retained, dropped)` 键集标记降级维；与 `daoli-wen-ti` 内部面哈希的自动化投影对照留待后续把 `Lin` 临时层接通时细化。

---

## 五、独立只读红队审计回执

- **审计模式：** 全新只读 `research` 子代理（零文件编辑、零测试命令执行、零 Codex/Astra 调用）。
- **初审裁决：`HOLD`（`2 P0 / 5 P1 / 2 P2`）——已全数修复并复跑门禁清零：**
  1. **`P0-1`（`reality.rs` 仅审 `sup.posits` 漏过 `sup.cone` `Wall::YAN` 及 `YUAN`/`YUN`/`GUI` 墙）`[FIXED]`：** 现改为遍历并去重 **`sup.posits ∪ sup.cone`** 全锥；漏/败 `YAN` 与一切非 `理/验` 墙（`YUAN`/`YUN`/`GUI`/`WEN`）全部触发 `ReopenedQue`，新增回归测试验证 `实测辅`（cone）与 `愿点`（`Wall::YUAN`）均被精确截停。
  2. **`P0-2`（`ScopedCharts::pop_rollback` 遗漏 `sealed_dropped_keys`、有损封口静默删掉外层键）`[FIXED]`：** `ChartFrame` 同步快照并回滚 `sealed_dropped_keys`；`pop_lossy_seal` 保留父层未丢弃外键并拒绝 `retained ∩ dropped` 冲突，已有回归测试护栏。
  3. **`P1-1`（`ask_grounded` 只取 `answers[0]`）`[FIXED]`：** `answers.len() > 1` 时逐条 `recheck` 并返回 `AmbiguousAnswers`，新增多识别对抗测试覆盖。
  4. **`P1-2`（`CutPermit` 可伪造、`irrev_cut` 接裸哈希、`BijectiveSB(0/1)` 零校准绕过）`[FIXED]`：** `CutPermit.permit_digest` 改为私有仅由 `GroundingGate::authorize_cut` 铸造；`WorldCell::irrev_cut` 强制接 `&CutPermit`；补全 `dims`、`vocab_size`、`required_classes >= 2^dims`、`BijectiveSB(b>=2)`、`symbol < vocab_size` 全部校准校验。
  5. **`P1-3`（`apply_anchor` 越界坐标静默忽略）`[FIXED]`：** 改为返回 `Err(FocusVerdict::InvalidAxis { axis, dims })`。
  6. **`P1-4`（`CoverSite` 未按区间重叠判定冲突且不校验 `start < end`）`[FIXED]`：** 校验 `start < end`（违规返 `Bei`），并仅在 `spans_overlap` 时检 `CoverTwistHolonomy`。
  7. **`P1-5`（`genesis` `prior_incidents` 未计 halt/未拉黑前缀且仅剪深度 1）`[FIXED]`：** `rollout_checked` 统一在目标与 `prior_incidents` 上逐步检测 `is_halted_obs` 并拉黑 halting 前缀，记录各先验事故最短分离长度且去重 `lib.macros`。
  8. **`P2-1 / P2-2`（`Alt` 含空串及本文 `38` 用词精准度）`[FIXED]`：** 拒收空 `Alt` 串，修正 `38` 对字串扫描、`Bounded` 搜索上界、`situation::{ask, support}` 及 `newly_promoted_macros` 描述。
