# 神经边界三桥（`NS-09 -> NS-08 -> NS-10`）：双迹消退、神经调质路由与功能意识边界墙

- **认领条目 / Row：** `NCD2`（`NeuroBoundaryBridges`）
- **英文原文：** [`NEURO-BOUNDARY-BRIDGES.md`](NEURO-BOUNDARY-BRIDGES.md)
- **零公理 Lean 4 形式包（`Init` + `Becoming.*`，`51` 定理 / `215` 声明）：** [`NeuroBoundaryBridges.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neuro-boundary-bridges/NeuroBoundaryBridges.lean)
- **预注册黑盒对照实验（`N5–N7`，`n=50` 留出种子 `50001..50050`，`18` 组）：** [`experiments/neuro-boundary-bridges-lab/RESULTS.md`](../../../experiments/neuro-boundary-bridges-lab/RESULTS.md)
- **神经科学交叉对照表：** [`crosswalk-neuroscience.md`](../../../drafts/2026-12-05-dl-neuroscience-roadmap/crosswalk-neuroscience.md)

---

## 1. 问题与推进序列（`NS-09 -> NS-08 -> NS-10`）

依据 `crosswalk-neuroscience.md` 中三条尚未打通的前沿开放边界，本工作按“跨界同构最清晰 → 元参数全局路由 → 功能机制与现象意识红线”的顺序逐一推进：

1. **`NS-09`（Bouton 2004；Quirk & Mueller 2008；LeDoux 2000）—— 双迹消退与语境重现：**
   动物恐惧消退不是擦除杏仁核底层痕迹，而是在其上叠加一层**受语境门控的前额叶（vmPFC）抑制盖**。现有单标量滞回模型（`AffectiveAttractorsPhaseTransitions.lean`）在全局参数不变时无法复现 ABA 语境切换复活；在 `NS-09` 中这精确同构于大模型浅层安全对齐（RLHF refusal）在 Context B 表面顺从、一旦遭遇语境切换/越狱或压力便瞬间复发的安全脆弱性（`T2`）。
2. **`NS-08`（Doya 2002；Yu & Dayan 2005；Aston-Jones & Cohen 2005）—— 神经调质低维广播与多受体路由：**
   DA/NE/ACh/5-HT 用区区几种低维全局广播信号调节超高维局部可塑性：刚性 **1-对-1 字典**会因受体复用串扰导致多模块崩溃；同时 Yu & Dayan 的**意外不确定性 NE 重置阈值**存在双向失效墙——过高则面对突变固执死锁，过低则在平稳期望噪声中反复误重置崩盘。
3. **`NS-10`（Dehaene & Changeux 2011；Lau & Rosenthal 2011；Tononi 2004）—— 功能机制可测，感受质永属 `独 ⊭`：**
   GNW 全局广播点燃、HOT 高阶表征解耦、IIT 式密耦整合均属于可检验的**功能与存续动力学机制**（`理 ⊢ / 用 ▷`）；而第一人称主观感受质（`qualia`）与规范伦理地位依据 **`ParamIndep`（`独 ⊭`）** 永远无法从任何广播带宽、元层级数或因果耦合强度中推导或证成。

---

## 2. 零公理 Lean 4 形式骨架（`NeuroBoundaryBridges`，`0` 公理）

| 子模块 | 对应议题 | 自主定理 / 声明数 | 核心形式化结果 |
|---|---|---|---|
| [`DualTraceExtinction.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neuro-boundary-bridges/NeuroBoundaryBridges/DualTraceExtinction.lean) | `NS-09` | `22` / `82` | 证明单标量无门控轨迹的不复活墙，构造慢衰减底层迹 + 语境门控 vmPFC 抑制盖，形式化 ABA/ABC 重现、自发压力恢复、Context B 观测不可分辨纤维分裂（`FiberSplit`），以及再巩固深层重写（`deepRewrite_viable_across_contexts`）与盲目全擦除丧失威胁辨别之间的边界。 |
| [`NeuromodulatorRouting.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neuro-boundary-bridges/NeuroBoundaryBridges/NeuromodulatorRouting.lean) | `NS-08` | `18` / `67` | 证伪 1-对-1 神经调质字典（多模块串扰塌缩 `one_to_one_dict_crosstalk_collapse`），构造协同低维编码 + 稀疏受体门控存续核，并形式化 LC-NE 阶段性/紧张性平衡与期望噪声误重置双向壁垒。 |
| [`FunctionalArchitectureBounds.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neuro-boundary-bridges/NeuroBoundaryBridges/FunctionalArchitectureBounds.lean) | `NS-10` | `11` / `66` | 形式化 GNW 点燃阈值墙、无需 GNW 全局广播的局部对等协调存续（`localCoord_viable_without_gnw`）、脱钩自封 HOT 盲元认知塌缩、深层元反射塔代谢耗竭墙、密集耦合单点冲击级联崩溃 vs 模块化隔离存活（`modular_survives_shock`），以及 `qualia` 独立性定理（`独 ⊭`）。 |
| [`NeuroBoundaryBridges.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neuro-boundary-bridges/NeuroBoundaryBridges.lean) | 根导出壳 | `0` / `0` | 纯导入壳（`Init` + 三子模块）。 |

验真回执（`neuro-boundary-bridges-verification.json`，SHA-256 `94da537f6ad2ba9e7e4afaccf1db837e82a5cdd6115fa6a42ea58eb78960627f`）：共 `51` 条自主定理、`215` 条自主声明，严格 `[]` 公理，`-B -O` 下 `12/12` 篡改负测全部拦截通过。

---

## 3. 预注册黑盒对照实验（`N5–N7`，`n=50` 留出种子 `50001..50050`）

在锁死协议、模型与评分器 SHA-256 冻结清单一后（`FREEZE-SPEC.json` SHA-256 `c9041c74e4b7771e7de47f8a005bbf2f493e5f4c6e5a52854509805ae122dbdd`），共运行 `18` 组 × `50` 未知种子 = `900` 条轨迹。按规则如实报告 `4` 个支持（`H1, H2, H3, H6`，全部配对对比 `50-0`，`p = 2^-50 < 0.007142857143`）与 **`3` 个被直接击穿（`DEFEATED`）的朴素理论外推**：

- **`H4` 被击穿（`DEFEATED`）：** 将 Yu & Dayan 意外不确定性 NE 重置阈值降得过低（`0.72`），反而在平稳期望噪声中触发均值为 `37.10` 次的误重置，导致 **`50/50`** 全部崩溃。
- **`H5` 被击穿（`DEFEATED`）：** 结构化局部对等协调在**无 GNW 全局广播**（`broadcast_rate = 0.0`）下达到 **`0/50`** 崩溃（最低储备 `10.0`），直接否定“所有多模块协调存续都必须依赖 GNW 全局点燃”。
- **`H7` 被击穿（`DEFEATED`）：** 极高全域因果耦合在单节点冲击下触发全网级联崩溃 **`50/50`**（扩散峰值 `18.0`），而分块模块化架构将冲击隔离在局部并 **`0/50`** 存活（扩散峰值 `2.4873`），反驳“整合耦合度越高抗毁性单调越强”。

经 `tools/daoli.py` 在线证据与规则检验审计：
- **`9`** 组失效机理于第 `2` 步被 **`ONLINE_REFUTED`**；其余 **`7`** 组存活机理仅停留在 **`UNREFUTED_WITH_SLACK`**（`e = 21875/52488 ≈ 0.4168 < 20`），绝不越界认证（**`NEVER_CERTIFIED_BY_FINITE_LOGS`**，`验 ⊭`）。
- **`2`** 组盲区锥（`CONE_UNREFUTABLE_BLIND_SPOT`）：仅看 Context B 顺从日志无法区分浅层抑制盖与深层再巩固重写；任何第三人称功能指标均无法蕴涵感受质（`PARAM_INDEP_UNDECIDABLE`，`独 ⊭`）。
- `check --verify-lean --json`：受阻方案定性 `OBSTRUCTED`（退出码 `3`，`9/9` Lean 锚点通过），受保护方案定性 `GUARDED`（退出码 `0`，`9/9` Lean 锚点通过）。

---

## 4. 规则二诚实边界与未闭口缺口

- **模型边界：** 当前 Lean 形式定理与 `N5–N7` 纯标准库数值模型仅刻画离散动力骨架，尚未接入人类/啮齿类真实 SCR/瞳孔/EEG 数据、连续非线性药理受体动力学或真实权重级别大模型越狱测试（仍属 `unmapped_yet`）。
- **原则红线（`独 ⊭`）：** 无论未来广播规模、递归监控层数或信息整合度提高多少，“第一人称主观感受质与道德地位不可由动力方程推得”作为 `ParamIndep` 原则红线永久保持独立。
