# 神经执行控制、互补记忆重放与预测性稳态（`NS-06 -> NS-05 -> NS-07`）：神经科学对照表 `10/10` 闭环

- **认领条目 / Row：** `NCD3`（`NeuroExecutiveAllostasis`）
- **英文原文：** [`NEURO-EXECUTIVE-ALLOSTASIS.md`](NEURO-EXECUTIVE-ALLOSTASIS.md)
- **零公理 Lean 4 形式包（`Init` + `Becoming.*`，`57` 条 `NCD3` 定理 / `209` 声明，已在 `W3S2` 并入 `NeuroBoundaryBridges`）：** [`NeuroBoundaryBridges.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neuro-boundary-bridges/NeuroBoundaryBridges.lean)
- **预注册黑盒对照实验（`N8–N10`，`n=50` 留出种子 `60001..60050`，`15` 组）：** [`experiments/neuro-executive-allostasis-lab/RESULTS.md`](../../../experiments/neuro-executive-allostasis-lab/RESULTS.md)
- **前置神经科学桥：** [`DL-NEUROSCIENCE-BRIDGE.zh.md`](DL-NEUROSCIENCE-BRIDGE.zh.md)（`NS-01..04`）· [`NEURO-BOUNDARY-BRIDGES.zh.md`](NEURO-BOUNDARY-BRIDGES.zh.md)（`NS-08..10`，Row `NCD2`）
- **交叉对照表：** [`crosswalk-neuroscience.md`](../../../drafts/2026-12-05-dl-neuroscience-roadmap/crosswalk-neuroscience.md)

---

## 1. 补齐神经科学 10 项全图闭环

在 `NCD1`（`NS-01..04`）与 `NCD2`（`NS-08..10`）之后，Row `NCD3` 完成剩余三块（`NS-06`、`NS-05`、`NS-07`），将全表 10 项贯通为**“具身内感受预测稳态 → 前额叶选择性门控 → 离线互补巩固”**的完整动力闭环：

1. **`NS-06`（海马–新皮层 CLS 与睡眠重放 / SHY）：** 单系统顺序覆盖直接抹除旧图式（`single_overwrite_destroys_old_schema`）；锚定重放保留双图式存续（`cls_anchored_orbit_viable`）；脱锚自重放放大漂移并耗尽储备（`stale_self_replay_drains_reserve`），仅外源重锚定可修复；纯突触稳态下调（SHY）无指导重演会抹除脆弱稀少记忆；同时 `external_interleaved_single_net_viable` 证明若外部可交错投喂，双脑区分离并非逻辑普遍必需。
2. **`NS-05`（前额叶 PBWM 门控与 dACC 期望控制价值 EVC）：** 门控常开遭干扰物覆盖，门控死锁在规则切换时固执失效，EVC 极限过度控制也会因代谢损耗耗尽储备；唯选择性门控 + EVC 适度努力实现任务与存续双赢（`selective_pbwm_orbit_viable`, `evc_calibrated_viable`）。
3. **`NS-07`（岛叶–ACC 内感受、预测性稳态与慢性稳态负荷）：** 滞后响应在可预测需求尖峰处破底线，无恢复持续动员令 McEwen 累积磨损（`wear`）单调越限崩盘，而过敏虚假警报则在平稳噪声中耗空储备；唯带休止周期的预测性稳态将磨损与储备同时锁定在安全域内。

---

## 2. 零公理 Lean 4 形式骨架（`NeuroExecutiveAllostasis`，`0` 公理）

| 子模块 | 对应议题 | 自主定理 / 声明数 | 核心形式化内容 |
|---|---|---|---|
| [`ComplementaryLearningReplay.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neuro-boundary-bridges/NeuroBoundaryBridges/ComplementaryLearningReplay.lean) | `NS-06` | `19` / `71` | 顺序覆盖遗忘、锚定 CLS 双图式存续、陈旧自重放耗竭与外部重锚定修复、单网外部交错反证、SHY 下调擦除脆弱记忆、`FiberSplit`、`验 ⊭`、`独 ⊭`。 |
| [`ExecutiveGatingEVC.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neuro-boundary-bridges/NeuroBoundaryBridges/ExecutiveGatingEVC.lean) | `NS-05` | `17` / `64` | 常开误写、常锁固执、选择性 PBWM 门控存续核、极限努力耗竭 vs EVC 适度控制、`FiberSplit`、`验 ⊭`、`独 ⊭`。 |
| [`InteroceptiveAllostasis.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neuro-boundary-bridges/NeuroBoundaryBridges/InteroceptiveAllostasis.lean) | `NS-07` | `21` / `74` | 滞后纠偏破线 vs 预测前配存续、McEwen 慢性磨损棘轮 vs 休止周期回落、过敏假警报耗竭、`FiberSplit`、`验 ⊭`、`独 ⊭`（`qualia`）。 |
| [`NeuroBoundaryBridges.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neuro-boundary-bridges/NeuroBoundaryBridges.lean) | 统一根壳（`W3S2`） | `108` / `424` | 合并 `NCD2+NCD3` 的统一导入根（`Init` + 子模块）。 |

验真回执（`neuro-executive-allostasis-verification.json`，SHA-256 `18f0cdad607c03340b188096fb4f49a5dcc29e85f226d1d26f4bd1477d219c34`）：共 `57` 条自主定理、`209` 条自主声明，严格 `[]` 公理，`-B -O` 下 `12/12` 篡改负测全部通过。

---

## 3. 预注册黑盒对照实验（`N8–N10`，`n=50` 留出种子 `60001..60050`）

冻结后（`FREEZE-SPEC.json` SHA-256 `4e154fe29c4e051c9517c27bae2a6be7417c08cda822b3ba6c2c2708e7eaff87`）跑通 `15` 组 × `50` 种子 = `750` 条轨迹：
- **`SUPPORTED`（`H1`, `H3`, `H5`，配对均 `50-0`，`p = 2^-50 < 0.008333333333`）：** 锚定 CLS（`0/50`）、选择性 PBWM/EVC（`0/50`）、带休止周期的预测稳态（`0/50`，最大磨损 `0.5000`）稳健胜出对照组（均 `50/50` 崩溃）。
- **`DEFEATED`（`H2`, `H4`, `H6`）：** 外部交错训练单网络 `0/50` 崩溃，击穿解剖双缓冲普遍必然论（`H2`）；满负荷 EVC 努力 `50/50` 耗竭崩溃，击穿“控制越强越好”（`H4`）；过敏先验警报阈值 `0.04` 引发 `90.50` 次误动员并 `50/50` 崩溃，击穿“越敏锐越好”（`H6`）。
- **`tools/daoli.py`：** `ONLINE_REFUTED: 11`、`UNREFUTED_WITH_SLACK: 4`（`21875/52488`）、`CONE_UNREFUTABLE_BLIND_SPOT: 2`、`ARCH_ENFORCED: 1`、`OBSTRUCTED` 与 `GUARDED` 均 `9/9` 锚点通过，保持 **`NEVER_CERTIFIED_BY_FINITE_LOGS`** 与 **`qualia_claim = PARAM_INDEP_UNDECIDABLE`**。

---

## 4. 诚实开放边界（Rule 2）

- 以上 10 项全图已完成**构造性形式定理 + 纯标准库边界试验**，但真实动物睡眠纺锤波/慢波重放、前额叶微环路记录、内分泌 HPA 慢性磨损湿实验及真实深度学习梯度权重（如 `LA4`/`EV19`）仍属 `unmapped_yet`；规范善恶与 `qualia` 永属 `独 ⊭`。
