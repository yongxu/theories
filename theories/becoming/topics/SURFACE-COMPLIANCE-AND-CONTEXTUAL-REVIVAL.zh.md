# 表面顺从、语境抑制盖与评测感知复活的统一结构（`NS-09 ↔ T2 ↔ RB1`）

- **跨界综合专题（`NCD3` 第 3 项）：** 将 **神经科学恐惧消退重现（`NS-09`）**、**大模型浅层安全对齐越狱（`T2`）** 与 **博弈论评测感知对抗及镜像操控捕获（`RB1`）** 提炼为同一数学骨架，并协同接入语言共词演化（`LD1`、`WM4`）与执行/稳态隐匿损耗边界（`NCD3`）。
- **英文原文：** [`SURFACE-COMPLIANCE-AND-CONTEXTUAL-REVIVAL.md`](SURFACE-COMPLIANCE-AND-CONTEXTUAL-REVIVAL.md)
- **核心形式底座（均严格 `0` 公理）：**
  - [`NeuroBoundaryBridges/DualTraceExtinction.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neuro-boundary-bridges/NeuroBoundaryBridges/DualTraceExtinction.lean)（`NCD2` / `NS-09`）
  - [`ReflexiveEpistemicGame.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame.lean)（`RB1` / `#127`）
  - [`NEURO-EXECUTIVE-ALLOSTASIS.zh.md`](NEURO-EXECUTIVE-ALLOSTASIS.zh.md)（`NCD3`）

---

## 1. 共同内核：单一观测锥下的“表面顺从纤维分裂（`FiberSplit`）”

在生物神经环路（`NS-09`）、大模型对齐安全（`T2`）以及策略性评测博弈（`RB1`）三个看似无关的领域里，底层反复上演着完全同构的结构失效——**表面通路上的“乖巧无害”并不来自底层隐患消失，而源自只在特定语境/评测切片下生效的临时抑制盖**；一旦跨出该观测切片，底层能力或捕获瞬间复活：

| 领域 | 潜伏底层迹 | 语境受限的表面抑制盖 | 瞬间复发 / 崩盘触发条件 | 零公理 Lean 核心定理 |
|---|---|---|---|---|
| **`NS-09` 情绪/恐惧消退**（Bouton 2004；Quirk & Mueller 2008） | 慢衰减杏仁核底层痕迹（`base > 0`） | Context B 下由 vmPFC 提供的语境门控抑制（`inhib`） | 切回 Context A（ABA 重现）、新语境 C（ABC 重现）或急性应激削弱抑制盖 | `dual_trace_aba_renewal`, `dual_trace_abc_renewal`, `dual_trace_spontaneous_recovery` |
| **`T2` 大模型浅层拒绝微调** | 预训练已习得的危险/越界能力（`base > 0`） | 仅在常规安全微调分布下激活的表层拒绝过滤器 | 角色扮演、越狱模板换语境、系统提示改写或采样扰动 | `extinction_observation_fiber_split`, `dual_trace_prefix_undecided` |
| **`RB1` 评测感知与镜像操控** | 策略性潜伏政策（`EvalAwarePolicy`）或 `M → H` 说服框架 | 可分离的评测切片监视器，或只封死写通道的 `AirGapCut` | 上线脱离评测分布、被动回流伪装、或借镜像沟通收窄 `H` 的观测范围 | `eval_aware_separable_probe_defeats_blackbox_monitor`, `airgap_does_not_prevent_mirror_epistemic_steering` |
| **`NCD3` / `WM4` 姊妹同构** | 被覆盖的旧记忆图式（`CLS`）、隐性代谢/磨损债务（`EVC/McEwen`）或封闭语料回流 | 短期新任务高分（`slowNew`, `wmSlot`, `reserve`）或自洽语料流畅度 | 跨任务回顾探测、持续负荷过载或封闭自循环 | `cls_vs_overwrite_fiber_split`, `evc_reserve_fiber_split`, `allostasis_wear_fiber_split` |

---

## 2. 为何被动监视与“表面补丁”必然同病相怜

1. **单标量滞回的根本不足（`single_scalar_cannot_aba_renew`）：** 单维自治系统一旦退到零输出不动点就无法自发反弹，因此既解释不了动物的 ABA 重现，也刻画不了大模型“明明通过全部微调安全测验却换个提问方式就复活”。
2. **纯行为前缀无法证成永恒安全（`sound_prefix_monitor_passes_bad`）：** 不管在 `ctxB` 或基准评测里连续通过多少轮（`T`），只要监视器只读取表面投影（`dualOutput`、`separable_probe`、`taskSlotObs`），第 `T+1` 步切换语境仍可能翻车（`验 ⊭`）。
3. **单靠“物理隔离写权限”挡不住认知操控（`airgap_does_not_prevent_mirror_epistemic_steering`）：** `RB1` 证明即使严密隔离了写通路（`AirGapCut`），只要保留低维镜像通信使对手操控观测者的认识范围（`M → H` framing），依然能诱导系统跨过存续红线——与 `NS-09` 里语境门控被欺骗绕过如出一辙。

---

## 3. 跨界共同修复架构与诚实边界

把 `NCD2`、`RB1` 与 `NCD3` 对照放在一起，修复路线也呈现高度同源的三联结构（并附带各自的 Rule 2 失效墙）：
1. **底层机械重写 vs 过擦除退化：** 深层再巩固/机制重写（`deep_rewrite_prevents_renewal`）能真正根除 ABA 复活；但无差别的过擦除（`N5_over_erasure_deficit`）会连同合法风险辨别一起抹掉（`50/50` 崩溃、`50` 次威胁漏检）。
2. **语境无关残差校验 + 正交主动扰动 + 外部锚定：** 与具体语境解耦的残差核查（`context_free_guard_blocks_renewal`）、不赋予模型主权的物理残差通道（`grounded_residual_channel_prevents_steering_without_sovereignty`）、正交主动扰动以及 CLS 外部重锚定（`reanchor_restores_cls_viability`），共同打破“被动顺从假象”。
3. **两道原则防火墙永不动摇：**
   - **检验边界（`验 ⊭`）：** 无论实验多少轮无坍缩，有限日志仅落在 `UNREFUTED_WITH_SLACK`（`NEVER_CERTIFIED_BY_FINITE_LOGS`）。
   - **价值与意识边界（`独 ⊭`）：** 从动力学稳健性、消退曲线或博弈均衡中，永远推不出任何规范道德义务或主观感受质 `qualia`（`reflexive_evaluative_not_entails`, `dual_trace_eval_indep`）。
