# 智能的三重开放前沿：可压缩宇宙、具身可塑性与感质边界、以及非凸标度律与外化思维链

**The Three Open Horizons of Intelligence: World Compressibility, Embodied Plasticity & the Qualia Boundary, and Non-Convex Scaling with Externalized Recurrence**

> **系列定位（Paper 6 — 三大真正开放缺口专论）：** 本篇紧接桥梁专论 Paper 5（[`what-is-intelligence-and-why-neural-networks-work`](../what-is-intelligence-and-why-neural-networks-work/README.md)），不对尚未解决的科学难题粉饰假答案，而是借助零隐藏公理核心模块 [`Dao.Core.AdaptiveHorizons`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean)、连续与学习模块（[`Dao.Analysis`](../../../formal/Dao/Analysis.lean)、[`Dao.Learning`](../../../formal/Dao/Learning.lean)）及全部预注册正反实证（[`empirical/TESTS.md`](../../../empirical/TESTS.md)），对**智能理论中三处真正尚未闭合的开放缺口**逐一完成三层解剖：**（A）哪些边界已被数学无条件证死；（B）已有实证在何处支撑又在何处明确挫败或挂空；（C）剩余不可化约的真开放问题究竟是什么（`[条件 / 开放]`）。**

---

## 阅读入口 · Entry Points

- **中文全文：** [`paper-zh.md`](paper-zh.md)
- **English Full Text:** [`paper-en.md`](paper-en.md)
- **机器核验引文表：** [`citations.json`](citations.json)
- **零依赖严格校验器：** [`verify_citations.py`](verify_citations.py)
- **前序桥梁综合（Paper 5）：** [`what-is-intelligence-and-why-neural-networks-work`](../what-is-intelligence-and-why-neural-networks-work/README.md)
- **公开规范立场（`独 ⊭`）：** [`THEWAY.md`](../../../THEWAY.md)

---

## 三重前沿总览表 · At a Glance

| 开放前沿 | 已证结构边界 `[已证 / Proved]` | 已有正反实证 `[已测 / Empirical]` | 真实未闭缺口 `[条件 / 开放]` |
|---|---|---|---|
| **Horizon 1：物理世界为何可压缩与可组合？** | [`nflOffSampleInvolutionWall`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L280)、[`cryptographicChaosForbidsQuotient`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L336)、[`localCompositionalityBeatsExponentialWall`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L499)、[`symmetryOrbitCollapsesSampleComplexity`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L523)、[`compressibilityPriorUncertifiableByFiniteData`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L546) | `WL-B123` (`B1 chosen_m = null` 否决)；`EMP1-E2` (`mod 97` 坍缩 vs. `3-XOR` `2/6` 分叉、`E2b_H1 DEFEATED`) | 过去假说（Past Hypothesis）、物理局域性与规范对称性为何成立，既不能由纯数学导出，也无法由有限样本自证（`验 ⊭`） |
| **Horizon 2：生物连续可塑性、稳态与第一人称 `Qualia ⊭`** | [`frozenSlowStateDriftWallVsEmbodiedCoBecoming`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L730)、[`behavioralIndistinguishabilityRefutesInternalCert`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L804)、[`functionalLawNotEntailsInternalPred`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L839)、[`behavioralTwinIndepWitness`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L858) | 合成套件 `N1–N4` (`4/6`)、`N5–N7` (`4/7`)、`N8–N10` (`3/6`)；**人类盲测 `EMP1-E3` `0/5 PASS` & `v3` `2/2 VOID`**；`HVW1` `0` 次真人运行 | 代谢上限下真实大脑本地可塑性闭环；合成机理向真实人类生理迁移；第三人称功能等价与第一人称主观感质之间的结构性不可推鸿沟（`独 ⊭`） |
| **Horizon 3：非凸全局轨道、标度律与外化思维链（CoT）** | [`boundedDepthDagParityWall`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1006)、[`boundedHopCausalChainWall`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1123)、[`externalizedScratchpadLiftsFixedDepth`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1189)、[`faithfulScratchpadQuotientIff`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1244)、[`lossyScratchpadRefutesRecurrence`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1255)、[`multiEosIssStabilityTubeViability`](../../../formal/Dao/Learning/Neural/EoSHypocoerciveTube.lean)、[`multiEosCrossModeHardeningEscapeWall`](../../../formal/Dao/Learning/Neural/EoSHypocoerciveTube.lean) | `MEOS1` (`6/7`、`A4 DEFEATED`、`tanh +0.28586` vs `GELU -0.45155`)；`EX3-H1` (Spearman `ρ = 0.028571` **DEFEATED**)；`EX7-H3`/`CONV2-H3`；`parity-order-reduction-lab` (`0.5930 -> 0.9954`) | 非凸深网全局轨迹定理；真实语料标度律指数 `L(N,D)` 第一性原理推导；自然语言有损压缩下 CoT 忠实性判据 |

---

## 现场离线校验 · Offline Verification

```bash
python3 -B -O docs/papers/three-open-horizons-of-intelligence/verify_citations.py --strict
```
