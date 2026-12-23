# 什么是智能，为什么神经网络有效：从生成论动力学到生物与人工神经架构的统一桥梁

**What Is Intelligence and Why Neural Networks Work: A Unified Structural Bridge from Relational Becoming to Biological and Artificial Architectures**

**系列定位（Paper 5）**　前四篇论文提出智能的关系解释。这里结合 [`Dao.Core`](../../../formal/Dao/Core.lean)、[`AdaptiveHorizons`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean)、[`Dao.Analysis`](../../../formal/Dao/Analysis.lean) 和 [`Dao.Learning`](../../../formal/Dao/Learning.lean)，追问有限的读法何时够用，怎样保留往后可能需要的差别。[第 2 节](paper-zh.md#one-account)是全仓对理解、压缩、语言和智能的合述，别处只链接到这里。第 4 节给出条件、构造和反例，第 5 节比较生物与人工系统，第 6 节对照 [`empirical/TESTS.md`](../../../empirical/TESTS.md)。

2026-12-24 · [Ren 与 AI 协作者](../../COMMONS.md) · [修订缘由](../../design/REDISCOVERING-CONCEPTS.zh.md#first) · [PT2 复核](../../../empirical/synthetic/pt2-revisit/README.zh.md)

[Section 2](paper-en.md#one-account) is the repository's joint account of understanding, compression, language and intelligence; other pages link to it. The revision separates a residual update’s effect on two states from a reader’s ability to tell them apart and an action’s dependence on that difference. It also distinguishes the induction head’s limiting cross-entropy from the measures used in training studies.

---

## 阅读入口 · Entry Points

- **中文全文：** [`paper-zh.md`](paper-zh.md)
- **English Full Text:** [`paper-en.md`](paper-en.md)
- **机器核验引文表：** [`citations.json`](citations.json)
- **零依赖严格校验器：** [`verify_citations.py`](verify_citations.py)
- **前序系列专论：**
  - Paper 1: [`multiscale-dynamics-of-wen-and-chinese-compounds`](../multiscale-dynamics-of-wen-and-chinese-compounds/README.md)
  - Paper 2: [`nature-of-attention-and-compression`](../nature-of-attention-and-compression/README.md)
  - Paper 3: [`intersubjective-field-and-open-fixed-point`](../intersubjective-field-and-open-fixed-point/README.md)
  - Paper 4: [`impermanence-becoming-and-living-intelligence`](../impermanence-becoming-and-living-intelligence/README.md)
- **开放立场边界（`独 ⊭`）：** [`THEWAY.md`](../../../THEWAY.md)

---

## 认识论分级约定 · Epistemic Legend

本专论中每条论断均严格标注以下认识论地位之一：

| 标签 | 含义 | 代表来源 |
|---|---|---|
| **`[已证 / Proved (0-axiom)]`** | Lean 4 `Init`-only 零公理核心形式证明 | [`Dao.Core.AdaptiveHorizons`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean) 等 20 个零公理核心子模块及 [`RelationalGenesis`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean) |
| **`[已证 / Proved (Mathlib)]`** | 基于 Lean 4 + Mathlib 连续分析与矩阵理论证明（无 `sorry`） | [`Dao.Analysis.*`](../../../formal/Dao/Analysis.lean)、[`ResidualAndNorm`](../../../formal/Dao/Learning/Neural/ResidualAndNorm.lean)、[`AttentionAndICL`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean)、[`SuperpositionAndLoRA`](../../../formal/Dao/Learning/Neural/SuperpositionAndLoRA.lean)、[`CompressionAndGrokking`](../../../formal/Dao/Learning/Neural/CompressionAndGrokking.lean)、[`MultiEigenvalueEoS`](../../../formal/Dao/Learning/Neural/EoSHypocoerciveTube.lean) |
| **`[已测 / Empirical]`** | 预注册冻结预测实验（完整保留全部 `DEFEATED` 与 `VOID` 败绩） | [`empirical/TESTS.md`](../../../empirical/TESTS.md)、[`EMP1-E2`](../../../empirical/synthetic/emp1-e2-grokking-parity3-gpu/RESULTS.md)、[`MEOS1`](../../../empirical/synthetic/multi-eig-eos-tube-lab/RESULTS.md)、[`EX2–EX6`](../../../empirical/llm/real-llm-gpu-battery/ARCHIVE-SUMMARY.md)、[`N8–N10`](../../../empirical/ecological/neuro-executive-allostasis-lab/RESULTS.md)、[`EMP1-E3`](../../../empirical/ecological/emp1-e3-neuro-public-blind/RESULTS.md)、[`EMP1-E3 v3`](../../../empirical/ecological/emp1-e3-v3-reconsolidation/RESULTS.md) |
| **`[论证 / Argument]`** | 在已证数学与已测事实之间的跨层结构推理（非形式定理） | 生物/人工神经网络同构映射、演化压缩推论 |
| **`[条件 / 开放]`** | 目前既不能由纯数学导出、也未被真实数据闭合的真正缺口（交由 Paper 6 专论详析） | 世界可压缩性起源、生物可塑性与第一人称 `Qualia ⊭`、非凸全局收敛与标度律指数 |
| **`[立场 独 ⊭]`** | 纯动力学永不推出的公开规范态度 | [`THEWAY.md`](../../../THEWAY.md) |

---

## 现场离线校验 · Offline Verification

```bash
python3 -B -O docs/papers/what-is-intelligence-and-why-neural-networks-work/verify_citations.py --strict
```
