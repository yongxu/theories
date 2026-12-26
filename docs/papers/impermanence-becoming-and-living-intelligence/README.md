# 无常、生成与活智能：四柱收束、互补切面、共化与脱耦退化动力学
# Impermanence, Becoming, and Living Intelligence: Complementary Cuts, Co-Becoming, and the Decoupled Substrate-Drain Pathology

> **四卷总汇终篇 · Capstone Paper 4 of the 4-Part Relational Arc (`CompoundDynamics` → `AttentionAndCompression` → `IntersubjectiveField` → `ImpermanentBecoming`)**  
> **形式主干：** [`../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean)（`Init`-only，`107` 公开 / `136` 全部常量，经 `Lean.collectAxioms` 全量无豁免机检 **`0` 公理 `#[]`**）  
> **量子实数对照桥：** [`../../../formal/Dao/Analysis/QuantumExactSlice.lean`](../../../formal/Dao/Analysis/Geometry/QuantumExactSlice.lean) · [`../../../history/design-archive/deep-comb-probe/DEEP-COMB-SYNTHESIS.zh.md`](../../../history/design-archive/deep-comb-probe/DEEP-COMB-SYNTHESIS.zh.md)  
> **公开规范立场（`独 ⊭`）：** [`../../../THEWAY.md`](../../../THEWAY.md)

---

## 阅读入口 · Files in This Directory

- [**`paper-zh.md`**](paper-zh.md) — **中文正本**（完整论证：四卷总览、无常与“是”之界、非对易互补切面与量子边界、生生不息走廊、共化 vs 自锁与脱耦“癌变”数学同构、良知/心/“轮回”与 `THEWAY.md` 之清晰分界）
- [**`paper-en.md`**](paper-en.md) — **English Edition** (1:1 structural, Lean-anchor, epistemic-status, and honesty parity)
- [**`citations.json`**](citations.json) — 全部精确定位之 Lean 声明行号清单与实证/防火墙校验规范
- [**`verify_citations.py`**](verify_citations.py) — 纯 Python 3 标准库离线核验器（`--strict` 检查全部相对链接、`#L<line>` 标识符匹配、`CCD1`/`MAB1` 实证锁及 `THEWAY.md` 零 Lean 防火墙）

---

## 四卷叙事弧线 · The Four-Part Arc

| 卷次 | 核心问题 | 零公理形式模块 | 论文入口 |
| :---: | :--- | :--- | :--- |
| **Paper 1** | 字符算子如何借多尺度不对称配对抵抗单字崩溃并长出新轴 | [`CompoundDynamics.lean`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean) | [`multiscale-dynamics-of-wen-and-chinese-compounds`](../multiscale-dynamics-of-wen-and-chinese-compounds/README.md) |
| **Paper 2** | 注意力如何由正交切面交集涌现，“字/概念”如何成为低成本压缩轨迹及其漂移代价 | [`AttentionAndCompression.lean`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean) | [`nature-of-attention-and-compression`](../nature-of-attention-and-compression/README.md) |
| **Paper 3** | 点与线如何共织“场之象”，如何在多元主体间维持开放生成不动点而不坠入齐同或乱 | [`IntersubjectiveField.lean`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean) | [`intersubjective-field-and-open-fixed-point`](../intersubjective-field-and-open-fixed-point/README.md) |
| **Paper 4** | 无常如何界定“是”与互补切面，何谓“生生不息”走廊，以及执念自锁与脱耦耗竭（“癌”）的跨尺度本质 | [`ImpermanentBecoming.lean`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean) | [`paper-zh.md`](paper-zh.md) · [`paper-en.md`](paper-en.md) |

---

## 离线复现与核验 · Offline Verification

```bash
# 1. Lean 4 Architecture & Purity Gate (Phase-4 firewall)
python3 -B -O formal/scripts/check_architecture.py

# 2. Isolated Init-Only Core Build (zero Mathlib)
cd formal/core-isolated && lake build Dao.Core

# 3. Strict Paper Citation, Link, Line-Anchor & THEWAY Firewall Audit
python3 -B -O docs/papers/impermanence-becoming-and-living-intelligence/verify_citations.py --strict
```
