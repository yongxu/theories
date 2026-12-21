# 注意与压缩的本质（Nature of Attention & Compression）

> **主稿：** [`paper-zh.md`](paper-zh.md) · **English Companion:** [`paper-en.md`](paper-en.md)  
> **机检声明清单：** [`citations.json`](citations.json) · **独立核查脚本：** [`verify_citations.py`](verify_citations.py)  
> **Rank-0 零公理核心**　[`formal/Dao/Core/Extensions/AttentionAndCompression.lean`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean)（`Init`-only · `set_option genInjectivity false`）

2026-12-21 修订 · [Ren 与 AI 协作者](../../COMMONS.md) · [变化何以保留生成的可能](../../design/REDISCOVERING-CONCEPTS.zh.md#first)

---

## 核心问题

从一个两位记录出发，检验「压缩必生盲区」和「只能靠学会新的读法来纠正」这两项旧判断。

1. **看得更清楚，靠的是什么？** 加入一项观察，恰好在它能分开某对旧读数相同的状态时，原划分才会变细。这里的「正交」指这种分辨作用。
2. **查一次表省了什么？** 在约定的逐项计费方式下，一个保留两位的标签可以把两次读取变成一次，仍保留全部区别。覆盖不了全部索引，未必答错当前问题。
3. **什么时候必须回到原件？** 若只能读旧标签，而两个同标签状态需要异答，就无法全对。若还能读到更新后的切面，须检验它是否足够。开维构造另以可靠探针为前提。见[原例](paper-zh.md#reread)。

[A two-bit example](paper-en.md#reread) separates a cheaper lookup from information loss. Recovery depends on which fresh observations remain available. The extension construction assumes a correct probe.

---

## Rank-0 七簇零公理定理总览（`Dao.Core.AttentionAndCompression`）

| 簇 | 核心定理 | 支柱角色 | 精炼目标 |
| :-: | :--- | :--- | :--- |
| **1** | `sliceIntersectionMonotone` · `redundantSliceAddsNoFocus` · `orthogonalSliceRefinesFocus` · `focusEmergesAtIntersection` · `triSliceFocalEmergenceWitness` | `P1` 构造 | `Observation.wideningRefinesSeparates` |
| **2** | `focusIsCutRelative` | `P3` 构造 | — |
| **3** | `attentionZoomInVsZoomOutDuality` | `P4` 构造 | — |
| **4** | `compressionPreservesExactFocusAtUnitCost` · `compiledTwoSliceWitness` · `pigeonholeForcesLossyCompression` | `P2` 构造 / `P1` 阻障 | `Composition.natPigeonholeBounded` |
| **5** | `cachedCompressionInducesAutomatedInattention` · `missingDimsCountLowerBound` · `compressionAttentionCapacityWall` | `P1` / `P2` 阻障 | `Observation.agreeRefutesClosedCert` |
| **6** | `decompressionRestoresLostDistinction` · `tokenDriftDecompressionWitness` · `allOldSlicesFailOnNovelSplit` · `novelDriftRequiresEndogenousGenesis` · `novelDriftRefutesOldSlices` | `P1` / `P4` 构造 | `Openness.endogenousSigmaGenesis` |
| **7** | `finiteFocusHistoryNeverCertifiesCompression` · `attentionGeometryNotEntailsNormativePriority` | `P1` 阻障（`验 ⊭` / `独 ⊭`） | `Boundaries.soundPrefixMonitorPassesBad` · `ParamIndep.notEntails` |

---

## 本地离线复验命令

```bash
# 1. 四阶形式主干架构与零公理纯度检查
python3 -B -O formal/scripts/check_architecture.py

# 2. 零 Mathlib 独立内核编译（需无并发 lean/lake 进程）
cd formal/core-isolated && lake build Dao.Core.AttentionAndCompression && lake build Dao.Core

# 3. 论文全量声明与行号锚点严格核查
python3 -B -O docs/papers/nature-of-attention-and-compression/verify_citations.py --strict
```
