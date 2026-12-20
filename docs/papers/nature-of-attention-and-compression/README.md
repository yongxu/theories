# 注意与压缩的本质（Nature of Attention & Compression）

> **主稿：** [`paper-zh.md`](paper-zh.md) · **English Companion:** [`paper-en.md`](paper-en.md)  
> **机检声明清单：** [`citations.json`](citations.json) · **独立核查脚本：** [`verify_citations.py`](verify_citations.py)  
> **Rank-0 零公理核心：** [`formal/Dao/Core/AttentionAndCompression.lean`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean)（`Init`-only · `set_option genInjectivity false` · `148` 公开（`208` 含私有与辅助项）常量全量 `collectAxioms == []`，零例外 · `0` 警告）

---

## 核心问题

本论文回答三个贯通认知、语言（汉字 / 双音节复合词 / 活《文》）与现代深度学习（Multi-Head Attention / Grokking）的底层结构问题：

1. **注意与焦点的本质是什么？** 部分焦点不是先于观察存在的静态物，而是**多维正交切面相交时坍缩出的切面相对不变界面**（Zoom-In 交集聚焦，联合零核处收束至精确等同）与**共轭两极并持时张出的维度轴线**（Zoom-Out 极性张维）的对偶统一。
2. **压缩的本质是什么？** 在无损区间内，压缩是把一条经过验证的多维注意聚焦轨迹**折叠为单步可查的算子缓存符号**（`CompiledToken`）——以 `compiledLookupCost < onlineSliceEvalCost` 的代谢杠杆换取高密度跨语境复用；而有限在线注意预算（逼出至少 `N - B` 维未检出）与有限符号容量（任意 `C < M` 鸽笼碰撞）迫使有限主体必然压缩。
3. **为何“最高密度的注意压缩”同时也是“自动化失明”的温床？** 当世界沿缓存成分切片 `d ∈ C.dims` 发生漂移，或出现落入全体旧切面盲区的新分叉时，仅靠缓存标签直读就会触发**自动化失明**，逼出三阶演进阶梯：**用字/缓存直读 → 解字/探蕴（解压复算既有切面）→ 开维（旧切面全体失效后借 `endogenousSigmaGenesis` 内生生新正交轴）**。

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
