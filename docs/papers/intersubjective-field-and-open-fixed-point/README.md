# 文、象、场与开放不动点（Intersubjective Field & Open Fixed Point）

> **中文主稿：** [`paper-zh.md`](paper-zh.md) · **English Companion:** [`paper-en.md`](paper-en.md)  
> **机检引用清单：** [`citations.json`](citations.json) · **独立核查脚本：** [`verify_citations.py`](verify_citations.py)  
> **Rank-0 零公理核心：** [`formal/Dao/Core/Extensions/IntersubjectiveField.lean`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean)（`Init`-only · `set_option genInjectivity false` · `67` 公开 / `82` 含私有全常量 `collectAxioms == []`，零例外 · `0` 警告）

---

## 核心问题与三部曲合龙

继第一部（[中文复合词多尺度动力学](../multiscale-dynamics-of-wen-and-chinese-compounds/README.md) · `Dao.Core.Extensions.CompoundDynamics`）与第二部（[注意与压缩的本质](../nature-of-attention-and-compression/README.md) · `Dao.Core.Extensions.AttentionAndCompression`）之后，本收官论文回答四个底层结构问题：

1. **「文」如何织出「场的象」？** 在彻底非二元的关系视域里，点（焦点/节点）不是先于关系存在的静态孤岛，而是**由多条不同维度的线（切面与动态耦合）在上下文中相交凝结而成**；当动力学沿纤维传输且节点封闭安全时，点与线织出与自身诱导图一致的「象」，令有限存在者借「象」见「场」，在变化之场中维续行动而不混淆“地图”与“大地”。
2. **主体间性的共同认知基础何以既不沦为强迫「齐同」，也不碎裂为「乱」？** 强迫所有主体使用同一套窄切面会致盲共享底座；各自孤立在私域切片里同样盲于共同危机；唯有让异质视角在不互相抹平的前提下拼接互镜，方能照亮共同依赖的真实底座。
3. **什么才能作流变世界里的“不动点 / 北极星”？** 任何宣称写完封死的静态内容图谱必被对角线与新漂移击穿；真正恒常不变的北极星，是**「保守保留既有真理 × 永不封死的开放生成」这一运行节律本身**，令异质主体即使在各自不同的状态载体与切面系统上，也能借方向性保纤维桥接完成“理解如何理解”的校准与盲区诊断。
4. **“北极星（`元`）”与“道（[`THEWAY.md`](../../../THEWAY.md)）”之间如何既深切相接又永不越界？** 元场（`元`）照亮如何存在与行动才不至自盲竭泽，却绝不替代生命做出规范选择（`独 ⊭`）；在看清全幅地形之后，自由地面向生生与他者去 `be`，永远是生命自己的「道」。

---

## Rank-0 六簇零公理定理总览（`Dao.Core.Extensions.IntersubjectiveField`）

| 簇 | 核心定理 | 支柱角色 | 精炼目标 |
| :-: | :--- | :--- | :--- |
| **1** | `nodeDeterminedByIncidentSlices` · `emergentGraphCoheresOfFiberRespecting` · `emergentNodeSplitRefutesClosedCert` · `mutualConstitutionWitness` | `P1` 构造与阻障 | `Observation.agreeRefutesClosedCert` |
| **2** | `faithfulFieldImageGuidesViableAction` · `fieldImageNeverEqualsExhaustiveField` | `P2` 构造 / `P1` 阻障 | `Persistence.neutralPairGfpViability` · `Observation.agreeRefutesClosedCert` |
| **3** | `coerciveUniformityBlindsDistinctSlice` · `isolatedSilosFailSharedBase` · `intersubjectiveJointMirrorRestoresSharedBase` · `intersubjectiveTrilemmaWitness` · `crossContextScalarCollapseRefutesHarmony` | `P1` / `P3` 构造与阻障 | `Observation.wideningRefinesSeparates` · `Composition.totalRefutesCrossedRelations` |
| **4** | `sealedMapRefutedByDiagonalOpenness` · `OpenExtensionChain` · `openGenerativeRhythmInvariance` | `P4` 阻障与构造 | `Openness.gapUnsaid` · `Openness.endogenousSigmaGenesis` |
| **5** | `sharedMetaGrammarCalibratesDistinctAgents` | `P1` 构造 | — |
| **6** | `finiteFieldConsensusNeverCertifiesEternity` · `fieldImageIlluminatesWithoutCoercingBeing` | `P1` 阻障（`验 ⊭` / `独 ⊭`） | `Boundaries.soundPrefixMonitorPassesBad` · `ParamIndep.notEntails` |

---

## 本地离线复验命令

```bash
# 1. 四阶形式主干架构与 THEWAY.md 零 Lean 锚点防火墙检查
python3 -B -O formal/scripts/check_architecture.py

# 2. 零 Mathlib 独立内核编译（需无并发 lean/lake 进程）
cd formal/core-isolated && lake build Dao.Core.Extensions.IntersubjectiveField && lake build Dao.Core

# 3. 论文全量声明与行号锚点严格核查
python3 -B -O docs/papers/intersubjective-field-and-open-fixed-point/verify_citations.py --strict
```
