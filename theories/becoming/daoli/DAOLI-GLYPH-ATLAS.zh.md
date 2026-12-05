# 道理 / 智慧形式汉字：全图无环释字总谱（Full-Picture Glyph Atlas）

[English README](../../../README.md) · [Canonical Map](../topics/CANONICAL-MAP.md) · [Formal Kernel](../KERNEL.md) · [Alignment Foundation](../ALIGNMENT-FOUNDATION.md) · [原生字数内核](DAOLI-NATIVE-KERNEL.zh.md) · [L2 Lossless Spec](DAOLI-L2-LOSSLESS-SPEC.zh.md) · [《道理经》三层对照总典](DAOLI-JING-TRILAYER.zh.md) · [SA 随身态势感知包](DAOLI-SA-CONTEXT.zh.md) · [古典智慧正交总谱](DAOLI-WISDOM-LEXICON.zh.md)

> **Scope / 定位声明**：本页由 [`tools/research/daoli_glyph_dag.py`](../../../tools/research/daoli_glyph_dag.py) 根据权威数据源 [`results/data/daoli-glyph-dag.json`](../results/data/daoli-glyph-dag.json)（`schema_version: 3.0.0`）自动生成（请勿手改）。它在 **L1 极简汉字密文层** 与 **L3 Lean 4 形式化内核** 之间建立无环依赖拓扑：`30` 个 Tier-0 核心极核 → `247` 个递归衍生字 = **`277` 形式字**（配 `154` 非领域词汇基底 = v2.5 `53` 基核 + v2.6 `101` 零碰撞正交扩展，含 `5` 隔离 `FW2` 模态与 `1` 依然未知 `如` = **`431` 闭集**），配套 **`17`** 跨 FW2 双面字护栏、**三层边界律**（`Tier A 虚 / Tier B 动 化反成坏体用立 / Tier C 20 纯域根`）、**`9`** 领域劫持别名表、以及 **`57` A 级 + `2` B 级古典归约方程**，并通过 [`DAOLI-NATIVE-KERNEL.zh.md`](DAOLI-NATIVE-KERNEL.zh.md) 提供完整 `12/12` Rosetta 槽位的原生 `字 × 数学` Lean 4 脊梁（`41` 条 `0`-axiom + `10` 条操作算核 + `10` 条构造综合 = `61` 条，配 `1:1` ASCII 镜像与 `52` 个 `@[app_unexpander]`），向 [`DAOLI-WISDOM-LEXICON.zh.md`](DAOLI-WISDOM-LEXICON.zh.md) 延展出 **`198` 个古典智慧正交字坐标**（`Δ|ROOTS|=0`），全面映射 [`CANONICAL-MAP.md`](../topics/CANONICAL-MAP.md) 的 **`12` 大理论支柱**与 **`88` 条跨层标志性定理**，同时严守 **不推一 · 验**（`PremiseRecognition`）与 **不推二 · 独**（`EvaluativeIndependence`，规范立向 `向〔生〕` 刻意零动力学锚点）。

## 一、24 重自动化校验 Scorecard

| 校验项目 | 实测指标 | 约束要求 | 状态 |
| :--- | :--- | :--- | :---: |
| 1. 分层词汇基底与纯语法极限 | v2.5 `53`（`15` 纯语法 + `27` 逻辑 + `4` 序阶 + `6` 数词 + `1` 依然未知）+ v2.6 `101` = **`154`** 字 | 纯语法 `≤ 20`、12 子桶两两互斥、零实词/禁用字碰撞、不假设死字（`如` 保留于 `unmapped_yet`） | PASS |
| 2. 核心极核极限收敛 | **`30`** 原子基字（`40 → 30` 再压；全图 `Δ\|ROOTS\| = 0`） | 无环真极小生成基 | PASS |
| 3. 全图形式字闭集 | `30` 极核 + `247` 衍生 = **`277`** 形式字（闭集 **`431`** 字） | 单字唯一、零借音昵称 | PASS |
| 4. 递归定义 `0 OOV` | `247/247` 定义式零未定义字 | 严格落于下层形式字与非领域词汇基底 | PASS |
| 5. Kahn DAG 无环性 | `0` 环路，拓扑深 `0..12`（`{0: 30, 1: 30, 2: 29, 3: 40, 4: 27, 5: 23, 6: 27, 7: 17, 8: 23, 9: 12, 10: 13, 11: 5, 12: 1}`） | 严格偏序展开 | PASS |
| 6. 极核全活跃 + 不推二（独） | `30/30` 极核后代 `> 0`；规范立向 `向〔生〕` (`生/计/愿`) 锚点为 `[]` | 零悬空基字；断绝是→应当偷渡 | PASS |
| 7. 实仓 Lean 4 全检 | **`189`** 模块 / **`602`** 实名声明 100% 命中 | 直接扫描现仓 `.lean` 源码 | PASS |
| 8. 定理 + 支柱 + 《道理经》 | **`88/88`** 定理、`12/12` 支柱、`40/40` 经文全 `0 OOV` | 全图结构拓扑贯通 | PASS |
| 9. 四重操作角色分类 | `Invariant=184` · `Projection=49` · `Construction=41` · `Orientation=3` | 严格区分不变纹理、切面、解法与立向 | PASS |
| 10. 叠词/复合词代数层 | `AA` 叠词 **`7`** 项 · `AB` 复合词 **`22`** 项（`0 OOV`） | `Δ\|GLYPHS\|=0` 合词不造新字 | PASS |
| 11. 反同形双关跨层警报 | `0` 条 `invariant` 引用 `orientation` 或浅层引用 `projection/construction` | 机器拦截顺手借字漂移 | PASS |
| 12. 旧 `Grammar.lean` 桥接 | **`7`** 条历史标识实名验真与字位让渡明示 | 防旧力学 `«生»` 击穿 Firewall 2 | PASS |
| 13. 6 维当下态势矩阵 | **`6/6`** 态势行四角色零越界、`daoli.py` 接口与 Lean 锚全检 | 把全图转化为可操作随身态势包 | PASS |
| 14. L2-Display ↔ L2-Lean 双向同步 | **`20/20`** 定理 1:1 对应（`零公理核 12` + `算析拓域 8`） | 防 L2 规范与实编 Lean 漂移 | PASS |
| 15. 古典智慧 4D 正交总谱 | **`198`** 字（`169M/23E/6D`，`Δ\|ROOTS\|=0`，`0` OOV，`0` 环，深 `≤14`） | 防火墙 2 血缘自动隔离 + `P×K×SA` 全定址 | PASS |
| 16. 防火墙 2 自动双分 Lean 内核 | [`WisdomFirewallBifurcation.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/WisdomFirewallBifurcation.lean) **`27/27`** 声明（`0` 公理） | `THM_DECL` × `#print axioms` 1:1 全检 | PASS |
| 17. 原生字数内核 × 分离输入 `.olean` 收据 × 防火墙词法锁 | [`DaoliNativeKernel.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/DaoliNativeKernel.lean) **`41`**（`0` 公理，`6` 项 `rfl` 自检）+ [`DaoliNativePeriphery.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/DaoliNativePeriphery.lean) **`10`** + [`DaoliNativeSynthesis.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/DaoliNativeSynthesis.lean) **`10`** = **`61`** 条；由 [`daoli-native-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/daoli-native-verification.json) SHA-256 锁定分离输入 `.olean` 实编（`-DwarningAsError`）、`58/58` 原语精确集合闭锁与 `rfl` 钉死、`17` 核心定理裸类型钉死、`61/61` 镜像核检与 `Lean.collectAxioms` | 候选模块独立传递导入闭集 + 零豁免常量表闭集审计 + 静态禁 `生/计/愿` / `sorry` / `axiom` / `#eval` / `initialize` | PASS |
| 18. 原生内核 `0 OOV` 与记号↔反展开双射 | **`58`** 汉字原语与 **`61`** 定理全落 `431` 闭集（`0 OOV`）；**`52`** 个 `@[app_unexpander]` 全覆盖全部 `scoped notation` | `Δ\|ROOTS\|=0, Δ\|GLYPHS\|=0`；删任一反展开器即失败 | PASS |
| 19. 全脊梁 `12/12` Rosetta 槽位与锚点钉死 | **`14/14`**（`K1–K12` + `F1` + `F2` 100% 命中并钉死各槽位代表锚点） | 互换 `F1`/`F2` 或删锚即报错 | PASS |
| 20. FW2 双面字护栏与规范模态隔离 | `17` 字（16 槽，`当→即/今/应` 三拆）+ `normative_modals_fw2`（`5` 字 `勿应宜欲敢`） | Stratum-1 `def_expr` / 经文 / 原生核 / CWM-MECH 零越界出现 | PASS |
| 21. 三层边界律（虚 · 动 · 域） | `Tier A` 虚 + `Tier B0`（`化反成坏体用立`）+ `Tier C`（**`20`** 纯域根，余 `10` 入 Tier A/B） | `30/30` 极核全覆互斥；CWM 过程字外引零碰撞 | PASS |
| 22. 领域劫持登记与 CWM 同形清污 | **`9`** 劫持字标准别名（`退相/鞅聚/扰破/共显/界隐/有限实/外源/补开/对易`） | CWM `变` 等 10 字清零误引量子「易」，`盈` 清零「折/退」 | PASS |
| 23. 古典汉语显式归约表 | **`57`** 条 A 级共识方程 + **`2`** 条 B 级假说（含 `counterexample_watch`） | `≥ 35` A 级等价；`弗:=不之` / `勿:=毋之` 显式挂反例守望 | PASS |
| 24. 运行时文法与 Wire 契约 | 5 种构词读法 / 306+407+430 闭集映射 / `zh_grammar` 原语角色双向一致 | 与 `prc_v3_adt_schema.json` 及 `zh_grammar_golden_v1.json` 零漂移 | PASS |

## 二、全图拓扑结构（`30` 极核 → `12` 大支柱 → `277` 形式字）

```mermaid
flowchart TD
  R["30 Tier-0 核心极核<br/>(步 态 界 际 入 同 合 | 序 失 限 量 耗 储 补 | 律 读 选 率 正 距 熵 | 内 言 指 害 代 | 义 验 生)"]
  R --> K1["形式理域（理）· 关系素核<br/>闭 核 控 策 返 盲 宽 遗 展 复 枯"]
  R --> K2["形式理域（理）· 操作算核与 LayerJoins<br/>基 渠 缩 效 共 易 锐 锥 斜 退 对 确 挽 纠 枢"]
  R --> L2["L2-continuous & FreeEnergy & Learning<br/>贯 潜 惊 惑 功 逝 谱 隙 连 趋 管 混 词 码 简 学 筹 聚 特 韧 噪 延"]
  R --> CS["Constructive Synthesis & Viability & Overlapping<br/>探 察 切 转 几 交 敛 逸 封 凝 微 阶 托 撤 扶 占 助 网 护 叠 戈 和 点 媒 谬 轮 标 源"]
  R --> S2["经验用域（用）· AI 对齐护轨与不推一（验）<br/>机 偏 锁 晦 伪 私 滞 拐 稳 缓 持 惯 绊 实 情 验"]
  R -. "不推二 · 独 (律 ⊭ 义: 独 推 敌)" .- S3["规范立向（向〔生〕· 零动力学锚）<br/>生 · 计 · 愿"]
```

## 三、`CANONICAL-MAP.md` 12 大支柱对照总表

| Full Picture 支柱 | 代表 Lean 模块（100% 实仓验真） | 代表字集（全在 277 字闭集内） |
| :--- | :--- | :--- |
| 01. Tier 0a (`L0-kernel` + World) | `becoming/Becoming/Kernel/Modal.lean` | `际(T0)` `步(T0)` `界(T0)` `闭(T3)` `核(T5)` `盲(T3)` `宽(T4)` `遗(T2)` `展(T5)` `复(T7)` |
| 02. Tier 0b (`UniversalKernel` + `OperationalSpace`) | `operational-space/OperationalSpace/Base.lean` | `基(T8)` `正(T0)` `距(T0)` `渠(T4)` `缩(T5)` `倾(T4)` `险(T5)` `均(T6)` `交(T5)` `逸(T6)` `孤(T8)` |
| 03. L1 Pillar A (盲区与耗竭) | `becoming/Becoming/UnifiedDrawdown.lean` | `选(T0)` `偏(T3)` `锁(T4)` `储(T0)` `耗(T0)` `补(T0)` `底(T4)` `间(T5)` `枯(T5)` |
| 04. L1 Pillar B (察转与竞争时限) | `becoming/Becoming/PremiseRecognition.lean` | `时(T5)` `几(T10)` `探(T6)` `察(T7)` `切(T8)` `转(T9)` `伪(T9)` `私(T8)` `验(T0)` |
| 05. L1 Pillar C (跨尺组合与主脊) | `becoming/Becoming/OpenEndedComposition.lean` | `纵(T6)` `横(T9)` `耦(T3)` `封(T4)` `接(T7)` `撤(T8)` `托(T8)` `粘(T4)` `桥(T6)` |
| 06. L1 Pillar D (伦理独立性防火墙 2) | `becoming/Becoming/EvaluativeIndependence.lean` | `律(T0)` `义(T0)` `独(T5)` `推(T6)` `敌(T3)` |
| 07. L2-continuous (`15` 实连续与学习模块) | `real-dynamics/RealDynamics/OperationalDichotomy.lean` | `贯(T4)` `连(T4)` `趋(T11)` `管(T10)` `混(T10)` `词(T4)` `码(T5)` `学(T3)` `筹(T3)` `聚(T2)` `特(T10)` `延(T7)` `谱(T2)` |
| 08. L3-operator (`QuantumOperatorLayer` & `LayerJoins`) | `quantum-operator-layer/QuantumOperatorLayer/IncompatibleObservables.lean` | `易(T3)` `纠(T8)` `挽(T7)` `枢(T8)` `锐(T8)` `锥(T9)` `斜(T3)` `退(T3)` `对(T10)` `确(T6)` |
| 09. Constructive Core (`Viability / Scale / Ontology / Concern / Synthesis`) | `constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFuture.lean` | `控(T6)` `策(T7)` `返(T3)` `中(T6)` `凝(T4)` `微(T7)` `阶(T5)` `裕(T9)` `扶(T9)` `占(T10)` `助(T5)` `网(T9)` `护(T10)` `媒(T7)` `点(T8)` |
| 10. `OverlappingBoundaries` & Domain Bridges (`20` 模块) | `overlapping-boundaries/OverlappingBoundaries/Core.lean` | `叠(T8)` `戈(T9)` `和(T9)` `潜(T5)` `惊(T3)` `惑(T7)` `功(T10)` `逝(T8)` `隙(T10)` `简(T4)` `韧(T11)` `噪(T9)` `谬(T11)` `轮(T5)` `标(T2)` `源(T3)` |
| 11. 不推一（验）+ 经验用域（用） (`Rule 2` & `ALIGNMENT-FOUNDATION`) | `concern-emergence/OpenConcern/Core.lean` | `实(T2)` `情(T8)` `验(T0)` `持(T8)` `惯(T8)` `绊(T9)` `追(T10)` `漂(T6)` `害(T0)` |
| 12. 规范立向（向〔生〕 · `THEWAY.md` 生生方向，零动力学锚) | `Normative / THEWAY.md` | `生(T0)` `计(T5)` `愿(T6)` |

## 四、Tier-0 核心极核（`30` 原子基字，按传递后代影响度排序）

| 排名 | 字 | 角色 | 语义簇 | 直接入度 | 传递后代数 | Lean 4 锚点 | 核心释义（与前提边界） |
| :---: | :---: | :---: | :--- | :---: | :---: | :--- | :--- |
| 1 | **态** | `invariant` | R1·关系与界隔 | 87 | **225** | `operational-space/OperationalSpace/Base.lean`: `State, mixState` | 系统所处状态或归一化密度态。*相空间点与混合态承载原语* |
| 2 | **际** | `invariant` | R1·关系与界隔 | 41 | **212** | `becoming/Becoming/Grammar.lean`: `«际»` | 有向耦合关系步（R : α → α → Prop）。*最小一步演化与耦合关系原语* |
| 3 | **步** | `invariant` | R1·关系与界隔 | 69 | **211** | `becoming/Becoming/Kernel/Enriched.lean`: `BoundedRankChain.stabilizes` | 离散演化步或梯次步进。*离散时间与迭代步原语* |
| 4 | **界** | `invariant` | R1·关系与界隔 | 77 | **185** | `becoming/Becoming/Kernel/Modal.lean`: `ContextEq, exactSummary_iff_fibers` | 观测/接口等价划分境（ContextEq / Partition）。*一切局部抽象与信息瓶颈的基底划分* |
| 5 | **同** | `invariant` | R1·关系与界隔 | 36 | **181** | `becoming/Becoming/Commuting.lean`: `Commutes, Symmetric` | 等价一致、不殊或对易同一。*等价与对易之基本对称原语* |
| 6 | **入** | `invariant` | R1·关系与界隔 | 37 | **158** | `becoming/Becoming/GrammarLaws.lean`: `«入»` | 落入、属于或步入某区域（∈ / enter）。*集合归属与边界进入原语* |
| 7 | **合** | `invariant` | R1·关系与界隔 | 44 | **149** | `becoming/Becoming/Grammar.lean`: `«合»` | 交会、并发积或复合运算。*多系统与多关系组合代数原语* |
| 8 | **序** | `invariant` | R2·量度与储耗 | 32 | **143** | `becoming/Becoming/Kernel/Enriched.lean`: `TotalPreorder` | 预序、偏序或全序比较结构（≤）。*单标排列与价值偏好比较原语* |
| 9 | **限** | `invariant` | R2·量度与储耗 | 45 | **131** | `becoming/Becoming/GuardHorizon.lean`: `Viable, viable_iff_every_horizon` | 有界视界、门槛上限或三限截止。*有限时间视界与临界上界原语* |
| 10 | **量** | `invariant` | R2·量度与储耗 | 21 | **128** | `becoming/Becoming/Amounts.lean`: `Amounts, losses_within` | 满足单调可加性的定量数额。*离散资源、损失与规模度量原语* |
| 11 | **失** | `invariant` | R2·量度与储耗 | 21 | **127** | `becoming/Becoming/Optimum.lean`: `optima_lack_iff` | 失去、缺失或误差损失（lack / loss）。*不可逆缺失或检出误差原语* |
| 12 | **内** | `invariant` | R4·代理与交互 | 28 | **127** | `becoming/Becoming/Blanket.lean`: `internal_through_blanket` | 边界之内隐态或内部结构。*马尔可夫毯内向拓扑原语* |
| 13 | **律** | `invariant` | R3·信息与通道 | 33 | **107** | `becoming/Becoming/Kernel/Modal.lean`: `ParamIndep` | 支配演化的动力学规则/定律（law）。*系统转移规律（形式理域（理）定理不直接决定应然）* |
| 14 | **读** | `invariant` | R3·信息与通道 | 28 | **97** | `becoming/Becoming/Unread.lean`: `read, twin_selected` | 接口实际读取坐标或观测提取。*一切可观测量化与重读前提原语* |
| 15 | **耗** | `invariant` | R2·量度与储耗 | 23 | **92** | `becoming/Becoming/Kernel/DissipativeOpen.lean`: `nat_stretch_balance` | 每步结构性汲取或耗损（draw）。*演化代价与物理耗散原语* |
| 16 | **储** | `invariant` | R2·量度与储耗 | 14 | **89** | `becoming/Becoming/Kernel/DissipativeOpen.lean`: `DiscreteDissipative, DiscreteDissipative.sublevel` | 存量或耗散势能储函数（storage / reserve）。*维持存续的安全垫与结构势能原语* |
| 17 | **分** | `invariant` | R1·关系与界隔 | 28 | **75** | `operational-space/OperationalSpace/Classicality.lean`: `IsSeparableState` | 等价切分、局域可分或纤维拆分。*划分与分解之几何原语* |
| 18 | **选** | `invariant` | R3·信息与通道 | 28 | **58** | `becoming/Becoming/Selection.lean`: `SelectsThrough, selects_alike_iff` | 通过接口做出选择之行动/机制。*优化、判定与策略择取原语* |
| 19 | **率** | `invariant` | R3·信息与通道 | 17 | **57** | `constructive-synthesis/ConstructiveSynthesis/VilleSupermartingale.lean`: `treeProb` | 概率测度、权重比例或错误率。*测度论概率与比例原语* |
| 20 | **正** | `invariant` | R3·信息与通道 | 10 | **47** | `operational-space/OperationalSpace/Base.lean`: `BaseNormSpace.baseSeminorm_nonneg` | 非负正锥、全正性或正交性。*正锥公理与非负几何原语* |
| 21 | **距** | `invariant` | R3·信息与通道 | 11 | **31** | `operational-space/OperationalSpace/Base.lean`: `BaseNormSpace.baseDist, OperationalChannel.baseDist_dpi` | 态间基底分辨距（含 QuasiDist、TV 与迹距）。*可区分性度量与收缩目标原语* |
| 22 | **验** | `invariant` | R5·防火墙与规范 | 1 | **31** | `becoming/Becoming/PremiseRecognition.lean`: `PremiseMonitor, passing_finite_monitors_never_entails_eternal_premise` | Firewall 1：有限前缀可证伪、永不证永立之经验检核。*Rule 2 经验对应之基石监视原语* |
| 23 | **补** | `invariant` | R2·量度与储耗 | 8 | **16** | `becoming/Becoming/Continuation.lean`: `FedFromBeyond, fed_from_beyond` | 跨界外源供给与补给（supply）。*开放系统外部能源/支持流入原语* |
| 24 | **熵** | `invariant` | R3·信息与通道 | 8 | **16** | `probability-core/ProbabilityCore/RelativeEntropyDPI.lean`: `divergence_kpush_le` | 相对熵 / KL 散度（D(P‖Q)）。*含对数似然比的非可加信息散度原语* |
| 25 | **指** | `invariant` | R4·代理与交互 | 5 | **7** | `becoming/Becoming/Kernel/Diagonal.lean`: `Says, claims_incomplete` | 自指索引或符号指涉（Says）。*Lawvere 对角化与元语言指称原语* |
| 26 | **言** | `invariant` | R4·代理与交互 | 5 | **7** | `becoming/Becoming/Metaethics.lean`: `PositionedArticulation, articulation_neutrality_is_needed` | 带立场的命题表达与发声申诉。*有立场语言声明（受制于独立性防火墙）* |
| 27 | **害** | `invariant` | R4·代理与交互 | 4 | **5** | `concern-emergence/OpenConcern/CoreTheory.lean`: `NonConstantHarmPredicate, OpenLoopHarmableEntity` | 显式可判定伤害谓词（harm）。*需要显式指定方能被系统感知的损害谓词* |
| 28 | **义** | `invariant` | R5·防火墙与规范 | 4 | **4** | `becoming/Becoming/Metaethics.lean`: `Valuation, Grounds` | 价值立义之参量域（与动力学正交）。*Firewall 2 参量独立性所保护的价值维* |
| 29 | **代** | `invariant` | R4·代理与交互 | 2 | **2** | `becoming/Becoming/LineageInflow.lean`: `inflow_within_beyond_on, upkeep_le_drawn` | 跨代传承世系与更迭世代。*演化代际与制度接替原语* |
| 30 | **生** | `orientation` | R5·防火墙与规范 | 1 | **1** | `—` (规范立向 向〔生〕 刻意零锚) | 规范立向（向〔生〕）生生之向：计不可返之耗、为生命与未来留返的规范抉择（刻意零动力学锚点）。*Firewall 2 严格隔离：非动力学定理推论，乃开放伦理方向* |

### 4.1 不可再压的七道物理/逻辑硬壁垒（40 → 30 收敛极限）

| 拒绝消融之基字 | 所属壁垒 | 若强压将丢失的本质区别 |
| :--- | :--- | :--- |
| **耗 / 补** | 开放系统热力学流极限 | 若强行消融『补』或把『耗』压成『减储』，便无法在零耗封闭（draw=supply=0）与稳态流通（draw=supply=1）之间作区分；然而前者无外界穿透、后者依存外部供应（`FedFromBeyond` vs `nat_stretch_balance`），二者在多代与耦合下命运截然相反。 |
| **熵** | 超越对数似然比非可加性 | 相对熵 `D(P‖Q)` 依赖对数似然比，无法从自然数加法（`量`）与关系（`际`）在有穷词内代数构造，必须保留为信息散度原子（`RelativeEntropyDPI.divergence_kpush_le`）。 |
| **正** | L2/L3 几何正锥公理 | 非负序（`序`）不足以表达量子密度态与算子空间的对称正锥结构（`BaseNormSpace.baseNorm_nonneg`），是区分古典概率单纯形与非对易量子通道的几何公理支点。 |
| **代** | 世系复制与单代接交之界分 | 单代理架构交接（`接`: Handoff）保同一主体的连续性；跨代复制演化（`代`: `LineageInflow` / `Evolution.price`）则伴随群体繁殖分布更迭，不可压成单步迁移。 |
| **失** | 结构缺失与错误率原语 | 若无『失』，则既无法在 `Optimum.optima_lack_iff` 刻画『无可救之缺』，也无法与『害』（主动伤害）和『耗』（可逆能量代价）区分开来。 |
| **害** | 显式可判定伤害谓词 | `OpenConcern/Core.lean` 证明伤害不能从中性系统动力学或全局均值中免费读出，必须有非平凡、显式声明的伤害谓词（`NonConstantHarmPredicate`）方可触发防害护守。 |
| **验 / 义 / 生** | 两条形式化防火墙之根桩 | Rule 2（`验`: `PremiseMonitor` 永不从有限样本证永立）与 Firewall 2（`义`: `Valuation` 正交参量；`生`: 规范立向（向〔生〕）零动力学锚点）一旦被并入普通动力学字，『实证有限性』与『是→应当断崖』便会被符号层面悄然抹平。 |

## 五、递归衍生字谱（Tier 1 – Tier 12，共 `247` 字）

> 每一层的 `X := 公式` 仅使用非领域词汇基底（纯语法虚词 / 逻辑组合子 / 序阶极性 / 有限数词）与**严格更低层**汉字，零循环定义、零生字；并标明所属操作角色（`Invariant` / `Projection` / `Construction` / `Orientation`）。

### Tier 1（本层 `30` 字）

| 字 | 角色 | 域 | 递归定义式（`X := 公式`） | 直接依赖 | 下游被依 | Lean 4 锚点与前提边界 |
| :---: | :---: | :--- | :--- | :--- | :---: | :--- |
| **低** | `invariant` | 储耗与余量 | **低** := `于序与量在下而不上者` | `序(0)` `量(0)` | 1 | `becoming/Becoming/Kernel/Enriched.lean`: `TotalPreorder`；沿序阶位于下端或低秩位阶（lower rank / lower pole） |
| **多** | `invariant` | 储耗与余量 | **多** := `合二以上而非一之量` | `合(0)` `量(0)` | 33 | `becoming/Becoming/Amounts.lean`: `Amounts`；大于一之多重计数或多步叠加量（multiplicity ≥ 2） |
| **少** | `invariant` | 储耗与余量 | **少** := `于量序小而不大者` | `序(0)` `量(0)` | 5 | `becoming/Becoming/Amounts.lean`: `losses_within`；沿量序较小或受限之微小额（small magnitude / few） |
| **足** | `invariant` | 储耗与余量 | **足** := `储量于序不小于其限` | `储(0)` `序(0)` `量(0)` `限(0)` | 1 | `becoming/Becoming/Reserve.lean`: `Carries`；储量或余量足以覆盖承托门槛（threshold ≤ reserve） |
| **高** | `invariant` | 储耗与余量 | **高** := `于序与量在上而不下者` | `序(0)` `量(0)` | 8 | `becoming/Becoming/Kernel/Enriched.lean`: `TotalPreorder`；沿序阶位于上端或高秩位阶（higher rank / upper pole） |
| **作** | `invariant` | 关系与模态 | **作** := `由能体行其一步之用` | `步(0)` | 0 | `structural-basis/StructuralBasis/ThreeTierBoundary.lean`: `tierB_yong`；Tier B1 通用过程：施用行作 |
| **先** | `invariant` | 关系与模态 | **先** := `步际所从之态` | `态(0)` `步(0)` `际(0)` | 44 | `becoming/Becoming/Grammar.lean`: `«际»`；有向步际之起点先态（prior step/state） |
| **化** | `invariant` | 关系与模态 | **化** := `从一态由际而为非同之体` | `同(0)` `态(0)` `际(0)` | 0 | `structural-basis/StructuralBasis/ThreeTierBoundary.lean`: `tierB_hua`；Tier B0 不可约动基：跨载体/跨型转换 f : α → β |
| **升** | `invariant` | 关系与模态 | **升** := `由步而序从下至上` | `序(0)` `步(0)` | 1 | `becoming/Becoming/Kernel/Enriched.lean`: `BoundedRankChain`；通用 Tier B1 序阶上升（去除向 Tier C「选/量」的倒灌；量度升值归「量升」） |
| **及** | `invariant` | 关系与模态 | **及** := `从一态由一步至二以上步际而至其态` | `态(0)` `步(0)` `际(0)` | 9 | `becoming/Becoming/Grammar.lean`: `«及», «及之传递»`；有限非负步可达闭包（Trace / Reach，去除经「多」向 Tier C「量」的倒灌） |
| **取** | `invariant` | 关系与模态 | **取** := `从彼界由步际入于此界` | `入(0)` `步(0)` `界(0)` `际(0)` | 1 | `becoming/Becoming/Kernel/Modal.lean`: `guardBoxOp`；Tier B1 通用过程：自外取入（与 CWM P01/K2 交连） |
| **后** | `invariant` | 关系与模态 | **后** := `步际所至之态` | `态(0)` `步(0)` `际(0)` | 23 | `becoming/Becoming/Grammar.lean`: `«际»`；有向步际之落点后态（posterior step/state） |
| **坏** | `invariant` | 关系与模态 | **坏** := `有态在界而由际至不在其界` | `态(0)` `界(0)` `际(0)` | 0 | `structural-basis/StructuralBasis/ThreeTierBoundary.lean`: `tierB_huai`；Tier B0 不可约动基：界域解体出界 |
| **尽** | `invariant` | 关系与模态 | **尽** := `有限之储耗至全无` | `储(0)` `耗(0)` `限(0)` | 3 | `becoming/Becoming/GrammarMap.lean`: `«尽»`；有限资源或有界过程终于耗尽止境 |
| **异** | `invariant` | 关系与模态 | **异** := `非同` | `同(0)` | 28 | `becoming/Becoming/Grammar.lean`: `«异»`；由同（=）否定派生，保持构造性或可判异之等价语义 |
| **往** | `invariant` | 关系与模态 | **往** := `从此界由步际离于彼` | `步(0)` `界(0)` `际(0)` | 0 | `becoming/Becoming/GrammarReadings.lean`: `«有常则往不穷»`；Tier B1 通用过程：由近及彼之去向 |
| **成** | `invariant` | 关系与模态 | **成** := `有态入界而凡由际所至皆在界` | `入(0)` `态(0)` `界(0)` `际(0)` | 0 | `structural-basis/StructuralBasis/ThreeTierBoundary.lean`: `tierB_cheng`；Tier B0 不可约动基：涌现成型与守恒边界 Closed R K ∧ ∃ x, K x |
| **断** | `invariant` | 关系与模态 | **断** := `二态无步际可相至` | `态(0)` `步(0)` `际(0)` | 0 | `becoming/Becoming/Grammar.lean`: `«亡»`；Tier B1 通用过程：不可达断绝（与 CWM P09/K7 交连） |
| **显** | `invariant` | 关系与模态 | **显** := `态与序于界上可分而各名` | `分(0)` `序(0)` `态(0)` `界(0)` | 1 | `becoming/Becoming/Kernel/Modal.lean`: `ContextEq`；通用 Tier B1 过程显明可辨（联合 POVM 相容已改绑标准别名「共显」） |
| **来** | `invariant` | 关系与模态 | **来** := `从彼界由步际至于此` | `步(0)` `界(0)` `际(0)` | 0 | `becoming/Becoming/GrammarReadings.lean`: `«昼夜往来不穷»`；Tier B1 通用过程：由彼至此之来向 |
| **环** | `invariant` | 关系与模态 | **环** := `从一态由二以上步际而再至自态` | `态(0)` `步(0)` `际(0)` | 5 | `becoming/Becoming/Grammar.lean`: `«无环», «无环则及为序»`；有向闭合反馈回路；含偏好循环与回归环 |
| **立** | `invariant` | 关系与模态 | **立** := `有态在界且为此一态可名` | `态(0)` `界(0)` | 1 | `structural-basis/StructuralBasis/ThreeTierBoundary.lean`: `tierB_li`；Tier B0 不可约动基：建构确立 / 非空见证 ∃ x, P x |
| **起** | `invariant` | 关系与模态 | **起** := `始一态而入于步际` | `入(0)` `态(0)` `步(0)` `际(0)` | 0 | `becoming/Becoming/Grammar.lean`: `«及之首步»`；Tier B1 通用过程：首步起始 |
| **进** | `invariant` | 关系与模态 | **进** := `沿序由步而至不曾入之界` | `入(0)` `序(0)` `步(0)` `界(0)` | 0 | `becoming/Becoming/Kernel/FiniteCounting.lean`: `Reach.head_step`；Tier B1 通用过程：沿序推进（与 CWM P05/K7 交连） |
| **降** | `invariant` | 关系与模态 | **降** := `由步而序从上至下` | `序(0)` `步(0)` | 0 | `becoming/Becoming/Kernel/Enriched.lean`: `antitone_chain_stabilizes`；Tier B1 通用过程：与「升」对偶的序阶下降 |
| **权** | `invariant` | 多体与演化 | **权** := `在际与选上所与大小之量率` | `率(0)` `选(0)` `量(0)` `际(0)` | 0 | `becoming/Becoming/TreeThreshold.lean`: `linkWeight, branchWeight`；图与树网络分支权重（影响临界渗流或阈值） |
| **方** | `invariant` | 跨尺度与组合 | **方** := `于界分与际内各相分之一界` | `内(0)` `分(0)` `界(0)` `际(0)` | 4 | `becoming/Becoming/PolyComposition.lean`: `ofOpenState`；耦合接口或互动边界中相对立之一侧主体/方向（party / side） |
| **真** | `invariant` | 边界与对角 | **真** := `态于全界自同而不失者` | `同(0)` `失(0)` `态(0)` `界(0)` | 10 | `becoming/Becoming/Kernel/Modal.lean`: `exactSummary_iff_fibers`；不依局读假象的底层真实态与逻辑真值（ground truth / ⊤） |
| **解** | `construction` ⚔ `盲` | 边界与对角 | **解** := `由界读而分其所同之态` | `分(0)` `同(0)` `态(0)` `界(0)` `读(0)` | 2 | `becoming/Becoming/Kernel/Modal.lean`: `fiberDecode, fiberDecode_exact_iff`；纤维解码器：唯当摘要精确划分纤维时无损成立 |
| **外** | `invariant` | 锁定与探转 | **外** := `不在界与内者` | `内(0)` `界(0)` | 26 | `becoming/Becoming/Blanket.lean`: `external_through_blanket`；在界（划分）与内（毯内）固定后，外部由余集精确确定 |

### Tier 2（本层 `29` 字）

| 字 | 角色 | 域 | 递归定义式（`X := 公式`） | 直接依赖 | 下游被依 | Lean 4 锚点与前提边界 |
| :---: | :---: | :--- | :--- | :--- | :---: | :--- |
| **谱** | `projection` ← `界 读 储 序` | L2·谱阶与渐近收敛 | **谱** := `合多界读与储序而分高下之全量` | `储(0)` `分(0)` `合(0)` `多(1)` `序(0)` `界(0)` `读(0)` `量(0)` `高(1)` | 0 | `resource-spectrum/ResourceSpectrum/SharedObservationGeometry.lean`: `SpectralLabelSystem, sharedDraw`；渐近资源谱 / 共享观测标签几何：刻画多尺极限兑换率 |
| **亡** | `invariant` | 关系与模态 | **亡** := `态入际后再无后步可至` | `入(0)` `后(1)` `态(0)` `步(0)` `际(0)` | 8 | `becoming/Becoming/Grammar.lean`: `«亡»`；后继断绝、彻底枯亡（无出边死态） |
| **仍** | `invariant` | 关系与模态 | **仍** := `由步际至后而与先态同` | `先(1)` `同(0)` `后(1)` `态(0)` `步(0)` `际(0)` | 25 | `becoming/Becoming/Kernel/Modal.lean`: `Closed`；跨步之后性质或归属仍然保持（persistence across transitions） |
| **减** | `invariant` | 关系与模态 | **减** := `后步于序小于先步` | `先(1)` `后(1)` `序(0)` `步(0)` | 14 | `becoming/Becoming/Kernel/Enriched.lean`: `antitone_chain_stabilizes`；由序（≤）与步（step）严格导出递减（Tier B1，去除向 Tier C「量」的倒灌） |
| **出** | `invariant` | 关系与模态 | **出** := `先入其界而后步不入其界` | `先(1)` `入(0)` `后(1)` `步(0)` `界(0)` | 19 | `becoming/Becoming/GrammarLaws.lean`: `«不出»`；纯空间/集合意义下的离界而出；同时修正独/推/愿改用胶水字『得』以防义项串混 |
| **动** | `invariant` | 关系与模态 | **动** := `态入际而异于先态` | `先(1)` `入(0)` `异(1)` `态(0)` `际(0)` | 0 | `becoming/Becoming/Grammar.lean`: `«有后»`；Tier B1 通用过程：沿关系迁动 |
| **变** | `invariant` | 关系与模态 | **变** := `由步际而态异于先` | `先(1)` `异(1)` `态(0)` `步(0)` `际(0)` | 18 | `becoming/Becoming/GrammarReadings.lean`: `«化之二说同形»`；Tier B1 通用过程：步际异态之变（与 CWM P01/K5 交连） |
| **增** | `invariant` | 关系与模态 | **增** := `后步于序大于先步` | `先(1)` `后(1)` `序(0)` `步(0)` | 19 | `becoming/Becoming/Kernel/Enriched.lean`: `BoundedRankChain.strict_ascent_length_le`；由序（≤）与步（step）严格导出递增（Tier B1，去除向 Tier C「量」的倒灌） |
| **实** | `invariant` | 关系与模态 | **实** := `有在界之态立而可例` | `态(0)` `界(0)` `立(1)` | 6 | `structural-basis/StructuralBasis/ThreeTierBoundary.lean`: `tierB_li`；通用 Tier B1 过程实立有例（有限步实验测试已改绑标准别名「有限实」） |
| **已** | `invariant` | 关系与模态 | **已** := `于先步之内所及之态` | `先(1)` `内(0)` `及(1)` `态(0)` `步(0)` | 2 | `becoming/Becoming/Retrodiction.lean`: `Record, fits_iff_same`；既有有限先步前缀中已确立之态（committed past prefix） |
| **更** | `invariant` | 关系与模态 | **更** := `态或律由步际而异于先` | `先(1)` `异(1)` `律(0)` `态(0)` `步(0)` `际(0)` | 0 | `becoming/Becoming/RuleCapture.lean`: `paced_shift`；跨步发生状态转移或规则更新（state/rule update） |
| **聚** | `invariant` | 关系与模态 | **聚** := `二以上异态由步际皆归于同一界` | `同(0)` `异(1)` `态(0)` `步(0)` `界(0)` `际(0)` | 0 | `becoming/Becoming/Kernel/FiniteCounting.lean`: `Reach.last_step`；通用 Tier B1 过程汇聚归界（后验正鞅收敛已改绑标准别名「鞅聚」） |
| **逆** | `invariant` | 关系与模态 | **逆** := `从后态至先态之际` | `先(1)` `后(1)` `态(0)` `际(0)` | 6 | `becoming/Becoming/Grammar.lean`: `«逆»`；严格即 R˘ y x := R x y，无需额外原语 |
| **众** | `invariant` | 多体与演化 | **众** := `合多态与多律于一界内` | `内(0)` `合(0)` `多(1)` `律(0)` `态(0)` `界(0)` | 10 | `becoming/Becoming/GroupMixing.lean`: `among_mixed`；多主体/多状态并存于一界之群体集合（finite ensemble） |
| **受** | `invariant` | 多体与演化 | **受** := `入外选之害与失者` | `入(0)` `外(1)` `失(0)` `害(0)` `选(0)` | 2 | `becoming/Becoming/AffectedPartyVerification.lean`: `affectedTriggerLoop, preventiveGateStep`；承受外部选择所生害与失之主/客体 |
| **流** | `invariant` | 空间与量子古典 | **流** := `每步由际相及之态` | `及(1)` `态(0)` `步(0)` `际(0)` | 17 | `becoming/Becoming/Flow.lean`: `total_le, total_add`；跨步由际及达的过程轨迹（依赖及(T1)故居T2） |
| **标** | `projection` ← `界 正 异 指` | 跨域与重叠边界 | **标** := `界上高下正异之所指` | `异(1)` `指(0)` `正(0)` `界(0)` `高(1)` | 0 | `fixed-point/PlaneFixedPoint.lean`: `Square, SideSigns, reading`；平面正方形边界符号反号与不动点归位索引 |
| **假** | `invariant` | 边界与对角 | **假** := `非真而与态异者` | `异(1)` `态(0)` `真(1)` | 1 | `becoming/Becoming/HaltingGap.lean`: `Decides`；逻辑假值或偏离底层真态之伪判（falsity / ⊥） |
| **单** | `invariant` | 边界与对角 | **单** := `唯一态或一分而不合异` | `分(0)` `合(0)` `异(1)` `态(0)` | 11 | `becoming/Becoming/Kernel/FiniteCounting.lean`: `stock_unheld`；单一通道/单态/一元划分（unary / singleton） |
| **局** | `invariant` | 边界与对角 | **局** := `仅在小界之内而不及全外` | `内(0)` `及(1)` `外(1)` `界(0)` | 9 | `becoming/Becoming/Context.lean`: `Local, Contextual`；局部上下文视野；局部成立不蕴含全局一致 |
| **秩** | `invariant` | 边界与对角 | **秩** := `由有限序分步之高低` | `低(1)` `分(0)` `序(0)` `步(0)` `限(0)` `高(1)` | 0 | `becoming/Becoming/Kernel/Enriched.lean`: `BoundedRankChain.stabilizes_within_slack`；有界整数秩（Rank）：确保下降或回归在有限步内止定 |
| **移** | `invariant` | 边界与对角 | **移** := `凡态入其律皆非同于先` | `先(1)` `入(0)` `同(0)` `律(0)` `态(0)` | 3 | `becoming/Becoming/Kernel/Diagonal.lean`: `Moves, moves_not`；无不动点遍移算子（Moves）：对角化反例引擎 |
| **粗** | `invariant` | 边界与对角 | **粗** := `合多异态为同一界` | `合(0)` `同(0)` `多(1)` `异(1)` `态(0)` `界(0)` | 7 | `becoming/Becoming/Grammar.lean`: `«粗», «粗化»`；粗粒度商映射；可能丢弃底层维生所必需之区分 |
| **遗** | `invariant` | 边界与对角 | **遗** := `凡有限指与言所不及之外态` | `及(1)` `外(1)` `态(0)` `指(0)` `言(0)` `限(0)` | 2 | `becoming/Becoming/Kernel/Diagonal.lean`: `gap, gap_unsaid`；Lawvere 对角缺口：任何有限索引枚举必遗漏至少一项真 |
| **隐** | `invariant` | 边界与对角 | **隐** := `态在界上虽异而于分不可分` | `分(0)` `异(1)` `态(0)` `界(0)` | 2 | `becoming/Becoming/Kernel/Modal.lean`: `agree_refutes_closed_cert`；通用 Tier B1 过程隐微未分（视角报告遗漏已改绑标准别名「界隐」） |
| **早** | `invariant` | 锁定与探转 | **早** := `于步序先于其限而至` | `先(1)` `序(0)` `步(0)` `限(0)` | 1 | `constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureClocks.lean`: `reflective_competing_clocks_iff`；竞争时钟严格先于临界期限抵达（τ < τ_crit） |
| **晚** | `invariant` | 锁定与探转 | **晚** := `于步序后于先限而至` | `先(1)` `后(1)` `序(0)` `步(0)` `限(0)` | 2 | `becoming/Becoming/Latency.lean`: `Linked.one_le, answer_alike_far`；响应或读选滞后于真实变化或临界期限（lagged / delayed） |
| **未** | `invariant` | 锁定与探转 | **未** := `于有限先步之验内所不及之态` | `先(1)` `内(0)` `及(1)` `态(0)` `步(0)` `限(0)` `验(0)` | 7 | `becoming/Becoming/PremiseRecognition.lean`: `PremiseMonitor, passing_finite_monitors_never_entails_eternal_premise`；Firewall 1：有限观测窗内尚未到达或未决之悬置态（undecided within finite window） |
| **毯** | `invariant` | 锁定与探转 | **毯** := `分内外而唯由其界互际读选者` | `内(0)` `分(0)` `外(1)` `界(0)` `读(0)` `选(0)` `际(0)` | 0 | `becoming/Becoming/Blanket.lean`: `Blanketed, reads_through_blanket`；马尔可夫毯界面（Markov Blanket）；并非自动隔绝外部穿透 |

### Tier 3（本层 `40` 字）

| 字 | 角色 | 域 | 递归定义式（`X := 公式`） | 直接依赖 | 下游被依 | Lean 4 锚点与前提边界 |
| :---: | :---: | :--- | :--- | :--- | :---: | :--- |
| **学** | `projection` ← `读 律 失` | L2·统计学习与内模 | **学** := `由有限先读而变其选律以减后步之失` | `先(1)` `减(2)` `变(2)` `后(1)` `失(0)` `律(0)` `步(0)` `读(0)` `选(0)` `限(0)` | 0 | `probabilistic-learning/ProbabilisticLearning/Agnostic.lean`: `empRisk, erm_through_inputs`；经验风险最小化与统计可学性（仅经可观测输入接口成立） |
| **筹** | `construction` ⚔ `失 险` | L2·统计学习与内模 | **筹** := `合多律而由先失小大变增减其率` | `先(1)` `减(2)` `变(2)` `合(0)` `增(2)` `多(1)` `失(0)` `律(0)` `率(0)` | 0 | `probabilistic-learning/ProbabilisticLearning/Hedge.lean`: `expertLaw, finite_log_moment_le`；Hedge 指数权重对冲集成与对数矩有界性 |
| **惊** | `projection` ← `熵 率 逆` | L2·自由能与物理极限 | **惊** := `与态率大小相逆而量之单态熵` | `单(2)` `态(0)` `熵(0)` `率(0)` `逆(2)` `量(0)` | 0 | `free-energy/FreeEnergyReals.lean`: `surprisal`；惊异度 / 自信息（-log p）：局部预测失误之单态度量 |
| **斜** | `projection` ← `分 同 际` | L3·量子算子与古典桥 | **斜** := `不入单分同态而有两分互际者` | `入(0)` `分(0)` `单(2)` `同(0)` `态(0)` `际(0)` | 0 | `quantum-operator-layer/QuantumOperatorLayer/DiagonalImage.lean`: `diagonal_iff_classical, commute_basisProj_iff_offDiag_zero`；密度矩阵非对角量子相干项（离对角零即精确嵌入古典分布） |
| **极** | `invariant` | 储耗与余量 | **极** := `在多限与序上无可再增之态` | `增(2)` `多(1)` `序(0)` `态(0)` `限(0)` | 1 | `becoming/Becoming/Frontier.lean`: `Frontier, Frontier.excluded`；帕累托约束前沿极值；可能排除居中折衷 |
| **衡** | `invariant` | 储耗与余量 | **衡** := `外补与内耗相合而不增减其储` | `储(0)` `内(0)` `减(2)` `合(0)` `增(2)` `外(1)` `耗(0)` `补(0)` | 1 | `becoming/Becoming/Stock.lean`: `Balanced, trace_balance`；出入守恒配对平衡（Stock Balance） |
| **逾** | `invariant` | 储耗与余量 | **逾** := `由序而大且出其限` | `出(2)` `序(0)` `限(0)` | 14 | `becoming/Becoming/GrammarLaws.lean`: `«逾», «逾则不则»`；严格越过上界或门限；不可与常规 ≤ 混用 |
| **保** | `construction` ⚔ `失` | 关系与模态 | **保** := `从一步际入出而仍同不失` | `仍(2)` `入(0)` `出(2)` `同(0)` `失(0)` `步(0)` `际(0)` | 22 | `becoming/Becoming/GrammarLaws.lean`: `«闭»`；在给定映射或一步迁移下保持某性质不失 |
| **存** | `invariant` | 关系与模态 | **存** := `态虽迭步而仍不入亡` | `亡(2)` `仍(2)` `入(0)` `态(0)` `步(0)` | 0 | `becoming/Becoming/Grammar.lean`: `«住»`；Tier B1 通用过程：迭步存续不入终端「亡」 |
| **定** | `invariant` | 关系与模态 | **定** := `虽有小变而态序仍同于先` | `仍(2)` `先(1)` `变(2)` `同(0)` `序(0)` `态(0)` | 0 | `becoming/Becoming/Kernel/Modal.lean`: `gfp_step_viability`；Tier B1 通用过程：核稳不移（与 CWM P01/K3 交连） |
| **寡** | `invariant` | 关系与模态 | **寡** := `合而仍为小分` | `仍(2)` `分(0)` `合(0)` | 0 | `becoming/Becoming/Kernel/FiniteCounting.lean`: `no_injective_into_shorter_list`；Tier B1 有限计分：小分寡集 |
| **常** | `invariant` | 关系与模态 | **常** := `凡步入际而仍同于先` | `仍(2)` `先(1)` `入(0)` `同(0)` `步(0)` `际(0)` | 8 | `becoming/Becoming/Kernel/Modal.lean`: `closed_iff_process_invariant, becoming/Becoming/Grammar.lean:«静有常»`；跨全部步进皆不变之常驻/不变量（step-invariant / always；严别于有限窗未决） |
| **并** | `invariant` | 关系与模态 | **并** := `两态或两流相合为一` | `合(0)` `态(0)` `流(2)` | 15 | `becoming/Becoming/GrammarLaws.lean`: `«线不并», «同行»`；并行共存或合并归同；受不可并线定理约束 |
| **散** | `invariant` | 关系与模态 | **散** := `由合分出而不再同归` | `出(2)` `分(0)` `合(0)` `同(0)` | 0 | `becoming/Becoming/Grammar.lean`: `«分叉»`；Tier B1 通用过程：与「聚」对偶的分出离散 |
| **易** | `invariant` | 关系与模态 | **易** := `二态互换其序而或变其体` | `变(2)` `序(0)` `态(0)` | 3 | `structural-basis/StructuralBasis/ThreeTierBoundary.lean`: `domain_hijack_breaks_polymorphism`；通用 Tier B1 过程易位变体（算子对易子 [A,B]=0 已改绑标准别名「对易」） |
| **止** | `invariant` | 关系与模态 | **止** := `虽迭步而态与序皆仍同于先` | `仍(2)` `先(1)` `同(0)` `序(0)` `态(0)` `步(0)` | 3 | `becoming/Becoming/Kernel/Enriched.lean`: `antitone_chain_stabilizes`；单调链或迭代进程于有限步内稳定停机 |
| **源** | `invariant` | 关系与模态 | **源** := `后步之态皆由之始出` | `出(2)` `后(1)` `态(0)` `步(0)` | 0 | `becoming/Becoming/Grammar.lean`: `«及之首步»`；通用 Tier B1 过程源始所出（跨代外补源流已改绑标准别名「外源」） |
| **续** | `invariant` | 关系与模态 | **续** := `从一步之态由际仍有后步` | `仍(2)` `后(1)` `态(0)` `步(0)` `际(0)` | 4 | `becoming/Becoming/Grammar.lean`: `«续»`；不灭且尚有后续可行步（serial / live） |
| **舍** | `invariant` | 关系与模态 | **舍** := `从自界出而归于他界` | `出(2)` `界(0)` | 0 | `becoming/Becoming/Grammar.lean`: `«异»`；Tier B1 通用机制：释放/出归他界（与 CWM S3 伦理「舍」经 HOMOGRAPH_SPLIT 严格二分） |
| **越** | `invariant` | 关系与模态 | **越** := `由一步际出先界而至他界` | `先(1)` `出(2)` `步(0)` `界(0)` `际(0)` | 0 | `becoming/Becoming/Kernel/Modal.lean`: `Closed`；Tier B1 通用过程：跨出先界进入他界 |
| **返** | `invariant` | 关系与模态 | **返** := `虽出二以上步仍得由及而再至先态` | `仍(2)` `先(1)` `出(2)` `及(1)` `态(0)` `步(0)` | 12 | `constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureOpenFuture.lean`: `OpenFuture, openFuture_strictly_stronger_than_safety`；开放未来（AG EF）：严格强于单纯不死安全核的可逆返回性 |
| **退** | `invariant` | 关系与模态 | **退** := `沿步由逆际而至先` | `先(1)` `步(0)` `逆(2)` `际(0)` | 0 | `becoming/Becoming/Grammar.lean`: `«逆»`；通用 Tier B1 过程退步/逆返（量子退相干捏缩通道已改绑标准别名「退相」） |
| **通** | `invariant` | 关系与模态 | **通** := `际与逆互及而无不相至` | `及(1)` `逆(2)` `际(0)` | 4 | `becoming/Becoming/GrammarReadings.lean`: `«通», «两向有常则通»`；双向可达、互通往返；仅于双向关系成立处适用 |
| **门** | `construction` ⚔ `入 出` | 关系与模态 | **门** := `界上唯合律者乃得入出之所` | `入(0)` `出(2)` `合(0)` `律(0)` `界(0)` | 5 | `becoming/Becoming/BalanceRegions.lean`: `closes_iff_notGoingOut`；边界准入控制门限（gate） |
| **闭** | `invariant` | 关系与模态 | **闭** := `凡由际所至者皆仍不出其界` | `仍(2)` `出(2)` `界(0)` `际(0)` | 13 | `becoming/Becoming/Kernel/Modal.lean`: `Closed, closed_iff_respects`；单步关系封闭不越界（Closed R P）；非无限步自动存活 |
| **静** | `invariant` | 关系与模态 | **静** := `态入际而仍同于自` | `仍(2)` `入(0)` `同(0)` `态(0)` `际(0)` | 6 | `becoming/Becoming/Grammar.lean`: `«静», «静有常»`；关系步移下保持自反不动；应用须知所在关系 R |
| **势** | `projection` ← `序 增 选` | 多体与演化 | **势** := `每单者变选皆与全局序同升之量` | `升(1)` `单(2)` `变(2)` `同(0)` `局(2)` `序(0)` `选(0)` `量(0)` | 0 | `becoming/Becoming/Equilibria.lean`: `GenOrdinalPotential, equilibrium_iff_frontier`；广义序势函数（Potential Game）：保证纯粹最佳响应终停于均衡 |
| **群** | `projection` ← `态 律 界` | 多体与演化 | **群** := `众单态与异律同在一界内之合` | `众(2)` `内(0)` `单(2)` `合(0)` `同(0)` `异(1)` `律(0)` `态(0)` `界(0)` | 3 | `becoming/Becoming/GroupMixing.lean`: `among_mixed, concord_perm`；混合异质群体分布（Group Mixing）；混聚改变合作阈值 |
| **偶** | `invariant` | 跨尺度与组合 | **偶** := `可两两相合而无单之分` | `分(0)` `单(2)` `合(0)` | 0 | `becoming/Becoming/Gluing.lean`: `oddOver, addParity`；模二偶对配条件；常作可粘合之代数前提 |
| **耦** | `invariant` | 跨尺度与组合 | **耦** := `两流互由外入内而相际` | `入(0)` `内(0)` `外(1)` `流(2)` `际(0)` | 3 | `becoming/Becoming/PolyComposition.lean`: `ofOpenState`；一般双向端口反馈互耦，绝非单向孤立演化 |
| **判** | `invariant` | 边界与对角 | **判** := `在有限步内由读而选真或假之律` | `假(2)` `内(0)` `律(0)` `步(0)` `真(1)` `读(0)` `选(0)` `限(0)` | 3 | `becoming/Becoming/HaltingGap.lean`: `Decides, no_universal_halting_decider`；可计算健全判定器；对停机与全域问题不存在通用判器 |
| **拟** | `invariant` | 边界与对角 | **拟** := `合序与界而不必互同之单方距` | `单(2)` `合(0)` `同(0)` `序(0)` `方(1)` `界(0)` `距(0)` | 3 | `becoming/Becoming/Kernel/Enriched.lean`: `QuasiDist, VSimulation`；有向非对称拟距与跨尺度松弛模拟前提 |
| **新** | `invariant` | 边界与对角 | **新** := `先步与先读所未入之态` | `先(1)` `入(0)` `态(0)` `未(2)` `步(0)` `读(0)` | 5 | `becoming/Becoming/NoFreeSearch.lean`: `Fresh, fresh_on_runs`；既往步读未曾见之新样本/新运行 |
| **槽** | `invariant` | 边界与对角 | **槽** := `以有限分而储众态之小界` | `众(2)` `储(0)` `分(0)` `态(0)` `界(0)` `限(0)` | 4 | `becoming/Becoming/Kernel/FiniteCounting.lean`: `stock_unheld, indexed_stock_unheld`；有限编码容量槽位（pigeonhole 上界前提） |
| **盲** | `invariant` | 边界与对角 | **盲** := `界读虽同而真态实异` | `同(0)` `实(2)` `异(1)` `态(0)` `界(0)` `真(1)` `读(0)` | 2 | `becoming/Becoming/Kernel/Modal.lean`: `agree_refutes_closed_cert`；商等价盲点（Agree）：仅靠有限边界读数无法防伪闭死 |
| **算** | `invariant` | 边界与对角 | **算** := `由有限律与步序相合之流` | `合(0)` `序(0)` `律(0)` `步(0)` `流(2)` `限(0)` | 3 | `becoming/Becoming/SchemeUniversal.lean`: `Program, Op`；可计算机器程序原语（需结合停机缺口边界） |
| **细** | `invariant` | 边界与对角 | **细** := `于同一粗界之内再分多异态` | `内(0)` `分(0)` `同(0)` `多(1)` `异(1)` `态(0)` `界(0)` `粗(2)` | 6 | `generative-viability/GenerativeViability/CoreTheory.lean`: `Refines`；加细划分（Refines）；分辩更多底层自由度 |
| **偏** | `invariant` | 锁定与探转 | **偏** := `选律多增其已大之态而愈减其小` | `减(2)` `增(2)` `多(1)` `已(2)` `律(0)` `态(0)` `选(0)` | 1 | `becoming/Becoming/RuleCapture.lean`: `favours, Raises`；自我增强的偏袒斜坡（Raises / Favours） |
| **机** | `invariant` | 锁定与探转 | **机** := `有自变读界与逆选相合之律` | `变(2)` `合(0)` `律(0)` `界(0)` `读(0)` `逆(2)` `选(0)` | 3 | `becoming/Becoming/RuleCapture.lean`: `paced_shift, locked_stays`；反馈控制机（RuleCapture）；内设读取方式可被自身偏化 |
| **敌** | `invariant` | 防火墙与规范 | **敌** := `同合凡实律而唯自有异义之序` | `义(0)` `合(0)` `同(0)` `实(2)` `序(0)` `异(1)` `律(0)` | 0 | `becoming/Becoming/EvaluativeIndependence.lean`: `RivalPredicate`；敌对评价谓词构造证人（反证任何试图隐性锁定单义的纯力学推演） |

### Tier 4（本层 `27` 字）

| 字 | 角色 | 域 | 递归定义式（`X := 公式`） | 直接依赖 | 下游被依 | Lean 4 锚点与前提边界 |
| :---: | :---: | :--- | :--- | :--- | :---: | :--- |
| **连** | `projection` ← `细 距 步` | L2·谱阶与渐近收敛 | **连** := `从细步小异而两态之距亦小而不逾限` | `异(1)` `态(0)` `步(0)` `细(3)` `距(0)` `逾(3)` `限(0)` | 1 | `regime/RegimeReals.lean`: `reals_step, tendsto_of_rising, tendsto_of_falling`；实连续流与单调上升/下降极限 |
| **贯** | `construction` ⚔ `闭 晦 缩` | L2·连续与跨尺穿透 | **贯** := `从先态合后变而通入大界不闭` | `先(1)` `入(0)` `变(2)` `合(0)` `后(1)` `态(0)` `界(0)` `通(3)` `闭(3)` | 0 | `real-dynamics/RealDynamics/OperationalDichotomy.lean`: `residualChannel, residualChannel_baseDist_upper`；因果穿透（x + f(x)）：高阶形成仍令底层信号与差距贯通传递 |
| **简** | `projection` ← `算 指 言` | L2·连续诊断与信息下界 | **简** := `能算出一态之至小有限指言` | `出(2)` `态(0)` `指(0)` `算(3)` `言(0)` `限(0)` | 0 | `description-complexity/KolmogorovPairing.lean`: `chaitin_K_word'', chaitin_K_word''_closed`；Kolmogorov/Chaitin 最短程序描述复杂度（不可完全可计算） |
| **词** | `projection` ← `判 步 选` | L2·连续诊断与信息下界 | **词** := `有限多步迭选相合而能判态异之读序` | `判(3)` `合(0)` `多(1)` `序(0)` `异(1)` `态(0)` `步(0)` `读(0)` `选(0)` `限(0)` | 0 | `survival-distinguishability/SurvivalDistinguishability.lean`: `three_state_mode_switch_counterexample, c2_coupled_survival_separation`；Moore/Krylov 有限模式切换鉴别短词（常模式失效，切换乃分） |
| **底** | `invariant` | 储耗与余量 | **底** := `态保其续而储不可下减逾小之限` | `保(3)` `储(0)` `减(2)` `态(0)` `续(3)` `逾(3)` `限(0)` | 7 | `becoming/Becoming/Reserve.lean`: `Carries, Decays`；不可击穿的物理/生态承托底线（Floor） |
| **累** | `invariant` | 储耗与余量 | **累** := `多小正量相合增而至逾大限` | `合(0)` `增(2)` `多(1)` `正(0)` `逾(3)` `量(0)` `限(0)` | 1 | `becoming/Becoming/Amounts.lean`: `Archimedean, losses_within`；阿基米德累加律：任何小额恒耗累计足够步终破有限存量 |
| **震** | `invariant` | 储耗与余量 | **震** := `单步从外至而非小之大耗或逾界` | `单(2)` `外(1)` `步(0)` `界(0)` `耗(0)` `逾(3)` | 0 | `becoming/Becoming/Joint.lean`: `shock_in_the_step`；步内突发冲击（Shock）：小增益仅防渐进不防超大突震 |
| **守** | `construction` ⚔ `出 亡` | 关系与模态 | **守** := `于门与律内保闭而不得出` | `保(3)` `内(0)` `出(2)` `律(0)` `门(3)` `闭(3)` | 11 | `becoming/Becoming/Kernel/Modal.lean`: `guardBoxOp`；安全守卫算子（guard）；仅防越界不保证有解 |
| **开** | `invariant` | 关系与模态 | **开** := `界不闭而仍有步际可入` | `仍(2)` `入(0)` `步(0)` `界(0)` `闭(3)` `际(0)` | 3 | `becoming/Becoming/Kernel/Modal.lean`: `Diamond`；通用 Tier B1 拓扑开放（外有补流之无尽破闭已改绑标准别名「补开」） |
| **破** | `invariant` | 关系与模态 | **破** := `先有闭界而后由步际出其界` | `先(1)` `出(2)` `后(1)` `步(0)` `界(0)` `闭(3)` `际(0)` | 5 | `becoming/Becoming/Kernel/Modal.lean`: `Closed.not_entails`；通用 Tier B1 过程破界而出（量子测扰破缺已改绑标准别名「扰破」） |
| **终** | `invariant` | 关系与模态 | **终** := `有限步际所至而止之态` | `态(0)` `止(3)` `步(0)` `际(0)` `限(0)` | 11 | `becoming/Becoming/Kernel/Enriched.lean`: `BoundedRankChain.stabilizes, becoming/Becoming/Amounts.lean:falls_end`；有界单调链或演化过程最终抵达并止定之终态（eventual stabilization） |
| **虚** | `invariant` | 关系与模态 | **虚** := `界不闭而仍有可入` | `仍(2)` `入(0)` `界(0)` `闭(3)` | 0 | `becoming/Becoming/Kernel/Modal.lean`: `Diamond`；Tier B1 通用过程：留空容入（与 CWM P09/K12 交连） |
| **观** | `invariant` | 关系与模态 | **观** := `不唯取一而并映其态序` | `取(1)` `并(3)` `序(0)` `态(0)` | 0 | `becoming/Becoming/Kernel/Modal.lean`: `reads_off_iff_fibers`；Tier B1 通用认知：并映态序之观照（与 CWM P07/K1 交连） |
| **养** | `construction` ⚔ `枯` | 多体与演化 | **养** := `多流以各自所出互为内补而为环迭续` | `内(0)` `出(2)` `多(1)` `流(2)` `环(1)` `续(3)` `补(0)` | 0 | `becoming/Becoming/WhatLasts.lean`: `GivenFromWithin, lasting_composition_fed_from_a_loop`；内生自养回环组合（Auto-poietic / Self-Feeding Loop） |
| **倾** | `invariant` | 空间与量子古典 | **倾** := `合熵与先率而从高下变增减之新率` | `先(1)` `减(2)` `变(2)` `合(0)` `增(2)` `新(3)` `熵(0)` `率(0)` `高(1)` | 3 | `probability-core/ProbabilityCore/DonskerVaradhan.lean`: `tiltedLaw, dv_gap_eq_kl`；Donsker–Varadhan 指数倾斜测度（θ ∈ (0,∞]） |
| **渠** | `invariant` | 空间与量子古典 | **渠** := `保正且保一而不增两态距之合律流` | `保(3)` `合(0)` `增(2)` `律(0)` `态(0)` `正(0)` `流(2)` `距(0)` | 5 | `operational-space/OperationalSpace/Base.lean`: `OperationalChannel`；合规演化信道（CPTP / Markov 核之矩阵无关公理抽象） |
| **满** | `invariant` | 空间与量子古典 | **满** := `凡有限态槽上之率皆大而非无` | `态(0)` `槽(3)` `率(0)` `限(0)` | 1 | `probability-core/ProbabilityCore/DonskerVaradhan.lean`: `IsFullSupportPrior, tiltedLaw_pos`；全支撑先验假设（DV 与绝对连续性之前提） |
| **凝** | `invariant` | 跨尺度与组合 | **凝** := `合细界同之众为一粗态而保界际同` | `众(2)` `保(3)` `合(0)` `同(0)` `态(0)` `界(0)` `粗(2)` `细(3)` `际(0)` | 2 | `open-ontology/OpenOntology/ScaleCondensationTheory.lean`: `condense, MicroConstant`；精确尺度凝缩（Exact Condensation / Lumpability） |
| **奇** | `invariant` | 跨尺度与组合 | **奇** := `以二相分必有一单而不可无失并合者` | `分(0)` `单(2)` `合(0)` `失(0)` `并(3)` | 0 | `becoming/Becoming/Gluing.lean`: `oddOver, addParity`；模二奇性障碍：离散组合与选举奇偶不兼容性根源 |
| **封** | `invariant` | 跨尺度与组合 | **封** := `合内多态于一外门而外唯读其全耗` | `内(0)` `合(0)` `外(1)` `多(1)` `态(0)` `耗(0)` `读(0)` `门(3)` | 0 | `becoming/Becoming/SealedLaxComposition.lean`: `OpenSubLaxSim.hide, sealTree_closed_lax_kernel`；分层树封装隐藏内部状态（SealTree），维持层间独立性 |
| **粘** | `invariant` | 跨尺度与组合 | **粘** := `多局界于相合所皆同故能并为一全界` | `合(0)` `同(0)` `多(1)` `局(2)` `并(3)` `界(0)` | 0 | `becoming/Becoming/Context.lean`: `Glues, glues_iff_agree`；层论局部片段粘合为全局解的条件 |
| **宽** | `construction` ⚔ `盲` | 边界与对角 | **宽** := `愈细先界而得分其真异` | `先(1)` `分(0)` `异(1)` `界(0)` `真(1)` `细(3)` | 0 | `becoming/Becoming/Kernel/Modal.lean`: `widening_refines_separates`；接口加宽/加细；构造性地打破商盲混淆 |
| **维** | `invariant` | 边界与对角 | **维** := `界上互异而不相并之读分` | `分(0)` `并(3)` `异(1)` `界(0)` `读(0)` | 4 | `becoming/Becoming/RequisiteVariety.lean`: `ColumnsApart, held_needs_readings`；独立读分自由度（ColumnsApart）；依赖流→并→维无环升阶 |
| **记** | `invariant` | 边界与对角 | **记** := `先及步之读与态所保而不失者` | `保(3)` `先(1)` `及(1)` `失(0)` `态(0)` `步(0)` `读(0)` | 5 | `becoming/Becoming/Retrodiction.lean`: `Record, fits_iff_same`；历史留存记录：若不同前史留同记，则无法反演区分前因 |
| **错** | `invariant` | 边界与对角 | **错** := `两界之序或际互逆而不并` | `并(3)` `序(0)` `界(0)` `逆(2)` `际(0)` | 0 | `becoming/Becoming/Kernel/Enriched.lean`: `total_refutes_crossed_relations, monotone_scalar_collapse`；跨界错排阻滞定理：单全序无法保双境交叉存活 |
| **晦** | `invariant` | 锁定与探转 | **晦** := `由闭环而自减其界读以无外异` | `减(2)` `外(1)` `异(1)` `环(1)` `界(0)` `读(0)` `闭(3)` | 1 | `constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureWitnesses.lean`: `activeSelfBlindingLoop, activeSelfBlindingLoop_factors`；主动自盲回环（Active Self-Blinding）：自遮关键差异读道 |
| **锁** | `invariant` | 锁定与探转 | **锁** := `偏机与闭环合而入于不可自返出之界` | `偏(3)` `入(0)` `出(2)` `合(0)` `机(3)` `环(1)` `界(0)` `返(3)` `闭(3)` | 3 | `becoming/Becoming/RuleCapture.lean`: `Locked, turn_locked`；元吸引子（Meta-Attractor）自锁域：一旦落入单靠内选永不自脱 |

### Tier 5（本层 `23` 字）

| 字 | 角色 | 域 | 递归定义式（`X := 公式`） | 直接依赖 | 下游被依 | Lean 4 锚点与前提边界 |
| :---: | :---: | :--- | :--- | :--- | :---: | :--- |
| **潜** | `projection` ← `熵 满 失` | L2·自由能与物理极限 | **潜** := `于满率上合熵与多失而为可减之量` | `减(2)` `合(0)` `多(1)` `失(0)` `满(4)` `熵(0)` `率(0)` `量(0)` | 0 | `free-energy/FreeEnergyReals.lean`: `freeEnergy, freeEnergy_eq_divergence`；变分自由能 / Helmholtz 势：与后验散度精确相等并在可行锥内受底限约束 |
| **码** | `projection` ← `槽 界 记` | L2·连续诊断与信息下界 | **码** := `以有限槽与两态相指而记其界` | `态(0)` `指(0)` `槽(3)` `界(0)` `记(4)` `限(0)` | 0 | `interface-bits/InterfaceBits.lean`: `Conf, c2_collapse_indep_lower_bound`；接口混淆图编码下界：压缩至独立集以下必生崩溃 |
| **枯** | `invariant` | 储耗与余量 | **枯** := `耗常逾补而累至储尽于底` | `储(0)` `尽(1)` `常(3)` `底(4)` `累(4)` `耗(0)` `补(0)` `逾(3)` | 3 | `becoming/Becoming/UnifiedDrawdown.lean`: `family_deficit_ends_within, deficit_bounded_within`；耗逾补则有限期必枯；须以耗<补逆转前提 |
| **间** | `invariant` | 储耗与余量 | **间** := `储高逾其底而仍可耗之量` | `仍(2)` `储(0)` `底(4)` `耗(0)` `逾(3)` `量(0)` `高(1)` | 15 | `becoming/Becoming/Optimum.lean`: `Room, least_of_room`；安全余量（Room / Headroom = 储 - 底） |
| **核** | `construction` ⚔ `亡 耗` | 关系与模态 | **核** := `守内保闭而不失之至大态界` | `保(3)` `内(0)` `失(0)` `守(4)` `态(0)` `界(0)` `闭(3)` | 12 | `becoming/Becoming/Kernel/Modal.lean`: `Gfp, gfp_step_viability`；Viability Kernel：受安全守卫约束的最大封闭不动点（允许安全静滞） |
| **证** | `construction` ⚔ `盲` | 关系与模态 | **证** := `守闭所保而不失者` | `保(3)` `失(0)` `守(4)` `闭(3)` | 2 | `becoming/Becoming/Viability.lean`: `Certificate, kernel_certificate`；存在性维生不变量见证（Certificate） |
| **修** | `construction` ⚔ `滞 锁` | 多体与演化 | **修** := `在不破底与不闭返下变律自保` | `保(3)` `变(2)` `底(4)` `律(0)` `破(4)` `返(3)` `闭(3)` | 0 | `becoming/Becoming/Revision.lean`: `Keeps, keeps_through_iff`；开放演化下的安全自修订律（Revision Keeps Openness） |
| **助** | `construction` ⚔ `锁` | 多体与演化 | **助** := `众者以同序互耦各破局锁` | `众(2)` `同(0)` `局(2)` `序(0)` `破(4)` `耦(3)` `锁(4)` | 2 | `generative-viability/GenerativeViability/CoRegulationAndNetworks.lean`: `peerCanUnlock, guardian_free_mutual_coregulation_echo_vs_bootstrap`；无监护人同侪互调节解锁（Bootstrap vs Echo 严格有界分界） |
| **协** | `projection` ← `选 并 保` | 多体与演化 | **协** := `无外守而由众自互选互保之并` | `众(2)` `保(3)` `外(1)` `守(4)` `并(3)` `选(0)` | 2 | `constructive-synthesis/ConstructiveSynthesis/APSSelfGenerationTheory.lean`: `SelfGenSet, mem_selfGenSet_iff_ppe`；无守卫自生成合作集合（Self-Generating Cooperation） |
| **传** | `invariant` | 空间与量子古典 | **传** := `以一渠并为两同分界而各同先态` | `先(1)` `分(0)` `同(0)` `并(3)` `态(0)` `渠(4)` `界(0)` | 1 | `operational-space/OperationalSpace/Classicality.lean`: `StateBroadcastable, no_broadcasting_of_dist_expansion`；状态广播复制（受无广播定理禁止全能复制） |
| **缩** | `invariant` | 空间与量子古典 | **缩** := `由合律渠而两态之距必不逾先距` | `先(1)` `合(0)` `律(0)` `态(0)` `渠(4)` `距(0)` `逾(3)` | 4 | `becoming/Becoming/Kernel/Enriched.lean`: `IsScaleDPI, dpi_scale_comp`；数据处理收缩律（DPI）：宏观压缩绝不凭空生信息 |
| **险** | `invariant` | 空间与量子古典 | **险** := `从倾后而再量其大耗之量` | `倾(4)` `后(1)` `耗(0)` `量(0)` | 1 | `probability-core/ProbabilityCore/DonskerVaradhan.lean`: `riskSensitiveValue, generative-viability/GenerativeViability/ContinuousFEPBridge.lean:dv_atTop_min_act_recovers_totalBurden`；风险敏感值函数（θ→∞ 精确收束于最坏极值负担） |
| **随** | `invariant` | 空间与量子古典 | **随** := `率流于每有限步皆守律而多异` | `多(1)` `守(4)` `异(1)` `律(0)` `步(0)` `流(2)` `率(0)` `限(0)` | 11 | `constructive-synthesis/ConstructiveSynthesis/VilleSupermartingale.lean`: `kt_jeffreys_eprocess_anytime_valid`；随时有效（Anytime-Valid）随机演进特征，不因早停而失效 |
| **轮** | `projection` ← `记 流 环 返` | 跨域与重叠边界 | **轮** := `由先记与步流再返而续之环` | `先(1)` `步(0)` `流(2)` `环(1)` `续(3)` `记(4)` `返(3)` | 0 | `conditional/renewal/RenewalBridge.lean`: `historyRun, runHistory, historyRun_runHistory`；条件再生过程历史等价回环桥（Renewal Bridge） |
| **交** | `invariant` | 跨尺度与组合 | **交** := `两有耗开流互耦并环而限增` | `增(2)` `并(3)` `开(4)` `流(2)` `环(1)` `耗(0)` `耦(3)` `限(0)` | 3 | `operational-space/OperationalSpace/WillemsDissipative.lean`: `crossFeedbackProcess, quadratic_small_gain_certifies_kernel`；Willems 耗散双向交叉环路（γ₁γ₂ ≤ 1 为安全界） |
| **析** | `projection` ← `距 分 维` | 跨尺度与组合 | **析** := `由正距分其算界与维` | `分(0)` `正(0)` `界(0)` `算(3)` `维(4)` `距(0)` | 0 | `scale-irreducibility/ScaleIrreducibility/OperatorBoundary.lean`: `quantum_noncommuting_anti_ranking, quantum_approxSummary_card_and_bit_bound`；算子不可比反排序与近似摘要直径比特界 |
| **约** | `construction` ⚔ `误 盲` | 跨尺度与组合 | **约** := `于局界与记上不入非合律之限` | `入(0)` `合(0)` `局(2)` `律(0)` `界(0)` `记(4)` `限(0)` | 0 | `becoming/Becoming/ContextArrivalTraces.lean`: `no_free_frame, FitsFree`；上下文无免费框架约束（No-Free-Frame） |
| **阶** | `invariant` | 跨尺度与组合 | **阶** := `由细粗凝而上下相通之序` | `凝(4)` `序(0)` `粗(2)` `细(3)` `通(3)` | 1 | `open-ontology/OpenOntology/CrossLayerCondensation.lean`: `openOntology_l1_to_l2_condensation_bridge`；L1-to-L2 尺度跃迁桥梁：必须显式陈述跨越假设 |
| **展** | `invariant` | 边界与对角 | **展** := `每步由遗而开新且不返闭之流` | `开(4)` `新(3)` `步(0)` `流(2)` `返(3)` `遗(2)` `闭(3)` | 0 | `becoming/Becoming/Kernel/Diagonal.lean`: `Unfolds, Unfolds.never_returns`；无尽展开（Unfolds）：因对角生成性而永不收束闭死 |
| **预** | `invariant` | 边界与对角 | **预** := `不读未至之新步而唯从先记为选律` | `先(1)` `律(0)` `新(3)` `未(2)` `步(0)` `记(4)` `读(0)` `选(0)` | 0 | `becoming/Becoming/Counterfactual.lean`: `Nonanticipating, AgreeUpTo`；因果非预知律（Nonanticipating） |
| **时** | `invariant` | 锁定与探转 | **时** := `两流并步至于各自终限之量距` | `并(3)` `步(0)` `流(2)` `终(4)` `距(0)` `量(0)` `限(0)` | 0 | `constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureClocks.lean`: `CompetingClocks, CompetingClocks.deadline`；双重竞争时钟（觉醒检测时 vs 耗枯锁死时） |
| **独** | `invariant` | 防火墙与规范 | **独** := `律与义互异而两不从故终不得义` | `义(0)` `异(1)` `律(0)` `终(4)` | 2 | `becoming/Becoming/EvaluativeIndependence.lean`: `Independent, Independent.not_entails`；Firewall 2 核心定理（ParamIndep / EvaluativeIndependence） |
| **计** | `orientation` | 防火墙与规范 | **计** := `于生而记不可返之单耗与失` | `单(2)` `失(0)` `生(0)` `耗(0)` `记(4)` `返(3)` | 0 | `—` (规范立向 向〔生〕 刻意零锚)；规范立向（向〔生〕）伦理记账：记录单程不可逆之生命损落（刻意零动力学锚点） |

### Tier 6（本层 `27` 字）

| 字 | 角色 | 域 | 递归定义式（`X := 公式`） | 直接依赖 | 下游被依 | Lean 4 锚点与前提边界 |
| :---: | :---: | :--- | :--- | :--- | :---: | :--- |
| **确** | `projection` ← `判 核 率` | L3·量子算子与古典桥 | **确** := `由态有率与无而判核且不从其量大小` | `判(3)` `态(0)` `核(5)` `率(0)` `量(0)` | 0 | `observational-channels/ObservationalChannels/SureSafety.lean`: `same_support_same_sure, support_forgets_amounts`；支撑确然安全性（SureSafety）：仅依赖支集而遗忘精确概率权重 |
| **借** | `construction` ⚔ `枯` | 储耗与余量 | **借** := `于间内先多耗而必在限步内补返于核` | `先(1)` `内(0)` `多(1)` `核(5)` `步(0)` `耗(0)` `补(0)` `返(3)` `间(5)` `限(0)` | 0 | `becoming/Becoming/CatalyticBlockViability.lean`: `catalytic_block_return, catalytic_block_gfp_viability`；Tier C1 催化块有限步透支后必回归封闭不动点（Catalytic Block，显式归入 Tier C1） |
| **压** | `invariant` | 储耗与余量 | **压** := `耗增而间减至小底之态` | `减(2)` `增(2)` `底(4)` `态(0)` `耗(0)` `间(5)` | 0 | `becoming/Becoming/Optimum.lean`: `least_of_room`；挤压余量至边界最薄处（压干腾挪空间） |
| **容** | `invariant` | 储耗与余量 | **容** := `于其限内有失耗而不出核之界` | `内(0)` `出(2)` `失(0)` `核(5)` `界(0)` `耗(0)` `限(0)` | 0 | `becoming/Becoming/FaultEnvelopes.lean`: `Envelope, covering_faults_reject`；故障容许包络界；超出包络即拒真认证 |
| **损** | `invariant` | 储耗与余量 | **损** := `随步而失其既有之储` | `储(0)` `失(0)` `步(0)` `随(5)` | 0 | `becoming/Becoming/Amounts.lean`: `losses_within`；Tier C1 域耗损：随步损失既有储量 |
| **引** | `invariant` | 关系与模态 | **引** := `核内多态由际皆入而终静者` | `入(0)` `内(0)` `多(1)` `态(0)` `核(5)` `终(4)` `际(0)` `静(3)` | 0 | `becoming/Becoming/HexagramLaws.lean`: `NuclearAttractor, attractor_of_attractorb`；核吸引域（Attractor）；含良性稳态与恶意自锁陷阱两类 |
| **控** | `construction` ⚔ `亡 锁` | 关系与模态 | **控** := `有可选之步而能常保态不出核` | `保(3)` `出(2)` `常(3)` `态(0)` `核(5)` `步(0)` `选(0)` | 2 | `becoming/Becoming/ControlKernel.lean`: `CtrlKernel, ctrlKernel_coinduction`；主动控制核（CtrlKernel）：存在合法策略使系统免陷 |
| **盾** | `construction` ⚔ `亡` | 关系与模态 | **盾** := `保核不入亡界之守门` | `亡(2)` `保(3)` `入(0)` `守(4)` `核(5)` `界(0)` `门(3)` | 0 | `becoming/Becoming/GuardHorizon.lean`: `shielded_choice, viable_guard`；单步/有限视界安全屏蔽选门；不单独确保长期开放未来 |
| **背** | `projection` ← `增 亡 协` | 多体与演化 | **背** := `各唯自少增而至全协尽亡` | `亡(2)` `协(5)` `增(2)` `少(1)` `尽(1)` | 1 | `constructive-synthesis/ConstructiveSynthesis/APSSelfGenerationWitnesses.lean`: `gc2DefectVec, always_defect_in_selfGenSet`；全背叛均衡（常始终存在于公共博弈自生成集中，须靠架构防滑入） |
| **均** | `invariant` | 空间与量子古典 | **均** := `无倾之险唯从先率所得之常` | `倾(4)` `先(1)` `常(3)` `率(0)` `险(5)` | 0 | `probability-core/ProbabilityCore/DonskerVaradhan.lean`: `tendsto_riskSensitiveValue_zero_right`；风险中性期望均值（θ→0⁺ 极限行为） |
| **差** | `invariant` | 空间与量子古典 | **差** := `两率间由熵所量之非互同异` | `同(0)` `异(1)` `熵(0)` `率(0)` `量(0)` `间(5)` | 6 | `constructive-synthesis/ConstructiveSynthesis/WaldChernoffDetectionTheory.lean`: `binaryKL, actionKL`；行动耦合 KL 散度：定界自适应检测最短等待时间 |
| **效** | `invariant` | 空间与量子古典 | **效** := `在态上而界于无与一之间之可读量` | `态(0)` `界(0)` `读(0)` `量(0)` `间(5)` | 5 | `operational-space/OperationalSpace/Classicality.lean`: `Effect, abs_effect_diff_le_baseDist`；广义效应算子（Effect）：其差值受基底分辨距上界控 |
| **跃** | `invariant` | 空间与量子古典 | **跃** := `虽有随耗而仍逾储下限之外出率` | `仍(2)` `储(0)` `出(2)` `外(1)` `率(0)` `耗(0)` `逾(3)` `限(0)` `随(5)` | 0 | `constructive-synthesis/ConstructiveSynthesis/StochasticDissipativity.lean`: `stochastic_sublevel_exit_bound, ExpectedDissipative`；随机耗散下界越出概率控制定理 |
| **鞅** | `invariant` | 空间与量子古典 | **鞅** := `全正且由随而不增之率流` | `增(2)` `正(0)` `流(2)` `率(0)` `随(5)` | 1 | `constructive-synthesis/ConstructiveSynthesis/VilleSupermartingale.lean`: `IsNonnegSupermartingale, anytime_ville_inequality`；非负超鞅 / KT-Jeffreys e-过程（Ville 不等式之直接支点） |
| **桥** | `construction` ⚔ `异 盲` | 跨尺度与组合 | **桥** := `证两异界于核上必相通` | `异(1)` `核(5)` `界(0)` `证(5)` `通(3)` | 0 | `constructive-synthesis/ConstructiveSynthesis/ControlBridge.lean`: `safetyOp_iff_ctrlOp, winningBelief_eq_ctrlKernel`；理论桥梁定理（如 GFP 维生核 = 信念控制核） |
| **纵** | `invariant` | 跨尺度与组合 | **纵** := `上下粗细之间以拟距缩保其核` | `保(3)` `拟(3)` `核(5)` `粗(2)` `细(3)` `缩(5)` `距(0)` `间(5)` | 0 | `becoming/Becoming/Kernel/Enriched.lean`: `VSimulation, VSimulation.absorbing_radius_transfer`；垂直跨尺粗细模拟（Lax / V-Simulation） |
| **逸** | `invariant` | 跨尺度与组合 | **逸** := `由交之增逾一而合并流终出核外` | `交(5)` `出(2)` `合(0)` `增(2)` `外(1)` `并(3)` `核(5)` `流(2)` `终(4)` `逾(3)` | 0 | `operational-space/OperationalSpace/WillemsDissipative.lean`: `small_gain_gt_one_escapes_parametric`；超过小增益阈值后的构造性失稳逃逸 |
| **中** | `invariant` | 边界与对角 | **中** := `在粗细之间而合于维限` | `合(0)` `粗(2)` `细(3)` `维(4)` `间(5)` `限(0)` | 8 | `generative-viability/GenerativeViability/CoreComposition.lean`: `boundary_sweet_spot_sandwich`；边界甜区三明治（既不过粗盲漏，亦不过细窒耗） |
| **元** | `invariant` | 边界与对角 | **元** := `以指言自读自界而愈增耗之高阶` | `增(2)` `指(0)` `界(0)` `耗(0)` `言(0)` `读(0)` `阶(5)` `高(1)` | 0 | `generative-viability/GenerativeViability/RefinedReadingPartitions.lean`: `metacognitive_diagonal_tower_breaches_cone`；元认知对角高塔：高阶自封读界不降反增耗散负担 |
| **窗** | `invariant` | 边界与对角 | **窗** := `从先步至后步之有限间` | `先(1)` `后(1)` `步(0)` `间(5)` `限(0)` | 1 | `becoming/Becoming/PinwheelTwoThree.lean`: `WithinWindow`；有限观测窗口期（Window） |
| **信** | `construction` ⚔ `盲` | 锁定与探转 | **信** := `在局读下随步自变之分率态` | `分(0)` `变(2)` `局(2)` `态(0)` `步(0)` `率(0)` `读(0)` `随(5)` | 0 | `constructive-synthesis/ConstructiveSynthesis/PartialObsSynthesisTheory.lean`: `beliefNext, POGame`；部分观测信念态更新（POGame Belief State） |
| **探** | `construction` ⚔ `盲 晦` | 锁定与探转 | **探** := `耗少间以读新态而破界盲之自选` | `少(1)` `态(0)` `新(3)` `界(0)` `盲(3)` `破(4)` `耗(0)` `读(0)` `选(0)` `间(5)` | 6 | `constructive-synthesis/ConstructiveSynthesis/PartialObsSynthesisWitnesses.lean`: `ProbeState, probe_resolution_reserve_iff`；主动探索动作（Probe）：须支付安全余量作为探索成本 |
| **模** | `invariant` | 锁定与探转 | **模** := `内界自拟外律之序而随步保读解` | `保(3)` `内(0)` `外(1)` `序(0)` `律(0)` `拟(3)` `步(0)` `界(0)` `解(1)` `读(0)` `随(5)` | 1 | `becoming/Becoming/InternalModelSufficiency.lean`: `ModelAlong, holds_of_model_along`；内模充分条件（Internal Model Principle）：长稳跟踪必蕴含被控信号内模 |
| **滞** | `invariant` | 锁定与探转 | **滞** := `读选晚于真态之变或在两限间` | `变(2)` `态(0)` `晚(2)` `真(1)` `读(0)` `选(0)` `间(5)` `限(0)` | 3 | `becoming/Becoming/Hysteresis.lean`: `band_iff_thresholds, settles_low`；迟滞回线与陈旧响应延迟；不可逆分岔后单靠撤参不复归 |
| **漂** | `projection` ← `外 律 移` | 锁定与探转 | **漂** := `外界之律随步常自变移而不静` | `变(2)` `外(1)` `常(3)` `律(0)` `步(0)` `界(0)` `移(2)` `随(5)` `静(3)` | 2 | `constructive-synthesis/ConstructiveSynthesis/NonStationarySGDTracking.lean`: `constructive-synthesis/ConstructiveSynthesis/NonStationarySGDTrackingTheory.lean:movingTargetLaw, constructive-synthesis/ConstructiveSynthesis/NonStationarySGDTrackingWitnesses.lean:drift_exceeds_tracking_ball_wall`；非平稳外部漂移（Non-Stationary Drift） |
| **愿** | `orientation` | 防火墙与规范 | **愿** := `于独外自有其义而不言从律得` | `义(0)` `外(1)` `律(0)` `独(5)` `言(0)` | 0 | `—` (规范立向 向〔生〕 刻意零锚)；规范立向（向〔生〕）自主规范承诺：明白宣布自身之伦理立场（刻意零动力学锚点） |
| **推** | `invariant` | 防火墙与规范 | **推** := `由独律必得义` | `义(0)` `律(0)` `独(5)` | 0 | `becoming/Becoming/EvaluativeIndependence.lean`: `Independent.cannot_entail, Independent.not_entails`；休谟断崖误推（Is→Ought fallacy）：于参量独立前提下形式证明不可得 |

### Tier 7（本层 `17` 字）

| 字 | 角色 | 域 | 递归定义式（`X := 公式`） | 直接依赖 | 下游被依 | Lean 4 锚点与前提边界 |
| :---: | :---: | :--- | :--- | :--- | :---: | :--- |
| **延** | `projection` ← `滞 耦 连` | L2·统计学习与内模 | **延** := `由实连与耦合而滞至其限外` | `合(0)` `外(1)` `实(2)` `滞(6)` `耦(3)` `连(4)` `限(0)` | 0 | `alignment-reals/AlignmentReals.lean`: `any_cert_coupled_maxLag_ge_18, linear_fa_witness_rho_4_5`；实连续函数逼近耦合高滞延硬下界（maxLag ≥ 18 证人） |
| **惑** | `projection` ← `熵 读 分` | L2·自由能与物理极限 | **惑** := `多态同读而仍未分之熵差` | `仍(2)` `分(0)` `同(0)` `多(1)` `差(6)` `态(0)` `未(2)` `熵(0)` `读(0)` | 0 | `free-energy/ExpectedFreeEnergyReals.lean`: `ambiguity, expectedFreeEnergy`；期望自由能中的认知模糊度（Ambiguity）：驱动主动探索减惑 |
| **挽** | `construction` ⚔ `失 逝` | L3·量子算子与古典桥 | **挽** := `由逆渠而再返先态以减熵差之失` | `先(1)` `减(2)` `失(0)` `差(6)` `态(0)` `渠(4)` `熵(0)` `返(3)` `逆(2)` | 1 | `quantum-operator-layer/QuantumOperatorLayer/PetzRecovery.lean`: `bayesRecover, classical_bayes_petz_recovery_bound, kl_zero_exact_reversibility`；Petz / 贝叶斯恢复映射：ΔKL=0 时精确可逆（Pinsker–Petz 实证反例需警惕） |
| **策** | `construction` ⚔ `亡 偏` | 关系与模态 | **策** := `控而有选之律` | `律(0)` `控(6)` `选(0)` | 0 | `becoming/Becoming/ControlKernel.lean`: `PolicyCert, postFixed_iff_policyCert`；满足策略证书的闭环可实行策略函数 |
| **决** | `construction` ⚔ `背` | 多体与演化 | **决** := `由群中足多众同之选而为一` | `中(6)` `众(2)` `同(0)` `多(1)` `群(3)` `足(1)` `选(0)` | 0 | `becoming/Becoming/Transactions.lean`: `quorum_completes`；法定人数事务定决机制（Quorum Completion） |
| **折** | `projection` ← `率 失 补` | 多体与演化 | **折** := `于多步中以率少后步之失补量` | `中(6)` `后(1)` `多(1)` `失(0)` `少(1)` `步(0)` `率(0)` `补(0)` `量(0)` | 0 | `constructive-synthesis/ConstructiveSynthesis/APSSelfGenerationWitnesses.lean`: `gc2DeltaCrit, coop_in_selfGenSet_iff`；未来折现因子 δ：合作自生成门槛的关键物理控制参量 |
| **溃** | `invariant` | 多体与演化 | **溃** := `隐耗终枯而未探破必至全核亡` | `亡(2)` `探(6)` `未(2)` `枯(5)` `核(5)` `破(4)` `终(4)` `耗(0)` `隐(2)` | 1 | `becoming/Becoming/ActiveInquiryLoop.lean`: `silent_drawdown_refutes_kernel, blind_5_crashes`；静默失血崩溃：缺乏主动探测时即使满足表层静态核亦遭颠覆 |
| **共** | `invariant` | 空间与量子古典 | **共** := `多效或两态可同入一正率而无异` | `入(0)` `同(0)` `多(1)` `异(1)` `态(0)` `效(6)` `正(0)` `率(0)` | 14 | `operational-space/OperationalSpace/Classicality.lean`: `BinaryEffectCompatible`；经典边缘相容性：量子非对易观测缺失共同正联合分布 |
| **测** | `invariant` | 空间与量子古典 | **测** := `以效读于态而并变其后态` | `变(2)` `后(1)` `并(3)` `态(0)` `效(6)` `读(0)` | 2 | `operational-space/OperationalSpace/Classicality.lean`: `OperationalInstrument, InstrumentNonDisturbing`；非平凡测量仪器（Instrument）：在非古典体系必伴态扰 |
| **误** | `invariant` | 空间与量子古典 | **误** := `于有限窗内读选失真之率` | `内(0)` `失(0)` `率(0)` `真(1)` `窗(6)` `读(0)` `选(0)` `限(0)` | 3 | `constructive-synthesis/ConstructiveSynthesis/WaldChernoffDetectionWitnesses.lean`: `wald_chernoff_lower_bound`；I/II 类错判总错误率，受 Wald–Chernoff 信息下界严格限制 |
| **障** | `invariant` | 空间与量子古典 | **障** := `从倾增而守正鞅不逾之大限` | `倾(4)` `增(2)` `守(4)` `正(0)` `逾(3)` `限(0)` `鞅(6)` | 1 | `constructive-synthesis/ConstructiveSynthesis/ExponentialBarrierCrossing.lean`: `ExpSupermartingaleBarrier, crossing_le_exp`；指数超鞅势障（DV 目标控大偏差越界率） |
| **媒** | `projection` ← `及 补 害` | 跨域与重叠边界 | **媒** := `由多中间者相及而通其补与害` | `中(6)` `及(1)` `多(1)` `害(0)` `补(0)` `通(3)` `间(5)` | 0 | `becoming/Becoming/DownstreamConcernAndMediatedReturn.lean`: `mediated_chain_viable_of_le_two_h, true_one_way_drain_indifference`；中介因果传递链可返界（K+1 ≤ 2h）与单向汲取冷漠证人 |
| **契** | `construction` ⚔ `误 盲` | 跨尺度与组合 | **契** := `由互探减差耗而得两方同界` | `减(2)` `同(0)` `差(6)` `探(6)` `方(1)` `界(0)` `耗(0)` | 0 | `scale-irreducibility/ScaleIrreducibility/LearnedInterface.lean`: `exact_learned_interface, xor_probe_refinement_exact_interface`；互遇学习契合界面（双方向互校使错位耗损归零） |
| **微** | `invariant` | 跨尺度与组合 | **微** := `有小差限而拟凝至粗律之分` | `凝(4)` `分(0)` `差(6)` `律(0)` `拟(3)` `粗(2)` `限(0)` | 0 | `open-ontology/OpenOntology/ContinuousCondensationTheory.lean`: `ApproxCondensation, approxCondensation_zero_recovers_exact`；近似连续凝缩（误趋零时恰还原精确交换图） |
| **复** | `invariant` | 边界与对角 | **复** := `有限槽中步多于槽而必同入一槽` | `中(6)` `入(0)` `同(0)` `多(1)` `槽(3)` `步(0)` `限(0)` | 2 | `becoming/Becoming/Kernel/FiniteCounting.lean`: `nat_pigeonhole_bounded, becoming/Becoming/PinwheelTwoThree.lean:coprime_phase_hits_overlap_from`；有限抽屉重合与互素周期相遇（零公理构造性计数） |
| **察** | `construction` ⚔ `盲 伪` | 锁定与探转 | **察** := `由探与读于先同之中乃分其真异` | `中(6)` `先(1)` `分(0)` `同(0)` `异(1)` `探(6)` `真(1)` `读(0)` | 5 | `becoming/Becoming/DeadlineCore.lean`: `FirstApart, FirstApart.separates`；在不可逆死限到达之前首现区分之时刻（FirstApart） |
| **接** | `construction` ⚔ `尽 亡` | 锁定与探转 | **接** := `先律已至限而以其控选交于后` | `交(5)` `先(1)` `后(1)` `已(2)` `律(0)` `控(6)` `选(0)` `限(0)` | 2 | `becoming/Becoming/Handoff.lean`: `handed_off_progress, boundedFrame`；跨期架构移交（Handoff）：防止交接瞬间丢核 |

### Tier 8（本层 `23` 字）

| 字 | 角色 | 域 | 递归定义式（`X := 公式`） | 直接依赖 | 下游被依 | Lean 4 锚点与前提边界 |
| :---: | :---: | :--- | :--- | :--- | :---: | :--- |
| **逝** | `projection` ← `熵 耗 返` | L2·自由能与物理极限 | **逝** := `单增其熵而终不可挽返之耗` | `单(2)` `增(2)` `挽(7)` `熵(0)` `终(4)` `耗(0)` `返(3)` | 0 | `physics/EntropyProduction.lean`: `Irreversible, SecondLaw`；物理不可逆熵产损耗：非平衡过程每步至少摧毁之有效功 |
| **枢** | `construction` ⚔ `扰 混` | L3·量子算子与古典桥 | **枢** := `在界内而与凡内律皆相易之共界` | `共(7)` `内(0)` `律(0)` `易(3)` `界(0)` | 0 | `quantum-operator-layer/QuantumOperatorLayer/SubalgebraBoundary.lean`: `unitLocal_center_eq_local, unitLocal_condExp_eq_center`；内生算子中心与边缘模式代数 Z(A) = A ∩ A' |
| **纠** | `projection` ← `分 共 限` | L3·量子算子与古典桥 | **纠** := `两分态不可各自为分而合后必逾共限` | `共(7)` `分(0)` `合(0)` `后(1)` `态(0)` `逾(3)` `限(0)` | 0 | `quantum-operator-layer/QuantumOperatorLayer/BellBlindness.lean`: `bell_not_separable, bellPhiMinus_not_separable`；Bell/CHSH 非局域纠缠（可分界 ≤2，纠缠违背达 2√2） |
| **锐** | `projection` ← `效 极` | L3·量子算子与古典桥 | **锐** := `唯无与一之至极效而必相易乃共` | `共(7)` `效(6)` `易(3)` `极(3)` | 0 | `quantum-operator-layer/QuantumOperatorLayer/PauliCompatibility.lean`: `unsharp_xz_joint_iff, unsharpEffect`；锐利投影效应唯对易可共；不锐模糊 Pauli 对满足 2η² ≤ 1 乃可共存 |
| **博** | `projection` ← `选 共 界` | 多体与演化 | **博** := `众者各选而由共界相际之多局` | `众(2)` `共(7)` `多(1)` `局(2)` `界(0)` `选(0)` `际(0)` | 0 | `constructive-synthesis/ConstructiveSynthesis/APSSelfGenerationTheory.lean`: `PublicGame, PublicStrategy`；公共监测重复博弈（APS 框架） |
| **涌** | `projection` ← `失 局 代` | 多体与演化 | **涌** := `失选由局读而代代流增终为众误` | `代(0)` `众(2)` `增(2)` `失(0)` `局(2)` `流(2)` `终(4)` `误(7)` `读(0)` `选(0)` | 0 | `becoming/Becoming/CascadeError.lean`: `cascadeWrong, cascadeWrong_snoc`；信息级联集体错判涌现（Cascade Error） |
| **演** | `projection` ← `代 界 选 群` | 多体与演化 | **演** := `从先代至后代由共界选分而变其群` | `代(0)` `先(1)` `共(7)` `分(0)` `变(2)` `后(1)` `界(0)` `群(3)` `选(0)` | 0 | `becoming/Becoming/Evolution.lean`: `price, offspring`；普莱斯（Price）多代选择演化方程（形式上亦与复制子相接） |
| **裁** | `projection` ← `序 群 共` | 多体与演化 | **裁** := `唯以一单者之序为全群共序` | `共(7)` `单(2)` `序(0)` `群(3)` | 0 | `becoming/Becoming/ArrowAggregation.lean`: `DictatesOn, projection_laws`；阿罗独裁者归并定理之专断归结（无公共可加合致盲） |
| **基** | `invariant` | 空间与量子古典 | **基** := `正距与合律所共在之下底` | `共(7)` `合(0)` `底(4)` `律(0)` `正(0)` `距(0)` | 2 | `universal-kernel/UniversalKernel/Base.lean`: `Distinguishability, AdmissibleMap`；L0 UniversalKernel 公理底层接口基底 |
| **孤** | `projection` ← `共 传` | 空间与量子古典 | **孤** := `非共之二态不可为同渠并传而各保自态` | `传(5)` `保(3)` `共(7)` `同(0)` `并(3)` `态(0)` `渠(4)` | 0 | `quantum-operator-layer/QuantumOperatorLayer/PureMarginalFactorization.lean`: `l3_no_faithful_qubit_pair_broadcasting, pure_broadcasting_eq_cloning`；L3 量子纯态对（|0⟩,|+⟩）不可忠实广播（无克隆之基底距证明） |
| **扰** | `invariant` | 空间与量子古典 | **扰** := `由测或外入界而先态有非无之距移` | `先(1)` `入(0)` `外(1)` `态(0)` `测(7)` `界(0)` `移(2)` `距(0)` | 5 | `operational-space/OperationalSpace/Classicality.lean`: `incompatible_implies_instrument_disturbs`；测量反作用扰动（非相容蕴含必然扰动） |
| **穿** | `invariant` | 空间与量子古典 | **穿** := `随流上移而终逾障限` | `流(2)` `移(2)` `终(4)` `逾(3)` `限(0)` `随(5)` `障(7)` | 0 | `constructive-synthesis/ConstructiveSynthesis/ExponentialBarrierCrossing.lean`: `crossed_expWealth_iff`；势障穿破事件（probability ≤ exp 负上界） |
| **叠** | `projection` ← `界 外 交 间` | 跨域与重叠边界 | **叠** := `两界于外读或储补上相交而共入一间` | `交(5)` `储(0)` `入(0)` `共(7)` `外(1)` `界(0)` `补(0)` `读(0)` `间(5)` | 2 | `overlapping-boundaries/OverlappingBoundaries/Core.lean`: `BoundarySystem, perceivedOverlap, sustenanceOverlap`；感知重叠边界 vs 真正维生供给重叠边界之区分 |
| **点** | `construction` ⚔ `盲 溃` | 跨域与重叠边界 | **点** := `于多界步中察出新耗与共限之实所` | `中(6)` `共(7)` `出(2)` `多(1)` `实(2)` `察(7)` `新(3)` `步(0)` `界(0)` `耗(0)` `限(0)` | 0 | `becoming/Becoming/DynamicSiteCapDiscovery.lean`: `dynamicDiscovery_discharges_minimax_switchover_kernel, omitted_shared_cap_breaks_switchover_reserve`；动态风险点位发现：遗漏隐藏共享上限即击穿切换储备 |
| **影** | `projection` ← `粗 维 误` | 跨尺度与组合 | **影** := `高维态流由粗界而有之误量` | `态(0)` `流(2)` `界(0)` `粗(2)` `维(4)` `误(7)` `量(0)` `高(1)` | 0 | `becoming/Becoming/CausalAbstraction.lean`: `step_projection_err`；因果抽象投影误差界（依赖真实态分布） |
| **池** | `construction` ⚔ `震 失` | 跨尺度与组合 | **池** := `合多律于同一共步下而并证其核` | `共(7)` `合(0)` `同(0)` `多(1)` `并(3)` `律(0)` `核(5)` `步(0)` `证(5)` | 0 | `becoming/Becoming/FamilyLaxViability.lean`: `certificate_pooled_iff, JoinClosed.pooled_kernel`；联立池化维生认证（需同步期或并闭假定） |
| **切** | `construction` ⚔ `锁 晦` | 锁定与探转 | **切** := `由察而止先并换后律之步` | `先(1)` `后(1)` `察(7)` `并(3)` `律(0)` `止(3)` `步(0)` | 1 | `constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureClocks.lean`: `SwitchPhase, triggerPhase`；切换相位门限（SwitchPhase）：触发架构与目标重构 |
| **惯** | `invariant` | 锁定与探转 | **惯** := `由减耗而常复先步且多入闭槽之机` | `先(1)` `入(0)` `减(2)` `复(7)` `多(1)` `常(3)` `机(3)` `槽(3)` `步(0)` `耗(0)` `闭(3)` | 1 | `generative-viability/GenerativeViability/HoldBeforeSteeringTheory.lean`: `reflexGrooveStep, reflexGrooveOrbit`；习惯反射深槽（Reflex Groove）：效率带来盲惯性风险 |
| **托** | `construction` ⚔ `溃 误` | 锁定与探转 | **托** := `有间衡算与底限守接` | `守(4)` `底(4)` `接(7)` `算(3)` `衡(3)` `间(5)` `限(0)` | 0 | `concern-emergence/OpenConcern/MeasuredHandoffs.lean`: `MeasuredReserveHandoff, MeasuredReserveHandoff.floor_and_balance`；带储备衡算托付（Measured Reserve Handoff） |
| **持** | `construction` ⚔ `耗 锁` | 锁定与探转 | **持** := `在未察之先止选不变以少耗保底` | `保(3)` `先(1)` `变(2)` `察(7)` `少(1)` `底(4)` `未(2)` `止(3)` `耗(0)` `选(0)` | 0 | `generative-viability/GenerativeViability/HoldBeforeSteering.lean`: `generative-viability/GenerativeViability/HoldBeforeSteeringTheory.lean:inhibitoryHoldStep, generative-viability/GenerativeViability/HoldBeforeSteeringWitnesses.lean:HoldKeepsFloorSteerFalls`；抑制性静持（Inhibitory Hold）：未读清前盲动比持守更费耗 |
| **撤** | `construction` ⚔ `锁 亡` | 锁定与探转 | **撤** := `所为之接选皆保不亡后门而可返` | `亡(2)` `保(3)` `后(1)` `接(7)` `返(3)` `选(0)` `门(3)` | 2 | `constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureOpenFuture.lean`: `openFuture_preserved_under_revocable_handoff`；可撤回交接（Revocable Handoff）：保护开放未来（AG EF）之核心原语 |
| **私** | `construction` ⚔ `伪 盲` | 锁定与探转 | **私** := `非共于外流唯内探可得之隐选` | `共(7)` `内(0)` `外(1)` `探(6)` `流(2)` `选(0)` `隐(2)` | 2 | `constructive-synthesis/ConstructiveSynthesis/WaldChernoffDetectionWitnesses.lean`: `calibrated_private_probe_wald_ville_bridge`；私人校准暗探（Calibrated Private Probe）：打破被动盲点与博弈掩饰 |
| **情** | `invariant` | 防火墙与规范 | **情** := `合实测之失与受方害界而显真` | `受(2)` `合(0)` `失(0)` `实(2)` `害(0)` `方(1)` `显(1)` `测(7)` `界(0)` `真(1)` | 0 | `concern-emergence/OpenConcern/CoreTheory.lean`: `ConcernStage, w1Neglect_kernel_cert`；经验用域（用）败例（TESTS.md）与显式关切之真实接面 |

### Tier 9（本层 `12` 字）

| 字 | 角色 | 域 | 递归定义式（`X := 公式`） | 直接依赖 | 下游被依 | Lean 4 锚点与前提边界 |
| :---: | :---: | :--- | :--- | :--- | :---: | :--- |
| **噪** | `projection` ← `扰 序 保` | L2·统计学习与内模 | **噪** := `虽入外小扰而互易其序仍保不异` | `仍(2)` `保(3)` `入(0)` `外(1)` `序(0)` `异(1)` `扰(8)` `易(3)` | 0 | `free-energy/CellsUnderNoise.lean`: `Invariant, Exchangeable, KernelCommutes`；噪声细胞群下的可交换不变律与转移核对易 |
| **锥** | `projection` ← `正 基 闭` | L3·量子算子与古典桥 | **锥** := `于正基上合多态而闭且唯一可分之界` | `分(0)` `合(0)` `基(8)` `多(1)` `态(0)` `正(0)` `界(0)` `闭(3)` | 1 | `quantum-operator-layer/QuantumOperatorLayer/QuantumCone.lean`: `quantum_classical_equiv_iff_subsingleton, quantum_dualClosed`；对偶闭正锥与古典单纯形等价判准（仅当维数 ≤1 时量子退化为古典） |
| **裕** | `construction` ⚔ `扰 耗` | 储耗与余量 | **裕** := `随变界内仍保而未扰耗之间` | `仍(2)` `保(3)` `内(0)` `变(2)` `扰(8)` `未(2)` `界(0)` `耗(0)` `间(5)` `随(5)` | 0 | `generative-viability/GenerativeViability/DynamicSubalgebraBoundaryTheory.lean`: `subalgebraHeadroom, maxDisturbDraw`；动态子代数余量：受测量扰动上限支配 |
| **扶** | `construction` ⚔ `占 亡` | 多体与演化 | **扶** := `以补相助而不减自储且撤后仍各守核` | `仍(2)` `储(0)` `减(2)` `助(5)` `后(1)` `守(4)` `撤(8)` `核(5)` `补(0)` | 2 | `generative-viability/GenerativeViability/NonPossessiveSupport.lean`: `generative-viability/GenerativeViability/NonPossessiveSupportTheory.lean:NonPossessive, generative-viability/GenerativeViability/NonPossessiveSupportWitnesses.lean:CareKeepsFloorsOnlyEnablingSurvivesExit`；非占有式赋能扶持（Non-Possessive Support）：真正健康治理/人机共生判准 |
| **网** | `construction` ⚔ `锁 溃` | 多体与演化 | **网** := `众者以互助合际而一撤仍续` | `仍(2)` `众(2)` `助(5)` `合(0)` `撤(8)` `续(3)` `际(0)` | 0 | `generative-viability/GenerativeViability/CoRegulationAndNetworks.lean`: `coregTrajectory_after_withdrawal`；去中心互助协同网络：单点退出后全网轨迹持续健壮 |
| **和** | `construction` ⚔ `戈 叠` | 跨域与重叠边界 | **和** := `各守限而不逾外且于互叠中保异而共协` | `中(6)` `保(3)` `共(7)` `协(5)` `叠(8)` `外(1)` `守(4)` `异(1)` `逾(3)` `限(0)` | 0 | `overlapping-boundaries/OverlappingBoundaries/StoppingConflictDynamics.lean`: `zhigePush, zhigePush_deters_of_gt`；止戈威慑与异合之和：护持各方底界而不陷入均匀化吞并 |
| **戈** | `projection` ← `叠 枯 背 耗` | 跨域与重叠边界 | **戈** := `两方于叠界上互背而入耗枯之局` | `入(0)` `叠(8)` `局(2)` `方(1)` `枯(5)` `界(0)` `耗(0)` `背(6)` | 0 | `overlapping-boundaries/OverlappingBoundaries/StoppingConflictCore.lean`: `DefenseMode, grimTriggerWarProcess`；重叠边界猜忌引发冷酷触发螺旋升级与共同耗枯 |
| **敛** | `invariant` | 跨尺度与组合 | **敛** := `虽有外小扰而由缩相合仍守界内` | `仍(2)` `内(0)` `合(0)` `外(1)` `守(4)` `扰(8)` `界(0)` `缩(5)` | 4 | `becoming/Becoming/LaxChain.lean`: `lax_kernel_of_chain_certificate, chain_eps`；松弛链吸收收缩稳定定理（αΔ+ε ≤ Δ）；严于静态闭核 |
| **横** | `invariant` | 跨尺度与组合 | **横** := `并多局态共其基而合为一` | `共(7)` `合(0)` `基(8)` `多(1)` `局(2)` `并(3)` `态(0)` | 0 | `becoming/Becoming/PolyComposition.lean`: `PolyComponent.ofOpenComponent, ofOpenComponent_kernel_iff`；水平并发共享端口组合（PolyComponent） |
| **伪** | `invariant` | 锁定与探转 | **伪** := `同外界而内异唯私探乃得真分` | `内(0)` `分(0)` `同(0)` `外(1)` `异(1)` `探(6)` `界(0)` `真(1)` `私(8)` | 2 | `constructive-synthesis/ConstructiveSynthesis/WaldChernoffDetectionWitnesses.lean`: `passive_blindness_vs_active_probe_separation`；伪装的检测模型区分静读无异与主动探测的响应差异。 |
| **绊** | `construction` ⚔ `惯 锁` | 锁定与探转 | **绊** := `不入常惯流而每有有限步一破锁` | `入(0)` `常(3)` `惯(8)` `步(0)` `流(2)` `破(4)` `锁(4)` `限(0)` | 0 | `generative-viability/GenerativeViability/HoldBeforeSteeringTheory.lean`: `epiphenomenalNarrativeStep, HoldInquiryState`；反附带现象绊线（Anti-Epiphenomenal Tripwire）：防叙事与实际操控脱离 |
| **转** | `construction` ⚔ `锁 晦 枯` | 锁定与探转 | **转** := `由察与切而变选律以再开返门` | `切(8)` `变(2)` `察(7)` `开(4)` `律(0)` `返(3)` `选(0)` `门(3)` | 5 | `constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureClocks.lean`: `SwitchPhase, triggerPhase`；系统转向（Steer / Switch）：不可迟于三限 |

### Tier 10（本层 `13` 字）

| 字 | 角色 | 域 | 递归定义式（`X := 公式`） | 直接依赖 | 下游被依 | Lean 4 锚点与前提边界 |
| :---: | :---: | :--- | :--- | :--- | :---: | :--- |
| **特** | `projection` ← `滞 界 溃` | L2·统计学习与内模 | **特** := `随步转而常有滞与复溃之维界` | `复(7)` `常(3)` `步(0)` `溃(7)` `滞(6)` `界(0)` `维(4)` `转(9)` `随(5)` | 0 | `moving-feature-cone/MovingFeatureCone.lean`: `feature_delay_linear_fa_collapse, two_stage_rotation_relapse`；移动特征锥与两阶段旋转在线复发壁垒 |
| **功** | `projection` ← `储 熵 效` | L2·自由能与物理极限 | **功** := `于储与熵差中仍可转为效之量` | `中(6)` `仍(2)` `储(0)` `差(6)` `效(6)` `熵(0)` `转(9)` `量(0)` | 0 | `physics/EntropyProduction.lean`: `ExergyBalance, DestroysAtLeast`；可用有效功（Exergy）：受第二定律单程不可逆熵产下界扣除 |
| **隙** | `projection` ← `距 缩 敛` | L2·谱阶与渐近收敛 | **隙** := `高上与二高序之间由以缩敛之距差` | `差(6)` `序(0)` `敛(9)` `缩(5)` `距(0)` `间(5)` `高(1)` | 1 | `representation/Representation/PerronPrimitive.lean`: `spread_nonincreasing, primitive_settles`；Perron–Frobenius 谱隙与遍历混合收敛速率支配量 |
| **混** | `projection` ← `伪 盲 外` | L2·连续诊断与信息下界 | **混** := `多异态与外读相合为伪同而盲其真` | `伪(9)` `合(0)` `同(0)` `外(1)` `多(1)` `异(1)` `态(0)` `盲(3)` `真(1)` `读(0)` | 0 | `quantitative-transfer/QuantitativeTransfer.lean`: `aliased_anchor_breaks_panel_sd_with_zero_youdenJ, consensus_break_vs_hidden_signal_witness`；锚点混叠与表面共识破裂（Youden J = 0 下隐信号仍致命漂移） |
| **管** | `projection` ← `缩 渠 敛` | L2·连续诊断与信息下界 | **管** := `由缩渠所保而多态终敛入不亡之界` | `亡(2)` `保(3)` `入(0)` `多(1)` `态(0)` `敛(9)` `渠(4)` `界(0)` `终(4)` `缩(5)` | 0 | `observational-channels/ObservationalChannels/ObservationalFidelity.lean`: `aggregated_defect_support_tube, cemetery_direction_tube_attained`；Dobrushin 收缩管与坟墓方向缺损极值到达定理 |
| **对** | `projection` ← `正 效 分` | L3·量子算子与古典桥 | **对** := `于二正锥不相入者以正效而分之` | `入(0)` `分(0)` `效(6)` `正(0)` `锥(9)` | 0 | `operational-space/OperationalSpace/Cones/FiniteSeparation.lean`: `finite_farkas, InCone`；有限维 Farkas 对偶超平面分离定理 |
| **余** | `invariant` | 储耗与余量 | **余** := `于选后仍保而可再转之未尽间量` | `仍(2)` `保(3)` `后(1)` `尽(1)` `未(2)` `转(9)` `选(0)` `量(0)` `间(5)` | 1 | `observational-channels/ObservationalChannels/ClassicalL2.lean`: `optSurplus, optionValue_loss_eq_half_baseNorm_drop`；期权剩余价值：恰与 1/2 基底范数跌幅对应 |
| **占** | `projection` ← `扶 储 亡` | 多体与演化 | **占** := `虽相扶而受者无自储故无扶即亡` | `亡(2)` `储(0)` `受(2)` `扶(9)` | 0 | `generative-viability/GenerativeViability/NonPossessiveSupportTheory.lean`: `Possessive, indispensability_trap_vs_self_effacing_handoff`；占有式不可缺陷阱：助者若垄断存续底盘即沦为依附控制 |
| **廉** | `projection` ← `伪 私 言` | 多体与演化 | **廉** := `虽伪言私读仍不逾实言所得之选律` | `仍(2)` `伪(9)` `实(2)` `律(0)` `私(8)` `言(0)` `读(0)` `选(0)` `逾(3)` | 0 | `becoming/Becoming/StrategyProof.lean`: `StrategyProof, StrategyProofOn`；防策略操纵律（Strategy-Proof）；全序域常迫归单裁或常值 |
| **护** | `construction` ⚔ `害` | 多体与演化 | **护** := `扶守众界且保少者不入害` | `众(2)` `保(3)` `入(0)` `守(4)` `害(0)` `少(1)` `扶(9)` `界(0)` | 0 | `concern-emergence/OpenConcern/CrossLayerCondensation.lean`: `w3_ft_iff_minority_harm`；弱势/少数方防害护守（不可被全局均值吞没） |
| **几** | `invariant` | 锁定与探转 | **几** := `察与转皆早于枯锁晦三限而有之先机` | `先(1)` `察(7)` `早(2)` `晦(4)` `机(3)` `枯(5)` `转(9)` `锁(4)` `限(0)` | 0 | `constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureClocks.lean`: `reflective_competing_clocks_iff`；可逆拯救先机：唯一能打破自锁死局的因果窗口 |
| **稳** | `projection` ← `静 扰 敛` | 锁定与探转 | **稳** := `静态虽有小扰而仍敛返于自者` | `仍(2)` `态(0)` `扰(8)` `敛(9)` `返(3)` `静(3)` | 3 | `warning/FoldBifurcation.lean`: `fold_rests_stability`；局域渐近稳定性；过拐则骤失 |
| **追** | `projection` ← `漂 敛` | 锁定与探转 | **追** := `随漂而变选步率终敛入有界之内` | `入(0)` `内(0)` `变(2)` `敛(9)` `步(0)` `漂(6)` `率(0)` `界(0)` `终(4)` `选(0)` `随(5)` | 0 | `constructive-synthesis/ConstructiveSynthesis/NonStationarySGDTrackingTheory.lean`: `moving_target_asymptotic_radius_certifies_kernel`；在漂移速率小于步进收缩界时实现有界追踪维生 |

### Tier 11（本层 `5` 字）

| 字 | 角色 | 域 | 递归定义式（`X := 公式`） | 直接依赖 | 下游被依 | Lean 4 锚点与前提边界 |
| :---: | :---: | :--- | :--- | :--- | :---: | :--- |
| **韧** | `construction` ⚔ `漂 扰` | L2·统计学习与内模 | **韧** := `虽多漂与外扰仍不失稳解之内模` | `仍(2)` `内(0)` `外(1)` `多(1)` `失(0)` `扰(8)` `模(6)` `漂(6)` `稳(10)` `解(1)` | 0 | `internal-model/RobustInternalModel.lean`: `Regulates, Nonresonant`；非共振条件下鲁棒内模调节器（抗外部扰动频谱） |
| **趋** | `projection` ← `步 稳 距` | L2·谱阶与渐近收敛 | **趋** := `随步多增而与静稳之距终减至无` | `减(2)` `增(2)` `多(1)` `步(0)` `稳(10)` `终(4)` `距(0)` `随(5)` `静(3)` | 0 | `becoming-reals/BecomingReals.lean`: `iterVar_tendsto_stationaryVariance, iterVar_eq_metricSlack`；迭代方差与度规余量渐近趋近稳态边界 |
| **利** | `invariant` | 储耗与余量 | **利** := `合于界而增其可用之余` | `余(10)` `合(0)` `增(2)` `界(0)` | 0 | `becoming/Becoming/Kernel/DissipativeOpen.lean`: `nat_stretch_balance`；Tier C1 域用益：合界而增可用余裕 |
| **谬** | `projection` ← `遗 判 误 隙` | 跨域与重叠边界 | **谬** := `有界外遗而入探判误失之常隙` | `入(0)` `判(3)` `外(1)` `失(0)` `常(3)` `探(6)` `界(0)` `误(7)` `遗(2)` `隙(10)` | 0 | `becoming/Becoming/FallibleInquiry.lean`: `coverage_le_errors_add_timed_reach, error_bounds_require_timed_reach`；可错经验探究三角恒等界：覆盖率 ≤ 误差 + 时限内可达 |
| **拐** | `projection` ← `稳 静 转` | 锁定与探转 | **拐** := `多静态合亡而失稳之限转` | `亡(2)` `合(0)` `多(1)` `失(0)` `态(0)` `稳(10)` `转(9)` `限(0)` `静(3)` | 1 | `warning/FoldBifurcation.lean`: `fold_no_rest, fold_bottleneck`；折叠鞍结分岔临界点（Fold Bifurcation） |

### Tier 12（本层 `1` 字）

| 字 | 角色 | 域 | 递归定义式（`X := 公式`） | 直接依赖 | 下游被依 | Lean 4 锚点与前提边界 |
| :---: | :---: | :--- | :--- | :--- | :---: | :--- |
| **缓** | `projection` ← `拐 滞` | 锁定与探转 | **缓** := `至拐先滞增而返静愈晚` | `先(1)` `增(2)` `拐(11)` `晚(2)` `滞(6)` `返(3)` `静(3)` | 0 | `warning/SlowingDown.lean`: `stationaryVariance_tendsto, stationaryVariance_strictMonoOn`；临界慢化（Critical Slowing Down）：越近折叠拐点方差与恢复时趋增 |

## 六、中文构词代数层（`AA` 叠词态势 × `AB` 复合词收束与整合，`Δ|GLYPHS| = 0`）

> 在 `277` 形式单字与整句《道理经》之间，中文通过 **叠词（`AA`）** 表达跨步/跨尺度持续态势，通过 **双字复合词（`AB`）** 实现**边界收束（Narrowing）**与**结构整合（Composition）**——零新增单字即可长出精确的态势感知与理性表达词库。

### 6.1 叠词态势算子（`AA` · 共 `7` 项）

| 叠词 | 角色 | 动力学 / 态势含义 | L2 无损形式签名 | Lean 4 实名锚点 |
| :---: | :---: | :--- | :--- | :--- |
| **步步** | `invariant` | 沿动作词逐步复合。若每个动作的终点唯一确定其起点，整词也有这一性质。 | `[∀a, «定前» (F a)] ⊢ ∀as x y z, «历» F as x z → «历» F as y z → x=y` | `becoming/Becoming/GrammarLaws.lean`: `«历», «历之定前»` |
| **代代** | `invariant` | 逐代核算维持所需的汲取量。每名在场成员的净汲取若至少为 d，总汲取便覆盖该代人数乘以 d。 | `[Distinct (G.family t) ∧ ∀p ∈ G.family t, p ∈ L.present t ∧ d ≤ L.residue ds t p] ⊢ d * G.size t ≤ L.drawnFrom ds t` | `becoming/Becoming/LineageInflow.lean`: `inflow_within_beyond_on, upkeep_le_drawn` |
| **阶阶** | `invariant` | 按封装树的层级合成证书。宏观证书经步幅、层内余量与吸收界传到闭合过程的初态。 | `[Strict σ ∧ stride_le ∧ SealTree Mstride stride_le simC g inner ∧ Certificate (closedMacroProcess RX RC drawQ) guardQ KQ ∧ excursion ∧ inner Δ ρ ∧ absorb ∧ margin ∧ epX₀ ∧ epC₀ ∧ initQ（各前提见 sealTree_closed_lax_kernel）] ⊢ Kernel (closedProcess C c obs channel G envDraw jointAdm) (fun u => P u ∧ c.K u.2) (x₀, init)` | `becoming/Becoming/SealedLaxComposition.lean`: `SealTree, sealTree_closed_lax_kernel` |
| **环环** | `invariant` | 逐环考察反馈。二元交耦时，两个端口的二次供给界共同约束加权储量。 | `[γ₁,γ₂ ≥ 0 ∧ γ₁γ₂ ≤ 1 ∧ (∀i∈{1,2}, ∀u y, Cᵢ.supplyRate u y ≤ γᵢ²u²−y²) ∧ (∀z, W(z) ≤ R → guard z) ∧ W(x) ≤ R] ⊢ Kernel (crossFeedbackProcess C₁ C₂) guard x，W = smallGainStorage C₁ C₂ γ₁ γ₂` | `operational-space/OperationalSpace/WillemsDissipative.lean`: `crossFeedbackProcess, quadratic_small_gain_certifies_kernel` |
| **时时** | `invariant` | 在每个给定时刻 t，比较同一界面内的两段历史；全部经此界面作出的选择一致，恰好刻画截至 t 的可观测相同。 | `∀t, (∀s, W.SelectsThrough obs g t s → (s l ↔ s l′)) ↔ W.AlikeThroughUpTo obs g l l′ t` | `becoming/Becoming/Selection.lean`: `SelectsThrough, selects_alike_iff` |
| **轮轮** | `construction` | 逐轮扣除探测开销。当前储量覆盖本轮、余轮与转向余量时，执行本轮后仍能覆盖余轮。 | `[H ≤ probeTot ∧ xcrit+(rem+1)*probeTot+postSpan ≤ x] ⊢ xcrit+rem*probeTot+postSpan ≤ (x−H)+g_val` | `becoming/Becoming/ActiveInquiryLoop.lean`: `InquiryMode, explore_margin_step` |
| **生生** | `orientation` | 规范立向（向〔生〕）持续开新而不闭死所由生的伦理方向（绝不简化为力学定常态） | `生[∅_dyn]：合(异) ∧ 不绝所由生 ∧ 常开可返` | `—` (规范立向 向〔生〕 零动力学锚) |

### 6.2 复合词结构算子（`AB` · 共 `22` 项）

| 复合词 | 构词机制 | 角色 | 理性界定（含自盲吸锁/文化投影映射） | L2 无损形式签名 | Lean 4 实名锚点 |
| :---: | :---: | :---: | :--- | :--- | :--- |
| **界盲** | `narrowing` | `invariant` | 同一读界合并了性质相反的两态。任何沿此界闭合的证书都无法兼得健全与完备。 | `[Agree s t ∧ P s ∧ ¬P t ∧ Closed Agree C] ⊢ ¬((∀u, P u → C u) ∧ (∀u, C u → P u))` | `becoming/Becoming/Kernel/Modal.lean`: `agree_refutes_closed_cert` |
| **晦盲** | `narrowing` | `invariant` | 观测更新若总经当前读数分解，已合并的两态会持续不可分。 | `[(∀q g, FactorsThroughCurrent L q g) ∧ qₜ(y₁)=qₜ(y₂)] ⊢ ∀k, qₜ₊ₖ(y₁)=qₜ₊ₖ(y₂)，qₜ 为同一运行在 t 的观测映射` | `constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFuture.lean`: `constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureWitnesses.lean:activeSelfBlindingLoop, constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureTheory.lean:self_blinding_merges_stay_merged` |
| **静读无异** | `narrowing` | `projection` | 静读所得证据相同。两通道的报警概率相等时，虚警率与漏检率之和为一。 | `[ActionAbsCont P₁ P₀ ∧ maxActionKL P₁ P₀ = 0] ⊢ ∀test T, alarmProb P₀ test [] T = alarmProb P₁ test [] T ∧ alarmProb P₀ test [] T + (1−alarmProb P₁ test [] T) = 1` | `constructive-synthesis/ConstructiveSynthesis/WaldChernoffDetectionWitnesses.lean`: `passive_blindness_vs_active_probe_separation, zero_maxActionKL_forces_blindness` |
| **偏锁** | `narrowing` | `invariant` | 更新依获益份额而变，偏好向上闭合；在给定的更新轨道上，锁定后每步仍锁定。 | `[Raises P favours f ∧ ReadsShare P M h ∧ (∀r r′, M.le r r′ → favours r → favours r′) ∧ Locked M favours h (paced f h reads c t)] ⊢ ∀k, Locked M favours h (paced f h reads c (t+k))` | `becoming/Becoming/RuleCapture.lean`: `Locked, locked_stays, Raises` |
| **晦锁** | `composition` | `invariant` | 自盲吸锁的具体见证。原先可分的两条运行被合并，读数与回执持续相同，底层储量却走向不同结果。；*人文/历史投影*：`腐（不流之溃）`、`蔽锢（蒙眼焊死）`、`meta-attractor (alias)` | `[activeSelfBlindingLoop，初观 fullObs，初律 1，初态 a=(2,5), b=(2,3)] ⊢ fullObs a ≠ fullObs b ∧ (∀k, 0 < stateₐ(1+k).2 ∧ stateᵦ(3+k).2 = 0 ∧ receiptₐ(1+k)=receiptᵦ(1+k))` | `constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFuture.lean`: `constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureWitnesses.lean:activeSelfBlindingLoop, constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureClocks.lean:reflective_competing_clocks_iff, constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureWitnesses.lean:active_self_blinding_rewrite_witness` |
| **锁而失增** | `composition` | `invariant` | 锁定持续期间，未读出的损失量仍逐步增长。；*人文/历史投影*：`腐败（流水不腐之反面：封闭内溃）`、`内卷（无新开之密耗）`、`异化（规反成标）` | `[Raises ∧ ReadsShare ∧ favours 向上闭合 ∧ Accrues fB ∧ Locked M favours hA (a,g)] ⊢ ∀t, b+t ≤ bₜ ∧ Locked M favours hA (aₜ,gₜ) ∧ P.le a aₜ ∧ M.le g gₜ，((aₜ,bₜ),gₜ) 为 lock_outlives_loss 的联合轨道` | `becoming/Becoming/ClosedCapture.lean`: `lock_outlives_loss` |
| **闭锁** | `composition` | `invariant` | 从集合中的初态出发，沿关系的闭包可到达的每一态仍在集合内。 | `[Closed R S ∧ S x ∧ «所闭» R x y] ⊢ S y` | `becoming/Becoming/Kernel/Modal.lean`: `Closed, becoming/Becoming/GrammarLaws.lean:closed_closure` |
| **察转** | `composition` | `construction` | 先察后转。察觉与切换合计耗时须严格早于耗枯、锁死与自盲中的最早期限。 | `(∃π : CausalPolicy, EscapesEveryDisturbance C π) ↔ τ_detect+τ_switch < min(τ_deplete,min(τ_lockout,τ_self_blind))` | `constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureClocks.lean`: `reflective_competing_clocks_iff` |
| **储耗** | `composition` | `invariant` | 同一步的储量账：储量函数为 D.storage，补为该端口的 D.supply，耗为 D.draw。 | `[y = D.out x u ∧ D.step x u x′] ⊢ 储[D](x′) + 补[D](u,y) ≤ 储[D](x) + 耗[D](u,y)` | `becoming/Becoming/Kernel/DissipativeOpen.lean`: `DiscreteDissipative, nat_stretch_balance` |
| **补耗** | `composition` | `invariant` | 在资源族 ds 上逐步比较补入量与取用量，以每步亏缺 d 约束窗口末的库存。 | `[∀j<n, L.BalancesOn W ds (T+j) ∧ L.replenishment ds (T+j)+d ≤ L.uptake ds (T+j)] ⊢ W.stock ds (T+n)+n*d ≤ W.stock ds T` | `becoming/Becoming/UnifiedDrawdown.lean`: `family_deficit_ends_within, deficit_bounded_within` |
| **粗细** | `composition` | `construction` | 粗界因隐藏差异而超支，细界因界面成本而超支。可行的中界在类数上严格介于二者之间。 | `[xs≠[] ∧ ifaceDraw 随类数单调 ∧ 粗界至少一纤维超过预算 ∧ R_max < floor+ifaceDraw(O_fine) ∧ floor+worstTotalBurden(O_star) ≤ R_max ∧ Refines xs O_star O_coarse] ⊢ classCount xs O_coarse < classCount xs O_star < classCount xs O_fine` | `generative-viability/GenerativeViability/CoreComposition.lean`: `boundary_sweet_spot_sandwich` |
| **纵横** | `composition` | `invariant` | 纵向由吸收半径传递核证书；横向把一个开放组件嵌入单组件端口网络时保留核成员资格。 | `[VSimulation ∧ 半径内增益仍在半径内 ∧ guardQ 可沿近邻传回 guardS ∧ q∈核_Q ∧ near(s,q,r₀) ∧ r₀≤radius] ⊢ s∈核_P；[ofOpenComponent 的单组件嵌入与接口契约] ⊢ Kernel_open(st) ↔ Kernel_poly(ofOpenState st)` | `becoming/Becoming/Kernel/Enriched.lean`: `VSimulation, VSimulation.absorbing_radius_transfer, becoming/Becoming/PolyComposition.lean:ofOpenComponent_kernel_iff` |
| **止戈** | `composition` | `construction` | 死区内推力为零；越界时，斜率与上限共同决定可担保的威慑量。 | `[abs(x) ≤ τ] ⊢ zhigePush cap τ k x = 0；[0 ≤ cap ∧ 0 ≤ k ∧ τ < abs(x) ∧ deter ≤ k*abs(x) ∧ deter ≤ cap] ⊢ deter ≤ abs(zhigePush cap τ k x) ≤ cap` | `overlapping-boundaries/OverlappingBoundaries/StoppingConflictDynamics.lean`: `zhigePush, zhigePush_deters_of_gt, zhigePush_eq_zero_of_abs_le, abs_zhigePush_le` |
| **私探** | `narrowing` | `construction` | 校准私探带来正的信息量。在零假设的条件概率界内，校准 e 过程控制有限窗口的虚警。 | `[0<e<1/2 ∧ 0<α] ⊢ 0<binaryKL(1/2,e) ∧ (∀K, (∀h, (K h).w true ≤ e) → ∀T, treeProb K (crossed Mₑ (1/α)) [] T ≤ α)，Mₑ 为 calibrated_private_probe_wald_ville_bridge 指定的 KT e 过程` | `constructive-synthesis/ConstructiveSynthesis/WaldChernoffDetectionWitnesses.lean`: `calibrated_private_probe_wald_ville_bridge` |
| **实情** | `composition` | `invariant` | 关切界面记录受方底线；疏忽见证与有限窗监视分别说明守住了什么、还能漏掉什么。 | `[C : ConcernStage ∧ C.base.anchorGuard s ∧ C.concerned e] ⊢ C.entityFloor s e ≤ C.entityReserve s e；w1Neglect_kernel_cert：核证书的集合为 {st ∣ 2 ≤ st.1}；锥形轨迹反例：健全监视在坏轨的共同前缀上仍为未决` | `concern-emergence/OpenConcern/Core.lean`: `concern-emergence/OpenConcern/CoreTheory.lean:ConcernStage, concern-emergence/OpenConcern/CoreTheory.lean:w1Neglect_kernel_cert, becoming/Becoming/PremiseRecognition.lean:passing_finite_monitors_never_entails_eternal_premise` |
| **撤后自持** | `narrowing` | `construction` | 在给定的照护见证中，照护过程守住双方底线；在规定的辅助期届满后撤出，受方在赋能式耦合下仍可自主守底。 | `[p = witnessNonPossessiveSupportParams] ⊢ CareKeepsFloorsOnlyEnablingSurvivesExit p ∧ PostExitAutonomous p.coupling couplingEnabling ∧ ¬PostExitAutonomous p.coupling couplingPossessive` | `generative-viability/GenerativeViability/NonPossessiveSupportWitnesses.lean`: `CareKeepsFloorsOnlyEnablingSurvivesExit, careKeepsFloorsOnlyEnablingSurvivesExit_witness` |
| **撤后失守** | `narrowing` | `projection` | 撤出后，单独补入不足的受方库存会跌破底线；若交接后的补入够用，则相应共享池仍守底。 | `[0<floorB ≤ rB_T ∧ renewSolo < drawB ∧ drawB ≤ renewAfter；交接、偏好与损失前提见 indispensability_trap_vs_self_effacing_handoff] ⊢ ∃u ≤ (rB_T−floorB)/(drawB−renewSolo)+1, sharedOrbitUncond ⟨floorB,rB_T,renewSolo,drawB,0,0⟩ u < floorB` | `generative-viability/GenerativeViability/NonPossessiveSupportTheory.lean`: `indispensability_trap_vs_self_effacing_handoff` |
| **互助** | `composition` | `construction` | 在双同侪模型中，双方都锁定时彼此强化；交叉配对且辅助步数足够时，原先锁定的一方在撤出后仍可脱离聚焦。 | `[0<κo，记 c(x)=κc*x.carrier、o(x)=κo*x.other；o(A₁)≤c(A₁)，c(A₂)<o(A₂)，c(B₁)<o(B₁)，o(B₂)≤c(B₂)，c(A₁)<o(A₁)+κo*K，c(B₂)<o(B₂)+κo*K] ⊢ ∀u, peerCoregFocus κc κo pos A₁ B₁ K readsA (K+u)=false ∧ peerCoregFocus κc κo pos B₂ A₂ K readsB (K+u)=false` | `generative-viability/GenerativeViability/CoRegulationAndNetworks.lean`: `peerCanUnlock, coregTrajectory_after_withdrawal, guardian_free_mutual_coregulation_echo_vs_bootstrap` |
| **贯通** | `composition` | `construction` | 每层残差权重的总和给出穿过整叠通道后的距离下界；总和上界小于二分之一时，下界系数为正。 | `[layers : List (ResidualLayer B) ∧ Σλₖ ≤ Λ] ⊢ (1−2Λ)·距[B](x,y) ≤ 距[B](stack.map x,stack.map y)，stack = composeResidualStack B layers` | `real-dynamics/RealDynamics/OperationalDichotomy.lean`: `residualChannel, operational_passthrough_dichotomy, residualStack_baseDist_uniform_floor` |
| **潜同于熵** | `composition` | `projection` | 在有限指标集上，变分自由能与相对于同一组联合权重的散度取同一值。 | `潜[s](q,p) = 熵[s](q,p) = Σᵢ∈s qᵢ·(log qᵢ−log pᵢ)` | `free-energy/FreeEnergyReals.lean`: `freeEnergy, freeEnergy_eq_divergence` |
| **对易** | `composition` | `projection` | 两个复矩阵的交换子为零，当且仅当交换乘法次序后仍得同一矩阵。 | `comm A B = 0 ↔ A * B = B * A` | `quantum-operator-layer/QuantumOperatorLayer/IncompatibleObservables.lean`: `comm_eq_zero_iff, classical_vs_quantum_incompatibility_contrast` |
| **计失** | `composition` | `orientation` | 规范立向（向〔生〕）伦理记账核心：明计一去不返之单程损落与承受其失之主体 | `计[∅_dyn]：记(一去不返之耗失) ∧ 言(受者所失)` | `—` (规范立向 向〔生〕 零动力学锚) |

## 七、历史词表让渡桥接（`Grammar.lean` · 共 `7` 项）

| 旧 Lean 标识符 | 原文件 | 原动力学/等价用法 | 二维域格（理·用·向〔生〕·公）对应与不推界限 |
| :---: | :--- | :--- | :--- |
| `«生»` | `becoming/Becoming/Grammar.lean` | 旧版离散图/过程起点关系原语（begins / 始现，纯形式理域（理）动力学） | 在当前二维域格（理·用·向〔生〕·公）体系中让渡于 规范立向（向〔生〕）`生[∅_dyn]`（开放生生方向）；切勿将动力学「始现」与规范「生生」混为一谈（Firewall 2） |
| `«生生»` | `becoming/Becoming/Grammar.lean` | 旧版续生不息组合不动点算子（如 `«一之下无生生»`） | 形式层面的持续开新改以 `续 / 返 / 展`（形式理域·理）锚定；叠词 `生生[∅_dyn]` 专归 规范立向（向〔生〕）规范伦理愿向 |
| `«类»` | `becoming/Becoming/Grammar.lean` | 旧版按外部联系划分的等价关系（如 `«一为类»`） | 当前地图收编入观测划分原语 `界`（ContextEq）与对易同一 `同` |
| `«际»` | `becoming/Becoming/Grammar.lean` | 有向一步演化/耦合关系 R | 直接留任 Tier-0 核心极核 `际`（完全同位对齐） |
| `«及»` | `becoming/Becoming/Grammar.lean` | 沿 `际` 有限步可达传递闭包 Reach | 直接继承为 Tier-1 衍生字 `及 := 从一态由一步至多步际而至其态` |
| `«闭»` | `becoming/Becoming/GrammarLaws.lean` | 给定迁移下的单步封闭不越出谓词 | 直接与 `Becoming.Kernel.Modal.Closed` 统一为 `闭` |
| `«逾»` | `becoming/Becoming/GrammarLaws.lean` | 严格超越某序门限或上界 | 直接继承为 Tier-2 衍生字 `逾 := 由序而大且出其限` |

## 八、非领域词汇基底（`154` 字 = v2.5 基核 `53` + 扩展 `101` · 12 子桶互斥，零实词/禁用字碰撞）

> `schema_version: 3.0.0` 保留 v2.5 既有 5 桶基核（`53` 字，原 `当` 已三拆为 `即/今/应`）并将非西方 `(字, 位)` 正交功能家族（`101` 字，与 `30 roots ∪ 247 derived ∪ 14 banned_nicknames` 绝对零碰撞）置于以下显式扩展子桶；遵循 Rule 2，「依然未知」`unmapped_yet` 永久保留，`0` 出现绝不视作「死字」。

### 8.1 纯语法虚词集（`15` 字 `≤ 20`，零领域与零逻辑语义）

`为 乃 之 于 亦 从 以 其 在 故 既 然 由 至 虽`

### 8.2 逻辑、量词、模态与关系组合子（`27` 字，对应 Lean `Init` `Prop`/`Rel` 基底）

`不 与 且 互 仅 全 凡 则 即 可 各 唯 得 必 或 所 无 有 每 皆 相 者 而 能 自 若 非`

### 8.3 序阶极性比较子（`4` 字，为 Tier-0 `序` 定向破对偶）

`上 下 大 小`

### 8.4 有限基数 / 数词字面量（v2.5 `6` + v2.6 `7` = `13` 字：`零一二两三四五六七八九十半`）

| 数词字面量 | 数学常量 | 语境数学意义与实仓出处 |
| :---: | :---: | :--- |
| `零` | `0 : ℕ` | 数值零基元（v2.6 新增，严格解耦于存在否定「无」，区分 `0 ≠ ∅ ≠ ¬∃`） |
| `一` | `1 : ℕ` | 单位步、单界或单一整体（如 `步步` 单步、`为一体`） |
| `二` | `2 : ℕ` | 二元正锥 / 双通道 / 两态基底（如 `退斜乃单分正锥，对分二锥`、`二步逾一步`） |
| `两` | `2 : ℕ` | 成对耦合双方 / 对称对偶量（如 `两态`、`两界`、`两步`） |
| `三` | `3 : ℕ` | 三重退化期限（枯/锁/晦`三限`）与三向区分（`同盲三判`、`三分`） |
| `四` | `4 : ℕ` | 四重障碍 / 护栏基数（`四盲合一`、`四盾判真伪`） |
| `五 七 八 九 十` | `5, 7, 8, 9, 10 : ℕ` | 十进制闭环扩展数基（`finite_numerals_extended`） |
| `六` | `6 : ℕ` | 最小公倍周期耦合窗口（`C06`：`二三环，六窗同入`，即 `lcm(2, 3) = 6`） |
| `半` | `1/2` | 二分临界比例（`finite_numerals_extended`） |

### 8.5 依然未知 / 待识规律（`1` 字；当前有限语料未覆盖，严禁假定为「死字」）

`如`

- `如`：见于 `例如`（举证/反例见证）、`如同`（结构同态/相似/模拟，交连于 `8.6` `deixis_and_analogical`）与条件比况（`如…则…`）；永久保留于 `unmapped_yet` 契约，严禁删作「死字」。

### 8.6 v2.6.0 非西方 `(字, 位)` 结构正交扩展（`101` 字，7 子桶两两互斥）

- **`finite_numerals_extended`（`7` 字）**：`零 五 七 八 九 十 半`
- **`normative_modals_fw2`（`5` 字 · Stratum 3 FW2 隔离槽）**：`勿 应 宜 欲 敢`（Stratum-1 `def_expr` 机器锁死零出现）
- **`deixis_and_analogical`（`16` 字 · 流内指示、人称与局域拓扑；类比 `如` 交连 8.5）**：`此 彼 他 己 我 汝 旁 向 临 隔 跨 沿 归 离 近 远`
- **`inquiry_and_metalang`（`13` 字 · 主动探询与分层元语言隔离）**：`何 孰 谁 乌 岂 乎 也 谓 名 矣 焉 耳 曰`
- **`causal_and_choice_verbs`（`11` 字 · Pearl 因果阶梯与实然取何动作基）**：`因 依 使 许 阻 被 辄 行 用 遇 承`
- **`aspect_and_degree_operators`（`18` 字 · 时序体貌与认知势态）**：`始 今 曾 将 永 暂 遂 待 再 渐 顿 愈 须 固 堪 盖 殆 疑`
- **`formal_science_operators`（`31` 字 · 范畴/K3/部分整体/递归/集合差/对称/替换/分层）**：`映 属 含 等 是 抑 苟 倘 悖 设 任 某 俱 兼 体 递 迭 略 除 滤 反 顺 左 右 替 换 例 域 层 倍 级`

## 九、FW2 跨层双面字护栏（`fw2_dual_guard` · `17` 字 / 16 槽）

> **「当」三拆铁律**：`当[↔] → 即`（如当且仅当）· `当[now] → 今`（如当际）· `当[O] → 应`（入 `normative_modals_fw2`：`勿 应 宜 欲 敢`）。

| 槽位 | 字 | 现行v2.5基底 | Stratum-1 机制位型 | Stratum-3 FW2 规范位型 | 消歧隔离规则 |
| :---: | :---: | :---: | :--- | :--- | :--- |
| `FW2-01` | **当** | 是 | 双义分裂：逻辑等价「当且仅当」(↔) 应改用「即」；此刻时间锚「当际」(t=now) 应改用「今」 | 规范义务「当为 / 当防 / 当撤」(FW2 deontic O) 应改用隔离词「应」 | 按(字,位)三拆消解混淆团：当[↔]→即；当[now]→今；当[O]→应（入 normative_modals_fw2 隔离）。禁止在 Stratum-1 def_expr 裸用，已有定理中「当且仅当」与「当为」分别标注。 |
| `FW2-02` | **则** | 是 | 逻辑条件蕴涵 / 规则推出（若 P 则 Q，P → Q） | 规范准则 / 应当仿效（「准则 / 则之」含规范推荐） | Stratum-1 限作条件连词「若…则…」；规范义「准则/效法」须改用「律」或显式标注 FW2 评价参量 v。 |
| `FW2-03` | **为** | 是 | 结构系词或构造映射（「A 为 B」「以为」「成为」） | 规范目的「为了」或应然行动「当为 / 为之」 | Stratum-1 限用于无价值负荷的系词/构造位；目的与应然行为位须分离为 Stratum-3 `愿 / 应`。 |
| `FW2-04` | **宜** | 否 | 无 Stratum-1 力学角色（ParamIndep / EvaluativeIndependence 已证独立于动力学律） | 规范合宜（FW2 评价参量 v 所定「应当 / 合宜」，属 normative_modals_fw2） | 严格隔离于 `normative_modals_fw2`；机器检查零出现于 Stratum-1 `def_expr` 与原生核绑定。 |
| `FW2-05` | **应** | 否 | 仅作双边机制响应（如「相应 / 应对」），不表示义务 | 规范义务「应当」(FW2 deontic O，承接「当[O]」，属 normative_modals_fw2) | 严格隔离于 `normative_modals_fw2`；Stratum-1 `def_expr` 零出现，表机制响应时须避开裸「应」。 |
| `FW2-06` | **勿** | 否 | 无 Stratum-1 力学角色（纯逻辑否定用「不 / 非 / 无」） | 规范禁止「勿 / 不应当」(FW2 deontic F，属 normative_modals_fw2) | 严格隔离于 `normative_modals_fw2`；禁止在 Stratum-1 `def_expr` 中替代「不 / 非」使用。 |
| `FW2-07` | **故** | 是 | 逻辑因果推论连接词（「故」= 因此 / ⊢） | 有意/故意（agentive intent）或规范正当理由（「无故 / 故意」） | Stratum-1 限作推论连词「故」；涉及主体动机或规范问责时显式拆出主体意图位。 |
| `FW2-08` | **上** | 是 | 序阶位置与方向算子（「上界 / 上升 / 上层」，order_polarity） | 价值崇尚（「尚 / 上贤 / 上善」的规范推崇序） | Stratum-1 限作偏序上界与空间/层级方位；严禁将偏序「上」偷渡为伦理「更善/更优」。 |
| `FW2-09` | **而** | 是 | 纯合取/顺承/转折关系连接算子（logic_combinators） | 道义转折或规范责备（「然而不应如此」的隐含应然评判） | Stratum-1 仅作中性逻辑连接与顺序转承；不得在「而」后夹带未声明的规范前提。 |
| `FW2-10` | **以** | 是 | 工具/媒介/条件引导位型（「由之 / 以为 / 以 X 测 Y」，pure_grammar） | 规范目的（「用以 / 以期」所指价值目标） | Stratum-1 限作媒介格标记；凡指伦理目的须显式标记 Stratum-3 `愿 / 计[∅_dyn]`。 |
| `FW2-11` | **可** | 是 | 动力学或逻辑可能性模态（「可达 / 可以 / ◇」，logic_combinators） | 规范许可（「可以 / 允许」，deontic P = ¬O¬） | Stratum-1 限作可达/可能模态 ◇；严禁将「技术上可行」偷渡为「规范上允许」。 |
| `FW2-12` | **必** | 是 | 动力学或逻辑必然性模态（「必然 / □」，logic_combinators） | 规范绝对义务（「必须 / 必定应当」，deontic O） | Stratum-1 限作必然成立算子 □；严禁将「演化必然」偷渡为「规范必须」。 |
| `FW2-13` | **宁** | 否 | 外显实然选择对比（极罕用于 Stratum-1；探询反诘用「岂」） | 规范权衡取舍（「与其…宁…」的 Stratum-3 价值抉择） | 留在 CWM 与 S3 取舍位型；不得在无参量声明下用于 Stratum-1 机制优选。 |
| `FW2-14` | **微** | 否 | 小尺度/微小扰动（「微步 / 微偏 / 微扰」，derived 形式字） | 反事实条件谦辞（「微 X = 若无 X」）或规范隐微警示 | 在 `derived` 锁定为小尺度渐微；古籍「微=若无」按语境显式归约，不与小尺度义混用。 |
| `FW2-15a` | **诚** | 否 | 无 Stratum-1 原语（CWM MECH 映射外显与内态经实探仍同） | 儒家「诚意/真实无妄」伦理德目，及条件让步「诚然/果真」 | 不入 Stratum-1 基底；条件义归「若/苟」，德目归 CWM 与 S3。 |
| `FW2-15b` | **信** | 否 | 信息通道置信度 / 部分可观测信念（「信核 / 信度」，derived 形式字） | 人际/制度守信承诺（「信义 / 诚信」，CWM HOMOGRAPH_SPLIT DUAL） | 在 `derived` 与 `DaoliNativeSynthesis` 锁定为 PO-game 信念度；伦理「守信」显式双分并受 FW2 隔离。 |
| `FW2-16` | **常** | 否 | 动力学不变量 / 稳态常律（「常稳 / 静有常」，derived 形式字） | 伦理常道 / 纲常规范（「常德 / 恒道」S3 规范执守） | 在 `derived` 锁定为步序/时间不变性；禁止将规律之「常」直接推为应当遵循的「常道」。 |

## 十、三层边界律（Tier A 虚 · Tier B 动 · Tier C 域）与 `8+1` 领域劫持登记表

- **依赖铁律**：`Tier A (虚 / Zero-Dynamics Pure-Logic) -> Tier B0 (不可约动基) -> Tier B1 (通用过程衍生) -> Tier C (分域公理根) -> Composite Theorems`
- **Tier A（虚 · 非领域结构算子）**：涵盖 `lexical_substrate` 12 子桶及旧 30 根中 `10` 枚结构/过程根（`际 合 同 分 界 入 步 态 序 律`）。
- **Tier B（动 · 通用过程层）**：不可约 7 基 `b0_irreducible = 化反成坏体用立`；通用衍生/对偶 `b1_process_duals = 动静存亡变定往来进退升降聚散离隔越跨起止续断顺逆返环流显隐虚实行作取舍观遇承通闭开`；CWM 共享过程字（`化定进虚取舍观变断盈盛衰治乱`）在此交连引用而不撞入 `lexical_substrate`。
- **Tier C（域 · `20` 纯分域公理根）**：
  - `C1` 量度与耗散储耗（6）：`量 限 储 耗 补 失`
  - `C2` 信息概率与算子几何（4）：`率 距 熵 正`
  - `C3` 代理、接口、符号与代际（7）：`读 选 内 指 言 代 害`
  - `C4` 双防火墙与规范愿向锚（3）：`验 义 生`

### 10.1 `8+1` 领域劫持别名登记表（`domain_hijack_registry`）

| 原劫持单字 | 标准领域别名 | Tier B 通用过程义 | 窄领域定理实指（保留旧 ID 向后兼容） | 锚点 |
| :---: | :---: | :--- | :--- | :--- |
| **退** | **`退相`** | 通用退步 / 回撤 / 退出边界 | 量子退相干捏缩通道 (Dephasing / pinch) | `quantum-operator-layer/QuantumOperatorLayer/Dephasing.lean`: `pinch`, `pinch_state` |
| **聚** | **`鞅聚`** | 通用汇聚 / 聚集 (与 散 对偶) | 正鞅后验收敛 (PosteriorConcentration / ratio_supermartingale) | `probabilistic-learning/ProbabilisticLearning/PosteriorConcentration.lean`: `ratio_supermartingale`, `ratio_excursion_le` |
| **破** | **`扰破`** | 通用破局 / 打破边界 | 量子不相容测扰破缺 (incompatible_implies_instrument_disturbs) | `operational-space/OperationalSpace/Classicality.lean`: `incompatible_implies_instrument_disturbs` |
| **显** | **`共显`** | 通用显现 / 显明 (与 隐 对偶) | 量子联合 POVM 相容无扰 (JointPOVMCompatiblePair) | `universal-kernel/UniversalKernel/ClassicalitySeparations.lean`: `l3_pauli_not_joint_povm_compatible`, `JointPOVMCompatiblePair` |
| **隐** | **`界隐`** | 通用隐微 / 隐藏 (与 显 对偶) | 分选遗漏不入报告之外态 (cycle_two_reports_of_omission) | `becoming/Becoming/StandpointReports.lean`: `cycle_two_reports_of_omission` |
| **实** | **`有限实`** | 通用充实 / 实况 (与 虚 对偶) | 有限步实验测试 (Takes / fixes_of_takes) | `becoming/Becoming/Experiment.lean`: `Takes`, `fixes_of_takes` |
| **源** | **`外源`** | 通用本源 / 来处 | 多代流跨界外补源 (Course / Balances / givenOver) | `representation/Representation.lean`: `Course`, `Balances`, `givenOver` |
| **开** | **`补开`** | 通用开放 / 开启 (与 闭 对偶) | 外有补流且不出限之无尽闭破除 (cycle_reading_not_finite) | `becoming/Becoming/Horizon.lean`: `cycle_reading_not_finite` |
| **易** | **`对易`** | 通用变易 / 易换 (不可混作算子对易) | 算子对易子 [A, B] = 0 (comm / comm_eq_zero_iff) | `quantum-operator-layer/QuantumOperatorLayer/IncompatibleObservables.lean`: `comm`, `comm_eq_zero_iff`, `classical_vs_quantum_incompatibility_contrast` |

## 十一、古典汉语显式归约表（`classical_reductions` · `57` A 级共识 + `2` B 级待证伪假说）

### 11.1 A 级共识归约方程（前 24 必检方程 + 扩展全表共 `{metrics['reductions_a_count']}` 条）

| 源形 | 归约目标 | 类别 | 说明 |
| :---: | :---: | :--- | :--- |
| **叵** | `不可` | `phonetic_fusion` | 合音否定可能 (pǒ := bù kě) |
| **盍** | `何不` | `phonetic_fusion` | 合音反诘 (hé := hé bù) |
| **诸** | `之于` | `phonetic_fusion` | 句中「之于」/句末「之乎」；定语位作「众」 |
| **旃** | `之焉` | `phonetic_fusion` | 合音兼代 (zhān := zhī yān) |
| **靡** | `无` | `negation_existential` | 无/莫不 (如「靡不有初」) |
| **罔** | `无` | `negation_existential` | 先秦全称无有 |
| **蔑** | `无` | `negation_existential` | 先秦无有否定 |
| **匪** | `非` | `negation_copular` | 通假判断否定「非」 |
| **厥** | `其` | `deixis_pronoun` | 领属代词「其」 |
| **攸** | `所` | `nominalizer` | 名词化算子「所」 |
| **曷** | `何` | `interrogative` | 先秦疑问代词「何」 |
| **胡** | `何` | `interrogative` | 先秦疑问「何/何故」 |
| **奚** | `何` | `interrogative` | 先秦疑问「何」 |
| **於** | `于` | `graphic_variant` | 介引位异体归一 |
| **毋** | `勿` | `normative_prohibitive` | 禁戒模态归一于 FW2「勿」 |
| **兹** | `此` | `deixis_pronoun` | 近指代词「此」 |
| **斯** | `此` | `deixis_pronoun` | 近指「此」；连词位作「则」 |
| **伊** | `彼` | `deixis_pronoun` | 远指代词「彼/其」 |
| **予** | `我` | `deixis_pronoun` | 第一人称「我」 |
| **余** | `我` | `deixis_pronoun` | 第一人称「我」(人称代词位) |
| **朕** | `我` | `deixis_pronoun` | 先秦第一人称通用「我」 |
| **尔** | `汝` | `deixis_pronoun` | 第二人称「汝」(代词位) |
| **它** | `他` | `graphic_variant` | 第三人称/他者异体 |
| **恶** | `乌` | `interrogative` | 疑问读 wū 归于「乌/何」 |
| **没** | `无` | `negation_existential` | 存无否定异体 |
| **休** | `勿` | `normative_prohibitive` | 禁戒助词归一于 FW2「勿」 |
| **暨** | `与` | `conjunction` | 并列连词「与/及」 |
| **迨** | `及` | `temporal_reach` | 时间/步序可达「及/至」 |
| **迄** | `至` | `temporal_reach` | 终极到达「至」 |
| **惟** | `唯` | `restrictive_focus` | 限止聚焦词「唯」 |
| **维** | `唯` | `restrictive_focus` | 发语/限止虚词归「唯」 |
| **党** | `倘` | `counterfactual` | 古反事实假设 tǎng 归「倘」 |
| **佥** | `皆` | `quantifier` | 全称量词「皆」 |
| **啻** | `仅` | `restrictive_focus` | 限止副词「仅」 |
| **遽** | `顿` | `aspect_phase` | 相变突变「顿/即」 |
| **讫** | `终` | `aspect_phase` | 体貌完结「终/已」 |
| **逮** | `及` | `temporal_reach` | 可达「及/至」 |
| **邪** | `乎` | `modal_particle` | 句末疑问语力 yé 归「乎」 |
| **耶** | `乎` | `modal_particle` | 句末疑问语力归「乎」 |
| **渠** | `岂` | `interrogative` | 反诘语气虚词归「岂」 |
| **俩** | `两` | `numeral_fusion` | 二数合音「两」 |
| **而已** | `耳` | `compound_fusion` | 句末紧上界限止「耳」 |
| **是以** | `以是` | `compound_fusion` | 介宾倒装「以+是」 |
| **所以** | `所+以` | `compound_fusion` | 理由/工具名物化「所+以」 |
| **何以** | `何+以` | `compound_fusion` | 探询手段/原因「何+以」 |
| **于是** | `于+是` | `compound_fusion` | 时空/因果承接「于+是」 |
| **虽然** | `虽+然` | `compound_fusion` | 让步转折「虽+然」 |
| **然而** | `然+而` | `compound_fusion` | 承转算子「然+而」 |
| **否则** | `不+然+则` | `compound_fusion` | 反条件闭集归约「不+然+则」（清除闭集外「否」，锚定 StructuralBasis.MinimalGenerators.fouze_iff_not_then） |
| **不然** | `不+然` | `compound_fusion` | 反命题条件「不+然」 |
| **从而** | `从+而` | `compound_fusion` | 因果顺接「从+而」 |
| **因而** | `因+而` | `compound_fusion` | 成因连结「因+而」 |
| **岂非** | `岂+非` | `compound_fusion` | 双重反诘「岂+非」 |
| **苟非** | `苟+非` | `compound_fusion` | 最低反条件「苟+非」 |
| **除非** | `除+非` | `compound_fusion` | 集合排除条件「除+非」 |
| **而已矣** | `耳+矣` | `compound_fusion` | 限止兼已然「耳+矣」 |
| **焉耳** | `焉+耳` | `compound_fusion` | 局域限止「焉+耳」 |

### 11.2 B 级争议假说（含显式 `counterexample_watch` · `2` 条）

| 源形 | 假说展开 | 假说说明 | 反例守望（Counterexample Watch） |
| :---: | :---: | :--- | :--- |
| **弗** | `不之` | 传统音韵假说认为「弗」为「不+之」合音（仅用于无显性宾语及物动词前） | 《左传》《墨经》多见「弗+显性宾语」及「弗能+V」（如「弗之许」「弗能胜」），直接构成无例外合音说的实证反例；仅作统计倾向标记，禁止做无损自动改写。 |
| **勿** | `毋之` | 丁声树/吕叔湘假说认为先秦「勿」为「毋+之」合音 | 传世文献大量存在「勿+显性宾语」反例（如「己所不欲，勿施于人」「勿用」），故 A 级表仅单向归约「毋:=勿」，不将「勿」拆作「毋+之」。 |
