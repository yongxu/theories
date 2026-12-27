# 有限预算下的组合起源、可证伪反免疫边界与自由松弛的存续条件

> **文档定位（2026-12-27）**：理论综合与设计规格稿。本文把两条刚完成严格零公理（`#[]`）形式化的新支柱——[`FiniteBudgetGenesis.lean`](../../formal/Dao/Learning/Discrete/FiniteBudgetGenesis.lean)（合入 `main` 提交 `fede4dd362`，并在后续收口中移除未用前提）与 [`FalsifiabilityBoundary.lean`](../../formal/Dao/Core/Structure/FalsifiabilityBoundary.lean)（合入 `main` 提交 `f3898e970d`，Rank 0）——与仓库既有的组合起源、分流漏斗、定量本体边界、可证伪归档、以及「生生不息之界」架构拧成一条统一线索，并正面追问一个更深的问题：**在真实生命、学习与组织系统里，用来保住深度跳板的自由松弛槽 $C_{\text{slack}}$，究竟凭什么没被局部效率竞争吞掉？**
>
> **诚实边界与未闭合声明**：
> - **零外部实证宣称**：本文不含新的真实世界实验数据，也不把合成模型、纸笔推算或生物学类比冒充为已验证定理。
> - **`Q14` 正半边依然保持 `open`**：[`docs/LOOP.md`](../LOOP.md) `L11` 中的原 `Q14` 正半边（「在无预置菜单、无预写电路、无外部注入的开放世界里自发长出全新区分」）维持 **`undecided / stopped`**（合成运行已停，外部运行因供给墙暂停/冻结，见 [`Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md`](Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md)）。本文不关闭 `Q14`，也不改动 `docs/LOOP.md`。
> - **核验范围**：上述两个新 Lean 文件已接入 [`Dao/Learning.lean`](../../formal/Dao/Learning.lean) / [`Dao/Core.lean`](../../formal/Dao/Core.lean) 聚合桶并登记于 [`formal/INDEX.md`](../../formal/INDEX.md) 与 [`docs/design/README.md`](README.md)，通过单模块 `./lakew build`、逐声明 `#print axioms`（全部 `does not depend on any axioms`、0 `sorry`）及独立第二内核 `nanoda-v3` 校验（见 `empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json`）；按本机验证规则，全量 `lake build`、`lake test` 与整树 `Dao.Test.Axioms` 未在本机运行。
> - **沿用既有形式收窄（2026-12-27）**：下文引用既有模块时严格遵守 [`docs/LOOP-NOTES.md`](../LOOP-NOTES.md#l11) 记录的收窄：`CompoundingLockIn.stepCompounding` 为常速率线性加法且无条件忽略 `s.defectVisible`；`GenesisMechanismBridge`（已退役，由 [`WorldCoupledGenesisBridge.lean`](../../formal/Dao/Alignment/Bridges/WorldCoupledGenesisBridge.lean) 取代）中 `genesisObs` 丢弃 `w` 并用 `rfl` 消除；`GenesisChain.lean` 已退役（由 [`SpectralBlanketCheeger.equivariantHebbianFlowDecayExpanderFloor`](../../formal/Dao/Analysis/Dynamics/SpectralBlanketCheeger.lean) 无损泛化取代，原独立的 `GenesisChainGeneralizations.lean` 亦已于 2026-12-27 退役/删除，由 [`NonlinearSpectralDiscovery.lean`](../../formal/Dao/Learning/Neural/NonlinearSpectralDiscovery.lean) 取代），`SymmetrySplittingDynamics` 重表述为定量鞍点逃逸放大（预设 `t=0` 已有微差，`F5crit` `4/4`、`F5b` `DEFEATED`）。非过家家主链：[`OpenCompositionalGenesis`](../../formal/Dao/Learning/Discrete/OpenCompositionalGenesis.lean) → [`FiniteBudgetGenesis`](../../formal/Dao/Learning/Discrete/FiniteBudgetGenesis.lean) → [`FiniteCapacityDilution`](../../formal/Dao/Learning/Discrete/FiniteCapacityDilution.lean) → [`SlackPersistencePhase`](../../formal/Dao/Learning/Discrete/SlackPersistencePhase.lean)。

---

## 阅读地图：三根支柱与一个总问

> **总问**：当一个系统既没有全知菜单、也没有无限算力时，**新的有效区分在有限预算下会在哪里撞墙？为什么「靠反例分流」又不能退化成一套总能自圆其说的理论？最后，哪怕我们知道深度 $\ge 2$ 的新区分必须靠「当下看似无用」的中间跳板才能抵达，现实世界里的自由松弛槽 $C_{\text{slack}}$ 又凭什么留得下来？**

1. **支柱一（§1）**：有限预算下的非结合组合起源、两阶段冲突缓冲区分流与深度 $d$ 跳板分水岭。
2. **支柱二（§2）**：科学哲学、有限前缀可证伪性、反免疫划界（`insulatesIffDense`）与目标—传感器同漂移校准盲区。
3. **支柱三（§3）**：现实生命（多细胞/神经）、学习与组织系统里，自由松弛槽 $C_{\text{slack}}$ 凭什么不被局部效率竞争榨干（四类机制、代价账本、笨基线与失守边界）。
4. **强制收口（§4）**：「来源 → 转化 → 代价」总账、笨基线对偶检查表、`Q14` `open` 声明、推翻条件与停机线。

*全篇严守 `AGENTS.md` 规则 1：逐处区分 **【已证】**（附精确 Lean 声明名与前提）、**【合成/历史】**（`author-built` 或 `archive/v1-final` 归档来源）、**【推算/机制假说】**（显式标明未形式化或待外部证伪），绝不混写。*

---

## 1. 支柱一：有限预算下的非结合组合起源与深度 $d$ 跳板分水岭

在无限容量、无采样预算的理想模型里，只要相遇代数是**非结合的**，盲目的成对碰撞总能把新区分送进下一代支集，再由被动的乘法选择放大（[`OpenCompositionalGenesis.lean`](../../formal/Dao/Learning/Discrete/OpenCompositionalGenesis.lean) 的 `openCompositionOriginDichotomy` 与 `dumbBlindCollisionMatchesAnyProposer`）。一旦回到**有限预算**，事情立刻完全变样。

### 1.1 先立两道底层墙：无限容量下的打平与黑箱无免费午餐

- **【已证 · 结合律坍缩与外部锚定】** [`EncounterSediment.lean`](../../formal/Dao/Core/Structure/EncounterSediment.lean)
  - `behavioralAssocCollapsesStages`：只要满足行为结合律 `BehavioralAssoc`（即使字面不结合，如 3 态见证 `nonLiteralBehavioralAssocCollapseWitness`），任意高阶阶段 `StageSame n` 都会坍缩回阶段 `0`，开放语法组合打不开新区分。
  - `nonAssocInfiniteTowerWitness`：单种子非结合代数确实能长出无限严格细化塔；但该模块 docstring 已诚实注明——**它同时也是一个组合垃圾生成器**，并不自带“什么值得保留”的筛选标准。
  - `totalResetRecoveryIffExternalAnchor` 与 `externalParasiteIsomorphismWall`：全面重置会抹除一切内部区分（`totalResetEliminatesAllInternalDistinctions`），跨重置存续当且仅当存在外部锚点；而对称双外部环境下，任何自同构不变的无目标判据都分不开两个外部干扰（`scaleClosureRegressWall`）。
- **【已证 · 无限容量下笨基线打平】** [`OpenCompositionalGenesis.lean`](../../formal/Dao/Learning/Discrete/OpenCompositionalGenesis.lean)
  - `noOriginOutsideStageSupport`：任何保支集选择（`SupportPreserving`）都无法把阶段 `n` 支集外的新伴侣从 `0` 变正，因此停留在 `FiberSplit` 里。
  - `dumbBlindCollisionMatchesAnyProposer`：在**无容量上限、无采样预算的穷举成对碰撞**（`BlindCollisionDeposit`）前提下，完全盲目的碰撞算子与任意“主动提议器”在单对进入支集和最终放大上**完全等价**。该模块明确指出：真正能把两者区分开的，是有限预算下在 $O(|G_n|^2)$ 组合里的搜索稀释，而这超出了无归一化支集进入模型。
- **【推算 · 黑箱无免费午餐墙】**（非独立 Lean 定理，属组合计数推论）：当阶段 `n` 的活跃元素规模为 $|G_n|$、而唯一分离伴侣 `meet a* b*` 在已知观测与代价上不留任何先验梯度或结构线索时，有限预算 $B \ll |G_n|^2$ 下的任何无先验算法都无法可靠超越对候选对的盲抽；想在有限预算里跑赢盲搜，**必须引入额外结构信息**（例如冲突反馈、局域化假设、已有复用冲突或外部锚点），并为此支付相应的误导/盲区代价。

### 1.2 结合子反证定理：破坏结合律只是必要条件，不是充分条件

既然非结合性是逃离阶段 `0` 的前提，能否直接把“寻找不结合的三元组”当成万能的分离器？[`FiniteBudgetGenesis.lean`](../../formal/Dao/Learning/Discrete/FiniteBudgetGenesis.lean)（`fede4dd362`，已合入 `main`）给出了精准的双向界定：

| 声明名 | 性质 | 精确陈述与含义 |
|---|---|---|
| `associatorContrapositive` | 【已证 · `#[]`】 | 在 `[DecidableEq O]` 下，若 `StageSame meet obs G₀ n s₁ s₂`、`Gen meet G₀ n a`、`Gen meet G₀ n b`，且新组合 `meet a b` 的读出分开了 `(s₁, s₂)`（`partnerReadout meet obs (meet a b) s₁ ≠ partnerReadout meet obs (meet a b) s₂`），则**必有** `obs (meet (meet s₁ a) b) ≠ obs (meet s₁ (meet a b)) ∨ obs (meet (meet s₂ a) b) ≠ obs (meet s₂ (meet a b))`。 |
| `associatorNotSufficientWitness` | 【已证 · `#[]`】 | 最小 3 态反例载体 `AssocSharp3`（`assocSharpMeet`、`assocSharpObs`、`assocSharpSeed`）：`.s1` 与 `.s2` 在 `(.s1, .s1)` 上**同时**违反结合律，却在 `StageSame 0` 下仍不可区分，且 `assocSharpMeet .s1 .s1 = .hi` 对两者给出**完全相同的** `partnerReadout`。 |

**平白话含义**：新组合能拆开一对旧等价状态，必是因为至少一边破坏了结合律（左结合先算旧状态与 `a`，再遇 `b`，与先合成 `meet a b` 不等）；但反过来，**哪怕两边都剧烈不结合，也可能依然同进同出、丝毫没有分开两者**。把“寻找结合子非零”当作充分启发式，会在组合垃圾里空耗预算。

### 1.3 冲突子空间局域化与偏离冲突盲区

为了对抗 $|G_n|^2$ 的二次爆炸，最自然的工程压缩是“只在当前闹出冲突的子集 $S$ 内部做配对组合”。

- **【已证 · `#[]`】 `conflictSubspaceCompression`**：只要 `k < m`，就有 `k * k < m * m`（严格缩减配对搜索规模）。
- **【已证 · `#[]`】 `offConflictBlindspotZeroHit`**（5 态载体 `Loc5`、`locMeet`、`locObs`、`locSeed`、`countSeparatingPairs`、`pairProduct`）：冲突对 `S = [.s1, .s2]` 严格小于全集 `all = [.s1, .s2, .sep, .ext, .hit]`（`|S|² = 4 < 25 = |all|²`），但**唯一**能分离 `(.s1, .s2)` 的组合 `locMeet .ext .ext = .sep` 完全位于 `S` 之外（`.ext ∉ S`）。结果是：
  - 纯局域搜索 `S × S` 的命中数为 **`0`**；
  - 保留一条盲探通道的混合搜索 `(S × S) ++ [(.ext, .ext)]` 保住了正命中。

**诚实限度**：`offConflictBlindspotZeroHit` 是存在性与锐利性见证，说明“纯冲突子空间局域化”并非无损压缩；它**不**声称现实中分离组合落在冲突外侧的概率有多高。

### 1.4 冲突缓冲区两阶段分流：精确盈亏线、$2\times$ 天花板与假冲突泛滥墙

当预算只够先用廉价第一阶段（成本 `c1`、真阳性率 `tp/D`、假阳性率 `fp/D`）筛一轮，再把过筛对送进昂贵实测（成本 `c2`）时，精确盈亏边界完全可以不用浮点、也不用会截断的 `Nat` 减法写死。

#### (a) `FiniteBudgetGenesis.lean` 的纯 `Nat` 精确界（`fede4dd362`，收口后 `triageBeatsBlindIff` 仅保留 `r ≤ M`）

| 声明名 | 前提（均显式传入） | 精确结论（无浮点、代价差无截断减法） |
|---|---|---|
| `triageBeatsBlindIff` | `r ≤ M` | `c1 * M * D + (r * tp + (M - r) * fp) * c2 < M * tp * c2 ↔ c1 * M * D + (M - r) * fp * c2 < (M - r) * tp * c2`。即：**筛查总开销 + 假阳性实测费 < 在 `M - r` 个无用对上省下的真阳性等价实测费**。 |
| `singleBitBufferCeiling` | `r ≤ M`, `tp ≤ 2 * fp`（**显式外生前提**，Lean 不建模位宽 `L`） | `M * tp * c2 ≤ 2 * (c1 * M * D + (r * tp + (M - r) * fp) * c2)`；且当 `0 < c1 * M * D + r * tp * c2` 时**严格小于**。该定理以 `tp ≤ 2 * fp`（即 `f₁ ≥ r₁/2`，用以刻画平衡 1 对冲突缓冲区的假设情形）为**前提**而非从 `L = 1` 推得；在此前提下，两阶段分流相对于盲搜最多只有 **$2\times$ 的常数天花板**。 |
| `spuriousFloodWorseThanBlind` | `0 < M`, `0 < c1`, `0 < D`, `tp ≤ fp` | `M * tp * c2 < c1 * M * D + (r * tp + (M - r) * fp) * c2`：一旦假阳性率追上真阳性率且筛查有正成本，两阶段分流**严格劣于盲搜**。 |
| `triageBeatsBlindWitness` | `M=10, r=2, c1=1, c2=10, tp=8, fp=0, D=10` | 具体非空见证，验证高选择性筛查确实严格胜过盲搜。 |

#### (b) 为什么需要 $L = \Omega(\log_2 G)$ 冲突缓冲区？——【推算，非独立 Lean 定理】

假设满足 `tp ≤ 2 * fp` 时，`singleBitBufferCeiling` 表明两阶段分流最多只有 $2\times$ 常数增益（注：该不等式是显式假设，用来表征“单个 1 对平衡缓冲区”的受限情形；Lean 本身并未从 `L = 1` 推导出 `tp ≤ 2 * fp`）。如果候选空间存在 $G$ 组彼此独立、都会伪装成表面碰撞的假阳性家族，想把假阳性压到真阳性远高于假阳性的区间（使 `triageBeatsBlindIff` 右端为正且不受 `singleBitBufferCeiling` 的 $2\times$ 封顶），需要把**多条独立的冲突见证**攒进缓冲区联合筛选：

- **标度推算（显式假设独立性）**：若每新增 1 条独立二值冲突检验至多将假阳性率折半（而真阳性保留率不大幅塌缩），要把 $O(G)$ 倍的假冲突压至 $O(1)$，缓冲区长度至少需要 $L = \Omega(\log_2 G)$。
- **两条现实脆点**：① 一旦各条记录彼此冗余或同源漂移（不独立），实际有效缓冲长度远小于字面长度；② 缓冲区一味记下“已见冲突”却不查缺失组合，仍可能被联合反例击穿（见 [`wen/examples/induction/keep_open.py`](../../wen/examples/induction/keep_open.py) 的 `challenge` 函数：它专找**每列都见过、组合起来却在残缺清单里空缺**的元组，并由 `contradicted` 在实测上验真伪；同一脚本的 `earliest` / `deadlines` / `together` / `solve` 及 [`KEEPING-INQUIRY-OPEN.zh.md`](../notes/KEEPING-INQUIRY-OPEN.zh.md#time) 则揭示，不知道何时停或后来才揭题时，多给预算未必单调改善，跨任意表还存在统一的 $4c_i$ 倍增下界）。

#### (c) 与现役 `TriageFunnel.lean` 与 `QuantitativeOntologyBoundary.lean` 的衔接

| 现役模块 | 关键定理（均为既有模块） | 与本节的咬合点 |
|---|---|---|
| [`TriageFunnel.lean`](../../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery/TriageFunnel.lean)（`#[]`） | `triageBeatsSpotCheckCounts`、`triageStrictSeparationWitness`（`N=1500`）、`adaptiveDosSaturatesTriage`、`correlatedAuditorBlindsTriage`、`correlatedTriageBeatsSpotCheckCountsIff`、`correlatedTpHelpsVsFpEchoKillsWitness`、`heterogeneousMultiAuditorBoundary`、`triagePolicyValueUnderdetermined` | 将两阶段筛查推进到**弱吹哨人队列 + 有限容量二阶段审计员**，与等审计/等总预算随机抽查对照：`M=900` Sybil 假报警洪泛把 `TP` 从 `120` 稀释到 `60`（严格低于随机抽查 `72` 与 `84`）；二阶段橡皮图章或共享盲区直接制造 `PrefixSplit`；同质复制审计员无增益（异质补盲才破盲区）；而 `独 ⊭` 定理 `triagePolicyValueUnderdetermined` 表明动力学不蕴涵选 `unverified`、`triage` 还是 `witness`。 |
| [`QuantitativeOntologyBoundary.lean`](../../formal/Dao/Analysis/Probability/QuantitativeOntologyBoundary.lean)（Mathlib） | `quantitativeInternalBlindnessBound`、`externalPortTvGainNecessary`、`boundedMutationFiniteHorizonBound`、`positiveMutationOvertakeThreshold`、`qOldCollapsedNStepAdvantageZero`、`menuFreeRawAnomalyDetectable`、`bottomRightAnomalyVsConceptDichotomy`、`triageBeatsEqualBudgetSpotCheck`、`triageRocChordDominanceIff`、`triageFloodDilutionBound`、`correlatedTriageBeatsSpotCheckIff`、`heterogeneousAuditorMixtureBound` | 将离散界连续化为总变差 `tvDist` 界：内部 `tvDist ≤ ε` 时一切随机化内部警报优势 `≤ ε`；旧读出 `qOld` 塌缩时任何 `qOld` 因子化检测器优势恒为 `0`，但**无需概念菜单**的原始流经验 TV 残差警报可检测分布偏移（Chebyshev 误差界 `|X| / (4 N τ²)`）——然而检测到异常仍**既不**唯一确定新概念（`conceptUnderdeterminedBySeenStream`），**也不**推出应选哪种边界（`anomalyDetectionDoesNotEntailBoundaryChoice`）。 |

### 1.5 深度 $\ge 2$ 跳板灭绝墙与四条逻辑出路

即使解决了单步筛选，组合起源还有一个更冷酷的陷阱：**深度 1 上完全中性（甚至毫无区分力）的中间体 `u₁`，可能是深度 2 破局伴侣 `u₂ = meet u₁ c` 唯一的必经跳板。**

#### (a) 最小见证与灭绝墙（【已证 · `#[]`】，[`FiniteBudgetGenesis.lean`](../../formal/Dao/Learning/Discrete/FiniteBudgetGenesis.lean)）

- **7 态非结合代数 `Step7`**（`.c, .u1, .u2, .s1, .s2, .aux, .hit`，`stepMeet`、`stepObs`、`stepSeed`、`StageTwoExactCompose`）：
  - `depthTwoSteppingStoneWitness`：目标对 `(.s1, .s2)` 在 `StageSame 0` **和** `StageSame 1` 上都不可区分；唯有合成到深度 2 的 `.u2 = stepMeet .u1 .c`（其中 `.u1 ∈ Gen 1`、`.c ∈ Gen 0`）才能分开 `(.s1, .s2)`；同时 `.u1` 恰好能分开一个更浅的辅助冲突 `(.aux, .s1)`，且 `.s1` 在 `(.u1, .c)` 上破坏结合律。
- **灭绝墙 `strictFilterEvictsDepthTwoSteppingStone`**：只要阶段 1 过滤器清零所有在目标对 `(.s1, .s2)` 上没有即时分离能力的非种子伴侣（`hFiltDrop`，无需额外假定过滤器自身保支集），并需 `[∀ u, Decidable (G₀ u)]`，那么 `u₁` 必被淘汰；在任意精确阶段 2 合成 `StageTwoExactCompose` 下，系统永远产不出 `Gen 1` 之外的新伴侣，后续一切保支集运行都被锁死在 `FiberSplit`（无解码器）里。
- **具体打包见证 `step7WallAndExitsWitness`**：在 `Step7` 上同时实例化了灭绝墙、跨冲突借壳出路与中性松弛出路。
- **规范边界 `finiteBudgetGenesisNormativeBoundary` 与 `step7PolicyNormativeBoundaryWitness`**：定义 `BudgetPolicy`（`hardFloor : U → Prop` 与 `slackCap : Nat`），复用 `Dao.Core.Kernel.Boundaries.ParamIndep` 与 `paramIndepRefutesClosedCert`，证明只要动力学律本身不依赖于 `BudgetPolicy`，它就既容许正松弛也容许零松弛策略，**绝推不出**应当采纳哪一道硬底线或多少松弛槽（`独 ⊭`）。*注：`step7PolicyNormativeBoundaryWitness` 通过 `paramIndepOfDynamics` 令 `dynLaw := fun _ _ => StageSame stepMeet stepObs stepSeed 1 .s1 .s2`（在构造上忽略 `BudgetPolicy`），是一个最小 `ParamIndep` 见证——它不声称更丰富的带容量约束动力学律绝不能依赖策略参数。*

#### (b) 逻辑上四条出路（**诚实区分：前两条有 Lean 证明，后两条为跨模块/推算分析；四类划分是策略归类，非某个 Lean 定理里的封闭“四选一完备性”证明**）

| 出路 | 核心做法 | 锚定 / 证据等级 | 主要代价 | 失效边界 |
|---|---|---|---|---|
| **① 跨冲突借壳留存（Exaptation）** | 保留能解决**任何**活跃浅层冲突的阶段 1 伴侣，让 `u₁` 靠解决辅助冲突 `(.aux, .s1)` 活到阶段 2。 | **【已证 · `#[]`】** `exaptationCrossConflictSavesSteppingStone`、`step7WallAndExitsWitness` | 须同时维护多组活跃冲突与相应筛选开销；目标与辅助冲突间存在隐性耦合。 | 若不存在浅层辅助冲突，或辅助冲突的解与深层跳板完全正交，则仍被淘汰。 |
| **② 硬底线下的非最大化松弛槽（Slack）** | 在满足显式 `hardFloor` 的界内保留中性变体（哪怕当下分离度和即时收益都为零），对应「界内无约束」。 | **【已证 · `#[]`】** `nonMaximizingSlackPreservesSteppingStone`、`step7PolicyNormativeBoundaryWitness` | 持续占用 $C_{\text{slack}}$ 容量，稳态下拖累瞬时最优产出；谁定 `hardFloor` 属 `独 ⊭`。 | 若容量竞争压倒保护规则（或 `hardFloor` 被滚动改写），中性跳板照样被清零（§3 详论）。 |
| **③ 多步前瞻 / 打包深层搜索（Lookahead）** | 跳过阶段 1 的即时淘汰，直接把预算投到联合评估深度 $\ge d$ 的组合。 | **【推算】**（未在 `FiniteBudgetGenesis.lean` 中单独成定理） | 搜索空间随深度爆炸（受 `conflictSubspaceCompression` 与有限预算制约），迅速回到黑箱盲搜。 | 真实问题所需深度 $d$ 未知，或 $B$ 远小于深度 $d$ 组合基数时彻底瘫痪。 |
| **④ 外部锚定 / 异议与种子接入（External Port）** | 由外部已成型结构或独立承受者端口直接注入 `u₁`、等价区分或外部参照，绕开内部深度 1 灭绝。 | **【跨模块已证】** `EncounterSediment.totalResetRecoveryIffExternalAnchor`、`OpenOntologyBoundary.externalDissentPortNecessaryForDecoupled`、`QuantitativeOntologyBoundary.externalPortTvGainNecessary` | 丧失“纯封闭系统自发起源”的归因；依赖外部端口真实存在、独立且不被内部优化擦除。 | 外部供给稀缺（`T1-09` `0/10`）、或外部参考与内部系统同源漂移/被俘获（§2.5）。 |

---

## 2. 支柱二：科学哲学、可证伪性与反免疫接入

如果第一根支柱说明了“为什么有限预算需要冲突缓冲区和松弛”，第二根支柱追问的则是**认识论的另一面**：**什么时候这套「靠冲突记录工作」的机制真的受现实反驳，什么时候它其实只是穿了一身形式外衣、却永远不会被推翻的免疫机器？**

### 2.1 历史溯源与现役重构

- **【归档溯源 · `archive/v1-final`】** 本支柱继承自只读标签 `archive/v1-final` 中的 `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Verification.lean`（如 `VerifiableBy`、`RemainderBy`、`splitBy`、`insulates_iff_dense`、`Sequences.recurs_dense`、`Sequences.recurs_not_verifiable`）与综合页 `theories/becoming/topics/SCIENTIFIC-INQUIRY-FOUNDATION.zh.md`（表列 `T1.4`/`T1.6` 将有限前缀不自证与抗同向偏移校准对接到 Popper/Lakatos/Longino 科学哲学与 JCGM/GUM 计量学校准传统，历史试验 `@demarcation` 与 `@timed-lab` 亦记于该归档页——**注：现役重构不导入 `history/`，也不把归档合成实验当作现役闭环证据**）。
- **【现役重构 · `#[]`】** [`FalsifiabilityBoundary.lean`](../../formal/Dao/Core/Structure/FalsifiabilityBoundary.lean)（提交 `f3898e970d`，Rank 0，仅依赖 `Dao.Core.Kernel.FiniteLog`，共 **47** 条公开定理与 **24** 个公开类型/定义/结构，全部零公理、零 `sorry`）。

### 2.2 开闭集分解与「壳—余（安全—活性）」分解

在无限流 `Nat → O`、有限前缀一致 `AgreeTo T x y`（含 `agreeToRefl`、`agreeToSymm`、`agreeToTrans`、`agreeToMono`）和容许类 `D : (Nat → O) → Prop` 上：

- **拓扑对偶**：定义 `Verifiable`（有限前缀可证实，即 Scott 开集）、`Refutable`（有限前缀可证伪，即 Scott 闭集）、`Adheres`（闭包/附着点，即每个有限前缀都有 `D ∧ K` 延续，含 `adheresOf`、`adheresMono`、`adheresClosed`、`adheresIdempotent`）与 `Interior`（内部，含 `interiorHolds`、`interiorVerifiable`、`interiorLargest`、`adheresNotInteriorCompl`、`interiorNotAdheresCompl`）。
  - `refutableIffComplVerifiable`：可反驳 $\iff$ 补集可证实（零公理）。
  - `refutableAdheresNotNot`、`refutableOfClosedStable`、`refutableAdheresIffOfStable`：对双重否定稳定的可反驳性质，在 `D` 上“附着 $\iff$ 成立”；反向见证为 `notRefutableOfAdheres` 与 `notVerifiableOfAdheres`。
- **壳—余分解**（对应形式验证里的 Alpern–Schneider 安全—活性分解）：定义 `Remainder D K x := Adheres D K x → K x`。
  - `splitHullRemainder`：对任意 `x ∈ D`，`K x ↔ Adheres D K x ∧ Remainder D K x`。
  - `remainderLargest`：在任意把 `K` 拆成“闭安全部分 `C` ∧ 另一部分 `L`”的分解里，`L` 必落入 `Remainder`——它是**最大的**不可反驳余部。
  - `remainderIffOfAdheres`、`remainderNotRefuted`、`remainderMeetsNotNot`、`remainderMeetsOfDecided`：**没有任何有限前缀能反驳余部**。
  - `refutesIffRefutesHull` 与 `sameHullSameRefutations`：一个有限前缀能反驳 `K` 当且仅当它能反驳闭包 `Adheres D K`；**闭包相同的两个理论，被完全相同的有限前缀反驳**。

### 2.3 构造性逆数学标定（严守“一般偏序 vs. 流”的区别）

在零公理构造性逻辑里，哪些看似理所当然的“对称律”其实偷藏了经典公理？[`FalsifiabilityBoundary.lean`](../../formal/Dao/Core/Structure/FalsifiabilityBoundary.lean) 做出了非常诚实的标定，**尤其不能混淆后两条**：

| 定理名 | 适用域 | 精确等价 / 蕴涵 | 认识论提醒 |
|---|---|---|---|
| `orNotAdheresDenseIffEM` | 所有流类型 `O` 与 `D, K` | `Dense D (OrNotAdheres D K)` 普遍成立 $\iff$ **`∀ P : Prop, P ∨ ¬ P`（排中律 EM）** | 把析取式余部 `K ∨ ¬ Adheres D K`（`splitOrNotAdheres`）强行要求成处处有限可达，等于暗用排中律。 |
| `verifiableComplRefutableIffDNE` | **一般观察偏序与理想**（`ObsOrder`, `Ideal`, `principal`, `Meets`, `VerifiableOn`, `RefutableOn`, `boolChain`, `chainCut`） | “凡可证类其补皆可反驳”普遍成立 $\iff$ **`∀ P : Prop, ¬¬ P → P`（双重否定消除 DNE）** | 对接 `archive/v1-final` `Becoming.Ideals.verifiable_compl_refutable_iff`；借助二元链理想 `chainCut P` 直接见证。 |
| `streamVerifiableComplRefutableImpliesMarkov` | **`Nat → Bool` 流（诚实弱化）** | `Verifiable D K → Refutable D (fun x => ¬ K x)` 普遍成立 $\implies$ **马尔可夫原理**（`∀ x : Nat → Bool, ¬¬ (∃ n, x n = true) → ∃ n, x n = true`） | **切勿误述为在流上等价于完整 DNE！** 如该模块 docstring 注明：存在双世界 Kripke 模型满足流上该原理却反驳 DNE，因此仅标定至马尔可夫原理（对应 `archive/v1-final` `Becoming.verifiable_compl_refutable_markov`）。 |

### 2.4 `insulatesIffDense` 与 `recurrence` 反粗暴波普尔见证

波普尔式口号常说“不可证伪就是伪科学”，但粗暴套用会把真正的数学/物理命题一起误杀。[`FalsifiabilityBoundary.lean`](../../formal/Dao/Core/Structure/FalsifiabilityBoundary.lean) 把“系统性反证免疫”精确刻画成拓扑性质：

- **反免疫划界定理 `insulatesIffDense`**：定义 `Dense D K := ∀ x, D x → Adheres D K x`，以及只依赖已见有限前缀的裁决实践 `Practice`, `ByPrefix`, `Insulates`。定理证明：
  > **存在一个只看有限前缀、却总能把裁决护在 `D ∧ K` 之内的免疫实践 $\iff$ `K` 在 `D` 中稠密（`Dense D K`）。**
- **免疫化让理论变空洞**：`denseNoPrefixRefutes`（`NoPrefixRefutes`）与 `insulatedRefutableExcludesNothing` / `insulatesRefutableExcludesNothing`——如果一个理论本来**可反驳**（`Refutable D K`），却又被改造成在 `D` 中**稠密**，那么它对 `D` 中任何轨迹**什么也排除不了**（`∀ x, D x → ¬¬ K x`）。
- **反粗暴波普尔诚实见证 `recurrenceDenseNeitherVerifiableNorRefutable`**：在 `Nat → Bool` 上定义 `Recurs x := ∀ n, ∃ k, n ≤ k ∧ x k = true`（“今后总还会再出现 `true`”），用拼贴引理 `splice` / `spliceAgreeTo` / `spliceAfter` 证明：
  - `recurrenceDense`（处处稠密），
  - `recurrenceNotVerifiable`（永不可有限证实），
  - `recurrenceNotRefutable`（永不可有限证伪）。
  **结论**：稠密性（甚至“存在免疫实践”）**单独不足以**把一个陈述判为伪科学——回归/活性类陈述天然稠密。真正构成伪科学/恶意免疫的，是把原本声称可反驳的预测在遇到冲突后通过改写 `D` 或 `K` **事后稠密化**，或者拒绝公开能区分 `K` 与 `¬ K` 的冲突见证。

### 2.5 冲突缓冲区怎样打破反证免疫，又怎样因事后稠密化而自我免疫

这一步直接把支柱一（冲突缓冲区）与支柱二（可证伪反免疫）焊死在一起：

1. **打破免疫（`conflictWitnessRefutesDensity`、`conflictWitnessRefutesInsulates`）**：定义 `ConflictWitness D K T p`——一个在 `D` 中真实可达、却没有任何 `K`-延续的有限前缀 `p`。哪怕冲突缓冲区只捕获**一条**这样的真实 `ConflictWitness`，就能当场击穿 `Dense D K`，从而同时推翻一切基于有限前缀的免疫实践 `Insulates D V K`。这正是 `keep_open.py` 的 `challenge`（找出预测空白元组）→ `contradicted`（拿实测撞破旧清单）的数学原型。
2. **自我免疫的陷阱（`denseImpliesPrefixSplitOfBad`、`denseRevisionSilencesSoundAlarm`）**：反过来，如果系统的“修订规则”每当冲突缓冲区亮灯时，不是老实收缩/修正 `K` 或记录败绩，而是**事后放宽 `K` 或把冲突情形塞出/重编进 `D` 使 `K` 在 `D` 上重新稠密**，那么只要 `D` 中仍潜伏着哪怕一条坏轨迹 `¬ K`，该修订就亲手制造了每一时限上的 `FiniteLog.PrefixSplit`，迫使**每一个**不误报的 `FiniteLog.SoundAlarm` 在全体 `D` 中轨迹上恒输出 `false`（彻底失声），并被 `FiniteLog.splitPassesBad` 静默放行危险！

> **一言以蔽之**：冲突缓冲区本身**不自动免疫“事后稠密化”**——把每次异常都“吸收进解释”并宣称“仍在界内”的系统，恰恰是在用稠密性捂死自己的警报器。

### 2.6 目标—传感器同漂移（co-shift）校准盲区：接通 `FiniteLog` 与 `KEEPING-INQUIRY-OPEN`

即便拒绝了事后稠密化，还有一个更隐蔽的盲区：**传感器跟着目标一起漂移**。

- **【已证 · `#[]`】 `coShiftCalibrationBlindness`**（与具体非空见证 `coShiftConcreteWitness`）：设状态流为 `(目标, 内部传感器) : Nat → TVal × SVal`。若安全轨 `w₁` 与危险轨 `w₂` 均在 `D` 中、`Safe w₁` 而 `¬ Safe w₂`，却在所有时刻满足 `(w₁ t).2 = (w₂ t).2`，则在**每个**时限 `T` 上：
  1. 内部传感器投影必然形成 `FiniteLog.PrefixSplit`；
  2. 任何只读内部传感器流且不误报的 `FiniteLog.SoundAlarm` 在 `w₂` 上必返回 `false`（并经 `splitPassesBad` 漏放危险）；
  3. 不存在任何 `ExactPrefixCert`。
  这正是计量学与 `archive/v1-final` `SCIENTIFIC-INQUIRY-FOUNDATION.zh.md` 强调的：**“纠偏不等于校准”（Correction is not calibration）**。
- **【已证 · `#[]`】 `externalRefBreaksCoShift`**：复用 `FiniteLog.agreeOfStreamPrefix`，唯有引入在某时刻 `t₀ ≤ T` 上真正区分 `w₁` 与 `w₂` 的独立参考通道 `ref`（`ref w₁ t₀ ≠ ref w₂ t₀`），合并流 `(obs, ref)` 才可能打破前缀相等。
- **接通 [`KEEPING-INQUIRY-OPEN.zh.md`](../notes/KEEPING-INQUIRY-OPEN.zh.md)**：
  - 正如该文 §1 所见，六种执行次序产出完全相同的清单，甚至末包字节重合，**“现有解释足以作答”与“现有解释还经得起怎样的追问”是两件事**。
  - 正如该文 §2（`InquiryOpportunity` 的 `keepsIffIdentifies`）所证，**唯有保住了全部可查机会的决策树，才能把未定终点诚实读成“起初就无从查”**。把同漂移后的静默当成“本来就没有异常”，恰恰是在没有独立参考通道 `ref` 时滥用了这种结论。
  - 同时必须回扣现实限制：谁来保证那条 `ref` 没有自己漂移、没有在有限预算里被挤掉？在 `T1-09`（`0/10`）、`L5`（`v6` 停止）与 `L10`（`MIR-EXT-1` `DEFEATED`）的真实教训下，独立参考通道本身是稀缺的外部制度/物理资源，绝非免费公理。

---

## 3. 支柱三：自由松弛槽 $C_{\text{slack}}$ 在真实系统里究竟凭什么留得下来？

支柱一告诉我们：在深度 $\ge 2$ 的组合起源里，如果阶段 1 只保留“眼下就能分开目标冲突或带来即时收益”的变体，深度 1 跳板 `u₁` 必然灭绝（`strictFilterEvictsDepthTwoSteppingStone`）；想保住它，就得要么借壳于别处冲突，要么留出遵循硬底线的自由松弛槽 $C_{\text{slack}}$。

**但这立刻逼出了一个更尖锐、也更难的问题**：在真实生命（多细胞/神经）、学习与人类/AI 组织系统里，**一个眼下看不出直接回报的松弛槽 $C_{\text{slack}}$，究竟凭什么没被局部效率竞争吞掉？**

> **纪律声明**：本节严格把**【已证玩具边界】**、**【合成实验】**、**【现实机制假说】**与**【竞争解释（笨基线）】**分开写。以下四类机制解释的是“现实中松弛**在什么条件与代价下**得以存续”，**不是**宣称“自然界总会自动保护松弛”，更**不**借用离散模型替真实生物学或神经科学背书（谨记红牌 `lean-pre-deadend-affect-cognition-mind-toys`）。

### 3.1 为什么纯局部效率最大化必然榨干 $C_{\text{slack}}$

把仓库里的三条证据线并排放，结论非常刺眼：

1. **【合成试验 · `author-built`】 `CS1` 扩容去泛化悬崖（`0.977 → 0.009`）**：在 [`compression-spillover-trial/REPORT.md`](../../history/pieces/learning-and-ml/empirical/compression-spillover-trial/REPORT.md) 中，当表示容量受限且因果不可读（`B = 2 < K_req = 4, causal_legible = False`）时，`DefendedSymmetric` 被迫把无回报伙伴 `benignOneWay` 与潜在互利者混并，偶然保住前者 `0.977` 的存活率；一旦**只**扩容到 `B = 4` 并令因果可读（`causal_legible = True`），更精准的 `ExactFeeder` 迅速驱逐它，把 `benignOneWay` 存活率砸到 **`0.009`**（从 `5%` 入侵种子出发亦跌至 `0.008`）。*注：这是 `author-built` 合成试验，不是真实外部世界测量；且其 `P4A` 稀缺墙预注册份额门槛曾 `FAIL`（`0.985` vs `≤ 0.15`），表明生态崩溃区未必总能及时切回自保策略。*
2. **【已证 · 附 2026-12-27 收窄】 `CompoundingLockIn.lean`**：[`CompoundingLockIn.lean`](../../formal/Dao/Alignment/Theory/CompoundingLockIn.lean) 给出了局部再投入循环的锁入条件（`compoundingClosedForm`、`compoundingLockInIff`）、聚合监控对承受者流失的盲区（`aggregateMonitorBlindToBearerLoss`）、承受者改法截止期（`bearerRevisionDeadline`）及 `surplusDoesNotEntailDistribution`（盈余推不出分配）。*如实注明收窄：`stepCompounding` 为常速率线性加法且无条件忽略 `s.defectVisible`，不超称为“加速倍增”。*
3. **【已证 · `#[]`】 信息—储备归零与跳板灭绝**：
   - 在 [`FiniteBudgetGenesis.lean`](../../formal/Dao/Learning/Discrete/FiniteBudgetGenesis.lean) 里，`strictFilterEvictsDepthTwoSteppingStone` 证明一切只留即时分离者的过滤器必清零深度 1 中性跳板 `u₁`。
   - 在 [`VortexAndRepair.lean`](../../formal/Dao/Alignment/Theory/VortexAndRepair.lean)（`uniformStoppingIff`）、[`CompatBoundary.lean`](../../formal/Dao/Alignment/Theory/CompatBoundary.lean)（`landedCatchFineSlackCollapse`）以及 [`CORE-ARCHITECTURE.zh.md`](shengsheng-boundary/CORE-ARCHITECTURE.zh.md#L160-L178) 里，遵守守恒律 $k + s = B - 3$ 的两湖模型给出 $k^*_{\mathrm{fine}} - k^*_{\mathrm{coarse}} = s^*_{\mathrm{coarse}} - s^*_{\mathrm{fine}}$：只要在代理产出上强制最大化，**更好的辨认力新打开的每一寸余地，都会在当步被兑换成收益，令储备 $s$ 直接归零**（大湖 `3 → 0`）。

**合起来的结论**：在**稳态、全局互通、高分辨率可解绑、且按单一标量局部最大化**的系统里，自由松弛槽 $C_{\text{slack}}$ 的期望存续时间趋于零——它不是“还没学会保护”，而是局部效率优化的**直接代数后果**。

### 3.2 现实中保留 $C_{\text{slack}}$ 的四类真实机制（含代价、失效边界、笨基线与可证伪条件）

#### 机制 ①：物理 / 能量不可通约性与膜隔室局域化

- **机制假说**：真实生命并非一个把所有自由度汇进单一标量账本的全局优化池。细胞膜、组织隔室、突触局域微域、以及热力学上无法无损互换的不同能源/物质库存，让“在隔室 A 里腾出一点冗余能量”**不能**立刻无成本地搬运到隔室 B 里兑现成增殖优势。局部竞争触及不到的地方，中性中间体与未最优变体得以暂存。
- **仓库形式锚点**：
  - [`SelfKeeping.lean`](../../formal/Dao/Core/SelfKeeping/SelfKeeping.lean)（`outlineNotRestored` / `wornNotRestored` vs. `fireForgetsItsStart`）：仅靠互相帮忙守不住大小轮廓，局部耗尽与边界消耗才可能守住尺度。
  - [`Upkeep.lean`](../../formal/Dao/Core/SelfKeeping/Upkeep.lean)（`drawsIn` / `drawsFromOutside` / `closedStops` / `goneForGood`）：样样有损耗的系统关起门来必停，且必须连周围与不可替代库存一起算。
- **精确代价**：维护膜、隔室边界与局部耗散需要持续投入能量与原料（`closedStops`）；隔室间协同变慢、局部闲置浪费不可避免。
- **失效边界**：一旦全局运输/通信成本骤降、套利者打通隔室（结构上类似 `CS1` 把孤立生态位 `p_mix=0.05` 拉升至高混合 `p_mix=0.85`），物理庇护立即瓦解。
- **竞争解释（笨基线）**：无任何“战略远见”的扩散阻力与有限混合速率。
- **可证伪条件**：在可控隔室实验里，如果**只**提高跨隔室全局资源池互通度（不改单体代谢与冲击频率），中性/低瞬时收益变体的留存率不下降反而上升，则该机制被削弱。

#### 机制 ②：非平稳环境冲击与时间相位错配

- **机制假说**：当环境在彼此冲突的模式间周期或突发性切换，而切换周期短于“单一最优者把所有异质/松弛变体淘汰干净”所需的时间时，松弛与多样性会在每一次冲击后被动存活并重新占据支集。
- **仓库形式锚点与诚实败绩**：
  - **【已证 · `#[]`】** [`MultiAgentCoSelection.lean`](../../formal/Dao/Alignment/Theory/MultiAgentCoSelection.lean) Part III：`stationaryUniformityStrictlyDominates` 证明**稳态下「同」（peak-aligned uniform）在每步产出和累计储备上都严格压倒「和」（hedged diverse）**；唯有进入 `ShiftingEnv` 且满足 `2 * offPeakYield < upkeepCost ≤ peakYield + offPeakYield`，`nonStationaryHarmonySurvivesWhileUniformityCollapses` 才翻转胜负，使「和」存活而「同」永久跌破 `survivalFloor`。
  - **【合成 · 诚实败绩】** `PC1`（[`paid-concepts`](../../empirical/synthetic/paid-concepts/README.zh.md)）换向后五法全 **`0/24`**；`PC2`（[`shared-relearning`](../../empirical/synthetic/shared-relearning/README.zh.md)）四项原预测全败（32 对新起点里触发出借的 27 位本可独活却全部提前停下）。两者提醒我们：**“冲击会保护多样性”绝不自动保证来得及学新、也不保证互助不会一起拖垮帮助者！**
- **精确代价**：在整个稳态窗口期内，携带松弛的谱系持续承受严格的产出劣势（`stationaryUniformityStrictlyDominates`），更容易在长稳态期被淘汰。
- **失效边界**：当环境长期稳态，或冲击间隔远大于竞争排除时间（`T_shock ≫ T_evict`）时，松弛槽会在下一次冲击到来之前就已经被挤压归零。
- **竞争解释（笨基线）**：标准演化中的被动 bet-hedging 与周期性选择（不需要任何预测未来的学习能力）。
- **可证伪条件**：在双模式交替环境里逐步拉长稳态段 `T_shock`；若在 `T_shock ≫ T_evict` 下没有机制 ①/③/④ 介入却仍持续保留松弛，则“时间错配”不是主因。

#### 机制 ③：多任务副产品复用 / 基因多效性（Exaptation / Pleiotropy）

- **机制假说**：对未来任务 B 而言是“中性跳板、毫无收益”的 `u₁`，若同时服务于当下正在受选择的任务 A（或作为某个稳定结构副产物附着于任务 A 上），那么**由任务 A 替 `u₁` 买了单**。对任务 B 来说，`u₁` 是零专门松弛税的“免费松弛”。
- **仓库形式锚点**：
  - **【已证 · `#[]`】** [`FiniteBudgetGenesis.lean`](../../formal/Dao/Learning/Discrete/FiniteBudgetGenesis.lean) 的 `exaptationCrossConflictSavesSteppingStone`（在 `Step7` 上 `.u1` 分离辅助冲突 `(.aux, .s1)`，因而避开灭绝、托举深度 2 的 `.u2`）。
- **精确代价**：受限于任务 A 的命运与多效性耦合——一方面可能让 A、B 各自都达不到无约束最优；另一方面系统并没有真正拥有可自由重配的独立松弛，而是把希望押在“A 和 B 恰好共享中间体”。
- **失效边界**：一旦任务 A 消失、需求改变，或表示能力/工程解耦能力上升到能把 A 的收益与 B 的跳板精确拆开（恰如 `CS1` 的 `B = 4, causal_legible = True` 把 `crossTagLatentFeeder` 与 `benignOneWay` 拆开），免费松弛立刻失效并被清除。
- **竞争解释（笨基线）**：纯偶然的结构副产物/共变（无须宣称系统“有意识留了后路”）。
- **可证伪条件**：如果解除 A–B 共享（或移除浅层任务 A，使 `u₁` 对当下唯一任务变成严格中性）后，`u₁` 依然在强局部优化压下稳定留存，则多效性复用解释不成立。

#### 机制 ④：显式规范底线与非主权防俘获制度承诺

- **机制假说**：上述 ①②③ 全都是有条件的环境/结构庇护——**在长期稳态、高度互通、高算力精准解耦的垄断环境里，纯局部动力学绝不自动保护 $C_{\text{slack}}$（`独 ⊭`）**。此时要想让自由松弛留下来，只能靠主体与共同体自己立下并主动承付代价的**显式规范硬底线**，再用非主权防俘获机制防止优化器自身悄悄改写底线或吞掉松弛。
- **仓库形式锚点**：
  - [`THEWAY.md`](../../THEWAY.md)（`生其所未生，养其所以生，亦容其自在`；`Dynamics ⊭ Ought`）。
  - [`FiniteBudgetGenesis.lean`](../../formal/Dao/Learning/Discrete/FiniteBudgetGenesis.lean)：`nonMaximizingSlackPreservesSteppingStone` 与 `finiteBudgetGenesisNormativeBoundary`（明确把 `hardFloor` 与 `slackCap` 设为外生规范输入）。
  - [`VortexAndRepair.lean`](../../formal/Dao/Alignment/Theory/VortexAndRepair.lean) 与 [`CompatBoundary.lean`](../../formal/Dao/Alignment/Theory/CompatBoundary.lean)：`eventualLossIffWriteClosure`、`durableSurvivalIffAirGapCut`、`voluntaryRepairKeepsFloorReachesCut`——**只补容量不切反馈边，松弛必被再次捕获**；真正的持久保护必须建立不可被局部效率循环重写的 `AirGapCut`。
  - [`CORE-ARCHITECTURE.zh.md`](shengsheng-boundary/CORE-ARCHITECTURE.zh.md) §2.1 & §2.5：禁止“会移动的截止期”，禁止把“灯塔/守界者”变成新的主权最大化者（G1–G6）。
- **精确代价**：长期自愿放弃可立即兑现的效率/收益（两湖里的 $k^*_{\mathrm{fine}} - k_{\mathrm{vol}}$），支付隔离治理成本、审计摩擦与误阻断（DoS）风险（呼应 `L10` / `Q11` 里的 `F_block` vs `F_unsafe` 前沿）。
- **失效边界**：① 共同体放弃该承诺或转投纯粹效率竞争；② 截止期/底线被滚动续期掏空；③ 负责护持 `AirGapCut` 的守界者本身被俘获，使 `WriteClosure` 重新穿透松弛保护通道；④ **更深的一道活口**：在没有外部核验时，内部评估者连“自己是否已经掏空了松弛”都可能因同漂移而看不见（§2.6）。
- **竞争解释（笨基线）**：人工硬编码的固定配额/冗余预算（不需要宣称系统拥有“内生善意”或“自我觉醒”——恰恰因为承认 `独 ⊭`，才坦白它就是外部立下的约束）。
- **可证伪条件**：在真实组织/AI 治理中，如果宣称设立了“不可挪用松弛槽”，但审计轨迹显示其余额随局部 KPI 压力单调下降或准入标准被事后重定义（发生事后稠密化），那么它只是装饰性口号，不是有效的 `AirGapCut` 制度承诺。

### 3.3 跨系统对照表（假说级映射，不替代领域实证）

| 保留机制 | 生命系统（多细胞/神经）示例【假说/文献直觉】 | 学习系统示例【合成/假说】 | 组织与 AI 治理示例【设计/规范】 | 稳态垄断下是否自动存活？ |
|---|---|---|---|---|
| **① 物理不可通约 / 膜隔室** | 细胞膜隔室、局部代谢池、脑区/突触微域局部稳态 | 分层/隔离参数模块、不共享同一梯度池的子网 | 物理隔离的备份、独立预算池、空气隔离（air-gap） | **部分**（直到跨隔室套利成本骤降） |
| **② 非平稳冲击 / 相位错配** | 季节性休眠、群体表型异质性（bet-hedging）、免疫库多样性 | 多分布/持续漂移环境中的未饱和特征 | 定期演练、轮换审查、危机余量储备 | **否**（`stationaryUniformityStrictlyDominates`） |
| **③ 多任务复用 / 多效性** | 基因多效性、同一蛋白质/神经环路兼职多项功能 | 共享表征在主任务副产品中保留了副任务可用方向 | 由常规安全/合规预算顺带覆盖的探索余地 | **否**（解耦能力提升后被拆掉，`CS1`） |
| **④ 显式规范底线 + `AirGapCut`** | *无直接生物学先验对应（生物不靠规范契约立心）* | 显式正则/约束地板、硬性保留探索份额 | 法定底线、不可挪用异议端口、日落与独立核验 | **靠承诺持续维持**（`独 ⊭`；失守即被吞噬） |

---

## 4. 强制收口：总账、笨基线对偶、`Q14` `open` 声明与停机线

### 4.1 「来源 → 转化 → 代价」总账

| 模块 / 支柱 | 来源（外生输入自由度，不假装凭空起源） | 转化机制 | 代价与硬边界 |
|---|---|---|---|
| `OpenCompositionalGenesis.lean` | 非结合代数 `meet`、种子 `G₀`、读出 `obs`、外生生存率 `surv`、无限容量穷举碰撞 `BlindCollisionDeposit` | 开放成对语法组合 `Gen n → Gen (n+1)` + 保支集乘法放大 | 不含有限预算稀释；无容量限制时盲碰撞与主动提议打平 |
| `FiniteBudgetGenesis.lean` | `meet`、`G₀`、`obs`、固定外生筛选率 `(M, r, c1, c2, tp, fp, D)`、冲突子集/辅助冲突列表、显式 `hardFloor` 与 `BudgetPolicy` | `associatorContrapositive`、纯 `Nat` 交叉相乘分流、局部 vs 混合搜索、阶段 1 筛选后阶段 2 合成 | 破坏结合律不充分；单对 `tp ≤ 2*fp` 有 `2×` 天花板；局域化有偏离盲区；严滤灭绝深度 2 跳板；`hardFloor`/`slackCap` 属 `独 ⊭` |
| `TriageFunnel.lean` / `QuantitativeOntologyBoundary.lean` | 种群 `(bad, good)`、阶段 1/2 速率与关联条件、`ErrorCosts`、突变率 `μ`、原始分布 `(P_g, P_b)` 与阈值 `τ` | 队列富集与审计抽查对照、TV 残差无菜单异常检测、外部端口 TV 增益 | Sybil 洪泛稀释；相关性回声击穿双阶段；检测异常仍欠定概念扩展且不蕴涵策略选择 |
| `FalsifiabilityBoundary.lean` | 容许流类 `D`、目标谓词 `K`/`Safe`、观察映射 `obs`、外生 `ConflictWitness` 或独立参考通道 `ref` | 有限前缀开闭对偶、`splitHullRemainder`、逆数学标定（EM/DNE/Markov）、`insulatesIffDense`、共漂移盲区与参考破局 | 稠密 ≠ 伪科学（`Recurs` 见证）；流上补可反驳仅标定至 Markov 原理；事后稠密化捂聋 `SoundAlarm`；不证现实满足 `D` 或 `ref` 未同漂移 |
| §3 松弛存续四机制 | 物理隔室损耗、外部冲击节律、多任务耦合结构、主体/共同体的显式规范承诺 | 局部庇护、相位错配存活、跨任务副产品买单、`AirGapCut` 硬隔离 | ①②③ 在稳态高互通解耦下皆会坍塌；④ 必须持续支付效率损失、治理摩擦与误阻断代价 |

### 4.2 笨基线对偶检查表

| 可能诱人的“高级归因” | 同前提下必须对照的笨基线 | 对偶结论 |
|---|---|---|
| “主动提议器带来了新区分起源” | `BlindCollisionDeposit` 盲成对碰撞 + 被动乘法选择 | 无限容量下**打平**（`dumbBlindCollisionMatchesAnyProposer`）；必须靠有限预算稀释才能谈优势 |
| “寻找结合子非零就能高效发明新概念” | 随机配对抽样 + `AssocSharp3` 反例 | 破坏结合律**不充分**（`associatorNotSufficientWitness`），单独筛选仍被垃圾淹没 |
| “冲突缓冲区自动胜过盲搜” | 盲搜 / 等总预算随机抽查（`spotCheck`） | 仅当 `c1*M*D + (M-r)*fp*c2 < (M-r)*tp*c2` 时胜；`tp ≤ 2*fp` 时最多 `2×`；`tp ≤ fp` 或遭洪泛/回声时**严格输给**盲搜/随机抽查 |
| “系统主动为深度 2 演化保留了远见跳板” | ① 解决浅层任务 A 的副产物/多效性（`exaptation`）；② 被动环境随机波动（bet-hedging）；③ 人工硬编码配额 | 前两者在相应条件下即可重现同样留存；第三者属外部约束而非“内生远见”。不排除这三者就收回高级归因 |
| “理论/系统至今没遇到反例，说明安全又经得起检验” | 事后稠密化修订 + 内部传感器同漂移（`denseRevisionSilencesSoundAlarm` / `coShiftCalibrationBlindness`） | 静默与“一直没出错”在记录上可与**无误报但全盲**完全重合，必须另有独立 `ref` 与 `ConflictWitness` 检验 |

### 4.3 明确声明：`docs/LOOP.md` `L11` `Q14` 正半边依然 `open`

- **状态不变**：本文整合的是有限预算约束、可证伪划界与松弛存续条件的形式理论综合，**不构成任何外部真实世界证据，也不关闭 [`docs/LOOP.md`](../LOOP.md) `L11` 的 `Q14` 正半边**。原 `Q14` 正半边（「无预置菜单、无预写电路、无外部注入的开放世界自主区分起源」）继续保持 **`open`（`undecided / stopped` on synthetic runs；external runs paused/frozen）**。
- **重开条件不变**：沿用 [`OPEN-ONTOLOGY-BOUNDARY.zh.md`](OPEN-ONTOLOGY-BOUNDARY.zh.md#4-重开-q14-正半边所缺的精确经验观测量) 与 [`Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md`](Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md)——唯有出现同时满足 `G1`–`G4` 的真实外部非作者冻结数据集（创新前冻结 `QOld`、可验证碰撞分叉对、无预置菜单非作者载体、非事后固定特征基线不可分检验），并经 Ren 明确授权后，才重开 `Q14` 正半边的外部验证。

### 4.4 什么观察会推翻本稿判断？什么时候应当停止扩展？

**会推翻或迫使大幅收窄本稿核心判断的观察：**
1. **推翻 §1.4 标度推算**：若在真正独立（非人为编排、非低维同构）的组合环境里，仅靠 `L = 1` 的单对冲突缓冲区就能在 $G \gg 1$ 时持续取得远超 $2\times$ 的分流增益且假阳性不泛滥——说明我们把现实中的结构先验漏算进了独立性假设。
2. **推翻 §1.5 跳板灭绝判断的现实相关性**：若在真实开放学习/演化系统中，绝大多数跨阶新区分都只需深度 `1` 即可直达，或深度 $\ge 2$ 跳板无须任何辅助冲突、隔室或松弛保护就能稳定越过严格过滤——则本稿对 $C_{\text{slack}}$ 重要性的强调须降级。
3. **推翻 §2.5 / §2.6 盲区警示**：若一个系统在**没有**外部独立参考通道 `ref` 的前提下，仍能在目标—传感器同漂移发生时稳定检出并校准——则说明存在本稿模型漏画的隐性物理守恒或跨模态独立锚点（而非推翻数学定理本身，按规则 2 属前提未满足）。
4. **推翻 §3.1 稳态挤压判断**：若在长期稳态、全球低成本互通、高分辨率可解绑、纯单一标量效率优化的真实系统里，无收益的中性松弛槽仍能长期自发存续——说明存在本稿未列出的第五类物理/动态机制。

**硬停机线（防 `DE-14` 无穷空转）：**
- **不再**围绕 `FiniteBudgetGenesis` 新造离散玩具代数（`Step8` / `Loc6`）或重开合成 `Q14` 跑分——现有最小见证已把必要/非充分、$2\times$ 天花板、偏离盲区、灭绝墙与两类退出机制刻画完毕，再扩玩具表也改变不了对原问的判断。
- **不再**把本文 §3 的生物学/组织类比当作已验证结论向下派发工程指标，除非先找到独立的外部冻结数据与可执行的反例检验（同时遵守“暂不做真人/真实机构试次”与“付费算力须经 Ren 授权”的现行停工边界）。
- 本稿后续仅在两种情形下值得修改：① 两个新 Lean 模块正式并入聚合桶并取得全量/`nanoda` 回执后同步链接状态；② 出现上列四条推翻观察之一，或 Ren 授权新的满足 `G1`–`G4` 的外部前瞻证据。
