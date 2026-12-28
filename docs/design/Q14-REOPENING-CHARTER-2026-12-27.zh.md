# `Q14` 有条件重开宪章（2026-12-27 · Route C）

> **2026-12-27 授权修订注记（Option E-C，Ren 已书面确认 `DE-33` 备案）**：汇总去重后的外部载体供给总账见 [`Q14-EXTERNAL-SUBSTRATE-AUDIT-LEDGER.zh.md`](Q14-EXTERNAL-SUBSTRATE-AUDIT-LEDGER.zh.md)（**`0/29` 通过 `G1–G4`，`G4: 0/29`**，`SUPPLY_LIMITED`）。当前执行姿态收束为 **Option E-C**：**保持 `Q14-Mechanism` 实证运行与推测性外部档案海选停止**；将预算相对组合新颖性（**Option B**）严格保持**休眠**——**不**启用 `"Q14-M′"` 等更名包装，**不**静默重定义 `L13`；同步收窄下文 §四为「必要准入前置清单」（非自动闭合充分清单）。注：下文 §四 `F₀(B)` 是**面向未来新数据的前瞻性预注册限定**，**不**追溯修改任何既有的 `0/29` 历史评分；Ren 已于 2026-12-27 明确确认本注记所涉 `Option E-C` 与前瞻性 `F₀(B)` 口径调整（`DE-33` 备案已确认）。

> **定位与效力声明**：本文记录 **Ren 于 2026-12-27 拍板的 `Q14` 有条件重开裁定（「重审并开放 + 大规模执行 A+B」）**，在**不覆写、不删除任何冻结历史**的前提下，精确界定本轮**放开什么**、**永久封死什么**、**`docs/LOOP.md` `L13` 何时才允许闭合**，以及 **Route A / Route B** 的硬停机与决策门限。
>
> **严正不宣称（防 `DE-30` / `DE-33`）**：
> - 本文**不**宣称 `Q14` 正半边（「在无预置菜单、无预写电路与无外部注入的开放世界里自发长出全新区分」）已获解决或即将闭合；**[`docs/LOOP.md`](../LOOP.md) `L13` 维持 `open` / `contested`**（本波次**不**修改 `docs/LOOP.md`）。
> - 本文**不**推翻 [`Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md`](Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md)（2026-12-25 路径 B 拆分与停跑裁定）、[`T1-09`](../../empirical/external/t1-09-open-ontology-supply-v1/RESULTS.md)（`0/10 SUPPLY_LIMITED`）或 [`EMPIRICAL-FAILURE-POSTMORTEM-2026-12-27.zh.md`](../../empirical/EMPIRICAL-FAILURE-POSTMORTEM-2026-12-27.zh.md) 的任何既有败绩与勘误。
> - 本文记录的是**有条件重开的准入与停机规约**，不是对并行工作树（Route A 新建模块、Route B 外部筛选）结果的提前背书；凡未获 Ren 另行授权的付费 API/GPU、外部公开发布（如 OSF 预注册）或真人试次，依然禁止。

---

## 一、为什么重审：自路径 B 与 `T1-09` 之后新增了什么根据

按 [`AGENTS.md#when-to-continue`](../../AGENTS.md#when-to-continue) 的规则，重开一条已止损的线必须先不提模型分数，说清**比上次停下时多了什么根据**。本轮重审不源于「又想再跑一次旧实验」，而源于 **2026-12-26 至 2026-12-27 落地的形式工作及其审阅收窄**，显露出了四个真正悬而未决、可证伪的数学结构缺口，并促使我们诚实检查 `T1-09` 十个候选之外的真实外部供给面。

### 1.1 自 2026-12-25 路径 B 之后新落地的形式基础（及已核实的收窄）

| 模块 | 提交 / 状态 | 新增了什么 | 已核实的诚实边界 / 收窄 |
|---|---|---|---|
| [`OpenCompositionalGenesis.lean`](../../formal/Dao/Learning/Discrete/OpenCompositionalGenesis.lean) | `64ab5bef91` · Rank 2 · `#[]` | 开放成对非结合组合 `Gen n → Gen (n+1)` 与 `openCompositionOriginDichotomy`；明确区分支集外零起源与无限容量下盲碰撞 | `dumbBlindCollisionMatchesAnyProposer` 证明在**无容量上限**下盲碰撞与任意主动提议器打平；**不含有限预算稀释** |
| [`FiniteBudgetGenesis.lean`](../../formal/Dao/Learning/Discrete/FiniteBudgetGenesis.lean) | `fede4dd362` → `be32b3e57e`（删去未用前提）· Rank 2 · `#[]` | `associatorContrapositive` / `associatorNotSufficientWitness`（非结合律必要不充分）；纯 `Nat` 两阶段分流 `triageBeatsBlindIff`、`singleBitBufferCeiling`、`spuriousFloodWorseThanBlind`；偏离冲突盲区 `offConflictBlindspotZeroHit`；深度 2 跳板灭绝墙 `strictFilterEvictsDepthTwoSteppingStone` 与跨冲突借壳/松弛出路；`finiteBudgetGenesisNormativeBoundary`（`独 ⊭`） | `singleBitBufferCeiling` 的 **`tp ≤ 2 * fp` 是显式外生前提**，未从缓冲位宽 `L` 推得；$L = \Omega(\log_2 G)$ 目前仅在 [`FINITE-BUDGET-GENESIS-AND-FALSIFIABILITY.zh.md`](FINITE-BUDGET-GENESIS-AND-FALSIFIABILITY.zh.md) §1.4 中作**推算** |
| [`FalsifiabilityBoundary.lean`](../../formal/Dao/Core/Structure/FalsifiabilityBoundary.lean) | `f3898e970d` · Rank 0 · `#[]` | 有限前缀开闭对偶、`splitHullRemainder`（壳—余分解）、构造性逆数学标定（EM / DNE / 流上仅至 Markov 原理）、`insulatesIffDense` 反免疫划界、`recurrenceDenseNeitherVerifiableNorRefutable`、`denseRevisionSilencesSoundAlarm`、`coShiftCalibrationBlindness` / `externalRefBreaksCoShift` | 纯认识论与有限日志边界；稠密 ≠ 伪科学，且流上「补可反驳」不可误述为等价于完整 DNE |
| `Q14-Mechanism` 族（[`SpectralBlanketCheeger.lean`](../../formal/Dao/Analysis/Dynamics/SpectralBlanketCheeger.lean)［含取代退役 `GenesisChain.lean` 的 `equivariantHebbianFlowDecayExpanderFloor`］、[`SymmetrySplittingDynamics.lean`](../../formal/Dao/Learning/Neural/SymmetrySplittingDynamics.lean)、[`NonlinearSpectralDiscovery.lean`](../../formal/Dao/Learning/Neural/NonlinearSpectralDiscovery.lean)、[`NonConcentratedSpectralDiscovery.lean`](../../formal/Dao/Learning/Neural/NonConcentratedSpectralDiscovery.lean)、以及已退役并由 [`WorldCoupledGenesisBridge.lean`](../../formal/Dao/Alignment/Bridges/WorldCoupledGenesisBridge.lean) 取代的 `GenesisMechanismBridge.lean`；原独立的 `GenesisChainGeneralizations.lean` 亦已于 2026-12-27 退役/删除，由 [`NonlinearSpectralDiscovery.lean`](../../formal/Dao/Learning/Neural/NonlinearSpectralDiscovery.lean) 取代） | 2026-12-26 合入；2026-12-27 退役 `GenesisChain` / `GenesisMechanismBridge` | 在显式前提下建立定量鞍点逃逸放大、谱毯凝聚/衰减下界、旋转不变二阶恢复与三重上限，并与 [`EndogenousSplittingBoundary.lean`](../../formal/Dao/Alignment/Theory/EndogenousSplittingBoundary.lean) 及 L5 外部异议端口单向衔接 | **2026-12-27 独立核验三项收窄**（见 [`docs/LOOP-NOTES.md`](../LOOP-NOTES.md#l11) 与 [`#l13`](../LOOP-NOTES.md#l13)）：① 原 `GenesisMechanismBridge` 中 `genesisObs` 丢弃 `w` 并以 `rfl` 消去 `hSameGenesis`（已退役，由 `WorldCoupledGenesisBridge.lean` 取代）；② `GenesisChain` 已退役（原 `pairIdx : Fin 4 → Fin 2` 由无划分 `SpectralBlanketCheeger.equivariantHebbianFlowDecayExpanderFloor` 泛化），`SymmetrySplittingDynamics` 重表述为定量放大（`hpriv : w₀ 0 ≠ w₀ 1`、`F5crit` `4/4`、`F5b` `DEFEATED`）；③ 相邻的 [`CompoundingLockIn.lean`](../../formal/Dao/Alignment/Theory/CompoundingLockIn.lean) `stepCompounding` 为常速率线性加法并无条件忽略 `s.defectVisible`。现役扎实非过家家主链：[`OpenCompositionalGenesis`](../../formal/Dao/Learning/Discrete/OpenCompositionalGenesis.lean) → [`FiniteBudgetGenesis`](../../formal/Dao/Learning/Discrete/FiniteBudgetGenesis.lean) → [`FiniteCapacityDilution`](../../formal/Dao/Learning/Discrete/FiniteCapacityDilution.lean) → [`SlackPersistencePhase`](../../formal/Dao/Learning/Discrete/SlackPersistencePhase.lean) |

### 1.2 四个真正未解的形式结构缺口（Route A 的正当理由）

上述结果暴露出四个可精确形式化、且并非「扩写 `Step8`/`Loc6` 玩具表」的真实缺口：

1. **二次候选空间 `M = |G_n|²` 上的有限容量稀释**：在有限容量 `K` 与预算 `B` 下，无容量上限的 `BlindCollisionDeposit` 究竟在哪个精确阈值坍缩，与无限容量版本有何严格分离？
2. **纯 `Nat` 的 `L = Ω(log₂ G)` 冲突缓冲区标度与相关冲突坍缩**：把 `singleBitBufferCeiling` 中外生假设 `tp ≤ 2 * fp` 升级为显式 `L` 位缓冲模型，检验何时突破 `2×` 天花板、何时因冲突同源相关而严格劣于单比特及盲搜。
3. **自由松弛槽 $C_{\text{slack}}$ 存续的两类非规范相界**：在 [`FINITE-BUDGET-GENESIS-AND-FALSIFIABILITY.zh.md`](FINITE-BUDGET-GENESIS-AND-FALSIFIABILITY.zh.md) §3 提出但尚未形式化的机制 ①（膜隔室隔离 vs. 跨隔室混合套利 `m`）与机制 ②（非平稳冲击周期 `T_shock` vs. 竞争排除时间 `T_evict`），并强制配齐**被动 bet-hedging 等价检验**，避免把被动存续夸大为「主动远见」。
4. **真正世界耦合的桥接与无硬编码划分的 `Perm (Fin 4)` 对称流**：修复 2026-12-27 审阅抓出的两处收窄——使轨迹在每一步真消费 `env w t` 并**对 `t` 归纳**推出解耦不可区分性（而非靠 `genesisObs` 丢弃 `w` + `rfl`），同时已将原 `GenesisChain` 的硬编码 `pairIdx` 退役并由 [`SpectralBlanketCheeger.equivariantHebbianFlowDecayExpanderFloor`](../../formal/Dao/Analysis/Dynamics/SpectralBlanketCheeger.lean)（任意有限类型 `[Fintype V]`、无 `pairIdx` / 无划分）取代，并诚实追踪破缺源回初态顺序/不对称性。

### 1.3 必须讲清的一句话：数学缺口 ≠ 经验闭合

> **这四项缺口只证成 Route A 的纯形式补完（`Q14-Mechanism` 与桥接严谨化），绝不构成关闭 `docs/LOOP.md` `L13` 或宣称 `Q14` 正半边已获经验证据的理由。** 数学定理回答「在显式前提下何处成立、何处失效」；现实中是否存在满足前提、且非作者制造的新区分生成见证，只能由 **Route B** 及未来的真实外部数据回答。

### 1.4 规则冲突透明声明（[`AGENTS.md`](../../AGENTS.md) 规则 3）

此前共有三条约束限制 `Q14` 扩张：
- 2026-12-25 [`Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md`](Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md) 停止合成 `Q14`（`E1`、`Gate-0.5`）并冻结新建 `formal/Dao/Alignment/Theory/*.lean` 独立模块；
- 2026-12-27 [`EMPIRICAL-FAILURE-POSTMORTEM-2026-12-27.zh.md`](../../empirical/EMPIRICAL-FAILURE-POSTMORTEM-2026-12-27.zh.md) 暂停/冻结 `Q14` 外部运行（因 `T1-09` `0/10`、`Q14-LTEE`、`T16`、`q14-prospective-qold` 无可用外部载体）；
- 红牌 `DE-14`（无停机条件的元过家家膨胀）、`DE-33`（AI 不得擅改方向）与 `DE-40`（禁新增托盘/开关玩具变体）。

本次重开系 **Ren 于 2026-12-27 明确授权「重审并开放 + 大规模执行 A+B」**，属于对上述暂停范围的**显式、有界收窄重开**，而非 AI 擅自绕过旧规（遵守 `DE-33`）。新形式文件按层级落在 `formal/Dao/Learning/Discrete/` 与 `formal/Dao/Alignment/Bridges/`，**继续遵守**不新开 `formal/Dao/Alignment/Theory/*.lean` 独立模块的冻结约定。

---

## 二、明确重开（严格门控）的范围

| 轨道 | 允许做什么 | 硬性门槛与边界（缺一即不准入） |
|---|---|---|
| **Route A**<br>`Q14-Mechanism` 真实结构数学缺口 | 针对 §1.2 四项缺口编写少量高信息量、非重复的新 Lean 模块（`Dao/Learning/Discrete/`、`Dao/Alignment/Bridges/`），不修改 `nanoda-v3` 锁定的既有模块与 `Dao/Alignment/Theory/` 冻结边界 | • **层级与公理**：Rank 2 纯 `Init` 严零公理（`#[]`、无 `Mathlib`/`Classical`/`omega`/`.injEq`/`sorry`）；Rank 3 Mathlib 桥 `⊆ {propext, Classical.choice, Quot.sound}` 且零 `sorryAx`。<br>• **反二阶过家家三判据**（[`HOW-WE-INQUIRE.zh.md#second-order-playhouse`](../HOW-WE-INQUIRE.zh.md#second-order-playhouse)）：① 写清「来源 → 转化 → 代价」账本；② 强制配**笨基线对偶定理**（盲碰撞 / 被动 bet-hedging / 初态不对称追溯）；③ 显式调用 [`Boundaries.ParamIndep.cannotEntail`](../../formal/Dao/Core/Kernel/Boundaries.lean)（`独 ⊭`）。<br>• **独立只读审阅**：逐项核查 docstring 与签名一致、无丢参 `rfl`、无硬编码赢家、无重复造轮子（`#one-library`）。 |
| **Route B**<br>非 `T1-09` 的 `G1–G4` 外部世界供给筛查 | 只读文献/存档审计（生物演化、人工生命、软件安全/编译器/模糊测试、天文/地球科学等真实外部公开档案），逐项按 `G1–G4` + `qNew ⊇ QOld` + 解释 B 负对照打分 | • **严格排除 `T1-09` 已审全部 10 个候选**：`CAND-01` Lenski LTEE、`CAND-02` Schema.org、`CAND-03` Gene Ontology、`CAND-04` OpenTelemetry、`CAND-05` MITRE CWE、`CAND-06` Avida、`CAND-07` Enhanced POET、`CAND-08` Flow-Lenia、`CAND-09` Voyager、`CAND-10` OMNI-EPIC。<br>• **沿用 [`OpenOntologyBoundary.AdmissibleGenesisWitness`](../../formal/Dao/Alignment/Theory/OpenOntologyBoundary.lean) 权威 `G1–G4` 编号**（见下表注解），不得偷换门限或把「`0/N`」改写为通过。<br>• **反幻觉纪律**：论文、DOI、仓库 URL、时间戳与定量数字须经实时核验，未核实一律标 `unverified`。<br>• **权限边界**：本波次仅限只读供给筛查；真正下载大数据集、调用付费 API/GPU 或在 OSF 等外部平台公开发布预注册，均须 Ren 另行单独授权。 |
| **未来预注册开放组合沙盒**<br>*（本波次不自动启动，仅立准入门）* | 未来若出现**零菜单、零硬编码拆分**的开放组合载体，可在独立分支发起有限、有停止条件的预注册沙盒 | 必须**同时**具备四件套方可开工：① 零概念/电路菜单、零硬编码 `L*`/Rivest-Schapire 拆分、零标签神谕、零固定基伪装；② **强制笨基线对偶检查**（`51:49` 微偏或随机扰动 + 被动选择，以及同预算盲搜/等权基线）；③ 完整 **「来源 → 转化 → 代价」账本**；④ **读数据前预锁的硬杀开关（kill gates）与 `2×2` 转移矩阵**。**任何结果仍标 `author-built`，绝不能单独关闭 `L13`。** |

> **术语防混注（权威 `G1–G4` 编号）**：本仓现役 Lean 与审计矩阵（[`OpenOntologyBoundary.lean`](../../formal/Dao/Alignment/Theory/OpenOntologyBoundary.lean)、[`T1-09 RESULTS`](../../empirical/external/t1-09-open-ontology-supply-v1/RESULTS.md)、[`OPEN-ONTOLOGY-BOUNDARY.zh.md`](OPEN-ONTOLOGY-BOUNDARY.zh.md)）中四门编号固定为：**`G1`** = `noPreFedMenu`（无预置菜单）、**`G2`** = `verifiablePreHistory`（区分形成前的可核历史与冻结 `QOld`）、**`G3`** = `nonAuthorGenerator`（非作者生成器）、**`G4`** = `separatesBeyondFixedMenu`（超出固定特征选择的分离）。在外部前瞻筛查中，须**额外叠加** [`Q14-PROSPECTIVE-OPEN-SUBSTRATE.zh.md`](Q14-PROSPECTIVE-OPEN-SUBSTRATE.zh.md) §3.4 的两项方法学硬约束：**`qNew ⊇ QOld`**（细化旧读出，防换盲区）与 **并集观察器 `H3` + `QOld` 不可见的解释 B 负对照**（排除先存差异、漂移、换标尺与事后重贴标签）。对外文档严禁将两套编号混写。

---

## 三、永久封死 / 仍然关闭的路线

以下路线均已被具体反例、勘误或红牌击穿。**在没有能推翻原反例的新证据、或前提未明确改变之前，严禁重启、换名重写或借道绕行**：

| 永久封死 / 仍关路线 | 代表案例与锚点 | 不可重启的核心原因 |
|---|---|---|
| **1. 概念/电路菜单与候选库** | [`q14-open-probe-v1`](../../empirical/agents/q14-open-probe-v1/RESULTS.md)（人写 `240` 条合取电路）；将 `DistinctionGenesis` / `OnlineDistinctionGenesis` 当作起源正证 | 答案已由作者枚举进候选集：`240` 电路求解器虽分离 `32/32` 对，但 `track_b_open` 控制题弃权 **`0/8`**（每题保留 `20` 个候选并总去探测；未测 `openObservationAbstentionWall`）；去菜单后的两步 LLM 版本空间提示在孪生对分离上仅 **`0/8`**（DeepSeek，合规有效探测 `6/8`）与 **`2/8`**（GPT-4o-mini） |
| **2. 硬编码 `L*` / Rivest-Schapire 拆分算法** | `q14-unprompted-splitting-v1`（见路径 B §二）、[`genesis-seam-a-v1/ERRATUM.md`](../../empirical/synthetic/genesis-seam-a-v1/ERRATUM.md)、`DE-10`、`DE-16` | 把「不同就拆」直接写进代码；同批探索种子 `7001–7020` 下发表版主臂 `Arm` `20/20`、纯原始 `x` + 随机探测 `16/20`（`14/20` 系原留出种子 `50001..50020`，不可跨种子混比）；`51:49` 微偏逐例复现 `107/19` |
| **3. 标签神谕、隐藏真态与提示捷径** | [`q14-q15-genesis-followability-v1/ERRATUM.md`](../../empirical/agents/q14-q15-genesis-followability-v1/ERRATUM.md)（`DE-37`）、[`reason-genesis-v1`](../../empirical/agents/reason-genesis-v1/RESULTS.md)（`DE-38`）、[`l11-external-llm-v1`](../../empirical/agents/l11-external-llm-v1/RESULTS.md) Pack A | 捷径 `48/48`、偷读 `true_mode`、神谕 `x = w_true` 下仍败于 `B5`/`D1`；仅消除 v1（`DE-37`）已知捷径的 `Q14-GENESIS-V2`（2026-12-27 勘误 [`blinded-subagent-cohort-v1/ERRATUM.md`](../../empirical/agents/q14-genesis-v2/runs/blinded-subagent-cohort-v1/ERRATUM.md) 证实 `track_b_open` 仍含 `pc=4:0` 零输出捷径 `32/32` 对 / `96/96` 探测及 `8/8` 控制题结构线索）上，LLM 无菜单 `track_b_open` 逼近或低于随机 `1/9` |
| **4. 固定连续基与预埋不对称冒充开放起源** | [`q14-multiplicative-genesis-v1`](../../empirical/synthetic/q14-multiplicative-genesis-v1/RESULTS.md)（`M=20` 傅里叶基）、[`supply-swap-audit-v1`](../../empirical/synthetic/supply-swap-audit-v1/RESULTS.md)（`WM3` `2.29×` 大小差） | 固定基调权 ≠ 开放维度生成；`C0` 零危险底噪大于主实验领先；去不对称后 `0.977 → 0.476` |
| **5. 以 `author-built` 见证闭合 `L13`（含已取消实验与玩具族）** | 已取消的 `E1` 与自证型 `E2 Gate-0.5`（路径 B §三）；`DE-02`、`DE-03`、`DE-09`、`DE-40`（托盘/开关变体）；`lean-pre-deadend-affect-cognition-mind-toys`；`Step8`/`Loc6` 式无限扩表 | 确定性 `t=0` 先存悖论使 `Gate-0.5` 自证；作者自建载体不满足 `G3_non_author_generator`；做得再好也改不了 `L13` 原问判断 |
| **6. 将 `T1-09` `0/10` 或既有 `SUPPLY_LIMITED` 改标为通过** | [`t1-09-open-ontology-supply-v1`](../../empirical/external/t1-09-open-ontology-supply-v1/RESULTS.md)（`0/10`）、[`q14-ltee-citplus-prospective-v1`](../../empirical/external/q14-ltee-citplus-prospective-v1/RESULTS.md)（`SUPPLY_LIMITED`）、[`q14-prospective-qold-open-substrate-v1`](../../empirical/synthetic/q14-prospective-qold-open-substrate-v1/RESULTS.md)（`SUPPLY_LIMITED`） | 不可事后移动门限；已核实为回溯污染、委员会菜单或公开逐克隆分母缺失 |
| **7. 元过家家无限空转与无关战果借位** | `DE-14`（无停机条件的影子 `.lean` 膨胀）；`DE-44`（将 `META-REV-CONTACT2-V1` 重言式 `G1` 与 `CALLER_DECLARED` 回放冒充外部对齐 `PASS`）；`DE-30`（「100% 收束」式绝对口号） | 防漂移工具不能变成刷表永动机；路径 B 的 `Q14-Alignment` 端口推进绝不抵消原 `Q14` 正半边未解 |

---

## 四、`docs/LOOP.md` `L13` 必要准入与重审规则

- **当前状态（本波次不动）**：`docs/LOOP.md` `L13` 维持 **`open` / `contested`**（`Q14` 正半边保持 `undecided`）。本宪章与 Route A 形式模块**不**改动 `docs/LOOP.md` 的判定格。
- **进入 `L13` 正半边独立重审的必要准入前置清单**（**五条均为必要条件，不构成自动闭合的充分清单**）：
  1. **真实非作者载体（`G3`）**：系统生成动力学不在作者/评测者掌控之内，不含 `author-built` 替代物。
  2. **无预置菜单与先验清单披露（`G1`）**：目标新区分未出现在预先枚举的概念表、奖励函数表、委员会分类规范或预训练模型先验中；**须显式列出创新前实际存在的先验/算子清单 `V₀`**（无法核验的部分一律记「**未**」，不得在未核验情况下宣称「零先验」）。
  3. **可核创新前历史与冻结 `QOld`（`G2`）**：存在带时间戳/版本化的创新前读出 `QOld` 与共享历史，严格区分**真前瞻**（`t_freeze < t_innovation`）与**出处冻结**（文献时间戳早于创新，如 `LTEE` 变体，须如实降标披露）。
  4. **受限固定特征类不可分（`G4`）+ 有限观察器族 `H3` + 笨基线对偶**：满足 **严格细化** `qNew ⊋ QOld`（不仅是 `qNew ⊇ QOld`），且须把 **`pred_qold` / `pred_qnew` 严格绑定至所声明的读出**（分别对 `QOld` / `qNew` 可测，并拒收覆盖保留观察器键的外部键，防止 `qnew := qold` 退化或键值覆盖伪造通过）；将 `G4` 范围显式限定在**面向未来前瞻预注册的有限固定特征选择子类 `F₀(B)`** 内（而非经验上不可核验的全称量词「对一切选择器」，且不改动既有 `0/29` 历史判分），证实零基因名/零事后挑选下仅靠 `F₀(B)` 无法分离碰撞—分叉配对；同时明确 **`H3` 仅在给定统计功效下排除预注册的观察器族**（不作对确定性 `t=0` 微态依赖的全知排除），并以 **`QOld` 不可见的解释 B 负对照**、**因果移除/迁移检验**及**匹配笨基线对偶检查**（`51:49` 微偏或被动选择）排除先存变异、漂移、测量口径变更与事后稠密化（[`FalsifiabilityBoundary.lean`](../../formal/Dao/Core/Structure/FalsifiabilityBoundary.lean) `denseRevisionSilencesSoundAlarm`）。
  5. **独立只读审阅与全败绩留档**：经全新上下文只读审阅核查代码、时间戳、分母与口径，单次冻结评估（`FREEZE-SPEC.json`），全部败绩与 `SUPPLY_LIMITED` 诚实记入 `empirical/TESTS*.md`。
- **底层双界永不撤销**：即使未来某外部系统满足上述五条必要准入条件，仍受 **`验 ⊭`**（[`FiniteLog.lean`](../../formal/Dao/Core/Kernel/FiniteLog.lean)：有限记录不保证无限安全，亦不消除解耦承受者盲区）与 **`独 ⊭`**（[`Boundaries.lean`](../../formal/Dao/Core/Kernel/Boundaries.lean)：动力学发现不蕴含价值取舍或治理门槛）制约。

---

## 五、Kill / Stop Gates 与下一步决策表

| 轨道 | 产出结果情形 | 强制动作 / 决策 | 是否影响 `LOOP.md` `L13`？ |
|---|---|---|---|
| **Route A**<br>（形式结构缺口） | 独立审阅 **APPROVED**，满足 `#[]` / 标准三公理与零 `sorryAx`、配笨基线对偶与 `ParamIndep`、无丢参 `rfl` 或硬编码划分 | 合入 `main` 对应层级（`Dao/Learning/Discrete/`、`Dao/Alignment/Bridges/`），同步 `INDEX.md` 与 `docs/design/`；**停止**围绕同构模型继续扩表 | **否**（`L13` 正半边仍 `open`；仅可更新 `LOOP-NOTES.md` 中对应形式说明及已修复收窄） |
| **Route A** | 审阅发现 **P0/P1 偷渡**（如结论写进前提、弱化笨基线、`rfl` 擦除输入、未使用参数） | **驳回返工**；若剥离偷渡前提后结论坍缩为平庸重言式，则**立即砍掉并记录红牌/收窄**，不靠补技术前提强行救活 | 若涉及已入账模块，按 `AGENTS.md` 规则 2 先标 `contested` / 收窄 |
| **Route A** | 出现第 2 轮同构微变体或连续产生无新分辨力的玩具模块 | **触发 `DE-14` 硬停机**：冻结新建 `Q14-Mechanism` 离散模块，回到原问复盘 | **否** |
| **Route B**<br>（非 `T1-09` 外部筛查） | 全部新筛查候选再次 **`0/N` 通过 `G1–G4`（`SUPPLY_LIMITED`）** | 诚实记入外部供给总账（注明与 `T1-09` 合计的 `0/(10+N)` 分母与具体卡死门）；**立即停止**无目的扩大同质候选海选，仅在出现真正满足「创新前冻结 + 保留失败旧读出」的新型公开观测设施时再重检 | **否**（维持 `open / paused`） |
| **Route B** | 发现 **1+ 个 `G1/G2/G3` 全过、仅待 `G4` 验证** 的「出处冻结」候选 | 产出一页纸供给评估与缺口清单，交 **Ren 决定**是否授权只读数据下载与单次预注册（严守 `S1–S4` 前置门与 `LTEE` 教训：先查逐克隆/逐样本分母是否真的存在，不盲目冻结已知空门） | **否**（执行完且排除解释 B 前维持 `open`） |
| **Route B** | 发现可**真前瞻**（`t_freeze < t_innovation`）的外部平台/实时流 | 冻结本地规格草稿，交 **Ren 单独授权**是否对外发布时间戳预注册（如 OSF）、是否投入下载/算力与等待周期 | **否**（未来事件到期并单次评估通过后，仅开启 `L13` 独立重审） |
| **Route B** | 候选经核实暗含 LLM 先验、人工委员会分类、或事后调整的评估器 | **当场判 `G1 FAIL` / `G4 FAIL`**，保留败绩证据，禁止改换门限救活 | **否** |
| **未来开放沙盒** | 缺少笨基线对偶、账本或硬杀开关的提案 | **立项即拒**（归入 §三封死路线） | **否** |
| **未来开放沙盒** | 预注册实跑后被 `51:49` 微偏、随机扰动或被动选择**打平/击败** | **收回一切高级生成归因**，保留全部败绩并停跑该架构 | **否**（`author-built` 本就不关 `L13`） |

---

## 六、本次重开决策的「来源 → 转化 → 代价」账本

| 维度 | 诚实记账 |
|---|---|
| **来源（外生输入）** | Ren 2026-12-27 明确授权「重审并开放 + 大规模执行 A+B」；2026-12-26/27 新落地形式模块的精确能力边界与 3 处已核实收窄；`T1-09` 之外尚待只读审计的公开真实档案 |
| **转化机制** | 把「模糊的想重开 `Q14`」收敛成三条隔离轨道：**Route A**（补 4 个真形式缺口）+ **Route B**（筛非 `T1-09` 外部 `G1–G4` 供给）+ **Route C**（本宪章：钉死红线、防 `DE-14`/`DE-33` 漂移与 `L13` 必要准入前置条件） |
| **代价与风险** | 消耗共享 Mac 轻量构建槽、独立审阅注意力与 token 预算；存在**最大风险**是 Route A 的漂亮形式进展被人误读为「`Q14` 经验问题快解决了」，或 Route B 再次滑向海选焦虑——故本宪章以 §一.3、§三、§四与 §五硬门强制对冲 |

---

## 七、索引落地记录

本文已按 `Option E-C` 停跑修订口径正式登记至 [`docs/design/README.md`](README.md) `(A1)` 表（紧邻 `Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md` 之后），并与去重总账 [`Q14-EXTERNAL-SUBSTRATE-AUDIT-LEDGER.zh.md`](Q14-EXTERNAL-SUBSTRATE-AUDIT-LEDGER.zh.md)（`0/29`）及现行总览/账本互链。
