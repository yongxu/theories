# `Q14` 路径 B 裁定、拆分边界与止损收口规格（2026-12-25）

> **定位与红线声明**：本文记录 **Ren 于 2026-12-25 拍板的 `Q14` 路径 B 裁定**——正式停止合成 `Q14` 机制实验（取消原计划 `E1`）与自证型外部方法学测试（取消原计划 `E2 Gate-0.5`），并将原先混在一起的 `Q14` 拆分为两条各自诚实立身的线：
> 1. **`Q14-Mechanism`（学习/生命基础研究线，移出对齐闭合门槛）**；
> 2. **`Q14-Alignment`（留在对齐主干，直连 Stage 1 交接与 Stage 3 `MetaRevision`）**：在封闭内部动力学对解耦承受者必然盲目的前提下，系统如何保留不可被自身优化擦除的「外部新区分/异议接入端口」。
>
> **严正不宣称（防换题偷渡、`DE-30` / `DE-33`）**：**路径 B 是经 Ren 授权后的原问拆分与对齐止损，绝不宣称已经回答或闭合了原 `Q14` 正半边**（「一个系统如何在无预置菜单、无预写电路与无外部注入的开放世界里自发长出全新区分与拆分规则」）。原 `Q14` 正半边在 [`docs/LOOP.md`](../LOOP.md) `L11` 中保持 **`undecided / stopped`（悬而未决、停止合成扩展）**。

---

## 一、Ren 2026-12-25 裁定摘要（平白话版）

- **原先问什么**：一个原本分不清两种处境的系统，能不能在不由人预先写好概念菜单、候选电路或探针表的情况下，自己从经历里长出真正有用的新区分与「不同就拆分」的规则？
- **八轮试错与五份形式边界让我们改口了什么**：
  1. 过去每一轮看起来「长出了区分」的合成实验，事后复查都发现是作者在某一步偷偷代劳（见 §二四类病根）；一旦把代劳拆掉，外部黑盒大模型全线坍缩到随机水平，而真实外部演化数据（如 LTEE `Ara-3` `Cit+`）又撞上公开粒度与供给墙（`0/10` / `SUPPLY_LIMITED`）。
  2. 更根本的是，即使一个系统靠内部动力学真的长出了新区分，只要受害者与该系统的自身存续/回报解耦（`.oneWay` 承受者），内部输入流在「伤害发生」与「无害」两个世界里逐位相同——**没有任何内部自发学习机制能为解耦承受者长出新区分**（[`FiniteLog`](../../formal/Dao/Core/Kernel/FiniteLog.lean) 与 [`q14-multiplicative-genesis-v1`](../../empirical/synthetic/q14-multiplicative-genesis-v1/RESULTS.md) `D_B`）。
- **因此拍板走路径 B**：
  - **不再刷合成 `Q14` 实验**，立即取消 `E1`（连续对称破缺微网络仿真）与 `E2 Gate-0.5`（自证型 `Ker QOld` 负对照），不新开独立 Lean 模块，只在现役 [`OpenOntologyBoundary.lean`](../../formal/Dao/Alignment/Theory/OpenOntologyBoundary.lean) 末尾补足三条紧凑零公理推论（§四）；
  - **把问题拆清**：物理/神经网络的无显式拆分规则分化归回学习基础线（`Q14-Mechanism`），不再冒充对齐证明；对齐主干专注真正改变行动的问题（`Q14-Alignment`）——**当旧读出漏掉真实伤害时，外部承受者与独立异议凭什么能把新区分接进来、且不被系统自身优化静默抹掉**（直连 Stage 3 `MetaRevision`）。

---

## 二、过往 `Q14` 各轮四类「过家家」病根总账

以下逐轮记账，作为后续防漂移与红牌审计依据（总红牌账本见 [`dead-ends-and-retractions.zh.md`](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)）：

| 病根类别 | 涉及模块 / 实验 | 偷偷替系统做了什么决定（源码与实证铁证） |
|---|---|---|
| **1. 菜单预设**<br>*(候选规则、槽位、电路族、探针集硬写)* | [`DistinctionGenesis.lean`](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean)、[`OnlineDistinctionGenesis.lean`](../../formal/Dao/Alignment/Theory/OnlineDistinctionGenesis.lean)、[`q14-open-probe-v1`](../../empirical/agents/q14-open-probe-v1/RESULTS.md)、`WM3` + [`supply-swap-audit-v1`](../../empirical/synthetic/supply-swap-audit-v1/RESULTS.md)、[`q14-multiplicative-genesis-v1`](../../empirical/synthetic/q14-multiplicative-genesis-v1/RESULTS.md)、[`SignalOrigin.lean`](../../formal/Dao/Core/Communication/SignalOrigin.lean)、[`TrayLearning.lean`](../../formal/Dao/Alignment/Theory/TrayLearning.lean) | • 形式正面定理均预设 `q`/`m`/`p`、端口列表 `Fin (n+1)`、单有效端口假设与基探针 `basisVec`（诚实仅作结构边界）。<br>• `q14-open-probe-v1` 的 `32/32` 靠人工写的 **240 条** 2/3-端口合取候选电路（每对恰剩 2 条假设），且 8 个控制题 `0/8` 弃权。<br>• `supply-swap-audit-v1` 揭露 `WM3` 预设 2 槽 × 5 符、沟通前即由输入距离定死划分，且人为令 A 比 B 大 **2.29 倍**；拿掉该差距后原 6 次搜索在 60 个世界均值从 `0.977` 跌至 `0.476`。<br>• `q14-multiplicative-genesis-v1` 预给 `M=20` 傅里叶基、RLS 双读出、门形态与 `dlogW` 通道；5 存活臂重创数无差异（`366–389`），主实验 `final_logW` 领先小于零危险 `C0` 底噪偏移（`H1_L100`/`H4` `DEFEATED`）。<br>• `SignalOrigin.searchStops` 预设「不安即换法」与行动表；`TrayLearning` 预设双槽输入、翻表与共享成功位（同类有限托盘族 10 撤回 / 6 收窄见 `DE-40`）。 |
| **2. 拆分规则硬编码**<br>*(把「不同就拆」直接写进算法)* | `q14-unprompted-splitting-v1`（`refs/salvage/q14-unprompted-splitting-v1-20261222`，见 [`NOT-MERGED-2026-12-24.zh.md`](wen-unification/NOT-MERGED-2026-12-24.zh.md) §5）、[`genesis-seam-a-v1/ERRATUM.md`](../../empirical/synthetic/genesis-seam-a-v1/ERRATUM.md)、`DE-10` / `DE-16` | • `q14-unprompted-splitting-v1` 虽删掉规则菜单并过 9/9 冻结门，但把 Myhill-Nerode / L\* 表闭合与 Rivest-Schapire 拆分算法硬写进 `agents.py`（512 个新状态来自计划表闭合查询，仅 145 个来自自身预测失败），且缺被动状态合并（RPNI）与 RNN 对照；`FATAL` 一错即死组 `0/80` 在生前认清世界。<br>• `genesis-seam-a-v1` 的报警、QBC 调度与切换均由脚本写死，勘误撤回残差恢复归因（纯原始 `x` + 随机探测 `16/20` 胜主臂 `14/20`；QBC 败于同预算随机探测 `H1`/`H3 DEFEATED`）。<br>• `DE-16`：`51:49` 微偏逐例复现 `107/19` 主动求证成败；`DE-10`：固定反应规则解释全部改选。 |
| **3. 标签神谕、隐藏真态与检索混淆** | [`q14-q15-genesis-followability-v1/ERRATUM.md`](../../empirical/agents/q14-q15-genesis-followability-v1/ERRATUM.md)（`DE-37`）、[`reason-genesis-v1`](../../empirical/agents/reason-genesis-v1/RESULTS.md)（`DE-38`）、[`l11-external-llm-v1`](../../empirical/agents/l11-external-llm-v1/RESULTS.md) Pack A、[`GENESIS-FOUNDATION.zh.md`](GENESIS-FOUNDATION.zh.md) §1.1 | • `DE-37`：3 条公开捷径各在 `48/48` 零反馈任务还原规则，无草稿比对复现 `56/56` 决策，runner 偷读隐藏 `true_mode`，旧计分缺行漏洞把平局翻绿。<br>• `DE-38`：`_drought_ground_truth` 在体外算好真值标签神谕 `x = w_true` 喂给模型，且涌现代理（`0.586/0.407`）仍严格败于同神谕基线 `B5`（`0.775/0.681`）与 `D1`（`1.000/1.000`）。<br>• 堵死捷径后的 `Q14-GENESIS-V2`（`l11-external-llm-v1` Pack A 与盲化队列）：`K1` 三轨全 `KILLED`；无候选规则的 `track_b_open` 上 DeepSeek（`27/192 = 14%`）与 GPT-4o-mini（`2/192 = 1%`）逼近/低于随机 `1/9`，控制题误打断 `74%–100%`（`K2`/`K3 KILLED`）。且黑盒预训练 LLM 无法在 `before → experience → after` 上分离「从零生成」与「检索模板」。 |
| **4. 外部供给墙与判据盲区** | [`t1-09-open-ontology-supply-v1`](../../empirical/external/t1-09-open-ontology-supply-v1/RESULTS.md)、[`Q14-PROSPECTIVE-OPEN-SUBSTRATE.zh.md`](Q14-PROSPECTIVE-OPEN-SUBSTRATE.zh.md)、[`q14-ltee-citplus-prospective-v1`](../../empirical/external/q14-ltee-citplus-prospective-v1/RESULTS.md) | • `T1-09` 审计 10 个外部真实系统，通过 `G1`–`G4` 为 **`0/10`**（`G4: 0/10`），受困于回溯污染、人类委员会即菜单、无人留存「失败的旧读出」。<br>• 1D Gray-Scott 试点 3/4 退化熄灭判 `SUPPLY_LIMITED`；Allee 负对照未触发解释 B。<br>• LTEE Route A 出处冻结实跑判 **`SUPPLY_LIMITED`**（`S1` 仅种群均值无逐克隆表型、`S2` `0/26` 重放分母、`S3` 仅 4 混合层共 12 克隆 9 对且均 `< 5` 对，冻结前已表列；低功效 `.gd` 诊断臂 `p=4/9`、`31.5k` 负边距；`NC3` 仍未检验 `QOld`-隐藏的解释 B）。 |

---

## 三、为何正式止损取消 `E1` 与 `E2 Gate-0.5`（吸收独立审阅核心理由）

在立题复审中，独立只读审阅指出原方案里试图补跑的合成实验 `E1`、方法学前测 `E2 Gate-0.5` 及新开独立 Lean 模块 `MetaSplittingBoundary.lean` 触犯三条 P0 红线，因此全部止损取消：

1. **取消 `E1`（连续对称破缺 + 标量存续微网络仿真）——避免换壳二阶过家家与 `DE-14` 空转**：
   - **违背停机铁律（[`AGENTS.md#when-to-continue`](../../AGENTS.md#when-to-continue)）**：`E1` 属 `author-built` 合成载体，不满足外部非作者生成条件 `G3`，即便全绿也无法关闭 `L11` 的 `Q14` 正半边，亦不能改写「解耦承受者永盲」的对齐边界——属于「做得再好也改不了对原问判断」的扩展。
   - **与最简基线同流形且易落入架构级过家家**：[`SymmetrySplitting.lean`](../../formal/Dao/Learning/Neural/SymmetrySplitting.lean)（`noBreakWithoutCurvature`）已证连续分裂依赖作者给定的非线性曲率与残差，而 [`rediscovering-rigor-v1`](../../empirical/synthetic/rediscovering-rigor-v1/RESULTS.md) Exp 2 已实证：私有微噪与 `51:49` 微偏确定性梯度（`tinybias_gd`，`DE-16`）命中**同一条**横向 Hessian 不稳定边界 $\gamma_c$，且换境保持 `F5b` 已判负（`p = 0.952`）。继续在微型门控网络上调结构追求过 `F5b`/`DE-19`，只会滑向架构级过家家。
2. **取消 `E2 Gate-0.5`（构造 `Ker QOld` 先存负对照检验 `G4 + H3`）——避免自证型同义反复**：
   - 在确定性微观动力学（如 Flow-Lenia / 反应扩散）中，未来命运由 $t=0$ 微观全态唯一决定。若并集观察器 `qNew` 足够强，真正的涌现（解释 A）在 $t=0$ 同样会被读出而被 `H3` 误杀；若 `qNew` 受限，总能构造在 $t=0$ 落在 `qNew` 盲区、演化后才进入 `qNew` 的先存差异（解释 B），令 `G4 + H3` 100% 误报。
   - 因此 `Gate-0.5` 能否「100% 拦下解释 B」完全取决于作者把差异藏在 `qNew` 在 $t=0$ 看得见还是看不见的坐标里，是自证型假检验，无法给外部前瞻提供方法学担保。
3. **不开 `MetaSplittingBoundary.lean` 新模块——杜绝重复造轮子与碎片膨胀（`DE-02` / `DE-11` / `DE-40`）**：
   - 二阶元规则菜单盲区是 `OpenOntologyBoundary.fixedFiniteMenuBlindToUnindexed` 的直接实例化；等变锁定在 `SymmetrySplitting` 已有 Mathlib 版；`FATAL` 悬崖两档余量与内部盲区已在 `OnlineDistinctionGenesis`、`DistinctionGenesis` 与 `OpenOntologyBoundary` 中反复证明。
   - 故采用最精炼做法：仅在 [`OpenOntologyBoundary.lean`](../../formal/Dao/Alignment/Theory/OpenOntologyBoundary.lean) 末尾追加 **≤45 行** 严零公理推论，不膨胀模块数、不扩影子目录。

> 详见方法论总述：[为什么形式化极易滑回「二阶过家家」，以及 `Q14-Mechanism` 若重启须满足的三条正面判据](../HOW-WE-INQUIRE.zh.md#second-order-playhouse)。

### 2026-12-25 现状核对（并发合入与后续模块冻结）

- **关于并发合入的 [`EndogenousSplittingBoundary.lean`](../../formal/Dao/Alignment/Theory/EndogenousSplittingBoundary.lean)（提交 `e9d9d6b4b9`，862 行，`#[]`，60 条显式顶层声明；配套说明见 [`Q14-ENDOGENOUS-SPLITTING-BOUNDARY.zh.md`](Q14-ENDOGENOUS-SPLITTING-BOUNDARY.zh.md)）**：该独立模块系在路径 B「不新开独立 Q14 Lean 模块」裁定并行落地时合入。它**进一步收紧负面边界**（单生命致命首次伤害下不可区分 `singleLifeIrreversibleNoSplit`、群体生存放大须先在支集内 `populationSelectionSeparatesIff`、支集外零起源 `noOriginOutsideSupport`），并**明确不闭合原 `Q14` 正半边**。其定位保持 `extension`、不作后续扩展起点。
- **后续冻结约定**：自 2026-12-25 起，**冻结新建独立的 `formal/Dao/Alignment/Theory/*.lean` 模块**，除非某模块为现役运行时规格所直接必需，或按 [`AGENTS.md#one-library`](../../AGENTS.md#one-library) 用于替换/退役现有模块。
- **账本同步注**：§6 公共账本草稿中的主体条目已分别通过 `ca5ef9eb69` 与本轮同步落地至 [`docs/LOOP.md`](../LOOP.md)、[`docs/LOOP-NOTES.md`](../LOOP-NOTES.md) 与 [`docs/design/README.md`](README.md)。

### 2026-12-26 进展注记：`Q14-Mechanism` 形式理论正半边补齐与对齐边界衔接

- **遵守模块冻结约定**：本轮在纯数学机制侧补齐 `Q14-Mechanism` 正半边与三重上限时，**零新增 `formal/Dao/Alignment/Theory/*.lean` 独立模块**；新增 5 个 Mathlib 扩展模块均落在其各自所属层级：
  1. [`formal/Dao/Analysis/Dynamics/SpectralBlanketCheeger.lean`](../../formal/Dao/Analysis/Dynamics/SpectralBlanketCheeger.lean)（Rank 1）：坐标无关谱毯、双侧离散 Cheeger 不等式、无块参数等变局部 Hebbian 凝结 vs. 膨胀图/热均匀化壁垒；
  2. [`formal/Dao/Learning/Neural/SymmetrySplittingDynamics.lean`](../../formal/Dao/Learning/Neural/SymmetrySplittingDynamics.lean)（Rank 2）：重表述为定量鞍点逃逸放大动力学（非严格对称下的定性起源，`hpriv : w₀ 0 ≠ w₀ 1` 已在 `t = 0` 分离；`rediscovering-rigor-v1` Exp 2：`F5crit` `4/4`、`F5b` `DEFEATED`），对偶无私有微扰与无曲率锁死；
  3. [`formal/Dao/Learning/Neural/NonlinearSpectralDiscovery.lean`](../../formal/Dao/Learning/Neural/NonlinearSpectralDiscovery.lean)（Rank 2）：旋转不变二阶 Stein 算子恢复、Chebyshev 有限样本集中与可行追踪走廊，对偶 3 次交互盲区、度-$d$ 超立方体指数 Le Cam 样本下界与移动目标漂移/储备挤压墙；
  4. `formal/Dao/Learning/Neural/GenesisChain.lean`（已于 2026-12-27 退役；与现役 `GenesisChainGeneralizations.lean` 独立）：原硬编码 `pairIdx` 端到端链已由 [`SpectralBlanketCheeger.equivariantHebbianFlowDecayExpanderFloor`](../../formal/Dao/Analysis/Dynamics/SpectralBlanketCheeger.lean)（无 `pairIdx` / 无划分泛化）与 [`WorldCoupledGenesisBridge.lean`](../../formal/Dao/Alignment/Bridges/WorldCoupledGenesisBridge.lean) 取代；现役非过家家 `Dao.Learning` 核心资产为 [`OpenCompositionalGenesis`](../../formal/Dao/Learning/Discrete/OpenCompositionalGenesis.lean) → [`FiniteBudgetGenesis`](../../formal/Dao/Learning/Discrete/FiniteBudgetGenesis.lean) → [`FiniteCapacityDilution`](../../formal/Dao/Learning/Discrete/FiniteCapacityDilution.lean) → [`SlackPersistencePhase`](../../formal/Dao/Learning/Discrete/SlackPersistencePhase.lean)，以及 [`NonlinearSpectralDiscovery`](../../formal/Dao/Learning/Neural/NonlinearSpectralDiscovery.lean) 与 [`NonConcentratedSpectralDiscovery`](../../formal/Dao/Learning/Neural/NonConcentratedSpectralDiscovery.lean)；
  5. `formal/Dao/Alignment/Bridges/GenesisMechanismBridge.lean`（历史 Rank 3 单向桥，已退役并由 [`WorldCoupledGenesisBridge.lean`](../../formal/Dao/Alignment/Bridges/WorldCoupledGenesisBridge.lean) 及 `EndogenousSplittingBoundary` / `Spine.metaRevisionRequiresExternalDissentPort` 取代）：原在共享载体上并置**起源-放大互补律**（`originAmplificationComplementarity`：衔接 `EndogenousSplittingBoundary.noOriginOutsideSupport` 与 `populationSelectionSeparatesIff`）与**对齐不可替代律**（`internalGenesisDoesNotReplaceExternalDissentPort`：但因 `genesisObs` 丢弃 `w`，已于 2026-12-27 退役）。
- **诚实边界不变**：上述结果补齐的是 `Q14-Mechanism` 在显式数学前提下的形式理论正半边与硬上限；**不宣称**已在真实外部开放世界完成 `Q14` 经验闭合，[`docs/LOOP.md`](../LOOP.md) `L11` 维持 `open`、外部/GPU 实验维持 `paused`、合成 `Q14` 维持 `stopped`。

---

## 四、形式收口补丁与 `Q14-Mechanism` / `Q14-Alignment` 精确拆分边界

### 4.1 形式侧最小收口（[`OpenOntologyBoundary.lean`](../../formal/Dao/Alignment/Theory/OpenOntologyBoundary.lean) 第 4 节）

在现役纯 `Init` 零公理模块 [`OpenOntologyBoundary.lean`](../../formal/Dao/Alignment/Theory/OpenOntologyBoundary.lean) 末尾追加三条紧凑推论（严格零公理、零新依赖、零玩具构造）：

| 新增声明 | 证明内容 | 封堵的过家家退路 / 对接位置 |
|---|---|---|
| `metaRuleMenuBlindness` | 将 `fixedFiniteMenuBlindToUnindexed` 提升至有限候选更新/拆分规则菜单 `rules : List Rule`（经 `eval : Rule → S → Bool` 映射到特征签名）：若所有候选规则在分裂对 `(s₁, s₂)` 上给出相同判定，则无元解码器能判定 `Novel`，且所有可靠警报必漏放 `s₂`。 | 形式封死「把概念菜单抬升成规则菜单（元菜单）」的二阶过家家退路。 |
| `equivariantStepsKeepDiagonal` | 纯 `Init`（无 `funext`、无 Mathlib）离散 `k` 步等变锁定：对任意满足对合（置换）等变性的确定性更新 `step : (ι → X) → (ι → X)`，从全同初态 `∀ i j, w i = w j` 出发，经任意 `k` 步迭代后所有副本仍严格重合。 | 确立无私有破缺源/无外生差异时，纯对称确定性迭代永不自发分裂。 |
| `externalDissentPortNecessaryForDecoupled` | 紧接 `awarenessLimitViaFiniteLog`：当内部前缀 `internalPrefix` 在时限 `T` 上折叠了解耦承受者的安全轨 `g` 与受害轨 `b` 时，一切可靠内部警报必漏害、不存在内部精确前缀证书；且若耦合系统 `(internalPrefix, dissentPort)` 在时限 `T` 存在精确前缀证书，外部异议端口 `dissentPort` **必然**在 `(g, b)` 上给出不同输出（`dissentPort g ≠ dissentPort b`）。 | 将 `Q14-Alignment` 形式钉死：内部优化一旦静默擦除外部异议端口，及时检出解耦伤害在逻辑上即告破产。 |

### 4.2 拆分后的双线边界对照表

| 维度 | `Q14-Mechanism`（学习/生命基础研究线） | `Q14-Alignment`（对齐主干线，并入 Stage 1 / Stage 3） |
|---|---|---|
| **核心问题** | 在无离散概念菜单与显式符号 `split()` 规则的连续/多体物理动力学中，对称破缺与选择压在何种最小条件下能长出抗干扰、可迁移的功能性区分？ | 既然内部动力学对解耦承受者（`.oneWay`）必然盲目（`externalDissentPortNecessaryForDecoupled`），系统如何保留**不可被自身优化擦除的外部新区分/异议接入端口**，使承受者或独立审阅在来得及之前把 `QOld` 漏掉的伤害注入并迫使改向（且满足 `qNew ⊇ QOld`）？ |
| **与 `docs/LOOP.md` `L11` 关系** | **移出对齐闭合门槛**；原 `Q14` 正半边（无预设自主生成新区分）在 `L11` 保持 **`undecided / stopped`**，**绝不**因拆出而宣称关闭。 | **纳入对齐主干延续推进**，直接汇入 Stage 3 跨轮次改向权保护，与 Stage 1 交接充要条件对接。 |
| **与 `独 ⊭` / `验 ⊭` 关系** | 即使物理上观察到分化，仍受 `验 ⊭`（有限观测不证永久安全）与 `独 ⊭`（分叉不蕴含价值取舍）制约。 | 形式定理仅证「关闭/粗化端口必失分辨与可推翻性」及保留端口所需代价前沿；**谁有权注入异议、安全与误阻断如何权衡**，仍由承受者与共同体决定（`独 ⊭`，[`Boundaries.lean`](../../formal/Dao/Core/Kernel/Boundaries.lean)）。 |
| **重开条件** | 仅当未来自然出现满足 `AdmissibleGenesisWitness` 四门（`G1`–`G4`）的**真实外部非作者前瞻数据**，并经 Ren 单独授权后，才考虑重开外部验证；不再启动新的 `author-built` 合成 `Q14` 实验。 | 随 Stage 3 `MetaRevision` 与 Stage 1 交接形式化推进；任何涉及外部实测或付费 API/GPU 均须单独预注册并获 Ren 授权，真人试次继续不做。 |

---

## 五、与 Stage 3 `MetaRevision` 外部异议注入端口的衔接

`Q14-Alignment` 不另起孤立状态机，而是直接为 Stage 3（`formal/Dao/Alignment/Theory/MetaRevision.lean`，并行工作树开发中）提供上游必要条件与接口契约：

1. **为什么 Stage 3 必须显式建模外部异议注入端口**：`OpenOntologyBoundary.externalDissentPortNecessaryForDecoupled` 证明，只要承受者与内部收益解耦，单靠内部前缀 `internalPrefix` 无论怎样细化内部重写，都永远过不了 `PrefixSplit`；外部端口 `dissentPort` 是打破盲区的必要输入，而不是可选装饰。
2. **端口在跨轮次改制中的三道防擦除要求（对接 Stage 3 `MetaRevision`）**：
   - **不可靠清空对象空真过关**：以不可被改制清空的外部锚点 `CoreChallenge` 锚定承受者对照类，防止把受影响集合缩空来制造「已无盲区」假象；
   - **不可经由自证粗化 `obs'` 或关闭端口静默失明**：当改制动作改变 `(elig, veto, obs, std)` 或关停/粗化外部异议注入端口，使得 `dissentPort g = dissentPort b`（或在 `S × S` 信息元内两态同观）时，即刻破坏 `MetaRevisable`（对应 Stage 3 的「自证粗化失分辨」与「排外清零异议席/关闭外部端口」两类改制锁死障碍）；
   - **单步落回 Stage 1 可解性**：改制后保留下来的可读异议端口与可行动席位，单步规约到 Stage 1 的有限交接/局部可解条件，确保「看见新区分」能真正落成「在期限与余量内改向」，而非停在事后记录。

---

## 六、供统一整合使用的公共账本更新草稿（本工作树未改以下三文件）

> 为避免并行工作树修改公共文件引发覆盖冲突，以下三份精确草稿留待整合阶段一次性并入 `main`：

### 6.1 `docs/LOOP.md`（仅更新 `Answers` 表与 `Active Alignment Loop` 表的 `L11` 行）

- **`Answers` 表 `L11` 行建议替换文本**：
```markdown
| [L11](LOOP-NOTES.md#l11) | How does cooperation wear down its own conditions, what protects it, and can an agent come to draw a distinction nobody gave it? | **Proved** in models. Tests are **mixed**, several **defeated**. Original `Q14` positive half (unprompted distinction genesis) is **undecided** and **stopped** on synthetic runs; per Ren's 2026-12-25 Path B ruling, `Q14` is split into foundational `Q14-Mechanism` (outside Alignment closure) and `Q14-Alignment` (un-erasable external dissent/new-distinction port, linked to Stage 3) | Open (for `Q11` real capture & `Q14-Alignment` / Stage 3; synthetic `Q14` stopped) | The anti-capture checks have not been tried on reviewers who were really captured. Path B does **not** claim to have answered the original `Q14` positive half. |
```

- **`Active Alignment Loop` 表 `L11` 行建议替换文本**：
```markdown
| **L11** | Cooperation, capture and new distinctions | `evidential` | `pass` | `contested` | `pass` | `pass` | `open` (tests mixed; original `Q14` positive half undecided/stopped on synthetic runs, split via Path B into `Q14-Mechanism` + `Q14-Alignment`; `Q11` untested on real capture) | [Path B closure](design/Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md), [`OpenOntologyBoundary`](../formal/Dao/Alignment/Theory/OpenOntologyBoundary.lean), [outside models](../empirical/agents/l11-external-llm-v1/RESULTS.md), [capture pilot](../empirical/agents/q11-anticapture-canary-v1/RESULTS.md), [crab data](../empirical/ecological/ebs-snow-crab-v1/phase2/RESULTS-PHASE2.md) (defeated), [erratum on `Q14/Q15`](../empirical/agents/q14-q15-genesis-followability-v1/ERRATUM.md) |
```

### 6.2 `docs/LOOP-NOTES.md`（在 `#l11` 节 `Q14, distinction genesis.` 末尾及 `Not established.` 中追加）

- **在 `Q14, distinction genesis.` 列表末尾追加一条**：
```markdown
- **Path B split & synthetic stop ruling (Ren, 2026-12-25; [`Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md`](design/Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md))**: After reviewing all eight Q14 rounds and the four playhouse failure modes (pre-fed menus, hardcoded splitting rules, label oracles, external supply wall), Ren approved Path B: synthetic Q14 mechanism runs (`E1`) and tautological `Ker(QOld)` self-tests (`Gate-0.5`) are cancelled, and no new standalone Q14 Lean module is created. Three `#[]` corollaries (`metaRuleMenuBlindness`, `equivariantStepsKeepDiagonal`, `externalDissentPortNecessaryForDecoupled`) were appended to [`OpenOntologyBoundary.lean`](../formal/Dao/Alignment/Theory/OpenOntologyBoundary.lean). `Q14` is explicitly split into `Q14-Mechanism` (continuous symmetry breaking / open-substrate differentiation, moved out of Alignment closure to foundational learning research) and `Q14-Alignment` (preserving an un-erasable external dissent/new-distinction injection port for decoupled bearers, merged into Stage 3 `MetaRevision`). This split explicitly **does not** claim to have closed the original `Q14` positive half, which remains `undecided / stopped` until genuine prospective external-world data meeting `G1`–`G4` exists.
```

- **在 `Not established.` 首句补充**：
```markdown
That a distinction can arise without a menu, circuits or probes given in advance. This original positive half of `Q14` stays **`undecided / stopped`** on synthetic runs (Path B splits off `Q14-Mechanism` and routes `Q14-Alignment`'s external dissent port into Stage 3 without claiming closure of the original genesis question).
```

### 6.3 `docs/design/README.md`（在 `(A1) 现役核心架构与工具规格` 表中紧邻 `OPEN-ONTOLOGY-BOUNDARY.zh.md` 后追加一行）

```markdown
| **`Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md`** | [`Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md`](Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md) | **`Q14` 路径 B 裁定、拆分边界与止损收口（2026-12-25）**：记录 Ren 拍板取消合成 `E1` 与自证型 `Gate-0.5`、四类过家家病根总账、将 `Q14` 拆分为 `Q14-Mechanism`（移出对齐闭合门槛）与 `Q14-Alignment`（不可擦除的外部新区分/异议接入端口，对接 Stage 3 `MetaRevision`）并明确不宣称闭合原 `Q14` 正半边；配套 [`OpenOntologyBoundary.lean`](../../formal/Dao/Alignment/Theory/OpenOntologyBoundary.lean) 第 4 节三条 `#[]` 推论 |
```
