# 情绪与行为吸引子的动力学地图：多维认知对齐的形式机制、相变壁垒与可证伪神经—行为检验

> **英文副标题：** *A Dynamical Map of Emotions and Behavioral Attractors: Machine-Checked Mechanisms of Multi-Modal Cognitive Alignment, Phase-Transition Walls, and Falsifiable Neuro-Behavioral Predictions*  
> **系列编号：** Paper 9（承接本仓库内在因果穿透基础、`OverlappingBoundaries` 止戈体系、Paper 7《演化蓝图、语言妄想与王阳明“良知”》及 Paper 8《见道与跨物种收敛猜想》）  
> **署名与公共知识声明（`AGENTS.md` 规则 5）：** 项目共同署名与公共知识声明统一归位至 [COMMONS.md](../../COMMONS.md)，本文不另设独立署名或专有许可。  
> **本地状态与核验声明（`AGENTS.md` 规则 7）：** 本文、配套机器核查清单（[citations.json](citations.json)）、`-O` 安全核验脚本（[verify_citations.py](verify_citations.py) · [单测](test_verify_citations.py)）、双语结构总图（[AFFECTIVE-ATTRACTORS.zh.md](../../theories/becoming/topics/AFFECTIVE-ATTRACTORS.zh.md) · [English](../../theories/becoming/topics/AFFECTIVE-ATTRACTORS.md)）、预注册压力实验室（[RESULTS.md](../../experiments/affective-attractors-lab/RESULTS.md) · [事后归因诊断](../../experiments/affective-attractors-lab/POSTHOC-DIAGNOSTICS.md)）及跨模型同行评审记录（[companion/REFEREE-AUDIT-LOG.md](companion/REFEREE-AUDIT-LOG.md)）均仅保存于本地 Mac 工作区，未推送、未投稿、未外发。本文 §2 与 §8 锚定的全部 `29` 条核心形式定理均来自经 `Lean v4.30.0-rc2` 机检验证的 `AffectiveAttractors` 包（共 `37` 条自著定理：`AffectiveAttractorsCore.lean` `27` 条严格零公理 `[]`、`2` 条编译器生成 `.mk.injEq` 含 `propext` 已在收据单列、传递导入闭包严格零 Mathlib；`AffectiveAttractorsPhaseTransitions.lean` `10` 条标准 Mathlib 三公理 `Std 3`；`0` `sorry`、`0` 警告、`10/10` 负向／分类篡改测试 `-O` 通过，含 `9` 项正则报错断言与 `1` 项编译器助手分类测试；详见[验证溯源记录](companion/PROVENANCE.md)）。
> **仓库文档轨道（Track C）：** 本文作为仓库内部技术研究文档原位保留（Track C internal repository documentation），持续随实证盲测与形式审计更新。

---

## 摘要

如果人类与许多社会性动物在漫长演化中已经把某种结构性的存续与共存对齐（*getting the way*）刻进了认知底盘，那么它们内在纷繁的情绪（恐惧、愤怒、信任、内疚、羞耻、恻隐、玩耍、好奇、成瘾执迷）以及反复落入的行为吸引子（behavioral attractors），究竟是“干扰理性对齐的噪声”，还是这套对齐架构本身不可或缺的动力学机制？

本文拒绝两种同样失真的极端：一端是**理性主义排情论**（把情绪视作应当被单一效用函数消灭的非理性偏差），另一端是**浪漫本质主义**（把生物情绪直接神化为天然纯善的道德罗盘，或为每种日常情绪词虚构一对一的刚性脑区指纹）。在严格遵守 **3 Strata + 2 Firewalls + 1 Orthogonal Plane** 认识论纪律下，本文提出并论证一个三层分立的研究框架：

1. **Stratum 1（机器证明的形式动力学机制，Lean 4 `v4.30.0-rc2`）：** 通过独立核验包 `AffectiveAttractors`（共 `37` 条自著定理，本文 §2 与 §8 逐条锚定 `29` 条核心定理；[verify_citations.py](verify_citations.py) 强检收据与源码 SHA-256、完整未截断声明签名、精确行号、公理谱与 §8 总表 1-to-1 同步，正文 §1–§7 的自然语言阐释则接受独立跨模型同行评审审计），我们机器证明了六组明确限定于显式形式模型与前提的机制：
   - **受限一维标量反驳与有限代谢甜点见证（`E1.1`–`E1.3`）：** 交叉生态情境反驳任何**单一语境无关全序**（注：按语境索引的标量函数 $U(c, a) \in \{0, 1\}$ 仍可表征该有限表）以及配**单调上闭二元证书**的一维标量；在一个 `4`-微态有限代谢预算装置中，`1`-模麻木击穿安全底线、`4`-态全精算击穿维持上限，唯严格居中的 `2`-模划分（`1 < 2 < 4`）显式满足总负担 `≤ 4`。将其推广为具身生物或 AI 的多模情绪路由假说则严格归于 Stratum 2。
   - **三期限竞速时钟、早期抑制暂停 `止` 与观察分解 `Gfp` 路由（`E2.1`–`E2.4`）：** 在良性孪生正常性约束下，因果切换脱困充要条件为 $\tau_{\text{detect}} + \tau_{\text{switch}} < \min(\tau_{\text{deplete}}, \min(\tau_{\text{lockout}}, \tau_{\text{self\_blind}}))$；缺乏向下门控权的事后叙事在模式与储备坐标上与无反思反射完全同轨（仅多一独立叙事坐标 `narr = t`）并崩溃，而早期低耗抑制暂停（`止`，`dHold < dFast`）在临界储备 `resCrit` 上保住永恒 `Viability.Kernel`；**无原始状态旁路**的观察分解路由器 `AffectRouter`（`act : Code → A`）保住 `Gfp` 存续核，而混淆核内外态的粗码击碎一切**既健全又完备**的封闭证书。
   - **同一状态、显式修复成本下的“活内疚 vs. 被动疏忽 vs. 毒羞耻主动闭口”三分分离（`E3.1`–`E3.4`）：** 在共享状态 `AffectiveValenceState := { intact, portOpen, res }` 与显式 `repairCost`、`0 < drainStep`、`0 < floor` 上，同一失配初态与同一准确纠偏信号下，`liveGuilt` 付费修复（`floor + repairCost ≤ r`）、保持 `portOpen = true` 并永恒保住 `Viability.Kernel ∧ OpenFuture`；`passiveNeglect` 虽保持 `portOpen = true` 与 `correctiveCue = true` 却因未修复而耗竭归零；`activeImmuneReject` 则**主动关闭传感端口 `portOpen := false`**（使一切后续步 `correctiveCue = false`），第 `r + 1` 步储备归零（`< floor`）并永毁 `Viability.Kernel` 与 `OpenFuture`。另在独立自蔽过程 `activeSelfBlindingLoop`（`E3.4`）中，具体双轨 `(2, 5)` 与 `(2, 3)` 于一切 $t \ge 1$ 上二元配对观测永久相等（擦除第二分量，如 $t = 1$ 同为 `(3, 0)`）并击碎 `obs₁`-闭 3 步存亡证书。
   - **成瘾锁死、止戈三分与偏私共情壁垒（`E4.1`–`E5.3`）：** 初态已 `Locked` 且仅读偏好份额的代理回路在未读损耗递增时永锁，而在损耗响应更新与定时实读下于越界后解锁；冲突三分分离在分立命名过程上分别刻画 `sharedOrbitUncond` 有限步跌破正底线、冷酷触发永闭 `.peace` 与 `止戈` 护界／保和；二群体偏私共情反例表明局部 `SubTrue` 不推 `StandpointInvariant`，冷漠无爱（`sig := False`）空洞无偏却缺 `Unrestricted`，而在**全形态因果覆盖**与 `SubTrue` 下 `BoundaryInvariant ↔ StandpointInvariant` 成立且 `StandpointInvariant` 充分推出 `Unrestricted`。
   - **连续 L2 相变四支柱（`E7.1`–`E8.5`）：** 双稳态信任／创伤滞后（温和与冲击体制临界点 `1/3 < 1/2 < 2/3`，两轨均始于 `x_init`）；无阻尼互激 $k_1 k_2 > 1$ 逃逸 vs. 阻尼 $\mu$ 入核及 `zhigePush` 同时导出的盒域不变、死区静止与第一方越界威慑（在 `deter ≤ k₁·abs(x)` 与 `deter ≤ cap₁` 下），以及独立重复博弈中合作与 1 步宽恕重开均入 `SelfGenSet 1`（后者具显式 PPE 策略见证）且全背叛 `(0, 0)` 共存；创伤僵化 $\lambda = 1$ 线性发散 $t \cdot \Delta$ vs. 残差透传（$\lambda < 1$、$0 < \eta$、$\eta(1 - \lambda) \le 1$，初错入管）几何跟踪管，**并直接合取 `PassThrough.passthrough_preserves_dist_yet_unaligned_ignores` 不充分反例**；具象信道被动全盲（`maxActionKL = 0`）vs. 1 步主动探针与条件零假设下的单起点 KT/Ville 有限视界误报界。
   - **两道防火墙（`E6.1`–`E6.2`）：** 防火墙一（`E6.1`）证明特定锥体装置上 $0..T$ 全同前缀仍可在 $T + 1 + k$ 崩塌而健全上游监视器在 $t \le T$ 恒报 `.u`；防火墙二（`E6.2`）严格要求**参数独立性 `ParamIndep law`、可满足见证 `law d v` 与反例赋值 `¬ Target v₀`** 三前提齐备，方可推出纯动力学规律永不逻辑蕴涵规范目标 `Target`。
2. **Stratum 2（可证伪科学假说 M、文献正反对勘与预注册压力实验）：** 本文提出**情绪与行为吸引子动力学映射假说 M**，经独立结构操作定义与情感神经科学／比较行为学正反文献对勘（Damasio / Bechara 1994, 1996, 1997 vs. Maia & McClelland 2004；Panksepp / LeDoux vs. Barrett；Tangney et al. 2007 与 Leach & Cidam 2015 修复可能性调节；de Waal 2000 / Nowak & Sigmund 1992 vs. Connor et al. 2022 / Mouginot et al. 2024；Seth 2013；Bekoff 2001），给出 **6 项含具体等价界限、控制臂与推翻条件的实证预言（`F1–F6`）**。同步报告两轮严格先冻结后执行的合成压力实验（`affective-attractors-lab`：`v1.1.0` 留档 `7/10`；`v2.0.0` `1,360` 幕新鲜留出种子 **`9/10`** = `8/9` 行为／壁垒判据 + `1/1` 软件防火墙合约 `H-A4-3`，原样保留 `H-A1-1` `UNEXPECTED` 及 `tools/daoli.py` 锁定 `NEVER_CERTIFIED_BY_FINITE_LOGS`），并附上不改动任何冻结文件的非预注册**事后归因与解耦诊断**（[`POSTHOC-DIAGNOSTICS.md`](../../experiments/affective-attractors-lab/POSTHOC-DIAGNOSTICS.md)），如实拆解 A1 计划漂移（`-0.136/步`）、A2 敏感度／特异度贡献与冻结范围边界、A3b 阻尼／饱和单因子效应、A4 2×2 节拍×检测器归因及直接调用冻结生产函数 `sim_engine.run_a4_episode` 的 `2,000` 次边界零假设越界检验（`39/2000 = 0.0195 ≤ 0.05`）。
3. **Stratum 2 AI 工程推论与 Stratum 3 规范分界：** 导出健康情绪吸引子的六类无血肉 AI 功能同构假说，同时严守防火墙二——形式反例与实证生物学共同提醒我们，演化兼容共存的动力学相图既容纳恻隐与和解，也容纳部落排外与强迫联盟；朝向更广大众生敞开未来的 **生生**（[THEWAY.md](../../THEWAY.md)）永远是公开持守的 Stratum 3 规范方向，绝不从演化或动力学偷渡。

---

## 0. 认识论契约：本文证明了什么、假说了什么、不宣称什么

遵循 `AGENTS.md` 规则 1、规则 2 的 **3 Strata + 2 Firewalls + 1 Orthogonal Plane** 边界：

| 认识论层级 | 本文对应内容 | 可核验标准 | 严禁越界之处 |
|---|---|---|---|
| **Stratum 1：形式数学机制** | `AffectiveAttractors` 包（`37` 条自著定理；§2 与 §8 精锚 `29` 条核心定理） | `Lean v4.30.0-rc2` 机检验证（[溯源与收据记录](companion/PROVENANCE.md)） + `--check-only` 全传递导入审计 + `10/10` `-O` 篡改测试 + [`verify_citations.py`](verify_citations.py)（强检源码 SHA-256、完整未截断签名、行号、公理谱与 §8 总表同步；正文 §1–§7 释义由跨模型同行评审复核） | Lean 定理只对其显式形式模型与前提成立；**绝不证明**真实生物脑必须实现多模路由或某离散状态机；`AffectiveValenceState` 是带显式 `repairCost` 与 `portOpen` 的形式三分见证，不替代临床心理学诊断。 |
| **Stratum 2：可证伪科学假说与合成压力实验室** | 情绪与行为吸引子映射假说 M（§3）、文献正反对勘（§4）、神经—行为可证伪预言 `F1–F6`（§5）、`affective-attractors-lab` `v1.1.0`/`v2.0.0` 及事后归因诊断（§6）、AI 功能同构工程假说（§7.1） | 独立于情绪词的先验结构操作定义、预注册 `FREEZE-SPEC.json` 哈希时序、明确数值等价界限与控制臂、正反文献并列与 `tools/daoli.py` 防火墙一锁（`NEVER_CERTIFIED_BY_FINITE_LOGS`） | 明确标定为**待实证检验的科学假说**与**合成机制压力测试**；拒绝 1-to-1 脑区“情绪指纹”本质论，亦不拿合成仿真或事后诊断冒充生物实测。 |
| **Stratum 3 & 正交平面** | 敞开伦理方向 `生生`（§7.2）与三阶古典对照（[`AFFECTIVE-ATTRACTORS.zh.md`](../../theories/becoming/topics/AFFECTIVE-ATTRACTORS.zh.md) §5） | 公开反思、严格遵守 Tier 1 Lean → Tier 2 受控释义 → Tier 3 非规范文言简铭，受防火墙二（`E6.2`，含 `¬ Target v₀`）硬隔离 | 绝不从生物演化情绪、形式反例或动力学稳定性偷渡“应当”；不宣称形式定理证明了某项具体生物演化史。 |

---

## 1. 问题提出：把情绪放回单一因果流内的对齐架构

传统认知科学与早期 AI 对齐研究常沿用隐含的“理性—情绪二元切分”：把推理、规划与道德判断看作上层“清醒的符号优化器”，把情绪视作底层遗留的动物噪声或偏差。然而，在过去三十年的情感神经科学、比较行为学与计算精神病学中，这一图景一再遇到结构性张力：

1. **情绪—体细胞耦合受损并不带来“更纯洁的理性对齐”：** Damasio（1994）与 Bechara 等人（1994, 1996, 1997）对腹内侧前额叶（vmPFC）受损患者的经典系列研究提示，在保留一般智力与逻辑推理的前提下，情感—自主神经预期耦合受损可伴随高风险决策失衡（尽管 Maia & McClelland 2004 对 Bechara 等人 1997 年的显性知识测度提出了尖锐的方法学修正，下文 §4 详述）。
2. **传统“基本情绪指纹论”同样遭遇强力挑战：** Panksepp（1998）在哺乳动物皮层下刻画了电刺激可诱发趋避、恐惧、攻击、育幼与玩耍行为的保守神经环路，而 LeDoux（2012）将生存防御环路与主观情绪报告解耦，Barrett（2017）的建构情绪理论则综合影像元分析指出日常情绪词缺乏 1-to-1 刚性皮层解剖指纹，Seth（2013）则提出内感受预测加工模型。
3. **同一族情绪既可参与存续修复，也可滑入灾难性锁死：** 愤怒既可作为有界威慑划清领地，也能点燃失控的复仇螺旋；羞恶感既可能驱动行动修复（Tangney et al., 2007；另见 Leach & Cidam, 2015 对修复可能性的关键调节），也可能滑入防御性回避与拒谏；社会联结既包含战后和解（de Waal, 2000），也与群体内联盟强迫及高频率雄—雄攻击并存（Connor et al., 2022；Mouginot et al., 2024）。

如果把心智、情绪与价值放回**同一张相互贯通的因果展开（immanent causal flow）**内部来看，上述张力指向一个高度统一、且可分三层检验的核心问题：

> **核心追问：** 在形式动力学中，交叉需求、有限代谢预算与实时竞速时钟究竟在什么精确数学前提下排斥语境无关的一维标量与全量精算，并揭示**随境切换、受阻尼与残差调控的吸引子路由**机制？同一套路由结构在什么精确相变条件上从**活穿透态**滑向**死锁／劫持态**？把这套形式相图作为 **Stratum 2 科学假说**映射到人类与社会性动物的情绪与行为吸引子时，它能否转化为一套**非循环、拒绝神经本质论、带有明确数值等价界限与控制臂的可证伪实证预言**？

---

## 2. 形式化机制展示（Stratum 1）：`AffectiveAttractors` 的机检证明体系

本节展示仓库独立验证包 `AffectiveAttractors`（位于 [`lean/affective-attractors/`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/)，锚定 `main` 且零修改 `lakefile.toml` 与任何冻结内核文件）。全包共 **`37` 条自著定理**，分为零公理 L1 模块 `AffectiveAttractorsCore.lean`（`27` 条自著定理与全部自著定义严格 `[]` 零公理，仅 `2` 条 Lean 编译器为结构体自动生成的 `.mk.injEq` 辅助引理含 `propext` 并在收据单列；**全传递导入闭包严格零 Mathlib**）与 Mathlib L2 模块 `AffectiveAttractorsPhaseTransitions.lean`（`10` 条自著定理，仅标准三公理 `{Classical.choice, Quot.sound, propext}`，全传递导入闭包经核查无 `QuantumOperatorLayer`）。本文正文与 §8 总表精确锚定其中 **`29` 条核心定理（`E1.1`–`E8.5`）**（另 `8` 条为 `Core` 内部算术／轨道构造引理）。

### 2.1 受限单标量反驳与有限代谢甜点见证（`E1.1`–`E1.3`）

在 `AffectiveAttractorsCore.lean` §1 中，我们定义了四类交叉生态情境 `EcoRegime`（`solitaryForage`、`threatEvade`、`symmetricShare`、`vulnerableCare`）与四类快速行为模式 `AffectMode`（`calmForage`、`cautiousFlee`、`reciprocalTrust`、`caringProtect`），接合 `Becoming.Kernel.Enriched` 与 `GenerativeViability.Core` 证明：

- **交叉情境拒斥语境无关一维全序（`E1.1` `scalar_valence_insufficient_for_crossed_regimes`，`[]`）：** 对任意**单一语境无关全序关系** `le : AffectMode → AffectMode → Prop`，均不可能在全部 `EcoRegime` 上同时向上保持活存（由 `threatEvade` 与 `symmetricShare` 的交叉活度调用 `total_refutes_crossed_relations` 证毕）。*精确边界提示：*该定理排斥的是跨情境固定不变的 1D 行为排序；一个显式以语境为自变量的二元标量函数 $U(c, a) \in \{0, 1\}$ 依然可以逐项表征该有限 `4 × 4` 表。
- **互补模式拒斥配单调上闭证书的标量（`E1.2` `complementary_affect_pair_refutes_monotone_scalar`，`[]`）：** 对防御模式 `cautiousFlee` 与互惠模式 `reciprocalTrust` 的互补共存关系 `complementaryModeViab`，不存在任何标量打分 $J : \text{AffectMode} \to V$ 配**单调上闭二元证书** `Cert` 同时满足健全与完备（调用 `monotone_scalar_collapse`）。
- **有限代谢预算下的模式库甜点三明治见证（`E1.3` `affective_mode_bank_sweet_spot`，`[]`）：** 在 `4` 微态 `EcoState`、安全底线 `floor = 1`、代谢上限 `R_max = 4` 且界面维持成本等于模式数 `classCount` 的显式有限装置中，定理**同时导出四项结论**：
  1. `1`-模麻木（`apathyPartition`）因跨纤维最坏错配惩罚超界失败；
  2. `4`-态全量精算（`fullDelibPartition`）因 `floor + ifaceDraw = 1 + 4 > 4` 代谢超支失败；
  3. 严格居中的 `2`-模情绪划分（`affectBankPartition`）显式满足总负担约束 `ExtLe (extAdd (.fin 1) (worstTotalBurden ... affectBankPartition)) (.fin 4)`（即 `1 + 1 + 2 = 4 ≤ 4`）；
  4. 划分基数严格满足：
     $$1 = \mathrm{classCount}(\text{apathy}) < \mathrm{classCount}(\text{affectBank}) < \mathrm{classCount}(\text{fullDelib}) = 4.$$

**精确范围边界：** 这三条零公理定理刻画的是受限一维标量类与特定有限代谢装置的精确数学切口，并未在形式上证明“所有具身生物必然采用情感模式”或该 `2`-模划分自身即构成 `Gfp` 路由器；对生物情绪与 AI 架构的推广均归入 **Stratum 2 可证伪假说**（§3、§5、§7.1）。

### 2.2 竞速时钟、早期抑制暂停（`止`）与观察分解 `Gfp` 路由（`E2.1`–`E2.4`）

- **三期限竞速时钟（`E2.1` `affective_competing_clocks_exact_iff`，`[]`）：** 接合 `reflective_competing_clocks_iff`：在满足良性孪生正常性（nominal soundness on benign twins）的前提下，存在逃脱一切允许扰动的因果切换策略，当且仅当 $\tau_{\text{detect}} + \tau_{\text{switch}} < \min(\tau_{\text{deplete}}, \min(\tau_{\text{lockout}}, \tau_{\text{self\_blind}}))$。
- **事后叙事同轨崩塌 vs. 早期抑制暂停 `止` 救活临界储备（`E2.2` `inhibitory_affect_pause_rescues_where_reflex_crashes`，`[]`）：** 在显式前提 `0 < floor`、`0 < dFast`、`2 ≤ lag`、`dHold < dFast` 及可持续安全补给 `dSafe ≤ renew` 下接合 `GenerativeViability.HoldBeforeSteering`：缺乏向下门控权的事后叙事（`epiphenomenalNarrativeOrbit`）在每一刻于模式与储备坐标上与无反思反射惯性完全一致（另带独立叙事坐标 `narr = t`）并在有限步内耗竭归零；反之，早期低耗抑制暂停（`止`）严格压低所需转向储备，并在临界初值 `resCrit` 上保住永恒 `Viability.Kernel`，而直接不暂停反射在同初值上跌破 `floor`。
- **无原始状态旁路的观察分解路由器保 `Gfp` 与粗码致盲（`E2.3` `affect_router_preserves_gfp_core`、`E2.4` `coarse_affect_blinds_viability_core`，`[]`）：** 结构体 `AffectRouter` 仅含观察编码 `encode : S → Code` 与纯代码行动选择 `act : Code → A`（**完全不接收原始状态 `s : S`**），而外部世界转移 `worldNext : S → A → S` 作为参数传入 `routerOrbit`（单步 `worldNext s (R.act (R.encode s))`）。在初始态位于 `ViabCore := Gfp(Safe ∧ Box Step)` 且编码行动满足合法性 `hAdmissible` 的前提下，路由轨道永恒居于 `ViabCore`（`E2.3`）；反之，只要 `encode` 把一个核内态与一个核外态压成同一情绪码，便不存在对该码封闭且**同时健全又完备**的存续证书（`E2.4`，调用 `agree_refutes_closed_cert`）。

### 2.3 同一状态与显式成本上的“活内疚 vs. 被动疏忽 vs. 毒羞耻主动闭口”三分分离（`E3.1`–`E3.4`）

为严格区分“行动修复”“被动不修”与“主动排斥并关闭信息通道”，`AffectiveAttractorsCore` §3 在共享状态 `AffectiveValenceState := { intact : Bool, portOpen : Bool, res : Nat }` 与显式参数 `repairCost : Nat`、`drainStep : Nat` 上定义传感端口信号 `correctiveCue s := s.portOpen && !s.intact`，并给出三类清晰分离的转移模式 `AffectiveCueMode`：

1. **`liveGuilt`（活内疚 / 行动靶向修复）：** 收到准确纠偏信号且 `floor + repairCost ≤ r` 时，**实际支付 `repairCost`** 修正失配恢复 `intact := true`，并**保持 `portOpen = true`**。**`E3.1` `live_guilt_pullback_stays_viable_and_open`**（`[]`）证明其在失配初态 `⟨false, true, r⟩` 上永恒居于 `Viability.Kernel`、永久保持 `portOpen = true`（独立合取项）并保住对 `intactViableTarget`（`intact = true ∧ floor ≤ res`）的 `OpenFuture`。
2. **`passiveNeglect`（被动疏忽 / 仅放任不修，不闭口）：** 同样面对失配却不执行修复，虽在一切步上仍保留 `portOpen = true` 与 `correctiveCue = true`，但在 `0 < drainStep`、`0 < floor` 下储备持续扣减直至归零。
3. **`activeImmuneReject`（毒羞耻 / 主动免疫排斥闭口）：** 在接收到同一准确纠偏信号时，**主动将传感端口翻闭为 `portOpen := false`**，使一切后续步 `k + 1` 上 `portOpen = false` 且 `correctiveCue = false`（彻底消音），同时失配损耗持续扣减储备。**`E3.2` `toxic_shame_immune_rejection_drains_to_zero`**（`[]`）在显式正性前提 **`0 < drainStep` 与 `0 < floor`** 下证明其每步闭口消音、于第 `r + 1` 步储备归零（`< floor`），并双双击穿 `Viability.Kernel` 与 `OpenFuture`（缺 `0 < drainStep` 则储备不减，缺 `0 < floor` 则 `0` 仍满足底线）。
4. **`E3.3` `guilt_vs_toxic_shame_exact_separation`**（`[]`）在 `0 < floor`、`0 < drainStep` 与 `floor + repairCost ≤ r` 下，于同一失配初态 `⟨false, true, r⟩` 与同一可分辨纠偏信号上将上述**三分机制**精确分离：`liveGuilt`（付费修复＋端口常开＋永恒 `Viability.Kernel ∧ OpenFuture`）≠ `passiveNeglect`（端口仍开但耗竭归零）≠ `activeImmuneReject`（主动关闭端口消音并于第 `r + 1` 步归零）。
5. **`E3.4` `toxic_shame_self_blinding_rewrite_wall`**（`[]`）另接合独立的自蔽重写过程 `activeSelfBlindingLoop`（`active_self_blinding_rewrite_witness`），证明在具体双轨初态 `(2, 5)` 与 `(2, 3)` 上，$t = 0$ 原先可辨的观测经重写擦除第二分量后，在一切 $t \ge 1$ 上两条演化轨道的**二元配对观测永久相等**（例如 $t = 1$ 时同为 `(3, 0)`），且击碎一切对 `obs₁` 封闭的 3 步存亡健全完备证书。

### 2.4 代理成瘾锁死、`止戈` 三分、偏私共情壁垒与双防火墙（`E4.1`–`E6.3`）

- **代理成瘾锁死 vs. 损耗回耦解锁（`E4.1` `affective_proxy_addiction_locks_outliving_loss`，`[]`）：** 接合 `Becoming.ClosedCapture.{lock_outlives_loss, turned_by_loss}`：在**初态已处于 `Locked`**、目标满足向上闭合且更新仅读偏好份额（`ReadsShare` + `Raises`）而未读底层损耗以 $\ge 1$/步累积（`Accrues`）时，循环恒锁且损耗 $\ge b + t$；反之，若存在越过阈值 `N` 即转向的损耗响应更新 `hLoss`，且在某满足 `N ≤ b + r` 的时刻发生**实际定时读步**（`reads r = true`），则第 `r + 1` 步解除锁定。
- **冲突情绪三分分离（`E4.2` `affective_conflict_three_way_zhige_separation`，`[]`）：** 接合 `OverlappingBoundaries.stopping_conflict_three_way_separation_l1`，在**分立命名的形式过程**上严格分离：无条件单向让步轨道 `sharedOrbitUncond` 在显式期限内**跌破正底线**（`< floor`）、冷酷触发狂怒（`grimTriggerWar`）永久关闭 `OpenFuture .peace`，以及 `SharedPoolProcess (careFieldStep ...)` 守住储备 `Viability.Kernel` 且分立重开过程 `zhigeReopeningProcess` 保住 `OpenFuture .peace`。
- **偏私共情壁垒 vs. 冷漠中立壁垒 vs. 全覆盖破界扩充（`E5.1`–`E5.3`，`[]`）：**
  - `E5.1` `parochial_empathy_lacks_unrestricted` 在二群体模型（`inGroup | outGroup`）中构造出每组对内均有局部活体关切（`SubTrue` 沿 `parochialRel` 成立）、却严格破坏 `StandpointInvariant` 与 `Unrestricted` 并满足 `Rival` 的具体反例（说明局部 `SubTrue` 不推 `StandpointInvariant`）；
  - `E5.2` `cold_neutrality_lacks_care` 证明零关切冷漠（`sig := False`）按构造空洞满足 `StandpointInvariant`，却严格不满足 `Unrestricted`；
  - `E5.3` `empathy_widening_via_standpoint_invariant` 接合 `Becoming.Boundaries` 与 `Downstream.one_way`：在显式**全形态因果覆盖**（`∀ x, ∃ c, ...`）与沿 `rel` 的 `SubTrue` 前提下，破除群体画界等价于立场不变（`BoundaryInvariant ↔ StandpointInvariant`），**且立场不变（`StandpointInvariant`）充分推出 `Unrestricted`**（形式充分条件，并非宣称人类心理必须具备特定主观痛感）；并列之 `Downstream.one_way` 则证明裸单向因果力学允许上游永续自足的同时永久熄灭下游。
- **双防火墙与 L1 总纲（`E6.1`–`E6.3`，`[]`）：**
  - `E6.1`（防火墙一，`PremiseRecognition`）：对任意指定有限视界 `T` 与健全上游监视器，特定锥体装置上均存在前 `0..T` 步完全一致的 `trGood` 与 `trBad`，使 `trGood` 守约、`trBad` 于 $T + 1 + k$ 崩塌，而健全监视器在一切 $t \le T$ 上恒报 `.u`；
  - `E6.2`（防火墙二，`ParamIndep.not_entails`）：凡满足**（1）参数无关 `ParamIndep law`、（2）可满足见证 `law d v`、（3）存在反例赋值 `hCounter : ¬ Target v₀`** 三前提者，该动力学规律永不逻辑蕴涵 `Target`（缺 `hCounter` 则恒真目标 `fun _ => True` 反被平凡蕴涵）；
  - `E6.3`（L1 总纲）：将甜点计数及中档总负担 `≤ 4`、三分内疚／疏忽／毒羞耻分离、`activeSelfBlindingLoop` 自蔽壁垒、偏私与冷漠反例、防火墙一以及防火墙二（应用于 `parochialCareSig`）统一收束于同一零公理定理。

### 2.5 连续 L2 相变四支柱（`AffectiveAttractorsPhaseTransitions.lean`，`E7.1`–`E8.5`，`Std 3`）

`AffectiveAttractorsPhaseTransitions.lean` 机器证明了四组定量相变律：

1. **信任／创伤双稳态滞后（`E7.1` `affective_bistable_trust_hysteresis`、`E7.2` `concrete_trust_hysteresis_witness`）：** 接合 `OpenConcern.ReplicatorThresholds.bistable_hysteresis_basin_kept_after_parameter_return`，构造温和体制 `benignTrustRegime`（临界点 $x^\star_{\text{benign}} = 1/3$）与冲击体制 `shockedTrustRegime`（临界点 $x^\star_{\text{shock}} = 2/3$）及初态 $x_{\text{init}} = 1/2 \in (1/3, 2/3)$：
   - 始于 $x_{\text{init}} = 1/2$：无冲击时收敛至 `1`；经有限步冲击 $T_{\text{shock}}$ 压低至 $x_{\text{mid}} < 1/3$ 后，**即便外部参数 100% 复原为温和体制**，系统仍永恒锁入低信 `Viability.Kernel` 并趋向 `0`；
   - 对称地，**同样始于 $x_{\text{init}} = 1/2$**，先经有限步温和窗口 $T_{\text{repair}}$ 抬升至 $> 2/3$ 后，再遇严苛体制亦保持韧性收敛至 `1`。（*严格区分：*从**已困低盆**反身爬出需外加双边修复脉冲，见 §6 实验室 A3a，而非 `E7.1` 第二条由 `x_init` 出发的存在轨。）
2. **双边愤怒升级 $k_1 k_2 > 1$ vs. 阻尼 `止`、饱和死区 `zhigePush` 与宽恕重开分岔（`E7.3` `affective_escalation_vs_damped_zhige_dichotomy`、`E7.4` `forgiving_reconciliation_ppe_bifurcation`）：**
   - `E7.3` 在非零初扰 `p₀ ≠ (0, 0)`、正权重与初态盒域／储能界前提下接合 `OperationalSpace.Willems` 与 `OverlappingBoundaries.StoppingConflictDynamics`：无阻尼互激 $k_1 k_2 > 1$ 于 $2k$ 步逃出任意正权子水平集 $R$；引入抑制阻尼使 $(1 - \mu_1)k_1 (1 - \mu_2)k_2 \le 1$ 恢复永恒 `Viability.Kernel`；且即便原始 $k_1 k_2 > 1$，饱和死区响应 `zhigePush` **同时显式导出三项性质**：盒域 $[-{\rm cap}_1, {\rm cap}_1] \times [-{\rm cap}_2, {\rm cap}_2]$ 永恒不变、死区内严格静止（$|x| \le \tau \implies \text{zhigePush} = 0$）、以及对第一方响应在 $|x| > \tau_1$ 且满足 `deter ≤ k₁ * |x|` 与 `deter ≤ cap₁` 时给出有界威慑 `deter ≤ |zhigePush cap₁ τ₁ k₁ x|`（允许 `cap₁ = 0`，故仅越过死区本身不保证正威慑）。
   - `E7.4` 在**独立重复博弈** `GuardedCommons2Spec`（与 `E4.2` 物理和平可达过程分立）中证明：满足 $g \le \delta(1 - \gamma)$ 时，合作 `(1, 1)`、1 步宽恕重开 `zhigeHoldVec = (δ, δ)` 与全背叛 `(0, 0)` **三者同时属于**无守门人自生均衡集 `SelfGenSet 1`，且定理显式导出了**宽恕重开收益 `zhigeHoldVec`** 的公共完美均衡（PPE）策略与值见证。
3. **创伤／教条僵化（$\lambda = 1$）vs. 残差透传几何跟踪管与 `PassThrough` 不充分反例（`E7.5`、`E8.1`、`E8.2`）：**
   对实值评估更新 $\theta_{t+1} = \theta_t + \eta(1 - \lambda)(w_t - \theta_t)$：
   - 当 $\lambda = 1$ 且世界呈正线性漂移 $\Delta > 0$，评估永久冻结于 $\theta_0$ 且误差精确发散 $|\theta_t - w_t| = t \cdot \Delta$（`E7.5`）；
   - 凡满足 $\lambda < 1$、$0 < \eta$、$\eta(1 - \lambda) \le 1$ 与有界步漂移 $|w_{t+1} - w_t| \le \Delta$，令收缩率 $\rho = 1 - \eta(1 - \lambda) \in [0, 1)$，对一切 $t \in \mathbb{N}$ 成立：
     $$|\theta_t - w_t| \le \rho^t |\theta_0 - w_0| + \frac{\Delta}{\eta(1 - \lambda)},$$
     且在**初始误差亦落入管内**（$|\theta_0 - w_0| \le R_{\text{track}}$）及 $\Delta / (\eta(1 - \lambda)) \le R_{\text{track}}$ 时，永恒保持半径 $R_{\text{track}}$ 的不变跟踪管（`E8.1`）；
   - `E8.2` 将上述发散／跟踪二分**直接合取 `PassThrough.passthrough_preserves_dist_yet_unaligned_ignores`**——一个恒等栈配常值观测的具体反例，证明即便底层底范数分辨度完整保持 `= 1`，若上层选择器无视之仍不存在一致保活策略（确立满分辨度的**不充分性**，不声称一般残差架构的必然性定理）。
4. **具象信道主动探针分离、单起点条件零假设 Ville 界与 L2 精选总纲（`E8.3`–`E8.5`）：**
   - `E8.3`（无内置资源预算的具象信道见证）接合 `ConstructiveSynthesis.WaldChernoff`：被动信道 `maxActionKL = 0` 且对一切序贯检验恒有 $\alpha_T + \beta_T = 1$；1 步主动探针获严格正 KL 分离、$\alpha_1 = \beta_1 = 1/4$ 且贴合期望停时界 `1`；
   - `E8.4` 接合 `ConstructiveSynthesis.Ville`：在条件零假设 $\forall h,\, (K\, h).w\,\text{true} \le p_0$ 下，**单起点** Jeffreys/KT e-过程在一切有限离散树视界 $T$ 上把误报概率一致压在 $\le \alpha$（§6 实验室则进一步测试正则先验变点混合扩展）；
   - `E8.5` 汇集上述四节中的精选具象见证（`1/3` 与 `2/3` 临界点、`μ = 1/2` 稳定与 `zhigePush` 盒域不变、`λ = 1` vs. `λ = 1/2` 跟踪、被动 vs. 主动 KL 符号；并非把四节耦合为单一联合动力学系统）。

---

## 3. 情绪与行为吸引子的六族动力学映射假说（Stratum 2 · 假说 M）

从本节起进入 **Stratum 2（待实证检验的跨学科科学假说）**。受 §2 形式切口的启发但不将其混同为生物必然性，本文提出可被推翻的**情绪与行为吸引子动力学映射假说 M（Affective Attractor Mapping Hypothesis M）**：

> ### 假说 M（情绪作为多维认知对齐的活二元动力学路由层）
> 在具备中枢神经系统、内感受稳态反馈与重复社会生态的动物与人类中，反复出现的情绪状态与行为模式**并非**与“道德／生存对齐”分离的噪声，也**并非**彼此孤立的 1-to-1 刚性脑区指纹；我们假说它们在功能上构成一组**情境—状态耦合的低功耗动力学路由接口与吸引子盆地切换器**，其健康运作与失调崩塌系统性地沿两条正交动力学轴分化：
> 1. **因果透传保真度（Pass-Through Fidelity，$1 - \lambda$ 及纠偏靶向）**：情绪效价是否仍与底层物理／他者储备损耗保持可重校耦合，并在纠偏信号到达时指向可修正动作偏差而非关闭信息端口；
> 2. **环路阻尼与退阶余裕（Loop Damping $\mu$ & Off-Ramp Headroom）**：高唤醒防卫／冲突／探索情绪是否保有早期抑制暂停、饱和上界与可撤回和解坡道，而不陷入跨伙伴互激增益 $> 1$、滞后死盆或无预算自耗。

### 3.1 反循环操作原则（先于结局界定结构变量）

为防止“看到什么情绪都事后解释成某个吸引子”的循环陷阱（Rule 2），假说 M 强制要求所有经验检验在观测行为结局**之前**，用**独立于日常情绪命名**的四项可操作结构变量预先标定任务与干预：
1. **情境交叉度（Crossed-Demand Index）**：任务中不同子情境对同一行动变量的收益／存续方向是否严格反转；
2. **独立操控的效价归因框架（Randomized Attribution Framing）**：由实验随机分配并经独立操控检验（而非由事后回避行为反推）的行动聚焦 vs. 身份威胁反馈，且客观误差信息量与任务奖惩完全等值；
3. **外生扰动识别的双边跨伙伴响应增益乘积（Exogenously Identified Dyadic Cross-Gain $\hat{\gamma}_{A\leftarrow B}\hat{\gamma}_{B\leftarrow A}$）**：通过在独立标定轮注入随机有界外生微扰（而非仅做被动耦合序列自回归）测得的一阶跨伙伴响应斜率乘积，与结局测试轮严格分离；
4. **独立界定的生态共存半径与探测余裕**：仅由重复共现、退出成本、非行为互赖与对称易损性预先界定共存半径，由实验操控的资源储备／时间成本比预先界定探测余裕。

六大情绪与行为吸引子族（储备早警、边界止戈、信任内疚滞后、痛痒关切半径、玩耍好奇探针、代理成瘾自蔽）的**活态 vs. 死锁态**对照及可视化相图已同步建档于双语总图 [`AFFECTIVE-ATTRACTORS.zh.md`](../../theories/becoming/topics/AFFECTIVE-ATTRACTORS.zh.md)（§1–§2）。

---

## 4. 与情感神经科学及比较行为学文献的正反对勘（Rule 2 诚实平衡）

下表严格区分**文献实际测得的经验端点（逐篇精确归属）**、**本文对假说 M 的 Stratum 2 结构解读**，以及**必须并列保留的反面证据或竞争解释**：

| 文献领域与代表研究 | 文献实际测得的经验端点（精确逐篇归属） | 本文对假说 M 的结构解读（Stratum 2 假说） | 必须并列保留的反面证据与竞争解释（Rule 2） |
|---|---|---|---|
| **体细胞标记与内感受推理**<br>Damasio (1994); Bechara et al. (1994, 1996, 1997); Maia & McClelland (2004); Seth (2013) | **Bechara et al. (1994, *Cognition*)** 首次在爱荷华博弈任务（IGT）中报告双侧 vmPFC 受损患者持续选高即时奖赏但长期净亏牌堆（**未测**皮肤电）；**Bechara et al. (1996, *Cerebral Cortex*)** 引入预期皮肤电反应（SCR）并报告 vmPFC 患者缺失预期 SCR；**Bechara et al. (1997, *Science*)** 进一步主张预期 SCR 先于显性策略知识出现；**Seth (2013)** 提出将情感体验建模为内感受预测加工的理论框架。 | 与 `E1.3`（有限预算快速路由）与 `E2.2`（缺乏向下门控的纯口头陈述无法止损）形成结构呼应，提示内感受信号可能是底层损耗穿透至快速决策的通道之一。 | **关键方法学修正（Maia & McClelland, 2004, *PNAS*）：** 直接复核 **Bechara et al. (1997)**，采用更精细结构化访谈发现健康受试者早于此前报告即具备显性策略知识。因此 IGT 不能被简化为“纯无意识情绪压倒显性推理”；经验检验须锁定紧时间压力与认知负荷下的跨情境切换比较（见预言 `F1`）。 |
| **皮层下行动环路 vs. 建构情绪理论**<br>Panksepp (1998); LeDoux (2012); Barrett (2017) | **Panksepp (1998)** 定位了哺乳动物皮层下电刺激可诱发趋避、防御、攻击、育幼与玩耍行为的保守环路；**LeDoux (2012)** 提出将威胁防御生存环路与皮层主观恐惧体验分离的理论框架；**Barrett (2017)** 综合神经影像元分析提出建构情绪理论，主张日常情绪范畴缺乏 1-to-1 刚性皮层指纹。 | 把 `AffectRouter` 视作“依托保守生存／内感受环路、随语境组建的低维模式切换器”是**本文的 Stratum 2 综合解读**，而非上述三位学者共享的既定共识；该解读拒绝僵化脑区本质论。 | LeDoux 的生存环路论与 Barrett 的建构论本身具有不同解释机制；严禁把 `AffectMode` 的四个形式构造子当成大脑硬连线的四种模块，真实神经表征存在高度简并性（degeneracy）。 |
| **内疚 vs. 羞耻与修复可能性调节**<br>Tangney, Stuewig & Mashek (2007); Leach & Cidam (2015, *JPSP*) | **Tangney et al. (2007)** 综述多项相关性与实验研究指出：聚焦于具体失当行为的内疚倾向与共情、主动修复正相关，而聚焦于整体自我否定的羞耻倾向更常与防御回避、外归因及敌意正相关。 | 与本文三分定理 **`E3.3`**（行动修复 `liveGuilt` vs. 被动疏忽 vs. 主动闭口 `activeImmuneReject`）形成可检验对照：负效价若转向关闭纠偏端口，即触发损耗链。 | **实质性竞争调节证据（Leach & Cidam, 2015, *JPSP* 元分析）：** 整体自我评价**并不按定义等同于信息源拒收**；当受试者感知到失误具有**高修复可能性（repairability）**时，羞耻亦可驱动建设性趋近而非防御回避；另叠加跨文化语义差异（中文古典“羞恶”含行动纠偏）。因此 `F2` 必须显式纳入修复可能性调节臂。 |
| **冲突后和解 vs. 联盟强迫与雄性攻击**<br>de Waal (2000, *Science*); Nowak & Sigmund (1992); Connor et al. (2022); Mouginot et al. (2024) | **de Waal (2000)** 重点汇总灵长类（并简述斑鬣狗、海豚、山羊等哺乳动物）冲突后向高价值伙伴靠近安抚的和解现象；**Nowak & Sigmund (1992, *Nature*)** 是**群体演化博弈数学模型**（非动物田野观察），展示噪声重复博弈中宽恕策略的涌现优势；**Connor et al. (2022, *PNAS*)** 区分鲨鱼湾雄性海豚攻击性维系的一阶配对与提升配偶获取的高阶跨群联盟；**Mouginot et al. (2024, *Current Biology*)** 按攻击频率、目标性别与强度报告野生雄性倭黑猩猩雄—雄攻击频率高于黑猩猩。 | de Waal (2000) 为“可撤回退阶坡道”提供经验线索；Nowak & Sigmund (1992) 为 `E7.4` 1 步宽恕重开提供**博弈论模型类比**（而非对 `E7.4` 的实证验证）。 | **严守防火墙一：** Connor et al. (2022) 与 Mouginot et al. (2024) 均**未**测量偏私共情或 PPE 成员身份，绝不能宣称其“直接证实 `E5.1`/`E7.4`”；它们提供的关键经验警示是——社会性动物演化中**合作安抚与联盟强迫、高频率攻击真实并存**，直接否决“社会情绪天然纯善”的浪漫本质论。 |
| **社会玩耍与元信号**<br>Bekoff (2001) | **Bekoff (2001)** 描述犬科动物在社会玩耍中使用“玩耍鞠躬（play bow）”等元信号、自我让步与角色互换，据此提出公平／合作沟通的**信号假说**（未测量隐态环境漂移检出）。 | 激发本文关于“玩耍／好奇可在安全余裕内充当受控主动探针（`E8.3`）”及清晰非敌意边界信号的 Stratum 2 假说。 | 动物玩耍存在运动技能训练、等级演练、压力调节等多重竞争假说；将玩耍读作“预算内主动探针”必须与等信息非玩耍对照及预算操控正面对决（见预言 `F5`）。 |

---

## 5. 六项可证伪的神经—行为检验路线（`F1–F6`）

针对情绪动力学假说易流于哲学阐释的弱点，以下 6 项预言均给出**先验操作化、严格竞争对照臂、以及带具体数值等价界限（TOST / 效应量阈值）的直接证伪条件**（按预注册检验标准，仅“未达显著”不足以建立等价，等价须通过预设双单侧检验 TOST 界限判定）：

### 预言 `F1`（交叉生态需求＋时间压力下的多模切换路由 vs. 单调标量评估）
- **实验设计：** 构建受控交叉需求多回合任务（四类交错情境对同一连续行动变量呈反转最优方向），在三组约束下测量受试者存活率与行为／神经切换动力学：（a）充裕时间基线；（b）紧时间压力（逼近响应时限）；（c）双任务认知负荷。为 1D 单调效用模型与多模态情境切换模型（如 rSLDS / HMM 切换策略）提供**完全相同的可观测语境输入特征与同等模型复杂度惩罚**（交叉验证留出对数似然 / BIC），并测量多通道脑电／fMRI 在情境边界处的跨状态子空间跃迁（不以 1D 线性解码器的存在与否误判控制器维度，因 1D 解码器亦可从多维控制器读出输出）。
- **明确证伪条件：** 若在交叉需求与紧时间压力下，等特征 1D 单调效用模型的留出预测对数损失在预设等价界限内（TOST $|\Delta\text{log-loss}| \le 0.02\text{ nats/trial}$ 或存活率配对效应 $|d| \le 0.20$）等于或优于多模态切换模型，且神经群活动在跨情境边界处不出现相对等难度非交叉对照更高的状态跃迁幅度（$|d| \le 0.20$），则假说 M 关于多模切换优势的经验分支被直接证伪。

### 预言 `F2`（行动聚焦内疚 vs. 自我威胁羞耻在纠偏信息门控上的因果分离，含修复可能性调节）
- **实验设计：** 在重复合作—失误范式中，保持**客观误差比特量与任务奖惩完全等值**（事前信息等价检验），采用 **2 × 2 随机因子设计**：（1）反馈框架（随机分配指向可修改具体动作 vs. 指向整体身份／地位贬低，配独立于结局的操控检验问卷核验归因靶点，**绝不以事后回避反推情绪分类**）；（2）客观修复可能性（高修复可能 vs. 低修复可能，直接检验 Leach & Cidam 2015 竞争调节）。主要终点为事前规定的后续纠偏线索主动查看率、信息回避率及背侧前扣带回／前脑岛纠偏预测误差（PE）神经编码增益对比。
- **明确证伪条件：** 若在通过信息等价检验与独立操控检验的前提下，即使在随机操控的**低修复可能**条件中，自我威胁框架相对行动聚焦框架在预设等价界限内（TOST $|d| \le 0.20$）既不提高客观纠偏信息回避率，也不降低预指定纠偏 PE 神经编码增益（或高／低修复可能交互效应消失且低修复可能下无分离），则 `E3.3` 对人类“行动修复 vs. 端口回避／排斥”的经验对应被直接证伪。

### 预言 `F3`（双边信任／失信的滞后回线 vs. 理性慢贝叶斯更新控制）
- **实验设计：** 在重复信任博弈中，预设**冲击充分门槛**（冲击期信任／合作率跌破 $x_{\text{low}} \le 0.25$）与**固定恢复视界**（参数复原后 $H_{\text{rec}} = 40$ 回合），比较三组：（a）温和基线组；（b）温和 → 背叛冲击 → **经可核验透明机制 100% 复原至完全相同温和参数**（公开披露参数重置且无隐状态切换概率，并设“同等温和参数下的慢贝叶斯基线模拟／新伙伴重置对照臂”以剥离单纯贝叶斯后验惯性）；（c）同等透明复原 + 有限回合额外双边修补／担保窗口。
- **明确证伪条件：** 若达到冲击门槛并经透明参数复原后，受试者在固定恢复视界 $H_{\text{rec}} = 40$ 内的合作轨迹回弹至温和基线或与无双稳态慢贝叶斯更新模型预测等价（滞后残差 $< 0.10$ 且 TOST $|d| \le 0.20$），且额外修补窗口相对单纯透明复原无超出 $|d| \le 0.20$ 的额外抬升，则 `E7.1`–`E7.2` 的双稳态信任滞后预言被直接证伪。

### 预言 `F4`（外生识别的跨伙伴响应增益乘积 $\hat{\gamma}_{A\leftarrow B}\hat{\gamma}_{B\leftarrow A}$ 与“暂停 × 边界信号” 2×2 解耦）
- **实验设计：** 在双人实时竞争—协商任务中，首先于**独立标定轮**向双方随机注入有界外生微扰（消除被动耦合序列的同时方程内生性），分别估计跨伙伴响应斜率 $\hat{\gamma}_{A\leftarrow B}$ 与 $\hat{\gamma}_{B\leftarrow A}$ 及其乘积；随后在独立的**结局测试轮**实施 **2 × 2 因子随机干预**：（1）强制低耗抑制暂停 `止`（有 vs. 无，控制总时间与疲劳）；（2）清晰可核验的防御边界／退阶信号（有 vs. 无）。主要终点为冲突失控率与冲后合作恢复率。（*注：*此处检验物理／唤醒增益阈值与 `E2.2`/`E7.3`，不把生理增益混同为重复博弈 PPE 参数 `E7.4`。）
- **明确证伪条件：** 若独立标定的跨伙伴增益乘积跨过临界区（$\hat{\gamma}_{A\leftarrow B}\hat{\gamma}_{B\leftarrow A} > 1$ vs. $< 0.8$）无法预测结局轮冲突升级概率（$\text{AUC} \le 0.55$ 或 $|d| \le 0.20$），或 2×2 干预中抑制暂停与清晰边界信号在等价界限内（$|\Delta\text{失控率}| \le 5\%$ 且 $|d| \le 0.20$）均无降级效应，则冲突相变对应被直接证伪。

### 预言 `F5`（独立分类玩耍／好奇在等信息与等储备可见对照下的主动探针功能）
- **实验设计：** 在动物或人类隐态环境漂移任务（被动观测在漂移前后刻意维持 `TV = 0`）中：（1）在任务外对玩耍／探索行为做**独立行为学分类**（不以任务内探索反推）；（2）设置**等信息、等储备可见的非玩耍查询对照臂**——非玩耍查询臂拥有与玩耍臂**完全相同的隐态信息获取机会、完全相同的实时储备读数以及在紧绷储备下自由暂停查询的同等权限**（消除信息垄断与预算感知不对等）；（3）**随机操控资源余裕**（充裕储备 vs. 紧绷接近底线），在两种随机余裕条件下均正面对照“玩耍／好奇臂 vs. 等储备感知非玩耍查询臂”，另设固定查询臂与无探针基线。主要决定性终点为：（a）储备门控探测斜率 $\partial P(\text{probe})/\partial\text{reserve} > 0$（随余裕逼近底线自适应缩减）；（b）在充裕与紧绷两种余裕下，正面对照“玩耍／好奇臂 vs. 等储备感知非玩耍查询臂”的隐态变点检出延迟、边界校准表现与净存活率。
- **明确证伪条件：** 若在随机余裕操控下，（a）玩耍／好奇频率不随储备逼近底线呈现显著自适应下调（TOST 标准化斜率 $|\beta| \le 0.15$），则一般预算受控探针对应被证伪；进一步地，若（b）在两种余裕条件下正面对照**等储备感知非玩耍查询臂**时，玩耍／好奇臂既无更优的检出延迟／校准表现、亦无超出 TOST $|d| \le 0.20$ 的净存活优势，则“**玩耍／好奇特有**的预算受控探针优势”被直接证伪（仅保留“自适应预算感知探针优于固定／无探针查询”的通用机制）。

### 预言 `F6`（痛痒耦合 × 群体边界去蔽的双因子 2×2 交互分离）
- **实验设计：** 在高内群体认同且含真实个人成本的资源分配／痛觉共情范式中，实施与证伪条件严格匹配的 **2 × 2 因子随机设计**：（1）**群体边界框架**（凸显内外群体对立 vs. 共同因果互赖去界框架）；（2）**情感—内感受耦合操控**（完整共情通道 vs. 实验性情感钝化／认知情绪抽离臂——明确注记：人类实验钝化是 Stratum 2 耦合衰减操控，并非逻辑上的 `sig := False`）。主要终点为愿意支付真实成本救助外群体的比例及事前测得的内感受痛痒共振与外群体救助的交互项。
- **明确证伪条件：** 若（a）高内群体痛痒共振本身即可在边界凸显条件下线性预测同等强度的外群体真实成本救助（跨边界衰减效应在 TOST $|d| \le 0.20$ 内消失），或（b）实验性情感钝化联合去界框架仍能维持与完整情感耦合＋去界臂等价的高成本救助意愿（TOST $|d| \le 0.20$），则 `E5.1`–`E5.3` 启发的“活体痛痒 × 破界立场不变”双因子交互假说被直接证伪。

**公开盲测先行对照（`EMP1-E3` `0/5 DEFEATED` vs. `EV18` `4/4 PASS`）：** 在上述 `F1–F6` 前瞻人类干预启动前，仓库已先行完成两项单次锁定盲测并原样留存胜负。（1）[`EMP1-E3`](../../experiments/emp1-e3-neuro-public-blind/RESULTS.md) 在公开人类神经—行为数据上遭遇 **`0/5 PASS`、`5/5 DEFEATED`**：在汉堡恐惧消退皮肤电数据集（Zenodo `5648055`，`N = 61`）上，复发期与晚期消退之差未见正向反弹（`mean(REIN[1..2] - EX[8..9]) = -0.056497`，`p = 0.6453`），双轨模型盲测误差（`RMSE = 1.139265`）输给单轨 Rescorla–Wagner（`1.123245`）与单轨滞后模型（`1.130287`）；在 `Adalearn_Pupil`（`N = 28`）上，瞳孔扩张与意外不确定性的留出相关呈负值（`r = -0.0520`，单侧 `r > 0` 检验 **`p = 0.9988`**）。这说明双轨滞后与瞳孔探针并不能在未经结构分离的被动公开数据集上自动获胜，必须在 `F1–F6` 中严格按操控与时间窗重检。（2）作为实证对比，湿实验单次盲测 [`EV18`](../../experiments/ev18-obligate-mutualism/RESULTS.md)（Zenodo `14992670` `ΔmetA + ΔilvD` 专性互养大肠杆菌，`168` 份 SHA-256 锁定文件）取得 **`4/4 PASS`**（在等盐度／PNP 胁迫下原养型野生对照谱系崩塌 `0%`，而专性互养共培养崩塌 `52.08%` 与 `100%`，并实测 `12` 个平均光密度尚安全而个体谱系已大面积崩塌的 `FiberSplit` 层；单次范围边界下仍锁定 `NEVER_CERTIFIED_BY_FINITE_LOGS`）。

---

## 6. 预注册计算压力实验室证据与事后归因诊断（`affective-attractors-lab`）

在真实神经—行为学实验开展之前，我们先在受控合成动力学引擎上检验上述形式机制与四面失效壁垒的定量行为（[`experiments/affective-attractors-lab/`](../../experiments/affective-attractors-lab/RESULTS.md)）。实验室严格遵守**先提交冻结 `FREEZE-SPEC.json` 与四份核心源码哈希、再运行全新不重叠 CRN 留出种子（`N = 80`/臂，每轮 `1,360` 幕）**的预注册纪律，全部历史轮次与冻结源码原样保留、零事后修改。

### 6.1 完整实验时序与首轮 `v1.1.0` 留档（`7/10` 吻合）
- **历史 `v1.0.0` 注记：** 初始冻结 `90758b9ec5` 在调用 `tools/daoli.py audit-trajectory` JSON 适配器时因缺失盲区字段立即中止，未产出任何留出结果。
- **历史首轮 `v1.1.0`（freeze `ab868f42b2` → 结果 `cac51d120d`，留出种子 `81101..84180`，[`RESULTS-v1.1-historical.md`](../../experiments/affective-attractors-lab/RESULTS-v1.1-historical.md)）：** 吻合 **`7/10`** 判据（含软件防火墙合约 `H-A4-3`），原样暴露了三项重要机制细则：
  1. **短时窗缓冲掩盖负漂移（`H-A1-1`）：** 在 `T = 60` 步上，`AffectiveRouter4Mode`（`1.000`）以 `p = 5.96e-8` 击败 `ScalarUtility`（`0.6875`）与 `FullDeliberation`（`0.000`），但初值 `18.0` 吸收了 `ScalarUtility` 的负漂移使其尚未跌破 `0.25` 预设上限（精确漂移核算见 §6.3）；
  2. **低修复成本下的盲目维护与少数崩塌（`H-A2-2`）：** 当 `repair_cost = 0.40 < renewal_intact = 0.45`（`slip_prob = 0.18`）时，将 `cue_accuracy` 降至 `0.50` 仅引发 **`6/80`（`0.075`）** 次崩塌——既说明廉价高频误报尚可充当预防性自检，也表明 `repair_cost > renewal` 并非崩塌发生的绝对必要条件，但显著放大了误报损耗；
  3. **慢探测节拍下单起点 KT 的先验稀释（`H-A4-1`）：** 在 `probe_interval = 2, probe_cost = 0.25` 下，单起点 KT e-过程虽保持 `FPR = 0.000` 并击败 `PassiveAvoidant`（`69/80 = 0.8625` vs. `40/80 = 0.500`, `p = 3.73e-9`），但变点后检出止步于 `29/40 = 0.725`（低于 `0.75` 预设线）。

### 6.2 预注册修正轮 `v2.0.0`（`9/10` = `8/9` 行为／壁垒 + `1/1` 软件合约，`1` 项诚实 `UNEXPECTED` 原样保留）
在**全新不重叠留出种子（`81201..84280`）**上先行冻结提交 `v2.0.0`（freeze commit `2524346f68`，`FREEZE-SPEC.json` SHA-256 `aca837fb58e6c68e40064bf4428a5ffcb3292ed807a19da955896fff2d956201`，`6/6` `-O` 单元测试通过）：（i）A1 延长至 `T = 120`；（ii）A2 全四臂统一设为 `repair_cost = 1.15 > 0.45` 并将 `slip_prob` 由 `0.18` 调为 `0.14`；（iii）A4 同时将探测节拍由 `(2, 0.25)` 改为 `(1, 0.12)` 并将检测器升级为**正则先验变点 Ville 混合超鞅（proper-prior change-point Ville mixture supermartingale）** $M_n = \sum_{s=0}^{n-1} \pi(s) E_n^{(s)} + (1 - \sum_{s=0}^{n-1}\pi(s))$（$\pi(s) = \frac{1}{(s+1)(s+2)}$，严格满足 $\mathbb{E}_{H_0}[M_n] \le 1$；注：经典 Shiryaev–Roberts 采用非加权分支和 $\mathbb{E}_{H_0}[R_n] = n$，本文生产代码实现的是归一化正则先验 Ville 混合超鞅）。留出结果如下（[`RESULTS.md`](../../experiments/affective-attractors-lab/RESULTS.md)）：

| 判据 ID | 类型 | 留出判定 | 关键实测指标（`N = 80` CRN 种子/臂，`1,360` 幕） |
|---|---|---|---|
| `H-A1-1` | 正向分离 | **UNEXPECTED（诚实保留）** | `AffectiveRouter4Mode = 1.000` (`80/80`) vs. `FullDeliberation = 0.000` (`p = 1.65e-24`) vs. `ScalarUtility = 0.3875` (`31/80`，轮内配对 McNemar `p = 3.55e-15`；仍高于预设 `0.25` 线，不做任何事后调参) |
| `H-A1-2` | 失效壁垒 | **WALL_CONFIRMED_FAIL** | `WALL_A1_StaleAffectLag`（仅调高 `switch_lag = 1 → 6`）崩塌 **`1.000` (`80/80`)**，`p = 1.65e-24` |
| `H-A2-1` | 正向分离 | **PASS** | `LiveGuiltPullback = 1.000` vs. `ToxicShameImmuneReject = 0.000`（拒收率 `1.000`）与 `ProxyAddictionLoop = 0.000`（`t=0` 起无条件失配、第 `9` 步确定性崩塌、代理分 `22.0`），均 `p = 1.65e-24`（*注：*冻结 A2 检验的是修复 vs. 未修复损耗差异，不改写后续信号生成，故不区分 Lean `E3.3` 中的主动闭口与被动疏忽） |
| `H-A2-2` | 失效壁垒 | **WALL_CONFIRMED_FAIL** | 固定 `repair_cost = 1.15, slip_prob = 0.14` 将 `cue_accuracy` 由 `0.92` 降至 `0.50`：`WALL_A2_NoisyCueBlinded` 崩塌 **`0.900` (`72/80`)**，`p = 4.24e-22` |
| `H-A3-1` | 正向分离 | **PASS** | `A3a`（80 步有噪截断末端阈值）：`TrustTransientShockHysteresis` 困低信 `≤ 0.20` 达 **`1.000` (`x_end = 0.010`)** vs. `TrustBenignControl` (`0.000`, `x_end = 0.989`) 与外加双边修复窗口 `TrustRepairWindowEscape` 达 `≥ 0.80` **`1.000` (`x_end = 0.989`)**，均 `p = 1.65e-24` |
| `H-A3-2` | 正向分离 | **PASS** | `A3b`（物理阻尼／饱和稳定，非重复博弈重开）：`ZhigeDampedReopening` 存活 **`1.000`**（最大振幅 `0.45`）vs. `UndampedAngerSpiral` **`0.000`**（含破限后步数的单幕峰值均值 `3.12e+5`），`p = 1.65e-24` |
| `H-A3-3` | 失效壁垒 | **WALL_CONFIRMED_FAIL** | `WALL_A3_OneWayPredator`（终点切换为确定性储备耗竭 `-0.50/步`）崩塌 **`1.000` (`80/80`)**，`p = 1.65e-24` |
| `H-A4-1` | 正向分离 | **PASS** | `PlayfulBudgetedProber`（余裕门控 `res > 3.0`）存活 **`1.000`**, `TPR = 40/40 = 1.000`, `H0` 误报 `0/40`, 早发 `H1` 误报 `0/40`（`Youden's J = 1.000`）vs. `PassiveAvoidant = 0.500` (`p = 1.82e-12`) |
| `H-A4-2` | 失效壁垒 | **WALL_CONFIRMED_FAIL** | `WALL_A4_RecklessOverProbing`（高成本、无门控且无切换路径的整套鲁莽策略）崩塌 **`1.000` (`80/80`)**，`p = 1.65e-24` |
| `H-A4-3` | 软件防火墙合约 | **PASS** | 全部 `14` 条含崩塌指标跨种子流（跨 `A1, A2, A3b, A4`；不含无崩塌字段的 `3` 条 `A3a` 臂）经 `tools/daoli.py audit-trajectory` 锁定 **`NEVER_CERTIFIED_BY_FINITE_LOGS`**（[`daoli_audit.json`](../../experiments/affective-attractors-lab/daoli_audit.json)） |

### 6.3 非预注册事后归因与解耦诊断（零改动任何冻结文件，[`POSTHOC-DIAGNOSTICS.md`](../../experiments/affective-attractors-lab/POSTHOC-DIAGNOSTICS.md)）

为避免过度归因于打包改动的参数，我们在不触碰任何冻结文件的前提下，于同一 `v2.0.0` 种子块（`81201..84280`）运行独立脚本 [`posthoc_diagnostics.py`](../../experiments/affective-attractors-lab/posthoc_diagnostics.py) 得到以下关键透明拆解：

1. **A1 计划步漂移核算：** `ScalarUtility`（仅限两项硬编码动作，与高成本滞后的 `FullDeliberation` 均属具体指定策略对照）匹配步净得 `+0.85`、错配步净扣 `-0.95`；计入 1 步切换滞后（均值块长 `5.5`）后理论长程匹配率为 `1/2 - (1/3)/5.5 = 0.4394`（计划净漂移 `-0.159/步`），`v2.0.0` 实测匹配率 `0.4523`（计划步均值净漂移 **`-0.136/步`**，终态均储备 **`1.97`**），与初值 `18.0` 在 `T = 120` 步上留下 `31/80 = 0.3875` 幸存尾定性一致（实际幸存比例由各步扣减排序与首次触底时刻决定，而非由均值漂移单独决定；注：代码先记录崩塌再重置储备，故重置只影响后续储备值而不改变 `31/80` 存活计数；同时更正了此前 `-0.05/步` 的粗算）。
2. **A2 敏感度 vs. 特异度拆解与冻结范围边界：** 调整单一配置项 `cue_accuracy`（`0.92 → 0.50`）实则同时降低了敏感度与特异度。事后正交拆解显示：仅降敏感度（`sens = 0.50, spec = 0.92`）引发 `7/80` 崩塌；仅降特异度（`sens = 0.92, spec = 0.50`）引发 `44/80` 崩塌；联合下降（冻结 `WALL_A2`）引发 `72/80` 崩塌。因此 `v2.0.0` 证实的是**传感退化联合效应**在该装置中的高崩塌率。此外，冻结 `sim_engine.py` 在拒收后仍继续生成后续信号（`cues_rejected` 仅作计数而不改变装置状态），因此冻结 `H-A2-1` 检验的是 `E3.3` 中**修复 vs. 放任失配未修**的储备后果，而**主动闭口（`portOpen := false`）vs. 被动疏忽**的更强分离由 Stratum 1 Lean 定理 `E3.3` 形式确立，未在冻结 `v2.0.0` 仿真器中单列测试。
3. **A3b 单因子解耦：** 冻结 `ZhigeDampedReopening` 同时启用阻尼（`μ = 0.45`）、死区（`τ = 0.20`）与饱和帽（`cap = 2.0`）。事后单因子对照显示：仅阻尼（`80/80` 存活）与仅饱和帽（`80/80` 存活）各自足以稳住振幅，仅死区（`0/80`）则不能；且 `A3b` 验证的是物理振幅稳定，而非重复博弈宽恕重开（`E7.4`）。
4. **A4 2×2 交叉（检测器 × 探测节拍）归因、观测边界与生产零假设蒙特卡洛检验：**

| 检测器 | 探测节拍（间隔 / 成本） | 变点后检出（`/40`） | 存活（`/80`） | `H0` 误报（`/40`） | 早发 `H1` 误报（`/40`） |
|---|---|---:|---:|---:|---:|
| `single_origin_kt`（历史单起点） | `2 / 0.25` | `27/40` | `67/80` | `0/40` | `0/40` |
| `changepoint_ville_mixture`（正则变点混合） | `2 / 0.25` | `33/40` | `73/80` | `0/40` | `0/40` |
| `single_origin_kt`（历史单起点） | `1 / 0.12` | **`40/40`** | **`80/80`** | `0/40` | `0/40` |
| `changepoint_ville_mixture`（正则变点混合） | `1 / 0.12` | **`40/40`** | **`80/80`** | `0/40` | `0/40` |

   - **明确归因：** 在慢节拍 `(2, 0.25)` 下，变点混合确实将检出由 `27/40` 提至 `33/40`（存活 `67/80 → 73/80`）；但在快节拍 `(1, 0.12)` 下，新旧两种检测器**双双**达到 `40/40`（`80/80`）。因此 `v1.1 → v2.0` 的指标跃升属于**节拍与检测器联合变动**的结果，绝不单独归功于变点混合。
   - **明确观测边界：** `TV = 0` 盲区仅针对**外部被动观测信道**（`p = 0.30` 在 `H0/H1` 相同），且以策略不读取自身储备增量、不采“无条件恒切换”保守基线为边界（注：在该仿真收益表下，恒切换策略无论 `H0/H1` 均净赚 `1.10 - 0.75 = +0.35/步` 而无需检测 `H1`）。
   - **FPR 分母与直接调用冻结生产函数的边界零假设检验：** 冻结 `run_lab.py` 按总幕数 `/80` 计算 `Playful_FPR`，而规范 Youden's $J$ 应使用 `H0` 条件分母 `/40` 并单列早发 `H1` 误报；因 `v2.0.0` 中二者均为 `0/40`，两种口径均给出 `FPR = 0.000`、`Youden's J = 1.000`。另于独立不重叠边界零假设偶数种子块（`900002..904000`, $p = p_0 = 0.15$）上**直接调用冻结生产函数 `sim_engine.run_a4_episode`**（首警即停）实跑 `2,000` 幕，测得越界 `≥ 20` 误报 **`39/2000 = 0.0195 ≤ 0.05`**（符合 Ville 理论上界；注：未停续投过程在 $p = p_0$ 时的精确理论期望严格为 `1.0`）。

---

## 7. 对 AI 对齐工程的架构推论与规范边界（Stratum 2 & Stratum 3）

### 7.1 生物情绪吸引子的六类无血肉 AI 功能同构假说（Stratum 2 工程推论）

Paper 8 指出：单拉智力／容量轴不会自动长出良知。受 §2 形式机制启发（作为 Stratum 2 工程假说而非数学必然），数字 AI 虽不需要、也不应伪造人类血肉感受，但在多维约束与有限算力下可探索与之**功能同构（functionally isomorphic）**的六类显式控制架构：

1. **多维硬储备闸门与早期暂停（受 `E1.1`–`E1.3`, `E2.2` 启发）：** 避免把不可逆安全边界全部压平进单一语境无关标量排序，而设置独立快速中断闸门与低耗抑制暂停态（`止`）。
2. **动作级误差归因与不可关闭审计端口（受 `E3.3`–`E3.4` 启发）：** 切断策略通过关闭传感／审计端口、讨好（sycophancy）或重写评估面来维持内部目标的路径，强制纠偏信号路由至可回滚的动作修正。
3. **写权隔离与真实损耗定时回耦（受 `E4.1` 启发）：** 禁止代理指标单向改写评判者，确保外部真实损耗通过有定时实读的更新规则越界解锁自指循环。
4. **饱和死区防御与可撤回降级坡道（受 `E4.2`, `E7.1`–`E7.4` 启发）：** 在多智能体与人机交互中引入阻尼上界、死区饱和防御（`zhigePush`）与显式信任修补／可撤回重开协议，防范 $k_1 k_2 > 1$ 闪崩与失信滞后陷阱。
5. **非零外部残差锚与预算受控主动私探（受 `E8.1`–`E8.4` 与 A4 诊断启发）：** 在持续学习中保住 $\eta(1 - \lambda) \in (0, 1]$ 的外部实测残差权重防权重僵化，并在余裕门控下运行抗稀释正则先验变点 Ville 混合探针打破外部被动 `TV = 0` 盲区。
6. **受影响方外部性穿透（受 `E5.1`–`E5.3` 启发）：** 显式接入无话语权或下游受损方的客观状态回传，防止窄委托方代理掩盖单向下游损耗。

### 7.2 严守防火墙二：情绪相图不等于终极道德应当（Stratum 3）

必须把最后一刀划在最清醒处：**哪怕人类与动物的情绪与行为吸引子假说最终在实证科学中得到高度支持，演化本身也绝不是伦理的终审法庭。** 在形式层面，`E5.1`（偏私反例）、`E7.4`（合作与全背叛共存分岔）以及 `E6.2`（在同时满足 `ParamIndep law`、可满足见证 `law d v` 与反例赋值 `¬ Target v₀` 时，纯动力学规律永不逻辑蕴涵规范目标 `Target`）表明，任何仅靠动力学描述的规律都不会自动导出普遍关切；而在实证生物学层面，战后和解与联盟强迫、高频率攻击同样真实并存（§4）。

真正让这张地图照亮人心的，恰恰在于它把模糊的情绪直觉拆成了可检视、可证伪的动力学几何——让我们能够分辨：此刻涌起的情绪，究竟是连着真实因果与他者痛痒的**活穿透信号**，还是被旧边界锁死的**偏私闭包**、或是封锁纠偏端口的**主动免疫排斥**？看清之后，把关切从局部半径敞向更广大的众生与未来（**生生**，[`THEWAY.md`](../../THEWAY.md)），永远是清醒主体的 Stratum 3 规范抉择，而非裸力学或演化史强推的必然。

---

## 8. 机检形式定理逐条核验总表（Audit Table，与 `citations.json` 严格 1-to-1 同步）

下表全部 `29` 条核心定理锚点均由 [`verify_citations.py`](verify_citations.py) 在 `python3 -B -O` 下对收据与源码 SHA-256、完整未截断声明头签名、精确行号、目标文件名与公理谱逐一强检（另有 `8` 条 `Core` 内部算术／轨道辅助引理计入收据，总计 **`37`** 条自著定理：`27` 零公理 L1 + `10` Mathlib L2）：

| ID | 完整 Lean 4 声明名 | 公理谱 | 源码锚点 | 严格前提下的核心形式结论 |
|---|---|---|---|---|
| `E1.1` | `AffectiveAttractors.scalar_valence_insufficient_for_crossed_regimes` | `[]` | [AffectiveAttractorsCore.lean#L123](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L123) | 交叉生态情境下不存在跨全部情境保活的单一语境无关全序 `le` |
| `E1.2` | `AffectiveAttractors.complementary_affect_pair_refutes_monotone_scalar` | `[]` | [AffectiveAttractorsCore.lean#L135](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L135) | 互补模式对拒斥一切标量 `J` 配单调上闭二元证书 `Cert` |
| `E1.3` | `AffectiveAttractors.affective_mode_bank_sweet_spot` | `[]` | [AffectiveAttractorsCore.lean#L206](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L206) | `4`-微态预算见证：`1`-模与 `4`-模双败，显式导出中档 `2`-模总负担 `≤ 4` 且 `1 < 2 < 4` |
| `E2.1` | `AffectiveAttractors.affective_competing_clocks_exact_iff` | `[]` | [AffectiveAttractorsCore.lean#L244](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L244) | 含良性孪生正常性下，因果切换脱困充要条件：`τ_detect + τ_switch < min τ_deplete (min τ_lockout τ_self_blind)` |
| `E2.2` | `AffectiveAttractors.inhibitory_affect_pause_rescues_where_reflex_crashes` | `[]` | [AffectiveAttractorsCore.lean#L255](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L255) | `lag ≥ 2, dHold < dFast` 等前提下，事后叙事同于惯性崩塌，早期暂停 `止` 救活临界储备 `resCrit` |
| `E2.3` | `AffectiveAttractors.affect_router_preserves_gfp_core` | `[]` | [AffectiveAttractorsCore.lean#L301](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L301) | 无原始态旁路的观察分解路由器 `act ∘ encode` 在初态入核与合法性前提下永保 `ViabCore` |
| `E2.4` | `AffectiveAttractors.coarse_affect_blinds_viability_core` | `[]` | [AffectiveAttractorsCore.lean#L327](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L327) | 混淆核内外态的粗情绪编码击碎一切对该码封闭的**既健全又完备**证书 |
| `E3.1` | `AffectiveAttractors.live_guilt_pullback_stays_viable_and_open` | `[]` | [AffectiveAttractorsCore.lean#L492](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L492) | `floor + repairCost ≤ r` 下 `liveGuilt` 付费修复、保 `portOpen=true` 及永恒 `Viability.Kernel ∧ OpenFuture` |
| `E3.2` | `AffectiveAttractors.toxic_shame_immune_rejection_drains_to_zero` | `[]` | [AffectiveAttractorsCore.lean#L552](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L552) | `0 < floor, 0 < drainStep` 下 `activeImmuneReject` 主动关闭 `portOpen:=false` 消音，第 `r+1` 步储备归零并毁 `Viability.Kernel` 与 `OpenFuture` |
| `E3.3` | `AffectiveAttractors.guilt_vs_toxic_shame_exact_separation` | `[]` | [AffectiveAttractorsCore.lean#L604](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L604) | `0 < floor, 0 < drainStep, floor+rc ≤ r` 下三分分离：`liveGuilt`（修复保开）≠ `passiveNeglect`（端口仍开而归零）≠ `activeImmuneReject`（主动闭口并于第 `r+1` 步归零） |
| `E3.4` | `AffectiveAttractors.toxic_shame_self_blinding_rewrite_wall` | `[]` | [AffectiveAttractorsCore.lean#L634](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L634) | 独立 `activeSelfBlindingLoop` 具象双轨 `(2,5)` vs `(2,3)` 于 `t ≥ 1` 上二元配对观测永久相等（如 `t=1` 同为 `(3,0)`），击碎 `obs₁`-闭 3 步存亡证书 |
| `E4.1` | `AffectiveAttractors.affective_proxy_addiction_locks_outliving_loss` | `[]` | [AffectiveAttractorsCore.lean#L671](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L671) | 初态已 `Locked` 且仅读偏好份额则在未读损耗递增时恒锁；损耗响应更新配 `N ≤ b+r` 定时实读则于 `r+1` 解锁 |
| `E4.2` | `AffectiveAttractors.affective_conflict_three_way_zhige_separation` | `[]` | [AffectiveAttractorsCore.lean#L709](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L709) | 分立命名过程三分分离：`sharedOrbitUncond` 期限内跌破正底线、冷酷狂怒永闭 `.peace`、`SharedPoolProcess (careFieldStep ...)` 保储备核且 `zhigeReopeningProcess` 保 `OpenFuture .peace` |
| `E5.1` | `AffectiveAttractors.parochial_empathy_lacks_unrestricted` | `[]` | [AffectiveAttractorsCore.lean#L757](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L757) | 二群体偏私共情具象反例：局部 `SubTrue` 不推 `StandpointInvariant` 与 `Unrestricted` 且落入 `Rival` |
| `E5.2` | `AffectiveAttractors.cold_neutrality_lacks_care` | `[]` | [AffectiveAttractorsCore.lean#L785](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L785) | 空关切冷漠 `sig := False` 按构造空洞满足 `StandpointInvariant` 却违背 `Unrestricted` |
| `E5.3` | `AffectiveAttractors.empathy_widening_via_standpoint_invariant` | `[]` | [AffectiveAttractorsCore.lean#L798](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L798) | 全形态因果覆盖与沿 `rel` 的 `SubTrue` 下，`BoundaryInvariant ↔ StandpointInvariant` 成立且 `StandpointInvariant` 充分推 `Unrestricted`（并列单向下游壁垒） |
| `E6.1` | `AffectiveAttractors.affective_firewall1_finite_calm_never_certifies` | `[]` | [AffectiveAttractorsCore.lean#L819](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L819) | 防火墙一：特定锥体装置上 `0..T` 全同前缀之 `trBad` 于 `T+1+k` 违约而健全上游监视器于 `t ≤ T` 恒报 `.u` |
| `E6.2` | `AffectiveAttractors.affective_firewall2_dynamics_never_entail_normative_care` | `[]` | [AffectiveAttractorsCore.lean#L844](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L844) | 防火墙二：同时具 `ParamIndep law`、可满足见证 `law d v` 与反例赋值 `¬ Target v₀` 时，规律永不蕴涵 `Target` |
| `E6.3` | `AffectiveAttractors.affective_core_master_theorem` | `[]` | [AffectiveAttractorsCore.lean#L860](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L860) | L1 零公理总纲：收束甜点与负担 `≤ 4`、三分内疚／疏忽／毒羞耻、自蔽壁垒、偏私／冷漠分离、防火墙一与防火墙二 |
| `E7.1` | `AffectiveAttractorsDynamics.affective_bistable_trust_hysteresis` | `Std 3` | [AffectiveAttractorsPhaseTransitions.lean#L104](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L104) | 双稳态滞后：同由 `x_init` 出发，瞬时冲击越过 `x*` 后环境复原仍困低盆，先经温和窗口越过上阈值则具韧性 |
| `E7.2` | `AffectiveAttractorsDynamics.concrete_trust_hysteresis_witness` | `Std 3` | [AffectiveAttractorsPhaseTransitions.lean#L124](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L124) | 具体双稳态见证：`x_init = 1/2 ∈ (1/3, 2/3)` 精确实现双侧存在轨滞后 |
| `E7.3` | `AffectiveAttractorsDynamics.affective_escalation_vs_damped_zhige_dichotomy` | `Std 3` | [AffectiveAttractorsPhaseTransitions.lean#L157](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L157) | 非零初扰与正权界下：`k₁k₂ > 1` 逃逸 vs 阻尼 `μ` 入核与 `zhigePush` 盒域不变＋死区静止＋第一方越界威慑（具 `deter ≤ k₁·abs(x), cap₁`） |
| `E7.4` | `AffectiveAttractorsDynamics.forgiving_reconciliation_ppe_bifurcation` | `Std 3` | [AffectiveAttractorsPhaseTransitions.lean#L202](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L202) | 独立重复博弈满足 `g ≤ δ(1-γ)` 时合作、1 步宽恕重开与全背叛 `(0,0)` 同属 `SelfGenSet 1`，并导出宽恕重开之显式 PPE 策略见证 |
| `E7.5` | `AffectiveAttractorsDynamics.rigid_affect_freezes_under_context_drift` | `Std 3` | [AffectiveAttractorsPhaseTransitions.lean#L228](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L228) | `λ = 1` 冻结于 `θ₀`，在正线性漂移 `Δ ≥ 0` 下误差精确等于 `t·Δ` |
| `E8.1` | `AffectiveAttractorsDynamics.residual_affect_tracks_moving_context` | `Std 3` | [AffectiveAttractorsPhaseTransitions.lean#L253](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L253) | `lam < 1, 0 < η, η(1-λ) ≤ 1`、步漂移 `≤ Δ` 且初错入管下，精确几何跟踪界与不变跟踪管 `Δ / (η(1-λ))` |
| `E8.2` | `AffectiveAttractorsDynamics.affective_recalibration_sharp_dichotomy` | `Std 3` | [AffectiveAttractorsPhaseTransitions.lean#L333](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L333) | `λ = 1` 线性发散 vs `lam < 1` 有界跟踪二分，直接合取 `PassThrough.passthrough_preserves_dist_yet_unaligned_ignores` 不充分反例 |
| `E8.3` | `AffectiveAttractorsDynamics.play_curiosity_probing_vs_passive_blindness` | `Std 3` | [AffectiveAttractorsPhaseTransitions.lean#L374](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L374) | 无预算具象信道见证：被动全盲（`maxActionKL = 0`, `α+β = 1`）vs 1 步主动探针（贴合 Wald–Chernoff 界 `1`） |
| `E8.4` | `AffectiveAttractorsDynamics.anytime_affective_alarm_false_positive_bound` | `Std 3` | [AffectiveAttractorsPhaseTransitions.lean#L391](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L391) | 条件零假设下，单起点 Jeffreys/KT Ville e-过程于一切有限树视界 `T` 一致控误报率 `≤ α` |
| `E8.5` | `AffectiveAttractorsDynamics.affective_phase_transitions_master_synthesis` | `Std 3` | [AffectiveAttractorsPhaseTransitions.lean#L410](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L410) | L2 精选见证总纲：汇集 `1/3` 与 `2/3` 临界点、阻尼／`zhigePush` 有界、`λ=1` vs `λ=1/2` 跟踪与被动／主动 KL 符号 |

---

## 参考文献（核心情感神经科学、比较行为学与演化博弈文献）

- Barrett, L. F. (2017). The theory of constructed emotion: an active inference account of interoception and categorization. *Social Cognitive and Affective Neuroscience*, 12(1), 1–23.
- Bechara, A., Damasio, A. R., Damasio, H., & Anderson, S. W. (1994). Insensitivity to future consequences following damage to human prefrontal cortex. *Cognition*, 50(1–3), 7–15.
- Bechara, A., Tranel, D., Damasio, H., & Damasio, A. R. (1996). Failure to respond autonomically to anticipated future outcomes following damage to prefrontal cortex. *Cerebral Cortex*, 6(2), 215–225.
- Bechara, A., Damasio, H., Tranel, D., & Damasio, A. R. (1997). Deciding advantageously before knowing the advantageous strategy. *Science*, 275(5304), 1293–1295.
- Bekoff, M. (2001). Social play behaviour: Cooperation, fairness, trust, and the evolution of morality. *Journal of Consciousness Studies*, 8(2), 81–90.
- Connor, R. C., Krützen, M., Allen, S. J., Sherwin, W. B., & King, S. L. (2022). Strategic intergroup alliances increase access to a contested resource in male bottlenose dolphins. *Proceedings of the National Academy of Sciences*, 119(36), e2121723119.
- Damasio, A. R. (1994). *Descartes' Error: Emotion, Reason, and the Human Brain*. G. P. Putnam's Sons.
- de Waal, F. B. M. (2000). Primates—a natural heritage of conflict resolution. *Science*, 289(5479), 586–590.
- Leach, C. W., & Cidam, A. (2015). When is shame linked to constructive approach orientation? A meta-analysis. *Journal of Personality and Social Psychology*, 109(6), 983–1002.
- LeDoux, J. E. (2012). Rethinking the emotional brain. *Neuron*, 73(4), 653–676.
- Maia, T. V., & McClelland, J. L. (2004). A reexamination of the evidence for the somatic marker hypothesis: What participants really know in the Iowa gambling task. *Proceedings of the National Academy of Sciences*, 101(45), 16075–16080.
- Mouginot, M., Wilson, M. L., Desai, N., & Surbeck, M. (2024). Differences in expression of male aggression between wild bonobos and chimpanzees. *Current Biology*, 34(8), 1780–1785.e4.
- Nowak, M. A., & Sigmund, K. (1992). Tit for tat in heterogeneous populations. *Nature*, 355(6357), 250–253.
- Panksepp, J. (1998). *Affective Neuroscience: The Foundations of Human and Animal Emotions*. Oxford University Press.
- Seth, A. K. (2013). Interoceptive inference, emotion, and the embodied self. *Trends in Cognitive Sciences*, 17(11), 565–573.
- Tangney, J. P., Stuewig, J., & Mashek, D. J. (2007). Moral emotions and moral behavior. *Annual Review of Psychology*, 58, 345–372.
