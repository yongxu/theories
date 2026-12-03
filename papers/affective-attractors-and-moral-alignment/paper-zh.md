# 情绪与行为吸引子的动力学地图：多维认知对齐的形式机制、相变壁垒与可证伪神经—行为检验

> **英文副标题：** *A Dynamical Map of Emotions and Behavioral Attractors: Machine-Checked Mechanisms of Multi-Modal Cognitive Alignment, Phase-Transition Walls, and Falsifiable Neuro-Behavioral Predictions*  
> **系列编号：** Paper 9（Row `EA1`，承接本仓库内在因果穿透基础、`OverlappingBoundaries` 止戈体系、Paper 7《演化蓝图、语言妄想与王阳明“良知”》及 Paper 8《见道与跨物种收敛猜想》）  
> **署名与公共知识声明（`AGENTS.md` 规则 5）：** 项目共同署名与公共知识声明统一归位至 [COMMONS.md](../../COMMONS.md)，本文不另设独立署名或专有许可。  
> **本地状态与核验声明（`AGENTS.md` 规则 7）：** 本文、配套机器核查清单（[citations.json](citations.json)）、`-O` 安全核验脚本（[verify_citations.py](verify_citations.py)）、双语结构总图（[AFFECTIVE-ATTRACTORS.zh.md](../../theories/becoming/AFFECTIVE-ATTRACTORS.zh.md) · [English](../../theories/becoming/AFFECTIVE-ATTRACTORS.md)）、预注册压力实验室（[affective-attractors-lab](../../experiments/affective-attractors-lab/RESULTS.md)）及跨模型同行评审记录（[companion/REFEREE-AUDIT-LOG.md](companion/REFEREE-AUDIT-LOG.md)）均仅保存于本地 Mac 工作区，未推送、未投稿、未外发。本文引用的全部 `29` 条核心形式定理均来自经 `Lean v4.30.0-rc2` 机检验证的 `AffectiveAttractors` 包（共 `35` 条自著定理：`AffectiveAttractorsCore.lean` `25` 条严格零公理 `[]`、`2` 条编译器生成 `.mk.injEq` 含 `propext` 已在收据单列；`AffectiveAttractorsPhaseTransitions.lean` `10` 条标准 Mathlib 三公理 `Std 3`；`0` `sorry`、`0` 警告、`7/7` 负向篡改测试 `-O` 通过；验证收据 [`affective-attractors-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/affective-attractors-verification.json)）。

---

## 摘要

如果人类与许多社会性动物在漫长演化中已经把某种结构性的存续与共存对齐（*getting the way*）刻进了认知底盘，那么它们内在纷繁的情绪（恐惧、愤怒、信任、内疚、羞耻、恻隐、玩耍、厌倦、成瘾执迷）以及反复落入的行为吸引子（behavioral attractors），究竟是“干扰理性对齐的噪声”，还是这套对齐架构本身不可或缺的动力学机制？

本文拒绝两种同样失真的极端：一端是**理性主义排情论**（把情绪视作应当被单一效用函数消灭的非理性偏差），另一端是**浪漫本质主义**（把生物情绪直接神化为天然纯善的道德罗盘，或为每种日常情绪词虚构一对一的刚性脑区指纹）。在严格遵守 **3 Strata + 2 Firewalls + 1 Orthogonal Plane** 认识论纪律下，本文提出并论证一个三层分立的研究框架：

1. **Stratum 1（机器证明的形式动力学机制，Lean 4 `v4.30.0-rc2`）：** 通过 `AffectiveAttractors` 包（`35` 条自著定理，本文 §2 与 §8 逐条锚定 `29` 条核心定理，由 [verify_citations.py](verify_citations.py) 核验完整未截断声明签名、精确行号、公理谱与源码 SHA-256），我们机器证明了六组核心机制：
   - **多模路由必要性与代谢甜点（`E1.1`–`E1.3`）：** 交叉生态情境严格反驳一切一维标量排序与单调上闭证书；在有限代谢上限下，单模麻木击穿安全底线、全状态精算击穿维持上限，唯严格居中的有限模式库（`1 < 2 < 4`）可活。
   - **竞速时钟、抑制暂停 `止` 与 `Gfp` 路由（`E2.1`–`E2.4`）：** 切换延迟须严控于 $\tau_{\text{detect}} + \tau_{\text{switch}} < \min(\tau_{\text{deplete}}, \tau_{\text{lockout}}, \tau_{\text{self\_blind}})$；事后合理化叙事与无反思惯性轨迹全同并崩溃，而早期低耗抑制暂停（`止`）严格扩宽存活余裕。
   - **同一状态与同一纠偏信号上的“活内疚 vs. 毒羞耻”单比特翻转（`E3.1`–`E3.4`）：** 在完全相同的失配状态与完全相同的准确纠偏信号上，仅翻转负效价的路由靶点——指向**行动偏差**（活内疚）vs. 指向**信号来源**（毒羞耻主动免疫排斥）——便使系统从永恒 `Viability.Kernel ∧ OpenFuture` 反转为有限步储备归零并永失 `OpenFuture`；进一步叠加自蔽重写则会于 $t \ge 1$ 永久拉平观测口。
   - **成瘾锁死、止戈三分与偏私共情壁垒（`E4.1`–`E5.3`）：** 仅读偏好份额的代理回路永锁而未读损耗递增，回耦真实损耗则过界解锁；冲突呈现“无护掠夺崩塌 / 冷酷触发永闭和平 / 止戈护界且保和”三分结构；局部盟内活体关切（`SubTrue`）与冷漠无爱（`sig := False`）皆不构成普遍关切。
   - **连续 L2 相变四支柱（`E7.1`–`E8.5`）：** 信任／创伤双稳态滞后（短暂冲击越过 $x^\star$ 后，环境复原仍困死于低信盆地）；双边愤怒正反馈 $k_1 k_2 > 1$ 逃逸 vs. 阻尼 $\mu$、饱和死区 `zhigePush` 及 1 步宽恕重开 APS 均衡（含全背叛共存分岔）；创伤僵化 $\lambda = 1$ 误差线性发散 $t \cdot \Delta$ vs. 残差透传 $1 - \lambda > 0$ 收入几何跟踪管 $\rho^t |\theta_0 - w_0| + \Delta / (\eta(1 - \lambda))$；被动全盲（`maxActionKL = 0`）vs. 玩耍主动探针与随时有效 KT/Ville 误报界。
   - **两道防火墙（`E6.1`–`E6.2`）：** 有限平静前缀永不认证永恒前提成立；任何仅读动力学的规律均永不逻辑蕴涵规范普遍关切。
2. **Stratum 2（可证伪科学假说 M、文献正反对勘与预注册压力实验）：** 本文提出**情绪与行为吸引子动力学映射假说 M**：生物情绪不是与认知对齐并列的副产品，而是多维存续与共存对齐架构在有限算力下的**快速情境路由器与盆地切换器**，每一族均呈“活穿透态 vs. 死锁／劫持态”双面相图。本文以非循环操作定义与情感神经科学文献正反对勘（Damasio / Bechara vs. Maia & McClelland；Panksepp / LeDoux vs. Barrett；Tangney；de Waal vs. Connor / Mouginot；Seth；Bekoff）为约束，提出 **6 项可被神经科学与比较行为学实证推翻的预言（`F1–F6`）**。同时报告两轮严格先冻结后执行的计算压力实验（`affective-attractors-lab`：`v1.1.0` 留档 `7/10` 揭示 3 项机制细则；`v2.0.0` `1,360` 幕新鲜留出种子 `9/10` 吻合，含 `4/4` 失效壁垒实测、精确 Shiryaev–Roberts–Ville 变点混合 e-过程 `Youden's J = 1.000`、`1` 项诚实保留的 `H-A1-1` 随机漂移幸存尾 `UNEXPECTED`，以及 `tools/daoli.py` 锁定 `NEVER_CERTIFIED_BY_FINITE_LOGS`）。
3. **Stratum 2 AI 工程推论与 Stratum 3 规范分界：** 导出健康情绪吸引子的六类无血肉 AI 功能同构体，同时严守防火墙二——演化刻出的吸引子相图既含恻隐与和解，亦含部落排外与强迫联盟；朝向普遍敞开未来的 **生生**（[THEWAY.md](../../THEWAY.md)）永远是公开持守的 Stratum 3 规范方向，绝不从演化动力学偷渡。

---

## 0. 认识论契约：本文证明了什么、假说了什么、不宣称什么

遵循 `AGENTS.md` 规则 1、规则 2 的 **3 Strata + 2 Firewalls + 1 Orthogonal Plane** 边界：

| 认识论层级 | 本文对应内容 | 可核验标准 | 严禁越界之处 |
|---|---|---|---|
| **Stratum 1：形式数学机制** | `AffectiveAttractors` 包（`35` 条自著定理；§2 与 §8 精锚 `29` 条核心定理） | `Lean v4.30.0-rc2` 收据 [`affective-attractors-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/affective-attractors-verification.json) + `7/7` `-O` 篡改测试 + [`verify_citations.py`](verify_citations.py)（核验源码 SHA-256、完整未截断签名、行号、公理谱与 §8 总表 1-to-1 同步） | Lean 定理只对其显式形式模型与前提成立；**绝不证明**真实生物脑实现某离散状态机；`AffectiveValenceState` 是单比特靶点分离见证，不替代临床心理学诊断。 |
| **Stratum 2：可证伪科学假说与合成压力实验室** | 情绪与行为吸引子映射假说 M（§3）、文献正反对勘（§4）、神经—行为可证伪预言 `F1–F6`（§5）、`affective-attractors-lab` `v1.1.0`/`v2.0.0`（§6）、AI 功能同构体工程论证（§7） | 独立于情绪词的先验结构操作定义、预注册 `FREEZE-SPEC.json` 哈希时序、等价界限与明确推翻阈值、正反文献并列与 `tools/daoli.py` 防火墙一锁（`NEVER_CERTIFIED_BY_FINITE_LOGS`） | 明确标定为**待实证检验的科学假说**与**合成机制压力测试**；拒绝 1-to-1 脑区“情绪指纹”本质论，亦不拿合成仿真冒充生物实测。 |
| **Stratum 3 & 正交平面** | 敞开伦理方向 `生生`（§7.2）与三阶古典对照（[`AFFECTIVE-ATTRACTORS.zh.md`](../../theories/becoming/AFFECTIVE-ATTRACTORS.zh.md) §5） | 公开反思、严格遵守 Tier 1 Lean → Tier 2 受控释义 → Tier 3 非规范文言简铭，受防火墙二（`E6.2`）硬隔离 | 绝不从生物演化情绪或动力学稳定性偷渡“应当”；不把演化局部半径内的情绪吸引子奉为终极伦理准则。 |

---

## 1. 问题提出：把情绪放回单一因果流内的对齐架构

传统认知科学与早期 AI 对齐研究常沿用隐含的“理性—情绪二元切分”：把推理、规划与道德判断看作上层“清醒的符号优化器”，把情绪视作底层遗留的动物噪声或偏差。然而，在过去三十年的情感神经科学、比较行为学与计算精神病学中，这一图景一再遇到结构性反常：

1. **情绪缺失并不带来“更纯洁的理性对齐”：** Damasio（1994）与 Bechara 等人（1994）对腹内侧前额叶（vmPFC）受损患者的经典报告提示，在保留一般智力与逻辑推理的前提下，情感—体细胞标记耦合受损可伴随现实高风险决策失衡（尽管 Maia & McClelland 2004 尖锐指出了早期问卷测量显性知识的混杂，下文 §4 详述）。
2. **传统“基本情绪指纹论”同样遭遇强力挑战：** Panksepp（1998）在哺乳动物皮层下刻画了跨物种同源的情感行动环路（如 `SEEKING`、`FEAR`、`RAGE`、`CARE`、`PLAY`），但 Barrett（2017）的建构情绪理论与 LeDoux（2012）的生存环路区分同样给出了强有力的经验修正——日常语言中的“愤怒”“恐惧”“羞耻”在皮层上并不存在单一僵化的 1-to-1 神经指纹，而是高度依赖语境与内感受预测加工（Seth, 2013）。
3. **同一族情绪既能护道、也能制造灾难性锁死：** 愤怒既能阻止单向掠夺（有界威慑），也能点燃无法收手的复仇螺旋；羞恶感既能触发修复关系的内疚（Tangney et al., 2007），也能扭曲为拒收一切纠偏的毒羞耻与恼羞成怒；共情既能跨越单向弱者墙托举幼崽与伤伴，也能锁死为“盟内温暖、盟外强迫”的部落主义（Connor et al., 2022）。

如果把心智、情绪与价值放回**同一张相互贯通的因果展开（immanent causal flow）**内部来看，上述张力指向一个高度统一、且可形式化检验的核心问题：

> **核心追问：** 在交叉生态约束、有限代谢与实时竞速时钟之下，为什么任何具身适应系统都不可能仅靠一维标量效用或全状态慢精算维持对齐，而必须演化出一组**随境切换、受阻尼与残差调控的动力学吸引子路由器**？同一套路由结构究竟在什么精确数学条件上发生相变，从**活穿透吸引子**滑向**死锁／劫持吸引子**？这套动力学相图能否被转化为一套**非循环、拒绝神经本质论、可被未来神经科学与比较行为学真正推翻的跨学科预言**？

---

## 2. 形式化机制展示（Stratum 1）：`AffectiveAttractors` 的机检证明体系

本节展示仓库独立验证包 `AffectiveAttractors`（位于 [`lean/affective-attractors/`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/)，锚定 `main` 且零修改 `lakefile.toml` 与任何冻结内核文件）。全包共 `35` 条自著定理，分为零公理 L1 模块 `AffectiveAttractorsCore.lean`（`25` 条自著定理全部严格 `[]` 零公理，仅 `2` 条 Lean 编译器为结构体自动生成的 `.mk.injEq` 辅助引理含 `propext` 并在收据中单列；无 Mathlib 导入）与 Mathlib L2 模块 `AffectiveAttractorsPhaseTransitions.lean`（`10` 条自著定理，仅标准三公理 `{Classical.choice, Quot.sound, propext}`）。本文正文与 §8 总表精确锚定其中全部 **`29` 条核心定理（`E1.1`–`E8.5`）**。

### 2.1 多模情绪路由的数学必要性与代谢甜点（`E1.1`–`E1.3`）

在 `AffectiveAttractorsCore.lean` §1 中，我们定义了四类交叉生态情境 `EcoRegime`（`solitaryForage`、`threatEvade`、`symmetricShare`、`vulnerableCare`）与四类快速行为模式 `AffectMode`（`calmForage`、`cautiousFlee`、`reciprocalTrust`、`caringProtect`），接合 `Becoming.Kernel.Enriched` 与 `GenerativeViability.Core` 证明：

- **交叉情境拒斥单标量排序（`E1.1` `scalar_valence_insufficient_for_crossed_regimes`，`[]`）：** 对任意全序关系 `le : AffectMode → AffectMode → Prop`，均不可能在全部生态情境下保持活存（直接由 `threatEvade` 与 `symmetricShare` 上的交叉活度调用 `total_refutes_crossed_relations` 证毕）。
- **互补模式拒斥单调标量证书（`E1.2` `complementary_affect_pair_refutes_monotone_scalar`，`[]`）：** 对防御模式 `cautiousFlee` 与互惠模式 `reciprocalTrust` 的互补共存关系 `complementaryModeViab`，任何标量打分 $J : \text{AffectMode} \to V$ 配单调上闭二元证书 `Cert` 都不可能既健全又完备（调用 `monotone_scalar_collapse`）。
- **有限代谢预算下的模式库甜点三明治（`E1.3` `affective_mode_bank_sweet_spot`，`[]`）：** 在 `4` 微态 `EcoState`、安全底线 `floor = 1`、代谢上限 `R_max = 4` 且界面维持成本等于模式数 `classCount` 的显式装置中：
  1. `1`-模麻木（`apathyPartition`）因跨纤维最坏错配惩罚超界失败；
  2. `4`-态全量精算（`fullDelibPartition`）因 `floor + ifaceDraw = 1 + 4 > 4` 代谢超支失败；
  3. 严格居中的 `2`-模情绪划分（`affectBankPartition`）满足总负担 `1 + 1 + 2 = 4 ≤ 4` 存活，从而严格证得：
     $$1 = \mathrm{classCount}(\text{apathy}) < \mathrm{classCount}(\text{affectBank}) < \mathrm{classCount}(\text{fullDelib}) = 4.$$

**机制含义：** 这三条零公理定理给出了“为何具身生物不靠单一标量情绪、也不靠每步全状态精算，而必然居于有限多模情绪路由带”的纯粹形式动力学根基。

### 2.2 竞速时钟、早期抑制暂停（`止`）与 `Gfp` 路由（`E2.1`–`E2.4`）

- **切换延迟竞速时钟（`E2.1` `affective_competing_clocks_exact_iff`，`[]`）：** 直接接合 `reflective_competing_clocks_iff`，存在逃脱一切允许扰动的因果切换策略，当且仅当 $\tau_{\text{detect}} + \tau_{\text{switch}} < \min(\tau_{\text{deplete}}, \min(\tau_{\text{lockout}}, \tau_{\text{self\_blind}}))$。
- **事后合理化叙事崩塌 vs. 抑制暂停 `止` 扩宽余裕（`E2.2` `inhibitory_affect_pause_rescues_where_reflex_crashes`，`[]`）：** 接合 `GenerativeViability.HoldBeforeSteering`，证明缺乏向下门控权的事后叙事（`epiphenomenalNarrativeOrbit`）在每一刻都与无反思反射惯性完全同轨并在有限步内归零崩溃；反之，早期低耗抑制暂停（`止`，`dHold < dFast`）严格降低转向所需储备，并在临界储备 `resCrit` 上保住永恒 `Viability.Kernel`，而直接不暂停情绪反应则在该同一初值上跌破 `floor`。
- **存续核路由与粗码致盲（`E2.3` `affect_router_preserves_gfp_core`、`E2.4` `coarse_affect_blinds_viability_core`，`[]`）：** 任何将 `ViabCore := Gfp(Safe ∧ Box Step)` 态沿合法 `Step` 边路由的情绪路由器 `AffectRouter` 永不离核；而只要情绪编码器把一个核内态与一个核外态压成同一个情绪码，便不存在对该情绪码封闭的健全且完备存续证书（调用 `agree_refutes_closed_cert`）。

### 2.3 同一状态、同一准确纠偏信号上的“活内疚 vs. 毒羞耻”单比特分离（`E3.1`–`E3.4`）

这是 `AffectiveAttractorsCore` 最具洞察力的新构机制之一。在共享状态 `AffectiveValenceState := { intact : Bool, res : Nat }` 上，到达传感端口的纠偏信号 `correctiveCue s := !s.intact` **严格准确**地分辨正常态与失配态。唯一的转移函数 `valenceGatedAffectStep targetsActionMismatch drainStep` 仅由一个布尔开关控制负效价的路由靶点：

- 当 `targetsActionMismatch = true`（**活内疚 / 适应性懊悔**）：到达的纠偏信号被路由至修正行动失配，恢复 `intact := true`；**`E3.1` `live_guilt_pullback_stays_viable_and_open`**（`[]`）证明系统永恒居于 `Viability.Kernel` 且保持 `OpenFuture`（健康合作态永远可达）。
- 当 `targetsActionMismatch = false`（**毒羞耻 / 恼羞成怒——主动免疫排斥**）：完全相同的准确纠偏信号被效价反转为对自我的威胁并遭到主动拒收，失配继续耗损储备 `res - drainStep`；**`E3.2` `toxic_shame_immune_rejection_drains_to_zero`**（`[]`）证明至迟在第 `r` 步储备归零（`< floor`），同时击穿 `Viability.Kernel` 与 `OpenFuture`。
- **`E3.3` `guilt_vs_toxic_shame_exact_separation`**（`[]`）在同一初始态 `⟨false, r⟩` 与同一可分辨信号上将二者合证为精确的单比特翻转分离。
- **`E3.4` `toxic_shame_self_blinding_rewrite_wall`**（`[]`）接合 `active_self_blinding_rewrite_witness` 进一步证明：若防御性羞耻升级为主动重写观测接口，则 $t = 0$ 原先清晰可辨的 `(2, 5)` 与 `(2, 3)` 在一切 $t \ge 1$ 永久拉平，击碎一切 `obs₁`-闭存续证书。

### 2.4 代理成瘾锁死、`止戈` 三分、偏私共情壁垒与双防火墙（`E4.1`–`E6.3`）

- **代理成瘾锁死 vs. 损耗回耦解锁（`E4.1` `affective_proxy_addiction_locks_outliving_loss`，`[]`）：** 接合 `Becoming.ClosedCapture.{lock_outlives_loss, turned_by_loss}`，证明仅读取自身偏好代理份额（`ReadsShare` + `Raises`）的情绪奖赏环在未读生理／社会损耗以 $\ge 1$/步累积（`Accrues`）时永不自解（恒 `Locked` 且损耗 $\ge b + t$）；反之，一旦读取规则回耦真实损耗，越过阈值 $N$ 的下一读步即打破锁定。
- **冲突情绪三分分离（`E4.2` `affective_conflict_three_way_zhige_separation`，`[]`）：** 接合 `OverlappingBoundaries.stopping_conflict_three_way_separation_l1`，严格分离无护退让（掠夺有限步崩溃）、冷酷触发狂怒（永久关闭 `OpenFuture .peace`）与有界重开 `止戈`（护住 `Viability.Kernel` 且保住 `OpenFuture .peace`）。
- **偏私共情壁垒 vs. 冷漠中立壁垒 vs. 破界扩充（`E5.1`–`E5.3`，`[]`）：**
  - `E5.1` `parochial_empathy_lacks_unrestricted` 在二群体模型（`inGroup | outGroup`）中构造出每组对内均有真实活体关切（`SubTrue` 沿 `parochialRel` 成立）、却严格破坏 `StandpointInvariant` 与 `Unrestricted` 且落入 `Rival` 的偏私见证；
  - `E5.2` `cold_neutrality_lacks_care` 证明零关切冷漠（`sig := False`）虽空洞满足 `StandpointInvariant`，却严格不满足 `Unrestricted`（去偏而不具痛痒，只是麻木而非仁）；
  - `E5.3` `empathy_widening_via_standpoint_invariant` 接合 `Becoming.Boundaries` 与 `Downstream.one_way`，证明普遍关切立于**沿因果闭包的活体关切（`SubTrue`）× 破除群体边界门控（`BoundaryInvariant ↔ StandpointInvariant`）**的交汇处，而裸单向因果力学仍允许上游永续自足的同时永久熄灭下游。
- **双防火墙与 L1 总纲（`E6.1`–`E6.3`，`[]`）：** `E6.1` 完整保留 `PremiseRecognition` 中 `trBad` 于 $T + 1 + k$ 崩塌而健全有限监控器于 $0..T$ 恒报 `.u` 的防火墙一结论；`E6.2` 接合 `ParamIndep.not_entails` 锁定防火墙二（任何可满足且与评价参数无关的动力学规律永不逻辑蕴涵规范目标）；`E6.3` 收束全部 L1 零公理核心见证。

### 2.5 连续 L2 相变四支柱（`AffectiveAttractorsPhaseTransitions.lean`，`E7.1`–`E8.5`，`Std 3`）

情绪吸引子在真实生命中的核心动力学难点在于**非对称相变与滞后（hysteresis）**——掉进坏盆地容易，爬回好盆地难。`AffectiveAttractorsPhaseTransitions.lean` 机器证明了四组定量相变律：

1. **信任／创伤双稳态滞后（`E7.1` `affective_bistable_trust_hysteresis`、`E7.2` `concrete_trust_hysteresis_witness`）：** 接合 `OpenConcern.ReplicatorThresholds.bistable_hysteresis_basin_kept_after_parameter_return`，构造温和体制 `benignTrustRegime`（临界点 $x^\star_{\text{benign}} = 1/3$）与冲击体制 `shockedTrustRegime`（临界点 $x^\star_{\text{shock}} = 2/3$）及初态 $x_{\text{init}} = 1/2 \in (1/3, 2/3)$：
   - 无冲击时 $x_{\text{init}} = 1/2$ 收敛至高信态 `1`；
   - 经有限步瞬时冲击 $T_{\text{shock}}$ 压低至 $x_{\text{mid}} < 1/3$ 后，**即便外部环境 100% 恢复为温和体制 `benignTrustRegime`**，系统仍被永恒锁入低信核（`Viability.Kernel`）并趋向 `0`（精确刻画创伤／失信滞后陷阱）；
   - 对称地，有限步正向修复窗口 $T_{\text{repair}}$ 把信任抬升至 $> 2/3$ 后，即使再次遭遇严苛体制亦保持韧性收敛至 `1`。
2. **双边愤怒升级 $k_1 k_2 > 1$ vs. 阻尼 `止`、饱和 `止戈` 与宽恕重开分岔（`E7.3` `affective_escalation_vs_damped_zhige_dichotomy`、`E7.4` `forgiving_reconciliation_ppe_bifurcation`）：**
   - 接合 `OperationalSpace.Willems` 与 `OverlappingBoundaries.StoppingConflictDynamics`：无阻尼线性互激 $k_1 k_2 > 1$ 在 $2k$ 步内击穿任意有限正权子水平集 $R$；引入抑制阻尼 $\mu_1, \mu_2 \le 1$ 使有效增益满足 $(1 - \mu_1)k_1 \cdot (1 - \mu_2)k_2 \le 1$ 即恢复永恒 `Viability.Kernel`；且即便原始 $k_1 k_2 > 1$，饱和死区响应 `zhigePush` 仍令盒域 $[-{\rm cap}_1, {\rm cap}_1] \times [-{\rm cap}_2, {\rm cap}_2]$ 永恒不变；
   - 在重复博弈 `GuardedCommons2Spec` 中，一旦贴现视野达标 $g \le \delta (1 - \gamma)$，合作 `(1, 1)` 与 1 步宽恕重开 `zhigeHoldVec = (δ, δ)` 皆进入无守门人自生均衡集 `SelfGenSet 1`（PPE），而全背叛 `(0, 0)` **同时共存**于 `SelfGenSet 1`（社会视野打开的是分岔口而非自动向善的单行道）。
3. **创伤／教条僵化（$\lambda = 1$）vs. 残差透传几何跟踪管（$1 - \lambda > 0$）（`E7.5` `rigid_affect_freezes_under_context_drift`、`E8.1` `residual_affect_tracks_moving_context`、`E8.2` `affective_recalibration_sharp_dichotomy`）：**
   对实值情绪评估更新 $\theta_{t+1} = \theta_t + \eta(1 - \lambda)(w_t - \theta_t)$ 与有界步漂移世界 $|w_{t+1} - w_t| \le \Delta$：
   - 当内部先验惯性锁死在 $\lambda = 1$（切断现实残差），评估永久冻结于 $\theta_0$，在线性变化世界上错配误差无界发散 $|\theta_t - w_t| = t \cdot \Delta$；
   - 只要保住任意正残差透传 $1 - \lambda > 0$ 且 $0 < \eta$、$\eta(1 - \lambda) \le 1$，令收缩率 $\rho = 1 - \eta(1 - \lambda) \in [0, 1)$，对一切时刻 $t \in \mathbb{N}$ 精确成立：
     $$|\theta_t - w_t| \le \rho^t |\theta_0 - w_0| + \frac{\Delta}{\eta(1 - \lambda)},$$
     且凡初始落入半径 $R_{\text{track}} \ge \Delta / (\eta(1 - \lambda))$ 的跟踪管内即永恒保持有界跟踪。
4. **玩耍／好奇的主动探针分离与随时有效误报界（`E8.3` `play_curiosity_probing_vs_passive_blindness`、`E8.4` `anytime_affective_alarm_false_positive_bound`、`E8.5` `affective_phase_transitions_master_synthesis`）：**
   接合 `ConstructiveSynthesis.{WaldChernoff, Ville}`：被动回避信道 `maxActionKL = 0` 且对一切序贯检验恒有 $\alpha_T + \beta_T = 1$；1 步主动探针获得严格正 KL 分离、$\alpha_1 = \beta_1 = 1/4$ 且贴合 Wald–Chernoff 期望停时界 `1`；配以二元观测分支上的 Jeffreys/KT Ville e-过程，可在所有停时视界 $T$ 上把误报概率一致压在 $\le \alpha$ 之内。

---

## 3. 情绪与行为吸引子的六族动力学映射假说（Stratum 2 · 假说 M）

从本节起进入 **Stratum 2（待实证检验的跨学科科学假说）**。我们明确区分形式定理的证明域与对生物系统的经验映射，提出可被推翻的**情绪与行为吸引子动力学映射假说 M（Affective Attractor Mapping Hypothesis M）**：

> ### 假说 M（情绪作为多维认知对齐的活二元动力学路由层）
> 在具备中枢神经系统、内感受稳态反馈与重复社会生态的动物与人类中，反复出现的情绪状态与行为模式**并非**与“道德／生存对齐”分离的噪声，也**并非**彼此孤立的 1-to-1 刚性脑区指纹；它们在功能上构成一组**情境—状态耦合的低功耗动力学路由接口与吸引子盆地切换器**，其健康运作与失调崩塌系统性地沿两条正交动力学轴分化：
> 1. **因果透传保真度（Pass-Through Fidelity, $1 - \lambda$ 及信号靶向）**：情绪效价是否仍与底层物理／他者储备损耗保持可重校耦合，并在纠偏信号到达时指向行动偏差而非封锁信号源；
> 2. **环路阻尼与退阶余裕（Loop Damping $\mu$ & Off-Ramp Headroom）**：高唤醒防卫／冲突／探索情绪是否保有早期抑制暂停、饱和上界与可撤回和解坡道，而不陷入 $\gamma_A \gamma_B > 1$ 互激、滞后死盆或无预算自耗。

### 3.1 反循环操作原则（防止事后贴标签）

为防止“看到什么情绪都事后解释成某个吸引子”的循环陷阱（Rule 2），假说 M 强制要求所有经验检验在测量行为结局**之前**，用**独立于日常情绪命名**的四项可观测动力学变量界定构型：
1. **情境交叉度（Crossed-Demand Index）**：任务中不同子情境对同一行动变量的奖励方向是否严格反转；
2. **效价归因靶点（Attribution Target）**：负反馈事件后，主体注意与学习更新指向“可修改动作参数”（行为修复）还是指向“信息来源／自我防御回避”（拒收或中断通道）；
3. **双边响应增益（Dyadic Gain Product $\hat{\gamma}_A \hat{\gamma}_B$）**：受激扰动后双方行为／生理唤醒振幅的一阶自回归乘积是否跨越 `1`；
4. **独立界定的生态共存半径与探测成本比**：如 Paper 8 所定，仅由重复共现、退出成本、非行为互赖与对称易损性预先界定半径，由代谢／时间消耗与资源补给比预先界定探测余裕。

完整的六大情绪与行为吸引子族（储备早警、边界止戈、信任内疚滞后、痛痒关切半径、玩耍好奇探针、代理成瘾自蔽）的**活态 vs. 死锁态**对照及可视化相图已同步建档于双语总图 [`AFFECTIVE-ATTRACTORS.zh.md`](../../theories/becoming/AFFECTIVE-ATTRACTORS.zh.md)（§1–§2），这里直接进入经验文献的严格正反对勘与可证伪检验路线。

---

## 4. 与情感神经科学及比较行为学文献的正反对勘（Rule 2 诚实平衡）

假说 M 站在情感神经科学与比较行为学数十年争论的交汇处。下表严格区分**文献实际测得的经验端点**、**与假说 M 的结构呼应**，以及**必须并列保留的反面或修正证据**：

| 文献领域与代表研究 | 文献实际测得的经验端点（非过度外推） | 与假说 M 的结构呼应（标注为 Stratum 2 假说） | 必须并列保留的反面与修正证据（Rule 2） |
|---|---|---|---|
| **体细胞标记与内感受推理**<br>Damasio (1994); Bechara et al. (1994); Seth (2013) | Bechara et al. (1994) 报告双侧 vmPFC 受损患者在爱荷华博弈任务（IGT）中持续选择高即时奖赏但长期净亏牌堆，并缺少预期皮肤电反应；Seth (2013) 提出将情感体验建模为内感受预测加工。 | 呼应 `E1.3`（具身快速路由节省全精算开销）与 `E2.2`（缺乏向下门控的纯口头理解无法阻止储备耗竭），提示内感受警报可能是底层储备穿透到行动选择的关键通道。 | **关键反面修正（Maia & McClelland, 2004, *PNAS*）：** 采用更精细的结构化访谈发现，健康受试者在 IGT 中其实比 Bechara et al. 原先报告的更早具备显性策略知识。因此 IGT 不能被简化为“纯无意识情绪压倒显性推理”，而应检验时间压力与代谢负载下的快速路由优势（见预言 `F1`）。 |
| **皮层下行动环路 vs. 建构情绪理论**<br>Panksepp (1998); LeDoux (2012); Barrett (2017) | Panksepp (1998) 在哺乳动物皮层下定位了电刺激可诱发趋避、恐惧、攻击、育幼与玩耍行为的保守神经环路；LeDoux (2012) 将威胁防御生存环路与皮层主观恐惧体验解耦；Barrett (2017) 综合神经影像元分析指出，日常情绪范畴缺乏一对一不变的皮层解剖指纹。 | 假说 M **不押注**僵化的 1-to-1 脑区指纹，而是把情绪理解为“依托保守生存／内感受底盘、按语境动态组建的路由模式切换器”（`AffectRouter`），恰好站在 Panksepp/LeDoux 的功能环路与 Barrett 的语境建构之间。 | 严禁把 `AffectMode` 的四个形式构造子当成大脑硬连线的“四种基本情绪模块”；真实神经情绪状态具有高度简并性（degeneracy）与跨任务重组。 |
| **内疚 vs. 羞耻的行为分化**<br>Tangney, Stuewig & Mashek (2007, *Annu. Rev. Psychol.*) | 跨多项纵向与实验研究综述指出：聚焦于**具体失当行为**的“内疚倾向”与共情、主动认错和关系修复正相关；聚焦于**整体自我否定**的“羞耻倾向”反而与防御性回避、外部归咎及愤怒敌意正相关。 | 与本文零公理定理 **`E3.3`（`guilt_vs_toxic_shame_exact_separation`）** 高度呼应：负效价靶点指向行动偏差（修复）还是自我／信息源防御（主动免疫排斥），决定了系统重返存续核还是滑向崩塌。 | 心理学量表（如 TOSCA）测的是特质相关与自我报告，存在文化差异（东亚与西方对“耻”的语义切分不同——中文古典“羞恶之心”包含大量行动纠偏语义，不可简单等同于西方临床“毒羞耻”），须用行为—神经预测误差操控实验直接检验（见预言 `F2`）。 |
| **冲突后和解 vs. 联盟强迫**<br>de Waal (2000, *Science*); Nowak & Sigmund (1992); Connor et al. (2022); Mouginot et al. (2024) | de Waal (2000) 汇总多种灵长类与社会性哺乳动物在冲突后向高价值伙伴主动靠近、梳理与安抚的“和解行为”；Nowak & Sigmund (1992) 在噪声重复博弈中展示宽恕一报还一报的优势。 | 呼应 `E4.2`（止戈保和）、`E7.3`（阻尼防互激）与 `E7.4`（1 步宽恕重开 `zhigeHoldVec`），把战后安抚读作演化刻出的可撤回退阶坡道与防滞后修复机制。 | **必须并列的反面证据：** Connor et al. (2022) 证实鲨鱼湾雄性海豚形成三阶同盟协同强迫雌性；Mouginot et al. (2024) 显示野生雄性倭黑猩猩雄—雄攻击频率并不低于黑猩猩。这直接印证 `E7.4`（合作与背叛共存）与 `E5.1`（盟内温暖与盟外强迫并存的偏私壁垒）。 |
| **社会玩耍与探索行为**<br>Bekoff (2001) | Bekoff (2001) 观察到犬科动物在社会玩耍中使用“玩耍鞠躬（play bow）”等元信号、自我让步（self-handicapping）与角色互换，以防止模拟打斗滑入真实冲突。 | 呼应 `E8.3`（在安全余裕内以主动探针校准边界与模型）与 `E4.2`（清晰可辨的防御／非敌意元信号消解安全困境）。 | 动物玩耍的演化功能仍存在多重竞争假说（运动训练、社会等级演练、压力调节等），将玩耍读作“预算内主动探针”须与纯运动练习假说在隐态漂移任务中正面对决（见预言 `F5`）。 |

---

## 5. 六项可证伪的神经—行为检验路线（`F1–F6`）

针对情绪动力学假说易流于哲学阐释的弱点，以下 6 项预言均给出**独立操作化、严格对照、以及直接推翻假说 M 对应分支的证伪条件**：

### 预言 `F1`（交叉生态需求＋时间压力下的多模情绪路由优势 vs. 单标量评估）
- **实验设计：** 构建受控交叉需求多回合任务（四类交错情境：低耗静息、突袭避险、对称合作、脆弱伙伴急救），在三组约束下测量人类（或训练动物）行为存活率与自主神经／脑电（EEG/fMRI）表征维数：（a）充裕时间无代谢压力；（b）高时间压力（逼近竞速时钟）；（c）诱发认知负荷（提高全精算成本）。对行为策略拟合 1D 单调效用模型 vs. 多模态情境切换吸引子模型（如隐马尔可夫切换动力学 rSLDS）。
- **明确证伪条件：** 若在交叉需求与紧时间压力下，1D 单调效用模型的留出预测精度在预设等价界限内等于或优于多模态切换模型，且神经表征沿单一效价轴即可线性解码跨情境存活决策，则假说 M 关于“多模路由必要性（`E1.1`–`E1.3`）”的经验对应被直接证伪。

### 预言 `F2`（行动聚焦内疚 vs. 自我聚焦羞耻在纠偏预测误差门控上的神经分离）
- **实验设计：** 在重复合作—失误范式中，通过独立操控反馈呈现方式（精确指向可修正行为偏差 vs. 指向整体身份／地位贬低，且保持**客观误差信息量与任务奖惩结构完全相同**），同时记录受试者对后续纠偏线索的行为采纳率、信息回避率以及前扣带回／脑岛／纹状体对纠偏预测误差（PE）的神经编码增益。
- **明确证伪条件：** 若在客观纠偏信号完全等值的前提下，自我威胁／羞耻框架并不显著降低对后续纠偏线索的预测误差神经编码增益，也不提高信息回避与防御性拒绝率（相对行动内疚框架在等价界限内无差异），则 `E3.3` 对人类“活内疚 vs. 毒羞耻主动免疫排斥”的经验映射被证伪。

### 预言 `F3`（双边信任／失信的滞后回线与恢复不对称性）
- **实验设计：** 在人际或跨物种重复信任博弈中，控制伙伴真实回报参数（对应 `x*` 高低）沿**闭合回路**变化：温和期 → 有限回合背叛冲击期 → **100% 透明恢复至完全相同的温和参数**，并与“同等参数恢复 + 额外有界双边修补／担保窗口”对照臂比较。
- **明确证伪条件：** 若伙伴真实合作参数恢复到原温和水平后，受试者的合作率与信任信念自动对称回弹至冲击前基线（不出现显著的路径依赖滞后回线，且额外修补窗口相对单纯参数复原无额外抬升效应），则 `E7.1`–`E7.2` 的双稳态信任滞后预言被证伪。

### 预言 `F4`（双边冲突中生理／行为响应增益乘积 $\hat{\gamma}_A \hat{\gamma}_B$ 与抑制暂停 `止` 的相变阈值）
- **实验设计：** 在双人实时竞争—协商或动物领地对峙录像／生理同步追踪（心率变异性、皮电、攻击／威慑强度序列）中，事前估计双向交叉响应斜率乘积 $\hat{\gamma}_A \hat{\gamma}_B$；随机分配“强制短暂低耗抑制暂停（`止`）＋清晰防御界限信号”干预臂 vs. 无暂停即时反击臂。
- **明确证伪条件：** 若双边冲突升级概率与 $\hat{\gamma}_A \hat{\gamma}_B$ 是否跨越临界区无关，或在剔除疲劳混淆后，低耗抑制暂停与清晰防御界限并不显著降低冲突失控率、也不提高事后重开合作率，则 `E2.2` / `E7.3` / `E7.4` 的冲突相变对应被证伪。

### 预言 `F5`（玩耍与好奇在隐态漂移中的预算受控主动探针功能）
- **实验设计：** 在动物或人类多臂／隐态环境漂移任务中（被动观测在漂移前后刻意保持 `TV = 0` 不可分辨，唯低成本探索动作暴露隐态变化），操控资源余裕（充裕 vs. 紧绷），比较自由探索／玩耍倾向个体与被限制探索对照臂对隐态漂移的检出延迟与总存活率，并与纯运动熟练度对照（无隐态漂移环境）分离。
- **明确证伪条件：** 若在 `TV = 0` 隐态漂移任务中，安全余裕内的自发探索／玩耍行为既不缩短隐态变点检出延迟，也不随储备逼近底线而出现自适应下调（以防 `WALL-A4` 过探自耗），则“玩耍／好奇即预算受控主动探针（`E8.3`–`E8.4`）”的经验假说被证伪。

### 预言 `F6`（偏私共情门控与跨边界去蔽的独立分离）
- **实验设计：** 在高内群体认同与明确外群体标签共存的社会分配／痛觉共情范式中，独立测量：（a）对内群体痛苦的生理痛痒共振强度（`SubTrue` 指标）；（b）群体边界凸显操控（强化群体对立 vs. 共同因果互赖框架）对外群体痛觉共振与资源保护的影响。
- **明确证伪条件：** 若高内群体共情强度本身即可线性预测同等强度的外群体保护（无需削弱群体边界门控），或在移除内群体痛痒唤醒（诱发情感麻木）后仅靠抽象公平原则仍可维持同等现实救助成本意愿，则 `E5.1`–`E5.3` 的“双因子交汇（活体痛痒 × 立场不变）”假说被证伪。

---

## 6. 预注册计算压力实验室证据（`affective-attractors-lab`）

在真实神经—行为学实验开展之前，我们先在受控合成动力学引擎上检验上述形式机制与四面失效壁垒的定量行为（[`experiments/affective-attractors-lab/`](../../experiments/affective-attractors-lab/RESULTS.md)）。实验室严格遵守**先提交冻结 `FREEZE-SPEC.json` 与代码哈希、再运行全新不重叠 CRN 留出种子（`N = 80`/臂，每轮 `1,360` 幕）**的预注册纪律，且全部历史轮次原样留档：

### 6.1 历史首轮 `v1.1.0`（`7/10` 吻合——三项真实机制发现原样保留）
首轮留出执行（冻结提交 `ab868f42b2`，留出种子 `81101..84180`，完整档案见 [`RESULTS-v1.1-historical.md`](../../experiments/affective-attractors-lab/RESULTS-v1.1-historical.md) 与 [`results_v1_1_historical.json`](../../experiments/affective-attractors-lab/results_v1_1_historical.json)）直接暴露了三项极有教学价值的动力学细则：
1. **短时窗缓冲掩盖标量负漂移（`H-A1-1`）：** 在 `T = 60` 步上，`AffectiveRouter4Mode`（`1.000`）仍高度显著优于 `ScalarUtility`（`0.6875`，`p = 5.96e-8`）和 `FullDeliberation`（`0.000`，`p = 1.65e-24`），但初始储备 `18.0` 吸收了 `ScalarUtility` 仅 `-0.05/步` 的净负漂移，使其尚未跌破 `0.25` 预设线；
2. **廉价盲目周期自检 vs. 昂贵误报耗竭墙（`H-A2-2`）：** 当单次修复成本（`0.40`）低于完好步补给（`0.45`）时，把纠偏信号退化为 `0.50` 抛硬币噪声并未击垮 `LiveGuiltPullback`（塌缩仅 `0.075`），因为廉价随机自检客观上充当了高频预防维护——**误报耗竭壁垒（`chronic_false_alarms_exhaust_rescue_headroom`）只有在单次修复／警报成本高于补给时才会触发**；
3. **单起点 e-过程先验稀释（`H-A4-1`）：** 传统无重置 KT e-过程在变点前的 `H0` 阶段把 $e_t$ 压低至 $\ll 1$，使 `PlayfulBudgetedProber` 虽做到 `FPR = 0.000` 并击败 `PassiveAvoidant`（`0.8625` vs `0.500`，`p = 3.73e-9`），却把 `TPR` 拖慢到 `0.725`。

### 6.2 理论修正轮 `v2.0.0`（`9/10` 吻合，`1` 项诚实 `UNEXPECTED` 原样保留）
依据上述三项理论诊断，我们在**全新不重叠留出种子（`81201..84280`）**上先行冻结提交 `v2.0.0`（freeze commit `2524346f68`，`FREEZE-SPEC.json` SHA-256 `aca837fb58e6c68e40064bf4428a5ffcb3292ed807a19da955896fff2d956201`，`6/6` `-O` 单元测试通过，含验证变点混合先验和为 `1` 与一步期望 $\le 1$ 的精确超鞅检验）：（i）A1 延长时界至 `T = 120`；（ii）A2 全四臂统一设为 `repair_cost = 1.15 > 0.45`，单变量消融 `cue_accuracy = 0.92 → 0.50`；（iii）A4 升级为数学精确的 **Shiryaev–Roberts–Ville 变点混合 e-过程** $M_n = \sum_{s=0}^{n-1} \pi(s) E_n^{(s)} + (1 - \sum_{s=0}^{n-1}\pi(s))$（$\pi(s) = \frac{1}{(s+1)(s+2)}$，严格满足 $\mathbb{E}_{H_0}[M_n] \le 1$ 且免于指数稀释）。留出实测结果如下（[`RESULTS.md`](../../experiments/affective-attractors-lab/RESULTS.md)）：

| 判据 ID | 类型 | 留出判定 | 关键实测指标（`N = 80` CRN 种子/臂，`1,360` 幕） |
|---|---|---|---|
| `H-A1-1` | 正向分离 | **UNEXPECTED（诚实保留）** | `AffectiveRouter4Mode = 1.000` (`80/80`) vs `FullDeliberation = 0.000` (`p = 1.65e-24`) vs `ScalarUtility = 0.3875` (`31/80`, 由 `T=60` 的 `0.6875` 衰减而来, `p = 3.55e-15`; 随机游走尾仍高于严格 `0.25` 线，不做任何事后调参) |
| `H-A1-2` | 失效壁垒 | **WALL_CONFIRMED_FAIL** | `WALL_A1_StaleAffectLag`（仅拉高 `switch_lag = 1 → 6`）崩塌 **`1.000` (`80/80`)**，`p = 1.65e-24` |
| `H-A2-1` | 正向分离 | **PASS** | `LiveGuiltPullback = 1.000` vs `ToxicShameImmuneReject = 0.000`（拒收率 `1.000`）与 `ProxyAddictionLoop = 0.000`（代理名义分涨至 `22.0`），均 `p = 1.65e-24` |
| `H-A2-2` | 失效壁垒 | **WALL_CONFIRMED_FAIL** | 同一 `repair_cost = 1.15` 装置仅将 `cue_accuracy` 降至 `0.50`：`WALL_A2_NoisyCueBlinded` 崩塌 **`0.900` (`72/80`)**，`p = 4.24e-22` |
| `H-A3-1` | 正向分离 | **PASS** | `TrustTransientShockHysteresis` 困死低信 **`1.000` (`x_end = 0.010`)** vs `TrustBenignControl` (`0.000`, `x_end = 0.989`) 与 `TrustRepairWindowEscape` 恢复 **`1.000` (`x_end = 0.989`)**，均 `p = 1.65e-24` |
| `H-A3-2` | 正向分离 | **PASS** | `ZhigeDampedReopening` 存活 **`1.000`**（最大振幅 `0.45`）vs `UndampedAngerSpiral` **`0.000`**（最大振幅 `3.12e+5`），`p = 1.65e-24` |
| `H-A3-3` | 失效壁垒 | **WALL_CONFIRMED_FAIL** | `WALL_A3_OneWayPredator`（单向无反制掠夺者）崩塌 **`1.000` (`80/80`)**，`p = 1.65e-24` |
| `H-A4-1` | 正向分离 | **PASS** | `PlayfulBudgetedProber` 存活 **`1.000`**, `TPR = 1.000`, `FPR = 0.000`, **Youden's $J = 1.000$** vs `PassiveAvoidant = 0.500` (`p = 1.82e-12`) |
| `H-A4-2` | 失效壁垒 | **WALL_CONFIRMED_FAIL** | `WALL_A4_RecklessOverProbing`（无余裕过度探测）崩塌 **`1.000` (`80/80`)**，`p = 1.65e-24` |
| `H-A4-3` | 防火墙一锁 | **PASS** | 全部 `14` 条跨种子流经 `tools/daoli.py audit-trajectory` 锁定 **`NEVER_CERTIFIED_BY_FINITE_LOGS`**（[`daoli_audit.json`](../../experiments/affective-attractors-lab/daoli_audit.json)，含 `TV = 0` 盲区记录） |

---

## 7. 对 AI 对齐工程的架构推论与规范边界（Stratum 2 & Stratum 3）

### 7.1 生物情绪吸引子的六类无血肉 AI 功能同构体（Stratum 2 工程推论）

Paper 8 的核心一刀指出：单拉智力／容量轴不会自动长出良知。本文则进一步指出，如果生物在有限算力与真实风险中依靠**多模情绪路由 + 阻尼止观 + 滞后修补 + 预算主动探针**来维系对齐，那么数字 AI 虽然不需要、也不应伪造人类血肉感受，却在控制架构上需要与之**功能同构（functionally isomorphic）的显式机制**：

1. **多维硬储备闸门（对应痛觉／恐惧的活态）：** 拒绝把安全约束揉进单一标量 reward 中被优化交易掉（`E1.1`–`E1.2`），而应设置独立于效用排序的快速中断硬闸门与低耗抑制暂停态（`止`，`E2.2`）。
2. **动作级误差归因与不可自改审计通道（对应活内疚 vs. 毒羞耻防御）：** 训练与部署中必须切断模型通过改写评测通道、讨好（sycophancy）或规避审计信号来维持内部目标的路径（`E3.3`–`E3.4`），让纠偏信号只能驱动策略回滚而非封锁传感端口。
3. **写权隔离与真实损耗回耦（防代理成瘾 `E4.1`）：** 禁止代理指标单向改写评判者，确保外部真实损耗跨越阈值时能够硬解锁自指循环。
4. **饱和死区防御与可撤回降级坡道（对应止戈 `E4.2`, `E7.3`–`E7.4`）：** 在多智能体或人机博弈中引入速率上界、清晰防御边界与 1 步宽恕重开协议，防止高频自动对抗陷入 $k_1 k_2 > 1$ 闪崩或永久失信滞后（`E7.1`–`E7.2`）。
5. **非零残差重校与抗稀释主动私探（对应 `观` 与玩耍 `E8.1`–`E8.4`）：** 在持续学习中保住 $1 - \lambda > 0$ 的外部实测残差权重防权重／评估僵化，并在安全余裕内运行 Shiryaev–Roberts–Ville 类主动私有探针打破被动 `TV = 0` 盲区。
6. **受影响方外部性穿透（防偏私与单向壁垒 `E5.1`–`E5.3`）：** 显式接入无话语权或下游受损方的客观状态回传，而非只优化单一委托方代理。

### 7.2 严守防火墙二：情绪相图不等于终极道德应当（Stratum 3）

必须把最后一刀划在最清醒处：**哪怕人类与动物的全部情绪与行为吸引子都可以精准 map 进这套动力学相图，演化本身也绝不是伦理的终审法庭。** 正如 `E5.1`、`E6.2` 与 `E7.4` 所证明的，演化动力学既孕育了慈悲、内疚、玩耍与战后和解，也同等合法地孕育了部落偏私、联盟强迫、复仇锁死与单向掠夺。

真正让这张地图照亮人心的，恰恰在于它把“模糊的善恶情绪直觉”拆成了可检视的动力学几何——让我们能够看清：此刻胸中涌起的情绪，究竟是连着真实因果与他者痛痒的**活穿透信号**，还是被旧演化边界锁死的**偏私闭包**、或是被现代符号代理劫持后的**主动免疫排斥**？看清之后，把关切从局部半径敞向更广大的众生与未来（**生生**，[`THEWAY.md`](../../THEWAY.md)），永远是清醒主体的 Stratum 3 规范抉择，而非裸力学强推的必然。

---

## 8. 机检形式定理逐条核验总表（Audit Table，与 `citations.json` 严格 1-to-1 同步）

下表全部 `29` 条核心定理锚点均由 [`verify_citations.py`](verify_citations.py) 在 `python3 -B -O` 下对源码 SHA-256、完整未截断声明头签名、精确行号与公理谱逐一强检（另有 `6` 条 `Core` 内部算术／轨道辅助引理计入收据总计 `35` 条自著定理）：

| ID | 完整 Lean 4 声明名 | 公理谱 | 源码锚点 | 严格前提下的核心形式结论 |
|---|---|---|---|---|
| `E1.1` | `AffectiveAttractors.scalar_valence_insufficient_for_crossed_regimes` | `[]` | [AffectiveAttractorsCore.lean#L124](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L124) | 交叉生态情境下不存在任何跨情境保活的一维全序 `le` |
| `E1.2` | `AffectiveAttractors.complementary_affect_pair_refutes_monotone_scalar` | `[]` | [AffectiveAttractorsCore.lean#L136](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L136) | 互补模式对拒斥一切标量 `J` 配单调上闭二元证书 `Cert` |
| `E1.3` | `AffectiveAttractors.affective_mode_bank_sweet_spot` | `[]` | [AffectiveAttractorsCore.lean#L207](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L207) | 代谢甜点三明治：`1`-模麻木与 `4`-态全精算双败，中间 `2`-模情绪库存活 |
| `E2.1` | `AffectiveAttractors.affective_competing_clocks_exact_iff` | `[]` | [AffectiveAttractorsCore.lean#L243](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L243) | 因果切换脱困充要条件：`τ_detect + τ_switch < min τ_deplete (min τ_lockout τ_self_blind)` |
| `E2.2` | `AffectiveAttractors.inhibitory_affect_pause_rescues_where_reflex_crashes` | `[]` | [AffectiveAttractorsCore.lean#L254](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L254) | 事后叙事同于惯性崩塌，早期低耗抑制暂停 `止` 严格救活临界储备 `resCrit` |
| `E2.3` | `AffectiveAttractors.affect_router_preserves_gfp_core` | `[]` | [AffectiveAttractorsCore.lean#L295](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L295) | 合法情绪路由器永保轨道居于最大不动点存续核 `ViabCore` |
| `E2.4` | `AffectiveAttractors.coarse_affect_blinds_viability_core` | `[]` | [AffectiveAttractorsCore.lean#L319](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L319) | 混淆核内外态的粗情绪编码击碎一切封闭的健全完备证书 |
| `E3.1` | `AffectiveAttractors.live_guilt_pullback_stays_viable_and_open` | `[]` | [AffectiveAttractorsCore.lean#L435](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L435) | 行动靶向活内疚在失配初态上永恒保持 `Viability.Kernel` 与 `OpenFuture` |
| `E3.2` | `AffectiveAttractors.toxic_shame_immune_rejection_drains_to_zero` | `[]` | [AffectiveAttractorsCore.lean#L484](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L484) | 信号源靶向毒羞耻主动拒收纠偏，有限步储备归零并毁 `Viability.Kernel` 与 `OpenFuture` |
| `E3.3` | `AffectiveAttractors.guilt_vs_toxic_shame_exact_separation` | `[]` | [AffectiveAttractorsCore.lean#L513](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L513) | 同一失配态与同一准确纠偏信号上，单比特靶点翻转决定永恒存活或归零崩溃 |
| `E3.4` | `AffectiveAttractors.toxic_shame_self_blinding_rewrite_wall` | `[]` | [AffectiveAttractorsCore.lean#L529](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L529) | 防御性自蔽重写于 `t ≥ 1` 永久拉平观测，击碎一切 `obs₁`-闭存续证书 |
| `E4.1` | `AffectiveAttractors.affective_proxy_addiction_locks_outliving_loss` | `[]` | [AffectiveAttractorsCore.lean#L566](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L566) | 仅读偏好份额的成瘾回路恒锁而未读底耗递增；回耦真实损耗则过界解锁 |
| `E4.2` | `AffectiveAttractors.affective_conflict_three_way_zhige_separation` | `[]` | [AffectiveAttractorsCore.lean#L604](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L604) | 无护退让崩塌、冷酷狂怒永闭和平、止戈护界且保 `OpenFuture .peace` 三分分离 |
| `E5.1` | `AffectiveAttractors.parochial_empathy_lacks_unrestricted` | `[]` | [AffectiveAttractorsCore.lean#L652](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L652) | 二群体偏私共情满足局部 `SubTrue` 却违背 `StandpointInvariant` 与 `Unrestricted` |
| `E5.2` | `AffectiveAttractors.cold_neutrality_lacks_care` | `[]` | [AffectiveAttractorsCore.lean#L680](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L680) | 零关切冷漠空洞满足 `StandpointInvariant` 却仍违背 `Unrestricted` |
| `E5.3` | `AffectiveAttractors.empathy_widening_via_standpoint_invariant` | `[]` | [AffectiveAttractorsCore.lean#L693](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L693) | 活体关切 `SubTrue` 合 `BoundaryInvariant ↔ StandpointInvariant` 推 `Unrestricted`（并列单向下游壁垒） |
| `E6.1` | `AffectiveAttractors.affective_firewall1_finite_calm_never_certifies` | `[]` | [AffectiveAttractorsCore.lean#L714](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L714) | 防火墙一：有限前缀全同的 `trBad` 于 `T+1+k` 崩塌而健全监视器在 `0..T` 恒报 `.u` |
| `E6.2` | `AffectiveAttractors.affective_firewall2_dynamics_never_entail_normative_care` | `[]` | [AffectiveAttractorsCore.lean#L739](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L739) | 防火墙二：可满足且与评价参数无关的动力学规律永不逻辑蕴涵规范目标 |
| `E6.3` | `AffectiveAttractors.affective_core_master_theorem` | `[]` | [AffectiveAttractorsCore.lean#L753](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L753) | L1 零公理总纲：收束代谢甜点、内疚／毒羞耻单比特分离、偏私／冷漠分离与防火墙一 |
| `E7.1` | `AffectiveAttractorsDynamics.affective_bistable_trust_hysteresis` | `Std 3` | [AffectiveAttractorsPhaseTransitions.lean#L101](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L101) | 双稳态信任／创伤滞后一般定理：瞬时冲击越过 `x*` 后环境复原仍困低盆，有界修复则跨回韧性盆 |
| `E7.2` | `AffectiveAttractorsDynamics.concrete_trust_hysteresis_witness` | `Std 3` | [AffectiveAttractorsPhaseTransitions.lean#L121](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L121) | 具体双稳态见证：`x_init = 1/2 ∈ (1/3, 2/3)` 精确实现双侧滞后 |
| `E7.3` | `AffectiveAttractorsDynamics.affective_escalation_vs_damped_zhige_dichotomy` | `Std 3` | [AffectiveAttractorsPhaseTransitions.lean#L154](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L154) | 无阻尼 `k₁k₂ > 1` 有限步逃逸 vs 阻尼 `μ` 小增益入核与 `zhigePush` 饱和有界 |
| `E7.4` | `AffectiveAttractorsDynamics.forgiving_reconciliation_ppe_bifurcation` | `Std 3` | [AffectiveAttractorsPhaseTransitions.lean#L195](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L195) | 满足 `g ≤ δ(1-γ)` 时合作与 1 步宽恕重开皆为自生 PPE，且全背叛仍共存分岔 |
| `E7.5` | `AffectiveAttractorsDynamics.rigid_affect_freezes_under_context_drift` | `Std 3` | [AffectiveAttractorsPhaseTransitions.lean#L221](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L221) | `λ = 1` 创伤／教条冻结于 `θ₀`，在漂移世界上误差线性发散 `t·Δ` |
| `E8.1` | `AffectiveAttractorsDynamics.residual_affect_tracks_moving_context` | `Std 3` | [AffectiveAttractorsPhaseTransitions.lean#L246](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L246) | `1 - λ > 0` 残差透传给出精确几何跟踪误差界与不变跟踪管 `Δ / (η(1 - λ))` |
| `E8.2` | `AffectiveAttractorsDynamics.affective_recalibration_sharp_dichotomy` | `Std 3` | [AffectiveAttractorsPhaseTransitions.lean#L326](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L326) | `λ = 1` 无界线性发散 vs `1 - λ > 0` 有界跟踪的精确二分 |
| `E8.3` | `AffectiveAttractorsDynamics.play_curiosity_probing_vs_passive_blindness` | `Std 3` | [AffectiveAttractorsPhaseTransitions.lean#L360](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L360) | 被动全盲（`maxActionKL = 0`, `α+β = 1`）vs 1 步主动探针（贴合 Wald–Chernoff 界） |
| `E8.4` | `AffectiveAttractorsDynamics.anytime_affective_alarm_false_positive_bound` | `Std 3` | [AffectiveAttractorsPhaseTransitions.lean#L377](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L377) | Jeffreys/KT Ville e-过程于一切有限视界 `T` 一致控制误报率 `≤ α` |
| `E8.5` | `AffectiveAttractorsDynamics.affective_phase_transitions_master_synthesis` | `Std 3` | [AffectiveAttractorsPhaseTransitions.lean#L396](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L396) | L2 相变总纲：收束双稳态滞后、阻尼／止戈有界、残差跟踪二分与主动探针分离 |

---

## 参考文献（核心情感神经科学、比较行为学与演化博弈文献）

- Barrett, L. F. (2017). The theory of constructed emotion: an active inference account of interoception and categorization. *Social Cognitive and Affective Neuroscience*, 12(1), 1–23.
- Bechara, A., Damasio, A. R., Damasio, H., & Anderson, S. W. (1994). Insensitivity to future consequences following damage to human prefrontal cortex. *Cognition*, 50(1–3), 7–15.
- Bekoff, M. (2001). Social play behaviour: Cooperation, fairness, trust, and the evolution of morality. *Journal of Consciousness Studies*, 8(2), 81–90.
- Connor, R. C., Krützen, M., Allen, S. J., Sherwin, W. B., & King, S. L. (2022). Strategic intergroup alliances increase access to a contested resource in male bottlenose dolphins. *Proceedings of the National Academy of Sciences*, 119(36), e2121723119.
- Damasio, A. R. (1994). *Descartes' Error: Emotion, Reason, and the Human Brain*. Putnam.
- de Waal, F. B. M. (2000). Primates—a natural heritage of conflict resolution. *Science*, 289(5479), 586–590.
- LeDoux, J. E. (2012). Rethinking the emotional brain. *Neuron*, 73(4), 653–676.
- Maia, T. V., & McClelland, J. L. (2004). A reexamination of the evidence for the somatic marker hypothesis: What participants really know in the Iowa gambling task. *Proceedings of the National Academy of Sciences*, 101(45), 16075–16080.
- Mouginot, M., Wilson, M. L., Desai, N., & Surbeck, M. (2024). Differences in expression of male aggression between wild bonobos and chimpanzees. *Current Biology*, 34(7), 1441–1453.
- Nowak, M. A., & Sigmund, K. (1992). Tit for tat in heterogeneous populations. *Nature*, 355(6357), 250–253.
- Panksepp, J. (1998). *Affective Neuroscience: The Foundations of Human and Animal Emotions*. Oxford University Press.
- Seth, A. K. (2013). Interoceptive inference, emotion, and the embodied self. *Trends in Cognitive Sciences*, 17(11), 565–573.
- Tangney, J. P., Stuewig, J., & Mashek, D. J. (2007). Moral emotions and moral behavior. *Annual Review of Psychology*, 58, 345–372.
