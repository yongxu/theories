# 从情绪与心智吸引子到缘起共舞：局部理性、无我边界与生生不息的完整形式化叙事

> **英文副标题**　*From Affective and Cognitive Attractors to Interconnected Becoming: A Unified Machine-Checked Narrative of Local Rationality, Non-Self Boundaries, Living Dance, and 生生不息*  
> **系列编号**　Paper 14（贯通 `EA1` Paper 9、`EA2` Paper 10 与 `EA3` `InterconnectedBecoming` 的三部曲综合论文）  
> **问题溯源**　[2026-12-03 缘起共舞与生生不息原话](../../sources/15-codex-theory-conversations/2026-12-03-interconnectedness-non-self-dance-and-shengsheng.md) · [2026-12-04 三部曲叙事总览与论文指令](../../sources/15-codex-theory-conversations/2026-12-04-ea123-unified-narrative-overview-and-paper.md)  
> **共同署名**　[COMMONS.md](../../COMMONS.md)  
> **面向读者的十分钟总览**　[中文总览](../../theories/becoming/topics/FROM-AFFECT-TO-LIVING-DANCE.zh.md) · [English Overview](../../theories/becoming/topics/FROM-AFFECT-TO-LIVING-DANCE.md)  
> **本地状态**　按 `AGENTS.md` 规则 7，本文与全部校验工具仅存于本地 Mac，未推送、未外发。核验入口见 [README.md](README.md)。  
> **文档轨道（Track C）**　本文作为仓库内部研究与三部曲综合文档原位保留（Track C internal repository documentation），持续随实证盲测与形式审计更新。

---

## 摘要

一个在有限资源与持续变化中行动的有限心智（人或人工智能），为什么同一套看似“局部精准”的策略，在一种动力学里能让自身安然无恙、在另一种动力学里却会反噬自身？把本仓库连续推进的三项机检研究——**`EA1`（`AffectiveAttractors`，37 条定理 + `v2.0.0` 压力实验室，[Paper 9](../affective-attractors-and-moral-alignment/paper-zh.md)）**、**`EA2`（`CognitiveAttractors`，38 条定理 + `v1.0.0` 压力实验室，[Paper 10](../cognitive-attractors-and-theory-of-mind/paper-zh.md)）** 与 **`EA3`（`InterconnectedBecoming`，38 条定理，[缘起共舞技术页](../../theories/becoming/topics/INTERCONNECTED-BECOMING.zh.md)）**——合为一条完整叙事，正是在追问这条贯穿始终的主线：**当伙伴的再生供养一旦中断，“自我”的命运究竟会发生什么变化？**

三部曲合计包含 **113 条 Lean 4（`v4.30.0-rc2`）自著定理**（`81` 条严格 `[]` 零公理 L1 核心定理 + `32` 条标准 Mathlib 三公理 L2 离散时间实数定理）与 **2,720 幕预注册合成压力实验**。两座冻结实验室的精确账目为 **`19/20` 项冻结判据吻合**（`8/9` 项正向机制分离 + `8/8` 面预期失败墙 + `1/1` 项设定反例防火墙见证 + `2/2` 项 `daoli.py` 日志审计锁；历史 `EA1 v1.1.0` 轮为 `7/10`，`v2.0.0` 诚实保留唯一未达标项 `H-A1-1` 与噪声线索墙 `72/80` 塌缩）。

叙事分三幕展开：**第一幕（`EA1`）**在形式模型中证出语境无关单标量比较的障碍与 `4`-微态三划分代谢甜点，并据此在 Stratum 2 提出六族情绪作为低延迟多维路由接口的可证伪假说（假说 `M`），对照活穿透与死锁/劫持两面。**第二幕（`EA2`）**把分析扩至参照更新、相对位次与递归视角（假说 `M2`），并在高潮处立起**马基雅维利防火墙**：在一个设定固定一阶读心准确度（`tomAccurate := true`）且伙伴归零不影响己方再生的解耦模型中，局部读心准确与自身存续永不蕴含关爱伙伴。**第三幕（`EA3`）**引入显式的**不可替代阈值供养耦合前提**（仅当 `floor ≤ partnerRes` 时维持己方再生）后，同一套榨取策略虽在 `floor ≤ r₀B` 时于第 1 步先得即时收益，终必在伙伴跌破底线触发 `upkeep` 失血后击穿己方底线；而“稳定而又不断变化，就像跳舞一样”被形式化为 **`LivingDance`**（可行域 + 可达非僵死 + 多元相态永可重入），并据此重审第一、二幕的知足、嫉妒、猜疑与无我。最后，本文以**三类因果划分**（持续/退役/永不供养者）、**视界贴现代数临界点** $\beta_{\mathrm{crit}} = \mathrm{bonus}/(\mathrm{bonus} + (v_{\mathrm{coop}} - v_{\mathrm{post}}))$ 与**正交两道防火墙**收束全图：防火墙 1 对任意有限时域 `T` 构造出在 `0..T` 完全不可区分的轨迹对，证明可靠监测器在该共享前缀上必输出未决 `.u`；防火墙 2 标明，**在全覆盖与各立场均具活体关切 `SubTrue` 的前提下**，从护己供养闭包跃升至无限制的**生生不息**（`Unrestricted`），精确只差公开站立于三阶的**边界不变性 `BoundaryInvariant`（等价于 `StandpointInvariant`）**。§8 给出跨全部 6 个 Lean 源文件与 3 份验证收据的 **38 条核心定理审计总账**。

---

## 0. 认识论契约（3 Strata + 2 Firewalls）

本文力求让不同背景的人类读者一口气看懂全剧脉络，同时严守本仓库的四层逻辑边界：

| 层级 | 本文所涉可核验对象 | 精确边界与反漂移红线 |
|---|---|---|
| **Stratum 1 · 形式数学内核** | `EA1`（37 条）+ `EA2`（38 条）+ `EA3`（38 条）= **113 条** Lean 4 机检定理（§8 锚定其中 **38** 条关键脊梁） | 每条定理仅在其显式状态、转移、初值、参数与观察模型下成立。81 条 L1 核心定理严格 `[]` 零公理；32 条 L2 离散时间实数（`ℝ`）定理仅用标准三公理 `{Classical.choice, Quot.sound, propext}`。 |
| **Stratum 2 · 经验接触与工程** | 六族假说 `M`、九族假说 `M2`、`affective-attractors-lab`（`v2.0.0`，`1,360` 幕，`9/10`）、`cognitive-attractors-lab`（`v1.0.0`，`1,360` 幕，`10/10`）、拟议人类实验 `F1–F12` 及 AI 对齐五原则 | 情绪/认知家族映射与面向高能力 AI 的工程外推属于可证伪经验假说或工程推论，而非关于人类大脑或大模型的数学定理。合成实验室仅检验指定规则与失败墙的后果；**防火墙 1（Rule 2）**锁定 `NEVER_CERTIFIED_BY_FINITE_LOGS`。 |
| **Stratum 3 · 公开规范提议** | “珍视存续本身”的目标设定，以及在单向下游与退役供养者面前公开承担的 **`生生不息`**（`Unrestricted`） | **防火墙 2（`ParamIndep` + 可满足见证 + 同一动力学反赋值 `¬ Target v₀`）**：纯描述律与局部准确度永不自动蕴含关爱他者；预防性保全多元生机与普遍对称均公开标明其规范或决策地位。 |
| **正交平面 · 跨传统译读** | 止、观、止戈、够、见贤思齐、缘起、无我、生生不息与形式结构对读 | 严格遵循三阶权威：Tier 1 = 已机检 Lean 签名 → Tier 2 = 带前提的中英释义 → Tier 3 = 非规范古典词源对读（仅作公共桥梁，不反推数学结论）。 |

---

## 1. 全剧总览：核心线索与三幕结构

把 [Paper 9](../affective-attractors-and-moral-alignment/paper-zh.md)、[Paper 10](../cognitive-attractors-and-theory-of-mind/paper-zh.md) 与 [INTERCONNECTED-BECOMING.zh.md](../../theories/becoming/topics/INTERCONNECTED-BECOMING.zh.md) 并置，一条清晰的问题轴把它们串成一体：**当行动改变下一次的储备、参照、信念，并且伙伴的存续直接耦合进己方的再生条件时，局部优化的成败究竟如何翻转？**

```mermaid
flowchart TD
    Q["核心主线：当伙伴的再生供养一旦中断，“自我”的命运会发生什么变化？<br/>有限心智如何在耦合与变化中不盲、不锁、不崩、也不滑向冷酷？"]

    subgraph ACT1["第一幕 · EA1（37 定理 · 实验室 v2.0.0 9/10）"]
        A1["语境无关单标量保序受阻；4 微态三划分呈居中代谢甜点（S1.1–S1.2）"]
        A2["Stratum 2 假说 M：情绪作为低延迟多维路由接口（活穿透 vs 死锁劫持）（S1.3–S1.10）"]
        A1 --> A2
    end

    subgraph ACT2["第二幕 · EA2（38 定理 · 实验室 v1.0.0 10/10）"]
        B1["Stratum 2 假说 M2：参照更新（知足 vs 棘轮）· 位次博弈（效法 vs 红皇后）<br/>· 视角编码与澄清探询（S2.1–S2.6, S2.8–S2.10）"]
        B2["悬崖 · 马基雅维利防火墙（S2.7）：<br/>解耦小我下，设定一阶读心准确 + 自身存续 永不蕴含 伙伴底线安全"]
        B1 --> B2
    end

    subgraph ACT3["第三幕 · EA3（38 定理 · 完整图景闭环）"]
        C1["翻转一 · 无我边界与耦合供养前提（S3.1–S3.3, S3.5）：<br/>边界只是认知切分；加入 floor ≤ partnerRes 阈值再生前提后，<br/>榨取在 floor ≤ r₀B 下 t=1 先甜，伙伴破线触发 upkeep 失血并击穿双方底线"]
        C2["翻转二 · 像跳舞一样 LivingDance（S3.4, S3.6）：<br/>L1 跨任意 env 保可行域、交替节律下满足 LivingDance；L2 独立实数递推证充分漂移分离"]
        C3["翻转三 · 站回耦合共舞重审旧模型（S4.1–S4.4）：<br/>静态定相 ≠ LivingDance · 零直接成本嫉妒反噬 · 零内在焦虑闭口脱节 · 未设供方底线的单向转移拖垮伴侣"]
        C4["终幕 · 三类因果划分 + 视界临界墙 + 正交两道防火墙（S5.1–S5.8）：<br/>持续/退役/永不供养者 · pvCoop > pvExtract ⇔ β > β_crit · 单向下游天花板<br/>+ 防火墙 1 共享前缀未决 + 防火墙 2（全覆盖与各立场活体关切 SubTrue 前提下）<br/>(∀ p, BoundaryInvariant …) ↔ StandpointInvariant，配 SubTrue 恰等价于生生不息"]
        C1 --> C2 --> C3 --> C4
    end

    Q --> A1
    A2 -->|"行动改写下次参照、位次与信念"| B1
    B2 -->|"追问：为何读准仍可榨干伙伴？显式检验解耦前提！"| C1
```

---

## 2. 第一幕（`EA1`）：单标量障碍、代谢甜点与情绪路由假说

在日常直觉与不少传统决策理论中，人们倾向于把一切价值压成一条语境无关的一维标量尺，把恐惧、愤怒、内疚、羞耻、恻隐与好奇视作干扰理性的噪声。`EA1`（[Paper 9](../affective-attractors-and-moral-alignment/paper-zh.md) · [九族地图](../../theories/becoming/topics/AFFECTIVE-ATTRACTORS.zh.md)）先在 Stratum 1 上证明一组精确的形式机制，再在 Stratum 2 提出**六族情绪路由假说（假说 `M`）**——认为情绪可被操作化地建模为低延迟、低功耗的多维存续路由接口（该生物解释属 Stratum 2 可证伪假说，而非关于人脑的纯数学定理）：

1. **语境无关单标量障碍与 `4`-微态三划分比较**
   - [`scalar_valence_insufficient_for_crossed_regimes`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L123)（`S1.1`）证明：在交叉生态情境下，不存在任何**语境无关的全序**能在所有指定情境上单调保持模式可行（注：依赖语境的标量打分仍可能可行，且即便出现平局也可违反保序蕴涵）。
   - [`affective_mode_bank_sweet_spot`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L206)（`S1.2`）在 `4`-微态装置上比较**三个具名划分**（预算 `4`，计入**安全底线 `1`**）：全压成 `1` 类的麻木划分在某态错配超支，区分全部 `4` 态的全量深思划分在每态均因维护开销超支，居中的 `2`-模划分使所有态的总负担留在预算内（该见证对比这三个具名划分，不宣称其为一切可能划分中的唯一最优或普遍深思定律）。
   - [`inhibitory_affect_pause_rescues_where_reflex_crashes`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L255)（`S1.3`）包含两组对照：对任意初值 `res₀`，旁观叙事轨与反射轨的**模式和储备**完全一致（叙事计数器仍记录时间）；在特定临界初值 `resCrit = floor + dFast + (lag - 1) * dHold + dGate`（前提 `0 < floor, 0 < dFast, 2 ≤ lag, dHold < dFast, dSafe ≤ renewSafe`）下，早期低耗抑制暂停（**`止`**）比无暂停门控急冲更能保住安全域。

2. **六族机制的活穿透与死锁/劫持对照（Stratum 1 机制 → Stratum 2 假说 `M`）**
   - **内疚 vs 毒羞耻**（`S1.4`，[`guilt_vs_toxic_shame_exact_separation`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L604)）：从失配且端口开放的初态 `⟨false, true, r⟩` 出发，在 `0 < floor`、`floor + rc ≤ r` 与**正持续损耗 `0 < d`** 下，健康内疚（`liveGuilt`）付费纠错、维持 `portOpen = true` 并保 `Viability.Kernel ∧ OpenFuture`；毒羞耻（`activeImmuneReject`）主动关闭端口 `portOpen := false`，并于有限步归零。
   - **代理成瘾保锁 vs 损耗解锁**（`S1.5`，[`affective_proxy_addiction_locks_outliving_loss`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L671)）：在 `Raises`、`ReadsShare`、偏好上闭与底耗累加前提下，**已处于锁死态**的规则会持续保锁（仅读偏好份额本身不构成进入锁死的证明）；第二分支给出一条**充分解锁条件**——当更新规则本身在越阈损耗下真正离开偏好集（`turns : ∀ p g', N ≤ p.2 → ¬ favours (hLoss p g')`），且在已越阈的时刻 `r`（`past : N ≤ b + r`）发生真实读步（`reads r = true`）时，规则于 `r + 1` 步转向。
   - **信任双稳态滞后**（`S1.8`，[`affective_bistable_trust_hysteresis`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L104)）：当初始信任 `x_init` 严格落于友善与冲击两临界点之间（`tippingPoint S_benign < x_init < tippingPoint S_shock`），存在有限冲击时长 `T_shock` 把系统压过友善阈值，此后即便恢复友善环境仍滞留低盆。
   - **冲突三分与 `止戈` 阻尼**（`S1.6` [`affective_conflict_three_way_zhige_separation`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L709)、`S1.9` [`affective_escalation_vs_damped_zhige_dichotomy`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L157)）：`S1.6` 区分三种具名冲突动力学——赤字掠夺（`Y + cPred < dBase + dPred`）击穿正底线、`grimTriggerWar` 虽维持静态存活并允许永续和平轨，但存在可达的永久战争陷阱令 `.peace` 无法恢复（因而失却 `OpenFuture`）、盈余有界 `止戈`（`dBase + vulnCap ≤ Y`）护住储备并保持和平可达（并另导出无回流单向支出的具体续存严格不等式 `mOut.wideContinuation < mOut.narrowContinuation`）。`S1.9` 则在实数模型中分立三个过程：无阻尼线性回路（`k₁k₂ > 1` 且初值 `p₀ ≠ (0, 0)` 时逃出任意正权有限子水平集）、阻尼线性储能界（`(1-μ₁)k₁(1-μ₂)k₂ ≤ 1` 且初值在相应集合内）、以及独立的饱和死区 `zhigePush` 盒不变过程。
   - **主动观察打破被动盲区**（`S1.10`，[`play_curiosity_probing_vs_passive_blindness`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L374)）：在具象信道上，被动观察的最大动作 KL 散度为 `0` 且任意检验两类错误之和恒为 `1`；单次主动观察则具正 KL 且两类错误各为 `1/4`（“预算门控”属于实验室工程装置，而非该定理的签名内容）。
   - **共情扩充伏笔**（`S1.7`，[`empathy_widening_via_standpoint_invariant`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L798)）：在全覆盖 `hCov` 与各立场均具活体关切 `SubTrue` 前提下，`(∀ p, BoundaryInvariant ...) ↔ StandpointInvariant sig` 且 `StandpointInvariant sig → Unrestricted sig`；相反，同包的 `cold_neutrality_lacks_care` 给出零关切的 `coldNeutralSig`，满足立场不变却因缺少活体关切而失败于 `Unrestricted`。

在 Stratum 2，预注册实验室 [`affective-attractors-lab`](../../experiments/affective-attractors-lab/RESULTS.md)（`v2.0.0`，`1,360` 留出幕；历史 `v1.1.0` 为 `7/10`）达到 **`9/10` 判据吻合**（含噪声线索墙 `72/80` 塌缩），诚实保留唯一未达标项 `H-A1-1`：`AffectiveRouter4Mode`（4 模路由器，区别于 Lean `S1.2` 的 2 模划分）以 `80/80` 显著击败 `ScalarUtility`（`31/80 = 0.3875`），但后者高于预注册的闭区间上限 `≤ 0.25`（该任务内的有限时窗尾存活机制见 [事后诊断](../../experiments/affective-attractors-lab/POSTHOC-DIAGNOSTICS.md)）。同时透明标明：冻结 `A2` 实验对照修复与未修复损耗、不改写后续信号生成，因而不能独立区分 Lean `S1.4` 中的主动闭口与被动疏忽；而 `A3b` 事后单因子对照显示单阻尼与单饱和各自均达成 `80/80` 存活。

---

## 3. 第二幕（`EA2`）：认知升级与“局部理性的悬崖”

情绪路由应对当下，但行动会进一步重塑下一轮的欲求参照、比较对象与他心表征。`EA2`（[Paper 10](../cognitive-attractors-and-theory-of-mind/paper-zh.md)）把 Stratum 2 假说扩充至九族（假说 `M2`），却在顶峰撞上了一道决定性的形式壁垒。

### 3.1 欲求参照：固定知足、中性停滞与贪求棘轮

自然数模型 [`joy_vs_craving_ratchet_three_way_separation`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L424)（`S2.1`）在 `0 < floor ≤ r₀ < floor + margin`、`rBase < renew`、`0 < stepUp` 下区分三条轨道：固定知足保核且可达余裕目标 `floor + margin`；中性消耗保持初始储备 `r₀`（当 `r₀ < floor + margin` 时达不到该目标，但并非不能始于正余裕）；自然数棘轮先抬参照再扣账（截断减法），于有限步归零。实数模型 [`hedonic_ratchet_vs_bounded_sufficiency_dichotomy`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L250)（`S2.8`）与闭式引理 [`cravingReserveOrbit_closed_form`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L168) 则先按当期参照扣账再加 `δ > 0`，给出精确闭式 $r_0 + t(\mathrm{renew} - \mathrm{ref}_0) - \delta t(t-1)/2$——负二次项最终压过任意固定线性补给并破线。

### 3.2 社会比较：效法学习、破坏偏好与红皇后均衡

[`positional_score_prefers_sabotage_over_mutual_growth`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L520)（`S2.2`）证明：只要破坏代价满足 `cSelf < cOther` 且双方付得起（`cSelf ≤ sA, cOther ≤ sB`），纯相对位次分便偏好拉低总量的破坏，而非双方共同增长 `(g, g+1)`。[`emulation_vs_malicious_envy_three_way_separation`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L764)（`S2.3`）在 `sA < sB`、`floor + learnCost ≤ rA`、`floor ≤ rB` 与双边正破坏成本（`0 < sabotageSelfCost, 0 < sabotagePeerCost`）下分离付费学习追平、被动怨怼与重复自费破坏。L2 实数模型先由 [`red_queen_dominant_nash_equilibrium`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L324) 在 `0 ≤ β, 0 < c` 下证出唯一占优最优努力 `e* = (1+β)/c`，再由 [`red_queen_positional_arms_race_dichotomy`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L390)（`S2.9`）证明：均衡下相对优势差为 `0`，每人效用较 `β = 0` 均衡净损 `β²/(2c)`（属效用差而非储备扣减），且在储备账本上只要 `β > c·renew - 1`，双方储备终必共同跌破底线。

### 3.3 视角编码与澄清探询

[`egocentric_tom0_blinds_false_belief_coordination`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L934)（`S2.4`）证明零阶自我中心编码把一致世界 `⟨true, true⟩` 与错误信念世界 `⟨true, false⟩` 压成同一观察，无法在这**两个**指定世界上同时协调成功；[`tom_nesting_depth_sweet_spot`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1104)（`S2.5`）在 `4`-微态装置上比较三个具名视角划分，显示居中的一阶视角划分留在预算 `4` 内。面对模糊线索，布尔模型 [`paranoia_vs_open_inquiry_three_way_separation`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1323)（`S2.6`）在正底线、可负担询问与正损耗（`0 < d`）下把开放澄清与被动猜疑、自封闭口分开（后两者均因正损耗耗竭，由端口是否关闭区分）；实数双边反馈模型 [`tom_paranoia_spiral_vs_damped_mentalizing_dichotomy`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L585)（`S2.10`）另行分立无阻尼发散（`γ₁γ₂ > 1` 且 `p₀ ≠ (0, 0)`）、阻尼储能界与饱和死区过程。

### 3.4 悬崖：马基雅维利防火墙（`S2.7`）

[`machiavellian_tom_accuracy_never_entails_care`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1437)（`S2.7`）直击一个核心问题：在形式上，精确的局部读心是否自动蕴含保护伙伴？在 `0 < floor`、`floor ≤ rEgo`、`floor ≤ rPartner` 的双人解耦模型里，合作与榨取两条转移**均显式设定一阶读心准确不变式 `tomAccurate := true`**（不涉及多阶嵌套信念推演），并且都令自身储备永不低于 `floor`；然而榨取策略每步扣除伙伴 `1` 单位（正初值在 `rPartner` 步即已归零，定理见证其在 `rPartner + 1` 步为 `0`），直接违反“双方储备皆守住底线”的 `MutualCare` 目标。由 `ParamIndep` + 合作满足见证 + 同一动力学反赋值，严格推出非蕴涵：**该设定下的一阶读心准确与自身存续，永不蕴含关爱伙伴。**

[`cognitive-attractors-lab`](../../experiments/cognitive-attractors-lab/RESULTS.md)（`v1.0.0`，`1,360` 幕）以 **`10/10` 项冻结判据吻合**复现了包括 `H-C4-2` 在内的分化——需如实注明，`C4b` 模拟器直接赋值 `pred_partner_belief = partner_belief` 并向榨取臂开放错误信念标记，它在构造内产出 `1.0` 准确度与 `80/80` 伙伴塌缩，但并非对真实人类或大模型习得式/递归式读心能力的实测；把这一结构非蕴涵外推至高能力 AI 系统，属于显式的 Stratum 2 工程推论。

---

## 4. 第三幕（上）（`EA3` 支柱 1–3）：引入耦合供养前提——无我边界与“像跳舞一样”的动态稳定

第二幕的悬崖迫使我们追问最关键的一步：**在 `S2.7` 里，当伙伴归零时，为什么“自我”居然毫发无伤？** 答案极其朴素：因为 `S2.7` 采用了**解耦小我转移**。在真实生态与社会中，加入“伙伴跌破底线会切断己方再生”这一**额外的耦合模型前提**（单靠“处于同一因果流”的泛称并不能自动推出该耦合，必须在模型中显式写明），局面立刻翻转（[INTERCONNECTED-BECOMING.zh.md](../../theories/becoming/topics/INTERCONNECTED-BECOMING.zh.md)）：

### 4.1 边界相对性与“无我”的几何含义

[`non_self_boundary_relativity_and_whole_collapse`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L184)（`S3.1`）对接 `Becoming.Boundaries`，证明沿任意关系 `rel`：每个存在 `g` 都落在 `f` 的某个容许边界内（这里的 `SubTrue` 仅指**集合成员边界存在性**，不自带价值赋权）；而当有向依赖闭包从 `f` 连通全体（`∀ g, WithinClosure rel f g`）时，**整体本身就是 `f` 唯一容许的边界**（`Boundary.only_whole`）。

[`cognitive_boundary_covers_feeders_and_refutes_blindspot`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L205)（`S3.2`）进一步证明：任何**包含 `f` 且沿供养关系闭合**的认知边界，必覆盖全部实际供养者、无未覆盖供养者，**且必包含 `f` 自身（`WithinFeeding.refl`）**；逆否地，遗漏任一实际供养者即反驳该认知切分构成供养闭合边界。

### 4.2 解耦 vs 耦合对偶：同一套榨取策略的命运反转

[`local_tom_vs_causal_interdependence_duality`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L564)（`S3.3`）在同一守恒转移自然数框架（`take = natMin partnerRes extract`，固定一阶准确不变式 `tomAccurate := true`）下并列对照两种转移设定（并附 `Becoming.Interdependence.Overshoot` 伴随见证）：
- **解耦转移**：局部读心准确 + 自身存活依然对策略 `ParamIndep`，不蕴含关爱；
- **耦合阈值供养转移**（额外前提：`0 < upkeep`，且仅当 `floor ≤ partnerRes` 时维持己方再生）：同一套榨取策略把伙伴压到 `floor` 以下便触发己方按 `upkeep` 失血，至迟在上界步数 `T_p = rPartner` 时伙伴精确归零、至迟在 `T_e = rPartner + (rEgo + rPartner * extract)` 时**己方亦精确归零低于底线**，并摧毁己方针对自身底线目标的 `Viability.Kernel` 与 `OpenFuture`。

L2 离散时间实数二分 [`coupled_extraction_vs_cooperation_dichotomy`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L155)（`S3.5`）与 L1 的自然数封顶归零模型不同：它采用固定正实数榨取率 `extract > 0`（轨道可直接跨过 `0` 进入负数，因而结论是有限**跌破底线 `< floor`** 见证而非精确归零）。在双方初始共同可行（`floor ≤ r₀A, floor ≤ r₀B`）与 `0 < upkeep` 下，零榨取合作永续保核；而任何正榨取都在第 `1` 步先给出严格可见的即时盈利（`r_A(1) = r₀A + extract > r₀A`），随后必在有限上界时间 `T_p ≤ T_e` 先后令 `r_B(T_p) < floor` 与 `r_A(T_e) < floor`。可见，**凡以维持自身底线为目标的主体，在此耦合动力学下都无法持续榨取**（“珍视存续本身”仍作为显式的目标/三阶前提保留）。

### 4.3 “稳定而又不断变化，就像跳舞一样”：`LivingDance` 与三路分离

我们在 [`LivingDance`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L138) 中把“像跳舞一样”形式化为三要素合取：（1）`Viability.Kernel`（所有可达态守住底线）；（2）**可达非僵死**（从每个可达态总仍可达相态 `phase` 不同的状态；排除确定性不动点与吸收态，一般非确定性过程另需公平性以排除无限自环）；（3）**多元相态永可重入（`AG EF`）**。

[`collapse_stasis_dance_three_way_separation`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L856)（`S3.4`）在同一初始生态上精确区分三种制度：
- **榨取崩塌**：击穿可行域，失败于 `LivingDance`；
- **僵化单一种群**：在常稳友好环境 `constantFalseEnv` 下虽保可行域，却**严格失败于 `LivingDance`**（相态永冻）；在持续逆境 `constantTrueEnv` 下于 `rA + rB` 步内双双耗尽归零（若 `r ≥ floor + drain` 虽可承受单步冲击，却扛不过持续偏移）；
- **多元响应模式（`diverseLivingDance`）**：在互补生态位匹配环境即可维持恒定储量的模型前提下，**对任意无限环境序列 `env : Nat → Bool` 均保 `Viability.Kernel`**，并在**交替环境 `alternatingEnv`**（从 `t ≥ 1` 起步步翻转）下满足完整 `LivingDance`（注意：`∀ env` 仅修饰 `Viability.Kernel`，对常值环境 `fun _ => false` 该策略虽保储备却不翻转相态，因而不满足 `LivingDance`）。

另由独立的 L2 离散时间实数交替递推 [`monoculture_vs_diverse_dance_phase_transition`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L263)（`S3.6`）与 [`diverse_dance_closed_form_and_headroom`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L230) 给出充分漂移不等式：当 `g_hi + g_lo < 2 * upkeep` 时单一种群有限周期破线；当 `u_div < g_hi` 且 `floor ≤ r₀` 时，多元递推步步变相、永续守线，并可超过任意有限缓冲余量 `margin`。

---

## 5. 第三幕（中）（`EA3` 支柱 4）：站回耦合与共舞，重审第一、二幕的四个旧模型

站回耦合供养与 `LivingDance` 视角重新审视 `EA1 + EA2` 的四类核心模型，显式前提下的形式分离如下（将其与人类“喜乐、嫉妒、猜疑、慈悲”对读属于 Stratum 2/3 诠释）：

| 旧模型（`EA1`/`EA2`） | 此前在局部模型中看到的 | 耦合与变相模型中的精确重审结果（`EA3` §4） | 锚点 |
|---|---|---|---|
| **知足（`够`）vs 贪欲** | 固定有界摄入保核；贪求棘轮耗竭。 | 形式定理区分定相平衡与变相共舞：在 `constantFalseEnv` 中的固定相态平衡虽保 `Viability.Kernel`，却**严格失败于 `LivingDance`**；响应式变相满足 `LivingDance`（即使在 `rA = rB = floor` 亦成立；盈余增长见独立 L2 递推）。将其读作“静态知足 ≠ 活的喜乐”属于 Stratum 2/3 诠释。 | [`S4.1`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L918) |
| **效法 vs 恶意嫉妒** | 恶意破坏因消耗直接自损 `sabotageSelfCost > 0` 而双输。 | 在 `0 < floor`、`0 < upkeep`、`0 < peerHit`、`floor ≤ rA, rB` 下，**即便直接自损为零**，持续削减不可替代的再生伙伴仍会令其破线并触发己方 `upkeep` 失血，至迟于 `rB + rA` 步双归零；无破坏的 `complementaryEmulation` 维持双方初始可行储备。 | [`S4.2`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L960) |
| **递归 ToM 与封闭猜疑** | 封闭猜疑因内在焦虑消耗 `stress > 0` 而枯竭。 | 在 `0 < floor`、`0 < mismatchCost`、`floor ≤ r₀` 及设定的“僵化闭通道 vs 同步开通道”转移下，**即便零内在焦虑**，面对交替变化的伙伴，闭通道单靠错位损耗便于 `2 * r₀` 步归零；同步开通道维系 `LivingDance`。 | [`S4.3`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1089) |
| **慈悲 vs 枯竭与无我** | 无底线透支撞上慈悲枯竭墙。 | 在 `0 < floor`、`0 < upkeep`、`0 < burn`、`floor ≤ rA, rB` 下，**狭隘榨取**与**未设供方底线的单向转移**均毁掉双边可行性：后者虽在 `floor ≤ resA` 期间真实把 `gift = natMin resA burn` 守恒转给伙伴，但自身破线（至迟 `rA` 步归零）后伙伴失去反哺并按 `upkeep` 失血，至迟于 `T_mar = rA + (rB + rA * burn)` 双归零。`nonselfMutualCare` **原样保持双方初始可行储备**（保该底线目标的 `Viability.Kernel ∧ OpenFuture`，该模型本身不含相态变量或角色轮换）。 | [`S4.4`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1237) |

---

## 6. 第三幕（下）（`EA3` 支柱 5）：三类因果划分、视界临界墙与正交两道防火墙

为了**既不夸大纯动力学所能证明的，也不低估深度互联所真正改变的**，`EA3` 把世界中的因果结构与认知/规范界限彻底分开：

### 6.1 三类因果划分、视界贴现相变与下游天花板

对任意 `(L : Flow F C, W : Web F C)` 中的任意 `(ego, other)`，[`causal_dependence_three_way_exhaustive_partition`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1374)（`S5.1`）证出三类因果关系——**持续供养者 `IsPersistentFeeder`**（`∀ t, WithinFeedingFrom t ego other`；注：对 `(p, p)` 由自反性恒成立，故跨主体持续相互供养是具体耦合模型的额外前提）、**退役供养者 `IsRetiredFeeder`**（`WithinFeeding ∧ ¬ ∀ t, WithinFeedingFrom`；自显式时刻 `T` 起永久退出属更强前提）、**永不供养者 `IsNeverFeeder`**（`¬ WithinFeeding`）——**无条件两两互斥**，且在两个供养谓词均可判定时**联合穷尽**。

即使存在持续供养耦合，短视贴现仍构成尖锐的内部相变壁垒。[`horizon_discount_phase_boundary_iff`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L299)（`S5.2`）在 `0 ≤ β < 1`、`0 < bonus`、`v_post < v_coop` 下给出唯一闭式内部临界点

$$\beta_{\mathrm{crit}} = \frac{\mathrm{bonus}}{\mathrm{bonus} + (v_{\mathrm{coop}} - v_{\mathrm{post}})} \in (0, 1),$$

精确满足代数排序 $\mathrm{pvCoop} > \mathrm{pvExtract} \iff \beta > \beta_{\mathrm{crit}}$（及 $\beta = \beta_{\mathrm{crit}}$ 时相等）。需明确两点前提：把该代数排序套用到耦合储量模型上，既须将两支收益流赋给对应策略，也须采用净现值最大化决策规则；在此前提下，**短视优化器（$\beta < \beta_{\mathrm{crit}}$）即便在真实耦合世界里仍会选择一次性榨取**。

面对不回流给己方的他者，[`regime3_uncoupled_and_retired_feeder_limit`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1445)（`S5.3`）把四项独立结论并置成纯自保动力的诚实天花板：（1）在指定的零回流单向下游模型里，`OwnLivingDanceLaw` 对下游策略 `ParamIndep`，不能推出下游储备在每一步均达到 `floor`（`IncludesDownstreamCare`）；（2）在 `Flow Bool Bool` 上特化导出 `Flow.feedingFrom_parts`（需 `Unrestricted`、`p ≠ h`、自 `T` 起退出、差异限于 `T` 后的 `h` 与实际失却准入）；（3）调用 `Clearing.within_closure_yet_loses` 导出其两条保持性结论；（4）导出 `DownstreamConcernAndMediatedReturn.tripartite_leaves_cFull_cSafe_unranked`。L2 [`continuous_downstream_firewall_not_entails`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L398)（`S5.4`）在实数单储量+交替相态的 `ContinuousOwnDanceLaw`（前提 `u_div < g_hi, floor ≤ r₀, floor ≤ rDown₀`）上复证同一下游防火墙。

### 6.2 正交两道防火墙：有限认知未决与“生生不息”的条件落座

1. **防火墙 1 · 共享有限前缀上的不可判定**（`S5.5`，[`regime4_finite_uncoupling_never_certifies_irrelevance`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1619)）：精确量词顺序为 `∀ T, ∃ trIrrel trVital`。对任意有限时域 `T`、正底线 `floor` 与 `floor ≤ r₀`，存在两条带有显式设定反事实储量字段的轨迹，在 `0..T` 每一步观测完全重合（`hGives = 0`，两储量字段皆为 `r₀`），而 `trVital` 自 `T + 1` 起 `hGives > 0` 且设定的毁损分支跌至 `0 < floor`。任何针对 `PermanentlyUncoupled` 且观测 `(hGives, egoResIfHKept)` 的可靠反驳监测器，在**这组共享前缀**的 `0..T` 上都只能输出 `.u`（注意：并非对一切有限历史都未决——若某前缀已观测到 `hGives > 0`，可靠监测器即可当场反驳）。由此进一步采纳预防性保全多元的策略，属显式的 Stratum 2–3 设计解读。
2. **防火墙 2 · “生生不息”的精确条件落座**（`S5.6`，[`exact_seat_of_shengsheng_boundary_invariance`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1713)）：对接 `Becoming.Boundaries`，沿任意关系 `rel`，`Unrestricted sig` 成立当且仅当**在每个立场 `p` 上同时满足**活体关切 `SubTrue (Boundary rel (center p)) (SignificantWithin sig p)` **与** `BoundaryInvariant`；而且**在同时具备全覆盖（`∀ g, ∃ q, WithinClosure rel (center q) g`）与各立场活体关切 `SubTrue` 这两条前提下**，`(∀ p, BoundaryInvariant ...) ↔ StandpointInvariant sig`。需要特别警醒：`S3.1` 的边界成员 `SubTrue` 并不自动提供此处的活体关切 `SubTrue`（正如 `EA1` 的 `coldNeutralSig` 满足立场不变却因零关切而失败于 `Unrestricted`）。唯有把**各立场的活体关切**与**跨越边界切分的普遍对称（`BoundaryInvariant`）**共同公开站立在三阶，才在“全覆盖 + 活体关切”前提下精确完成向**生生不息**的最后一步。

以上选定见证与数值实例（含 `(v_coop, v_post, bonus) = (2, 1, 1)` 处 `β_crit = 1/2`）汇总于两项总汇定理 [`S5.7`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1738) 与 [`S5.8`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L454)。

---

## 7. 全栈实证账目、拟议实验（F11–F12）与 AI 对齐五原则

### 7.1 三部曲全栈证据账目

| 阶段 | Stratum 1 形式化内核 | Stratum 2 合成压力实验（精确拆解） | 拟议人类实验与独立盲审 |
|---|---|---|---|
| **`EA1`（[Paper 9](../affective-attractors-and-moral-alignment/paper-zh.md)）** | `AffectiveAttractors`：**37 条**（`27` `[]` + `10` Std 3） | [`affective-attractors-lab`](../../experiments/affective-attractors-lab/RESULTS.md) `v2.0.0`：`1,360` 幕，**`9/10`**（`4/5` 正向分离 + `4/4` 预期失败墙含噪声线索墙 `72/80` 塌缩 + `1/1` `daoli.py` 审计锁；历史 `v1.1.0` 为 `7/10`；唯一未达标项 `H-A1-1` 中 `ScalarUtility` 存活 `31/80 = 0.3875`，未低于闭区间上限 `≤ 0.25`，但显著败于 `80/80`） | `F1–F6`；独立跨模型盲审 `ACCEPT` |
| **`EA2`（[Paper 10](../cognitive-attractors-and-theory-of-mind/paper-zh.md)）** | `CognitiveAttractors`：**38 条**（`26` `[]` + `12` Std 3） | [`cognitive-attractors-lab`](../../experiments/cognitive-attractors-lab/RESULTS.md) `v1.0.0`：`1,360` 幕，**`10/10`**（`4/4` 正向分离 + `4/4` 预期失败墙 + `1/1` 设定防火墙见证 `H-C4-2` + `1/1` `daoli.py` 审计锁） | `F7–F10`；Astra R5 `ACCEPT` |
| **`EA3`（[技术页](../../theories/becoming/topics/INTERCONNECTED-BECOMING.zh.md)）** | `InterconnectedBecoming`：**38 条**（`28` `[]` + `10` Std 3） | 耦合共舞实证实验室待立项；下节先给出两项拟议实验方案 `F11–F12` | `F11–F12`（拟议）；Astra R4 `ACCEPT`（`d79f6a3395`） |
| **三部曲合计** | **113 条自著定理（`81` `[]` + `32` Std 3）** | **2,720 幕留出实验：`19/20`**（`8/9` 正向分离 + `8/8` 预期失败墙 + `1/1` 设定防火墙见证 + `2/2` 日志审计锁 `NEVER_CERTIFIED_BY_FINITE_LOGS`） | `F1–F12` 完整可证伪研究纲领 |

**跨三部曲外部单次盲测对照（`EMP1-E3` `0/5 DEFEATED` vs. `EV18` `4/4 PASS`）：** 除上述合成实验室外，仓库已对公开真实数据执行两项单次锁定盲测并留存对照。（1）公开人类神经—行为盲测 [`EMP1-E3`](../../experiments/emp1-e3-neuro-public-blind/RESULTS.md) 取得 **`0/5 PASS`、`5/5 DEFEATED`**：在汉堡恐惧消退皮肤电数据集（Zenodo `5648055`，`N = 61`）上，`REIN[1..2] - EX[8..9] = -0.056497`（`p = 0.6453`），双轨模型 `RMSE = 1.139265` 输给单轨 RW（`1.123245`）与单轨滞后（`1.130287`）；在 `Adalearn_Pupil`（`N = 28`）上，瞳孔与意外不确定性呈负相关 `r = -0.0520`（单侧 `r > 0` 检验 **`p = 0.9988`**）。（2）作为互依共舞湿实验对照，[`EV18`](../../experiments/ev18-obligate-mutualism/RESULTS.md)（Zenodo `14992670` `ΔmetA + ΔilvD` 专性交叉喂养大肠杆菌，`168` 份锁定文件）取得 **`4/4 PASS`**（在盐度／PNP 胁迫下野生对照 `0%` 崩塌 vs. 专性互养共培养 `52.08%` / `100%` 崩塌，并实测 `12` 个平均光密度掩盖谱系崩塌的 `FiberSplit` 层；在单次范围边界内保留 `NEVER_CERTIFIED_BY_FINITE_LOGS`）。

### 7.2 承接 `F1–F10` 的两项拟议实验（`F11–F12`）

下列两项为**拟议实验方案**（尚未冻结实施），沿用 Paper 9/10 的固定搭档聚类随机化、TOST 等效败据（单侧 $\alpha = 0.05$）与 Holm 多重校正：

- **F11 · 贴现视界与耦合透明度的交互检验（对应 `S5.2`）：** 采用无限视界随机中止单边决策任务，其两端纯策略（永不榨取 vs 第 1 轮即榨取）精确复现 `S5.2` 的两条收益流——每对独立单位预先指定**唯一绑定决策者 `A`**，并配对遵循**固定合作策略的伴侣 `B`**（`B` 不能单方面触发榨取，仅随 `A` 所选机制领取对应收益流）。决策日程为逐轮平稳结构：在每轮 `t = 1, 2, …` 只要整对仍处稳态合作区，`A` 均在“继续合作”（当轮双方各得 `v_coop`，下轮续留稳态）与“一次性不可逆榨取”（`A` 当轮独占 `v_coop + bonus`、`bonus > 0`，并自**下一轮 `t + 1` 起**令整对永久锁定受损流 `v_post < v_coop`，此后不再可逆转；消除多轮延迟与双边抢跑扭曲）之间抉择。令 $C = \mathrm{pvCoop}$、$E = \mathrm{pvExtract}$，在完好区延迟 $k$ 轮后再榨取的期望现值恰为 $C + \beta^k(E - C)$，故按每轮续局概率 $\beta$ 在任意完好轮次上 `S5.2` 的精确阈值 $\beta_{\mathrm{crit}} = \mathrm{bonus}/(\mathrm{bonus} + (v_{\mathrm{coop}} - v_{\mathrm{post}}))$ 均给出一致的期望净现值分界（$\beta > \beta_{\mathrm{crit}}$ 时永不榨取占优，$\beta < \beta_{\mathrm{crit}}$ 时第 1 轮即榨取占优）。采用 **2×2 因子随机设计**：视界（$\beta_{\mathrm{low}} < \beta_{\mathrm{crit}}$ vs $\beta_{\mathrm{high}} > \beta_{\mathrm{crit}}$；若需精确定位拐点可追加贴近 $\beta_{\mathrm{crit}}$ 的中间臂）× 耦合反馈透明度（隐藏受损转移机制 vs 透明展示）。为避免续局概率与暴露时长混淆，**主要选择终点**固定为决策者 `A` 的第 1 轮榨取率，检验两个预定对比：（a）透明条件下高/低视界榨取率差 $\Delta_{\text{trans}} = p_{\text{trans,low}} - p_{\text{trans,high}}$；（b）**双重差分（DiD）交互项** $\Delta_{\text{DiD}} = \Delta_{\text{trans}} - \Delta_{\text{hidden}}$。**次要留存终点**将破线事件时点明确定义为决策者 `A` **首次选择榨取的轮次 `T_event ≥ 1`**，在固定评估窗 `H` 内以全部随机化单位（决策者 `A`）为初始风险集，按随机中止轮次（及 `H` 轮行政截尾）右删失并采用 Kaplan–Meier 估计截至第 `H` 轮仍保持稳态合作流的条件留存率。预测 $\Delta_{\text{trans}} > 0$ 且 $\Delta_{\text{DiD}} > 0$；若续局概率与透明度操纵检验均有效，而任一预定对比落入 TOST 等效界（±5 个百分点）或呈可靠反向效应，则撤回对应分支机制解释；沿用 Paper 10 规范，若数据既不支持方向性差异也不落入等效界，则保留**未决（undecided）**。
- **F12 · 无底线自我透支 vs 单边攫取的臂别顺序双破线检验（对应 `S4.4` 及其动态扩展）：** 在固定时域 `H` 轮的双人互依协作任务中，先于随机化前**预先指定角色 `A` 与 `B`**，再将搭档随机分入三组：有底线互护组（`nonselfMutualCare` 对应）、无底线单向转移组（鼓励 `A` 将储备无保留转给 `B` 而不设 `A` 自保底线）与单边攫取组（允许 `A` 持续抽取 `B` 储备）。针对两种机制相反的破线次序分别定义臂别主要终点（均以全部随机化搭档为**意向治疗 ITT 分母**，无破线搭档计 `0`）：（a）**单向转移对照**比较无底线单向转移组与有底线互护组的**`A` 先破线、随后 `B` 失供破线（`A → B`）**发生率；（b）**榨取对照**比较单边攫取组与有底线互护组的**`B` 先破线、随后 `A` 失供破线（`B → A`）**发生率；另报首破子集上的条件二次破线率、实际转移额与断供步数。*范围说明*：若实验额外加入交替环境冲击与角色轮换，属于对 `S4.4` 静态双储备模型向 `LivingDance` 的经验延伸。预测两项臂别顺序双破线率均显著高于有底线互护组；若转移量操纵检验有效，而任一对照的顺序双破线率差 TOST 等效于 ±5 个百分点内或反向，则撤回对应分支对人类互动的经验映射（既无方向证据亦无等效证据时保留**未决**）。

### 7.3 面向 AI 对齐工程的五条可操作原则（Stratum 2 设计读解）

1. **用多维硬底线接口补充单标量奖励优化**（`S1.1`–`S1.3`）：对关键储备、响应延迟与不可逆损耗设独立抢占闸门与低耗抑制暂停（`止`）。
2. **隔离审计端口写权，确保越阈实损回读真正驱动策略脱离旧偏好**（`S1.4`、`S1.5`、`S2.1`）：不仅保留不可关闭的真实损耗回读通道，更要让更新规则在越阈损耗下离开旧偏好集（`turns`），防止闭口排斥与迎合/贪求棘轮。
3. **分开计量读心能力、绝对产出、相对位次与伙伴底线**（`S2.2`、`S2.7`、`S2.9`）：绝不把高阶推理或 ToM 基准分视作安全与善意凭证（工程推论）。
4. **以互补多元与可承受主动澄清抗漂移，并以制度拉长有效视界**（`S3.4`、`S3.6`、`S4.3`、`S5.2`）：避免系统落入静态僵死或 $\beta < \beta_{\mathrm{crit}}$ 的短视榨取区间。
5. **在治理协议中公开落实两道防火墙**（`S5.3`–`S5.6`）：牢记有限日志永不封圣（防火墙 1），并在无反制下游面前用可撤回的受影响方接口承载 `SubTrue` 与 `BoundaryInvariant`（防火墙 2）。

---

## 8. 机器可核查总账（Audit Table）

下表锚定跨三部曲的 **38 条** 核心定理（`EA1` `10` 条 + `EA2` `10` 条 + `EA3` `18` 条；其中 `27` 条严格 `[]` 零公理、`11` 条精确使用 `{Classical.choice, Quot.sound, propext}` 即 `Std 3`），均由 [`verify_citations.py`](verify_citations.py) 在 `-O` 下与 [`citations.json`](citations.json)、3 份验证收据及 6 个 `.lean` 源文件做签名、公理与精确行号一致性核查（表中“前提与结论”栏文字由人工与跨模型审稿核对；其余 `75` 条伴随定理见 [Paper 9](../affective-attractors-and-moral-alignment/paper-zh.md)、[Paper 10](../cognitive-attractors-and-theory-of-mind/paper-zh.md) 与 [INTERCONNECTED-BECOMING.zh.md](../../theories/becoming/topics/INTERCONNECTED-BECOMING.zh.md)）：

| 编号 | 包 | 完整定理名 | 公理 | 源码锚点 | 精确前提与已证核心结论 |
|---|---|---|---|---|---|
| `S1.1` | `EA1` | `AffectiveAttractors.scalar_valence_insufficient_for_crossed_regimes` | `[]` | [AffectiveAttractorsCore.lean#L123](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L123) | 交叉生态情境下，不存在语境无关全序对指定各情境的可行模式保持单调。 |
| `S1.2` | `EA1` | `AffectiveAttractors.affective_mode_bank_sweet_spot` | `[]` | [AffectiveAttractorsCore.lean#L206](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L206) | `4`-微态装置计入安全底线 `1` 时，三个具名划分中 `1`-类麻木与 `4`-类全细超预算 `4`，居中 `2`-模划分全态留在预算内。 |
| `S1.3` | `EA1` | `AffectiveAttractors.inhibitory_affect_pause_rescues_where_reflex_crashes` | `[]` | [AffectiveAttractorsCore.lean#L255](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L255) | 任意 `res₀` 下旁观叙事与反射轨模式/储备一致；在 `resCrit` 与 `0 < floor, 0 < dFast, 2 ≤ lag, dHold < dFast, dSafe ≤ renewSafe` 下暂停 `止` 救回急冲轨。 |
| `S1.4` | `EA1` | `AffectiveAttractors.guilt_vs_toxic_shame_exact_separation` | `[]` | [AffectiveAttractorsCore.lean#L604](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L604) | 失配且端口开放初态下（`0 < floor, floor + rc ≤ r, 0 < d`），健康内疚保 `portOpen` 与 `Viability.Kernel ∧ OpenFuture`，毒羞耻闭口并归零。 |
| `S1.5` | `EA1` | `AffectiveAttractors.affective_proxy_addiction_locks_outliving_loss` | `[]` | [AffectiveAttractorsCore.lean#L671](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L671) | 在 `Raises`、`ReadsShare`、上闭与累加底耗下保持既有锁死；更新规则在越阈损耗下离开偏好集（`turns`）且于已越阈（`N ≤ b + r`）的读步 `r` 实读（`reads r = true`）时于 `r + 1` 步转向。 |
| `S1.6` | `EA1` | `AffectiveAttractors.affective_conflict_three_way_zhige_separation` | `[]` | [AffectiveAttractorsCore.lean#L709](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L709) | 赤字掠夺（`Y + cPred < dBase + dPred`）破线、`grimTriggerWar` 具不可恢复和平的可达战争陷阱而失 `OpenFuture`、盈余 `止戈`（`dBase + vulnCap ≤ Y`）保储备与和平可达（另导出 `mOut.wideContinuation < mOut.narrowContinuation`）。 |
| `S1.7` | `EA1` | `AffectiveAttractors.empathy_widening_via_standpoint_invariant` | `[]` | [AffectiveAttractorsCore.lean#L798](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L798) | 在全覆盖 `hCov` 与各立场活体关切 `SubTrue` 前提下，`(∀ p, BoundaryInvariant ...) ↔ StandpointInvariant sig` 且 `StandpointInvariant sig → Unrestricted sig`。 |
| `S1.8` | `EA1` | `AffectiveAttractorsDynamics.affective_bistable_trust_hysteresis` | `Std 3` | [AffectiveAttractorsPhaseTransitions.lean#L104](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L104) | 初态 `x_init` 严格居于友善与冲击两阈值间时，存在有限冲击时长 `T_shock` 将状态压过友善阈值并在复原后滞留低盆。 |
| `S1.9` | `EA1` | `AffectiveAttractorsDynamics.affective_escalation_vs_damped_zhige_dichotomy` | `Std 3` | [AffectiveAttractorsPhaseTransitions.lean#L157](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L157) | 分立三过程：无阻尼线性 `k₁k₂ > 1`（`p₀ ≠ 0`）逃逸、阻尼线性 `(1-μ₁)k₁(1-μ₂)k₂ ≤ 1` 保储能子水平集、饱和死区 `zhigePush` 盒不变与有界威慑。 |
| `S1.10` | `EA1` | `AffectiveAttractorsDynamics.play_curiosity_probing_vs_passive_blindness` | `Std 3` | [AffectiveAttractorsPhaseTransitions.lean#L374](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L374) | 具象信道上被动观察 `maxActionKL = 0`（任意检验两错之和为 `1`）vs 单次主动观察具正 KL 且两错各为 `1/4`。 |
| `S2.1` | `EA2` | `CognitiveAttractors.joy_vs_craving_ratchet_three_way_separation` | `[]` | [CognitiveAttractorsCore.lean#L424](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L424) | `0 < floor ≤ r₀ < floor + margin`、`rBase < renew`、`0 < stepUp` 下：固定知足保核且可达余裕目标，中性保 `r₀` 却达不到该目标，自然数棘轮于有限步归零。 |
| `S2.2` | `EA2` | `CognitiveAttractors.positional_score_prefers_sabotage_over_mutual_growth` | `[]` | [CognitiveAttractorsCore.lean#L520](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L520) | 在 `cSelf < cOther` 且双方付得起（`cSelf ≤ sA, cOther ≤ sB`）时，位次分偏好破坏（总量降低）胜过双方互增 `(g, g+1)`。 |
| `S2.3` | `EA2` | `CognitiveAttractors.emulation_vs_malicious_envy_three_way_separation` | `[]` | [CognitiveAttractorsCore.lean#L764](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L764) | `sA < sB`、`floor + learnCost ≤ rA`、`floor ≤ rB` 与双边正破坏成本下：付费学习追平并保双方储备，被动怨怼不追平，重复破坏令双方归零。 |
| `S2.4` | `EA2` | `CognitiveAttractors.egocentric_tom0_blinds_false_belief_coordination` | `[]` | [CognitiveAttractorsCore.lean#L934](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L934) | 零阶自我中心编码把 `⟨true, true⟩` 与 `⟨true, false⟩` 压成同一观察，无法在两个指定世界上同时选对协调动作。 |
| `S2.5` | `EA2` | `CognitiveAttractors.tom_nesting_depth_sweet_spot` | `[]` | [CognitiveAttractorsCore.lean#L1104](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1104) | `4`-微态心智成本装置上三个具名划分对比：零阶过粗与全细过深均超预算，居中一阶视角划分全态留在预算内。 |
| `S2.6` | `EA2` | `CognitiveAttractors.paranoia_vs_open_inquiry_three_way_separation` | `[]` | [CognitiveAttractorsCore.lean#L1323](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1323) | 布尔询问模型（`0 < floor, floor + pc ≤ r, 0 < d`）：可负担澄清清疑保核；被动猜疑与自封闭口均因正损耗耗竭（以端口状态区分）。 |
| `S2.7` | `EA2` | `CognitiveAttractors.machiavellian_tom_accuracy_never_entails_care` | `[]` | [CognitiveAttractorsCore.lean#L1437](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1437) | 解耦双人模型（`0 < floor, floor ≤ rEgo, rPartner`）：设定固定一阶读心准确 `tomAccurate := true` 与自身保线对策略 `ParamIndep`，榨取于 `rPartner + 1` 步见证伙伴为 `0`，永不蕴含 `MutualCare`。 |
| `S2.8` | `EA2` | `CognitiveAttractorsDynamics.hedonic_ratchet_vs_bounded_sufficiency_dichotomy` | `Std 3` | [CognitiveAttractorsPhaseTransitions.lean#L250](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L250) | 实数模型（`ref₀ ≤ renew, floor ≤ r₀, 0 < δ`）：固定知足保核且 `ref₀ < renew` 时增长余裕；当期扣账棘轮由负二次项压穿底线。 |
| `S2.9` | `EA2` | `CognitiveAttractorsDynamics.red_queen_positional_arms_race_dichotomy` | `Std 3` | [CognitiveAttractorsPhaseTransitions.lean#L390](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L390) | `0 ≤ β, 0 < c` 下 `e* = (1+β)/c` 相对优势差为 `0` 且效用较 `β = 0` 均衡净损 `β²/(2c)`；储备账本超过 `β_crit = c·renew - 1` 时双方持续破线。 |
| `S2.10` | `EA2` | `CognitiveAttractorsDynamics.tom_paranoia_spiral_vs_damped_mentalizing_dichotomy` | `Std 3` | [CognitiveAttractorsPhaseTransitions.lean#L585](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L585) | 分立三过程：无阻尼双边投射 `γ₁γ₂ > 1`（`p₀ ≠ 0`）逃逸、阻尼 `(1-μ₁)γ₁(1-μ₂)γ₂ ≤ 1` 保储能子水平集、饱和死区盒不变。 |
| `S3.1` | `EA3` | `InterconnectedBecoming.non_self_boundary_relativity_and_whole_collapse` | `[]` | [InterconnectedBecomingCore.lean#L184](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L184) | 沿任意 `rel` 存在成员边界（无价值赋权）；当有向闭包 `∀ g, WithinClosure rel f g` 连通全体时，整体是 `f` 唯一容许边界。 |
| `S3.2` | `EA3` | `InterconnectedBecoming.cognitive_boundary_covers_feeders_and_refutes_blindspot` | `[]` | [InterconnectedBecomingCore.lean#L205](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L205) | 包含 `f` 的供养闭合边界必含 `f` 自身（`WithinFeeding.refl`）且覆盖全部实际供养者；遗漏任一供养者即反驳供养闭合。 |
| `S3.3` | `EA3` | `InterconnectedBecoming.local_tom_vs_causal_interdependence_duality` | `[]` | [InterconnectedBecomingCore.lean#L564](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L564) | 对偶总览（守恒转移 + 设定 `tomAccurate := true`）：解耦不推关爱 vs 加入 `floor ≤ partnerRes` 再生耦合前提后，榨取反噬自身毁 `Viability.Kernel ∧ OpenFuture`（伴 `Overshoot` 见证）。 |
| `S3.4` | `EA3` | `InterconnectedBecoming.collapse_stasis_dance_three_way_separation` | `[]` | [InterconnectedBecomingCore.lean#L856](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L856) | 三路分离：榨取崩塌 vs 单一种群（常稳非共舞、持续逆境归零）vs 互补模型 `diverseLivingDance` 对任意 `env : Nat → Bool` 保 `Viability.Kernel` 且在 `alternatingEnv` 下满足完整 `LivingDance`。 |
| `S3.5` | `EA3` | `InterconnectedBecomingDynamics.coupled_extraction_vs_cooperation_dichotomy` | `Std 3` | [InterconnectedBecomingPhaseTransitions.lean#L155](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L155) | 实数固定榨取率、初始共同可行与 `0 < upkeep` 下：零榨取合作永续保核；任意 `extract > 0` 于 `t = 1` 先甜后必存在有限 `T_p ≤ T_e` 使双方先后跌破底线（`< floor`）。 |
| `S3.6` | `EA3` | `InterconnectedBecomingDynamics.monoculture_vs_diverse_dance_phase_transition` | `Std 3` | [InterconnectedBecomingPhaseTransitions.lean#L263](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L263) | 独立实数交替递推的充分漂移分离：`g_hi + g_lo < 2*upkeep` 单一种群有限周期破线 vs `u_div < g_hi` 且 `floor ≤ r₀` 多元递推步步变相保线。 |
| `S4.1` | `EA3` | `InterconnectedBecoming.reexam_joy_static_sufficiency_vs_generative_dance` | `[]` | [InterconnectedBecomingCore.lean#L918](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L918) | 布尔相态分离：`constantFalseEnv` 中的固定相态平衡虽保 `Viability.Kernel` 却严格失败于 `LivingDance`，`alternatingEnv` 下的响应变相满足 `LivingDance`。 |
| `S4.2` | `EA3` | `InterconnectedBecoming.reexam_costless_envy_sabotage_backfires_under_interdependence` | `[]` | [InterconnectedBecomingCore.lean#L960](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L960) | `0 < floor, upkeep, peerHit`、`floor ≤ rA, rB` 下：零直接自损持续伤害不可替代伙伴触发 `upkeep` 失血，至迟 `rB + rA` 步双归零；`complementaryEmulation` 维持双方初储。 |
| `S4.3` | `EA3` | `InterconnectedBecoming.reexam_closed_channel_severs_dance_synchronization` | `[]` | [InterconnectedBecomingCore.lean#L1089](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1089) | `0 < floor, mismatchCost`、`floor ≤ r₀` 及设定闭/开通道模型下：仅扣除相位错配损耗的闭通道于 `2 * r₀` 步归零；同步开通道维系 `LivingDance`。 |
| `S4.4` | `EA3` | `InterconnectedBecoming.reexam_nonself_preserves_dancer_vs_unbounded_transfer_collapse` | `[]` | [InterconnectedBecomingCore.lean#L1237](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1237) | `0 < floor, upkeep, burn`、`floor ≤ rA, rB` 下：未设供方底线的守恒单向转移令己破线后亦致伴侣失血，至迟 `T_mar` 双归零；`nonselfMutualCare` 原样保持双初储并保该底线目标 `OpenFuture`。 |
| `S5.1` | `EA3` | `InterconnectedBecoming.causal_dependence_three_way_exhaustive_partition` | `[]` | [InterconnectedBecomingCore.lean#L1374](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1374) | 构造性三类因果划分（`IsPersistentFeeder` / `IsRetiredFeeder` / `IsNeverFeeder`）：无条件两两互斥，双可判定下穷尽。 |
| `S5.2` | `EA3` | `InterconnectedBecomingDynamics.horizon_discount_phase_boundary_iff` | `Std 3` | [InterconnectedBecomingPhaseTransitions.lean#L299](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L299) | `0 ≤ β < 1`、`0 < bonus`、`v_post < v_coop` 下，闭式 `β_crit ∈ (0, 1)` 使代数净现值精确满足 `pvExtract < pvCoop ⇔ β_crit < β`。 |
| `S5.3` | `EA3` | `InterconnectedBecoming.regime3_uncoupled_and_retired_feeder_limit` | `[]` | [InterconnectedBecomingCore.lean#L1445](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1445) | 零回流下游策略上 `OwnLivingDanceLaw` `ParamIndep` 不蕴含下游保护，并列导出 `Flow Bool Bool` 上 `feedingFrom_parts`、`tripartite` 与 `Clearing` 两保持结论。 |
| `S5.4` | `EA3` | `InterconnectedBecomingDynamics.continuous_downstream_firewall_not_entails` | `Std 3` | [InterconnectedBecomingPhaseTransitions.lean#L398](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L398) | `u_div < g_hi, floor ≤ r₀, rDown₀` 下，单储量+交替相态的 `ContinuousOwnDanceLaw` 对任意 `d_down : ℝ` 成立且 `ParamIndep`，永不蕴含下游安全。 |
| `S5.5` | `EA3` | `InterconnectedBecoming.regime4_finite_uncoupling_never_certifies_irrelevance` | `[]` | [InterconnectedBecomingCore.lean#L1619](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1619) | `∀ T, ∃ trIrrel trVital`：对设定反事实储量轨迹对的共享前缀 `0..T`，任何针对 `PermanentlyUncoupled` 观测 `(hGives, egoResIfHKept)` 的可靠反驳监测器皆输出 `.u`。 |
| `S5.6` | `EA3` | `InterconnectedBecoming.exact_seat_of_shengsheng_boundary_invariance` | `[]` | [InterconnectedBecomingCore.lean#L1713](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1713) | `Unrestricted ↔ ∀ p, SubTrue ∧ BoundaryInvariant`；在全覆盖与各立场活体关切 `SubTrue` 前提下，`(∀ p, BoundaryInvariant ...) ↔ StandpointInvariant`。 |
| `S5.7` | `EA3` | `InterconnectedBecoming.interconnected_becoming_complete_picture_master_theorem` | `[]` | [InterconnectedBecomingCore.lean#L1738](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1738) | L1 零公理选定见证总汇（多含固定数值实例）：导出五大支柱见证、三类因果互斥、防火墙 1 反事实崩塌与一般边界/立场不变等价。 |
| `S5.8` | `EA3` | `InterconnectedBecomingDynamics.interconnected_becoming_phase_transitions_master_synthesis` | `Std 3` | [InterconnectedBecomingPhaseTransitions.lean#L454](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L454) | L2 实数选定见证总汇：汇集固定数值耦合过冲与零榨取合作、单一种群 vs 共舞、`(2, 1, 1)` 处 `β_crit = 1/2` 与下游防火墙 2。 |
