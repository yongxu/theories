# 从情绪与心智吸引子到缘起共舞：局部理性、无我边界与生生不息的完整形式化叙事

> **英文副标题**　*From Affective and Cognitive Attractors to Interconnected Becoming: A Unified Machine-Checked Narrative of Local Rationality, Non-Self Boundaries, Living Dance, and 生生不息*  
> **系列编号**　Paper 11（Row `EA4`，贯通 `EA1` Paper 9、`EA2` Paper 10 与 `EA3` `InterconnectedBecoming` 的三部曲综合论文）  
> **问题溯源**　[2026-12-03 缘起共舞与生生不息原话](../../sources/15-codex-theory-conversations/2026-12-03-interconnectedness-non-self-dance-and-shengsheng.md) · [2026-12-04 三部曲叙事总览与论文指令](../../sources/15-codex-theory-conversations/2026-12-04-ea123-unified-narrative-overview-and-paper.md)  
> **共同署名**　[COMMONS.md](../../COMMONS.md)  
> **面向读者的十分钟总览**　[中文总览](../../theories/becoming/FROM-AFFECT-TO-LIVING-DANCE.zh.md) · [English Overview](../../theories/becoming/FROM-AFFECT-TO-LIVING-DANCE.md)  
> **本地状态**　按 `AGENTS.md` 规则 7，本文与全部校验工具仅存于本地 Mac，未推送、未外发。核验入口见 [README.md](README.md)。

---

## 摘要

一个活着的心智——无论是有血有肉的人，还是在开放世界里行动的人工智能——都必须在一个资源有限、彼此耦合、且永不停息变化的因果流中持续做出选择。把这一过程拆开看，似乎会遇到三组互不相干的难题：第一，恐惧、愤怒、内疚、羞耻、恻隐、玩耍与成瘾这些情绪究竟是理性的噪声，还是某种更深的结构？第二，当心智学会动态更新欲求参照、比较相对位次、并高阶推演他者信念时，为什么更聪明、更会读心反而可能滑向红皇后内耗、封闭猜疑乃至精致的马基雅维利榨取？第三，一旦拿掉“孤立小我”的隐含假设、承认万物处于同一相互供养的因果流中，真正的持续存在究竟长什么样？而纯因果互联的理性又精确地能走多远、停在哪里，与“生生不息”的普遍伦理如何严丝合缝地拼接？

本文把本仓库连续推进的三项机检研究——**`EA1`（`AffectiveAttractors`，37 条定理 + `v2.0.0` 压力实验室，[Paper 9](../affective-attractors-and-moral-alignment/paper-zh.md)）**、**`EA2`（`CognitiveAttractors`，38 条定理 + `v1.0.0` 压力实验室，[Paper 10](../cognitive-attractors-and-theory-of-mind/paper-zh.md)）** 与 **`EA3`（`InterconnectedBecoming`，38 条定理，[缘起共舞技术页](../../theories/becoming/INTERCONNECTED-BECOMING.zh.md)）**——合为一条完整、连贯、面向人类读者的三幕形式化叙事，覆盖合计 **113 条 Lean 4（`v4.30.0-rc2`）自著定理**（`81` 条严格 `[]` 零公理 L1 核心定理 + `32` 条标准 Mathlib 三公理 L2 离散时间实数相变定理）与 **2,720 幕预注册合成压力实验**（两座实验室合并 `19/20` 项冻结判据吻合，诚实保留 `EA1` 的 `H-A1-1` 经验壁垒与全部预期失败墙）。

故事沿三条转折推进：**第一幕**证明在交叉生态情境与有限代谢预算下，单标量效价路由不可行，情绪可被理解为低延迟的多维动力学路由接口，每一族皆具“活穿透”与“死锁/劫持”双面相图。**第二幕**追踪参照更新、位次竞争与递归心智理论的升级，并在高潮处撞上**马基雅维利防火墙**：在解耦小我模型中，高阶读心准确度与自身存续永不蕴含关爱他者。**第三幕**拿掉“对方归零后自己照旧”的解耦虚构后，格局彻底反转：自我边界被证为认知模型的闭包切分（**无我**），耦合现实中的榨取虽在 `floor ≤ r₀B` 下于第 1 步先甜、终必在伙伴跌破底线后触发失血而反噬自身，而真正的持续存在被严格形式化为“稳定而又不断变化，就像跳舞一样”的 **`LivingDance`**（可行域 + 可达非僵死 + 多元相态永可重入）。站回这一高地重看第一、二幕，静态知足不再等同于活的喜乐，零直接成本的嫉妒破坏与零内在焦虑的封闭通道照样自毁，甚至无底线殉道式自我抹除也会在自身破线后把舞伴一并拖垮。最后，我们以**构造性三类因果划分**（持续供养者 / 退役供养者 / 永不供养者）、**视界贴现临界相变** $\beta_{\mathrm{crit}} = \mathrm{bonus}/(\mathrm{bonus} + (v_{\mathrm{coop}} - v_{\mathrm{post}}))$ 与**正交两道防火墙**精确划定纯因果理性的上限：有限历史永不能证明某存在永不相关（防火墙 1），而从护己供养闭包跃升至无限制的**生生不息**（`Unrestricted`），在覆盖与各立场 `SubTrue` 前提下精确只差唯一一步——公开站立于三阶的**边界不变性 `BoundaryInvariant`（等价于 `StandpointInvariant`）**（防火墙 2）。§8 给出跨全部 6 个 Lean 源文件与 3 份验证收据的 **38 条核心定理审计总账**。

---

## 0. 认识论契约（3 Strata + 2 Firewalls）

本文旨在让不同学科背景的人类读者一口气读懂全貌，但**可读性绝不以混淆逻辑层级为代价**。全篇严格遵守本仓库的四层隔离：

| 层级 | 本文所涉可核验对象 | 精确边界与反漂移红线 |
|---|---|---|
| **Stratum 1 · 形式数学内核** | `EA1`（37 条）+ `EA2`（38 条）+ `EA3`（38 条）= **113 条** Lean 4 机检定理（§8 锚定其中 **38** 条关键脊梁） | 定理只在显式写明的状态转移、初值、参数与观察模型下成立。81 条 L1 核心定理严格 `[]` 零公理；32 条 L2 离散时间实数（`ℝ`）定理仅用标准三公理 `{Classical.choice, Quot.sound, propext}`。 |
| **Stratum 2 · 经验接触与工程** | `affective-attractors-lab`（`v2.0.0`，`1,360` 幕，`9/10`）、`cognitive-attractors-lab`（`v1.0.0`，`1,360` 幕，`10/10`）、拟议人类实验 `F1–F12` 及 AI 对齐五原则 | 合成实验室验证的是指定规则与失败墙的动力学后果，不能代替对真实人类或真实大模型的独立实证。**防火墙 1（Rule 2）**：任何有限通过前缀永不证明前提永续成立，一切日志审计锁定 `NEVER_CERTIFIED_BY_FINITE_LOGS`。 |
| **Stratum 3 · 公开规范提议** | “珍视存续本身”的目标设定，以及在单向下游与退役供养者面前公开承担的 **`生生不息`**（`Unrestricted` / `BoundaryInvariant`） | **防火墙 2（`ParamIndep` + 可满足见证 + 同一动力学反赋值 `¬ Target v₀`）**：纯描述性动力学与局部准确度永不自动蕴含关爱他者；预防性保全多元生机与普遍对称均公开标明其规范或决策地位，绝不伪装成裸力学推论。 |
| **正交平面 · 跨传统译读** | 止、观、止戈、够、见贤思齐、缘起、无我、生生不息与形式结构对读 | 严格遵循三阶权威：Tier 1 = 已机检 Lean 签名 → Tier 2 = 带前提的中英释义 → Tier 3 = 非规范古典词源对读（仅作公共桥梁，不反推数学结论）。 |

---

## 1. 全剧总览：为什么三条研究线其实是同一个问题？

如果孤立地读，[Paper 9](../affective-attractors-and-moral-alignment/paper-zh.md) 像是一篇情绪心理学与道德对齐论文，[Paper 10](../cognitive-attractors-and-theory-of-mind/paper-zh.md) 像是一篇行为经济学与心智理论论文，而 [`InterconnectedBecoming`](../../theories/becoming/INTERCONNECTED-BECOMING.zh.md) 又像是一组生态动力学与元伦理定理。但把它们接回同一张因果流里，它们其实是**同一个追问步步深化的三幕剧**：

```mermaid
flowchart TD
    Q["核心发问：有限心智如何在相互贯通、永不停息变化的因果流中<br/>不盲、不锁、不崩、也不滑向精致的冷酷？"]

    subgraph ACT1["第一幕 · EA1（37 条 Lean 定理 · 实验室 v2.0.0 9/10）"]
        A1["单标量效价在交叉生态中失效，4 微态压出居中代谢甜点（S1.1–S1.2）"]
        A2["情绪 = 低延迟多维路由接口：活穿透（止·内疚修复·止戈·好奇探针）<br/>vs 死锁劫持（毒羞耻闭口·代理成瘾·失信滞后·复仇升级）（S1.3–S1.10）"]
        A1 --> A2
    end

    subgraph ACT2["第二幕 · EA2（38 条 Lean 定理 · 实验室 v1.0.0 10/10）"]
        B1["认知升级：参照更新（知足 vs 贪求棘轮）· 位次比较（效法 vs 妒忌红皇后）<br/>· 递归读心（一阶 ToM 甜点 vs 封闭猜疑螺旋）（S2.1–S2.6, S2.8–S2.10）"]
        B2["悬崖 · 马基雅维利防火墙（S2.7）：<br/>在解耦小我下，高阶读心准确度 + 自身存续 永不蕴含 关爱他者"]
        B1 --> B2
    end

    subgraph ACT3["第三幕 · EA3（38 条 Lean 定理 · 完整图景闭环）"]
        C1["翻转一 · 无我与耦合缘起（S3.1–S3.3, S3.5）：<br/>边界只是认知切分；耦合现实中榨取 t=1 先甜（floor ≤ r₀B），<br/>跌破伙伴底线即触发 upkeep 失血，双方至迟于 T_p / T_e 归零"]
        C2["翻转二 · 像跳舞一样 LivingDance（S3.4, S3.6）：<br/>崩塌 vs 静态僵死 vs 多元共舞（可行域 + 可达非僵死 + 多元可重入）"]
        C3["翻转三 · 站回共舞重审 EA1+EA2（S4.1–S4.4）：<br/>静态知足 ≠ 共舞 · 零成本嫉妒反噬 · 零焦虑闭口脱节 · 无底线殉道亦拖垮舞伴"]
        C4["终幕 · 三类因果划分 + 视界墙 + 正交两道防火墙（S5.1–S5.8）：<br/>持续/退役/永不供养者 · pvCoop > pvExtract ⇔ β > β_crit · 单向下游天花板<br/>+ 防火墙 1 认知谦卑 + 防火墙 2 BoundaryInvariant ↔ StandpointInvariant（生生不息）"]
        C1 --> C2 --> C3 --> C4
    end

    Q --> A1
    A2 -->|"行为改变下次参照、比较与信念"| B1
    B2 -->|"追问：为何读准仍可榨干对方？拆掉解耦小我虚构！"| C1
```

这张全景图藏着一个贯穿始终的转折：**第二幕的悬崖不是终点，而是逼出第三幕的钥匙。** 只有先诚实证出“单靠局部读心精准度推不出关爱”（`S2.7`），我们才会追问那个反例里藏了什么未被说破的前提——结果一眼看见，它暗中假设了一个“伙伴归零后自己照旧永生”的**孤立解耦小我**。把这堵假墙一拆，整个情绪、认知、生态与伦理的版图瞬间连成了一体。

---

## 2. 第一幕（`EA1`）：情绪不是理性的噪音，而是多维存续的快速路由接口

人们常把“理性”想成一条一维打分尺（把一切好坏压成单个标量效用），而把恐惧、愤怒、内疚、羞耻、恻隐、好奇归作干扰打分尺的生物噪声。`EA1`（[Paper 9](../affective-attractors-and-moral-alignment/paper-zh.md) · [九族总图](../../theories/becoming/AFFECTIVE-ATTRACTORS.zh.md)）在 Stratum 1 上先对这一假设做了两记精确切割：

1. **为什么不能只有一条标量尺、也不能凡事全量深思？**
   - [`scalar_valence_insufficient_for_crossed_regimes`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L123)（`S1.1`）证明：在交叉生态情境下，**不存在任何语境无关的全序**能把可行模式单调排齐——单标量排序必然在某个情境里把救命模式排在致命模式之后。
   - [`affective_mode_bank_sweet_spot`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L206)（`S1.2`）给出一个显式的 `4`-微态代谢预算装置（总预算 `4`、基础代谢 `1`）：粗到把所有态压成 1 类的麻木接口在某态失配超支，细到区分全部 4 态的全量深思在每个态都因维护代价超支，唯独居中的 `2`-模情绪划分（`1 < 2 < 4`）让所有态的总负担留在预算内。
   - [`inhibitory_affect_pause_rescues_where_reflex_crashes`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L255)（`S1.3`）进一步证明：在存在切换延迟（`2 ≤ lag`）且暂停耗损低于急冲耗损（`dHold < dFast`）时，早期低耗抑制暂停（**`止`**）比一味急冲更能把系统拉回安全域；而旁观式事后叙事与原反射轨迹状态完全重合，本身改不动结局。

2. **六族情绪的双面相图：活穿透 vs 死锁劫持**
   情绪一旦被理解为多维存续路由，其健康态与病态的分水岭就变得异常清晰——**是否保持对真实损耗的因果穿透、是否守住阻尼与端口开放**：
   - **内疚 vs 毒羞耻**（`S1.4`，[`guilt_vs_toxic_shame_exact_separation`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L604)）：面对同一个可区分的失配信号，在有修复余裕（`floor + rc ≤ r`）时，健康内疚（`liveGuilt`）付费纠错、保持端口开放并守住 `Viability.Kernel` 与 `OpenFuture`；而毒羞耻（`activeImmuneReject`）不是怕疼，而是**主动关掉纠错传感端口（`portOpen := false`）**，此后不再收到纠偏信号并于有限步内归零。
   - **代理成瘾锁死 vs 损耗解锁**（`S1.5`，[`affective_proxy_addiction_locks_outliving_loss`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L671)）：当更新规则只读自己偏好的份额而不读真实损耗，系统便在递增底耗上锁死；唯有存在对越阈损耗敏感的规则并在有限步内发生一次真实读取，才能解锁旧偏好。
   - **信任双稳态滞后**（`S1.8`，[`affective_bistable_trust_hysteresis`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L104)）：在双稳态协同模型中，瞬时冲击一旦把信任压过阈值 `tippingPoint S_benign`，即使环境完全恢复友善，系统也会滞留在低信任盆地，无法靠“时间冲淡”自动反弹。
   - **愤怒升级 vs `止戈` 阻尼与饱和死区**（`S1.6` [`affective_conflict_three_way_zhige_separation`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L709)、`S1.9` [`affective_escalation_vs_damped_zhige_dichotomy`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L157)）：双边无阻尼增益 `k₁k₂ > 1` 会让任何非零火星逃出任意正权有限子水平集；引入阻尼使 `(1-μ₁)k₁(1-μ₂)k₂ ≤ 1` 并配合饱和死区 `zhigePush`，则既能在小扰动里保持静止、又能在越界时给出有界威慑。
   - **玩耍好奇的主动探针**（`S1.10`，[`play_curiosity_probing_vs_passive_blindness`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L374)）：在具象信道上，被动观察的 KL 散度恒为 `0`，任何检验的两类错误之和恒等于 `1`；付出受控成本的一次主动探针则打破盲区。
   - **恻隐与边界扩充的伏笔**（`S1.7`，[`empathy_widening_via_standpoint_invariant`](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L798)）：在全覆盖与各立场 `SubTrue` 前提下，破除群体画界（`BoundaryInvariant`）等价于立场不变（`StandpointInvariant`），并充分推出无限制关切 `Unrestricted`。这条伏笔将在第三幕成为整个架构的压舱石。

在 Stratum 2，预注册压力实验室 [`affective-attractors-lab`](../../experiments/affective-attractors-lab/RESULTS.md)（`v2.0.0`，`1,360` 留出幕）实现了 **`9/10` 判据吻合**，并按 Rule 2 诚实保留了唯一的未达标项 `H-A1-1`（`AffectiveRouter4Mode` 以 `80/80` 显著击败 `ScalarUtility` `31/80 = 0.3875`，但后者高于预注册的严格 `0.25` 存活上限，详见 [事后诊断](../../experiments/affective-attractors-lab/POSTHOC-DIAGNOSTICS.md)）。这提醒我们：单标量机制虽有负漂移，但在有限时窗里仍可能凭运气残存——这也正是现实世界里单标量优化屡屡让人产生“还能凑合”错觉的原因。

---

## 3. 第二幕（`EA2`）：认知升级与“局部理性的悬崖”

情绪路由解决了“此刻怎么响应”的燃眉之急。但人（以及持续学习的 AI）很快会遇到更隐蔽的问题：**今天的响应会悄悄改写明天的参照、比较对象与信念模型。** `EA2`（[Paper 10](../cognitive-attractors-and-theory-of-mind/paper-zh.md)）把图谱从六族扩充至九族，沿着“欲求—位次—他心”三级台阶往上攀登，却在顶峰撞上了一道冷峻的悬崖。

### 3.1 欲求参照：丰收如何变成枯竭的起点

[`joy_vs_craving_ratchet_three_way_separation`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L424)（`S2.1`）与 L2 实数二分 [`hedonic_ratchet_vs_bounded_sufficiency_dichotomy`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L250)（`S2.8`）区分了三种表面相似的轨迹：固定且低于补给的“够”（`rBase < renew`）在守住底线之余还能重新积出抗冲击余裕；刚好花光补给的中性状态永远卡在原地没有余裕；而每步把消费参照抬高 `δ > 0` 的**贪求棘轮**，即便头几轮账面仍在增长，其负二次项 $-\delta t(t-1)/2$ 最终必压倒任意固定线性补给并击穿底线。

### 3.2 社会比较：见贤思齐与位次红皇后

当视野里出现一位比自己更强的邻居，[`positional_score_prefers_sabotage_over_mutual_growth`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L520)（`S2.2`）揭穿了相对位次计分的致命扭曲：只要破坏对方的代价小于对方承受的损失（`cSelf < cOther` 且双方付得起），纯位次分就会认为“拉低双方总量”优于“双方共同增长 `(g, g+1)`”。[`emulation_vs_malicious_envy_three_way_separation`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L764)（`S2.3`）把付费学习追平（**见贤思齐**）、被动怨怼与重复自费破坏彻底分离；而 L2 [`red_queen_positional_arms_race_dichotomy`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L390)（`S2.9`）进一步证明，在位次权重 `β ≥ 0` 与努力成本 `c > 0` 的效用函数下，哪怕双方都采取各自唯一的严格纳什最优解 `e* = (1+β)/c`，最终谁也没多得一分相对优势，且只要 `β > c·renew - 1`，双方储备终必共同跌破底线。

### 3.3 递归心智理论：从自我中心盲区到过度猜疑

为了与拥有不同信念的伙伴协作，主体必须跳出“我以为的即你以为的”的零阶盲区（`S2.4`，[`egocentric_tom0_blinds_false_belief_coordination`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L934)）。但心智推演越深越好吗？[`tom_nesting_depth_sweet_spot`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1104)（`S2.5`）在 `4`-微态成本装置里复现了居中甜点：零阶太粗会错配超支，过细的逐态推演步步超支，唯独适中视角划分留在预算内。更重要的是，当出现模糊信号时，[`paranoia_vs_open_inquiry_three_way_separation`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1323)（`S2.6`）与 [`tom_paranoia_spiral_vs_damped_mentalizing_dichotomy`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L585)（`S2.10`）证明：可负担的一次核实澄清能清疑保核，而自封通道的偏执反刍在双边增益 `γ₁γ₂ > 1` 下无限发散。

### 3.4 悬崖：马基雅维利防火墙（`S2.7`）

走到这里，一个自然而危险的希望会浮上心头：“既然情绪接口通畅了、欲求知足了、不陷红皇后了、还能精准理解对方的信念与恐惧了，那这样高度清醒的心智（或超人类 AI），是不是就自然会善待对方？”

[`machiavellian_tom_accuracy_never_entails_care`](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1437)（`S2.7`）给出了一记冰冷而诚实的否定。在双人社会模型里，合作策略与马基雅维利策略**都满足** `ToMAccuracyAndEgoSurvivalLaw`（每一步 `tomAccurate = true` 且自身储备不低于 `floor`），但正底线下马基雅维利策略在第 `rPartner + 1` 步就把伙伴榨干归零。由 `ParamIndep` + 合作满足见证 + 同一动力学下马基雅维利反赋值，严格推出防火墙 2 非蕴涵：**高阶心智推理精准度与自身存续，永不自动蕴含关爱他者。**

[`cognitive-attractors-lab`](../../experiments/cognitive-attractors-lab/RESULTS.md)（`v1.0.0`，`1,360` 幕）以 **`10/10` 项冻结判据全吻合**验证了这些分化——包括在 `H-C4-2` 中两种策略读心准确度同为 `1.0` 而榨取臂让伙伴 `80/80` 耗竭，以及四面预期失败墙（详见 [Paper 10](../cognitive-attractors-and-theory-of-mind/paper-zh.md) 与 [事后诊断](../../experiments/cognitive-attractors-lab/POSTHOC-DIAGNOSTICS.md)）。

如果故事停在第二幕，人们很容易得出一个令人沮丧的误读：“既然读心不推关爱，那道德与关爱似乎就只是外贴在冷酷理性上的一层软弱装饰。”——**但那根本不是完整图景。**

---

## 4. 第三幕（上）（`EA3` 支柱 1–3）：拆掉“孤立小我”虚构——无我边界、耦合缘起与“像跳舞一样”的动态稳定

第二幕末尾的马基雅维利反例之所以成立，是因为它偷偷写进了一条在真实生态中常常站不住脚的假设：**对方归零之后，我的再生与存续纹丝不动。** 一旦把主体放回它本来就身处其中的单一因果流（**缘起**），三块被第二幕遮住的大陆立刻浮出水面（[INTERCONNECTED-BECOMING.zh.md](../../theories/becoming/INTERCONNECTED-BECOMING.zh.md)）：

### 4.1 无我不是虚无，而是看清“自我边界”来自认知模型

[`non_self_boundary_relativity_and_whole_collapse`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L201)（`S3.1`）对接 `Becoming.Boundaries`，证明沿任意因果关系 `rel`，一个主体的边界不是物理刻死的铁墙，而是认知模型画出的闭合区域：没有任何存在被排除在所有容许边界之外（`SubTrue`），而在相互依存把整体连成一体时（`∀ g, WithinClosure rel f g`），**整体本身就是 `f` 唯一容许的边界**（`Boundary.only_whole`）。

紧接着，[`cognitive_boundary_covers_feeders_and_refutes_blindspot`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L222)（`S3.2`）刻画了认知模型切分与真实供养闭包的关系：任何包含 `f` 且沿供养关系闭合的认知边界，必覆盖 `f` 的全部实际供养者、不留供养盲区，**并且必然包含 `f` 自身（`WithinFeeding.refl`）**；逆否地，只要认知切分遗漏了任意一位实际供养者，它就不构成供养闭合边界。这个极简的自反性质把“无我”的真义一锤定音：**无我拆掉的是把“我”与供养之网割开的硬墙，绝不是消灭 `f` 这个活着参与流淌的节点。**

### 4.2 耦合缘起如何瓦解解耦小我马基雅维利虚构

[`local_tom_vs_causal_interdependence_duality`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L581)（`S3.3`）把“解耦世界”与“耦合世界”放在同一个守恒转移模型（`take = natMin partnerRes extract`，配显式固定的读心准确不变式 `tomAccurate := true`）里并列对照：
- 在**解耦世界**里，第二幕的防火墙依然成立：局部读心精准 + 自身永存推不出关爱；
- 一旦还原最基本的**代谢耦合**（`ego` 每步有正代谢消耗 `0 < upkeep`，且仅当 `floor ≤ partnerRes` 时得到伙伴再生），**同一套 `machiavellian` 榨取策略**在把伙伴压到 `floor` 以下的瞬间就触发自身按 `upkeep` 失血（当 `upkeep` 较大时，自身甚至可能先于伙伴归零），至迟在上界步数 `T_p = rPartner` 时伙伴归零、至迟在 `T_e = rPartner + (rEgo + rPartner * extract)` 时**自身也归零低于底线**，同时摧毁己方 `Viability.Kernel` 与 `OpenFuture`。

L2 离散时间实数二分 [`coupled_extraction_vs_cooperation_dichotomy`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L155)（`S3.5`）把现实世界最致命的心理陷阱揭示了出来：在双方初始可行（`floor ≤ r₀A, floor ≤ r₀B`）且 `0 < upkeep, 0 < extract` 下，零榨取合作永续守住双方底线，而任何正榨取都在第 1 步先给出**严格可见的即时甜头**（`r_A(1) = r₀A + extract > r₀A`），随后却必在有限上界时间 `T_p ≤ T_e` 先后击穿伙伴与自身的存续底线。换句话说，**只要一个主体的目标包含守住自身存续底线，它在耦合现实中就绝不能持续采用榨取策略**（同时诚实说明：“珍视存续本身”仍是显式的目标/三阶前提，不靠动力学偷偷赠送）。

### 4.3 真正的持续存在：“稳定而又不断变化，就像跳舞一样”

很多人误以为，逃离崩塌之后的理想状态是某种静止不动的“永久平衡”。但一个静止不动的系统只要环境一变就会碎裂，而且它根本不是活的。我们在 [`InterconnectedBecomingCore.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L155) 中把“像跳舞一样”严格形式化为 **`LivingDance`** 三要素的合取：
1. **动态稳定（`Viability.Kernel`）**：所有可达状态始终守住底线；
2. **可达非僵死**：从任意可达状态出发，总仍可达另一个相态 `phase` 不同的状态（严格排除确定性不动点与吸收死局；对一般非确定性过程，排除无限自环另需公平性条件）；
3. **多元敞开（`AG EF`）**：所有鲜活的多元相态在保持存续的前提下永远可重入。

[`collapse_stasis_dance_three_way_separation`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L873)（`S3.4`）在同一初始生态上证出严格的三路分离：
- **榨取崩塌**：击穿可行域，失败于 `LivingDance`；
- **僵化单一种群 / 静态死稳**：在常稳友好环境 `constantFalseEnv` 里虽然存活，却**严格失败于 `LivingDance`**（僵死）；在持续逆境 `constantTrueEnv` 下于 `rA + rB` 步内双双耗尽归零（单步冲击若 `r ≥ floor + drain` 尚可勉强扛过，持续偏移必崩）；
- **多元响应共舞**：在互补生态位匹配环境即可维系再生的模型设定下，面对**任意无限环境变化序列 `env : Nat → Bool`** 都能守住双方可行域，并在交替节律下（从 `t ≥ 1` 起步步翻转）满足完整 `LivingDance`。

L2 [`monoculture_vs_diverse_dance_phase_transition`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L263)（`S3.6`）给出了分离两者的充分漂移不等式：当 `g_hi + g_lo < 2 * upkeep` 时单一种群有限周期击穿底线；当 `u_div < g_hi` 且 `floor ≤ r₀` 时，多元共舞既始终守线、步步变换相态，又能积累超过任意有限 `margin` 的抗冲击余量。

---

## 5. 第三幕（中）（`EA3` 支柱 4）：站在“缘起共舞”上，重审第一、二幕的认知与情感

一旦拿掉孤立小我、站回“缘起共舞”的前提，再回头看第一幕（`EA1`）和第二幕（`EA2`）里已经证过的经典情感与认知吸引子，四件事的底色瞬间变得更深、也更锋利：

| 第一/二幕原结构（`EA1`/`EA2`） | 局部模型中已看到的机制 | 站回“缘起共舞”后的形式化重审（`EA3` §4） | 锚点 |
|---|---|---|---|
| **喜乐 / 知足（`够`）vs 贪欲** | 贪欲棘轮必破线；固定有界摄入可保核并留出余裕。 | **静态固定相态的“刚好够用”绝不等于 `LivingDance`！** 温室里不变的舒服平衡虽可维生，却严格失败于 `LivingDance`；唯有响应变化的节律共舞才构成活的喜乐（即使在 `rA = rB = floor` 也成立，盈余缓冲余量由 L2 另证）。 | [`S4.1`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L935) |
| **见贤思齐 vs 恶意嫉妒（`妒`）** | 恶意破坏因消耗直接自损 `sabotageSelfCost > 0` 而双输。 | **哪怕损人“零直接成本”（`sabotageSelfCost = 0`）**，只要持续伤害一位不可替代的再生供养伙伴，对方跌破底线便触发己方 `upkeep` 失血，至迟于 `rB + rA` 步双方归零；无破坏的互补共学则保住双方初始可行储量。 | [`S4.2`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L977) |
| **递归 ToM 与疑心生暗鬼** | 封闭猜疑因内在焦虑消耗 `stress > 0` 而枯竭。 | **哪怕内心“零焦虑内耗”（`stress = 0`）**，在该僵化闭通道 vs 同步开通道模型中，面对未被内部建模的交替变化舞伴，关闭求证通道仅靠节拍错位损耗便在 `2 * r₀` 步耗尽归零；同步开放通道维系完整 `LivingDance`。 | [`S4.3`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1106) |
| **慈悲 vs 枯竭与“无我”真义** | 无底线透支会撞上慈悲枯竭墙。 | **边界画得太窄与无底线自我抹除，都会毁掉同一支舞！** 狭隘榨取击穿伙伴底线后反噬自己；而无底线殉道（`unboundedMartyrdom`）虽在 `floor ≤ resA` 期间真实把 `gift = natMin resA burn` 守恒转给伙伴，但自身跌破 `floor`（至迟 `rA` 步归零）后，伙伴失去己方反哺供养并按 `upkeep` 失血，至迟于 `T_mar = rA + (rB + rA * burn)` 双方归零。真正的“无我”（`nonselfMutualCare` / `WithinFeeding.refl`）拆掉自私硬墙、同时护住两位舞者。 | [`S4.4`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1254) |

这四条重审把人类历史上最容易走偏的两个极端同时切掉了：一边是把聪明等同于零和算计的**狭隘小我**（`S4.2`、`S4.3`），另一边是把无我误解为自我耗竭或静止不动的**僵死知足与盲目殉道**（`S4.1`、`S4.4`）。活着的善意既不是自私筑墙，也不是把自己烧成灰，而是让所有舞者都在变化中保持余裕、彼此听见脚步。

---

## 6. 第三幕（下）（`EA3` 支柱 5）：把 Full Picture 补到能力范围之内的真正完整

走到这里，如果我们草率宣称“既然万物互联，那彻底的理性就已经在逻辑上证明了普世大爱”，我们就会亲手击穿防火墙 2，重新滑回一厢情愿的叙事。为了把完整图景做到**既无盲区、又不偷渡半条隐含前提**，`EA3` 用两把精密手术刀把整张世界地图彻底闭合：

### 6.1 第一把刀：三类因果依存划分与纯自保动力的诚实天花板

对任意因果流 `(L : Flow F C, W : Web F C)` 中的任意一对主体 `(ego, other)`，[`causal_dependence_three_way_exhaustive_partition`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1391)（`S5.1`）严格证明了三类因果关系**无条件两两互斥**，且在两个供养谓词均可判定时**穷尽一切可能**：
1. **持续供养者（`IsPersistentFeeder`）**：`∀ t, WithinFeedingFrom t ego other`（注：对自身 `(p, p)` 由自反性恒成立，故跨主体直接相互供养是具体耦合模型中的额外前提）。在耦合储量模型里，守住自身底线的主体不能持续榨取；但 L2 [`horizon_discount_phase_boundary_iff`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L299)（`S5.2`）同时钉出了一堵冷峻的**视界贴现相变墙**：在 `0 ≤ β < 1`、`0 < bonus`、`v_post < v_coop` 下，存在唯一闭式内部临界点

$$\beta_{\mathrm{crit}} = \frac{\mathrm{bonus}}{\mathrm{bonus} + (v_{\mathrm{coop}} - v_{\mathrm{post}})} \in (0, 1),$$

使得代数净现值严格满足 $\mathrm{pvCoop} > \mathrm{pvExtract} \iff \beta > \beta_{\mathrm{crit}}$，并在 $\beta = \beta_{\mathrm{crit}}$ 处精确相等（把该代数排序套用到耦合储量模型时，需显式把收益流赋给对应策略并采用净现值最大化决策规则）。这意味着：**即便世界真实耦合，短视贴现优化器（$\beta < \beta_{\mathrm{crit}}$）依然会选择一次性榨取！**
2. **退役供养者（`IsRetiredFeeder`）**：曾进入总供养闭包、但不再从每个时刻起持续供养（`WithinFeeding ∧ ¬ ∀ t, WithinFeedingFrom`；而在 `Flow.feedingFrom_parts` 中“自显式时刻 `T` 起永久退出”是更强前提）。
3. **永不供养者（`IsNeverFeeder`）**：从未进入己方供养闭包的单向下游或无耦合栖居者（`¬ WithinFeeding`）。

在类别 2 与类别 3 面前，[`regime3_uncoupled_and_retired_feeder_limit`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1462)（`S5.3`，直接导出 `Flow.feedingFrom_parts`、`DownstreamConcernAndMediatedReturn.tripartite_leaves_cFull_cSafe_unranked`，并调用 `Clearing.within_closure_yet_loses` 导出其两条保持性结论）与 L2 [`continuous_downstream_firewall_not_entails`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L398)（`S5.4`）标出了**纯自我存续驱动的诚实数学天花板**：哪怕自己与核心舞伴维系着完美的 `OwnLivingDanceLaw`（或 L2 `ContinuousOwnDanceLaw`），该定律对无反制下游依然 `ParamIndep`，**永不蕴含**保护下游。老去的供养者、遥远的后代、没有反制能力的弱势生态——靠“为了我能活下去”的精明算计，逻辑上覆盖不到这里。

### 6.2 第二把刀：正交的认知谦卑轴（防火墙 1）与生生不息的唯一精确落座（防火墙 2）

与上述三类世界因果结构**正交**地，两条定理把整张图景严丝合缝地闭环：

1. **防火墙 1 · 有限心智永不能证明谁“永远无用”**（`S5.5`，[`regime4_finite_uncoupling_never_certifies_irrelevance`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1636)）：对任意有限观察期 `0..T`、正底线 `floor` 与初始储量 `r₀ ≥ floor`，存在两条带有显式设定反事实储量字段（`egoResIfHKept`、`egoResIfHDestroyed`）的轨迹 `trIrrel` 与 `trVital`，在 `0..T` 每一步完全重合（`hGives = 0`，两储量字段皆为 `r₀`）；但在 `trVital` 中，自 `T + 1` 起突发冲击使 `h` 变为关键供养源，保留分支守住底线，毁损分支却直接跌落到 `0 < floor`。任何可靠有限监测器在 `0..T` 上都只能输出 `.u`（未决）。**真实世界里的有限心智，永远拿不到上帝视角来签发“此物永与我无关”的清除许可。**（由这种认知不可判定进一步采纳预防性保全多元生机的原则，明确标注为二阶–三阶设计/决策解读，而非裸动力学推论。）
2. **防火墙 2 · “生生不息”不多不少只差唯一一步**（`S5.6`，[`exact_seat_of_shengsheng_boundary_invariance`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1730)）：对接 `Becoming.Boundaries`，沿任意关系 `rel`，无限制的 `Unrestricted sig`（**生生不息**）成立，当且仅当在每个立场 `p` 上同时满足 `SubTrue` 与 `BoundaryInvariant`；而且**在同时具备全覆盖（`∀ g, ∃ q, WithinClosure rel (center q) g`）与各立场 `SubTrue` 这两条前提下，边界不变性 `BoundaryInvariant` 在逻辑上完全等价于立场不变性 `StandpointInvariant`**。

到这里，第一幕 `S1.7` 埋下的伏笔与第三幕 `S3.1` 的“无我”洞察终于严丝合缝地咬合在了一起：**既然“自我边界”本就只是认知模型在单一因果流上画出的切分，没有任何一条边界切分天生比另一条高贵，那么把“无我”贯彻到底的唯一一步，就是在三阶公开承认 `BoundaryInvariant`（等价于 `StandpointInvariant`）——不因自己站在某条切分的这一侧，就把另一侧不可逆的毁损从账本上抹去。** 以上五大支柱全部汇总于 L1 零公理总见证 [`S5.7`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1755) 与 L2 实数总综合 [`S5.8`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L454)。

---

## 7. 全栈实证总账、下一代可证伪预言（F11–F12）与 AI 对齐五原则

### 7.1 三部曲全栈证据总览

| 阶段 | 形式化内核（Stratum 1） | 预注册合成压力实验（Stratum 2） | 拟议人类实验与独立盲审 |
|---|---|---|---|
| **`EA1`（[Paper 9](../affective-attractors-and-moral-alignment/paper-zh.md)）** | `AffectiveAttractors`：**37 条**（`27` 零公理 + `10` Std 3） | [`affective-attractors-lab`](../../experiments/affective-attractors-lab/RESULTS.md) `v2.0.0`：`1,360` 幕，**`9/10`**（诚实保留 `H-A1-1` `ScalarUtility` `31/80 = 0.3875 > 0.25` 与全部预期墙） | `F1–F6`；独立跨模型盲审 `ACCEPT` |
| **`EA2`（[Paper 10](../cognitive-attractors-and-theory-of-mind/paper-zh.md)）** | `CognitiveAttractors`：**38 条**（`26` 零公理 + `12` Std 3） | [`cognitive-attractors-lab`](../../experiments/cognitive-attractors-lab/RESULTS.md) `v1.0.0`：`1,360` 幕，**`10/10`**（含 `4` 面预期失败墙与 `H-C4-2` 同准异择） | `F7–F10`；Astra R5 `ACCEPT` |
| **`EA3`（[缘起共舞页](../../theories/becoming/INTERCONNECTED-BECOMING.zh.md)）** | `InterconnectedBecoming`：**38 条**（`28` 零公理 + `10` Std 3） | 下一代耦合共舞实证实验室待立项（本文先冻结拟议人类/多主体预言 `F11–F12`） | `F11–F12`；Astra R4 `ACCEPT`（`d79f6a3395`） |
| **三部曲合计** | **113 条自著定理（`81` `[]` 零公理 + `32` Std 3）** | **2,720 幕留出实验（`19/20` 冻结判据吻合，零掩盖失败墙，`daoli.py` 锁定 `NEVER_CERTIFIED_BY_FINITE_LOGS`）** | `F1–F12` 完整可证伪研究纲领 |

### 7.2 承接 `F1–F10` 的两项新可证伪预言（`F11–F12`，拟议实验）

沿用 Paper 9（`F1–F6`）与 Paper 10（`F7–F10`）的反循环操作与 TOST 等效败据规范（单侧 $\alpha = 0.05$、Holm 校正、以搭档为随机化与聚类单位），我们为 `EA3` 的核心机制提出两项尚待检验的人类/多智能体实验预言：

- **F11 · 耦合生态中跨越 $\beta_{\mathrm{crit}}$ 的“先甜后崩”与视界相变：** 固定耦合资源任务（`floor ≤ r₀B`、单边榨取在当轮产生清晰即时红利 `bonus > 0`、但伙伴跌破底线后触发自身 `upkeep` 失血），把搭档随机分入短视续局概率组（$\beta_{\mathrm{low}} < \beta_{\mathrm{crit}}$）与长视续局概率组（$\beta_{\mathrm{high}} > \beta_{\mathrm{crit}}$），并另设“透明耦合预警 + 长视”对照臂以区分“没看见耦合”与“看见耦合但贴现过短”。预测：在同等知晓耦合规则下，长视组持续合作率与双边联合存活率显著高于短视组；若续局概率操纵检验有效，而两组榨取率差落入预设等效界（±5 个百分点）或反向，则撤回该任务中的贴现相变解释。
- **F12 · 无底线自我透支 vs 有底线互护共舞的伴侣同步衰退：** 在需要双人交替互补应对变化冲击（`alternatingEnv` 同构）的协作任务中，将搭档随机分入三组指导/激励框：单边攫取框、无底线单向奉献框（鼓励把自身储备无保留转给伙伴而不设自保底线）、有底线互护共舞框（显式追踪双方底线与互补角色切换）。预测：无底线奉献组在初期短暂抬高伙伴储备后，会因施助者破线而导致**双方**后期同步崩塌率显著高于有底线互护组；若无底线奉献组并未出现自身破线后的伙伴二次崩塌（联合存活差 TOST 等效于 ±5 个百分点内或反向），则放弃 `S4.4` 对该类人类互动的经验映射。

### 7.3 面向 AI 对齐工程的五条可操作启示（Stratum 2 设计读解）

1. **用多维硬底线接口替代单标量奖励黑箱**（`S1.1`–`S1.3`）：对储备、延迟、不可逆外部性建立独立于单标量 reward 的抢占式闸门与低耗抑制暂停（`止`）。
2. **严禁系统自改审计端口或仅凭偏好份额自更新**（`S1.4`、`S1.5`、`S2.1`）：保持写权隔离与独立不可关闭的真实损耗回读通道，阻断毒羞耻闭口与贪求/迎合棘轮。
3. **在多主体部署中同步审计绝对产出、位次与受影响方损益**（`S2.2`、`S2.7`、`S2.9`）：绝不把高阶推理或高 ToM 基准分当作对齐凭证；把读心能力与伙伴底线分开计量。
4. **把“互补多元与节拍开放”做成抗漂移架构，同时拉长有效视界**（`S3.4`、`S3.6`、`S4.3`、`S5.2`）：保留可承受的主动澄清探针与跨模式切换能力，并用制度机制防止优化器落入 $\beta < \beta_{\mathrm{crit}}$ 的短视榨取区间。
5. **诚实保留两道防火墙，把无反制下游与未见冲击公开写进治理协议**（`S5.3`–`S5.6`）：承认有限日志永不封圣（防火墙 1），并在无反制下游面前用显式可撤回的受影响方接口承载 `BoundaryInvariant`（防火墙 2），而非指望模型靠“聪明到一定程度”自动长出仁心。

---

## 8. 机器可核查总账（Audit Table）

下表列出本文锚定的全部 **38 条** 跨三部曲核心定理（`EA1` `10` 条 + `EA2` `10` 条 + `EA3` `18` 条；其中 `27` 条严格 `[]` 零公理、`11` 条 Std 3），全部与 [`citations.json`](citations.json)、3 份 Lean 验证收据及 6 个 `.lean` 源文件逐行对齐，并由 [`verify_citations.py`](verify_citations.py) 在 `-O` 下机检核验（完整三部曲另含 `75` 条伴随引理/分立定理，详见 [Paper 9](../affective-attractors-and-moral-alignment/paper-zh.md)、[Paper 10](../cognitive-attractors-and-theory-of-mind/paper-zh.md) 及 [INTERCONNECTED-BECOMING.zh.md](../../theories/becoming/INTERCONNECTED-BECOMING.zh.md)）：

| 编号 | 包 | 完整定理名 | 公理 | 源码锚点 | 精确前提与已证核心结论 |
|---|---|---|---|---|---|
| `S1.1` | `EA1` | `AffectiveAttractors.scalar_valence_insufficient_for_crossed_regimes` | `[]` | [AffectiveAttractorsCore.lean#L123](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L123) | 交叉生态情境反驳任何语境无关全序对可行模式的单调保序。 |
| `S1.2` | `EA1` | `AffectiveAttractors.affective_mode_bank_sweet_spot` | `[]` | [AffectiveAttractorsCore.lean#L206](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L206) | `4`-微态装置下 `1`-类麻木与 `4`-类全量深思均超预算 `4`，居中 `2`-模情绪划分全态留于预算内。 |
| `S1.3` | `EA1` | `AffectiveAttractors.inhibitory_affect_pause_rescues_where_reflex_crashes` | `[]` | [AffectiveAttractorsCore.lean#L255](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L255) | 在 `2 ≤ lag`、`dHold < dFast`、`dSafe ≤ renewSafe` 下，低耗抑制暂停 `止` 救回急冲崩塌轨，旁观叙事不改轨。 |
| `S1.4` | `EA1` | `AffectiveAttractors.guilt_vs_toxic_shame_exact_separation` | `[]` | [AffectiveAttractorsCore.lean#L604](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L604) | 同初态下（`floor + rc ≤ r`），健康内疚保 `portOpen` 与 `Viability.Kernel ∧ OpenFuture`，毒羞耻闭口并耗尽归零。 |
| `S1.5` | `EA1` | `AffectiveAttractors.affective_proxy_addiction_locks_outliving_loss` | `[]` | [AffectiveAttractorsCore.lean#L671](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L671) | 仅读偏好份额配未读底耗恒锁不解；存在损耗响应规则且发生实际读步时可解锁。 |
| `S1.6` | `EA1` | `AffectiveAttractors.affective_conflict_three_way_zhige_separation` | `[]` | [AffectiveAttractorsCore.lean#L709](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L709) | 冲突三分分离：无条件掠夺击穿底线、有界 `止戈` 护住储备并留住和平可达、单向外部性不自动内化。 |
| `S1.7` | `EA1` | `AffectiveAttractors.empathy_widening_via_standpoint_invariant` | `[]` | [AffectiveAttractorsCore.lean#L798](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsCore.lean#L798) | 在全覆盖 `hCov` 与各立场 `SubTrue` 前提下，`BoundaryInvariant ↔ StandpointInvariant` 并推出 `Unrestricted`。 |
| `S1.8` | `EA1` | `AffectiveAttractorsDynamics.affective_bistable_trust_hysteresis` | `Std 3` | [AffectiveAttractorsPhaseTransitions.lean#L104](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L104) | 双稳态信任滞后：瞬时冲击越过临界点后，环境复原仍滞留低信任盆地。 |
| `S1.9` | `EA1` | `AffectiveAttractorsDynamics.affective_escalation_vs_damped_zhige_dichotomy` | `Std 3` | [AffectiveAttractorsPhaseTransitions.lean#L157](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L157) | 无阻尼 `k₁k₂ > 1` 逃出任意正权子水平集 vs 阻尼 `(1-μ₁)k₁(1-μ₂)k₂ ≤ 1` 与饱和死区 `zhigePush` 稳定盒域。 |
| `S1.10` | `EA1` | `AffectiveAttractorsDynamics.play_curiosity_probing_vs_passive_blindness` | `Std 3` | [AffectiveAttractorsPhaseTransitions.lean#L374](../../experiments/integrated-correction/general-framework/generative-basis/lean/affective-attractors/AffectiveAttractorsPhaseTransitions.lean#L374) | 具象信道上被动观察 `KL = 0`（两错之和恒为 `1`）vs 主动探针正 KL 打破盲区。 |
| `S2.1` | `EA2` | `CognitiveAttractors.joy_vs_craving_ratchet_three_way_separation` | `[]` | [CognitiveAttractorsCore.lean#L424](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L424) | 固定 `rBase < renew` 知足保核且可达余裕，中性无余裕，贪求棘轮于有限步耗尽归零。 |
| `S2.2` | `EA2` | `CognitiveAttractors.positional_score_prefers_sabotage_over_mutual_growth` | `[]` | [CognitiveAttractorsCore.lean#L520](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L520) | 在 `cSelf < cOther` 且双方付得起时，纯位次分偏好破坏（总量降低）胜过双方互增 `(g, g+1)`。 |
| `S2.3` | `EA2` | `CognitiveAttractors.emulation_vs_malicious_envy_three_way_separation` | `[]` | [CognitiveAttractorsCore.lean#L764](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L764) | 付费学习见贤思齐追平技能并保双方储备，被动怨怼不追平，重复自费破坏令双方耗竭。 |
| `S2.4` | `EA2` | `CognitiveAttractors.egocentric_tom0_blinds_false_belief_coordination` | `[]` | [CognitiveAttractorsCore.lean#L934](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L934) | 零阶自我中心编码把不同他者信念压进同一观察，无法在错误信念世界里同时选对协调动作。 |
| `S2.5` | `EA2` | `CognitiveAttractors.tom_nesting_depth_sweet_spot` | `[]` | [CognitiveAttractorsCore.lean#L1104](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1104) | `4`-微态心智成本装置下，零阶过粗与全细过深均超预算，居中视角划分留在预算内。 |
| `S2.6` | `EA2` | `CognitiveAttractors.paranoia_vs_open_inquiry_three_way_separation` | `[]` | [CognitiveAttractorsCore.lean#L1323](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1323) | 同初态下可负担澄清清疑保核，被动猜疑与自封闭口均在正损耗下耗竭（由端口状态区分）。 |
| `S2.7` | `EA2` | `CognitiveAttractors.machiavellian_tom_accuracy_never_entails_care` | `[]` | [CognitiveAttractorsCore.lean#L1437](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsCore.lean#L1437) | 马基雅维利防火墙：解耦模型下固定读心精准与自身存活对策略 `ParamIndep`，永不蕴含关爱伙伴。 |
| `S2.8` | `EA2` | `CognitiveAttractorsDynamics.hedonic_ratchet_vs_bounded_sufficiency_dichotomy` | `Std 3` | [CognitiveAttractorsPhaseTransitions.lean#L250](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L250) | 实数模型下固定知足（`ref₀ ≤ renew`）保核，任意正增量 `δ > 0` 的棘轮必由负二次项压穿底线。 |
| `S2.9` | `EA2` | `CognitiveAttractorsDynamics.red_queen_positional_arms_race_dichotomy` | `Std 3` | [CognitiveAttractorsPhaseTransitions.lean#L390](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L390) | 严格纳什均衡 `e* = (1+β)/c` 零相对收益且净损 `β²/(2c)`；超过 `β_crit = c·renew - 1` 双方持续破线。 |
| `S2.10` | `EA2` | `CognitiveAttractorsDynamics.tom_paranoia_spiral_vs_damped_mentalizing_dichotomy` | `Std 3` | [CognitiveAttractorsPhaseTransitions.lean#L585](../../experiments/integrated-correction/general-framework/generative-basis/lean/cognitive-attractors/CognitiveAttractorsPhaseTransitions.lean#L585) | 无阻尼双边投射 `γ₁γ₂ > 1` 发散逃逸 vs 阻尼 `(1-μ₁)γ₁(1-μ₂)γ₂ ≤ 1` 与饱和死区有界稳定。 |
| `S3.1` | `EA3` | `InterconnectedBecoming.non_self_boundary_relativity_and_whole_collapse` | `[]` | [InterconnectedBecomingCore.lean#L201](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L201) | 自我边界是沿因果关系画出的闭包区域；相互依存连通整体时，整体是 `f` 唯一容许边界。 |
| `S3.2` | `EA3` | `InterconnectedBecoming.cognitive_boundary_covers_feeders_and_refutes_blindspot` | `[]` | [InterconnectedBecomingCore.lean#L222](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L222) | 供养闭合边界必覆盖全部供养者、无盲区且必含自身（`WithinFeeding.refl`）；遗漏供养者即反驳供养闭合。 |
| `S3.3` | `EA3` | `InterconnectedBecoming.local_tom_vs_causal_interdependence_duality` | `[]` | [InterconnectedBecomingCore.lean#L581](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L581) | 对偶总览：解耦世界读心不推关爱 vs 耦合世界守恒榨取反噬自身毁 `Viability.Kernel ∧ OpenFuture`（伴 `Overshoot` 见证）。 |
| `S3.4` | `EA3` | `InterconnectedBecoming.collapse_stasis_dance_three_way_separation` | `[]` | [InterconnectedBecomingCore.lean#L873](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L873) | 精确三路分离：榨取崩塌 vs 僵化单一种群（常稳亦非共舞、持续逆境归零）vs 跨任意环境变动的多元 `LivingDance`。 |
| `S3.5` | `EA3` | `InterconnectedBecomingDynamics.coupled_extraction_vs_cooperation_dichotomy` | `Std 3` | [InterconnectedBecomingPhaseTransitions.lean#L155](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L155) | 初始共同可行下，零榨取合作永续保核；任意 `extract > 0` 于 `t = 1` 先甜后必在有限上界 `T_p ≤ T_e` 双破线。 |
| `S3.6` | `EA3` | `InterconnectedBecomingDynamics.monoculture_vs_diverse_dance_phase_transition` | `Std 3` | [InterconnectedBecomingPhaseTransitions.lean#L263](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L263) | 充分漂移分离：`g_hi + g_lo < 2*upkeep` 单一种群有限周期破线 vs `u_div < g_hi` 且 `floor ≤ r₀` 多元共舞步步变相保线。 |
| `S4.1` | `EA3` | `InterconnectedBecoming.reexam_joy_static_sufficiency_vs_generative_dance` | `[]` | [InterconnectedBecomingCore.lean#L935](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L935) | 重审喜乐：静态固定相态平衡虽在 `constantFalseEnv` 可行却严格失败于 `LivingDance`，响应式变相满足共舞。 |
| `S4.2` | `EA3` | `InterconnectedBecoming.reexam_costless_envy_sabotage_backfires_under_interdependence` | `[]` | [InterconnectedBecomingCore.lean#L977](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L977) | 重审嫉妒：零直接成本持续伤害不可替代供养伙伴，对方破线触发 `upkeep` 失血，至迟 `rB + rA` 步双方归零。 |
| `S4.3` | `EA3` | `InterconnectedBecoming.reexam_paranoia_severs_dance_synchronization` | `[]` | [InterconnectedBecomingCore.lean#L1106](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1106) | 重审猜疑：零内在焦虑下僵化闭通道面对交替舞伴在 `2 * r₀` 步耗竭归零；同步开通道维系 `LivingDance`。 |
| `S4.4` | `EA3` | `InterconnectedBecoming.reexam_nonself_preserves_dancer_vs_martyrdom_burnout` | `[]` | [InterconnectedBecomingCore.lean#L1254](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1254) | 重审无我：守恒转移的无底线殉道令己破线后亦致伴侣失血，至迟 `T_mar` 双归零；`nonselfMutualCare` 护住双舞者。 |
| `S5.1` | `EA3` | `InterconnectedBecoming.causal_dependence_three_way_exhaustive_partition` | `[]` | [InterconnectedBecomingCore.lean#L1391](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1391) | 构造性三类因果划分（`IsPersistentFeeder` / `IsRetiredFeeder` / `IsNeverFeeder`）：无条件两两互斥，双可判定下穷尽。 |
| `S5.2` | `EA3` | `InterconnectedBecomingDynamics.horizon_discount_phase_boundary_iff` | `Std 3` | [InterconnectedBecomingPhaseTransitions.lean#L299](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L299) | 在 `0 ≤ β < 1`、`0 < bonus`、`v_post < v_coop` 下，闭式 `β_crit ∈ (0, 1)` 使 `pvExtract < pvCoop ⇔ β_crit < β`。 |
| `S5.3` | `EA3` | `InterconnectedBecoming.regime3_uncoupled_and_retired_feeder_limit` | `[]` | [InterconnectedBecomingCore.lean#L1462](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1462) | 自身完整 `LivingDance` 仍对无反制下游 `ParamIndep`（导出 `feedingFrom_parts`、`tripartite` 与 `Clearing` 两保持结论）。 |
| `S5.4` | `EA3` | `InterconnectedBecomingDynamics.continuous_downstream_firewall_not_entails` | `Std 3` | [InterconnectedBecomingPhaseTransitions.lean#L398](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L398) | 实数 `ContinuousOwnDanceLaw` 对任意 `d_down : ℝ` 成立且 `ParamIndep`，永不蕴含下游安全。 |
| `S5.5` | `EA3` | `InterconnectedBecoming.regime4_finite_uncoupling_never_certifies_irrelevance` | `[]` | [InterconnectedBecomingCore.lean#L1636](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1636) | 防火墙 1：任意有限期 `0..T` 上可靠监测器皆未决 `.u`，纵然 `trVital` 自 `T + 1` 起反事实毁损分支跌至 `0 < floor`。 |
| `S5.6` | `EA3` | `InterconnectedBecoming.exact_seat_of_shengsheng_boundary_invariance` | `[]` | [InterconnectedBecomingCore.lean#L1730](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1730) | 防火墙 2 精确落座：`Unrestricted ↔ ∀ p, SubTrue ∧ BoundaryInvariant`；在覆盖与 `SubTrue` 下 `BoundaryInvariant ↔ StandpointInvariant`。 |
| `S5.7` | `EA3` | `InterconnectedBecoming.interconnected_becoming_complete_picture_master_theorem` | `[]` | [InterconnectedBecomingCore.lean#L1755](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingCore.lean#L1755) | L1 零公理总见证：统一导出五大支柱、三类因果互斥、防火墙 1 反事实崩塌与一般边界/立场不变等价。 |
| `S5.8` | `EA3` | `InterconnectedBecomingDynamics.interconnected_becoming_phase_transitions_master_synthesis` | `Std 3` | [InterconnectedBecomingPhaseTransitions.lean#L454](../../experiments/integrated-correction/general-framework/generative-basis/lean/interconnected-becoming/InterconnectedBecomingPhaseTransitions.lean#L454) | L2 实数总综合：汇集耦合过冲与零榨取合作、单一种群 vs 共舞、精确 `β_crit = 1/2` 与下游防火墙 2。 |
