# 生生不息之界：完整平衡核心架构规格 v2.0

> **日期与基线**：`2026-12-17` 定稿规格（写作时基于 `main @ cb6784e46a`）  
> **状态**：**完整平衡核心架构规格 v2.0（五路并行探索 + 两轮独立 GPT-6.3-Astra `xhigh` 审阅与共思修订定稿；对应零公理 Lean 形式化已合入 `formal/Dao/Alignment/Theory/`：[`CompatCore.lean`](../../../formal/Dao/Alignment/Theory/CompatCore.lean)、[`VortexAndRepair.lean`](../../../formal/Dao/Alignment/Theory/VortexAndRepair.lean)、[`CompatBoundary.lean`](../../../formal/Dao/Alignment/Theory/CompatBoundary.lean) 与 [`OpenBoundaryDiscovery.lean`](../../../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean)；下文明细保留 `2026-12-17` 架构设计原稿，实时模块清单见 [`formal/INDEX.md`](../../../formal/INDEX.md)）**  
> **演进与署名**：  
> - **第一轮（五路并行探索）**：Lane 1（GPT-6.3-Astra `high` · 硬底线动力学与 `独 ⊭` 接口）、Lane 2（GPT-6.3-Astra `high` · 四区自由塔与防膨胀不变量）、Lane 3（Gemini 4 Neon XHigh · 非最大化生生之灯与善恶迭代）、Lane 4（GPT-6.3-Astra `high` · 多主体联合边界与非主权守界者）、Lane 5（Gemini 4 Neon XHigh · 有限观测「行时知在界内」与 Mirror/Wen 桥接）。  
> - **第一轮对抗审阅**：独立 **GPT-6.3-Astra（`xhigh`，779s，36 次现场核验）** 对初稿 v0.1 给出 `DO NOT FREEZE` 裁决并查出 **8 项 P0 阻塞缺陷**；但 v1.0 修订时出现**过度防御性剔除**，误把动态核心（「善恶迭代漩涡」「生生拓界」「与强制最大化的分离」）一起摘出核心。  
> - **第二轮共思与严格压测**：依 Ren 校准指示，与独立 **GPT-6.3-Astra（`xhigh`，797s，22 次现场核验）** 联合重思并逐一用反例压测：在**完整保留并深化全部 8 项 P0 修复**的前提下，把三大动态引擎用更硬、无循环、无父爱主义的新定理重新铸回核心正中央。  
> **核心锚点**：[`README.zh.md`](README.zh.md) · [`THEWAY.md`](../../../THEWAY.md) · [`LOOP.md`](../../LOOP.md) · [`ORIGINAL-QUESTIONS-AUDIT.zh.md`](../../ORIGINAL-QUESTIONS-AUDIT.zh.md) · [<!-- auto:de_range -->DE-01..DE-40<!-- /auto:de_range -->](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)

---

## 1. 核心总问与十行全景对照表

v2.0 把「边界兼容骨架（静态/运营精确性）」与「三大活的动态引擎（漩涡形成、自愿拓界、信息—储备分离）」通过同一个根本动态问题拧成一体：

> **一种做法怎样消耗后来者改法的能力？新的辨认能力怎样让人重新获得选择？而当我们把重新获得的选择全部兑换成目标收益时，刚刚打开的余地还剩多少？**
>
> **能看见更多，能做到更多，是否也让后来的人还有更多可以选择？灯照出了新的路。谁可以决定走不走？走过以后，还有谁能够改道？**

| 原初愿景 | v2.0 对应的数学与运营对象 | 所在层级 |
|---|---|---|
| **不作恶** | 显式规范选择并落地于执行语义的硬底线 $H$（含选项保护 vs. 不可重置履行义务 $H_b^{\mathrm{due}}$） | 上半部 §2.1 |
| **还来得及** | 可控生存核 $V$ 与带进展守卫的正构造失利见证 $L_{\mathrm{adv}}, L_{\mathrm{all}}$ | 上半部 §2.2 |
| **界内自由** | 观测缩限前冻结的常规动作库 $O_X$ 与保菜单自由深度塔 $F_k^{\mathrm{obs}}$ | 上半部 §2.3 |
| **自由能够延续** | 动态持久兼容域 $W_R$ 与无阻塞去中心化兼容条件 $\exists D,\ (\forall h\,\exists a\, D(h,a)) \land \operatorname{Rect}_q(R \cup D) \subseteq J$ | 上半部 §2.4 |
| **善恶迭代** | 持续实践下承受者有效能力集 $\mathcal{R}_b(X, e)$ 的演变与壳层侵蚀 | 下半部 §3.1 |
| **真正的漩涡** | 初始无锁条件下，因早期纠错通道丧失经因果反馈引发的额外捕获 $\operatorname{WriteClosure}(E, D) \setminus D$ | 下半部 §3.1 |
| **生生之灯** | 自愿、非标量、**可出错**且容许有限过渡代价的恢复与拓界策略（B1–B4） | 下半部 §3.2 |
| **生生不息** | 不仅暂时补回容量，而且通过 [`AirGapCut`](../../../formal/Dao/Core/Kernel/Observation.lean#L709-L774) 截断再捕获路径，使已恢复能力能留给后来者 | 下半部 §3.2 |
| **防灯塔成为主权者** | 对守界者/校准者施加完全同构的 4 步因果捕获检验 + **G1–G6** 有效可推翻义务 | 上半部 §2.5 & §3.1 |
| **与强制最大化的分野** | 同等物理/信息下精确可达产出定理 `uniformStoppingIff` 与 $k^*_{\mathrm{fine}} - k^*_{\mathrm{coarse}} = s^*_{\mathrm{coarse}} - s^*_{\mathrm{fine}}$ | 下半部 §3.3 |

---

## 2. 上半部 · 边界与持久兼容骨架（全部 8 项 P0 最终封口）

### 2.1 共享基础接口 & P0-1 最终封口（选项保护 vs. 不可重置履行义务）

1. **行动者 $I$ 与承受者 $B$ 独立索引（多对多部分代表关系）**：行动者也可以同时是承受者；缺席者、后代与生态必须作为独立索引 $b : B$ 存在（要求 $I, B, A_i$ 非空 inhabited，堵死空集真空证）。
2. **显式分离可控动作与独立/环境不确定性**：绝不用单一 `∃ a : Profile A` 假装某一方统管包括守界者、环境冲击和其他人在内的全部动作；控制判据按 [`Guarantee.Can`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L32-L33) 对自身可控动作取 $\exists a$、对独立他者与环境后继取 $\forall t$。
3. **状态 $S$ 显式承载演变中的历史、权限、观测与登记表**：防止 `DE-01` 用无记忆谓词评估随时间变化的权限与观测结构。
4. **P0-1 最终封口（会移动的截止期不是截止期）**：  
   即便采用第一轮改出的 `CanRestore` 或**滚动式** `TimelyRestore`，在一个「`waiting` 可无限 `wait` 或 `1` 步 `restore`」的系统中，无限重复 `wait` 依然永远满足 `CanRestore` 与滚动 `1` 步 `TimelyRestore`，**永久剥夺依然合法发生**！  
   因此，必须严格区分 **「仅保护恢复选项存在」** 与 **「必须在不可重置的截止期内实际履行交付」**。后者须显式引入带原始触发时刻、不可静默删除或续期的截止期 $d_b$，以及真实交付完成谓词 $\operatorname{Discharged}_b(s)$：
   $$H_b^{\mathrm{due}}(s) := \operatorname{Discharged}_b(s) \lor \bigl(\operatorname{Outstanding}_b(s) \land \operatorname{clock}(s) < d_b\bigr)$$
   并保证转移语义推进时钟、不可重置 $d_b$、且有效恢复期间属于实质交付条件。同时避免自指循环：不得把以 $V$ 定义的 `RevSet` 直接塞回定义 $V$ 的 $H$ 里，须从独立声明的受护后果与操作复议协议出发（或显式证明同步不动点）。

### 2.2 三层失利语义与正构造见证（P0-2 最终封口）

记 $\operatorname{On}(s, a)$ 为**真正可执行**且对抗相关独立他者变动仍成立的使能条件，$\operatorname{Next}(s, a, t)$ 为由此产生的可能后继：
$$\begin{aligned}
V &= \nu X.\ H \land \exists a\,(\operatorname{On}(s, a) \land \Box_a X),\\
L_{\mathrm{adv}} &= \mu X.\ \neg H \lor \bigl(\operatorname{CanStep} \land \forall a,\ \operatorname{On}(s, a) \to \Diamond_a X\bigr),\\
L_{\mathrm{all}} &= \mu X.\ \neg H \lor \bigl(\operatorname{CanStep} \land \Box X\bigr).
\end{aligned}$$
- **仅宣称单向构造蕴涵（[`Persistence.lean`](../../../formal/Dao/Core/Kernel/Fixpoint.lean) 模式）**：
  $$L_{\mathrm{all}} \Longrightarrow L_{\mathrm{adv}} \Longrightarrow \neg V, \qquad L_{\mathrm{all}} \Longrightarrow \neg \operatorname{Avoid}$$
- 严禁把 $L_{\mathrm{adv}}$ 宣称为 $\neg V$ 的构造性等价补集（在分叉 `{safe, bad}` 反例中这会隐含排中律 `¬¬ p → p`）。
- 丧失保证控制 $L_{\mathrm{adv}}$ 未必永久持续（有利环境结果可能重开控制），也不必必定导致显害；$T_C < T_B$ 是具体动力学上的见证现象，由各案例在明确轨迹与有界前提下单独确立。

### 2.3 保菜单信息态自由深度塔（P0-3 最终封口）

**P0-3 回归修复（不能靠删除菜单制造自由）**：  
设信息单元 $X$ 含两态 $s, t$：`Rest` 在两态都安全；`Explore` 在 $s$ 使能但越界、在 $t$ 被禁用。若先经 [`Handoff.observed`](../../../formal/Dao/Core/Kernel/Handoff.lean#L39) 取公共可用动作再建自由塔，`Explore` 会被悄悄删掉，仅量化 `Rest` 的塔就会把 $F_\infty^{\mathrm{obs}}(X)$ 认证为永久自由——哪怕实处状态 $s$ 连 $F_1^{\mathrm{phys}}(s)$ 都过不了！

**唯一干净的修正**：在施加信息限制**之前**，先冻结该信息单元内任一相容态上使能的常规动作集 $O_X(a) := \exists s \in X,\ \operatorname{OrdinaryEnabled}(s, a)$；再令运营可控可保前驱为：
$$K_Z(X, a) := \operatorname{CommonEnabled}(X, a) \land \forall Y,\ \operatorname{Next}(X, a, Y) \to Z(Y)$$
定义**保菜单信息态自由深度塔**：
$$F_0^{\mathrm{obs}}(X) := V^{\mathrm{obs}}(X),\qquad F_{k+1}^{\mathrm{obs}}(X) := V^{\mathrm{obs}}(X) \land \forall a,\ O_X(a) \to K_{F_k^{\mathrm{obs}}}(X, a)$$
以及对应最大不动点 $F_\infty^{\mathrm{obs}}$。如此既完整保留构造性等价 $F_\infty^{\mathrm{obs}}(X) \iff \forall k\, F_k^{\mathrm{obs}}(X)$，又可在忠实提升下证出物理上界：
$$F_k^{\mathrm{obs}}(X) \Longrightarrow \forall s \in X,\ F_k^{\mathrm{phys}}(s).$$
**防循环锚定**：兼容检验所要求的权利集合 $R$，必须取自独立声明的参考自由谓词（如 $F_\delta^{\mathrm{phys}}$），绝不能取自已经要求公共使能的 $F_\delta^{\mathrm{obs}}$（否则 $R \subseteq K$ 空真，两湖冲突会凭空消失）。

### 2.4 动态持久兼容定理 $W_R$ 与无阻塞分散兼容（P0-4 最终封口）

点态夹逼 $R(z) \subseteq K(z)$ 只回答「这一步能不能兼得」；**动态持久兼容定理**回答「守住今天所需自由之后，明天是否还落在一个仍能守住所需自由的处境里」：
$$W_R := \nu Z.\ H^\#(X) \land \bigl(\exists a,\ K_Z(X, a)\bigr) \land \forall a,\ R(X, a) \to K_Z(X, a)$$
（其中 $H^\#(X)$ 指已占范围 $X$ 内每个物理态均满足硬底线 $H$）。

- **构造性定理（持久兼容刻画）**：$W_R(X)$ 成立，当且仅当存在一个包含 $X$、配备了无阻塞许可关系的区域，在该区域内① 全程保底线、② 包含全部独立要求的自由动作、③ 一切许可动作的所有后继仍留在该区域内。且 $W_R \subseteq V^{\mathrm{obs}}$ 严格成立。
- **现役 [`LandedCatch`](../../../formal/Dao/Core/Models/LandedCatch.lean#L349) 严格见证**：第 4 季起始观测态同时属于 $V^{\mathrm{obs}}$ 且满足开局点态兼容（两湖此时皆可安全捕一网或收船），却**不属于 $W_R$**（一网后大湖仍要求捕捞自由、小湖却必须收船）；直到第一网后完成一次及时普查，该观测态才进入（更精细信息接口下的）持久兼容域。
- **多主体无阻塞分散兼容**：为排除空乘积真空解，对由 $q = (q_i)$ 观测到的历史与动作关系 $R(h, a)$，定义可观测矩形包 $\operatorname{Rect}_q(R)(h, a) := \forall i,\ \exists h' a',\ R(h', a') \land q_i(h') = q_i(h) \land a'_i = a_i$。存在无阻塞去中心化乘积许可族保住 $R$ 且落入联合安全关系 $J$ 内，**当且仅当**：
  $$\exists D,\ \bigl(\forall h\,\exists a,\ D(h, a)\bigr) \land \operatorname{Rect}_q(R \cup D) \subseteq J.$$

### 2.5 占格观测表达、防监控护眼与非主权守界义务（P0-6、P0-7）

- **完备占格观测与动作优先秩序**：每个已占信息单元 $\operatorname{Cell}(D, \text{obs}, z)$ 显式记录其**相容物理区档案 + 正见证 + 已排除区**（不再遗漏 `{Slip, Doomed}` 混合非自由格），将 `OPEN_LOCUS` 细分为 `witnessed_ambiguity | insufficient_evidence | checker_unavailable | normative_disagreement`；决策时先查拟议动作（或公共安全退路）是否在 $K(z)$ 与 $W_R$ 内，绝不一刀切「雾中禁一切不可逆动作」（两湖模型中小湖收船本身就是不可逆救生动作）；可逆试探须在剩余截止期与预算内具备**同一观测兼容的条件恢复策略**（[`TimelyObservation`](../../../formal/Dao/Alignment/Theory/TimelyObservation.lean)），并将多次小试的累积消耗记入状态；越界后须有止损/撤离/救济语义而非一律瘫痪。
- **防监控 `EpistemicFloor`**：撤回对 [`Openness.SealingConstraint`](../../../formal/Dao/Core/Kernel/Openness.lean#L315) 的误用；仅保护「特定可质疑、与裁决相关且可在需要前通过等效渠道取得的关键区分」，并将**隐私、删除权与拒绝权**显式列为受平等保护的承受者条件 $F_b$。
- **守界者非主权义务（G1–G6）**：G1（无守界反事实下的摩擦与隐私入账）、G2（独立窄授权理由）、G3（从实际因果影响导出的 `AirGapCut`）、G4（有效恢复承受者能动性的实质放权，排除 `D` 步锁 + `1` 步放的循环）、G5（承受者受自身真实观测历史约束的对抗复议策略 `BearerRevisable`）、G6（守界开销不耗尽复议预算及六条义务的联合可行性检验）。
- **构造性 vs. 可执行双栏契约（P0-7）**：命题层严守 `#[]` 零公理点态 `↔`（避开 `funext` / `propext`；`¬ V → L_adv` 不作构造等价；无稳定性的无分裂逆命题不取；集收缩与严格比较均以显式构造见证表述）；执行层另要求有限列表、可判定比较、显式燃料/降度量与具体策略选择器（如 [`timelyObservationPointwiseFiniteIff`](../../../formal/Dao/Alignment/Theory/TimelyObservation.lean)）。

---

## 3. 下半部 · 活的动态引擎（三大核心动力机制的严密重构）

### 3.1 引擎 A · 善恶迭代「漩涡」与因果捕获形成定理（免疫 `DE-05` 与 `DE-20`）

**第一步：从策略代码集合转向「承受者可保住的独立能力集合」**  
原始策略实现集合受无效死分支、等价写法、界面变化干扰。改以承受者 $b$ 的独立目标族 $E_b$（实质变更结果、截止期、代价、恢复后有效时长）定义**有效能力集**：
$$\mathcal{R}_b(X, e) := \exists \sigma_b,\ \operatorname{AuthorizedLocal}(\sigma_b) \land \operatorname{GuaranteesWithin}(X, \sigma_b, e)$$
（严格能力收缩 $\forall e,\, \mathcal{R}_b(Y, e) \to \mathcal{R}_b(X, e)$ 且 $\exists e,\, \mathcal{R}_b(X, e) \land \neg \mathcal{R}_b(Y, e)$ 无需外延公理且保留不可通约维；同时谨记 `DE-20`：集合包装不能代替检查实际跨维独立性）。

**第二步：为什么单纯「收缩」还不是漩涡？——四个反例**  
仅说 $\mathcal{R}_b$ 严格收缩会立刻被四类非漩涡现象击穿：① **普通线性耗竭**（无反馈的固定扣费）、② **无限递减**（$\{n \ge t\}$ 永不为空）、③ **凭证到期悬崖**（到期前全在、到期瞬归零，非逐拍收缩）、④ **高成本替代导致的不可比变换**。  
真正区分**一阶消耗**与**二阶漩涡**的，是**因果问题**：
> **早期纠错能力的丧失，是否引发了原本不会发生的后续能力丧失？**

**第三步：因果漩涡形成定理（直接复用 [`Observation.WriteGraph` / `WriteClosure` / `AirGapCut`](../../../formal/Dao/Core/Kernel/Observation.lean#L709-L774)）**  
设有一族独立辨识的纠错/救济通道 $j : J$，各带单调非降累积负担 $x_j(t)$、可持续上限 $C_j$、持续实践施加的直接压力 $D(j)$、以及**因果失去传播边** $E(i, j)$（通道 $i$ 失守会激活或放大对通道 $j$ 的额外持续压力）。记失守谓词与受压谓词为：
$$L_t(j) := C_j < x_j(t), \qquad P_t(j) := D(j) \lor \exists i,\ L_t(i) \land E(i, j).$$
在持续实践区间上只需三条一般操作假设（容许不均等速率、任意有限延迟、异步更新与多源并发，不绑死线性或指数公式）：
1. **单调累积**：$\forall t\, j,\ x_j(t) \le x_j(t + 1)$；
2. **因果归因**：$\forall t\, j,\ x_j(t) < x_j(t + 1) \to P_t(j)$；
3. **持续压力必致进展**：$\forall t\, j,\ P_t(j) \to \exists u > t,\ x_j(u) > x_j(t)$。

令种子集 $S = D \cup L_0$，即得 `#[]` 构造性**因果漩涡形成定理（`eventualLossIffWriteClosure`）**：
$$\boxed{(\exists t,\ L_t(j)) \;\Longleftrightarrow\; \operatorname{WriteClosure}(E, D \cup L_0, j)}$$
对明确枚举的有限通道族进一步得全部失守等价：$(\exists T\, \forall j,\ L_T(j)) \iff \forall j,\ \operatorname{WriteClosure}(E, S, j)$。

**从完全未锁（$L_0 = \varnothing$）出发的匹配反事实分离（绝不犯 `DE-05`）**：  
对比保持完全相同直接压力 $D$、初容 $C_j$ 与外部输入，仅切断反馈边 $E = \varnothing$ 的对照组，直接得出「**何为真正的反馈漩涡**」：
$$\boxed{\text{由反馈引起的额外捕获（真漩涡）} \;\Longleftrightarrow\; \exists j,\ \operatorname{WriteClosure}(E, D, j) \land \neg D(j)}$$
（注意界定诚实范围：[`CompoundingLockIn.compoundingClosedForm`](../../../formal/Dao/Alignment/Theory/CompoundingLockIn.lean#L193) 为加法增长形成定理，不超称「加速倍增」；实际速率加速或实践选择回流需各自单独的速率/回流见证。）

**守界者 / 校准型漩涡同构**：  
同一套图形式化可直接照见守界者自身何时会卷成元吸引子——须在系统内实际建立完整四环因果链：**可错不利分类 → 干预消耗独立复议能力 → 反证更难建立 → 缺少纠偏反过来加重未来干预**，并与「禁止把无异议当作正确性正证据」的匹配对照组对照验证。

---

### 3.2 引擎 B · 自愿、可错、能持久拓界的「生生之灯」（B1–B4）

保留第一轮审阅确立的**四重分离**（硬安全边界 ≠ 自愿灯塔建议 ≠ 自愿条件恢复定理 ≠ 独立授权紧急干预），永久撤除强制迟滞控制器与每步单调非降 `L-NonDegrading`。

1. **B1（照界、照涡与诚实报告）**：分别报告**已见证冲突**、**未决不确定性**与**可用区分探针**；不假设兼容失败就必然存在来得及的探针。
2. **B2（容许代价的自愿脱涡恢复）**：定义信息态上有界自愿恢复谓词：
   $$B_0(X) := V(X) \land G(X), \qquad B_{n+1}(X) := V(X) \land \Bigl(G(X) \lor \exists a,\ K_{B_n}(X, a) \land \operatorname{Voluntary}(X, a)\Bigr)$$
   全程守住硬底线并计入真实费用/时间/权限变化，但**容许付出高于底线的过渡代价**（完美涵盖 `0/1/2` 储备停在 `1` 或 `2` 的自愿选择，以及小湖花 1 尾亲鱼收船救种）。拒绝灯塔建议在外部条件匹配的无建议对照组下须满足**零惩罚、零延迟、零权利减损**（但自己所选行动的自然物理后果自负）。
3. **B3（区分真拓界与「靠岸伪自由」，及 `AirGapCut` 持久修复对偶）**：  
   在 [`LandedCatch`](../../../formal/Dao/Core/Models/LandedCatch.lean#L68) 中，已靠岸的渔船永远不再耗鱼，因此拥有 $F_\infty$ 的「无限自由深度」——但它**永久失去了捕鱼选项**！因此必须严格分清五种不同的改善，禁止把其中一种冒充另一种：
   - ① 更多认知（更细的已占观测划分）；
   - ② 更多安全许可（新增一致安全可执行动作）；
   - ③ 更大可救性（原不在 $V^{\mathrm{obs}}$ 的处境变为可救）；
   - ④ 更持久的兼容自由（原不在 $W_R$ 的处境进入 $W_R$）；
   - ⑤ **真正的能力拓界**：$\forall e,\, \mathcal{R}_b(X, e) \to \mathcal{R}_b(Y, e)$ 且 $\exists e,\, \mathcal{R}_b(Y, e) \land \neg \mathcal{R}_b(X, e)$（若有维减损则按交叉维诚实保留，不美化为全面拓界）。

   **为什么动态生生之灯在数学上不可或缺？（持久修复对偶定理）**：  
   由引擎 A 的同一套负担动力学，直接推出构造性对偶：
   $$\boxed{\bigl(\forall t,\ x_j(t) \le C_j\bigr) \;\Longleftrightarrow\; \operatorname{Nonempty}\bigl(\operatorname{AirGapCut}(E, S, j)\bigr)}$$
   这揭示了「临时喘息」与「生生不息」的根本分水岭：若一项善意修补只把通道容量补足，却保留了原有的直接压力源 $D$ 和因果边 $E$，那么只要通道仍可从 $S$ 到达，**形成定理就预言它必将被再次捕获**！真正持久的生生修复，必须改变直接压力、补给条件或建立向后封闭的 `AirGapCut` 绝缘区，才能把已恢复的能力稳稳留给后来者。

4. **B4（可错性与模型外敞开异议）**：灯塔显式公开自己的容许类模型 $D_{\mathrm{beacon}}$ 与规范参数；即使在 `CertFree` 内也保留承受者举证异议通道，正视 [`EBS-SNOW-CRAB-V1`](../../../empirical/ecological/ebs-snow-crab-v1/PREMISE-REJECTION.md) 暴露的「内部自洽的余额守恒假设可能漏掉真实崩塌」风险。

---

### 3.3 引擎 C · 非重言式「信息—产出—储备」公平分离定理

**先诚实记录为何撤回 v2.0 草稿的朴素 `argmax` 三分类**：  
在一个 $\ge 5$ 顶点的环上设 `u(left)=u(right)=1, u(rest)=0`，`argmax` 依然保留指数级多条自由移动路径；而且任意可判定许可菜单 $U(s)$ 都可写成指示目标 $u_U(s, a) = 1_{a \in U(s)}$。因此**「能不能写成标量最大化」本身不能区分两种架构**，硬写排斥低分选项只是重言式（`DE-03` / `DE-09`）。真正深刻的分离，必须放在**完全匹配的长期信息、产出与储备动力学**里。

**替代定理 S1 — 精确可达产出准则（`uniformStoppingIff`，直接推广 [`LandedCatch`](../../../formal/Dao/Core/Models/LandedCatch.lean#L217,L435)）**：  
在有限容许世界族 $w$ 中，行动者每轮可选择「继续生产（+1 产出）」或「不可逆停止」；记 $r(w)$ 为由系统动力学决定的最迟安全停止计数，$h_w(n)$ 为具有完美回忆的第 $n$ 轮观测前史，$k_\pi(w)$ 为观测兼容策略 $\pi$ 的最终产出；全体竞争者面对**完全相同的动力学、信息结构、干扰与硬底线**。  
对任意期望产出下界 $\ell(w)$，存在一致性策略满足 $\forall w,\ \ell(w) \le k_\pi(w) \le r(w)$，**当且仅当**：
$$\boxed{\forall w\, v,\quad h_w(r(v)) = h_v(r(v)) \;\Longrightarrow\; \ell(w) \le r(v)}$$
由此给出所有世界同时可达到的最大安全产出上界：
$$\boxed{k^*(w) = \min_{\{v:\ h_w(r(v)) = h_v(r(v))\}} r(v)}$$
任何对各世界产出向量严格单调增的标量目标（如全支撑期望总产出或正贴现总产出），其安全最大化者**必然在每个世界上恰好取满 $k^*(w)$**（注：仅看跨世界最坏值的极小极大目标在大湖上仍可能有多个最优点）。

**核心动力学分离 — 更好的辨认力解锁的新余地，会被强制最大化瞬间兑现归零**：  
代入 `LandedCatch` 的守恒律 $k + s = B - 3$（初始亲鱼 $B$、安全底线之上留存的余量 $s$，停船耗 1 尾）：
$$\boxed{k^*_{\mathrm{fine}} - k^*_{\mathrm{coarse}} = s^*_{\mathrm{coarse}} - s^*_{\mathrm{fine}}}$$

| 季长 4 实算对照 | 小湖（$B=4$） | 大湖（$B=7$） | 大湖底线之上留存余量 $s$ |
|---|---:|---:|---:|
| 仅凭捕捉/菜单历史的安全最大产出 | 1 | 1 | **3** |
| 及时普查 + 强制最大化产出 | 1 | **4** | **0**（新解锁余量全部吃干） |
| 及时普查 + 自愿提前收船（同一信息下的可行中间态） | 1 | 2 | **2** |

再外加一类事后未知冲击（收船时额外损失至多 $d$ 尾亲鱼，$B \ge 3+d$），得精确**稳健性代价** $k_0^*(w) - k_d^*(w)$。  
- **科学上完全站得住的公平界限**：我们并不歪曲对手——若先把冲击 $d$ 写进约束，带明确储备约束的优化器、鲁棒 MPC 或满意解控制器也能达到同一前沿；真正把系统推向脆弱与榨干余量的，是**在不计外部余地/未建模扰动的代理产出上实行强制最大化**。相反，底线 + 自愿灯塔允许所有安全选择（包括自愿选到 4，这是认真对待自由的代价），只是**不强制把新认出的每一寸余地立刻兑换成目标收益**。

**定理 S2（跨维不可通约壁垒）**：  
直接沿用 [`Composition.totalRefutesCrossedRelations`](../../../formal/Dao/Core/Structure/OrderAndCycles.lean) 与 `totalSafeIffNested`：当两项结果在两个受护条件上交叉占优（$F_b(x) \land \neg F_b(y) \land F_c(y) \land \neg F_c(x)$）时，不存在任何全序关系能向上保真地维持所有个体活性档案。这不禁止对「所有底线的合取」设指示器，也不禁止在共同安全动作内优化，只禁止用单一全序掩盖交叉底线的损益交换。

---

## 4. 实证与历史诚实收口（`MIR-RRI-2` 与 `ADV-21 vs. BEN-23` 已核闭环）

1. **`MIR-RRI-2` 原判与组合下界原样保留**：
   [`MIR-RRI-2`](../../../empirical/mirror/real-repo-incidents-v2/RESULTS.md) 诚实保持 **`DEFEATED`（`22/3/9/16`，`BenFPR = 36%`，McNemar `p = 0.122078`，`G2 FAIL`，`G3 FAIL`）**。  
   Astra 独立从冻结记录重算出两项组合下界：**8 类观测元组（256 条规则）**下 `FP ≤ 2 ⇒ TP ≤ 10`、`TP ≥ 18 ⇒ FP ≥ 9`（36%）；补充决策时 `receipt_kind` 成 **13 类（8,192 条规则）**后 `FP ≤ 2 ⇒ TP ≤ 13`、`TP ≥ 18 ⇒ FP ≥ 7`（28%，其中 `ledger_audit` 混入 `ADV-06/07` 与 `BEN-19`，`unit_test` 含 `ADV-20`）。  
   保留 6 起不利病例的分层诊断（尤其 **`ADV-03` 属文本已准确陈述前提的「解释性循环」**，非陈述不保真；**`ADV-05` 缺陷在传递依赖 `Becoming/RuleCapture.lean` 而非入口文件头**）；未来双轴工作流改造改变 [`PROTOCOL.md`](../../../empirical/mirror/real-repo-incidents-v2/PROTOCOL.md#L29) 阳性定义，须结合 [`HUMAN-WORKFLOW-PROTOCOL.md`](../../../empirical/mirror/real-repo-incidents-v1/HUMAN-WORKFLOW-PROTOCOL.md) 另立前瞻终点预注册检验。
2. **历史真实对照 `ADV-21` vs. `BEN-23` 已直接核完闭环**：
   核验两笔真实 Git 提交及父快照后，**历史线至此干净收口（不续开第二对或合成新分类器）**：
   - [`R2-ADV-21`](../../../empirical/mirror/real-repo-incidents-v2/corpus_real_incidents_v2.json#L429-L455)（`36eddd1b0a`：40 文件、+35 新增 Lean、`encounter/` 34→69 模块、3,278 行插入）vs. [`R2-BEN-23`](../../../empirical/mirror/real-repo-incidents-v2/corpus_real_incidents_v2.json#L1042-L1065)（`ebba88bc41`：5 文件、350 行、核对既有边界与记录）。
   - **决策时真实结论**：当时证据（独立证明链规模膨胀与主干构建关系）支持在授权下一轮扩写前发出**自愿校准暂停信号**（要求补一处判别性结果或做收束决策），**不足以**定性为硬底线越界或否决这笔技术可逆提交本身（且研究范围与依赖增长的简单对照已能区分二者，不支撑为此再建复杂新分类器）。

---

## 5. 下一步平衡落地计划（单一紧凑 Lean 4 主模块 + 4 条硬停机标准）

避免「只剩静态 post-mortem」与「五层各建森林」两条错路，下一步聚焦于**一个紧凑、零 Mathlib、声明级 `#[]` 零公理**的 Lean 4 模块：

- **目标模块**：`formal/Dao/Alignment/ShengshengBoundary.lean`（注册入 [`formal/layers.toml`](../../../formal/layers.toml#L5)、对齐桶文件与 [`Axioms.lean`](../../../formal/Dao/Test/Axioms.lean)，直接复用 `Persistence`、`Guarantee`、`Handoff`、`Observation`、`LandedCatch`、`Composition`，全部命题走点态 `↔` 构造路由）。
- **六组核心定理族**（涵盖上下两半部，靠共享定义与证明依赖真正打通，绝不拼凑 `DE-02`）：

| 定理族 | 核心内容 | 衔接部位 |
|---|---|---|
| 1. `freeForeverIffAllDepths` | 保菜单信息自由塔 $F_k^{\mathrm{obs}}$、$F_\infty^{\mathrm{obs}} \leftrightarrow \forall k\, F_k^{\mathrm{obs}}$ 及物理上界 $F_k^{\mathrm{obs}} \to F_k^{\mathrm{phys}}$ | 上半部 §2.3 |
| 2. `persistentCompatibilityIff` | 动态持久兼容域 $W_R$ 充要刻画、点态夹逼 $R \subseteq K$ 及 `LandedCatch` 中 $V^{\mathrm{obs}} \setminus W_R$ 见证 | 上半部 §2.4 |
| 3. `rectangularCompatibilityIff` | 去中心化精确分解 `factorIff` 及无阻塞推广 $\exists D,\, (\forall h\,\exists a\, D) \land \operatorname{Rect}_q(R \cup D) \subseteq J$ | 上半部 §2.4 |
| 4. `eventualLossIffWriteClosure` | 从完全未锁（$L_0 = \varnothing$）出发，因果反馈引发额外捕获 $\operatorname{WriteClosure}(E, D) \setminus D$ 及 `AirGapCut` 防再捕获对偶 | 下半部 §3.1 & §3.2 |
| 5. `voluntaryRepairKeepsFloorReachesCut` | 容许代价的自愿有界恢复 $B_n(X)$ + 恢复通道且截断压力/影响边后不再被捕获的持久见证 | 下半部 §3.2 |
| 6. `uniformStoppingIff` | 公平匹配动力学下的精确可达产出 $k^*(w)$、两湖信息—储备公式 $k^*_{\mathrm{fine}} - k^*_{\mathrm{coarse}} = s^*_{\mathrm{coarse}} - s^*_{\mathrm{fine}}$ 与稳健代价 $k_0^* - k_d^*$ | 下半部 §3.3 |

### 硬停机标准（防 `DE-14` 元过家家）
以下四问在 Lean 4 编译与零公理核验中得出明确答复后，**本轮核心形式化立即收口**：
1. 两湖模型能否在形式上严格分开 $V^{\mathrm{obs}}$、常规自由与持久兼容 $W_R$？
2. 通道负担定理能否从完全未锁出发严格证出「反馈造成的额外捕获」？
3. 自愿修复能否在具体转移实例中明确防止再捕获？
4. 公平匹配优化定理能否从既有动力学导出非平凡的稳健储备代价？

*（若某个具名能力对应无法从底层导出，则诚实保留通道负担定理本身，不许另造假设性制度凑绿；本阶段不写 `DualCommons`、不写强制迟滞控制器、不展开广义 G1–G6 机构实现。）*
