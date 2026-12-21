# 「格」之不可约性、母结构精确计数与双外部开放前沿

> **研究轨道 3（Deep Comb Probe · 边界与不可约性核查）：** 严格核查因果余归纳梳子范畴 $\mathbf{CoComb}(\mathcal{C}_{\text{causal}})$ 能否吞并四壁之 **`格`**（`称 · 验 · 愿 · 闻`）、精确判定 **`Gr_格 ↷ CoComb`** 究竟可化为 **1** 个、**2** 个还是 **3** 个母结构（拒绝强行凑整），并划清两条外部 **`[open]`** 前沿（`(3+1)` 维时空局域性与真正创维的开放新颖性），最终给出遵循 [`AGENTS.md`](../../../AGENTS.md) 规则 4 减法的仓内架构裁决。
>
> **正典与方法论铁律：** 本文严格遵循 [`ONTOLOGY-100.zh.md`](../../ONTOLOGY-100.zh.md) 定案之零包袱正典：**`域化境合 | 同非凡有 | 动施迭量(零·益·不逾) | 称愿`** + 四壁 **`理 · 验 · 愿 · 闻`**、**`子(母) ↔ 蕴`**、**`和 / 齐同 / 乱`**（`缕`、`群`-作载体、`读`、`不越`、`投` 已从本体正典正式退场；仅在附录精确引用既有 Lean 标识符如 `lu_split_breaks_macro_zi` / `du_isolated_in` 时作历史标签对映）。全篇采用**“地面活水 + 地下岩床”**两层法，每条核心判断均严格标注 **`[proved]`**（注 `0`-ax `Init` 或 `Mathlib Std-3`）、**`[conditional]`**、**`[argued]`**、**`[open]`** 或 **`【立】`**（[`THEWAY.md`](../../../THEWAY.md) 规范立向，零 Lean 锚点）。

---

## 第一节 · 四道钢人化反扑：为什么 $\mathbf{CoComb}(\mathcal{C}_{\text{causal}})$ 吞不掉「格」（`称 · 验 · 愿 · 闻`）？

假定我们手头已经有一座非常强大的因果组合范畴 $\mathbf{CoComb}(\mathcal{C}_{\text{causal}})$：它以完全正定保迹映射（$\mathbf{CPTP}$）、随机马尔可夫核（$\mathbf{Stoch}$）或确定性可逆/耗散过程（$\mathbf{Det}$）为底范畴，支持带插槽（slots / holes）的开放因果梳（comb）串并行复合、局部外科槽位替换（`施` / `do`）以及余归纳无限展开（`CoComb`）。

一个极具诱惑力的统一化企图是：**既然 $\mathbf{CoComb}$ 已经能表达观察、干预、测量与多步反馈，那么「格」的四个壁垒——`称`（严格升格引用）、`验 ⊭`（有限观测永不证成永恒）、`愿`（`独 ⊭`，律不推应当）与 `闻 [U]`（未核传闻隔离）——能否全被消化为 $\mathbf{CoComb}$ 内部的态射或结构？**

下面逐一构造最强钢人论证（Steelman），并用已机检定理将其击穿。

### 1.1 企图（A）：用“内部通用自模拟梳”消解「称」（`StrictQuote` / `理 n`）

* **钢人论证：** 在计算与量子信息论里，存在通用图灵机、可编程量子电路与高阶量子超映射（quantum supermaps / combs）。能否在 $\mathbf{CoComb}(\mathcal{C}_{\text{causal}})$ 内部构造一枚通用自解释梳 $\mathsf{Sim}$，把任意同层梳 $C$ 编码为输入线上的状态 $\ulcorner C \urcorner$，让梳在**同一层级内**完整模拟、判定并引用自身及同层一切过程，从而把外部层级格 `称`（`v < n`）折叠掉？

* **击穿与不可约根因：** **失败。** 同一层级内的无损自模拟/自指必然同时撞上两条硬墙——形式对角墙与物理不可克隆/自测不可能性：
  1. **Lawvere 同层对角不可说墙 `[proved]`（`0`-ax `Init`）：** 在 [`Dao.Core.Openness`](../../../formal/Dao/Core/Kernel/Openness.lean#L55-L88) 中，`gapUnsaid` 与 `claimsGap` 证明：只要变换 $f$ 沿等价关系 `same` 无不动点（`Moves same f`，如布尔否定 `flipMoves`），同层任何族 $\psi : A \to A \to B$ 均无法“说出”自身的对角偏移 `gap f ψ := fun x => f (ψ x x)`。`WenLi/Laws.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean#L706-L728`) 将此直接锚定为 `格` 的第四壁：引用必须严格升格 `StrictQuote v n := v < n`（`strictQuote_irrefl` 禁止 $n < n$，`ge_diagonal_po_ge` 重申同层对角破缺 `破格`，`ge_chu_ge_stratum_lift` 给出唯一合法路径 `ModeHom (.li v) (.li n)` 且 `v ≠ n`）；`WenLi/Sealing.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Sealing.lean#L336-L358`) 更直接证明 `QuotedRef n n` 空居（`wall4_no_self_quotedRef`）。进一步，[`Dao.Core.Openness.Unfolds.neverReturns`](../../../formal/Dao/Core/Kernel/Openness.lean#L151-L154) 证明开放对角展开永不退回更早层级的表达范围，而 [`sealingBlocksDiagonalExtension`](../../../formal/Dao/Core/Kernel/Openness.lean#L359-L399) 证明任何禁止精细区分的同层封闭约束 `SealingConstraint` 必将旧层 `FiberSplit` 原封不动地拖垮扩展层。
  2. **量子不可广播定理 `[proved]`（`Mathlib Std-3`）与 Breuer 自测不可能定理 `[conditional]`：** 在 $\mathbf{CoComb}(\mathbf{CPTP})$ 内部，$\mathsf{Sim}$ 甚至连“把任意未知输入量子态 $\rho$ 读出并同时保留原态继续执行”都做不到。`CommutingBroadcast.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/CommutingBroadcast.lean#L2821`) 的 `quantum_broadcastable_iff_commute` 已证明：两枚密度矩阵 $\rho, \sigma$ 可被 CPTP 通道联合广播，**当且仅当**它们对易（`Commute ρ.mat σ.mat`）。因此通用同层量子梳若要“不破坏地自我读取并模拟任意状态”，必须退化为经典对易基编码（丢失量子相干性）。此外，按 Breuer 自测不可能性定理 `[conditional]`（亦见 `SubalgebraBoundary.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/SubalgebraBoundary.lean#L2345-L2443`) 的有限维代数精确版本 `commutant_drain_blind_to_local` 与 `EvaluativeFirewallBridge.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/EvaluativeFirewallBridge.lean#L349-L389`) 的 `quantum_local_marginal_coupled_value_blind`）：任何严格真包含于宇宙全局系统 $S$ 内部的观测子代数 $\mathcal{A} \subsetneq \mathcal{B}(\mathcal{H}_S)$（或局域边际 $\mathrm{Tr}_E$），必然将全局不同的态（如 `bellPhiPlus` 与 `bellPhiMinus`，或 $\rho_{\text{safe}}$ 与在换位子 $\mathcal{A}'$ 中发生耗散的 $\rho_{\text{drained}}$）映到**完全相同的自身局域读数**。
  3. **结论 `[proved]` + `[argued]`：** 自指模拟**只能**以“高一层/更宽容载体 $n$ 引用并编码严格低一层/已封存系统 $v < n$”的方式成立（即 `QuotedRef v n`、`wall4_quote_sound_lift`）。这正是**`称` 作为跨层外在分级（`v < n`）不可被扁平化为 $\mathbf{CoComb}$ 内部同层态射**的原因。

### 1.2 企图（B）：用“有限量子层析与集中不等式”消解「验 ⊭」

* **钢人论证：** 既然在物理有限维 $\mathbf{CPTP}$ / $\mathbf{Stoch}$ 世界里，我们可以做有限次量子过程层析（quantum process tomography），配合 Chernoff / Hoeffding 或 anytime-valid Ville 超鞅界（`Dao.Analysis.Synthesis`）与 $\varepsilon$-近似商（`IsEpsApproxQuotient`），以 $1 - \delta$ 置信度把系统锁定在半径 $\varepsilon$ 之内——这难道不能在 $\mathbf{CoComb}$ 内把 `验` 升级成 `理`（认证“此后永远满足性质”）吗？

* **击穿与不可约根因：** **失败。** 有限经验采样只能证伪已见违例，永不能替开放未来签发永恒安全或永恒保真证书：
  1. **零公理有限前缀防火墙 `[proved]`（`0`-ax `Init`）：** [`Dao.Core.Boundaries`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L49-L143) 的 `agreeRefutesExactClassifier`、`prefixMonitorRefutesClosedCert` 与核心柱定理 `soundPrefixMonitorPassesBad` 证明：凡因子分解过长度 $T$ 有限前缀 `prefixOf T` 的任何监视器/分类器，在 `prefixOf T` 等价类上必然 `Closed`；只要存在正轨 `tGood` 与在第 $T+1$ 步才破裂的坏轨 `tBad` 共享同一前缀，**一切健全（sound）的有限前缀证伪器都必须在 `tBad` 上返回 `false`（放行/未决）**，且任何仅读 `prefixOf T` 的证书不可能同时既健全又完备。`WenLi/Laws.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean#L471-L479`) 将其直接表达为 `wall1_prefix_split_refutes_eternal_cert`（`QueV (prefixView T)` 蕴分裂直击），并由 `no_yan_to_li`（`L672`）与 `WenLi/Sealing.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Sealing.lean#L363-L365`) `non_sealable_s2` 硬锁住 `验 [S2] ↛ 理 [S1]`。
  2. **量子/随机 $\varepsilon$-商与集中不等式同样过不了此墙 `[proved]`（`Mathlib Std-3`）：** `CrossScaleUnification/EpsilonQuotient.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/EpsilonQuotient.lean#L576-L596`) 明确证明了定量随机版的 **`eps_quotient_never_certifies_eternal`**：即使观测序列由真实实数值的近似商残差轨迹组成（对比全时程 $\le \varepsilon$ 的 `epsGoodTrace` 与前缀 $\le \varepsilon$ 但在 $T+1$ 突跳至 $\varepsilon+1$ 的 `epsLateBreakTrace`），没有任何 $T$-前缀封闭证书能同时对永恒 $\varepsilon$-商有效性与完备性成立；同时 `eps_quotient_t_step_tv_bound` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/EpsilonQuotient.lean#L237`) 显示单步 $\varepsilon$ 误差随步数按 $T\cdot\varepsilon$ 漂移放大。
  3. **非马尔可夫/对抗漂移临界崩溃半径 $\eta^* = e^\mu - 1$ `[proved]`（`Mathlib Std-3`）+ `[argued]`：** 任何层析或序贯鞅检测（包括退火 Ville 界），本身都**必须以外部前提形式假定**“真实过程满足 i.i.d. / 马尔可夫性 / 已知有限维希尔伯特空间 / 漂移包络 $\eta$ 受控”。`EpsilonQuotient.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/EpsilonQuotient.lean#L513-L554`) 的 `concrete_eta_star_phase_witness` 在具体的 $\mu = \ln 2$ 模型上机检证成临界相变半径 $\eta^* = e^\mu - 1 = 1$：低于临界半径（$\eta = 1/2 < 1$）时降压对数似然增长率严格为正，而一旦未知或非马尔可夫漂移达到 $\eta \ge \eta^*$（如 $\eta = 3/2 \ge 1$），KL 检测功率立即跌至 $\le 0$ 而完全失明！因此，层析置信度永远只是**条件在未被检验的模型假定之上**的 `验 [S2]` 护卫（[`条件`]），绝不可伪造为 `理 [S1]` 永恒证书。

### 1.3 企图（C）：用“自由能原理 / 耗散选择 / 量子达尔文主义”消解「愿」（`独 ⊭`）

* **钢人论证：** 生命与认知既然就活在 $\mathbf{CoComb}$ 的耗散动力学里，自由能原理（Free-Energy Principle, FEP）、自维持（autopoiesis / `GfpViable`）与量子达尔文主义（Quantum Darwinism：环境冗余复制对易指针基，形成客观经典信息）难道不已经从物理与动力学内部自然推出了“系统应当维续自身、降低变分自由能、对齐客观稳态”吗？

* **击穿与不可约根因：** **失败。** 这是最深层也最容易混入隐蔽偷渡（is-ought smuggling）的地方，四道机检墙联立将其彻底粉碎：
  1. **泛参数独立性防火墙 `[proved]`（`0`-ax `Init`）：** [`Dao.Core.Boundaries`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L148-L220) 的 `ParamIndep.notEntails`（以及 `ParamIndep.cannotEntail`、`paramIndepRefutesClosedCert`）证明：只要动力学定律 `law : D → V → Prop` 对规范/评估参数 $v : V$ 无关（`ParamIndep law`，即 `WenLi/Laws.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean#L485-L507`) 中遗忘窗口 `forgetValView` 上的 `LueV` 闭包 `wall2_forgetVal_iff_paramIndep`），且存在任意反例参数 $v_0$ 不满足目标 `Target v₀`，则该动力学定律永不可能蕴含 `Target`。在四壁代数中，`no_li_to_yuan`、`no_yan_to_yuan`、`modeEffectHom_blocks_s1_to_s3` 与 `WenLi/Sealing.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Sealing.lean#L368-L370`) `non_sealable_s3` 从类型上阻断从描述/经验进入规范。
  2. **随机与实数定价下的严格非蕴含 `[proved]`（`Mathlib Std-3`）：** `EpsilonQuotient.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/EpsilonQuotient.lean#L617-L622`) 的 `eps_quotient_not_entails_normative` 证明即使打包完整随机 $\varepsilon$-商与 $\eta^*$ 相变定理（`EpsQuotientLaw`），依然对任意规范目标完全无推力。`EvaluativeFirewallBridge.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/EvaluativeFirewallBridge.lean#L87-L256`) 更直接封死了实数贴现与风险偏好两条通道：`real_myopia_not_entails` 证明没有任何纯动力学定律能在正实权重上排除任意视界极度近视的几何贴现 $w(t) = (1/(K+2))^t$（`real_geometric_positive_yet_arbitrarily_myopic`）；`real_stochastic_expected_vs_floor_reversal` 证明即便同时满足严格偏序、交换不变性与随机占优单调性，动力学依旧无法在“最大化期望值”（$5 > 3$）与“守住最坏底线”（$0 < 3$）之间做出裁决。
  3. **即便将价值耦合进量子局域动力学，依然失明 `[proved]`（`Mathlib Std-3`）：** 若钢人辩称“我们的 `CoComb` 已经把价值更新 `update` 和策略 `policy` 内嵌进局域量子反馈了”，`EvaluativeFirewallBridge.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/EvaluativeFirewallBridge.lean#L349-L450`) 的 **`quantum_local_marginal_coupled_value_blind`** 与 **`quantum_local_marginal_cannot_split_bell_action`** 给出致命反击：对任意内嵌价值类型 $V$、更新律 `upd` 与保局域边际演化 `dynStep`，从全局正交（`traceDist = 1`、内积迹 `0`）的 `bellPhiPlus` 与 `bellPhiMinus` 出发，在**一切时刻 $t$** 产生的局域读数、耦合价值轨道与动作轨迹完全重合，绝无可能分裂出保护动作！
  4. **存续中性（`ClosedCapture`）与量子达尔文主义的真实界限 `[proved]`（`0`-ax）+ `[conditional]`：** FEP 与 `GfpViable` 只回答“什么样的结构能继续留存/最小化惊奇”，但留存本身对“值得留存什么”完全盲目。[`Dao.Core.Observation`](../../../formal/Dao/Core/Kernel/Observation.lean#L598-L708) 的 `Locked` / `lockedStays` 与 `Becoming/ClosedCapture.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ClosedCapture.lean#L389`) 的 `lock_outlives_loss` 证明：一个只读取内部份额（`Unread`）的自盲吸锁闭环（病理性 **`齐同`**），哪怕外部真实底座亏损无限累积（`b + t ≤ ...`），其内部锁定态与自洽规则仍可按动力学规律无限存续！同样，量子达尔文主义（依托于如 `quantum_broadcastable_iff_commute` 的对易指针基冗余广播 `[conditional]`）只能解释*哪些对易经典信息被环境放大成公共读数*，绝不能推导“应当珍视多声部之 `和`、承担不可逆代价、为未来保留敞开（[`THEWAY.md`](../../../THEWAY.md) `【立】`）”。因此，`愿` 必须作为与因果动力学正交的独立格轴存在。

### 1.4 企图（D）：用“高噪声物理通道”消解「闻」（`[U]`）

* **钢人论证：** 在 $\mathbf{CoComb}$ 里已经有一整套带噪声通道的表示（退极化通道、二元对称通道、一般 $\varepsilon$-扰动核 `FinKernel`）。外部文本、他人声称、未验示踪或提示词，不就是一条信噪比很低、误差半径 $\varepsilon$ 很大的观测通道吗？为什么需要单独设一个双向隔离的壁 `闻 [U]`？

* **击穿与不可约根因：** **失败。** “经过校准的高噪声物理通道（`验 [S2]`）”与“未经自证自验的外部符号传闻（`闻 [U]`）”之间横亘着结构性鸿沟：
  1. **校准绑定（Calibrated Binding）的有无 `[argued]`：** $\mathbf{CoComb}$ 中的一条物理含噪通道（对应 `验 [S2]`），必携带对靶系统状态空间 $S$ 的物理绑定关系（即存在已建模的观测映射 `obs : S → O` 与误差界 $\varepsilon$ / 漂移界 $\eta$，且允许已证理论 `理` 向经验监控下发参数，如 `ModeHom (.li n) .yan`）。而 **`闻 [U]` 没有物理通道模型**：一段未经核验的外部文本或提示词，既没有保证它来自靶系统的某个特定物理自由度，也没有任何可用的误差界 $\varepsilon$——它可以是伪造的、对抗注入的（prompt injection）、语词偷换的，或是无现实指涉的空话。
  2. **双向隔离而非单向降权 `[proved]`（`0`-ax `Init`）：** 若把 `闻 [U]` 塞进含噪通道，贝叶斯更新或多数投票就会允许“堆叠足够多条低权重传闻”去推翻结构边界或潜入推理核心。为此，`WenLi/Laws.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean#L645-L703`) 将 `闻`（Lean 源码历史标识符 `.du`）建模为与 `理`、`验`、`愿` **严格双向隔离**的孤岛：`du_isolated_out`（出度仅有自身自反）、`du_isolated_in`（入度仅有自身自反）与 `modeEffectHom_du_isolated`（任意可组合态射必须保持“是否属于 `U`”不变）。`WenLi/Sealing.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Sealing.lean#L374-L380`) 的 `non_sealable_u` 双重封死 `U` 进入核心（既不满足 `IsCleanS1Term`，且 `Term.instLevelsAndEffs` 直接返回 `none`）。而 `WenLi/ScaleUnit.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L1389`) 的 `linRollbackPreservesViabilityAndForkHygiene`（M2 假言卫生律）进一步证明：即便在反事实沙箱 `临` 中短暂接触过 `闻 [U]` 或 `愿 [S3]`，回滚后污点单调保留，绝不许洗白成 `理 [S1]`。

---

## 第二节 · 母结构精确计数检验：1 个、2 个，还是 3 个？

本节拒绝任何“为了工整而强凑数字”的教条，直接把 **`Gr_格 ↷ CoComb`** 放在“1 vs 2 vs 3”三套假说上做结构压力测试。

### 2.1 检验假设一：能否统一成 **1** 个高阶结构（如 Graded Monoidal 2-Category 或 Indexed Effectus）？

* **判定：`[argued]` 绝对否定（基于第一节 `[proved]` 四大不可约壁）。**
* **理由：** 范畴论在形式记法上总能把一个三元组 $(\mathcal{G}, \mathcal{C}, \alpha)$ 打包写成“一个叫 $\mathcal{C}_{\mathcal{G}}$ 的分级 2-范畴或指标效应范畴（Indexed Effectus）”。但这只是**语法装箱（syntactic bundling），不是数学统一**：
  1. 一个真正统一的**单一**母结构，应当由同一组生成公理同时衍生全部子性质。但 `CoComb` 的对称幺半/因果插槽复合，与 `格` 的四重异质边界——（i）元级阶梯 `v < n` 阻断 Lawvere 自指（`称`）、（ii）有限前缀对无穷未来的归纳禁止（`验 ⊭`）、（iii）动力学对规范参数的绝对独立性（`独 ⊭`）、（iv）未校准符号传闻的双向隔离（`闻`）——之间**没有任何共同生成律**；
  2. 相反，**`格` 的数学本质正是“站在因果梳演进机制之外的禁止性边界律”**：把 `称` 的 `v < n` 压成 `CoComb` 内部自同态立即触发 `gapUnsaid` 与 `wall4_no_self_quotedRef`；把 `愿` 拉进因果参数依赖立即触发 `ParamIndep.notEntails` 的虚空坍缩。因此，“Count = 1” 是典型的伪统一。

### 2.2 检验假设二 vs 假设三：**2** 个正交结构（`格 × CoComb`）还是 **3** 个（`格 × 因果梳 × 态-效对偶/余归纳标尺`）？

这才是真正精细、且随我们**停在哪个数学层次**而显现出精确分岔的关键问题。把 $\mathbf{CoComb}(\mathcal{C}_{\text{causal}})$ 剖开来看，它内部其实包含两股性质截然不同的数学结构：

1. **过程与配线结构（Causal Comb Wiring：`境 × 动/施`）：**
   承载态空间（`域`）、非交换串行复合（`化/而`）、观测丢弃/投影窗（`境`）、张量积与水平粘合（`合`）以及写隔离的外科槽位干预（`施` / `do`）。这是一个**对称幺半因果过程范畴（配槽位/透镜操作子）**的代数。
2. **态–效对偶、纤维谓词逻辑与余归纳标度（State–Effect / Hyperdoctrine + Coinduction + OrderedScale：`∫_境 衡 × 迭_{μ/ν, 量}`）：**
   包含两点核心内容：（a）由态与谓词/效应构成的**纤维超教义/伴随夹钳**（`同·非·凡·有`，$\Sigma_v \dashv v^* \dashv \Pi_v$，`定/略/缺/⊥`）及量化层上的线性对偶（`BaseNormSpace`、Schrödinger–Heisenberg 伴随）；（b）双极不动点 `Lfp / Gfp`（`迭`）与非负有序可加标尺 `(零, 益, 不逾)`（`量`）。

现在关键检验来了：**第 2 股究竟能不能被第 1 股（`CoComb`）自动生成？** 我们必须分两层诚实作答：

* **情况 α · 若只看 `Dao.Analysis` 级的概率/量子 Effectus（$[0,1]$ 标量 $\mathbf{CPTP}$ / $\mathbf{Stoch}$）：** `[argued]` + `[conditional]`
  在基于 $[0,1]$ 效应代数（Effectus）的 $\mathbf{CPTP}$ 或 $\mathbf{Stoch}$ 中，态空间是 $I \to X$ 的态射，线性效应（effects）恰好就是 $X \to I$（配合终端丢弃与次归一化分解）的态射，Schrödinger–Heisenberg 对偶直接由范畴复合与迹对偶给出（如 [`Dao.Analysis.Operational`](../../../formal/Dao/Analysis/Geometry/BaseNorm.lean) 的 `BaseNormSpace` 与 `KrausChannel.trace_adjoint_eq`）。在这个窄得多的线性/概率层面上，**“态–效线性对偶”被部分吸收进了 $\mathbf{CoComb}$ 自身**。但即便在这里，`OrderedScale` 的一般性加性耗散平衡与 `Lfp/Gfp` 存活核仍需要额外的序–余代数接口（`WillemsDissipative` / `ViabilityKernel`）。

* **情况 β · 在本仓库完整的 `0`-ax `14+2` 本体层（`Dao.Core`）上：** `[proved]` 不可合并！
  在零公理构造核心 `Dao.Core` 里，过程只是任意无类型的关系 `Process S A`（`S → A → S → Prop`），根本**不存在** $[0,1]$ 实数标量、没有矩阵迹、没有古典排中律、也没有子归一化求和为 $1$ 的 Effectus 结构！在此处：
  1. **`衡`（`Σ_v ⊣ v* ⊣ Π_v`）不可由 `Process` / `Comb` 态射 $X \to I$ 导出 `[proved]`：** 全称纤维量词 $\Pi_v$（`∀ e, v.proj e = b → A e`）、构造性分裂 WITNESS `QueV`（`Σ_v A b ∧ Σ_v (¬ A) b`）与构造性否定 `非`（`¬`）生活在 `境` 之上的谓词纤维超教义 $\int_{\text{境}} \text{衡}$ 中；`WenLi/GroupFactorization.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GroupFactorization.lean#L678`) 证实被动演化关系 `动` 甚至连外科干预 `施` 都决定不了（`passiveDynamics_not_determine_intervention`）。
  2. **`量`（`OrderedScale`）与 `迭`（`Lfp/Gfp`）不可由纯粹的“过程复合 + 偏序”导出 `[proved]`：** `WenLi/GroupFactorization.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GroupFactorization.lean#L654`) `scaleAdd_not_determined_by_order_witness` 构造出零公理有限见证：完全相同的序关系下，不同的加法结构导致耗散判定完全反转！而 `WenLi/ScaleUnit.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L351`) 的 Zeno $2^{-(t+1)}$ 二进有理数反例证明，没有显式 `OrderedScale` 离散单位或一致下界约束，单靠正步耗加偏序根本推不出有限步耗竭！此外，无限轨迹上的 `Gfp`（`Dao.Core.Persistence.Gfp`）是非直谓二阶不动点，超越有限长度梳的代数复合。

### 2.3 诚实计数总裁定：`3` 个不可约母结构属（在纯线性 Effectus 窄切片下可视为 `2+`）

综合上述两层检验，我们拒绝把结构硬塞进 `1` 或强行说成无条件的 `2`，给出精确、可核验的计数判定（恰与 [`ONTOLOGY-100.zh.md`](../../ONTOLOGY-100.zh.md#L30) 第 1.1 节的松弛纤维化表达式 $\mathbf{Gr}_{\text{格}}\!\big((\int_{\text{境}}\text{衡}) \bowtie_{\mathrm{lax}} \text{迭}\big)$ 严丝合缝）：

| 母结构属（Genus） | 精确数学本质 | 在 `14+2` 中的对应 | 不可约性与特殊窄化行为 |
| :--- | :--- | :--- | :--- |
| **母结构 I · 因果过程与梳子基（`CoComb` 骨架）** | 对称幺半因果过程范畴配观测窗口丢弃与写隔离槽位干预 | **`域 · 化 · 境 · 合` + `动 · 施`** | `[proved]` `境`、`动`、`施` 相互独立（`same_carrier_distinct_views_witness`、`passiveDynamics_not_determine_intervention`） |
| **母结构 II · 纤维态–效对偶与余归纳标尺** | 纤维超教义（$\Sigma_v \dashv v^* \dashv \Pi_v$）+ 非直谓 `Lfp/Gfp` + `OrderedScale` 耗散律（通过象方程 `⋈_lax` 耦合 I） | **`同 · 非 · 凡 · 有` + `迭 · 量(零·益·不逾)`** | `[proved]` 0-ax 下不可归约为过程态射 $X \to I$（`scaleAdd_not_determined_by_order_witness`、Zeno 边界）；**唯在 $[0,1]$ `CPTP`/`Stoch` Effectus 切片下，线性态–效对偶部分融并入 I** `[argued]` |
| **母结构 III · 分级四壁边界（`Gr_格`）** | 外部正交分级薄范畴 `{理 n} ⊔ {验, 愿, 闻}` 配严格升格 `v < n` 与双防火墙 | **`称 · 愿` + `理 · 验 · 愿 · 闻`** | `[proved]` 四大钢铁反扑全数击穿（`gapUnsaid`、`soundPrefixMonitorPassesBad`、`ParamIndep.notEntails`、`du_isolated_in`），永不内化进 I 或 II |

**一句话结论 `[argued]` + `[proved]`：** 完整本体上的真实不可约母结构数不是 `1`，也并非无条件的 `2`，而是 **`3`**（因果配线 `Comb` $\times$ 纤维判断与余归纳标度 $\times$ 外部边界分级 `格`）；只有在预先限制到 `[0,1]` 线性概率/量子 Effectus 且把耗散标尺隐去时，I 与 II 的线性对偶部分才缩并为 `2` 轴（`格 × CoComb_eff`）。

---

## 第三节 · 两条外部 `[open]` 前沿：时空局域性与真正创维的开放新颖性

即使把上述 **3** 个母结构全部合拢，这套数学机器依然诚实地停在两道**外部自然世界**的硬边界之外。把这两道边界混淆成“再多堆几条定理就能推出来的东西”，是哲学与物理上的双重作弊。

### 3.1 前沿一：`SubalgebraBoundary`（有限维 Type I 子代数）到 `(3+1)`D 时空局域性的鸿沟

1. **我们已经在 Lean 里 `[proved]` 了什么（`Mathlib Std-3`）：**
   `SubalgebraBoundary.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/SubalgebraBoundary.lean`) 非常扎实但严格限定在**有限维 Type I von Neumann 子代数**：
   - 给定事先分解好的扇区直和指标 `SectorIdx I J := (α : Λ) × (I α × J α)`，构造局域可观测子代数 `localSubalgebra`（$\mathcal{A} \cong \bigoplus_\alpha (M_{I_\alpha}(\mathbb{C}) \otimes I_{J_\alpha})$），并机检证成其精确换位子 `typeI_commutant_eq`（$\mathcal{A}' \cong \bigoplus_\alpha (I_{I_\alpha} \otimes M_{J_\alpha}(\mathbb{C}))$）、双换位子定理 `typeI_double_commutant`（$\mathcal{A}'' = \mathcal{A}$）与经典边缘模中心 `typeI_center_eq_span_centralProj` / `center_finrank_eq`（$Z(\mathcal{A}) = \mathcal{A} \cap \mathcal{A}' \cong (\Lambda \to \mathbb{C})$）；
   - 构造保迹 CPTP 条件期望 `condExpChannel`（$E_{\mathcal{A}}$）与 `commutantCondExpChannel`（$E_{\mathcal{A}'}$），证明两者复合严格落到经典中心 `condExp_commutantCondExp_eq_center` 并导出经典边缘概率律 `edgeLaw : FinDist Λ`；
   - 沿着内生公共边界 `Ext := Λ` 将局域组件 `inducedLocalComponent` ($C_{\mathcal{A}}$) 与环境换位子组件 `inducedCommutantComponent` ($C_{\mathcal{A}'}$) 水平粘合为 `composedSubalgebraComponent`，证明在扇区重数 $m_{\alpha_0} \ge 2$ 时换位子耗散对局域完全失明（`commutant_drain_blind_to_local`、`l3_commutant_drain_viability_split`），而扩窗 $\mathcal{A} \le \mathcal{A}_2$ 收缩换位子并治愈失明（`widening_subalgebra_heals_blindness`、`l3_commutant_widening_heals`）。
   - 另在 `CausalOrderAndProperTime.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalOrderAndProperTime.lean`)（`0`-ax）中，从离散因果偏序 `CausalPoset` 证出了类空不可影响律 `spacelike_no_causal_path` / `spacelike_cannot_influence` 与洛伦兹逆三角不等式 `properTime_reverse_triangle`。

2. **这里精确触碰到了哪堵 `(3+1)`D 墙，又为什么真正停在 `[open]`？**
   - **子代数框架本身是“维度盲”的 `[proved]`/`[argued]`：** `SubalgebraBoundary.lean` 把有限指标 $(\Lambda, I, J)$ 作为**输入前提**，而 `CausalOrderAndProperTime.lean` 对任何维数的离散因果集（1D/2D/3D/100D）均无矛盾成立。它们完全不内禀包含“时空为什么恰好是 $(3+1)$ 维”。
   - **从离散/有限维到连续相对论局域性的物理跨越 `[open]`：** 真实相对论量子场论（AQFT）的局域代数网络 $\{\mathcal{A}(\mathcal{O})\}$ 依赖无限维 Type III$_1$ 因子、庞加莱/洛伦兹协变性与微因果对易律 $[\mathcal{A}(\mathcal{O}_1), \mathcal{A}(\mathcal{O}_2)] = 0$（类空分离区域）；目前我们只形式化了有限维 Type I 块分解与离散因果偏序，尚未桥接无限维连续场论网。
   - **真正的终极物理 `[open]` 之谜（见 [`FULL-PICTURE.zh.md`](../operator-fiber-full-picture/FULL-PICTURE.zh.md#L125-L152) 第三幕）：** 按“加密混沌反例” `[argued]`，在全希尔伯特空间中泛泛取一个 Haar 随机非局域哈密顿量，几乎不存在任何低纠缠张量积分解或稳定宏子 `子`。我们的工作只能**条件性地**刻画 `(3+1)`D 物理可存续窄窗 `[conditional]`（需要时间维 $t=1$ 的双曲适定性、$d \le 3$ 的原子稳定性、以及奇数维 $d \ge 3$ 的非平面复杂布线与弱曲率强惠更斯无拖尾远传）。但**高维量子希尔伯特空间究竟凭什么第一性原理机制，自然选中了极低初始熵（Past Hypothesis）并劈出了近似 `(3+1)`D 的局域子代数张量商？** 这既不在 `CoComb` 里，也不在 `SubalgebraBoundary` 里——它是纯粹、硬核、未决的物理学 **`[open]`** 前沿。

### 3.2 前沿二：固定签名 $\mathbf{CoComb}$ 之外的“真正创维与开放新颖性”（Open-Ended Novelty）

1. **为什么固定签名梳（Fixed-Signature `CoComb`）只能做“已有线路的重排或子代数扩窗”，而造不出真正的新维度？**
   - 在任意固定范畴 $\mathcal{C}_{\text{causal}}$ 中，梳与态射的对象签名（希尔伯特空间维度 $N$、Type I 指标 $(\Lambda, I, J)$、状态载体 `State`、通道类型 `Act`）必须在组合之前预先声明完毕。
   - 即便看起来在“动态生长”的 `widening_subalgebra_heals_blindness` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/SubalgebraBoundary.lean#L2645`)（`A ≤ A₂`），也仍发生在**预先给死的同一个环境矩阵空间** `Matrix (SectorIdx I J) (SectorIdx I J) ℂ` 之内——它只是把原本就在 `J α` 里却没被读出的自由度揭开；同样，`ScaleUnit.CoupledZiWeb` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L645`) 的涌现大 `子` 与 [`Dao.Core.Openness.unfolding`](../../../formal/Dao/Core/Kernel/Openness.lean#L163) 的布尔展开，也都在预定的基底类型上运作。
   - 然而，[`Dao.Core.Openness.sealingBlocksDiagonalExtension`](../../../formal/Dao/Core/Kernel/Openness.lean#L359-L399)（`0`-ax）从反面精确锁定了极限：若阶段跃迁 `RefiningExtension O₁ O₂` 受到不许扩增观测能力的 `SealingConstraint` 封锁，就永远打不破既有 `FiberSplit`；而要想逃脱当前家族的盲区（如 `diagBoolStage`），**阶段自身的类型签名就必须向外扩张**（`O.Obs ↦ O.Obs × Bool`，`O.Ctx ↦ Option O.Ctx`）。

2. **什么留在了外部 `[open]` 前沿？**
   - 真实世界里的**开放新颖性（Open-Ended Evolution / Novelty）**——如生命共生内化出全新的细胞器区室与代谢通道、语言与科学创生出原初态空间里根本没有正交坐标轴的新概念维度、或连续物理中对称性破缺产生全新的经典序参量扇区 $\Lambda_{\text{new}}$——对应的是**态空间维数、接口签名与类型宇宙本身的增量生成**（范畴级跃迁 $\mathcal{C}_t \to \mathcal{C}_{t+1}$）。
   - 如果为了在单一 $\mathbf{CoComb}$ 里“装下”这种创生，强行预设一个无穷大的万能容器空间 $U_\infty$ 把所有未来可能用到的维度事先藏进空白寄存器，那就只是把真正的“生新”降格成了“从既有垃圾堆里翻找未读比特”的哲学魔术 `[argued]`。**如何在不预设无穷静态万能空间的前提下，形式化“新态空间维度与新耦合接口本身之动力学生成”同时守住跨层组合闭蕴律（`P3`），是超越固定签名梳的第二个硬核 `[open]` 前沿。**

---

## 第四节 · 对本仓库的规则 4 减法架构裁决（`Gr_格 ↷ CoComb` vs `14+2`）

对照 [`AGENTS.md`](../../../AGENTS.md) 规则 4（“顺道做减法，优先用更深的母定理把旧结果收为特例，不在旁边并列”）与活 `v1.0` 主干 [`formal/Dao/`](../../../formal/Dao/Core.lean) 的双顶结构，对本次深潜探针的最终仓内落位做出如下明确裁决 **`[argued]`**：

1. **绝不另立 `CoComb` 平行高塔，也绝不给 `L0`（`Dao.Core`）增肥：**
   - **禁止重写 `Dao.Core`：** 活 `v1.0` 的 `Dao.Core` 是严格的 `0`-ax `Init`-only 构造核心（`14+2` 种子，无 `Mathlib`、无经典排中律、无复矩阵）。把需要有限张量积、实数迹或效应代数的 $\mathbf{CoComb}$ 框架硬塞进 `L0`，不仅会立即炸毁 `collectAxioms == #[]` 的零公理纯度，而且是一种退步——因为 `Dao.Core` 的关系过程 `Process`（[`Dao.Core.Unfolding`](../../../formal/Dao/Core/Kernel/Unfolding.lean#L24)）、写隔离干预 `ModularWriteIsolated` / `AirGapCut`（[`Dao.Core.Observation`](../../../formal/Dao/Core/Kernel/Observation.lean#L751)）、`Gfp`/`Lfp`（[`Dao.Core.Persistence`](../../../formal/Dao/Core/Kernel/Fixpoint.lean)）与复合传输 `VSimulation`（[`Dao.Core.Composition`](../../../formal/Dao/Core/Structure/OrderAndCycles.lean)）**本来就构成比线性 `CPTP` 梳更普遍的无公理因果母骨架**。
   - **不建并列目录：** 不在 `formal/` 或 `Dao/` 下新增独立的 `CoComb` 根包。

2. **`Gr_格 ↷ CoComb` 在仓库双层屋顶中的精确归位（只落图，不建重塔）：**

| 仓库层级 | 既有主干锚点 | `Gr_格 ↷ CoComb` 的精准映射与减法落位 | 公理等级 |
| :--- | :--- | :--- | :---: |
| **底层种子 `L0`** | [`Dao.Core`](../../../formal/Dao/Core.lean)（`14+2` 核心：`Boundaries`, `Openness`, `Observation`, `Persistence`, `Composition`, `Unfolding`, `SituationOperator` 等 + 待并入之 `WenLi`/`ScaleUnit`/`GroupFactorization`） | **`Gr_格`**（`Boundaries` + `Openness` + `ModeBase/StrictQuote`）作为**外在不可约分级核**常驻 `L0`；`境 × 动/施` 与 `衡 × 迭/量` 给出“未加线性与概率限制前”的**纯关系版 `Comb + 超教义 + 标尺`** | **`0`-ax `Init`** |
| **分析深顶 `Rank 1`** | [`Dao.Analysis`](../../../formal/Dao/Analysis.lean)（[`Operational.lean`](../../../formal/Dao/Analysis/Geometry/BaseNorm.lean), [`Probability.lean`](../../../formal/Dao/Analysis/Probability/Divergences.lean), `Dynamics.lean`, [`Synthesis.lean`](../../../formal/Dao/Analysis/Decision/SequentialDetection.lean), [`QuantitativeLift.lean`](../../../formal/Dao/Analysis/Quotients/QuantitativeLift.lean)）与 `QuantumOperatorLayer` | **$\mathbf{CoComb}(\mathcal{C}_{\text{causal}})$（`Stoch` 与有限维 `CPTP` 实例）精确落在这里——作为 `14+2` 沿 Lift 1 $\hookrightarrow$ Lift 2 在线性基范空间 `BaseNormSpace`、Willems 耗散闭环 `CyclicNetwork` 与 Type I 子代数组件 `OpenComponent.compose` 上的具体实现顶棚** | **`Mathlib Std-3`** |
| **规范立向 `【立】`** | [`THEWAY.md`](../../../THEWAY.md) | 永久承载 `愿` 端口之自由承担（`生生`），受 CI 硬锁**零 `.lean` / 零 `Dao.` 引用**（守死 `独 ⊭`） | **零 Lean 锚点** |

3. **一句可执行的总准则：** **让 `Dao.Core` 守住 `0`-ax `14+2`（内含 `格` 之不可约四壁），让 `Dao.Analysis` 与 `QuantumOperatorLayer` 承接 `CoComb(Stoch/CPTP)` 的具体计算与不变量（未来若需形式化高阶梳组合引理，直接折入 `Dao.Analysis.Operational` 与 `SubalgebraBoundary` 的 `OpenComponent` 接口，绝不另起新塔）。**

---

## 附录 · 地下岩床：全量机检锚点与行号核验总账 `[B1]–[B4]`

> 说明：以下所有文件、声明名与行号均在撰写前直接由源码读取/检索核实；凡本工作树 `WenLi/*` 中保留的早期标识符（如 `lu_*`、`.du`），依 [`ONTOLOGY-100.zh.md`](../../ONTOLOGY-100.zh.md) 正典约定仅作源码符号引用，其本体概念分别已正名为 **`蕴`** 与 **`闻`**。

### `[B1]` 「格」四壁不可约性之机检锚点（第一节）
- **墙 1 · `称`（Lawvere 对角、不可克隆与自测盲区）：**
  - [`Dao.Core.Openness`](../../../formal/Dao/Core/Kernel/Openness.lean)（`0`-ax `Init`）：`Says` (`L41`)、`gap` (`L45`)、`Moves` (`L49`)、`gapUnsaid` (`L55`)、`claimsGap` (`L86`)、`Unfolds.gapNew` (`L138`)、`Unfolds.neverReturns` (`L151`)、`sealingBlocksDiagonalExtension` (`L359`)；
  - `WenLi/Laws.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean`)（`0`-ax `Init`）：`StrictQuote` (`L706`)、`strictQuote_irrefl` (`L709`)、`ge_diagonal_po_ge` (`L718`)、`ge_chu_ge_stratum_lift` (`L725`)；
  - `WenLi/Sealing.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Sealing.lean`)（`0`-ax `Init`）：`QuotedRef` (`L336`)、`wall4_quote_sound_lift` (`L349`)、`wall4_no_self_quotedRef` (`L357`)；
  - `QuantumOperatorLayer/CommutingBroadcast.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/CommutingBroadcast.lean`)（`Mathlib Std-3`）：`quantum_broadcastable_iff_commute` (`L2821`)。
- **墙 2 · `验 ⊭`（有限前缀壁、$\varepsilon$-商永不证恒与 $\eta^*$ 相变）：**
  - [`Dao.Core.Boundaries`](../../../formal/Dao/Core/Kernel/Boundaries.lean)（`0`-ax `Init`）：`agreeRefutesExactClassifier` (`L49`)、`prefixFactoredClosed` (`L59`)、`soundPrefixMonitorPassesBad` (`L69`)、`prefixMonitorRefutesClosedCert` (`L79`)、`extractorBlindspotWall` (`L121`)、`runPrefixMonitorPassesBad` (`L137`)；
  - `WenLi/Laws.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean`)（`0`-ax `Init`）：`wall1_prefix_split_refutes_eternal_cert` (`L471`)、`no_yan_to_li` (`L672`)；`WenLi/Sealing.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Sealing.lean`) `non_sealable_s2` (`L363`)；
  - `CrossScaleUnification/EpsilonQuotient.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/EpsilonQuotient.lean`)（`Mathlib Std-3`）：`IsEpsApproxQuotient` (`L57`)、`eps_zero_recovers_exact_quotient` (`L101`)、`eps_quotient_t_step_tv_bound` (`L237`)、`eps_quotient_ville_reserve_bridge` (`L279`)、`concrete_eta_star_phase_witness` (`L513`)、`eps_quotient_never_certifies_eternal` (`L576`)。
- **墙 3 · `愿` / `独 ⊭`（Is-Ought 防火墙、实数近视/风险反转、Bell 局域失明与 `ClosedCapture`）：**
  - [`Dao.Core.Boundaries`](../../../formal/Dao/Core/Kernel/Boundaries.lean)（`0`-ax `Init`）：`ParamIndep` (`L148`)、`paramIndepIffClosed` (`L152`)、`ParamIndep.notEntails` (`L174`)、`ParamIndep.cannotEntail` (`L197`)、`paramIndepRefutesClosedCert` (`L212`)；
  - `WenLi/Laws.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean`)（`0`-ax `Init`）：`wall2_forgetVal_iff_paramIndep` (`L485`)、`wall2_forgetVal_split_refutes_normative_entailment` (`L500`)、`no_li_to_yuan` (`L673`)、`no_yan_to_yuan` (`L674`)、`modeEffectHom_blocks_s1_to_s3` (`L694`)；`WenLi/Sealing.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Sealing.lean`) `non_sealable_s3` (`L368`)；
  - `CrossScaleUnification/EpsilonQuotient.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/EpsilonQuotient.lean`)（`Mathlib Std-3`）：`eps_quotient_not_entails_normative` (`L617`)；
  - `QuantumOperatorLayer/EvaluativeFirewallBridge.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/EvaluativeFirewallBridge.lean`)（`Mathlib Std-3`）：`real_geometric_positive_yet_arbitrarily_myopic` (`L87`)、`real_myopia_not_entails` (`L131`)、`nat_vs_real_weight_myopia_separation` (`L158`)、`real_stochastic_expected_vs_floor_reversal` (`L211`)、`classical_zero_tv_coupled_value_blind` (`L284`)、`quantum_local_marginal_coupled_value_blind` (`L349`)、`quantum_local_marginal_cannot_split_bell_action` (`L420`)；
  - [`Dao.Core.Observation`](../../../formal/Dao/Core/Kernel/Observation.lean)（`0`-ax `Init`）：`Unread` (`L598`)、`Locked` (`L650`)、`lockedStays` (`L670`)；`Becoming/ClosedCapture.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ClosedCapture.lean`)（`0`-ax `Init`）：`lock_outlives_loss` (`L389`)。
- **墙 4 · `闻`（`[U]` 未核传闻双向隔离与假言卫生律）：**
  - `WenLi/Laws.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean`)（`0`-ax `Init`）：`ModeBase` (`L569`, 含历史标识符 `.du`)、`ModeHom` (`L645`)、`du_isolated_out` (`L677`)、`du_isolated_in` (`L680`)、`modeEffectHom_du_isolated` (`L701`)；
  - `WenLi/Sealing.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Sealing.lean`)（`0`-ax `Init`）：`non_sealable_u` (`L374`)、`non_sealable_five_barriers` (`L410`)；
  - `WenLi/ScaleUnit.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean`)（`0`-ax `Init`）：`linRollbackPreservesViabilityAndForkHygiene` (`L1389`)、`macro_zi_bounded_rehearsal_section` (`L1700`)。

### `[B2]` 母结构精确计数不可约见证（第二节）
- `WenLi/GroupFactorization.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GroupFactorization.lean`)（`0`-ax `Init`）：`scaleAdd_not_determined_by_order_witness` (`L654`)、`passiveDynamics_not_determine_intervention` (`L678`)、`valueFiber_split_witness` (`L706`)；
- `WenLi/ScaleUnit.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean`)（`0`-ax `Init`）：`Zi` (`L99`)、`ziDiscreteUnfedExhausts` (`L210`)、`zenoDyadicDrawInfiniteRunWitness` (`L351`)、`zi_coherence_iff_lu_no_split` (`L392`)、`lu_split_breaks_macro_zi` (`L417`, 历史标识符 `lu_*` 实指 `蕴`)、`zi_compose_emerges_macro_zi` (`L780`)；
- [`Dao.Core.Persistence`](../../../formal/Dao/Core/Kernel/Fixpoint.lean)（`0`-ax `Init`）：`Gfp` (`L43`)、`Lfp` (`L98`)；
- [`Dao.Analysis.Operational`](../../../formal/Dao/Analysis/Geometry/BaseNorm.lean)（`Mathlib Std-3`）：`realOrderedScale` (`L60`)、`BaseNormSpace` (`L99`)、`BaseNormSpace.baseSeminorm` (`L114`)、`State` (`L241`)。

### `[B3]` 双外部 `[open]` 前沿锚点（第三节）
- `QuantumOperatorLayer/SubalgebraBoundary.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/SubalgebraBoundary.lean`)（`Mathlib Std-3`）：`SectorIdx` (`L45`)、`localSubalgebra` (`L57`)、`commutantSubalgebra` (`L237`)、`typeI_commutant_eq` (`L665`)、`typeI_double_commutant` (`L815`)、`typeI_center_eq_span_centralProj` (`L916`)、`center_finrank_eq` (`L996`)、`condExpChannel` (`L1064`)、`commutantCondExpChannel` (`L1398`)、`edgeLaw` (`L1652`)、`condExp_commutantCondExp_eq_center` (`L1721`)、`inducedLocalComponent` (`L1835`)、`inducedCommutantComponent` (`L1852`)、`composedSubalgebraComponent` (`L1869`)、`commutantChannel_preserves_local` (`L1884`)、`commutant_drain_blind_to_local` (`L2345`)、`widening_subalgebra_heals_blindness` (`L2645`)、`l3_commutant_drain_viability_split` (`L2959`)、`l3_commutant_widening_heals` (`L2991`)；
- `DiscreteCausalSpacetime/CausalOrderAndProperTime.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/discrete-causal-spacetime/DiscreteCausalSpacetime/CausalOrderAndProperTime.lean`)（`0`-ax `Init`）：`properTime_reverse_triangle` (`L405`)、`spacelike_no_causal_path` (`L1048`)、`spacelike_cannot_influence` (`L1089`)；
- [`Dao.Core.Openness`](../../../formal/Dao/Core/Kernel/Openness.lean)（`0`-ax `Init`）：`OntologyStage` (`L269`)、`RefiningExtension` (`L277`)、`SealingConstraint` (`L302`)、`diagBoolStage` (`L308`)、`diagBoolRefining` (`L319`)、`sealingBlocksDiagonalExtension` (`L359`)；
- [`Dao.Core.Unfolding`](../../../formal/Dao/Core/Kernel/Unfolding.lean)（`0`-ax `Init`）：`Process` (`L24`)、`Novel` (`L436`)；
- [`FULL-PICTURE.zh.md`](../operator-fiber-full-picture/FULL-PICTURE.zh.md#L125-L152) 第三幕：加密混沌反例与 `(3+1)`D 条件性三支柱。

### `[B4]` 仓内减法落位参考（第四节）
- [`Dao.Core.lean`](../../../formal/Dao/Core.lean)、[`Dao.Analysis.lean`](../../../formal/Dao/Analysis.lean)、[`Dao.Analysis.QuantitativeLift`](../../../formal/Dao/Analysis/Quotients/QuantitativeLift.lean)、[`ONTOLOGY-100.zh.md`](../../ONTOLOGY-100.zh.md)、[`THEWAY.md`](../../../THEWAY.md)、[`AGENTS.md`](../../../AGENTS.md)。
