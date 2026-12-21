# 问题一：1D 串行「文」驱动高维「境」的最小数学结构与现有核对照

> **日期：** 2026-12-17  
> **定位：** 对 [`README.zh.md`](./README.zh.md) 第五节「问题一」的专题回答——给出捕捉「1D 串行算子流作用高维境空间」的最小数学结构，比较竞争形式化方案，构造反例证明各核心组件为何不可删减，并逐项对照 [`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md) 与 `formal/Dao/Core/` 现有形式化内核的重合与真实缺口。  
> **认知标签约定：**
> - `[已证/仓库现有]`：已在本次核查的 `formal/Dao/Core/*.lean`、`ONE-WEN.zh.md` 或台账文件中直接核实存在的定义、定理与实测记录；
> - `[构造/推演]`：基于仓库公理/定理体系提出的数学建模、结构比较与理论推演；
> - `[实证锚点]`：仓库内记录的可核查工程/实验台账数据；
> - `[反例/未定]`：本文构造的可手算反例，或尚待形式化/检验的开放边界。
>
> **红线自检（[`DE-23`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L130)、[`DE-27`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L141)、[`DE-28`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L142)、[`DE-30`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L144)）：**  
> 1. 本文**不主张**古汉语或文言形态具有超越其他自然语言的逻辑或信息论特权（`DE-23`）。任何语言的理解过程都驱动语境状态演化；文言文仅因剥除了形态屈折与显式西方括号，使「串行算子流驱动境变化」的底层动力学更易被直接观察。《文》的可靠性只能来自形式核验与桥接，绝不来自古汉语修辞。  
> 2. 不宣称「100% 收束」（`DE-30`），并如实标出 `wen/` 当前陈述保真与静默子句丢弃债务（`DE-27`、`DE-28`）。

---

## 一、最小数学结构必须同时承载的六条硬需求

从 [`README.zh.md`](./README.zh.md) 第二节与问题一出发，若一个数学结构仅能描述静态句法树、或仅能描述平滑双射变换，就会在「文」的关键现象上失效。最小模型必须同时容纳以下六种不可彼此化约的机制（后文第三节将用反例证明删去其中任何核心项都会崩溃）：

1. **序敏感的域聚焦（Order-Sensitive Focusing）：** 算子流 $(w_1, w_2, \dots, w_T)$ 按顺序作用于当前允许域，一般**不可交换**（$w_1 \cdot w_2 \neq w_2 \cdot w_1$），能收缩可行域并更新指代焦点。
2. **商压缩与纤维分裂（Quotient Compression & `FiberSplit`）：** 1D 串行表达必然把高维状态 $S$ 通过非单射投影 $\pi : S \to Q$ 压入有限表面记录，从而制造「表面字流同、底层真值反」的纤维分裂（`[已证/仓库现有]` [`Observation.FiberSplit`](../../../formal/Dao/Core/Kernel/Observation.lean#L103-L124)）。
3. **局部相容但全局粘合失败（Local-vs-Global Gluing Obstruction）：** 相邻片区（断句/子句/局部视域）可以各自满足局部规则并两两衔接，却在绕行闭合时因前提暗移而无法粘成全局截面（`[已证/仓库现有]` [`CoproductAndCovering.CoverSite`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)）。
4. **局部坐标卡压栈与边界收口（Chart Push/Pop & Scope Closure）：** 应对嵌套与跨尺度结构（换行、缩进、子句嵌套、虚词收口）时，需要压入局部坐标卡并在退栈时将内部细节商压为对外接口「面」，同时支持零回指的确定性栈解析。
5. **可逆认知窄化 vs. 不可逆现实落刀（Reversible Epistemic Narrowing vs. Irreversible Commit Cuts）：** 推演阶段对「当前可能集合（信念）」的窄化在退出假设作用域时可回退；一旦跨入执行/现实决策（`落刀`），世界状态发生不可逆跃迁，部分未来可达锥永久关闭。
6. **非空洞性与四墙隔离（Non-Vacuity & Epistemic Wall Segregation）：** 动力学结构本身不能偷渡价值规范（`独 ⊭`）或跳过有限观察盲区（`验 ⊭`），且必须显式记录经验假设、价值立向、传闻与未证停机执行污染（`[已证/仓库现有]` [`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L49-L228)、[`WallTaint`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)）。

---

## 二、三种竞争形式化方案的构造与严格对比

下面对比三条彼此真正不同的数学路线，在统一指标下检验何者是最紧致的底座。

### 候选 M1：带作用域栈的纤维化覆盖转移站点（Scoped Fibered Cover-Transition Site, SFCTS）`[构造/推演]`

**核心思想：** 将 [`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md#L67) 明确坚持的「三物分立」（语境栈 $\Gamma_{\text{ctx}}$、世界状态 $S$、观察商窗 $\pi : S \to Q$）与 `CoverSite` 粘合、`WallTaint` 四墙结合为两层耦合的带栈转移系统：

$$\mathcal{M}_{\text{SFCTS}} = \Big((S, P_{\text{world}}, \pi : S \to Q),\; (\Gamma_{\text{ctx}}, \text{Stack}_{\text{chart}}),\; \mathcal{B},\; \mathcal{O},\; \mathcal{C}_{\text{site}},\; \text{Wall}\Big)$$

各分量精确定义如下：
1. **底层世界与观察窗 $(S, P_{\text{world}}, \pi : S \to Q)$：**
   - $P_{\text{world}} : \text{Process}(S, A_{\text{act}})$（对应 [`Unfolding.Process`](../../../formal/Dao/Core/Kernel/Unfolding.lean#L24-L25)）刻画现实/执行层不可逆状态迁移；
   - $\pi : S \to Q$ 是观察商映射，定义纤维等效 $s_1 \sim_\pi s_2 \iff \pi(s_1) = \pi(s_2)$。
2. **认知信念与可回退作用域 $(\mathcal{B}, \Gamma_{\text{ctx}}, \text{Stack}_{\text{chart}})$：**
   - 当前认知前沿（belief）是状态空间上的允许子集/谓词 $B \in \mathcal{B} \subseteq (S \to \text{Prop})$（等价于当前「境」中尚未被排除的世界状态）；
   - $\text{Stack}_{\text{chart}}$ 是有限深度的局部坐标卡栈（受 `QuoteSeam` 类深度约束），每帧保存进入时的 $(\Gamma_k, B_k^{\text{entry}}, \text{Focus}_k)$。
3. **1D 串行算子集 $\mathcal{O}$：** 每个字/句/算子 $w \in \mathcal{O}$ 是四类受前置条件 [`PrecondFiber`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 门控的偏态射之一：
   - **认知窄化算子（Epistemic Narrow / Filter）：** 仅在满足 `pre` 时更新 $B \mapsto B \cap \Phi_w$ 并更新有序焦点栈 `FocusStack`（不改变世界状态 $s \in S$，在未提交前可随退栈或假设撤销而回退）；
   - **商压缩与拓扑重整算子（Quotient / Phase Jump）：** 通过伴随/子空间映射（如 `者`/`所` 的 $\Sigma$-子类型压缩与象域映射）将局部对象折叠或触发分支分裂；
   - **压栈与收口算子（Push / Pop-Seal）：** `Push(U)` 保存当前 $(B, \Gamma_{\text{ctx}})$ 进入局部坐标卡；`Pop(face)` 将卡内局部推演结果以公开边界条件 `face : PrecondFiber` 写回外层 $B$ 与 $\Gamma_{\text{ctx}}$，同时丢弃卡内私有中间变量（实现作用域收口）；
   - **现实落刀算子（Irreversible Commit Cut）：** 消耗操作代价并将认知探索转化为 $P_{\text{world}}$ 上的真实动作 $a \in A_{\text{act}}$（对应 `hasEff = true` 或 `WriteGraph` 写入），使可达集不可逆收缩（存在 $s'$ 使 $\neg \text{Reach}(P_{\text{world}}, s', s)$）。
4. **覆盖与粘合层 $\mathcal{C}_{\text{site}}$：** 一段长文本/多子句流在分段集合 $\text{Patch}$ 上诱导出 [`CoverSite Patch Point Val`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)。串行推演要能声称全局一致（「讲道理」），不仅需要每个分段 $k$ 内部有效（`CoverChartSection`），还必须存在重叠一致的 `CompatCocone` 从而构成全局截面 `GlobalGlue`（`globalGlueIffCompatCocone`）。
5. **认知墙与非空洞标记 $\text{Wall}$：** 独立四位格 `WallTaint`（`hasS2 验`, `hasS3 愿`, `hasU 闻`, `hasEff 运`），沿算子复合单调取并（`WallTaint.join`），禁止未经解除的 taint 伪装成纯 `理 [S1]`。

---

### 候选 M2：幺半群 / 索引范畴算子流（Monoidal / Indexed-Categorical Operator Stream）`[构造/推演]`

**核心思想：** 将串行字符流建模为自由对称幺半范畴（或带索引的依赖上下文范畴 $\mathbf{Ctx}$）中的态射复合：上下文 $\Gamma$ 为对象，语句 $p : \Gamma_1 \to \Gamma_2$ 为态射，比兴/跨领域迁移为松弛函子 [`YuLaxFunctor`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)，换行缩进为闭笛卡尔/幺半括弧（nested boxes / string diagrams），判断形式即为 `境 Γ ⊢ 路 p ：结论 C`。

**优缺点分析：**
- **强项：** 静态证明检查（`证`）、跨领域不变量松弛复合（`yuCompose`）与依赖类型替换（`PrecondFiber.pullback`）极其优雅。
- **结构性短板：**
  1. **组合默认全局透明，缺乏内建「局部通而全局扭曲」障碍：** 范畴态射复合默认满足全局结合律，若不额外引入拓扑站点（`CoverSite`）与扭曲和乐检测（`CoverTwistHolonomy`），单靠态射复合难以自然刻画「句句可通、绕一圈却矛盾」的局部-全局分裂；
  2. **容易强行合一「语境」「世界状态」「观察窗」：** 纯句法/范畴语义往往把信念更新与物理不可逆行动都编码成同一层态射复合，违背 [`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md#L67) 明确指出的不可强行合一边界；
  3. **偏态射兼容需外挂：** 标准幺半复合假设余域等于下一域，真实文本拼接常落入 `CompCompat` 的 `missingMediator`（缺中介）或 `scaleExceeded`（逾量）。

---

### 候选 M3：序/拓扑空间上的余代数与动态认知逻辑（Coalgebraic / DEL Dynamics on Preordered Spaces）`[构造/推演]`

**核心思想：** 把「境」视为预序或 Alexandroff 拓扑空间 $(S, \le)$（上闭集为可容许区域），把每个词/算子建模为动态认知逻辑（DEL）的动作模型（Action Model）或余代数迁移 $S \to \mathcal{P}(O \times S)$：聚焦 = 公开宣告/事件更新缩小可达认知集；商等效 = 余代数互模拟 / [`Continuation.Same`](../../../formal/Dao/Core/Kernel/Continuation.lean#L31-L79)；虚词 = 模态修正算子。

**优缺点分析：**
- **强项：** 极擅长刻画「光滑聚焦（信念集单调缩小）」「多主体同期望/观察不可区分性」以及「有限字后等价类收束（`sameIffBestSound`）」。
- **结构性短板：**
  1. **对局部-全局粘合障碍失明：** 平坦余代数/DEL 只检查每一步状态转移是否满足局部前置条件，没有「多片区覆盖重叠（`CompatCocone`）」概念，无法捕捉环路和乐导致的全局粘合失败（见反例 2）；
  2. **无原生作用域压栈/收口机制：** DEL 更新直接作用在全局指向 Kripke 模型上，缺乏把一段局部推演打包成「面」并释放局部自由变量的栈结构；
  3. **混淆认知更新与物理落刀：** 传统 DEL 中的世界状态本身不变（仅认知关系裁剪），要表达不可逆 `落刀` 必须额外引入带事实改变（factual change）的动作模型与可达性非对称约束。

---

### 三方案横向对比与胜出判据

| 评判维度 | M1：带栈纤维化覆盖转移站点 (SFCTS) | M2：幺半/索引范畴算子流 | M3：拓扑/序空间余代数与 DEL |
|---|---|---|---|
| **1. 序敏感聚焦** | 强（有序 `FocusStack` + 信念过滤 $B_{t+1}$） | 中（依赖上下文顺序，但缺在线信念更新） | 强（动作模型串行复合，序敏感） |
| **2. 商压缩与 `FiberSplit`** | 原生（$\pi : S \to Q$ 与 `FiberSplit` 直接内置） | 需外挂（依赖 `YuLaxFunctor` 与观察窗） | 强（互模拟 / `Continuation.Same`） |
| **3. 局部-全局粘合障碍** | 原生（`CoverSite` + `CoverTwistHolonomy`） | 弱（除非扩张为预层/站点范畴） | **缺失**（平坦转移无法表达片区和乐） |
| **4. 坐标卡压栈与边界收口** | 原生（`Stack_chart` `Push/Pop(face)`） | 中（仅靠嵌套函子/类型作用域，缺运行态焦点栈） | **缺失**（无栈帧与 `面` 抽象边界） |
| **5. 可逆认知 vs 不可逆落刀** | 原生分层（$\mathcal{B}$ + 栈回退 vs $P_{\text{world}}$ `hasEff` 不可逆跃迁） | 弱（纯函数式/类型论不易区分可逆推演与耗散物理写操作） | 需改写（纯认知 DEL 无事实不可逆性） |
| **6. 四墙隔离（`验/独 ⊭`）** | 原生（`WallTaint` 正交于 `PrecondFiber`） | 需外挂类型标签/效果系统 | **缺失**（无 provenance/normative 墙分离） |
| **7. 最小性与可证伪性** | **最优最小复合**：6 项中缺任何一项均被反例击穿 | 在静态证明层冗余，在动态覆盖/落刀层不足 | 过于平坦，无法承接覆盖粘合与作用域收口 |

**结论 `[构造/推演]`：** **M1（SFCTS）** 是捕捉「文」之全部动力学特征的**最小充分结构**。M2 是 M1 在「静态纯推演片段（无世界状态改变、无多片区动态重覆盖）」下的**范畴截面**；M3 是 M1 在「单片区无栈结构」下的**平坦余代数投影**。只有 M1 在不合并「语境 / 世界 / 观察窗」的前提下，把 1D 串行聚焦、商分裂、覆盖粘合、压栈收口与不可逆落刀同时装进一个最小结构。

---

## 三、三个具体的玩具反例（证明候选简化模型为何必败）

为防止陷入「数学术语过家家」，以下构造三个可手算验证的有限离散反例。**凡是不包含对应机制的形式化方案，必然在相应反例上报错或放过错误。**

### 反例 1：纯同胚 / 双射模型在「商压缩」与「不可逆落刀」上必败 `[反例/未定]`

**场景：** 设高维世界状态为 $S = \{(a, b) \mid a, b \in \{0, 1\}\}$（共 4 个状态），$a$ 为显式可观表层量，$b$ 为隐藏存量底线；表面观察投影为 $\pi(a, b) = a \in Q = \{0, 1\}$；安全性定义为 $\text{Safe}(a, b) \iff b = 1$。

1. **商压缩非单射破坏同胚性：**  
   一句极简文言（如仅断言表层特征「显为壹」，即筛选 $a = 1$ 并沿 $\pi$ 输出公开总结），将信念集从 $S$ 压缩为 $\{(1,0), (1,1)\}$，再经投影 $\pi$ 折叠到单个表面记号 $q = 1 \in Q$。
   - 映射 $\pi : \{(1,0), (1,1)\} \to \{1\}$ 满足 $2 \mapsto 1$，**非单射**，因此绝非同胚（甚至不是双射）。
   - 更关键的是，它在 $q = 1$ 上制造了精确的 [`FiberSplit`](../../../formal/Dao/Core/Kernel/Observation.lean#L103)：$\pi(1,0) = \pi(1,1) = 1$，但 $\text{Safe}(1,1)$ 为真而 $\neg\text{Safe}(1,0)$。若强行把算子限制为同胚（保信息双射），就既不能表示信息压缩，也无法产生 `FiberSplit`（对应 [`FiniteLog.splitPassesBad`](../../../formal/Dao/Core/Kernel/FiniteLog.lean#L96-L102)：任何只读 $q$ 的不误报警报必然漏放 $(1,0)$）。
2. **不可逆落刀破坏可逆性：**  
   设落刀动作 $\text{cut}$ 在满足 $a=1$ 时将系统写入不可恢复的耗竭态 $s_{\text{dead}}$（$P_{\text{world}}.\text{step}\,(1, b)\,\text{cut}\,s_{\text{dead}}$，且对任意动作 $u$ 无 $\text{step}\,s_{\text{dead}}\,u\,(1,b)$）。落刀后可达状态空间基数从 $4$ 坍缩至 $1$（$\neg\text{Reach}\,P_{\text{world}}\,s_{\text{dead}}\,(1,1)$），不存在逆算子将其复原。**任何纯同胚群或纯可逆群作用模型在此完全失效。**

---

### 反例 2：朴素平坦状态转移系统 / 纯余代数在「局部顺滑、全局粘不上」上必败 `[反例/未定]`

**场景：** 构造一个 3 句首尾相接的无标点流水句（直接实例化 [`CoproductAndCovering.CoverSite`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 与 [`ScaleUnit.mobiusAtlas`](../../../formal/Dao/Core/Structure/HorizonAtlas.lean)）：
- 设点集 $\text{Point} = \{x_0, x_1, x_2\}$（三个句中指代位置），取值空间 $\text{Val} = \{\text{true}, \text{false}\}$（例如命题极性或指代角色），片区覆盖 $\text{Patch} = \{U_0, U_1, U_2\}$：
  - $U_0$ 覆盖 $\{x_0, x_1\}$，局部合法条件 $\text{localValid}(U_0, s) \iff s(x_0) = s(x_1)$；
  - $U_1$ 覆盖 $\{x_1, x_2\}$，局部合法条件 $\text{localValid}(U_1, s) \iff s(x_1) = s(x_2)$；
  - $U_2$ 覆盖 $\{x_2, x_0\}$，局部合法条件 $\text{localValid}(U_2, s) \iff s(x_2) \neq s(x_0)$（例如第三句暗渡陈仓翻转了先前预设前提）。
- **验证局部全绿：**
  - 对 $U_0$ 存在局部截面 $s_0(x_0)=\text{T}, s_0(x_1)=\text{T}$；
  - 对 $U_1$ 存在局部截面 $s_1(x_1)=\text{T}, s_1(x_2)=\text{T}$；
  - 对 $U_2$ 存在局部截面 $s_2(x_2)=\text{T}, s_2(x_0)=\text{F}$。
- **验证全局必败：**
  - 在**朴素平坦状态转移系统** $(S, \text{step})$ 中，若判定器仅顺序核验相邻两步的局部相容性（$U_0$ 过、$U_1$ 过、$U_2$ 过），每一步都有合法局部状态转移，系统会放行整段话；
  - 然而在 `CoverSite` 中，若存在全局截面 $g : \text{Point} \to \text{Val}$ 满足全部三个片区，则需 $g(x_0) = g(x_1) = g(x_2) \neq g(x_0)$，矛盾！这就是一条显式的 [`CoverTwistHolonomy`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)（`环戾`），由 `coverTwistHolonomyRefutesGlue` 证伪 `GlobalGlue`。**缺少 `CoverSite` 重叠粘合判据（`CompatCocone`）的平坦转移模型无法区分「步步局部顺滑」与「绕环前提偷换」。**

---

### 反例 3：可交换约束交集（如裸 `SitOp.narrow`）在「词序敏感」与「压栈零回指」上必败 `[反例/未定]`

**场景：** 考虑文言中依赖算子出现顺序的最小片段，涉及两个基础算子（对照 [`CoproductAndCovering.FocusResolution`](../../../formal/Dao/Core/WenSemantics/FocusCombinators.lean)）：
- 算子 $w_A$（实词引入主格）：在当前焦点栈 `临` 压入实体 `君`（`FocusEntry`，域为 `Agent`）；
- 算子 $w_B$（代词/动宾连接如「使之」）：从当前焦点栈顶按类型匹配查找受事（`resolveFocus`）。
- **真实现象的非交换性：**
  - 序列 $[w_A, w_B]$：先压入 `君`，再由 $w_B$ 调用 `resolveFocus` 命中唯一最高层候选，返回 `FocusResolution.unique`（`定`）；
  - 序列 $[w_B, w_A]$：在栈为空（或仅有无关外层元素）时先执行 $w_B$，返回 `FocusResolution.missing`（`缺`），即使后面再出现 $w_A$ 也无法回溯补救前面的未绑定引用。
- **裸 `SitOp.narrow` 为何失效：**  
  在 [`SituationOperator.lean`](../../../formal/Dao/Core/WenSemantics/SituationOperator.lean#L506-L545) 中，`(op₁.narrow op₂).admits H σ` 定义为 `op₁.phiS1 σ ∧ op₂.phiS1 σ ∧ H σ ∧ (∀ g ∈ op₁.gammaS2 ++ op₂.gammaS2, ...)`。因为逻辑合取 `∧` 与列表成员关系对 `++` **完全可交换**，所以对任意 `σ` 和 `H`，恒有：
  $$(op_1.\text{narrow}\;op_2).\text{admits}\;H\;\sigma \iff (op_2.\text{narrow}\;op_1).\text{admits}\;H\;\sigma$$
  **即纯集合交/合取窄化对算子顺序盲视**，无法刻画 1D 串行流中「先立境/先入栈，后指代/后收口」的顺序依赖与栈作用域边界。

---

## 四、与 `ONE-WEN.zh.md` 及 `formal/Dao/Core/` 的精确映射与真实缺口

### 4.1 与 [`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md)（`境 Γ ⊢ 路 p ：结论 C`）的对照

| 结构要素 | `ONE-WEN.zh.md` 现有设计 | 与 M1 (SFCTS) 的精确重合 | 尚存的机制缺口 |
|---|---|---|---|
| **核心判断型式** | `境 Γ ⊢ 路 p ：结论 C`，统一「证 / 懂 / 说」三种读法（[§1](../wen-unification/ONE-WEN.zh.md#L28-L43)） | 重合于 M1 的「依赖上下文 + 证明路 $p$」静态骨架 | `境 Γ` 在主体文内偏重**嵌套类型语境**；实时信念滤波与世界状态转移仅在 [§6「说的另一半」](../wen-unification/ONE-WEN.zh.md#L171-L216) 作为外稿构想补入 |
| **三物分立原则** | 明确区分嵌套语境、相继世界状态、观察商窗，警惕强行合一（[§2](../wen-unification/ONE-WEN.zh.md#L67)） | 与 M1 的三层架构完全一致 | 尚未给出三层在单条 1D 流中的形式化耦合算子代数 |
| **四值裁决与证据** | `定 / 缺 / 悖 / 未` 带核可查见证（[§4.7](../wen-unification/ONE-WEN.zh.md#L106-L112)） | 精确对应 M1 每次算子步/匹配的可判定裁决输出 | `定` 需进一步拆分为「整根纤维成立」vs「仅对路径积累的信念成立」（[§6.3](../wen-unification/ONE-WEN.zh.md#L191)） |
| **四墙与非逻辑隔离** | 四墙 `验 / 愿 / 闻 / 运` 进面哈希，`面 / 根` 分离（[§4.1–4.4](../wen-unification/ONE-WEN.zh.md#L100-L103)） | 精确对应 M1 的 `WallTaint` 格与 `Pop(face)` 公开面抽象 | `ONE-WEN.zh.md` 暂未包含多片区动态重断句触发的墙升降级法则 |
| **工程落地基线** | `[实证锚点]` 目标蓝图尚未全部落地核内 | — | [`statement_fidelity_ledger.json`](../../../wen/spec/statement_fidelity_ledger.json) 显示 256 条证书仅 **84** 条核对原句、**172** 条仍为骨架/模板（`DE-27`）；[`exec_noop_ledger.json`](../../../wen/spec/exec_noop_ledger.json) 仍有 **368/4,038（≈9.11%）** 静默丢弃子句（`DE-28`） |

---

### 4.2 与 `formal/Dao/Core/` 六个目标模块的逐模块映射

下表逐一核对六个指定的 `Dao.Core` 模块，严格区分 `[已证/仓库现有]` 的零公理部件与真实的 `[反例/未定]` 缺口：

| 模块 | `[已证/仓库现有]` 已提供的核心结构与定理 | 对 M1 (SFCTS) 支撑了什么 | 对照「文之动力学」的精确缺口 |
|---|---|---|---|
| [`SituationOperator.lean`](../../../formal/Dao/Core/WenSemantics/SituationOperator.lean) | `SitOp`（`phiS1`, `gammaS2`, `deltaOpen`, `mu`, `seam`, `badge`, `costLedger`）、`LueGuard`、`lueGuardShiftReopensQue`、`SitOp.narrow`（`situationNarrowComp`）、`SitOp.toProcess`（`narrowStepRefines`）、[`QuoteSeam.wellStratified`](../../../formal/Dao/Core/Structure/Carrier.lean#L55-L56)、`epistemicClamp` | 提供了单步情境窄化算子的类型结构、经验作用域边界 `LueGuard` 越界重开 `缺`（`openLocus`）的构造性定理、以及 Wall-4 深度检查 `QuoteSeam` | **缺口 A1：** `SitOp.narrow` 对 `phiS1` 与 `gammaS2` 可交换，不是有序串行复合；<br>**缺口 A2：** `SitCost.retracted` 只是静态计数字段，无「可逆撤销 vs 不可逆落刀」法则；`QuoteSeam` 无动态压栈/出栈状态转换 |
| [`CoproductAndCovering.lean`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) | `HeytingFive`（`coproductNotDefinableFromNegAndProd`）、`CoverSite`（`globalGlueIffCompatCocone`, `coverTwistHolonomyRefutesGlue`）、`WallTaint`、`StepMachine`（`rankedExecPromotesToTotal`）、`PrecondFiber`/`PartialOp`/`CompCompat`、`FocusEntry`/`resolveFocus`（`focusResolveUniqueIff`）、虚词组合子（`suoPatientImage`, `ZheCarrier`, `causativeLiftDo`, `yiBindMediatorRestoresComp`）、`YuLaxFunctor`（`yuCompose`）、`CoverStageExpansion` | 支撑了最丰富的静态组件：局部-全局粘合与环戾（`CoverSite`）、4-bit 认知墙隔离（`WallTaint`）、无限可细化前置纤维（`PrecondFiber`）、四路拼接兼容（`CompCompat`）、零回指焦点栈解析（`resolveFocus`）、虚词代数切片与 `喻` 松弛函子 | **缺口 B1：** `CoverSite` 预设了静态全覆盖函数 `chartOf : Point → Patch`，无「无标点字流实时增量断句与重覆盖」机制；<br>**缺口 B2：** `resolveFocus` 是对静态列表的扫描，未接成随字流逐步 `push/pop/reweight` 的状态转移律；<br>**缺口 B3：** `suo`/`zhe`/`shi`/`yi` 各自孤立成定理，缺乏统一的非交换串行复合代数 |
| [`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean) | `Box`/`Closed`、`FiberSplit`（`closedIffNotFiberSplit`, `fiberSplitIffNotClosed`）、`Frontier`（`optimumEndsBeyond`）、双层节律 `paced`/`Locked`（`lockedStays`）、`WriteGraph`/`AirGapCut`（`airgapCutPreservesExternalPassthrough`）、`Response.Shared`（`sharedIffDecode`） | 为 M1 提供精确的不可区分纤维总线（`FiberSplit`）、多维隐含底部耗竭边界（`optimumEndsBeyond`）、写影响隔离切割（`AirGapCut`）及从商记录解码可行动作的充要判据（`sharedIffDecode`） | **缺口 C1：** `lockedStays` 刻画了双层规则自锁，但仅支持单调升序锁死，尚未与可退栈认知区隔；<br>**缺口 C2：** 未包含零公理版本的串行信念滤波算子（`beliefNext` 目前按 [`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md#L188) 处于引入 Mathlib 的 `Dao.Analysis.Synthesis` 中，尚未下沉至零公理 `Dao.Core`） |
| [`FiniteLog.lean`](../../../formal/Dao/Core/Kernel/FiniteLog.lean) | `PrefixSplit`、`ExactPrefixCert`、`SoundAlarm`、`splitPassesBad`、`exactRange`（`ExactPrefixCert ↔ ¬ PrefixSplit` 需双重否定稳定前提，`noSplitConverseIsClassical`）、`neverCertified` | 精确刻画有限字流前缀（`T`-prefix）对高维轨迹分类的 `验 ⊭` 硬边界：凡表面字流在 $T$ 步重合而未来走向相反，任何不误报警报必漏放坏轨迹 | 仅处理固定前缀截断 `prefixOf T`，未直接建模动态压栈收口（如折叠内部迹后保留什么边界信息以消除前缀分裂） |
| [`Continuation.lean`](../../../formal/Dao/Core/Kernel/Continuation.lean) | `after`（左折叠有限词 `k.1.foldl step s`）、`Same`、`sameIffBestSound`、`exactSummaryIffSame`、`extendStep`/`extensionIff` | 提供了 1D 有限动作词流作用于状态空间的**有序**代数样板（`foldl` 非交换）以及扩展新算子/新问题时保留旧区分的充要判据（`extensionIff`） | 仅基于**全定义确定性**单步函数 `step : S → A → S` 与静态问答 `ask : C → S → Prop`，没有前置条件偏态射（`PartialOp`）、没有 `CoverSite` 重叠约束、也没有栈帧作用域 |
| [`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean) | `agreeRefutesExactClassifier`、`soundPrefixMonitorPassesBad`、`extractorBlindspotWall`、`ParamIndep`（`paramIndepIffClosed`, `ParamIndep.notEntails`, `ParamIndep.entailsIffUniversal`） | 牢牢钉死「模世之界 `验 ⊭`」与「律义之界 `独 ⊭`」两条防火墙：证明「行文/动力学之『道』」对价值参数独立时，永远推不出价值取向之「道」 | 属于边界定理层，本身不负责构造动力学正演 |

---

### 4.3 总结：从现有 `Dao.Core` 到最小完整模型（M1）的五处真实形式缺口 `[构造/推演]`

综合上表，仓库在静态原件（`CoverSite`、`PrecondFiber`、`FiberSplit`、`WallTaint`、`ParamIndep`、`FiniteLog`）上已经完成了大部分零件，但要闭合问题一所问的「1D 串行算子流动力学」，仍有 **5 个真实缺口**（而非虚构缺口）：

1. **缺口 1（有序算子复合律 vs. 无序合取窄化）：** 把 [`Continuation.after`](../../../formal/Dao/Core/Kernel/Continuation.lean#L27-L28) 的有序折叠范式与 [`SituationOperator.SitOp`](../../../formal/Dao/Core/WenSemantics/SituationOperator.lean#L419-L427) / [`PrecondFiber`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 结合，把目前尚留在 `Dao.Analysis.Synthesis` 的经典信念更新下沉为零公理核心里的**非交换串行信念-焦点转移算子**。
2. **缺口 2（坐标卡压栈与 `面` 收口算子）：** 为 `FocusEntry` + `QuoteSeam` 补全 `PushChart` 与 `PopSealFace` 的小步语义与帧隔离定理——证明卡内私有步骤在出栈时可安全商压为公开 `PrecondFiber` 而不泄露内部绑定。
3. **缺口 3（可逆认知窄化 vs. 不可逆落刀的分级隔离）：** 在同一条串行流中形式区分「不改变 $S$、随 `Pop/Abort` 可退的 $\mathcal{B}$ 窄化」与「执行 $P_{\text{world}}$ 且满足可达非对称（及 `hasEff` / `WriteGraph` 不可撤销写）的落刀切割」，取代目前仅作计数用的 `SitCost.retracted`。
4. **缺口 4（增量动态断句覆盖与环戾触发重分段）：** 将静态 `CoverSite` 推广为沿串行流逐步生成的覆盖前缀，允许在检测到 `CoverTwistHolonomy` 时显式触发**断句重覆盖（re-segmentation）**而非只能整体拒绝。
5. **缺口 5（虚词引起的非单调拓扑相变）：** 当前 `SitOp.narrow` 仅表达单调收缩（交集变小）；「然、非、唯、则」等虚词在临界点处对连通分支的切开/翻转、以及在遇 `FiberSplit` 时接续 `CoverStageExpansion` 的动态调度条件，尚缺统一的形式刻画。

---

## 五、本模型的自证伪条件与对其他轨道的接口边界

为避免本模型沦为不可证伪的宏观框架（[`AGENTS.md`](../../../AGENTS.md)「什么时候值得再走一步」），明确列出推翻或降级 M1 (SFCTS) 的具体条件 `[反例/未定]`：

1. **不可最小性反例（过度复杂）：** 若能构造统一化约，证明 M1 的任意两层（例如 `Stack_chart` 与 `CoverSite`，或 $\mathcal{B}$ 与 $\Gamma_{\text{ctx}}$）可以在**不触发反例 1–3 失效**的前提下合并为单一结构，则 M1 应立即裁撤冗余分量。
2. **核心失效反例（表达力不足）：** 若同批解剖报告 `04-classical-text-anatomy.zh.md` 提供的真实高难度古籍片段中，出现无法被「片区覆盖 + 焦点栈 + 纤维分裂 + 不可逆落刀」刻画的句法-语境机制（例如长距非局部韵律/并行互文同时改写多帧而非串行栈操作），则 M1 的串行栈假设需修正或降级。
3. **与其他探究问题的接榫（仅作接口标注，不越界包办）：**
   - 对接**压缩与层级（问题二/栈尺度）**：M1 的 `PushChart / PopSealFace` 直接给出层级收口的最小算子界面；
   - 对接**收缩性同步（问题三）**：两条异构初始信念 $(B_0^A, B_0^B)$ 经同一 M1 算子流在 $\pi$ 投影面收缩到共同子空间的条件，依赖缺口 1 中有序复合算子的不动点/收缩律，而对齐漏洞恰好发生在 $\pi(B_T^A) = \pi(B_T^B)$ 却存在隐维 `FiberSplit` 且即将执行不可逆 `落刀` 的临界步；
   - 对接**「演化回来」**：当 `CoverSite` 遭遇无法通过局部重断句消除的 `CoverTwistHolonomy`，或观察窗撞上 `FiberSplit` 时，即触发缺口 5 向 `CoverStageExpansion`（开维）跃迁。
