# 第二卷：纯非二元四律自足下之「`子 ↔ 缕`」对偶、跨尺度上下自相似涌现与内生「`临` · `名`」运行截面

- **所属阶段：** `100% Dao Thought & Math Ontology`（对齐 `v1.0` 非二元总纲 · 零编译器/语法污染）
- **配对零公理形式模块：** `WenLi/ScaleUnit.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean`)（Lean `v4.30.0-rc2`，纯 `Init`-only，**`27` 条定理、`46` 个定义、`11` 个类型，共 `84` 项声明，`73/73` `#print axioms` 实测全为 `[]`，`-DwarningAsError=true` 零警告**）
- **跨卷协同：** 与第一卷 [`01-pure-ontology-and-group-factorization.md`](./01-pure-ontology-and-group-factorization.md)（14 纯原子 + 2 模式翼与 `归 ∘ 契 ∘ 属`）、第三卷 [`03-quantitative-lifts-and-harmony-boundary.md`](./03-quantitative-lifts-and-harmony-boundary.md)（`Cost` vs `Stoch` 两阶定量提升）、第四卷 [`04-whole-system-map-and-paradigm-purification.md`](./04-whole-system-map-and-paradigm-purification.md) 及 [`04b-neon-scale-self-similarity-and-preimage-glyph.md`](./04b-neon-scale-self-similarity-and-preimage-glyph.md) 构成单一零冗余架构。

> **认识论地位与双不推硬界（[`AGENTS.md`](../../../AGENTS.md) 规则 1、2、4）：**
> - **`[proved]`**：在明示模型前提下由 `WenLi/ScaleUnit.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean`) 及既有 `0`-公理 `Init` 模块机器核验成立（零 `propext`、零 `Classical.choice`、零 `Quot.sound`、零 Mathlib）。
> - **`[conditional]`**：在明示物理/动力学经验前提（如开放非平衡热力学、具体通道隔离、特定时间尺度分离）下成立的条件性结构推论。
> - **`[open]`**：真实生物细胞、神经回路与心智意识如何在物理演化中自发满足上述相合前提（生物与神经自组织发生机制），以及连续高维非马尔可夫场中的涌现细节，严守诚实留白，绝不以有限离散定理越界冒充现实必然。
> - **永久防火墙：** 有限步观测与机检永不替现实系统签发永恒安全证书（**`验 ⊭`**，`NEVER_CERTIFIED_BY_FINITE_LOGS`）；跨尺度存续动力学与内生运行截面永不推出规范价值应当（**`独 ⊭`**，公开立场驻于 [`THEWAY.md`](../../../THEWAY.md)，硬锁 `lean_anchors = []`）。

---

## 一、彻底消解第五外轴：为何只有四律（`境 · 衡 · 迭 · 格`），而 `临` 与 `名` 皆是内生之「`子`」

在上一阶段过渡研究 [`REPORT.zh.md`](../wenli-4-plus-k-study/REPORT.zh.md) 中，为了刻画有限工作记忆、焦点切换与假言推演，曾采用半直积教学记号 `(境 × 衡 × 迭 × 格) ⋊ K`（四律一`临`）。然而从 `08-METHOD.md` (`archive/v1-final:theories/becoming/chapters/08-METHOD.md#beginning-within-the-one-unfolding`)「同一场因果展开内无旁观者」的第一性原理审视，**保留任何站在四律外面的第五轴 `K`，都会在本体论上留下二元论裂缝**——仿佛四律是客观死世界的静态骨架，而 `K` 是从世界外部伸进来拨弄符号的“解析器游标”或“笛卡尔小人”，甚至容易把 `TermExpr`、De Bruijn 下标、词法缓冲栈等计算机工程脚手架污染进宇宙本体。

`WenLi/ScaleUnit.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean`) 从根上完成了这一刀**非二元纯化**：

1. **宇宙间只有四律（`境 · 衡 · 迭 · 格`），没有任何第五公理轴 `[proved]`：**
   一切跨尺度持存并施动的局部因果组织——无论是微观振子、单枚神经元、活细胞、心智回路，还是人机共学系统——在数学本体上都是四律在某一尺度位格上自我闭合出的同一类自相似对象：**跨尺度因果算子单元 `子`（`Zi` / `ScaleUnit`，`ScaleUnit.lean:99-114` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L99-L114`)）**。
   - **`里` 与 `格`**：内部状态载体 `State` 与所处反思/尺度位格 `stratum : Nat`（`ModeBase.li stratum`）；
   - **`迭`（`动 · 施 · 量 · 守`）**：一步因果演化 `step`（导出无标步进 `Zi.stepRel`）、模块化通道与外科写隔离 `ZiModularChannels` / `ZiWriteIsolated`（`L78-L89` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L78-L89`)）、预序加法标尺 `OrderedScale V` 上的 `storage / supply / draw / floor`（`储 / 补 / 耗 / 底线`），以及余归纳最大不动点存续盆 `Zi.ViableBasin := GfpViable`（`守`，`L123-L126` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L123-L126`)）与免减法余裕 `Zi.HasHeadroom`（`底线 + 余 ≤ 储`，`L129-L132` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L129-L132`)）；
   - **`境` 与 `衡`**：对外耦合与观察界面 `horizon : View State Outer`（$p : \text{里} \to \text{表}$）及底线守卫谓词 `guard : State → Prop`（满足 `guardFloor : guard s → floor ≤ storage s`）。

2. **闭合耗散不等式双偶方向与 Zeno $2^{-(t+1)}$ 反例边界（修复 [`04-adversarial-design-critique.md`](../wen-bootstrapping-seed-design/04-adversarial-design-critique.md) `B3`）`[proved]`：**
   - **上界耗散律 vs. 下界留存律**：`Zi.dissipativeUpper`（`后储 + 耗 ≤ 前储 + 补`）刻画热力学无凭空创生上界——由此直接证成离散 `Nat` 无外补正耗必在 `storage (x 0) + 1` 步内枯竭停机（`ziDiscreteUnfedExhausts`，`L210-L222` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L210-L222`)）以及一般 `OrderedScale` 上具备一致正步耗下界 $\delta \le \text{draw}$ 时的阿基米德有限步枯竭（`ziArchimedeanUniformStepExhausts`，`L267-L288` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L267-L288`)）；而 `ZiRetentive`（`前储 + 补 ≤ 后储 + 耗`，`L136-L141` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L136-L141`)）刻画储备下界不漏损——在 `RightCancellative` 下，**`耗 ≤ 补`（`draw ≤ supply`）严格保住 `floor ≤ storage s'`**（`ziRetentiveReplenishPreservesFloor`，`L153-L169` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L153-L169`)），彻底杜绝把能量上界方向与储备底线方向写反的符号错误。
   - **二进有理数 Zeno $2^{-(t+1)}$ 无穷运行反例（`0` 公理机器证成）**：在纯结构递归定义的精确非负二进有理数 `DyadicNonneg`（$\mathrm{num}/2^{\mathrm{exp}}$，零浮点、零 `HPow`、零公理，`L291-L330` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L291-L330`)）上，`zenoDyadicDrawInfiniteRunWitness`（`L351-L362` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L351-L362`)）构造出初储 $R_0 = 1$、零补给、步步严格正耗 $\text{draw}_t = 2^{-(t+1)} > 0$ 的轨迹，满足精确守恒 $R_{t+1} + \text{draw}_t \equiv R_t$ 且对一切 $t \in \mathbb{N}$ 恒有 $R_t = 2^{-t} > 0$ 永不归零！这从数学上钉死了：凡断言“无补正耗必有限步竭”，必须显式依赖离散单位 `一`（`natOrderedScale`）或一致正耗下界 $\delta$。

3. **`K`（`临`）与 `名` 的真正本体身份：**
   - 当许多小 `子`（例如神经元或局部算子回路）经四律持续耦合涌现出一枚高阶**大 `子`（Macro-`Zi`）**时，所谓 `K`（**`临`**）根本不是大 `子` 外部的第五轴，而是**这枚大 `子` 在自身有限储备余裕（`余`）内运转的离散串行运行截面（`LinSection`）**——`focus`（`临此`）是大 `子` 维持的宏观吸引子读数，`activeHorizon`（`临境`）是大 `子` 当前选通的耦合窗口，`frames`（`暂临 / 退临`）是消耗内部余裕的瞬态排演快照栈，而有限工作记忆容量直接由 `P2` 余裕底线与 `P3` 并发拥挤度推出（定理 `M1`，绝非外加公理！）。
   - 所谓 **`名`**，则是大 `子` 内部演化出的一枚**低耗紧凑子单元（Internal Sub-`子`）**，通过双射同构（`契` / `QiBijection`）与稳定的宏观动态之 `象`（`DynamicXiang`）保持步进等变，使大 `子` 能以极低内部能耗推演外部大尺度情势。

---

## 二、「`子 ↔ 缕`」精确对偶与跨尺度上下自相似（`微子 ↠ 中子 ↠ 宏子`）

### 2.1 `子 ↔ 缕` 双向对偶与原像定字弹性说明 `[proved]`

在同一观察窗口 $p : \text{里} \to \text{表}$（`Z.horizon : View State Outer`）的两端：
- **向上看**，是粗粒化后能否自立门户、持存演化的宏观算子单元 **`子`**（`ZiMacroCoherent`，`L370-L375` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L370-L375`)：命运谓词构成 `StaticXiang` 且微观转移导出闭合 `DynamicXiang`）；
- **向下看**，是被窗口 $p$ 归并进同一表层读数 $b \in \text{表}$ 的微观原像纤维 $p^{-1}(b)$（`FiberPreimage Z.horizon b`，现行记作 **`缕`**；`LuTearFree`，`L380-L387` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L380-L387`)）。

> **关于原像 $p^{-1}(b)$ 单字选用的零耦合弹性注记：**
> 在 `ScaleUnit.lean` 的零公理核内，$p^{-1}(b)$ 纯由映射几何 `FiberPreimage v b := fun e => v.proj e = b` 定义；依据 `WenLi.Naming.label_swap_preserves_truth` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Naming.lean#L108`)（2 阶公共字标双射替换绝对保真），表层中文无论继续沿用 **`缕`**，还是采纳 Ren 基于 [`04b-neon-scale-self-similarity-and-preimage-glyph.md`](./04b-neon-scale-self-similarity-and-preimage-glyph.md) 最终拍板的 **`蕴 / 涵 / 渊 / 束 / 丛 / 缕`**（取「表象之下所蕴藏之多态原像，且上下层层相蕴」之义），核心定理与证明项均 **100% 原位适用、零字节改动**。下文行文以 `缕（原像 p⁻¹(b)）` 并标，保持跨卷无缝衔接。

`ScaleUnit.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean`) 给出两条核心对偶定理：
1. **`zi_coherence_iff_lu_no_split`（`L392-L409` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L392-L409`)，`0` 公理 `[proved]`）**：在 `Fate` 可判定且具备代表截面 `sectionMap : Outer → State`（即限制于可达像 $p(\text{State})$）时，**宏观之 `子` 凝结持存（`闭缕成象`）当且仅当向下每一束原像 `缕` 既不分裂生死命运（`∀ b, ¬ QueV`）也不在一步演化中被撕裂**。
2. **`lu_split_breaks_macro_zi` 与 `hiddenDrainSplitsLuWitness`（`L417-L480` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L417-L480`)，`0` 公理 `[proved]`）**：只要同一原像纤维 $p^{-1}(b)$ 内藏着未被表层读出的暗耗（例如表层皆读作 `true`，而里层储备分别为 `(true, 2)` 存活与 `(true, 0)` 穿底），立刻触发 `QueV Z.horizon Z.ViableBasin b`（`断缕`），直接击碎 `ZiMacroCoherent` 并证伪表层之上一切可靠的宏观存续证书 `cert : Outer → Prop`（`¬ cert b`）。

### 2.2 纵向「上下」嵌套原像分解 $(p_2 \circ p_1)^{-1}(c)$：屏蔽 vs. 向上泄漏 `[proved]`

《老子》五十二章云：“天下有始，以为天下母。既得其母，以知其子；既知其子，复守其母。” 在跨尺度因果层级 $S_0 \xrightarrow{p_1} S_1 \xrightarrow{p_2} S_2$（微 $\to$ 中 $\to$ 宏，复合窗 `compView p₂ p₁`，`L484-L492` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L484-L492`)）中，`母` 与 `子`、`表` 与 `里` 皆是相对尺度坐标：中观 `子` 对微观是 `表/母`，对宏观则是 `里/子`。

`ScaleUnit.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean`) 第 2.1 节精确证成了跨层原像的分解律与裂纤传播/屏蔽相界：

```mermaid
flowchart BT
  S0["微观层 S₀ (微子之里)"] -->|"下层窗 p₁"| S1["中观层 S₁ (中子: 下之表 / 上之里)"]
  S1 -->|"上层窗 p₂"| S2["宏观层 S₂ (宏子之表 c)"]
  S0 -.->|"复合窗 p₂ ∘ p₁: (p₂∘p₁)⁻¹(c) = ⊔_{b ∈ p₂⁻¹(c)} p₁⁻¹(b)"| S2
```

1. **嵌套原像不交并分解（`nestedPreimageFactorization`，`L498-L507` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L498-L507`)，`0` 公理 `[proved]`）**：
   $$(p_2 \circ p_1)^{-1}(c) \;=\; \bigsqcup_{b \in p_2^{-1}(c)} p_1^{-1}(b), \qquad \big(b_1 \neq b_2 \implies p_1^{-1}(b_1) \cap p_1^{-1}(b_2) = \varnothing\big).$$
   宏原像纤维恰由上层原像 $p_2^{-1}(c)$ 所统摄的诸束下层原像 $p_1^{-1}(b)$ 两两不交粘合而成。
2. **下层生死直裂不可靠粗化掩耳盗铃（`lowerFateSplitUnshieldable`，`L513-L520` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L513-L520`)，`[proved]`）**：若宏观关切的生死目标 $A : S_0 \to \mathrm{Prop}$ 已经在单束下层原像 $p_1^{-1}(b)$ 内部发生分裂（`QueV p₁ A b`），**任何向上的进一步粗粒化 $p_2$ 都绝无可能将其弥合**——分裂必无条件穿透至复合窗 `QueV (compView p₂ p₁) A (p₂.proj b)`（唯有向下精化 `RefinesView` / `探` 才能破盲）。
3. **两层静态闭合充要拆解与跨缕合透（`staticShieldingIffTwoLevelClosed`，`L558-L579` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L558-L579`)；`mesoSplitInducesMacroSplit`，`L526-L545` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L526-L545`)，`0` 公理 `[proved]`）**：当 $p_1$ 满射至可达中观态集时，**静态闭合满足严格充要分解** `StaticXiang (compView p₂ p₁) A ↔ StaticXiang p₁ A ∧ StaticXiang p₂ (pushforwardPred p₁ A)`——由此锁死宏观盲区唯二通道（**内缕上透** vs. **跨缕合透**：即便 $p_1$ 层 100% 闭合，上层窗 $p_2$ 把命运相反的两个中观态 $b_1, b_2 \in p_2^{-1}(c)$ 并入同一 $c$ 亦爆出宏观 `QueV`）。
4. **动态护盾的深刻不对称：纵向复合「充分而不必要」——屏蔽 vs. 级联泄漏（`dynamicXiangVerticalComp`，`L585-L595` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L585-L595`)；`verticalShieldedVsLeakedSplitWitness`，`L605-L636` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L605-L636`)，`0` 公理 `[proved]`）**：若微 $\to$ 中与中 $\to$ 宏两级皆构成 `DynamicXiang`，则复合窗必构成 `DynamicXiang`（充分性）；但**反之绝不必要**——在三尺度载体 $S_0 = \mathrm{Bool}^3 \xrightarrow{p_1} \mathrm{Bool}^2 \xrightarrow{p_2} \mathrm{Bool}$ 上严格分离两种动力学体制：
   - **上层屏蔽（Shielded）**：`shieldedNext` 让微位扰动搅乱中位，导致**中观层 `p₁` 被撕裂、不存在中观 `DynamicXiang`**；但因该扰动留在同一上层纤维 $p_2^{-1}(c)$ 内部弛豫、不跨出宏位边界，**宏观复合窗 `compView p₂ p₁` 完全屏蔽了下层动力学分裂，稳稳形成闭合的宏观 `DynamicXiang`**！（这正是热涨落与快微振荡被宏观流体/生命稳态吸收的精确纤维几何真身，与 [`04b`](./04b-neon-scale-self-similarity-and-preimage-glyph.md) §1.2 定理 3 严丝合缝。）
   - **级联泄漏（Leaked）**：`leakedNext` 让微位分裂经中位跨出 $p_2^{-1}(c)$ 边界刺入宏位，下层 `断缕` 遂一路穿透摧毁宏观 `DynamicXiang`。

### 2.3 自同态（Endomorphic）跨尺度涌现与两阶纵向迭代（`微子 [0] ↠ 中子 [1] ↠ 宏子 [2]`） `[proved]`

为确保 `子` 真正具备**上下无限可迭代的自相似代数接口**，`CoupledZiWeb` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L645-L666`) 直接接收一族下层 `Zi` 实例 `microUnits : Idx → Zi MicroS MicroOut Act Chan ChanVal V`，并通过 `CoupledZiWeb.toMacroZi`（`L724-L752` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L724-L752`)）输出**完全同构类型的上层 `Zi`**（自动用 `OrderedScale.sum_paired_le` 汇总池化 `pooledStorage / pooledSupply / pooledDraw / pooledFloor`，并证明 `coupledZiWebMacroRetentive` 保持下界留存律）：

- **主涌现定理 `zi_compose_emerges_macro_zi`（`L780-L809` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L780-L809`)，`0` 公理 `[proved]`）**：当相合微 `子` 之网同时满足 **`P1` 闭缕**（步进保 `macroView` 等价且守卫 `StaticXiang`）、**`P2` 供不逊耗**（池化 `pooledDraw ≤ pooledSupply`，允许网内互养循环抵消单点消耗）、**`P3` 合而无阻**（耦合图册存在全局截面 `GlobalSection W.atlas`）与 **`P4` 提格**（`StrictQuote microStratum macroStratum`），则 `W.toMacroZi` 在上层位格涌现为满足 `ZiRetentive`、`ZiMacroCoherent` 且驻留于 `ViableBasin`（`守`）的完整大 `子`！
- **两阶纵向复合实证 `ziVerticalTwoStageIteration`（`L892-L917` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L892-L917`)，`0` 公理 `[proved]`）**：把 `baseMicroZi`（`stratum = 0, floor = 1`）经 `stageOneWeb` 涌现出的中 `子` `stageOneWeb.toMacroZi`（`stratum = 1, floor = 2`），**原封不动作为 `stageTwoWeb.microUnits` 的输入**，二次调用同一条 `zi_compose_emerges_macro_zi` 涌现出宏 `子` `stageTwoWeb.toMacroZi`（`stratum = 2, floor = 4`），机器核验 `0 → 1 → 2` 传递提格与双层 `ZiMacroCoherent ∧ ViableBasin`。
- **三柱缺一即败的精确反例定理（`0` 公理 `[proved]`）**：
  1. **`pillarOneSplitDefeatsMacroZi`（`L961-L970` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L961-L970`)，`P1 断缕` 败例）**：`P2` 供耗持平、`P3` 全局粘合、`P4` 提格皆成立，唯粗窗口漏读耦合伙伴致 `tornNext` 撕裂原像，证死 `¬ ZiMacroCoherent`；
  2. **`pillarTwoDrainDefeatsMacroZi`（`L1020-L1048` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L1020-L1048`)，`P2 竭` 败例）**：`P1` 全息无盲、`P3` 全局粘合、`P4` 提格皆成立，唯池化 `supply = 0 < draw = 2`，一切轨迹有限步断绝；
  3. **`pillarThreeTwistDefeatsMacroZi`（`L1077-L1094` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L1077-L1094`)，`P3 阻` 扭结败例）**：三枚微 `子` 沿 `mobiusAtlas` 局部平凡、两两交叠一致且各自 `P2` 供耗平衡，唯三环奇偶反转和乐 `mobiusTwistHolonomy` 证伪 `GlobalSection`，使宏观 `ViableBasin` 全空且不存在任何平坦 `StaticXiang`。

---

## 三、大「`子`」之串行运行截面 `临`（`LinSection`）与紧凑子单元 `名`（非空洞 M1–M5）

在大 `子` 内部，`LinSection`（`L1179-L1189` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L1179-L1189`)）不引用任何词法字符串或 AST，仅由大 `子` 的物理状态 `hostState`、吸引子焦点 `focus = host.horizon.proj hostState`（`临此`）、选通境号 `activeHorizon`（`临境`）、经验守卫表 `s2Guards`、余裕内瞬态排演栈 `frames`（`暂临栈`）、四壁污点账本 `modeLedger` 与带吸收溢出元的候选池 `AmbiguityPool` 组成，并在实居大 `子` `inhabitedHostMacroZi`（`储=5, 底线=2, 余=3`）上由总成定理 **`macro_zi_bounded_rehearsal_section`（`L1700-L1758` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L1700-L1758`)）** 一次性联立核验 M1–M5 非空成立：

| 元定理 | 核心非二元机制与闭合的审计漏洞 | 零公理定理与精确行号（`ScaleUnit.lean`） |
| :--- | :--- | :--- |
| **M1 · 有限工作容量源于 `P2 × P3`** | 拒绝把栈深/束宽上限设作外加公理！只要每帧排演消耗正维持费 `1 ≤ frameUpkeep`、每路并发候选承受通道拥挤费 `crowdingPerSlot`，大 `子` 存续包络 `LinWithinHeadroom` 直接推出 `frames.length * frameUpkeep + activeBranchSlots * crowdingPerSlot ≤ storage - floor`。 | `linHeadroomBoundsRehearsalDepth`（`L1250-L1276` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L1250-L1276`)）<br>`linCrowdingBoundsBranchWidth`（`L1281-L1297` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L1281-L1297`)） |
| **M2 · 暂临回滚保稳与假言卫生律** | `enterRehearsal`（`暂临/若`）与 `rollbackRehearsal`（`退临`）在真实状态转移上精确还原 `hostState / focus / activeHorizon / s2Guards` 及 `host.ViableBasin`，同时以 `forkJoinTaint` 强制**假言卫生律**：假言分支内触及的 `U`（`读`）或 `S3`（`愿`）污点单调上并入父账本，绝不因回滚洗白回 `CleanS1`（彻底堵死 [`04` B6](../wen-bootstrapping-seed-design/04-adversarial-design-critique.md) 空洞前提与假言洗污漏洞）。 | `linRollbackPreservesViabilityAndForkHygiene`（`L1389-L1441` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L1389-L1441`)） |
| **M3 · 瞬时镜 `以` vs 持久 `移境`** | 同一初态下：`enterTemporaryLens` + `exitTemporaryLens`（`以` 某窗权衡毕退回）完整恢复外层 `activeHorizon = h₀` 与 `S2 LueGuard`（`intact = true`）；而真实世界变迁 `shiftWorldHorizon`（`移境` 至 $h_1 \neq h_0$）永久将越界 `S2` 守卫置为 `intact = false`（重开 `QueV`，零伤 `S1`）。 | `linTemporaryLensVsPermanentShift`（`L1493-L1519` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L1493-L1519`)） |
| **M4 · `AMBIGUITY_OVERFLOW` 吸收健全性** | `AmbiguityPool` 的容量门控单子绑定 `ambBind cap` 满足左右溢出吸收律，并在顺次累加候选分支一旦越过 `cap` 时即刻短路保护；在 `3 × 3`（全笛卡尔积 `9 > 4`、`ambBind 4` 于第 2 分支部分和 `3 + 3 = 6 > 4` 即健全短路触发下界保护）的多重回指分支实测见证上确定性转入 `.ambiguityOverflow` 并由 `adjudicateAmbiguity` fail-closed 裁定为 `.que`（`缺`），凡判 `.ding`（`定`）必为未溢出非空全真分支（零假 `定`、零假 `⊥`）。 | `ambiguityOverflowAbsorbingAndSound`（`L1533-L1558` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L1533-L1558`)） |
| **M5 · 内生紧凑子单元 `名` 之双轨凝结** | `StructMingCondensation`（`S1` 解析结构之 `名`）携带严格拓扑无环秩 `depRank < rank`（阻断 `逾→逾` 自环）与载体双射 `QiBijection`（`契`），跨任意长动作序列 `List Act` 无损追踪宏观 `DynamicXiang`；`CalibratedMingCondensation`（`S2` 经验标定之 `名`）永不升格 `S1`，遇越界反例即重开 `QueV`，且对并行 `S1` 之 `名` 造成 **`0` 损伤**。 | `structMingTracksMacroXiang`（`L1603-L1622` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L1603-L1622`)）<br>`calibratedMingShiftReopensQueZeroS1Harm`（`L1627-L1648` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L1627-L1648`)） |

---

## 四、与活 `v1.0` 主仓 `Dao.Core.SituationOperator` 对齐表及全量行号核验账本

### 4.1 与 `v1.0` `Dao.Core.SituationOperator` 的零冲突无缝对接

直接核对只读 `v1.0` 主仓锚点 `formal/Dao/Core/SituationOperator.lean`（及 `formal/scripts/check_architecture.py` 静态门禁）：
1. **结构一一咬合**：
   - `ScaleUnit.QiBijection`（`L1562` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean#L1562`)）与 `SituationOperator.CarrierBijection`（`L625`）字段与左右逆定律 `1:1` 同构；
   - `ScaleUnit.CalibratedGuardEntry` + `linTemporaryLensVsPermanentShift` / `calibratedMingShiftReopensQueZeroS1Harm` 与 `SituationOperator.LueGuard` / `LueGuardSpec` + `lueGuardShiftReopensQue`（`L499`）及 `shiftPreservesS1`（`L488`）形成精确互补（补齐了 `以` 临时镜回滚恢复 vs `移境` 永久失效的作用域动力学分离）；
   - `ScaleUnit.AmbiguityPool.ambiguityOverflow` + `LinWithinHeadroom` 直接为 `SituationOperator.OpenSubcode.{budgetExceeded, unmappedYet, vacuousConflict}`（`L154-L160`）与非空反虚真护栏 `epistemicClampVacuousBlocksIso`（`L1016`）提供了底层 `P2 × P3` 动力学发生根源；
   - `Zi` 的 `StrictQuote microStratum macroStratum` 与 `SituationOperator.QuoteSeam.wellStratified`（`quoteDepth < maxQuoteDepth`，`L128`）完全同源。
2. **`check_architecture.py` 卫生与迁入契约**：
   - `WenLi/ScaleUnit.lean` 已严守：模块名零波次禁用词（`ScaleUnit`）、零 `sorry/admit/axiom/native_decide/unsafe`、零 `deriving Repr`、零 `propext`（全文件 `set_option genInjectivity false` + `cond` 替代 `Bool` `if` + 纯结构递归 `powTwo`，`73/73` `#print axioms` = `[]`）、零 `MARKET_WORDS`、零本机路径泄漏；
   - 迁入 `v1.0` `formal/Dao/Core/ScaleUnit.lean`（Rank 0 `Init`-only）时，仅需将 `import` 指向 `Dao.Core.*` 并将本卷保留以匹配任务契约的 4 个下划线定理名（`zi_coherence_iff_lu_no_split` → `ziCoherenceIffLuNoSplit`、`lu_split_breaks_macro_zi` → `luSplitBreaksMacroZi`、`zi_compose_emerges_macro_zi` → `ziComposeEmergesMacroZi`、`macro_zi_bounded_rehearsal_section` → `macroZiBoundedRehearsalSection`）机械转为 `camelCase`（其余 80 项声明已全部采用零下划线 `camelCase`/`PascalCase`！）。

### 4.2 `WenLi/ScaleUnit.lean` 全量 84 项声明精确行号与 `[]` 公理核验总表

单文件编译与全声明公理审计命令（在工作树根目录执行，零修改 `WenLi.lean` / `check_wen_li.py`）：
- 编译命令：`lean -DwarningAsError=true -o <tmp>/WenLi/ScaleUnit.olean experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/ScaleUnit.lean`（`-j1`，`0` 警告，`0` 输出）
- 公理审计结果：**`27` `theorem` + `46` `def` + `11` `structure/inductive` = `84` 项公开声明；全部 `73/73` 可审计值与定理 `#print axioms` 输出 `does not depend on any axioms`（`[]`）**。

| 节次 | 行号 | 种类 | 声明标识符（`WenLi.*`） | 公理账本 |
| :--- | :---: | :---: | :--- | :---: |
| **§1 `Zi` 本体与 Zeno 边界** | `L78` | `structure` | `ZiModularChannels` | `—` (type) |
| | `L86` | `def` | `ZiWriteIsolated` | `[]` |
| | `L99` | `structure` | `Zi` | `—` (type) |
| | `L117` | `def` | `Zi.stepRel` | `[]` |
| | `L123` | `def` | `Zi.ViableBasin` | `[]` |
| | `L129` | `def` | `Zi.HasHeadroom` | `[]` |
| | `L136` | `def` | `ZiRetentive` | `[]` |
| | `L144` | `theorem` | `ziViableBasinKeepsFloor` | `[]` |
| | `L153` | `theorem` | `ziRetentiveReplenishPreservesFloor` | `[]` |
| | `L210` | `theorem` | `ziDiscreteUnfedExhausts` | `[]` |
| | `L267` | `theorem` | `ziArchimedeanUniformStepExhausts` | `[]` |
| | `L291` | `def` | `powTwo` | `[]` |
| | `L311` | `structure` | `DyadicNonneg` | `—` (type) |
| | `L316–L329` | `def` (×4) | `dyadicLe`, `dyadicPos`, `dyadicAdd`, `dyadicEqVal` | `[]` |
| | `L351` | `theorem` | `zenoDyadicDrawInfiniteRunWitness` | `[]` |
| **§2 `子↔缕` 与纵向嵌套原像** | `L370` | `def` | `ZiMacroCoherent` | `[]` |
| | `L380` | `def` | `LuTearFree` | `[]` |
| | `L392` | `theorem` | `zi_coherence_iff_lu_no_split` | `[]` |
| | `L417` | `theorem` | `lu_split_breaks_macro_zi` | `[]` |
| | `L437` | `def` | `hiddenDrainDemoZi` | `[]` |
| | `L457` | `theorem` | `hiddenDrainSplitsLuWitness` | `[]` |
| | `L484–L489` | `def` (×2) | `compView`, `lowerRefinesCompView` | `[]` |
| | `L498` | `theorem` | `nestedPreimageFactorization` | `[]` |
| | `L513` | `theorem` | `lowerFateSplitUnshieldable` | `[]` |
| | `L526` | `theorem` | `mesoSplitInducesMacroSplit` | `[]` |
| | `L549` / `L558` | `def` / `theorem` | `pushforwardPred` / `staticShieldingIffTwoLevelClosed` | `[]` |
| | `L585` / `L605` | `def` / `theorem` | `dynamicXiangVerticalComp` / `verticalShieldedVsLeakedSplitWitness` | `[]` |
| **§3 跨尺度自同态涌现与三败例** | `L645` | `structure` | `CoupledZiWeb` | `—` (type) |
| | `L669–L724` | `def` (×5) | `CoupledZiWeb.{pooledStorage, pooledSupply, pooledDraw, pooledFloor, toMacroZi}` | `[]` |
| | `L754` | `theorem` | `coupledZiWebMacroRetentive` | `[]` |
| | `L780` | `theorem` | `zi_compose_emerges_macro_zi` | `[]` |
| | `L827–L865` | `def` (×3) | `baseMicroZi`, `stageOneWeb`, `stageTwoWeb` | `[]` |
| | `L892` | `theorem` | `ziVerticalTwoStageIteration` | `[]` |
| | `L937` / `L961` | `def` / `theorem` | `brokenPillarOneWeb` / `pillarOneSplitDefeatsMacroZi` | `[]` |
| | `L991` / `L1020` | `def` / `theorem` | `brokenPillarTwoWeb` / `pillarTwoDrainDefeatsMacroZi` | `[]` |
| | `L1053` / `L1077` | `def` / `theorem` | `brokenPillarThreeWeb` / `pillarThreeTwistDefeatsMacroZi` | `[]` |
| **§4 内生 `临` 与 `名` (M1–M5)** | `L1100–L1114` | `type` (×3) | `CalibratedGuardEntry`, `RehearsalFrame`, `AmbiguityPool` | `—` (type) |
| | `L1119–L1173` | `def` (×5) | `ambPure`, `ambBind`, `adjudicateAmbiguity`, `totalRehearsalDraw`, `activeBranchSlots` | `[]` |
| | `L1179` / `L1193` | `structure` / `def` | `LinSection` / `LinWithinHeadroom` | `—` / `[]` |
| | `L1250` | `theorem` | `linHeadroomBoundsRehearsalDepth` **(M1a)** | `[]` |
| | `L1281` | `theorem` | `linCrowdingBoundsBranchWidth` **(M1b)** | `[]` |
| | `L1304–L1328` | `def` (×4) | `forkJoinTaint`, `joinModeEffect`, `enterRehearsal`, `rollbackRehearsal` | `[]` |
| | `L1389` | `theorem` | `linRollbackPreservesViabilityAndForkHygiene` **(M2)** | `[]` |
| | `L1453–L1476` | `def` (×3) | `enterTemporaryLens`, `exitTemporaryLens`, `shiftWorldHorizon` | `[]` |
| | `L1493` | `theorem` | `linTemporaryLensVsPermanentShift` **(M3)** | `[]` |
| | `L1533` | `theorem` | `ambiguityOverflowAbsorbingAndSound` **(M4)** | `[]` |
| | `L1562–L1597` | `type`/`def` (×5) | `QiBijection`, `StructMingCondensation`, `rolloutMicro`, `rolloutCode`, `CalibratedMingCondensation` | `—` / `[]` |
| | `L1603` | `theorem` | `structMingTracksMacroXiang` **(M5a)** | `[]` |
| | `L1627` | `theorem` | `calibratedMingShiftReopensQueZeroS1Harm` **(M5b)** | `[]` |
| | `L1654–L1688` | `def` (×3) | `inhabitedHostMacroZi`, `inhabitedLinSection`, `inhabitedStructMing` | `[]` |
| | `L1700` | `theorem` | `macro_zi_bounded_rehearsal_section` **(总成)** | `[]` |

---

## 五、诚实认识论边界清单（`[proved]` vs `[conditional]` vs `[open]`）

1. **已由零公理机器严格证成（`[proved]`）：**
   - 在四律（`境·衡·迭·格`）内部无需任何第五公理轴即可完整定义跨尺度算子单元 `Zi`（`子`），且 `CoupledZiWeb.toMacroZi` 严格保持 `Zi` 类型自同态，可沿 `上下` 位格任意多阶复合迭代（`ziVerticalTwoStageIteration`）；
   - `子 ↔ 缕` 双向对偶（`zi_coherence_iff_lu_no_split`）、暗耗破纤击穿宏观证书（`lu_split_breaks_macro_zi`）、跨层嵌套原像不交并分解及下层裂纤“屏蔽 vs 向上泄漏”的充要分离见证；
   - `P1 断缕`、`P2 竭`、`P3 阻` 三类反例对大 `子` 涌现的独立否证，以及离散 `Nat` / 一致步耗 $\delta$ 枯竭定理与二进有理数 Zeno $2^{-(t+1)}$ 无穷运行反例的精确分界；
   - 大 `子` 运行截面 `LinSection`（`临`）的 `P2×P3` 容量上界（M1）、回滚保稳与 `S3/U` 假言卫生律（M2）、`以` 临时镜与 `移境` 分离（M3）、`AMBIGUITY_OVERFLOW` 吸收健全性（M4）及内生子单元 `名` 的 `S1/S2` 双轨隔离凝结（M5）。
2. **依赖经验与物理前提的条件性桥接（`[conditional]`）：**
   - 真实物理、生态或人工神经网络系统在何时近似满足 `ZiWriteIsolated` 模块化通道写隔离、何时具有大于 `1` 的有效储备余裕或满足 `shieldedNext` 的快慢尺度弛豫屏蔽，取决于具体物理基材的耦合常数与耗散速率，必须通过预注册实验在现场去 `验`（[`AGENTS.md`](../../../AGENTS.md) 规则 2）。
3. **严禁越界宣称的真正开放前沿（`[open]`）：**
   - **生物与神经自组织发生学 `[open]`**：`zi_compose_emerges_macro_zi` 证明的是*“若微 `子` 网络满足 `P1–P4` 相合条件，则必涌现持存之大 `子`”*（条件充分性与三柱缺一不可的必要性反例），**并未从前生命化学动力学或随机神经可塑性第一性推导出：前生命分子汤如何自发跨越自由能壁垒组装出第一枚自催化细胞 `子`，或皮层神经元群如何在非平稳未知噪声（破缕归因两难）下自发演化出全局协调的心智大 `子` 与主观现象体验（qualia）**。这些依然是跨学科科学的真正开放问题。
   - **双不推硬界永久有效**：哪怕一枚大 `子` 完美通过 `ScaleUnit.lean` 全部形式校验，有限运行前缀永不担保未来第 $T+1$ 步不发生未知移境（**`验 ⊭`**），且大 `子` 的自维与内生 `临/名` 能力本身对价值取向保持参数独立（**`独 ⊭`**）——将能力用于护持多元共生（[`THEWAY.md`](../../../THEWAY.md) `生生`）还是滑向掠夺性自锁，永远是活主体不可推卸的公开立向。
