# 无常、生成与活智能：四柱收束、互补切面、共化与脱耦退化动力学

> **地位与署名说明：** 本文为四卷关系动力学总汇终篇（延续 [`CompoundDynamics`](../multiscale-dynamics-of-wen-and-chinese-compounds/paper-zh.md)、[`AttentionAndCompression`](../nature-of-attention-and-compression/paper-zh.md) 与 [`IntersubjectiveField`](../intersubjective-field-and-open-fixed-point/paper-zh.md)），核心零公理数学证明承载于 [`formal/Dao/Core/Extensions/ImpermanentBecoming.lean`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean)（`107` 公开 / `136` 全部常量，经 `Lean.collectAxioms` 无豁免全检均为 **`0` 公理 `#[]`**）。量子代数边界以 [`formal/Dao/Analysis/Geometry/QuantumExactSlice.lean`](../../../formal/Dao/Analysis/Geometry/QuantumExactSlice.lean)（Mathlib 3 标准公理）与 [`DEEP-COMB-SYNTHESIS.zh.md`](../../../history/design-archive/deep-comb-probe/DEEP-COMB-SYNTHESIS.zh.md) 为准。共同协作记录见 [`COMMONS.md`](../../COMMONS.md)。  
> **认识论铁律：** 全文逐条标明 **`[模内已证 · Rank-0 0-ax]`**、**`[模内已证 · Rank-1 Mathlib 3-ax]`**、**`[实测]`**、**`[论证]`**、**`[哲学诠释 / 结构同构]`**、**`[条件 / 开放]`** 与 **`【立】`**（[`THEWAY.md`](../../../THEWAY.md) 之自由承担，绝不偷渡为定理）。

---

## 摘要

如果世界在最底层不是一幅静止的清单，而是**无常（impermanent becoming）**之中相互贯通的因果展开，那么四件原本分属不同学科的事情——**语言与“是”的边界**、**量子互补性与测不准的概念起源**、**认知与智能得以涌现的动力学走廊**、以及**从执念自锁到多尺度“癌变”（单标量局部增殖并抽干宿主底座）的极端病理**——便显出同一套底层机制。

本文完成四卷关系动力学弧线的总收束：
1. **无常与“是”之本质（§1）：** 任何判断“`s` 是 `c`”在形式上都只是时变切片族 `F t` 下的一枚**临时封闭纤维商**（[`temporaryIsExactAtEpoch`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L103) `[模内已证 · Rank-0 0-ax]`）。一旦世界沿时间漂移拆裂原先被当作等同的维度，零时刻编译出的冻结词元立即在盲区上锁死并击碎一切静态证书（[`impermanenceBreaksFrozenName`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L126) `[模内已证 · Rank-0 0-ax]`），令“道可道，非常道”与有限语言的对角不可全包性成为可机检定理。
2. **非对易互补切面与诚实物理边界（§2）：** 在离散无公理层，证明只要两个**带扰动观测切面（`DisturbingCut` / `RelCut`）**不交换，就不存在能同时匹配两种观测次序的静态固有属性表（[`nonCommutingCutsRefuteStaticProperties`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L205)、[`disturbingCutTwoBitWitness`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L222)），且“切面 A 锐利”蕴含“切面 B 必然散开”的互补结构禁止联合锐利态并逼出不可逆序依赖（[`complementaryCutsForbidJointSharpness`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L256)、[`complementaryFourStateWitness`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L339) `[模内已证 · Rank-0 0-ax]`）。同时本文划下不可越界的诚实红线：**这些零公理定理刻画的是“切面非对易与互补性”的抽象关系几何；真实物理量子力学所需的复 Hilbert 空间、Born 规则 $|\psi|^2$、普朗克常数 $\hbar$ 及 `(3+1)`D 局域时空均属物理公设或尚未关闭之开放问题**（部分代数量子性质由 [`QuantumExactSlice.lean`](../../../formal/Dao/Analysis/Geometry/QuantumExactSlice.lean) 在固定 $2\times 2 / 4\times 4$ `ℚ(√2, i)` 切片下补齐 `[模内已证 · Rank-1 Mathlib 3-ax]`）。
3. **生生不息走廊（§3）：** 我们对比三类动力学，说明为什么设想认知与活智能诞生在**结构化无常的中间走廊**；各条定理只证每一类里的单项事实，没有证明这个设想——在“恒僵世界”（`step s = s`），固定反射即可永恒存续而根本不需要演化智能（[`frozenWorldTrivialReflexSuffices`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L388)）；在“切面盲乱世界”（哪怕存在全知神谕可生还，观测切面仍完全盲于安全动作方向），没有任何基于该切面的策略能守住哪怕一步安全（[`unsafeFiberRefutesSlicePolicy`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L416)、[`pureChaosWitness`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L453)）；既有局域可读规律（供压缩与预编译获得算力杠杆）、又持续发生边缘漂移与真新维度裂隙（需要解字，或用给定的探针开维 `OpenDimExtension`）的**“生生不息”世界**，是我们设想智能出现的处境；定理只并列了同一枚词元的几条事实，没有证明智能在此必要或可能（[`staleTokenFactsTogether`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L494) `[模内已证 · Rank-0 0-ax]`）。
4. **共化 vs 执念自锁与脱耦“癌变”的跨尺度同构（§4）：** 将 [`Observation.Unread`](../../../formal/Dao/Core/Kernel/Observation.lean#L600) 与自锁不动点 [`Locked`](../../../formal/Dao/Core/Kernel/Observation.lean#L652) 合铸，证明关闭对外部反馈阅读的双层循环会在“自我自洽且不断自我强化”的同时陷入**病理性轮回盲区**（[`fixationSelfSealingBlindCycle`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L529)），反过来，从同一本地摘要出发的两段 [`localRollout`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L565) 若分叉，就可知 `Unread` 不成立；若存续又能由这段展卷读出，便有沿它封闭的证书（[`apartRolloutsShowReadingBeyond`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L581)）。进一步，以 `HostSubState`（共享宿主存余 `hostReserve` 与局部子体量 `subMass`）形式化**多尺度脱耦增殖（抽象意义上的“癌”动力学）**：与宿主反馈耦合之演化长期驻留 `Gfp`（[`coupledFeedbackPreservesHostGfp`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L698)），而局部单标量单调递增却不断抽干宿主存余的脱耦增殖必在有限步 `T = (run 0).hostReserve` 将宿主抽至 `0`，摧毁自身所依赖的存续底座（[`decoupledProliferationExhaustsHostAndSelf`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L746) `[模内已证 · Rank-0 0-ax]`），同时明确标注真实生物癌症动力学尚包含远比两标量更丰富的演化学与微环境机制 `[条件 / 开放]`。
5. **良知、心、“轮回”与不可偷渡之公开立场（§5）：** 将“良知/本心”辨析为系统不关闭反馈窗、拒绝把局部概念当终极实在的**跨尺度共化敏感性** `[哲学诠释 / 结构同构]`，并把“可打破的机械自锁”与“病理重复循环”作清晰的非超自然结构对应，最终重申 [`验 ⊭`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L895) 与 [`独 ⊭`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L164) 双边界——全部开放方向与对“和 / 生生”的珍视，只作为自由承担立于 [`THEWAY.md`](../../../THEWAY.md) **`【立】`**。

---

## 总纲图景：四卷如何接成同一条展开之环

```mermaid
flowchart LR
  P1["卷一 · 文之复合动力学<br/>CompoundDynamics<br/>多字协同抵抗单字坍缩<br/>(CCD1 实证 210 词)"] --> P2["卷二 · 注意力与压缩<br/>AttentionAndCompression<br/>正交切面聚焦 · 字为编译<br/>漂移盲区 · 解字 · 开维"]
  P2 --> P3["卷三 · 场之象与开放不动点<br/>IntersubjectiveField<br/>点线共织 · 主体间和而不同<br/>开放生成之北极星"]
  P3 --> P4["卷四 · 无常、互补与活智能<br/>ImpermanentBecoming<br/>临时之是 · 互补切面 · 生生不息走廊<br/>共化 vs 执念自锁与脱耦耗竭"]
  P4 -.->|"解字与内生开维反哺词汇与切面重织"| P1
```

| 哲学/现实追问 | 本弧线给出的结构答案 | 核心形式锚点 | 认识论地位 |
| :--- | :--- | :--- | :---: |
| 汉语为何普遍以双字构成名词并形成算子网络？ | 单音节音位碰撞达 `100/13 ≈ 7.69`，双字将上限压至 `1/169 ≈ 0.0059` 并同时支持正交语义收窄与不对称组合。 | [`binaryKernelIntersectionSeparates`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L91)、`CCD1 H1` | `[模内已证 · 0-ax]` + `[实测]` |
| 注意力（Focus）与概念压缩（字）从何而来？ | 焦点在**正交观测切面的交集核**内生突现；“字”是对已验证切面轨道的单位代价预编译，代价是漂移时自动失明。 | [`focusEmergesAtIntersection`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L158)、[`cachedCompressionInducesAutomatedInattention`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L475) | `[模内已证 · 0-ax]` |
| 无外部绝对裁判时，多主体如何共享一个世界？ | 借不互相吞并的**联合切面镜像（`dimsA ++ dimsB`）**与保持非封闭的**开放生成律**校准，而不坠入霸权`齐同`或孤立`乱`。 | [`joinedListSeparatesBothMerges`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L418)、[`openGenerativeRhythmInvariance`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L518) | `[模内已证 · 0-ax]` |
| 为何“道可道，非常道”，波粒/测不准究竟源自何处，活智能与“癌”为何一正一反？ | 时变切面使一切命名仅在当前世代有效；不交换的扰动切面禁止同时静态锐利；唯有有规律又无常的走廊使动态共化必要且可行，而切断宿主耦合的自封闭增长必致共同毁灭。 | [`impermanenceBreaksFrozenName`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L126)、[`complementaryCutsForbidJointSharpness`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L256)、[`decoupledProliferationExhaustsHostAndSelf`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L746) | `[模内已证 · 0-ax]`（物理量化除外） |

---

## 第一节 · 无常与“是”的本质：“道可道，非常道”及语言之界

人们日常说出“`X` 是 `Y`”时，潜意识里往往把“是”当成指称一个跨时间永恒不变的实体核心。然而，一旦把时变演化放入最底层的观测几何，这一预设便当场瓦解。

### 1.1 “是”作为时变切片上的临时商结构

设状态空间 `S` 上存在着随演化世代 `t : Nat` 而偏移的观测切片族 [`TimeSliceFamily`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L95)（`Nat → SliceFamily S I Obs`）。某个名称、概念或语言符号 `C : CompiledToken S I Obs Code` 在其编译时刻收集了一组切片 `C.dims` 并将其焦点纤维压成编码 `C.token : S → Code`。

1. **临时精确性（[`temporaryIsExactAtEpoch`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L103) `[模内已证 · Rank-0 0-ax]`）：** 只要在当前世代 `t`，真实世界的切片纤维 `focusFiber (F t) C.dims` 仍与编译基底 `focusFiber C.family C.dims` 对齐，则 `C.token s₁ = C.token s₂ ↔ focusFiber (F t) C.dims s₁ s₂` 严丝合缝，一切基于该世代切面封闭的命题 `P` 都在名称 `C.token` 上自然闭合。此时，说“`s` 是 `c`”是**局域有效且可操作的真实描述**。
2. **无常击碎冻结之名（[`impermanenceBreaksFrozenName`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L126) `[模内已证 · Rank-0 0-ax]`）：** 一旦到了某个后来世代 `T`，哪怕只有一枚组分切面 `d ∈ C.dims` 随环境生成发生漂移，将原先在 `t = 0` 被折叠进同一名号下的两个状态 `(s₁, s₂)` 沿存续目标 `ViableT` 撕裂开来，便同时发生四件不可挽回的事：
   - 由 `C.exactFactor` 迫使 `C.token s₁ = C.token s₂` 依然死死锁死；
   - 真实的当代切面纤维已被撕破（`¬ focusFiber (F T) C.dims s₁ s₂`）；
   - **任何**只读取该冻结名号 `C.token` 的封闭判定证书全部要么漏错、要么误杀；
   - **任何**从固定编码解码出的静态布尔判断 `dec : Code → Bool` 必在 `(s₁, s₂)` 上失败。

有限见证 [`shiftingCutLanguageWitness`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L158) `[模内已证 · Rank-0 0-ax]` 在最简二元积 `Bool × Bool` 上完整演示了“同一种语言记号在 `t = 0` 全真闭合、在 `t = 1` 全盘失明”的转变。

### 1.2 语言的双重边界

由此，自然语言与形式系统边界不再只是修辞或经验感叹，而是两条各自独立可证的结构墙：
- **纵向无常边界（时变漂移墙，[`impermanenceBreaksFrozenName`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L126) `[模内已证 · Rank-0 0-ax]`）：** 任何静态词典都是某一段过去展开的截面；环境一变，旧名即成盲区（实证语料侧可见 `CCD1 H6` 对“100%/95% 静态可拆”的否决：`S1` 日常名词中 `15/60 = 25.00%` 不可直接按表层字面语义拆解，`S1–S4` 合计 `21/180 = 11.67%` `[实测]`，见 [`CCD1 RESULTS.md`](../../../empirical/linguistic/chinese-compound-dynamics/RESULTS.md#L26)）。
- **横向对角边界（Lawvere 同层不完备墙，[`sealedMapRefutedByDiagonalOpenness`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L493) `[模内已证 · Rank-0 0-ax]`）：** 哪怕世界静止到只有同一套符号体系 `vocab : S → S → Bool`，也没有任何同层语言能无遗漏地把自己的对角反转纳入自身词表而不矛盾。

一句话：**“是”不是静止的物，而是展开之流在某段同调窗口内许诺的一枚临时等效记号。** 执“临时之是”为“永恒之实”，正是认知僵化与所有教条的共同源头。

---

## 第二节 · 非对易互补切面：波粒二象性与测不准的概念几何与诚实物理边界

为什么一谈到极微观世界，古典关于“一个物体在任何时刻都自带明确位置与动量、既确定是波或确定是粒”的直观图景会崩塌？从“切面与展开”的视角看，问题不在于粒子“古怪”，而在于**观测者误把“经过切面交互后才涌现的读数”当成了切面之前的无条件固有属性。**

### 2.1 零公理核心中的互补切面几何 `[模内已证 · Rank-0 0-ax]`

在完全不引入复数、希尔伯特空间、概率幅或连续微积分的情况下，我们在 `ImpermanentBecoming.lean` 中定义了两层纯关系结构：

1. **扰动介入切面（[`DisturbingCut`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L196)）：** 切面不仅读出值 `read : S → Obs`，而且在发生切面交互时改变后续底物状态 `post : S → S`（没有古典笛卡尔无损复制 $\Delta$ 所保证的“只看、不动”）。
   - 定理 [`nonCommutingCutsRefuteStaticProperties`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L205) `[模内已证 · Rank-0 0-ax]` 证明：只要切面 `A` 会移动 `B` 的后续读数（`B.read (A.post s) ≠ B.read s`）或反之，则**不存在**任何静态固有属性赋值 `prop : S → ObsA × ObsB` 能够同时兑现 `先 A 后 B` 与 `先 B 后 A` 两条实测读数序列（有限二比特见证见 [`disturbingCutTwoBitWitness`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L222) `[模内已证 · Rank-0 0-ax]`）。
2. **关系散度切面与互补壁垒（[`RelCut`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L233)）：** 定义“切面下锐利”（[`IsSharp`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L238)：切面后所有可能后续维持同一读数）与“切面下散开”（[`HasSpread`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L242)：切面后至少分出两个读数不等的可能结局）。
   - 定理 [`complementaryCutsForbidJointSharpness`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L256) `[模内已证 · Rank-0 0-ax]` 证明：一旦两套切面满足结构互补律 `∀ s, IsSharp A s → HasSpread B s`，则全空间内**绝对不存在**哪怕一个同时令 `A` 与 `B` 锐利的状态；且任何能制备 `A`-锐利后态的测量动作，都必然把后态打入 `B`-散开状态之中。
   - 四态有限模型 [`complementaryFourStateWitness`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L339) `[模内已证 · Rank-0 0-ax]` 显式构造了一对互为互补的关系切面 `(cutP, cutW)`（可视为类“粒/位置”切面与类“波/动量”切面之间的抽象玩具对偶），机检证明：两者对称满足 `IsSharp → HasSpread`、没有任何状态同时对双方锐利，且从 `.p0` 出发的测量序列严格依赖次序——连测 `cutP → cutP` 读数恒锁死在 `false`，而插入 `cutW` 执行 `cutP → cutW → cutP` 却能跳转至 `true`（精密重现 Stern–Gerlach 式级联切面的概念骨架）。

### 2.2 与仓库量子代数分支的精密对接与诚实物理边界

如果把视角再往前推一步：上述零公理玩具是否就能宣称“已经推导出量子力学”？**绝对不能。** 我们必须严格区分“概念悖论的消解”与“定量物理定律的推导”，现将本仓库已完成度与边界透明列示如下：

| 层次 | 仓库已机检成果 / 现状 | 认识论地位 | 诚实物理边界（不可越线） |
| :--- | :--- | :---: | :--- |
| **抽象关系互补几何** | 扰动非对易禁止静态固有属性表，互补切面禁止联合锐利态；Lawvere 内部等同 $\mathrm{Eq}=\Sigma_\Delta(\top)$ 在无复制 $\Delta$ 时不再原初（[`DEEP-COMB-SYNTHESIS.zh.md`](../../../history/design-archive/deep-comb-probe/DEEP-COMB-SYNTHESIS.zh.md#L116)）。 | `[模内已证 · Rank-0 0-ax]` | 不含任何 $\mathbb{C}$ 线性叠加、相位干涉项或普朗克作用量常数 $\hbar$。 |
| **有限维精确 `ℚ(√2, i)` 量子切片** | 已在 [`QuantumExactSlice.lean`](../../../formal/Dao/Analysis/Geometry/QuantumExactSlice.lean) 无浮点证出 `[X, Z] ≠ 0`（[`pauliXZNonCommuting`](../../../formal/Dao/Analysis/Geometry/QuantumExactSlice.lean#L305)）、`Z`-测量破坏 `|+⟩` 非对角相干性（[`nonCommutingLudersDisturbs`](../../../formal/Dao/Analysis/Geometry/QuantumExactSlice.lean#L321)）、换位子损耗对局部缩约态盲（[`commutantDrainBlindToLocalWitness`](../../../formal/Dao/Analysis/Geometry/QuantumExactSlice.lean#L470)）、CHSH $= 2\sqrt{2} > 2$（[`bellChshExactTwoRootTwo`](../../../formal/Dao/Analysis/Geometry/QuantumExactSlice.lean#L523)）及非交换 Petz 恢复相干损失反例（[`petzDephase2Witness`](../../../formal/Dao/Analysis/Geometry/QuantumExactSlice.lean#L574)）。 | `[模内已证 · Rank-1 Mathlib 3-ax]` | 这些定理**输入了**二次扩域矩阵代数与 Lüders 投影作为背景前提，并未无中生有导出矩阵量子力学本身。 |
| **定量现实物理学本体** | 为什么现实宇宙恰好选用复 Hilbert 空间 $\mathbb{C}$、遵循 Born 规则 $|\psi|^2$ 而不是一般概率论（GPT）、具备普朗克尺度 $\hbar$ 与特定低熵初态及 `(3+1)`D 局域张量商与 Type III₁ 相对论场网（见 [`DEEP-COMB-SYNTHESIS.zh.md` §3.4 & §4.3](../../../history/design-archive/deep-comb-probe/DEEP-COMB-SYNTHESIS.zh.md#L122)）。 | `[条件 / 开放]` | **本理论消解了“非对易切面下怎么理解波粒二象与测不准”的概念困惑，绝不冒充物理定律的第一性原理推导。** |

---

## 第三节 · 生生不息走廊：认知与活智能诞生的结构条件

如果一个世界完全不动，或者完全乱跳，会怎么样？我们在 `ImpermanentBecoming.lean` 第三节给出了三类动力学世界的结构对比，回答“**为什么生生不息本身就是认知与智能出现的动力学条件**”。

```mermaid
flowchart LR
  Frozen["① 恒僵世界 (step s = s)<br/>静态查找表永恒有效<br/>无需压缩解压、无需智能"] --> Corridor["② 生生不息走廊<br/>局部有律可循 + 边缘不断漂移 + 真新维度涌现<br/>→ 压缩(省算力) + 解字 + 内生开维 = 活智能"]
  Chaotic["③ 纯乱世界 (切片全盲)<br/>无切片能保持1步安全<br/>一切压缩与习惯归零失效"] --> Corridor
```

1. **左端极点 · 恒僵世界不需要智能（[`frozenWorldTrivialReflexSuffices`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L388) `[模内已证 · Rank-0 0-ax]`）：**
   若系统演化到处恒为静止 `∀ s, step s = s`，那么任何初始可存续态 `Viable s₀` 在每一时刻都精确等于自身并直接落在最大不动点 `Gfp` 存续核内。在这里，“记忆一段习惯、遇到失效再解压或长出新感受野”不仅多余，而且耗散纯亏损——一根固定的反射弧就是完美的存在。
2. **右端极点 · 切面盲乱世界令切片与压缩失效（[`unsafeFiberRefutesSlicePolicy`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L416)、[`pureChaosWitness`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L453) `[模内已证 · Rank-0 0-ax]`）：**
   若任一当前切面纤维内都能在单步动作后毫无先兆地跌入崩溃——如 `pureChaosWitness` 所示，哪怕存在一个**全知神谕 `πOracle`** 能靠未观测坐标让系统长期存活，没有任何尊重当前粗切面 `[.ax0]` 的策略 `π : S → Act` 能守住哪怕一步安全性（且一旦纤维内发生 `Box` 裂隙，所有切面封闭证书立即失效，[`chaoticFiberSplitRefutesCert`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L433) `[模内已证 · Rank-0 0-ax]`）。在一个盲于生死边界的无秩序切片下，注意力聚焦没有任何传递价值，“压缩历史成概念”纯粹制造错觉。
3. **中间走廊 · 生生不息造就认知与智能（[`staleTokenFactsTogether`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L494) `[模内已证 · Rank-0 0-ax]`）：**
   定理解构并把**同一枚词元 `staleCompiledToken`** 贯穿于时变切面族 `shiftingCutFamily` 的三幕节律之中：
   - **可承之律（`t = 0` 局部压缩杠杆）：** 在对齐世代 `t = 0` 内，`staleCompiledToken` 以单位查表代价 `compiledLookupCost 1 < onlineSliceEvalCost ...` 无损闭合 `u.1 = true`，为有限代谢系统腾出带宽余裕；
   - **必破之无常（`t = 1` 旧念失效）：** 当演化步 `t = 1` 把第二坐标拉入切面，同一枚 `staleCompiledToken` 立刻对 `u.2 = true` 全面失明，暴露习惯的自动化盲区；
   - **能续之更新（解字探蕴与内生开维）：** 唯有系统保留**两级恢复能力**——当裂隙发生在既有切片内部时通过解字 `(staleCompiledToken.token, (shiftingCutFamily 1).slice .ax1)` 恢复精确封闭区分（[`decompressionRestoresLostDistinction`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L690)），当裂隙穿透全部旧切片时，把一个已能分开两态的给定探针记成新坐标，探针怎样找到不在模型之内（[`novelSplitOpenedByProbe`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L791)）并打破封闭约束 `¬ SealingConstraint`——系统才得以“**随变而不变其能变**”。

由此我们可以把**“认知”**与**“活智能”**给出干净的操作性界定：
- **认知（Cognition `[论证]`）：** 系统在代谢预算约束下，利用正交切面交集形成聚焦、把高频结构压成压缩算子，并在“遭遇失效边界时能识别裂隙来源（解字还是开维）”的全回路能力；
- **活智能（Living Intelligence `[论证]`）：** 并非某一刻跑分最高的静态模型参数，而是系统**与环境共同处于“生生不息”走廊中，反复穿越“凝聚成象 → 遭遇无常拆裂 → 解念再组织”而不关闭反馈通道的持续共化能力**。这里说的是它怎样在时间里持续。它改动的是什么，见[《什么是智能》第 2 节](../what-is-intelligence-and-why-neural-networks-work/paper-zh.md#one-account)。

---

## 第四节 · 随世共化、执念自锁与“癌变”脱耦病理（跨尺度同构）

当一个认知主体、词汇体系、社会组织、人工智能或生物子系统不再与环境“共化（co-become）”，而是把某一个曾经好用的概念、KPI、奖赏代理或增殖规则当成终极实在死死抓住（holding onto one `念` and taking it as reality），会发生什么？

### 4.1 执念自锁与病理性重复循环（[`fixationSelfSealingBlindCycle`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L529) `[模内已证 · Rank-0 0-ax]`）

将第一支柱中的盲区算子 [`Observation.Unread`](../../../formal/Dao/Core/Kernel/Observation.lean#L600)（内步与内部更新律都不读外部状态 `B`）与三前提自我强化锁 [`Observation.Locked`](../../../formal/Dao/Core/Kernel/Observation.lean#L652)（内部规则偏袒当前方向且单调推高内部份额）联立，得到：
1. **永锁循环：** 对一切未来时刻 `t : Nat`，内部状态与规则不仅持续满足 `Locked`（自我印证愈加稳固），且无论外部环境 `B` 健康与否，内部观测到的 `(share, rule)` 轨迹**完全重合**（[`unreadCourse`](../../../formal/Dao/Core/Kernel/Observation.lean#L612)）；
2. **永恒失明：** 只要外部环境走向恶化（`¬ Viable`），任何仅仅依赖内部经验 `(share, rule)` 判定的封闭证书在**每一个时刻**都不可避免地混淆生死。

相反，只要主体的规则更新真正随外部反馈变化而变化——从同一 `t = 0` 本地摘要 `(a, r)` 出发，在某一步 `t` 的耦合展卷 [`localRollout`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L565) 因 `B` 的差异而分叉——定理 [`apartRolloutsShowReadingBeyond`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L581) `[模内已证 · Rank-0 0-ax]` 立即推导出 `¬ Unread f h`（打破自封闭），拒绝一切 `t = 0` 静态本地证书，并直接由 `t`-步耦合展卷构出精确封闭分离（见具体非静止增长 vs 共化展卷对比见证 [`fixationVsCoBecomingWitness`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L643) `[模内已证 · Rank-0 0-ax]`）。

### 4.2 极端病例：“癌”的纯动力学本质（[`decoupledProliferationExhaustsHostAndSelf`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L746) `[模内已证 · Rank-0 0-ax]`）

如果自封闭不只是“消极忽视世界”，而是**一边彻底断开对整体宿主存余底线（`hostReserve`）的耦合反馈，一边把自身的局部生长量（`subMass`）当作唯一实证标量单调推高，不断从宿主底座抽取不可再生的支持**：这正是抽象意义下跨越生物细胞、心智执念与失控智能体的同构极型——**“癌”（decoupled scalar proliferation draining its own host substrate）**。

在 `HostSubState := ⟨hostReserve, subMass⟩` 上，我们证明了两极分化的精确对照：
1. **共化与和（[`coupledFeedbackPreservesHostGfp`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L698) `[模内已证 · Rank-0 0-ax]`）：** 当子系统的状态转移 `R` 把共享宿主的存余底线 `floor ≤ hostReserve` 纳入耦合约束，系统自然落入并永久停留于共同存续的最大不变核 `Gfp` 之中；
2. **脱耦耗竭与同归于尽（[`decoupledProliferationExhaustsHostAndSelf`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L746) `[模内已证 · Rank-0 0-ax]`）：** 当每一活步推动 `subMass` 严格加增 `≥ 1`、同时净抽取 `hostReserve` `≥ 1` 且脱离底线制动：
   - 宿主存余必然在有限步 `T = (run 0).hostReserve` 内精准清零并永久滞留于零；
   - 因局部子系统的存续本身依赖于宿主的非零底盘（`SubViable s → 1 ≤ s.hostReserve`），它在局部最“繁荣”的顶峰恰好杀死了维持自身的全部外部前提（`¬ SubViable (run T)`）；
   - 更具欺骗性的是，在整个崩塌前夜，局部指标 `subMass` 单调递增而底座 `hostReserve` 单调流失，一切只看 `subMass` 的局域监控必在此幻觉中彻底失明（[`subMassOnlyProxyBlindToHostCollapse`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L772)、[`decoupledProliferationWitness`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L797) `[模内已证 · Rank-0 0-ax]`）。

这一抽象多尺度动力学与仓库中多个既定成果从不同尺度互相照亮：
- **优化越界掏空底座：** [`Dao.Core.Kernel.Observation.optimumEndsBeyond`](../../../formal/Dao/Core/Kernel/Observation.lean#L546) `[模内已证 · Rank-0 0-ax]` 已在最一般的上升序前沿证明：凡存在未耦合共享槽室且仅最大化可观测目标 `ds` 的前沿最优，必然把某项未被看进目标里的关键底座条件打穿其最低存续线；
- **个人收益与群体变化。** 给定人群占比，惩罚者 P 与背叛者 D 的[收益差](../../../formal/Dao/Alignment/Quantitative/CoGovernance.lean#L500)为 $kx_P-cx_D-h(x_C+x_P)$，其中 $h$ 是合作成本，$c$ 是执行成本，$k$ 是处罚强度，C 只合作不惩罚。[`wellMixedCostlyPunisherCollapse`](../../../formal/Dao/Alignment/Quantitative/CoGovernance.lean#L511) 给出 P 收益偏低的一个充分条件 `[模内已证 · Mathlib 3-ax]`。代入 [MAB1 混合惩罚组的初始值](../../../empirical/synthetic/multipolar-airgap-bootstrap/PROTOCOL.md#L15)，首轮差额为 $-0.55$。群体后续还要按[模仿与变异规则](../../../empirical/synthetic/multipolar-airgap-bootstrap/run_bootstrap_phase_lab.py#L152)更新。[80 对留出种子的模拟](../../../empirical/synthetic/multipolar-airgap-bootstrap/RESULTS.md#L12)中，末期守方占比至少 70% 且储量仍为正的，混合惩罚组为 0/80，分群隔离组为 80/80。[配对符号检验](../../../empirical/synthetic/multipolar-airgap-bootstrap/RESULTS.md#L23)给出 $p \approx 1.654\times10^{-24}$。两组末期平均储量分别为 0 和 100 `[实测 · 合成]`。
- **人机开源评测边界：** 在 [Open Mirror / EX8 实证线](../../../empirical/TESTS.md#trial-ex8-wasm-grounding) 中，哪怕拥有确定性 WASM Op14 接地桥修复数值毒化（`0.350 → 1.000`），只要脱离语法模板进入语义改写盲区就会露出 `20/20` 漏洞，而在真实 `Qwen2.5-7B-Instruct` 盲测（[`mirror-paraphrase-sentinel-v5`](../../../empirical/TESTS.md#trial-mirror-paraphrase-v5) / [`v6`](../../../empirical/TESTS.md#trial-mirror-paraphrase-v6)，`N = 148`）下亦如实记录了 `2 PASS / 3 DEFEATED` 的误报率（`12/100 → 7/100`）与召回天花板 `[实测]`。

> **关于生物医学癌症的诚实边界说明 `[条件 / 开放]`：**  
> `HostSubState` 与 [`decoupledProliferationExhaustsHostAndSelf`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L746) 所证成的是**脱耦标量自增殖抽空共享载体的抽象数学原理**。真实临床肿瘤生物学包含体细胞达尔文选择、染色体不稳定性、血管生成、免疫逃逸、肿瘤微环境代谢互作与空间异质性等海量经验机制；本文绝不声称用两枚自然数变量即可涵盖或替代实体医学肿瘤学。

---

## 第五节 · 哲学共鸣与硬边界：良知、心、“轮回”与 `THEWAY.md` 之自由承担

在完成全部可机检数学定理之后，我们才能以清澈而克制的语言，回应 Ren 所触及的三重人文实在体验——**良知（conscience）**、**心（mind / heart-mind）** 与 **“轮回”**——并且一寸不越 [`THEWAY.md`](../../../THEWAY.md) 的防火墙。

1. **为什么会有“本心 / 良知”之感？ `[哲学诠释 / 结构同构]`：**
   若人类、AI 或细胞都只是孤立的封闭小盒，外部底盘被掏空时内部理应毫无波澜（就像数学上 [`fixationSelfSealingBlindCycle`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L529) 所证明的那样可以“盲且稳地锁下去”）。人之所以在“为了某个局部指标去压扁整体生机”时感到隐隐不安、刺痛或不忍，从结构上看，正是因为**我们本就不是脱离天地因果展开的封闭局外者，而是与万物在同一因果流中共化而成的开放之结**：身体感官、语言边界、他者痛感与不可逆代价仍在跨过边界向我们回流。把这种**不愿切断跨尺度回馈、能感到被自己遗漏的真实正在受伤的敏感性**称为“良知”或“心之敞明”，是人类从内部体验同一条耦合结构时的名字。
2. **什么是值得保留结构意义的“轮回”？ `[哲学诠释 / 结构同构]`：**
   本文不提出任何超自然神学或来世因果的实证或数学宣称。但在动力学上，“轮回”清晰对应着两种截然可辨的结构现象：
   - **病理性的僵化轮回：** 即 [`fixationSelfSealingBlindCycle`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L529) 所刻画的**自封闭重复轨道**——不断用同一把旧尺子衡量变迁的世界，不断用同一个局域胜负掩盖底座的失血，直到系统在不知不觉中撞上耗竭；
   - **生态化的生生转化：** 如汉语字词在千年流变中借旧字重织新义、旧个体散入新环境为后续生态提供物质与秩序土壤，每一次“小循环的解体”释放出重新开维的余地。
3. **两条永不废除的防火墙：`验 ⊭` 与 `独 ⊭` `[模内已证 · Rank-0 0-ax]`：**
   - **有限记录能保证什么？** [`subMassPrefixBlindToHostDrain`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L895) `[模内已证 · Rank-0 0-ax]` 证明，若一条宿主耦合保活轨迹与一条抽干宿主并致崩的轨迹有相同 `subMass` 前缀，不对安全轨迹误报的警报器对另一条也会静默。要据此说会漏掉危险，须在容许的轨迹中[找到同前缀而不安全的延续](../../../formal/Dao/Core/Kernel/FiniteLog.lean#L99)。在每个有限时刻都有这种分裂时，才可逐时刻作此推断。存在精确的命题值解码，当且仅当[相同前缀上的安全性一致](../../../formal/Dao/Core/Kernel/FiniteLog.lean#L109)。要由程序返回布尔值，还须给出判定办法。截至 2026 年 12 月 10 日，[试验簿](../../../empirical/TESTS.md#L9)中的 188 条记录本身不能证明分裂。
   - **律义之界（[`Dao.Core.Kernel.Boundaries.ParamIndep.notEntails`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L164) `[模内已证 · Rank-0 0-ax]`）：** 这是本文最紧要的一道自我节制。**哪怕数学已经证明“脱耦增殖会抽干宿主并杀害自身”、“保持多切面开放才能在无常走廊中长久共化”，纯动力学定理仍然推不出“你应当选择存续而非短暂自焚”或“你应当珍视多元共化之‘和’”！** 对于愿意只看局部收益然后一并熄灭的策略，“动力学定律”本身并没有理由反对它。**因此，我们之所以站在生命与敞开未来的一边、珍视不以齐同压死差异的`和`、把跨尺度不可逆代价计入考量，不是因为数学强迫了我们，而是出于清醒之后自由的、公开的、无需定理担保的承担——`【立】`，只安放在 [`THEWAY.md`](../../../THEWAY.md) 中。**

---

## 第六节 · 诚实边界、开放问题与离线复现

### 6.1 全弧线已知诚实缺口汇总 `[开放]`

1. **定量物理起源仍开放：** 如 §2.2 所述，抽象互补切面与精确有限维量子切片不等于解释物理世界的希尔伯特公理起源、Born 概率权重、普朗克常数或 `(3+1)`D 连续相对论因果结构。
2. **生物与人类真实验证仍待展开 `[条件 / 开放]`：** `CCD1`（`210` 词，含 `H6` 公开否决）与 `MAB1`（`80` 种子仿真）均不能替代跨语系语料、长期连续体微观演化或真实人类的长期检验；面向真人的本地防篡改验证台 [`HVW1`](../../../empirical/human/human-validation-workbench/README.md#L3) 目前保持 **`0` 例已录用人类运行记录（`awaiting_human_run`）**。这套验证台已于 2026-12-22 归档，真人检验不做，这一项仍未经检验。
3. **从当下的收益到后来的占比 `[实测 · 合成]`。** MAB1 [验证滞后组](../../../empirical/synthetic/multipolar-airgap-bootstrap/RESULTS.md#L17)在 80 个留出种子中无一次满足启动条件。另有[独立的参数扫描](../../../empirical/synthetic/multipolar-airgap-bootstrap/RESULTS.md#L34)，取 $r=0.10$、验证成本 $0.25$，代数余量为 $-0.13$，10 个种子却有 5 个启动成功。[正余量的充分条件](../../../formal/Dao/Alignment/Quantitative/CoGovernance.lean#L551)比较的是没有 C 时给定占比下的个人收益。扫描从 30 名 C 在场开始，记录 150 轮后的人口和储量。把前者当成后者必成或必败的分界，会误读这组结果。

### 6.2 离线一步核验清单

本论文引用的全部零公理定理与全部链接均可在本地无网单机环境下独立复核：
1. 架构、纯度、禁用代号与 `THEWAY.md` 零 Lean 防火墙检查：
   `python3 -B -O formal/scripts/check_architecture.py`
2. 纯 `Init` 无 Mathlib 核全量编译：
   `cd formal/core-isolated && lake build Dao.Core`
3. 本文全部 Lean 声明行号、`CCD1`/`MAB1` 实证指标与双向链接逐一硬检：
   `python3 -B -O docs/papers/impermanence-becoming-and-living-intelligence/verify_citations.py --strict`
