# 注意与压缩的本质：多维切面交截出焦、算子折叠杠杆与自动化失明边界

**The Nature of Attention and Compression: Emergent Focus from Orthogonal Slice Intersection, Cached Operator Leverage, and the Automated Inattention Wall**

2026-12-21 修订 · [Ren 与 AI 协作者](../../COMMONS.md) · [变化何以保留生成的可能](../../design/REDISCOVERING-CONCEPTS.zh.md#first)

> **中文主稿** · [English Companion](paper-en.md) · [论文总览 README](README.md) · [机检引用清单 `citations.json`](citations.json) · [核查脚本 `verify_citations.py`](verify_citations.py)  
> **认识论地板（[`AGENTS.md`](../../../AGENTS.md) 规则 1、2 & [`THEWAY.md`](../../../THEWAY.md)）：** 全文严格区分 **`[模内已证 · Rank-0 0-ax]`**（Lean 4 `Init`-only 零公理核心，`set_option genInjectivity false`，`Dao.Core.Extensions.AttentionAndCompression`）、**`[模内已证 · Rank-2 0-ax]`**（[`Dao.Learning.RelationalGenesis`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean)，零公理离散神经器官层）、**`[模内已证 · Rank-2 Mathlib]`**（[`Dao.Learning.AttentionAndICL`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean) 与 [`CompressionAndGrokking`](../../../formal/Dao/Learning/Neural/CompressionAndGrokking.lean)，标准三公理连续分析层）、**`[实测]`**（预注册语料审计 `CCD1` 与开源权重实验记录）、**`[论证]`**（跨载体结构综合）、**`[开放]`**（真未决科学边界）与 **`【立】`**（[`THEWAY.md`](../../../THEWAY.md) 公开规范立场，硬锁零 Lean 锚点）。严守 **`验 ⊭`**（同前缀异后果时的监控界限）与 **`独 ⊭`**（注意与压缩的几何推不出“应当关注何物”）。

---

## 摘要

把两位记录合成一个标签，可能省一次查表，也可能让后来者再也答不出某个问题。两件事各在什么条件下发生？原稿把「自动化失明」写成压缩的必然后果。回看 Lean 里的两个例子，一个标签保留两位，另一个只保留第一位。只有后者会在问第二位时失手。

本文以 [`Dao.Core.AttentionAndCompression`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean) 为主线，依次核查四件事。
1. **联合读数 `[模内已证 · Rank-0 0-ax]`**　一个状态与哪些状态同读数，取决于选了哪些切面（`focusIsCutRelative`）。各切面合起来能分开所有异态时，交集才确定唯一状态（`focusEmergesAtIntersection`、`triSliceFocalEmergenceWitness`）。另一个操作是把两个谓词取并，使只满足其中一个的两类见证都入选（`attentionZoomInVsZoomOutDuality`）。
2. **代价和容量 `[模内已证 · Rank-0 0-ax]`**　`CompiledToken` 要求标签保留原来的联合划分。若逐项收费且每项代价不低于一次正成本查表，一次查表比重读至少两项便宜。预算 $B<N$ 至少漏读 $N-B$ 个索引。少于 $M$ 个符号编码 $M$ 个状态必有碰撞。要判断这种遗漏或碰撞是否碍事，须指定任务。
3. **失明与恢复 `[模内已证 · Rank-0 0-ax]`**　若同标签的两个状态需要相反答案，单靠旧标签就做不到全对。再读一个更新后的切面可以分开特定的一对。要在所有状态上恢复判断，还须验证读出函数。若所有旧切面都分不开，`endogenousSigmaGenesis` 展示如何把已经可靠的探针结果写成新坐标。探针怎样形成仍是原问的一部分。
4. **跨载体对照与适用范围（`[模内已证 · Rank-0/2]` + `[实测]`）：** 我们分开列出① Rank-2 神经网络定理群（`0-ax` 的 `Dao.Learning.RelationalGenesis` 与 `Mathlib` 的 `AttentionAndICL`、`CompressionAndGrokking`）；② 汉字构形与双音节词只读认知透镜（`214` 部首 × `28` 同源音根 × `91` 字表 [`kangxi_214_operators.json`](../../../wen/spec/kangxi_214_operators.json)、[`compound_dynamics_v1.json`](../../../wen/spec/compound_dynamics_v1.json) 与 `210` 词条预注册审计 `CCD1`，含 `H6 DEFEATED` 诚实阻障）；③ 两条永久不可推边界（`Boundaries.soundPrefixMonitorPassesBad` 与 `budgetCapacitySelectionNeutrality` / `ParamIndep.notEntails`）。

---

## 1. 引言　观察和编码各自改变了什么？

先分开两类问题。
- **观察。**　若一个读者总把两种状态看成一样，加上哪一项观察才能分开？同一通道重新查询时，读到的是旧记录，还是变化后的状态？
- **编码。**　给几项读数起一个名字，查一次名字能省多少重复工作？明天若改问另一项，哪一部分原件还能查回？

沿用 [`ONTOLOGY-100.zh.md`](../../ONTOLOGY-100.zh.md) 与 [`BREAKTHROUGH.zh.md`](../../BREAKTHROUGH.zh.md) 的用语，本文考察下面两种操作。
- **注意**　指定一组切面（`境`），用相同读数划出一类可能状态（`蕴`），作为这次关注的单位（`子`）。
- **压缩**　为每个这样的类给一个可查的标签。把字词（`情 = 忄 ⊗ 青`、`水杯`）和神经网络的表征放进同一幅图景，是一个需要分别核查的类比。

---

## 2. 注意与焦点的几何：正交交截出点与两极张轴

### 2.1 焦点如何从切面交集中涌现（Zoom-In 模式）

设 $S$ 为底层状态载体，$I$ 为切片指标集，一个观察切面簇定义为 [`SliceFamily`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L83) $F : I \to S \to \mathrm{Obs}$。对任意一组激活切片列表 $\mathrm{dims} \subseteq I$，两个状态 $s, t \in S$ 在此组合注意下**尚未被分辨开的残余模糊纤维（focal fiber）**定义为 [`focusFiber`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L88)：

$$\mathrm{focusFiber}_F(\mathrm{dims}, s, t) \;\Longleftrightarrow\; \forall i \in \mathrm{dims},\; F_i(t) = F_i(s).$$

这一定义在零公理 Lean 4 内核中直接推出四条核心几何性质 `[模内已证 · Rank-0 0-ax]`：
1. **单调收缩性（[`sliceIntersectionMonotone`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L110)）：** 每叠加一个切面 $d$，残余纤维只可能缩小或不变，绝不会扩张；
2. **冗余切面（[`redundantSliceAddsNoFocus`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L117)）**　若新切面 $j$ 的读数由已有切面 $i$ 的读数决定，则 `focusFiber F (j :: dims) s t ↔ focusFiber F dims s t`。这里固定了状态和读法。
3. **严格细分（[`orthogonalSliceRefinesFocus`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L135)）**　本文所谓「正交」指新切面 $j$ 能分开旧切面合并的一对状态。模型没有要求内积为零。若目标在这两态上异答，旧读数无法给出全对的判别。再加 $j$ 就能分开这一对。
4. **焦点即联合零核处的不动界面（[`focusEmergesAtIntersection`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L154)）：** 只要切片组 $\mathrm{dims}$ 的联合核收缩为对角线，即 $\forall x,y,\; \mathrm{focusFiber}_F(\mathrm{dims}, x, y) \Rightarrow x = y$，残余纤维就在交汇处精确坍缩为单一焦距 $\mathrm{focusFiber}_F(\mathrm{dims}, s, t) \leftrightarrow t = s$，且严格精化任何合并目标分裂对的单个成分切片 $i \in \mathrm{dims}$。

我们在三轴二元立方体 `Bool × Bool × Bool` 上构造了有限零公理见证 [`triSliceFocalEmergenceWitness`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L191)，显式展示“单切片各自盲、全交汇乃成点”：任取 `1` 轴皆合并不同状态（4 态模糊区），任取 `2` 轴仍留下 2 态歧义对，唯有 `3` 条正交轴 `[axis0, axis1, axis2]` 同时相交，焦点才精确收束为唯一状态 `t = s`。

### 2.2 部分焦点的非二元切面相对性

[`focusIsCutRelative`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L244) `[模内已证 · Rank-0 0-ax]` 在 `Bool × Bool × Bool` 上比较 `[axis0, axis1]` 与 `[axis1, axis2]`。前者忽略第三位，后者忽略第一位，两种划分互不精化。此处的焦点相对于切面而定，可对读 [`ScaleUnit`](../../../formal/Dao/Core/Structure/CoupledWeb.lean) 里的 `子 ↔ 蕴`。这个例子本身没有裁定对象能否独立于观察而存在。

### 2.3 被长期忽略的第二形态：两极张维（Zoom-Out 模式）

交集和并集可以回答不同的问题。受反义复词（`大小`、`开关`、`呼吸`、`存耗`、`观盲`）启发，我们也考察并集 [`polarSpan`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L275)，即 $P(x)\lor Q(x)$。

定理 [`attentionZoomInVsZoomOutDuality`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L292) `[模内已证 · Rank-0 0-ax]` 证明：给定任意携带非空两极见证的 [`ConjugateAxisWitness`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L279)，存在严格的包含对偶链：

$$\{x \mid P(x) \land Q(x)\} \;\subsetneq\; P,\; Q \;\subsetneq\; \{x \mid P(x) \lor Q(x)\}.$$

- 交集 `P ∧ Q` 排除了两位见证，交集本身甚至可以为空。
- 并集 `P ∨ Q` 包含两位见证。只知道入选，还分不清是哪一极。若要说明两相交替怎样维持循环，还得给出动力学，见 [`monopolarFlowExhaustsWhileConjugateCycles`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L282)。

---

## 3. 编译标签省了什么？

### 3.1 按次收费与按位存储

约定在线读取的代价 [`onlineSliceEvalCost`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L315) 为各切片代价之和 $\sum_{d \in \mathrm{dims}}\mathrm{stepCost}(d)$。对给定的 `(F, dims)`，一个编译标签 [`CompiledToken`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L308) 含有映射 $\tau:S\to\mathrm{Code}$，**定义中就要求**

$$\forall x, y \in S,\quad \tau(x) = \tau(y) \;\Longleftrightarrow\; \mathrm{focusFiber}_F(\mathrm{dims}, x, y).$$

定理 [`compressionPreservesExactFocusAtUnitCost`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L365) `[模内已证 · Rank-0 0-ax]` 证明：只要折叠列表长度 $|\mathrm{dims}| \ge 2$ 且每条切片代价不低于单位查询代价 $\mathrm{unitCost} \ge 1$，则：
1. **划分相同。**　标签相同恰好等于旧切面联合读数相同。这一项直接来自 `exactFactor`。
2. **查表较省。**　[`compiledLookupCost`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L320) 严格小于 `onlineSliceEvalCost`。[`compiledTwoSliceWitness`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L439) 在 `Bool × Bool` 上取两项各费 1，查表费 1。

看这个见证的[标签定义](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L416)，`token p := p`。一枚标签有四个可能的值，原来的两位都还在。少一次查表不必少存一位。模型没算制表、存储和维护成本，也没测人读一个字要多久。称字词是「最高密度」压缩，缺少这样的比较。

### 3.2 漏读一个索引就会答错吗？

下面两项计数各有对象 `[模内已证 · Rank-0 0-ax]`。
1. **索引。**　[`missingDimsCountLowerBound`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L650) 与 [`compressionAttentionCapacityWall`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L663) 对前 $N$ 个自然数索引计数。若 `dims` 的长度至多 $B<N$，未覆盖的索引数 [`countUncovered`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L580) 至少是 $N-B$。无需假设这些读数独立。若两项都读第一位，只查其中一项仍可回答第一位。
2. **标签。**　[`pigeonholeForcesLossyCompression`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L451) 证明，若 $C<M$ 且对 $i<M$ 有 $\mathrm{code}(i)<C$，必有 $i<j<M$ 使 $\mathrm{code}(i)=\mathrm{code}(j)$。只有当某个要回答的问题能分开这对状态时，这次碰撞才会妨碍该题的精确回答。

**一个索引也够用的情形。**　原件为两位，事先已知明天只会问第一位或第二位，要求次次答对。若能先听题再重读一位，按题查原件即可，事前摘要可以是常量。若须先选好重读哪一位、再听题，事前摘要恰需一位。可以在摘要里存第一位，另读并保留第二位。若摘要是常量，无论先选哪一位，另一位都可能改变答案。若完全不能重读，就需要四个摘要符号。这里仅计提问前的摘要容量，重读的答复另存，一次重读的权限和题族都是预先给定的。见 [`TwoBits.timing`](../../../formal/Dao/Analysis/Decision/DelayedQuestion.lean#L174) 与 [`fourSymbols`](../../../formal/Dao/Analysis/Decision/DelayedQuestion.lean#L189)（Mathlib）。

---

<a id="reread"></a>
## 4. 旧标签什么时候不够用？

旧称「用字、解字、开维」的三种做法，分别用到不同的消息。它们的先后次序并不由这些定理决定。

设 [`CompiledToken`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L308) 的旧读数在 $s_1,s_2$ 上全相同。目标 `Viable` 在 $s_1$ 成立，在 $s_2$ 不成立。另给一个更新后的观察族 `FDrift`，其中某个旧索引 $d\in C.\mathrm{dims}$ 现在能区分这两态。[`cachedCompressionInducesAutomatedInattention`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L471) `[模内已证 · Rank-0 0-ax]` 做了三步。
- 由 `exactFactor` 得到旧标签仍相同。即使没有 `FDrift`，这一步也成立。
- 所有只看标签的确定性判别都至少错一处。只看标签的证书无法兼顾可靠和完备。
- 由更新后读数不同，知 `(C.token ·, FDrift.slice d ·)` 在这一对上不同。

把证明的两个见证放回同一张表，便能看出为谁保留了什么。

| 原状态 | 旧切面读数 | 旧标签 | 更新后的第二项 | 若问第二位 |
|---|---|---|---|---|
| `(1,1)` | `(1,1)` | 1 | 1 | 1 |
| `(1,0)` | `(1,1)` | 1 | 0 | 0 |

1. **只读标签（用字）。**　[旧观察族](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L720)两项都读第一位。[`CompiledToken`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L308) 精确保留了原有划分。若一直只问第一位，它一直答得对。问第二位时，即使把两次旧读数都抄下来也无济于事。
2. **重读原件（解字）。**　[`tokenDriftDecompressionWitness`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L743) 让第二项改读原状态的第二位。读者必须另有接触原状态的机会。[`decompressionRestoresLostDistinction`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L686) 的 `hFactors` 要求给出 `dec`，并对**所有状态**证明它能从标签和新读数判定目标。表中模型可直接取新读数。一般情形里，分开一对尚不足以证明这一点。
3. **增加坐标（开维）。**　[`allOldSlicesFailOnNovelSplit`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L767) 表明，只要目标异答的两态在列出的所有旧切面上相同，重算其中任何子集都没用。[`novelDriftRefutesOldSlices`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L794) 给出旧观察下的相同限制。[`novelDriftRequiresEndogenousGenesis`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L786) 调用 [`Dao.Core.Openness.endogenousSigmaGenesis`](../../../formal/Dao/Core/Kernel/Openness.lean#L669)，输入的 [`DynamicFiberSplit`](../../../formal/Dao/Core/Kernel/Openness.lean#L582) 已含对指定情境中所有状态都判得准的探针，标志函数只须标出冲突所在的观察类，恒真也合格。若要限制新增坐标只在这一类上起作用，须把其他类的标志设为假。[缓存上的构造](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L824)把探针的判定写成新坐标。

**谁来选重读哪一项？**　换个问题，只问两位异或。四个状态共用同一摘要，只许再读其中一位。对任意两个异态，都能挑出不同的一位。可是接手人看不到自己面对哪一对。无论选哪一位，翻转没读的那一位就会改变答案。见 [`everyPairFits`](../../../formal/Dao/Analysis/Decision/DelayedQuestion.lean#L200) 与 [`parityBlocked`](../../../formal/Dao/Analysis/Decision/DelayedQuestion.lean#L222)。上面的恢复定理已给定可读切面 $d$ 和解码器，逐对都能另选一个 $d$ 还不够。

**回到表中只问第二位的任务。**　若原件仍在，固定时刻按普通索引查第二位就能逐行重现上表的成功。仅凭这些成败，无法判断读者是否学会了新的观察方法。若只剩旧标签，再多计算也不能恢复第二位。区别在于读者行动之前还能接触什么。

---

## 5. 语言与神经网络中的相邻问题

下表把构造、实测与类比并列。每次跨到另一种载体，都须另验可用的读数与代价。

| 抽象结构 | 汉字与汉语构词<br>（只读认知透镜 · `[实测 CCD1]`） | Transformer 与深度网络<br>（`Dao.Learning.*` · 分标 `0-ax` / `Mathlib`） | 光学聚焦与具身 `临` 沙箱<br>（`Dao.Core` · `0-ax`） |
| :--- | :--- | :--- | :--- |
| **单切片盲区** | 裸偏旁/裸单字（如 `青`、`水`、`机`）脱离语境产生宽纤维多义与同音碰撞（`CCD1` `S5` 名词均估算同音 `14.33` > 动词 `4.93`） | **受限读取**　 [`singleLayerBigramWall`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L1219)（`Mathlib`，位置盲词袋合并排列对）与 [`singleHeadCrossedObstructionVsMultihead`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L836)（`0-ax`，两通道共用固定混合权重） | 单方向准直光束只照出模糊弥散斑，无法在焦平面成像 |
| **正交交截出焦** | **字内二维张量** `义符 ⊗ 右文`（`清 = 氵⊗青`、`情 = 忄⊗青`，`214` 部首 × `28` 同源音根）；四态二元编码例（[`binaryMinimalityWitness`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L135)：`n=1` 必撞，`n=2` 首达精确可分离） | **按位置与按键查找**　 [`twoLayerInductionCopyHead`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L561)（`Mathlib`，指定前驱位置且唯一匹配时的复制极限）与 [`fixedTopologyFiberSplitVsDynamicGluing`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L777)（`0-ax`，对照只读一个固定位置）。另 [`linearAttentionEqOneStepGd`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L904) （`Mathlib`）给出特定线性读出与零初值平方损失一步梯度下降预测的缩放关系 | 多角度异向光线在焦平面交汇，象乃浮现（[`focusEmergesAtIntersection`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L154)） |
| **Zoom-Out 两极张维** | 反义共轭复词 `大小 / 开关 / 呼吸 / 存耗 / 观盲`（`CCD1` `S3` 中 `narrowing_only = 0/36`，`35/36` 属极性张维/循环/冲突/偏义） | **离散对照：** [`monopolarFlowExhaustsWhileConjugateCycles`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L282)（`0-ax`）给出一个两相循环保底的例子。自然数模型 [`unboundedResidualExplosionWall`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L684)（`0-ax`）则属**合取式**双界钳位 `floor ≤ s ∧ s ≤ R`（非析取张维 `P ∨ Q`，此处显式对照而不混同） | 双极限视野同时框住“得与失 / 危与机”，防止单极耗尽 |
| **压缩即算子折叠** | [`kangxi_214_operators.json`](../../../wen/spec/kangxi_214_operators.json) 收录 `91` 枚《文 05》与种子字（其中 `87` 枚活跃、`1` 枚轴名、`3` 枚退场）及 [`compound_dynamics_v1.json`](../../../wen/spec/compound_dynamics_v1.json) 复合规则；`CCD1` 组合模型 `n=1 → 2` 将碰撞负载从 `100/13` 降至 `1/169` | **顿悟三相商重组与代谢压迫：** [`threePhaseQuotientReorganization`](../../../formal/Dao/Learning/Neural/CompressionAndGrokking.lean#L108)（`Mathlib`，比较零驱动与有驱动下界的分量，商映射预先给定）；[`dissipativePressureForcesCompression`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L1011)（`0-ax`） | 反复验证可行的排演路径固化为心智习惯 / 紧凑子 `子`（`名`） |
| **自动化失明与连续退化** | 黑箱词化遮蔽内部机理（如 `东西`、`牺牲` 漂白）；`CCD1` `H6 DEFEATED`（`S1` `15/60 = 25.00%`、全双音节 `S1–S4` `21/180 = 11.67%` 不可拆）锁定只读防火墙 | **两类区别性败因：** ① **缓存/纠缠盲区** [`oodFlatnessFiberSplitWall`](../../../formal/Dao/Learning/Neural/CompressionAndGrokking.lean#L656)（`Mathlib`）与 [`entangledSubstrateSurgeryDilemma`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L1086)（`0-ax`）；② **固定核混合与正分差下的灵敏度衰减** [`softmaxDobrushinRankCollapse`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L1216) & [`highBetaSoftmaxGradientSuffocation`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L395)（`Mathlib`） | 旧习惯缓存未重检真实底座，导致“表面合规、内里抽干”（`Optimum`） |
| **解字 / 探蕴 / 开维** | 冲突重投生新轴（`矛盾`、`危机` $\to$ [`conflictReprojectionSpawnsAxis`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L380) `0-ax`）；《文4》四层正典严格把词源与复合词透镜锁在只读边界之外 | **两位异或与阶梯课程**　 [`linearTransportBlindToParityVsExpandCut`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L945)（`0-ax`，一道整数仿射阈值做不到，两项 ReLU 可算）与 [`bimodalSeparatrixAndLeapKStaircase`](../../../formal/Dao/Learning/Neural/CompressionAndGrokking.lean#L276)（`Mathlib`） | 在内生可逆沙箱 `临`（[`macroZiBoundedRehearsalSection`](../../../formal/Dao/Core/WenSemantics/RehearsalAndMing.lean) `0-ax`）中暂停真 `施`，剖开原像 `蕴` 或触发 `开维` |

需要特别强调两点结构性区分，以守住诚实边界：
1. **汉字构形并非计算机“设计出来的”，而是历史演化逼近的局部稳态：** 上古汉语复辅音脱落造成同音碰撞剧增，同时汉语具备双音步韵律节拍与表意语素载体。语音信道失真（`P1`）与工作记忆/发音预算（`P2`）合力，把大量名词推向 `n = 2` 的双音节复合词，并在内部自发沉淀出“偏正、双镜、两极张维、动果凝结、偏义伴随护栏”等算子连接（[`compound_dynamics_v1.json`](../../../wen/spec/compound_dynamics_v1.json)）。但正如 `CCD1` 预注册审计（`N = 210` 词条、`5/6 PASS`、`1/6 DEFEATED`）中 `H6`（朴素 `<= 5%` 不可拆门限）被如实证伪所揭示的——日常名词 `S1` 中有 **`15/60 = 25.00%`**（全双音节 `S1–S4` 中有 **`21/180 = 11.67%`**）属音译词（`沙发/逻辑`）、单语素联绵词（`蝴蝶/葡萄`）或历史漂白黑箱词（`东西/牺牲`），自然语言永远留有非组合残差。因此，**汉字与词源层在全仓架构中必须永久保持 `readonly_ui_lens_only = true`、`never_enters_kernel_or_solver = true`**，绝不可反客为主篡夺形式求解器权威。
2. **神经网络的读数。**　[`pureChainDrainsVsResidualBusPreserves`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L560) 中自然数链每步至少减半才得到该归零证明。固定 Softmax 核反复作用时，若 logits 有界，收缩的是两种分布之间的全变差，有限次幂可以始终满秩。若最高分领先固定的正间隔，$p_i(1-p_i)$ 有指数衰减上界。若只有两项且等分，二者的灵敏度始终是 $1/4$。双层复制例同时给了前驱位置。它在指定匹配条件下让逆温趋于无穷，得到交叉熵（CE）趋零。实测 `EX4-H1` 的二阶与一阶信噪比未过预注册门槛，见[智能论文第 4、6 节](../what-is-intelligence-and-why-neural-networks-work/paper-zh.md#same-reading)。

---

## 6. 两条永久防火墙与未决前沿

最后，我们把自己刚刚建立的理论反打到自身之上，钉死两道已在 Rank-0 零公理证明中锁死边界的防火墙：

1. **模世之界（`验 ⊭`，[`Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L68)；并参 [`novelDriftRefutesOldSlices`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L794)）：**
   若一条无漂移轨迹和另一条轨迹截至 $T$ 的前缀读数相同，只看此前缀又从不误报的监控器对两者都不报警。要把后一条用作反例，还须说明它确实会漂移（`NEVER_CERTIFIED_BY_FINITE_LOGS`）。
2. **律义之界（`独 ⊭`，[`budgetCapacitySelectionNeutrality`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L916)）：**
   若一条可实现的描述性规律对取向参数独立，且有一种取向违反目标，该规律推不出目标。让谁得到有限的关注，是我们在 [`THEWAY.md`](../../../THEWAY.md) 里公开的选择 **`【立】`**。
3. **诚实开放边界（`[开放]`）：**
   - 生物皮层或真实大模型在没有任何先验监督符号的情况下，如何在连续噪声与代谢压力下最经济地自主决定“何时停用旧缓存、何时重开解字、何时启动昂贵的 `开维`”，尚无普遍最优在线策略；
   - 在真实模型对抗前沿（[`TESTS.md`](../../../empirical/TESTS.md) & [`LIVING-SEED.zh.md`](../../LIVING-SEED.zh.md)）：类型化 WASM `Op14` 桥接面对未解析自由散文改写仍有 **`20/20` 漏过**（`ex8-wasm-grounding-lab`），而日常敞镜 [`mirror/`](../../../mirror/README.md) 在 `open-mirror-phase2-live-adversarial` 中纯确定性词表对委婉改写召回仅 **`0/24`**、早期混合哨兵良性误报 **`20.83%`**（后续 `mirror-paraphrase-sentinel-v5/v6` 虽已将去噪后的良性误报压降至 `12/100 → 7/100`，`7B` 单句哨兵面对隐晦改写仍存在 `50.00%–70.83%` 召回上限）；如何把本文有关重读与两极张维的设想进一步融入只读透视与护栏，以及在真实外部人类（`HVW1`，含 60 秒理解门槛）上的长期实地检验，仍是当前持续推进的 `[开放]` 工程与实证前沿。

---

## 7. 结语

压缩省下几次查表，漏读几个索引，答错几道题，是三笔不同的账。两位记录合在一个标签里，可以一位不丢。两个旧切面都只读第一位时，即使原样重算，也找不回第二位。

给接手人一份旧标签、给他查回原件的权限、让他学会何时改问另一位，分别改变了什么？前两种做法在哪些情况下足够，已有反例可核对。第三种能力怎样形成，须从还不会这样问的系统追起。
