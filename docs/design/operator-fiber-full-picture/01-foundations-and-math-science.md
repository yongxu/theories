# 01 · 基础与数理：`机 · 象 · 缕 · 理`，以及数学与科学为什么 work

> **草稿地位：** 第一柱草稿（`foundations-opus`，2026-12-09），供 `verifier-carbon` 审计，再并入 `FULL-PICTURE`。原话出处：`2026-12-09-operators-fibers-isomorphism-harmony-and-life.md` (`refs/salvage/20261210-pre-v1-0415:sources/15-codex-theory-conversations/2026-12-09-operators-fibers-isomorphism-harmony-and-life.md`)。本文不改动其他文件，也未跑 Lean 构建；下面引用的每个 Lean 声明名都已在源文件里用 `grep`/读码逐一核对过。
>
> **标签约定（[`AGENTS.md`](../../../AGENTS.md) 规则 1、2）：**
> - `[proved]`：仓库 Lean 中已有 0 公理（或注明的 Mathlib）证明，并给出声明名。
> - `[elementary]`：标准且初等的数学事实，几行就能证完，**仓库里还没有对应的 Lean 声明**（附注是否值得补进来）。
> - `[external]`：仓库外的标准科学或数学结果，只在它自己的前提下成立。
> - `[conditional]`：在明示前提下的论证；现实系统是否满足这些前提，属于"辨认"，不由定理担保。
> - `[argued]`：结构性论证或重新解读，还没有形式化。
> - `[open]`：尚未解决。
>
> 文中 `L/` 指代 `experiments/integrated-correction/general-framework/generative-basis/lean/`（已归档于只读标签 `archive/v1-final`，用 `git show archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/<文件>` 查看）。

---

## 0. 一句话主张与一处必要的校正

**主张。** 世界里那些反复起作用的变换叫 `机`。一个有限观察者只能隔着某扇窗 `q` 去看世界，窗把许多内部状态并成同一个外显读数；被并在一起的这一束内部状态叫 `缕`（fiber）。如果世界的变换恰好不把同一缕的状态推向不同的缕，窗口上就会**自己长出**一套封闭的动力学，这就是 `象`。`理` 是整张系统里所有窗、所有缕、所有象之间能否贯通的全局纹理。"讲理"意味着：每个读数都只读它所坐的那扇窗真正保留下来的东西，诸窗之间能粘合，迭代时守住单调量，层级之间不自吞。

**校正（规则 3：与 Ren 共思，不拘字面）。** 对话里说的"内在同构（isomorphism）"，数学上要说得更准一些。情境与象之间是**多对一的因子映射**（factor map / 同态 / 半共轭），并不是同构。同构只在**商**上成立：情境除去 `q` 的纤维以后所得的动力学，和象自身的动力学同构。因此我建议把这件事叫作 **"商同构"**，动词用 **"析象"**。这样改不只是为了措辞精确：它直接说明了**为什么每一个抽象都必然自带盲区**——象生来就看不见缕的内部（§1.3、§3.3）。对话第二轮那句"析出抽象……顺带标出了这套抽象的纤维盲区"，因此是定理，不只是比喻。

---

## 1. 形式骨架：四个字落到四个数学对象

### 1.1 一页对照

| 字 | 形式对象 | 仓库锚点 | 地位 |
| :---: | :--- | :--- | :--- |
| **`机`** | 生成规则：`next : S → A → S`，或步关系 `R : S → S → Prop` | `Generative.Process`（`GenerativeCore.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/GenerativeCore.lean`)）、`procStepRel`、`ScaleRenormalization` 的 `Unfolding` | 定义 |
| **`境`** | 窗：`q : 里 → 表` | `WenLi.View`、`prefixView`、`forgetValView`、`RGMorphism.proj` | 定义 |
| **`缕`** | 纤维：`q s = q t` 所定义的等价类 | `ViewAgree`、`FiberRel` | 定义 |
| **`象`** | `(q, reduced)`，满足 `q (next s a) = reduced (q s) a` | `realized_quotient_exists_iff`、`quotRel_functional_iff`、`ExactLifting` | `[proved]` 存在性判据 |
| **`理`** | 系统级相容：所有被宣称的读数都对所坐窗的纤维闭合，诸窗能粘合，单调量守住，层级严格 | `Closed`、`LueV`、`GlobalSection`、`Gfp`、`StrictQuote` | 各分项 `[proved]`；它们合起来构成"讲理"，这一合成是 `[argued]` |

### 1.2 `象` 的存在判据：象是世界给的，不是人造的 `[proved]`

`Becoming.Kernel.Modal` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean`) 中的 **`realized_quotient_exists_iff`**（0 公理）：

> 给定 `next : S → A → S`、窗 `q : S → Q` 和一个截面 `sectionMap`（满足 `q ∘ sectionMap = id`），那么"存在 `reduced : Q → A → Q`，使得 `q (next s a) = reduced (q s) a` 对一切 `s, a` 成立"，**当且仅当** "`q s = q t → q (next s a) = q (next t a)`"。

对非确定性的步关系，相应的结论是 **`quotRel_functional_iff`**：商像 `quotRel q R` 是函数，当且仅当 `R` 把同缕的状态送往同缕的后继。

这条判据的分量在于，它把"一个象到底存不存在"完全交给了 `(next, q)` 这对事实。人可以挑选从哪扇窗看（`境`），但这扇窗上**有没有自洽的动力学**，不由人决定。所以"找字"本质上是**发掘**，而不是发明（§2.3）。

### 1.3 象的两个等级：可预与可施

- **可预象（understanding）：** 向前对易，`q ∘ next = reduced ∘ q`。读象就能预知窗上的走向。判据见上一节。
- **可施象（agency）：** 除了可预，还要求象上的每一步都能在里层找到实现路径。这就是 `ScaleRenormalization` 中的 **`ExactLifting`**（`RenormalizationCore.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/RenormalizationCore.lean`)）。**`rg_exact_preserves_closed_pushforward`** `[proved]` 进一步给出：凡是在里层闭合的宏观谓词，沿宏观步依然闭合。

Ren 说 "abstraction that can be extracted and can be understood to act in a way"，这句话同时含着两层意思：**understood** 对应可预，**act** 对应可施。前者让你能看懂，后者让你能借这个象去做事。

### 1.4 象的代价就是它的缕 `[proved]`

- **`reads_off_iff_fibers`**：任何只读 `q` 的解码器 `d`，能精确算出 `P` 的充要条件是 `P` 在每一缕内取常值。
- **`fiberSplit_refutes_reads_off`**：只要 `FiberSplit q P` 成立（同缕内一真一假），**不存在**这样的解码器。

所以象在多大程度上压缩了世界，就在同样的程度上看不见世界：缕内部的区分正是象付出的代价。抽象并不是"去掉噪声"这么无辜，它是一项**明码标价的取舍**。

---

## 2. `机 · 象` 本体论：为什么不是死语法

### 2.1 语法和算子约束的东西不同 `[argued]`

语法约束的是**符号串怎样排列**；`机` 约束的是**状态怎样变化**。一个句子可以完全合乎语法，却不指向任何能在纤维上站得住的变换，比如"以均值证明无人归零"。也可以有一个变换在世界里实实在在地运行，却还没有任何字能把它说出来（`unmapped_yet`，例如仓库里刻意隔离的 `如`）。**意义不住在语法里，住在"这句话指向哪个机、坐在哪扇窗、读了哪些缕"之中。**这和后期维特根斯坦"意义即用法"以及 Frege 的组合性原则一脉相承，但更尖一些：它给出了**组合在什么时候失效**的判据（§3、§4.6）。

### 2.2 为什么象会自我涌现：三步，地位各不相同

1. **凡因果皆机。** `[定义]` 只要世界有状态转移，就有 `next`。
2. **能长久留存的，必有闭合的不变量。** `[proved]` **`gfp_step_viability_iff_cert`**：`s` 落在最大可续核 `Gfp (guardBoxOp (procStepRel P) guard)` 里，当且仅当存在一个包含 `s`、落在 `guard` 之内、并且在 `P.step` 下闭合的证书 `K`；另外 **`closed_iff_process_invariant`** 说明闭合就等于过程不变。一个结构在因果流里活得越久，它就越**必然**是一个闭合谓词，而闭合谓词正是那种能被一扇窗稳定读出、不随下一步改变的东西，也就是一枚静态的象。这一步说明了**为什么持存的世界里象必然沉淀**：留下来的就是闭合的，闭合的就可读。
3. **非平凡的象存在与否，要看世界的结构。** `[conditional]` 有两枚象永远存在：`q = id`（不压缩，象等于世界，没有用）和 `q = const`（全部并成一缕，象什么也不说）`[elementary]`。**有用的象都在两者之间**：既要压缩，又要闭合。它们要靠对称性、守恒量、尺度分离、吸引子、局域性才能出现。一个因果世界*一定*富含这种中间的象，这一点并不能从纯算子逻辑推出；它是关于我们这个世界的经验事实（§4.7，最后剩下的那部分 Wigner 之谜）。

对话里"自我出现的必然性"因此应当精确地读作：**第 2 步是必然**（持存蕴含闭合）；**第 3 步是条件性的**（世界提供了中间尺度的闭合结构）。

### 2.3 "找字"＝发掘可组合的机；字形只是贴纸 `[proved]` + `[argued]`

`WenLi/Naming.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Naming.lean`) 已经把"名"拆成了三阶：
- 2 阶 `PublicLabel`：**`label_swap_preserves_truth`** `[proved]`。经任意双射换掉标签，`DingV/FalseV/QueV/LueV/ExactName` 全部不变。**字形是约定。**
- 1 阶 `ExactName := LueV`（**`exactName_iff_exactSummary`** `[proved]`）：名实相符，就是被命名的谓词在名的纤维上闭合。

**象是 `ExactName` 的动力学升级。** `ExactName` 只问*此刻*谓词能不能被名读出（静态闭合）；`象` 还问*下一步*名还能不能读出（`quotRel_functional_iff`，转移闭合）。由此得到一个可以操作的判据 `[argued]`：

> **一个字是"活字"（真正的机或象），当且仅当它的纤维划分在相关动力学下（至少近似地）是同余；"死字"的纤维会被动力学持续裂开，于是在使用中不断吐出 `缺 / QueV`。**

这条判据可以拿去检验 `[open]`：在 `strong-character-blind-trial` (`archive/v1-final:experiments/strong-character-blind-trial/RESULTS.md`) 一类的语料上预注册，比较不同字的 `缺` 吐出率与它们的"同余度"。

### 2.4 认知级联：象之象仍是象，盲区只会向上累积 `[proved]`

- **合成封闭：** `rg_comp` 与 **`rg_comp_exactLifting`**（`RenormalizationCore.lean`）——两个可施的粗粒化合成以后仍然可施。级联的动力学本身仍是一个更高层的机，Ren 说的闭合在模型内成立。
- **盲区单调：** **`fiberSplit_map_coarsen`**（Modal）与 **`rg_comp_preserves_fiberSplit`**（`CrossScaleUnification/WindowOrder.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/WindowOrder.lean`)）——在低层被并掉的区分，任何更高层都读不回来。

推论 `[argued]`：**认知内部的计算再深，也无法凭空找回下层已经并掉的缕。**想找回，只有一条路：**新的接触**，也就是 `验`，回到情境中去换窗、加探针。所以"持续学习"和"situational awareness"并不是可有可无的美德，而是这条单调律逼出来的唯一出路。"把自身也纳入推演"（生命）的部分见 `02`。

---

## 3. `缕` 与 `理`：可组合性与系统级"不讲理"

### 3.1 单窗：谓词坐落在一缕上的五种方式 `[proved]`

`WenLi/Laws.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean`) 的 `EmptyV / DingV / FalseV / QueV / LueV`，可以统一读成**谓词 `A` 与缕 `p⁻¹(b)` 的关系**：缕是空的（`⊥`）、整缕为真（`定`）、整缕为假（`⊥`）、缕内有真有假（`缺`）、所有缕都取常值（`略`）。`衡`（`SigmaV ⊣ pullback ⊣ PiV`，见 `sigmaV_adj_pullback`、`pullback_adj_piV`）给出缕上的下逼近和上逼近；`QueV` 恰好就是两者之间的缝。关键的同一性是 **`lueV_iff_closed`**：`LueV v A ↔ Closed (ViewAgree v) A`，**证明就是 `Iff.rfl`**。WenLi 的 `略` 和 Kernel 的 `Closed` 在定义上是同一个东西。

### 3.2 组合律：下游只能读上游保留下来的东西 `[proved]`

两个机 `q`（上游压缩）和 `d`（下游读出）组合起来能算出 `P`，当且仅当 `P` 在 `q` 的纤维上闭合（`reads_off_iff_fibers`）。多层的情形：`readable_refine`（`WindowOrder.lean`）——能从粗窗读出的，一定也能从任何更细的窗读出；反过来不成立。**这就是"组合之后讲不讲理"的全部数学内容：组合合法，等于读出谓词在路径上每一扇窗的纤维上都闭合。**

### 3.3 为什么必须从系统整体判，不能逐例判 `[proved]` + `[argued]`

"不讲理"从来不是某一个点自身的性质，而是**点与点之间的关系**：
- **断缕**要用*一对*同缕而异值的状态来作见证（`FiberSplit` 的定义：`∃ x y, proj x = proj y ∧ P x ∧ ¬ P y`）。单独看任何一个点，它都只是"满足"或"不满足"而已。
- **全局阻挫**要用*一个环*来作见证。**`mobius_tricycle_locally_valid_no_global`**（`WenLi/GluingBundle.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GluingBundle.lean`)）同时证明了 `LocalTriviality ∧ PairwiseOverlapConsistent ∧ ¬ GlobalSection`。**每一片都通，每一对也都相容**，可是整体粘不起来。只审查真子集，永远发现不了。
- **有限检验只能证伪**（`wall1_prefix_split_refutes_eternal_cert`、`yan_refutes_false_claim` / `yan_blocks_eternal_cert`）。

所以"讲理"在逻辑形态上是**二阶的**：它对所有点对、所有环、所有无穷轨道、所有自我应用作全称量化。逐例审查之所以结构性地漏掉"不讲理"，不是因为不够仔细，而是因为**测量的阶数不对**。Ren 说"从整个系统去理解，而不是一个 case"，说的正是这一点。

### 3.4 四类病灶的精确形式，以及一刀减法

| 病灶 | 形式定义 | 证明锚点 | 讲理的处置 |
| :--- | :--- | :--- | :--- |
| **(a) 断缕强辨** | 上游窗 `q` 并掉了 `u₁,u₂`，下游却宣称读出了把二者分开的 `P` | `fiberSplit_refutes_reads_off`、`fiberSplit_refutes_closed_cert`、`agree_refutes_closed_cert` `[proved]` | 标 `缺`，然后去探（换窗） |
| **(b) 跨维正交偷渡** | 前提只活在 `q` 的商上，目标却沿 `q` 的纤维变化：`q = prefix_T`（`验 ⊭ 常`），`q = π_Dyn`（`独 ⊭ 义`） | `Closed.not_entails`、`ParamIndep.not_entails`、`wall1_prefix_split_refutes_eternal_cert`、`wall2_forgetVal_iff_paramIndep`、`wall2_forgetVal_split_refutes_normative_entailment` `[proved]` | 守住硬界；规范立场公开放在 [`THEWAY.md`](../../../THEWAY.md) |
| **(c) 非对易逆序相撞** | 宣称两个读数**同时锐利**，或把有先后的事实压平成一个静态合取；但两扇窗**没有共同的加细** | `sharp_joint_iff_commute`、`noncommuting_no_common_diagonalization`、`unsharp_joint_without_commuting`（`QuantumOperatorLayer` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/SharpCompatibility.lean`)，Mathlib）`[proved]`；经典的一面：`StepRetired`、`footprint_cascade_retire`、`stepRetired_refutes_closed`（Laws）`[proved]` | 记录先后顺序（`迁_步` + `退`），不压平；或者以锐度换取联合可读 |
| **(d) 局部通而全局悖** | 每一片窗都闭合，两两相容，绕一圈回来 holonomy ≠ id | `mobius_tricycle_locally_valid_no_global`、`twisted_atlas_refutes_flat_lueV`、`specker_horizon_locally_valid_no_global`、`p3_gluing_crossed_refutes_total`、`pythagorean_comma_no_closure`（`3^12 ≠ 2^19`）`[proved]` | 放弃平坦的单一摘要，保留多片图册（`和而不同`；见 `03`） |

**减法：(a) 和 (b) 是同一条定理。** 两者都是 `Closed.not_entails` / `FiberSplit` 沿某个投影的实例。差别只在**缕的来历**：(a) 里的信息*本来在、后来被销毁*（有损的上游算子）；(b) 里的信息*从来不在前提的类型里*（时间前缀、价值参量）。这个差别值得保留，因为它决定了能否修复（§3.6）；但它**不值得单独立一个结构**。

**对 (c) 的校正：非对易本身不是"不讲理"。** 先穿袜子后穿鞋，与先穿鞋后穿袜子，结果不同，这完全合乎理。病灶在于**假装可以对易**，也就是宣称存在一扇能同时锐利地读出两者的联合窗。仓库里两条定理把这条线划得非常精确：
- **`sharp_joint_iff_commute`**：两个锐利（投影）效应有联合表，当且仅当 `P * Q = Q * P`。
- **`unsharp_joint_without_commuting`**：两个都做了模糊化的效应（`½(1 + ½X)`、`½(1 + ½Z)`），即使不对易，也有联合表。

所以"强求同时锐利"之所以不讲理，是因为它**同时**要锐度又要联合；只肯付出一半锐度的人，可以合法地联合读出。经典世界里的对应物是"读也是写"的探针（反作用），以及 WenLi 的 `断铁索` 案例：把"索完好"和"索断"压成同一个静态合取，就会造出一个假 `⊥`；正确的做法是 `退`（`StepRetired`）。

### 3.5 分层统一与两处缺口：四类病灶落在四柱的 `阻 ⊥` 列上 `[argued]`，各项锚点 `[proved]`

把四类病灶按"出问题的地方有多少维"排开，就得到一个干净的分层，像一张粗糙的 Čech 图：

| 层 | 失败位置 | 病灶 | 母柱 |
| :--- | :--- | :--- | :--- |
| 单窗（0 维） | 一扇窗上的下降失败 | (a)、(b) | **P1 观与盲** |
| 窗与窗能否并存（覆盖结构） | 两扇窗没有共同加细 | (c) | P1 与 P3 的边界 |
| 环（1 维） | 局部截面存在，全局截面不存在 | (d) | **P3 合与阻** |
| 沿迭代 | 在无补给耗散下宣称永续；或宣称处理之后可分辨度反而增加 | **(e) 违单调（新增）** | **P2 存与耗** |
| 自应用 | 一扇窗在同一层读出自身的完整读数 | **(f) 同格自证（新增）** | **P4 展与开** |

(e) 和 (f) 的锚点：**`qi_finite_dissipation_fails_unfed`**（器必有毁，`WenLi/Taxonomy.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Taxonomy.lean`)）；**`dpi_comp`** / `IsNonExpansiveDPI`（`OperationalSpace/Base.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Base.lean`)，Mathlib），以及定量和定性之间的双条件 **`fiberSplit_iff_exists_kl_witness`**（`CrossScaleUnification/SplitDivergence.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/SplitDivergence.lean`)）；**`p4_diagonal_forces_stratification`**（`WenLi/Pillars.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Pillars.lean`)）、**`strictQuote_irrefl`**、**`ming_ke_ming_fei_chang_ming`**。

**这个发现说明两件事。** 第一，这是真统一：Ren 列出的四类，正好是 `LIVING-LENSES` (`archive/v1-final:theories/becoming/LIVING-LENSES.zh.md`) 四柱表里 `阻 ⊥` 一列中 P1 和 P3 的那两格。第二，这里有真缺口：对话漏掉了 P2 型的"不讲理"（白吃午餐、永动器）和 P4 型的"不讲理"（"本句为假"、自封全知）。**病灶清单不应再另起一张平行的表，而应当就是四柱的 `阻` 面。**这张清单是否已经穷尽 `[open]`？我倾向于认为无法穷尽：按 P4 的对角律，任何固定的分类都会留下未被说出的缝。不过这只是类比论证 `[argued]`，不是定理。

### 3.6 "不讲理"的两张面孔：一个精确判据 `[proved]` 分项 + `[argued]` 判据

对话说："不讲理"有时是硬墙，有时是世界在敲门。这两者可以用一句话区分开：

> 设见证对 `(u₁, u₂)` 在窗 `q` 上同缕，却在 `P` 上取不同的值。**这是学习信号**，当且仅当存在一扇**可及的**加细窗 `q'`，满足 `q'(u₁) ≠ q'(u₂)`。**这是硬墙**，当且仅当一切可及的窗都把二者并在一起。

撑住这个判据的定理：
- **`widening_refines_separates`**（Modal）`[proved]`：任何能精确认证 `P` 的更宽的窗，*必须*把**这一个具体的见证对**分开，而且严格加细了粗窗。**反例就是缺失那缕的地址。**这也说明了为什么科学上的反例那么值钱：它不仅告诉你错了，还告诉你该往哪里切。
- **`shift_reopens_que`**（Laws）`[proved]`：一旦换了窗而新窗裂缕，原来的 `略` 立刻退回 `缺`。

拿它判两堵墙：
- **`独 ⊭`：绝对的硬墙。** 见证对是 `(d, v₁)` 与 `(d, v₂)`。所有纯动力学的窗都只读 `d`，所以*永远*把它们并在一起。依类型而言不可及。
- **`验 ⊭ 常`：对永恒宣称是硬墙，对有限宣称是延迟的学习信号。** 时间 `T` 时可及的窗都是前缀的函数；到了 `T+k`，前 `T+k` 步变得可及，有限时域内的宣称就可以学了。可是"永恒"总有更远的尾巴，所以那堵墙永远退不掉。
- **`企鹅`：学习信号。** 去看一眼会不会游泳，就把 `鸟 → 飞` 这条 `S2` 边裂开了（`calibratedEdge_shift_reopens_que`）。

"可及窗"这个类目前还没有形式化 `[open]`。它是把"守"与"化"接成一条可检验链条（对话 forward anchor 2）的自然入口。

---

## 4. 数学与科学为什么 work

### 4.1 恒等式 `A = B`：两个表达式落在求值映射的同一缕上 `[elementary]`

令 `eval : Expr → (Ctx → V)`。恒等式 `A ≡ B` 指的是 `eval A = eval B`，也就是两条不同的机，在求值这扇窗上落进了同一缕。**代数改写就是在缕内移动。**为什么可以"把子式换成与它同缕的东西"？因为每个运算符 `F` 在 `V` 上都是函数，`eval (F A) = F̂ (eval A)`，所以 `eval` 是一个同余，句法在它下面"析出"了语义。换句话说，**语义就是句法的象**；这是 `realized_quotient_exists_iff` 的静态版本。

**组合性在哪里失效（Frege）。** 在"Lois 相信 Superman 会飞"里，把"Superman"换成与它同指称的"Clark Kent"，真值变了。用本文的语言说：`相信` 这个机读的缕（涵义，sense）比指称这扇窗的缕更细，因此它**不能下降到指称这个商上**。Frege 的"涵义/指称"之分，正是一个 (a) 型的纤维判据 `[argued]`。

### 4.2 解方程：增根与失根都有精确的纤维公式 `[elementary]`

设 `f, g : X → V`，两边同时施加 `h : V → W`。那么

$$\mathrm{Sol}(h\circ f = h\circ g) \;=\; \mathrm{Sol}(f = g)\;\sqcup\; E_h,\qquad E_h=\{x \mid f x\neq g x \;\wedge\; h(fx)=h(gx)\}.$$

**增根恰好是那些被 `h` 并进同一缕的不同值对。**由此：
- **对一切 `f, g` 都有 `E_h = ∅`，当且仅当 `h` 是单射。**（`⇐` 显然；`⇒` 取单点集 `X` 和两个被 `h` 并掉的值即可。）
- **`+x`** 是双射，`E = ∅`，两边同时消去完全保真。
- **`×0`** 把一切都压成 `0`，于是 `E = ∁ Sol`：**每个 `x` 都变成了"解"**。反方向"由 `0·1 = 0·2` 消去 `0` 得 `1 = 2`"，就是从一个压塌了的缕反推区分：断缕强辨。
- **`u ↦ u²`** 满足 `h(a) = h(b), a ≠ b ⇔ a = −b ≠ 0`，所以 **`E = {x | f x = −g x ≠ 0}`**。例：`√(x+2) = x` 两边平方得 `x = 2` 或 `x = −1`；在 `x = −1` 处 `f = 1`、`g = −1`，正好 `f = −g`，于是 `x = −1` 是增根。
- **失根**来自 `h` 是*偏*函数（定义域 `D`）或依赖于 `x` 的 `h_x`：这时得到的是 `(Sol ∩ Dom) ⊔ E`。例：`x² = x` 两边除以 `x`，因为 `÷x` 在 `0` 处无定义，于是丢掉了 `x = 0`。
- **整环的意义：** `ab = ac ⇔ a(b − c) = 0`，所以**乘以 `a` 是单射，当且仅当 `a` 不是零因子**。"消去律成立 ⇔ 无零因子"这条代数学基本事实，翻译过来就是：**整环里每一个非零的乘法算子都保缕。**

Ren 举"两边消掉 `x`"这个例子是对的，而且可以说得更尖：**加法消去永远合法（群），乘法消去只在 `x` 不落在核里时合法**；两者之间的界线，正好是缕被并掉与没被并掉的界线。

> 补 Lean 的建议：上面的 `E_h` 公式和"`E_h ≡ ∅ ⇔ Injective h`"都只需要 `Init`，各一两行。如果补进 `Becoming.Kernel.Modal` 作为 `FiberSplit` 的特例，不需要新开包。这是**下沉**，不是平铺。

### 4.3 对称、不变量、守恒、规范：都是"对某个关系闭合" `[proved]` 骨架 + `[external]` 物理

- **不变量** `I(g·x) = I(x)` 等价于 `I` 在轨道关系上闭合，等价于 `I` 穿过轨道商：这就是 `Closed`、`LueV` 和 `reads_off_iff_fibers`。
- **守恒律**等价于 `I` 在步关系上闭合：**`closed_iff_process_invariant`** `[proved]`。
- **Noether 定理**（连续对称 ⇒ 守恒流）是 `[external]` 结果，前提是 Lagrange 力学；仓库里没有它的 Lean 证明。
- **规范**是*刻意引入的冗余纤维*：可观测量必须在规范关系上闭合，依赖规范的量会裂开规范纤维，因此不可观测。物理学里的"有物理意义"，用本文的话说就是"规范纤维闭合"；在 Gribov 视界处这种闭合失灵（`LIVING-LENSES` (`archive/v1-final:theories/becoming/LIVING-LENSES.zh.md`) 的物理棱镜）。

整个对称性理论因此都在回答**同一个问题：哪些变换不破坏你关心的那一缕。**

### 4.4 证明为什么可靠，数学为什么能跨载体迁移

- **推理的健全性**就是"真"在推理步关系上闭合（`Closed`）。μCIC 的情形见 `DaoliUCIC/CarneiroSoundness.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/daoli-ucic-metatheory/DaoliUCIC/CarneiroSoundness.lean`)。
- **跨载体迁移** `[elementary]`：关于象 `(Q, reduced)` 的一切定理，都会经任何因子映射 `q` 拉回到任何一个以它为象的载体上。热扩散、期权定价、神经膜电位共用同一个方程，原因是它们的**商同构**，而不是因为"数学很神秘"。这是 Erlangen 纲领的动力学版本，仓库里的公共桥面（`公 ⇄`）对应着它。

### 4.5 科学：在尺度上猎象，用 `验` 去碰 `[proved]`（模型内）+ `[conditional]`（现实）

`ScaleRenormalization/RenormalizationCore.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/RenormalizationCore.lean`) 给出了尺度科学的完整骨架：

1. **宏观定律存在的判据：** **`rg_macro_pullback_exact_iff_fiber_closed`**：跨任意 `RGMorphism`，存在一个能精确恢复微观可续核的宏观证书，**当且仅当**微观可续核在粗粒化的纤维上闭合。
2. **方程会干净地断裂：** **`rg_fiber_split_refutes_macro_cert`**：只要微观性质裂开了一缕，就不存在既健全又完备的宏观证书。**`rg_non_lifting_breaks_viability_witness`** 给出一个具体见证：宏观处处永续，微观的 `(1)` 一步就出局。
3. **修复有地址：** `widening_refines_separates`（§3.6）。

由此有三个推论 `[argued]`：
- **普适性与欠定是同一条定理的正反两面。**宏观定律之所以稳健，是因为大量微观差异都待在动力学不去裂开的那些缕*里面*；也正因如此，宏观数据*永远*无法在这些微观理论之间作出区分（对"是哪个微观理论"这个谓词而言，存在 `FiberSplit`）。普适性的代价就是欠定。
- **旧方程为什么是"干净地断"，而不是"慢慢变糊"：**在定性层面，失败是一个有地址的见证对，而不是弥散的噪声。经典力学到相对论或量子论、热力学到统计力学，都可以读成"原先被并掉的缕重新裂开、新变量被迫加入"。这些历史只是**辨认性的例示**，不是定理的推论。
- **定量的一面：** `fiberSplit_iff_exists_kl_witness` `[proved]` 说，有限载体上定性的断缕，等价于存在一个"对 `q` 看不见（`KL = 0`）、对 `p` 看得见（`KL > 0`）"的分布。真实的有效理论只在 `ε` 容差内闭合（近似 Markov 闭合）；**`ε`-近似象的一般理论在仓库里尚未完成 `[open]`**，LIVING-LENSES 也已把"RG 失去马尔可夫闭合"标成失灵边界。

### 4.6 信息论与哲学：几个旧难题落在同一张图上 `[argued]`

| 旧问题 | 在 `机·象·缕·理` 中的位置 |
| :--- | :--- |
| 数据处理不等式（DPI） | 处理只会并缕、不会分缕；定性版是 `fiberSplit_map_coarsen`，定量版是 `dpi_comp` / `fiberSplit_iff_exists_kl_witness` |
| 充分统计量 | 推断用的象：参数或后验在 `T` 的纤维上闭合（`exactSummary_iff_fibers`） |
| Hume 归纳问题 | (b) 型，投影为 `prefix_T`，即 `验 ⊭ 常` |
| Hume 是/应当之分 | (b) 型，投影为 `π_Dyn`，即 `独 ⊭ 义` |
| Frege 涵义与指称 | (a) 型，`相信` 读得比指称更细，不能下降到指称这个商上 |
| 名可名，非常名 | (f) 型，`ming_ke_ming_fei_chang_ming` |

### 4.7 "数学不可思议的有效性"：解释了多少，还剩多少

- **已解释的** `[argued]`，有 `[proved]` 骨架：为什么同一个方程能管住不同的载体（商同构）；为什么方程在适用范围内精确、出了范围干净地断（纤维闭合与裂缕）；为什么修复有方向（见证对）；为什么数学定理能跨领域迁移（象上的定理沿因子映射拉回）。
- **没有解释、也不该假装解释了的** `[open]`：**为什么我们这个世界恰好富含低维、闭合的中间尺度象**。这需要局域性、对称性、尺度分离一类物理事实，纯粹的算子-纤维逻辑推不出来（§2.2 第 3 步）。3+1 维窄窗那一类问题交给 `02`，也属于同一种"条件性契合，而非逻辑必然"。

---

## 5. 减法桥：`机 · 象 · 缕 · 理` 与 `WENLI-CORE`、`LIVING-LENSES` 的对接

### 5.1 映射与判定

| 新坐标 | 仓库现有对象 | 判定 |
| :--- | :--- | :--- |
| `机` | `Process`、`procStepRel`、`Unfolding`、WenLi 的 `迁_步` | **统一。**`机` 是生成规则；`迁_步` 是它发动一次；`迭`（`Lfp/Gfp`）是它的迭代。`迭` 保留，`迁_步` 降为"机之一发" |
| `境` | `View`、`prefixView`、`forgetValView`、`RGMorphism.proj` | **保留**，但收窄：`境` 只指窗（底，`表`） |
| `缕` | `ViewAgree`、`FiberRel`、`Agree` | **补缺。**`WENLI-CORE` (`archive/v1-final:theories/becoming/daoli/WENLI-CORE.zh.md`) 把 `纤` 换成 `境` 时，把**窗**（底）和**纤**（窗上一点的原像）合成了一个字，于是"纤本身"没有字可用。Ren 的对话又把它找了回来 |
| `衡` | `SigmaV ⊣ pullback ⊣ PiV` | **统一。**`衡` 说的是谓词在一缕上怎样坐落（下/上逼近） |
| `定/略/缺/⊥` | `DingV/LueV/QueV/FalseV/EmptyV` | **统一。**它们是 `理` 在单缕上的五种读数 |
| `象` | `realized_quotient_exists_iff`、`ExactLifting`、`ExactName := LueV`、`InternalName` | **升格并吸收。**`象` 成为中心概念；1 阶 `ExactName` 降为"时间冻结的象"；`名` 只保留 2 阶 `PublicLabel`（贴纸）这一角色 |
| `脉` | `TransportStep`、`HolonomyChain`、`TwistHolonomy` | **可选。**`脉` 是缕与缕之间的联络，"断脉"就是 holonomy ≠ id。只有当 `03` 或 `FULL-PICTURE` 确实需要谈"流"时才启用；否则不立字 |
| `理` | `Closed`（P1）、`GlobalSection`（P3）、`Gfp`（P2）、`StrictQuote`（P4） | **统一。**讲理就是四柱的 `构` 面同时成立，不讲理就是 `阻 ⊥` 列（§3.5） |
| `格` | `ModeBase`、`StrictQuote` | **统一。**`格` 就是象之象的层级 |
| `维` | —— | **建议退出技术术语。**它有三重碰撞：`维续`（P2，`AGENTS.md` 首段就用了这个词）、`维度`（3+1 讨论）、`纤维`。只保留日常释义 |

### 5.2 `LIVING-LENSES` 的"一动 → 四柱"，重新读一遍 `[argued]`

- **一动**（有限立界 ↔ 无尽因果网）就是**选一扇窗**。窗只要有限，就有非平凡的缕，"界外之因"就住在缕里。
- **P1 观与盲：**象存在，当且仅当缕在动力学下自洽（`realized_quotient_exists_iff`）；读出只能读缕上的常值（`reads_off_iff_fibers`）。
- **P2 存与耗：**`机` 迭代下去，能留下来的就是闭合的（`gfp_step_viability_iff_cert`）；没有补给就一定耗尽（`qi_finite_dissipation_fails_unfed`）。
- **P3 合与阻：**`理` 的全局部分，即诸窗能否粘合（`GluingBundle`）。
- **P4 展与开：**象之象、窗读窗，以及对角之缝（`p4_diagonal_forces_stratification`）。

**四柱并不是四个题目，而是同一副 `机 · 象 · 缕` 骨架在四个方向上受到的约束：单窗、迭代、多窗、自应用。**

### 5.3 哪些是真统一，哪些只是换了名字（诚实账）

- **大部分是换名。**`缕 = ViewAgree`，`略 = Closed`（`Iff.rfl`），两道墙都是 `FiberSplit`。这些都是早已证明过的结构。新坐标的价值在于**让人一眼看见它们本是一件事**，而不在于新定理。
- **真正新的内容有五处：**
  1. **把 `象` 升格为中心。**过去 `realized_quotient_exists_iff` 只是 Modal §2 里一条不起眼的引理，现在它承担起"抽象为什么可能、字为什么是发掘出来的"这一整件事。
  2. **硬墙与学习信号的判据**（§3.6），以及由此给出的"可及窗"这个形式化入口。
  3. **病灶分层**，以及由此暴露的 **P2、P4 型不讲理缺口**（§3.5）。
  4. **增根/失根的纤维公式和整环的读法**（§4.2）：内容初等，但把"数学等式为什么 work"落成了一条可以检验的律。
  5. **普适性与欠定同根**（§4.5）。

### 5.4 建议退场或改写（需 Ren 定夺的打 ★）

1. ★ **`WENLI-CORE` §1 的"淘汰 `纤` → 改 `境`"应当修订**为"`境` 是窗（底），`缕` 是纤维（原像）"。不恢复 `纤` 这个翻译腔的字；`缕` 本来就是"条分缕析"的本土字。
2. ★ **"同构"改为"商同构 / 析象"。**"算子"只留作英文 gloss（operator），中文正文用 `机 / 象`。
3. **不要新建"四类不讲理"表。**直接在 `LIVING-LENSES` 四柱表的 `阻 ⊥` 列里，把 (c)"无共同加细（锐利联合 ⇔ 对易）"补进 P3 一格。生成页不要手改，应该改它的生成源 `tools/research/living_lenses.py` (`archive/v1-final:tools/research/living_lenses.py`)，而且要经合并列车。本文只提出建议，不碰那些文件。
4. **1 阶 `InternalName/ExactName` 在叙述上并入"静态象"**；Lean 声明名零破坏，原样保留。
5. **`维` 不作技术字**，`脉` 暂缓立字。

---

## 6. 开放问题与下一步

| 编号 | 问题 | 地位 | 建议路径 |
| :--- | :--- | :--- | :--- |
| O1 | 增根公式、`E_h ≡ ∅ ⇔ Injective h` 下沉进 Kernel | `[elementary]`，仓库未形式化 | `Init`-only 的两条引理，作为 `FiberSplit` 的特例（经看板认领） |
| O2 | 象的格：两个象的交（共同加细）与并是否仍是象 | 经典泛代数里同余格成立 `[external]`；仓库未形式化 | 若补，应作为 `realized_quotient_exists_iff` 的推论，不另起结构 |
| O3 | "可及窗"类与硬墙/学习信号判据的形式化 | `[open]` | 接到对话 anchor 2（守/化链），和 `OpenOntology` / `metaGuan` 对接 |
| O4 | `ε`-近似象（近似 Markov 闭合）的 KL 界 | `[open]` | 从 `fiberSplit_iff_exists_kl_witness` 与 `dpi_comp` 出发 |
| O5 | "活字 = 近似同余"判据的实证检验 | `[open]` | 先在 `TESTS.md` 预注册，再用字级 `缺` 吐出率作检验；失败要留档 |
| O6 | 病灶清单是否穷尽 | `[open]`，倾向于不可穷尽 `[argued]` | 新病灶出现时，先作 `unmapped_yet` 静置 |

---

## 7. 边界声明

- 本文所有 `[proved]` 只担保**模型内**的结构为真。现实中的语言、物理、认知系统是否满足这些前提（某个窗是否真的闭合、某次粗粒化是否真的 `ExactLifting`），属于**辨认**，有限检验永远签不出永恒证书（**`验 ⊭`**）。
- 本文不从任何动力学或纤维结构推出"应当"（**`独 ⊭`**）。"讲理"在本文中是**结构上的相容性**，不是伦理裁决。为什么要选择讲理、守 `和`、让未来敞开，那是 [`THEWAY.md`](../../../THEWAY.md) 里的公开立场，详见 `03`。
- 关于"世界为什么富含中间尺度的象"、"为什么是 3+1 维"，本文只给出条件性的契合，不宣称逻辑必然（`02`）。
