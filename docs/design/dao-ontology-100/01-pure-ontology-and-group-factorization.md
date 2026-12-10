# 01 · 纯本体与群分解：十四原子、`Gr_格((∫_境 衡) ⋈_lax 迭)`、`归 ∘ 契 ∘ 属` 与上下贯通

> **地位：** Wave-1 交付，作者 `foundations-opus`，日期 2026-12-10。本文配套的 Lean 模块是 `WenLi/GroupFactorization.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GroupFactorization.lean`)（718 行，sha256 `99ade795…2465a`）。
>
> **标签：** `[proved]` 指本模块或仓库中已有的 0 公理 Lean 证明；`[argued]` 指数学论证，尚未形式化；`[open]` 指未决问题。两条硬界：有限检验签不出永恒证书（`验 ⊭`），纯动力学推不出应当（`独 ⊭`）。
>
> **范围：** 按要求，本轮**没有**接入 `WenLi.lean`、`check_wen_li.py`、`test_wen_li_tampers.py`，这些留给 Wave 2。编译与公理审计用的是单文件流程，复用了 `check_wen_li.py` 的 `LEAN_PATH`、工具链 `v4.30.0-rc2` 和 `-DwarningAsError=true`，具体见 §7。

---

## 0. 一句话

四律 `境 · 衡 · 迭 · 格` 之外不另设第五轴。整个本体由十四个原子和两个模式翼生成。其中有三件事是核心：
- 把一个系统粗粒化成它的"象"，严格地分成三步：`归`（商）、`契`（同构）、`属`（嵌入）；
- 这三步可以沿上下尺度一层层串接，`缕` 就是每一层 `归` 的纤维；
- 嵌入要能把一条律搬过去，单射是不够的，还要求回读本身是一个 `象`。

这三件事现在都有 0 公理的 Lean 证明。

---

## 1. 十四原子与两个模式翼

| 律 | 原子 | 唯一数学接口 | 不可约性 / 分离见证 |
| :---: | :---: | :--- | :--- |
| **境** | `群` | 载体，以及可选的群作用 `CarrierGroupSys` | 删掉它就没有对象 |
| | `化` | 态射：`id` 与复合 `∘`（复合不可交换） | 删掉它就没有投影、商与等变映射 |
| | `境` | 窗 `View 里 表` | 同一载体上，`id` 窗（`定`）与 `fst` 窗（`缺`）若无此原子便分不开（`OperatorFiber.same_carrier_distinct_views_witness`） |
| | `合` | **只**含有限积 `(×, ⟨,⟩, π₁, π₂)` 与合取 `∧` | 图册与和乐都在上层显式展开，不藏进 `合` |
| **衡** | `同` | `Eq` 及其传递（由它诱导出 `ViewAgree` / `KerRel`） | 没有等号就分不开 `id` 与 `const` |
| | `非` | 构造性否定 | 若只剩正算子，就写不出 `缺 / 退 / ⊥` |
| | `凡` | 右伴随 `Π_v`；`λ` 是它的转置，施用是它的余单位 | `0` 公理下不能由 `¬∃¬` 推出 |
| | `有` | 左伴随 `Σ_v` | `0` 公理下不能由 `¬∀¬` 推出；`缺` 需要一个构造性的见证对 |
| **迭** | `动` | 单步关系 `R : S → S → Prop` | 见下面 `施` 一行 |
| | `施` | 外科干预 `do(i ← m')`：分通道覆写，加上写隔离 | **`passiveDynamics_not_determine_intervention`** `[proved]`：两张机制表的一切被动步都相同，但 `do(x ← true)` 的结果不同。所以 `动` 定义不出 `施` |
| | `迭` | 双不动点 `Lfp / Gfp` | 一阶逻辑下不可定义；在 `Type u` 中锚定为初代数 |
| | `量` | `OrderedScale(零, 益, 不越)`，标注尺度种类 `Nat[一, 良基]`、`Rat[δ]` | **`scaleAdd_not_determined_by_order_witness`** `[proved]`：两个真正的 `OrderedScale`，零与序都相同，加法不同，于是对同一条无补给耗散不等式给出相反的判决。只有 `不越`，判不了 `器` |
| **格** | `称` | 严格分层引用 `v < n` | **`quoteStratum_separation_witness`** `[proved]`：同层引用无自反性；没有任何布尔读者族能说出它自己的对角；上升一层，多一个码，就能说出 |
| | `愿` | 正交的价值纤维 `ModeBase.yuan [S3]` | **`valueFiber_split_witness`** `[proved]`：只依赖动力学的律与参数无关；价值目标裂开了 `forgetValView` 的纤维；任何动力学层的谓词都不可能对它既健全又完备 |
| *模式翼* | `验 [S2]` · `读 [U]` | 余下两个 `ModeBase` 构造子：`li n → yan`，不存在 `yan → li`；`du` 完全孤立 | 它们和 `称 [li n]`、`愿 [S3]` 一起组成四墙模式薄范畴（`WenLi.Laws.no_yan_to_li`、`du_isolated_in/out`） |

**DESIGN 的 16 元为什么减成 14 元** `[argued]`：
- **`者`（`Λ, ev`）不是独立原子。**`λ` 和施用分别是伴随 `p* ⊣ Π` 的转置与余单位（`UCICDerivation.piTranspose / piApp`，`[proved]`）。这个伴随就是 `凡` 本身，所以把 `者` 单列等于把同一个伴随数了两次。
- **`谓`（定义登记，`DefEnv`）是工程管道，不属于本体。**"命名"在本体里是自己长出来的：`名` 是稳定的象（1 阶 `ExactName := LueV`）；外显的字只是贴纸（`label_swap_preserves_truth`）。把登记表放进宇宙公理，正是要清除的那种 CS 污染。
- **`序` 升格为 `量`**，理由见上表的 Lean 见证。另一件事要分开说：Zeno 反例（`ℚ≥0` 上取 `耗_t = 2^{-(t+1)}`）讨论的是**良基 / 阿基米德性**，不是加法，它属于 `子 / 器` 的有限耗尽定理，由 `ScaleUnit` 负责（`physics-life-carbon`）。

---

## 2. 范畴架构：$\mathcal{O} = \mathbf{Gr}_{格}\big((\int_{境} 衡) \bowtie_{\mathrm{lax}} 迭\big)$

从内到外共四层，每层都有锚点：

1. **`境`：带显示映射与覆盖的有限积范畴。**对象是 `群`，态射是 `化`，`合` 给出有限积，显示映射是 `View`，覆盖是 `HorizonAtlas`。`[proved]` 锚点：`WenLi.Laws.View`、`joinView`、`GluingBundle.HorizonAtlas`。
2. **`∫_境 衡`：`衡` 纤维化在 `境` 之上，不是与它并列的积因子。**每一扇窗 `v` 都给出三重伴随 `Σ_v ⊣ v* ⊣ Π_v`（`sigmaV_adj_pullback`、`pullback_adj_piV`，`[proved]`）。`定 / 略 / 缺 / ⊥` 是谓词坐落在一缕上的五种方式。离开某一扇具体的窗，这些判断连类型都写不出来。
3. **`⋈_lax 迭`：松弛等变的结合子。**`迭` 是关系余代数（`动`），可以升级为分通道透镜（`施`），配上双不动点和 `量` 的耗散账本。它与 `∫_境 衡` 之间不是直积，而是要求**象方程** `v ∘ next = reduced ∘ v` 成立（`OperatorFiber.dynamicXiang_exists_iff_fiber_closed`，`[proved]`）。方程闭合就是讲理（P1/P2），方程被撕开就是断缕。本模块的 `writeIsolated_iff_readout_xiang` 把这个条件推广到了嵌入（`属`）这一侧，见 §5。
4. **`Gr_格`：双轴分级。**一根轴是载体宇宙 `体_ℓ = Sort ℓ`，另一根是模式薄范畴 `{li n} ⊔ {yan, yuan, du}` 加上严格引用 `v < n`，两轴正交。

**四律之外没有第五轴** `[argued]`：`K / 临` 是宏观 `子` 内部的一个串行截面，`名` 是与稳定宏观象契合的一个子 `子`，两者都由四律推出（`ScaleUnit`，`02`）。本模块提供的是它们共用的代数骨架：`归 ∘ 契 ∘ 属`，以及它的上下串接。

---

## 3. `归 ∘ 契 ∘ 属`：第一同构定理的本体形态

**设定**：`CarrierGroupSys G X` 表示群 `G` 作用于载体 `X`；`EquivHom A B` 表示一个群映射 `onGroup`，加上一个与之等变的状态映射 `onState`。

**主定理 `equivHom_factorizes_gui_qi_shu`** `[proved]`，0 公理（L243 (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GroupFactorization.lean#L243`)），内容如下：
- `属 ∘ 契 ∘ 归 = onState`，证明是 `rfl`；
- `归 : X₁ → Coim f` 的纤维**恰好**是 `KerRel f`（`onState s = onState t`）。这就是 `归` 的 `缕`；
- `契 : Coim f → Img f` 保持 `KerRel` 也反射 `KerRel`，并且满到像上，即 setoid 意义下的双射；
- `属 : Img f → X₂` 是单射；
- 三步**全部等变**：`归`、`契` 对诱导作用 `coimAct` 等变；`属` 对受限作用 `imgAct` 等变。

**群层（`onGroup_kernel_factorization`，L151 (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GroupFactorization.lean#L151`)）** `[proved]`：
- `ker(onGroup)` 含幺元，对乘法、逆、共轭都封闭，所以是正规子群；
- `onGroup a = onGroup b ↔ b⁻¹a ∈ ker`，即陪集恰好是纤维；
- 陪集关系与乘法相容，所以是同余；
- `im(onGroup)` 是子群。

这补上了 04 审计 B6 指出的缺口：此前只有 G-集层面的分解，没有群同态的核商。

**商的泛性质（universal property）** `[proved]`：
- **`guiUniversal_factor`**（L281 (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GroupFactorization.lean#L281`)）：对同源的任何等变映射 `h`，只要 `KerRel f ⊆ KerRel h`，`h` 就能沿 `归` 下降为 `guiDescend f h`。这个下降保持 `CoimEq`、等变，并且唯一：任何满足 `k ∘ 归 = h` 的 `k` 都逐点等于它。
- **`guiFactor_iff_kerContained`**（L291 (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GroupFactorization.lean#L291`)）：`h` 能在 setoid 意义下穿过 `归`，**当且仅当** `KerRel f ⊆ KerRel h`。这就是第一同构定理中"商"那一半的完整内容：只有存在性是不够的，还要有泛性质。

**诚实注记：**
- **商不用 `Quot`。**`Coim f` 是"同一个载体、更粗的等号"，这是一种 setoid 呈现，所以 `契` 只在 Prop 意义下是满射。如果给出像的显式截面，`sectionQi_dataIso`（L262 (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GroupFactorization.lean#L262`)）把它升级为数据层面的逆（相差一个 `KerRel`）。
- **像只对 `im(onGroup)` 封闭，不对整个目标群封闭。**`imageAct_partial_closure_witness`（L357 (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GroupFactorization.lean#L357`)）给出一个具体例子：常值映射 `() ↦ true` 的像是 `{true}`，在 `ℤ/2` 的非单位元作用下，`true` 被送出了像。
- **闭缕成象**：`kerClosed_iff_gui_descent`（L269 (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GroupFactorization.lean#L269`)）。一个谓词能沿 `归` 下降，当且仅当它在每一缕上取常值。这是直接复用 `Modal.reads_off_iff_fibers`，没有重写。
- **非属求逆，必悖**：`nonInjective_no_left_inverse`（L301 (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GroupFactorization.lean#L301`)）。非单射的映射没有左逆，"消去 `×0`"之所以荒谬，就是这个原因。

---

## 4. 上下贯通：`归₂ ∘ 归₁` 从微 `子` 到宏 `子`

**`vertical_gui_chain`**（L373 (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GroupFactorization.lean#L373`)）`[proved]`：
1. 下层的缕落在复合的缕里：`KerRel f₁ ⊆ KerRel (f₂ ∘ f₁)`。
2. **嵌套原像**：`KerRel (f₂ ∘ f₁) s t ↔ KerRel f₂ (f₁ s) (f₁ t)`，也就是 $(p_2\circ p_1)^{-1}(c)=\bigsqcup_{b\in p_2^{-1}(c)}p_1^{-1}(b)$。
3. 复合的 `属 ∘ 契 ∘ 归` 等于逐层串接的那一个。这一条是**定义性**的（`rfl`），真正有内容的串接在下面的 `coimLift_third_iso` 里。
4. 下层的盲区一定会上传（复用 `fiberSplit_map_coarsen`）。

**`nestedPreimage_disjoint_union`**（L386 (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GroupFactorization.lean#L386`)）`[proved]`：显式写出不交并。`(f₂∘f₁)(s) = c ↔ ∃ b, f₂ b = c ∧ f₁ s = b`；下层读数不同，所在的缕就互不相交。

**`coimLift_third_iso`**（L399 (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GroupFactorization.lean#L399`)）`[proved]`，即第三同构形态：`coimLift : Coim f₁ ↠ Coim (f₂∘f₁)` 是满射，保持下层核，等变；两个提升在复合层相等，当且仅当它们在下层的像 `属₁(契₁ c)` 被 `f₂` 并在一起。宏观的商就是"下层的商再取一次商"。

**`composite_split_localizes`**（L410 (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GroupFactorization.lean#L410`)）`[proved]`，前提是中层可判等：
- 复合缕上的任何一次裂缕，**要么**是下层裂缕，**要么**是上层裂缕，后者指两个下层读数不同、在上层却被并在一起。
- **屏蔽律**：如果谓词在下层的缕上取常值，那么下层的一切裂缕都被屏蔽，复合层出现的裂缕必定位于上层。

**本体读法** `[argued]`：上行的 `子` 与下行的 `缕` 对偶。`子` 通过 `归` 一层层向上串接；每一层 `归` 的 `KerRel` 就是该层的 `缕`。一个"断缕"一定能定位到具体的某一层，这正是宏观失败可以诊断的数学原因：反例不仅告诉你错了，还告诉你错在哪个尺度。`ScaleUnit` 中 `子` 的同型迭代与这里的代数骨架衔接（`02`，Carbon）。

---

## 5. 沿 `属` 迁律，以及环境旁路撕裂 `TEAR_AMBIENT_SIDECHANNEL`

**设定**：`ShuEmbed S T` 由嵌入 `emb`、回读 `read` 和 `read ∘ emb = id` 组成，所以嵌入是单射（`ShuEmbed.embInjective`）。**`ReadoutIsolated stepS stepT read`** 指每一步环境演化，经回读看都是子系统的一步；换句话说，环境里没有任何通道绕过子系统动力学去改写回读。

- **`writeIsolated_shu_transfers_law`**（L451 (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GroupFactorization.lean#L451`)）`[proved]`：在写隔离下，子系统的闭合律沿回读拉回后仍然闭合；子系统的 `Gfp` 可续性也迁移到嵌入后的状态上。
  - **适用范围：**`ReadoutIsolated` 是一种**前向模拟**。它足以搬运安全性和全称型的性质（`Closed`、`Gfp`）。存在型的活性或可达性（`Lfp`，即"能到达某处"）还额外需要**向后提升**：子系统的每一步，都能在环境里找到一步来实现它（与 `ExactLifting` 同型）。本模块没有宣称这一半。
- **跨尺度串接** `[proved]`：`ShuEmbed.comp`（L465 (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GroupFactorization.lean#L465`)）把 `S ↪ T ↪ U` 复合为一个嵌入；**`readoutIsolated_comp`**（L473 (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GroupFactorization.lean#L473`)）证明两层写隔离可以串接。由此，微观层的律经过中层搬到宏观层，只需要应用 `writeIsolated_shu_transfers_law (E₂.comp E₁)`。反过来说，只要任何一层存在旁路，就可能在这一层发生跨尺度的撕裂。
- **`writeIsolated_iff_readout_xiang`**（L498 (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GroupFactorization.lean#L498`)）`[proved]`：在确定性情形下，写隔离**等价于**回读带有一个 `DynamicXiang`（`readoutXiang`）。**律能沿 `属` 迁移，当且仅当回读是一个象。**
- **`ambient_sidechannel_refutes_naive_shu_transfer`**（L535 (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GroupFactorization.lean#L535`)）`[proved]`，有限反模型：嵌入 `s ↦ (s, false)` 是单射且有左逆；守卫 `s = true` 在子系统里闭合、永续。但环境中有一个旁路比特，它每步翻转，并在置位时向回读写入 `false`。结果是：拉回的律不闭合；嵌入态在**两步内**失去可续性；写隔离不成立。
- **`isolatedAmbient_transfers_witness`**（L560 (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GroupFactorization.lean#L560`)）`[proved]`：嵌入相同，旁路比特也相同，唯一的区别是它**不再写入**回读。这时写隔离成立，律与可续性都能迁移，说明正面定理并非空洞。**两个系统只差一个写通道，决定成败的正是写隔离。**

**导入边界** `[open]`：`check_wen_li.py` 的 `ALLOWED_ROOT_IMPORTS` 不包含 `ScaleRenormalization`，所以本模块不能导入 `SurgicalIntervention.ModularWriteIsolated`。`ReadoutIsolated` 是单通道、经回读的写隔离；多通道、逐通道的 `ModularWriteIsolated` 与它的形式桥（可以想象为：每个通道的读数都是一个 `ShuEmbed` 的回读）应当放到一个可以同时导入两者的位置，例如 v1.0 的 `Dao.Core` 迁移阶段。本轮不越界重写。

---

## 6. 四个歧字的消解

| 字 | 指什么 | 依据 | 状态 |
| :---: | :--- | :--- | :--- |
| **`施`** | 外科干预 `do(a)`：分通道覆写加写隔离 | 本模块 `passiveDynamics_not_determine_intervention`；`SurgicalIntervention.passive_closed_not_entails_surgical_quotient` | `[proved]` 分离 |
| **`投`** | μCIC 的 `app`，即余单位施用 | `UCICDerivation.piApp` | ★ **需要 Ren 确认**：`WENLI-CORE` (`archive/v1-final:theories/becoming/daoli/WENLI-CORE.zh.md`) §6.2 的 v1 选字是 `施 = app`（当时留了 `施/投` 二选一的口子）。把 `app` 改成 `投` 会改动一个已获 Ren 确认的选择 |
| **`量`** | 取代裸 `序`：`OrderedScale(零, 益, 不越)` 加尺度种类 | `scaleAdd_not_determined_by_order_witness` | `[proved]` 分离 |
| **`而`** | 不可交换的串行复合，与可交换的 `合 / 且` 严格分开 | `EquivHom.comp` 的复合顺序；`mechStep` 中先定 `x` 再由新 `x` 定 `y`；`QuantumOperatorLayer.sharp_joint_iff_commute`；`Laws.StepRetired` | `[argued]`：语义已经分开；"`而` 作为表层字"的路由属于工程层 |

---

## 7. Lean 声明台账（全部 `#print axioms` = `[]`）

单文件流程：`check_wen_li.ensure_prereq_oleans` → 编译 `Laws → Naming → Taxonomy → GluingBundle → OperatorFiber` → 以 `-DwarningAsError=true` 编译 `GroupFactorization`（**0 输出、0 警告**）→ 用临时审计文件 `import WenLi.GroupFactorization` 对每一条已写的 `theorem / def / abbrev` 跑 `#print axioms`，结果 **67/67 全部为 "does not depend on any axioms"**。审计文件没有写进仓库。规模：**32 条定理、35 个定义、6 个类型，共 73 条声明**。

**卫生检查**（直接调用 `/Users/ren/theories/formal/scripts/check_architecture.py` 的扫描函数，只读）：`SESSION_PREFIX_RE` 违例 0 处；`sorry / admit / axiom / native_decide / unsafe` 0 处；`deriving Repr` 0 处；模块名不含波次词；`check_wen_li.scan_module` 报错 0 条（导入只来自 `Becoming / WenLi`，没有市场词）。

> **改名一处：**指令里给出的 `shu_transfers_law_when_write_isolated` 以 `shu_` 开头，会触发 `SESSION_PREFIX_RE = ^[a-z]{2,5}\d*_`，所以改为 **`writeIsolated_shu_transfers_law`**。同样的原因，辅助声明一律用 camelCase（`mulLeftCancel`、`boolNeNot`、`ShuEmbed.embInjective`）。

| 行 | 声明 | 种类 | 公理 |
| ---: | :--- | :--- | :---: |
| 60 | `GroupStruct` | structure | — |
| 74 / 83 / 86 / 89 / 92 | `GroupStruct.{mulLeftCancel, idemEqOne, invEqOfMulEqOne, invOne, invMulEqOneIff}` | theorem | `[]` |
| 104 | `CarrierGroupSys` | structure | — |
| 111 | `EquivHom` | structure | — |
| 119 | `EquivHom.comp` | def | `[]` |
| 136 | `KerG` | def | `[]` |
| 139 / 143 | `onGroup_one` / `onGroup_inv` | theorem | `[]` |
| 151 | **`onGroup_kernel_factorization`** | theorem | `[]` |
| 194 / 198 | `KerRel` / `kerRel_act_congruence` | def / theorem | `[]` |
| 207 / 211 / 215 | `Coim` / `CoimEq` / `Img` | structure / def / abbrev | — / `[]` / `[]` |
| 219 / 223 / 227 | **`Gui` / `Qi` / `Shu`** | def | `[]` |
| 231 / 235 | `coimAct` / `imgAct` | def | `[]` |
| 243 | **`equivHom_factorizes_gui_qi_shu`** | theorem | `[]` |
| 262 / 269 | `sectionQi_dataIso` / `kerClosed_iff_gui_descent` | theorem | `[]` |
| 275 / 281 / 291 | `guiDescend` / **`guiUniversal_factor`** / **`guiFactor_iff_kerContained`** | def / theorem / theorem | `[]` |
| 301 | `nonInjective_no_left_inverse` | theorem | `[]` |
| 309–350 | `bxor`, `unitGroup`, `boolXorGroup`, `unitSys`, `boolSys`, `constTrueHom` | def | `[]` |
| 357 | `imageAct_partial_closure_witness` | theorem | `[]` |
| 373 / 386 | **`vertical_gui_chain`** / **`nestedPreimage_disjoint_union`** | theorem | `[]` |
| 394 / 399 | `coimLift` / **`coimLift_third_iso`** | def / theorem | `[]` |
| 410 | **`composite_split_localizes`** | theorem | `[]` |
| 434 / 439 / 445 | `ShuEmbed` / `ShuEmbed.embInjective` / `ReadoutIsolated` | structure / theorem / def | — / `[]` / `[]` |
| 451 | **`writeIsolated_shu_transfers_law`** | theorem | `[]` |
| 465 / 473 | `ShuEmbed.comp` / **`readoutIsolated_comp`** | def / theorem | `[]` |
| 481 / 489 / 498 | `readoutIsolated_det_iff_equivariant` / `readoutXiang` / **`writeIsolated_iff_readout_xiang`** | theorem / def / theorem | `[]` |
| 514–528 | `sideStepS`, `sideStepT`, `sideEmbed`, `sideGuard` | def | `[]` |
| 535 | **`ambient_sidechannel_refutes_naive_shu_transfer`** | theorem | `[]` |
| 554 / 560 | `isolatedStepT` / **`isolatedAmbient_transfers_witness`** | def / theorem | `[]` |
| 572–635 | `Lv3`, `lv3LeB`, `lv3Le`, `lv3SatAdd`, `lv3Max`, `lv3SatScale`, `lv3MaxScale` | inductive / def | — / `[]` |
| 654 | **`scaleAdd_not_determined_by_order_witness`** | theorem | `[]` |
| 664–673 | `mechStep`, `yFromZ`, `yFromX` | def | `[]` |
| 678 | **`passiveDynamics_not_determine_intervention`** | theorem | `[]` |
| 686 / 692 | `boolNeNot` / **`quoteStratum_separation_witness`** | theorem | `[]` |
| 706 | **`valueFiber_split_witness`** | theorem | `[]` |

实现上有两处为守住 0 公理所做的处理，值得记下来：
1. **有限表必须写满、不能有重叠模式。**带通配符的重叠 `match` 会让定义依赖 `propext`。
2. **不能用 `rw` 去改写 `Iff`。**改写 `Iff` 会引入 `propext`；改成显式的 `.mp / .mpr`。

---

## 8. 边界与下一步

- **没有证明的** `[open]`，按规则 2：任何物理、神经或社会系统是否实现了某个 `CarrierGroupSys`、是否满足回读写隔离、是否具有某种通道分解，都不在定理担保之内。这些只能辨认、只能证伪（`验 ⊭`）。本模块不涉及任何规范推导（`独 ⊭`）；`愿` 只以"动力学读不出来的纤维"这一身份出现。
- **Wave 2**：把 `WenLi.GroupFactorization` 接入 `WenLi.lean` 与 `check_wen_li.py` 的 `MODULES`，并补上篡改探针。建议的探针是：让 `isolatedStepT` 向回读写入、把 `lv3Max` 换成 `lv3SatAdd`、去掉 `composite_split_localizes` 的屏蔽前提。
- **跨模块桥** `[open]`：`ReadoutIsolated ⇄ SurgicalIntervention.ModularWriteIsolated`（§5），以及 Zeno / 阿基米德有限耗尽（交给 `ScaleUnit`）。
- **★ 待 Ren 定夺**：μCIC `app` 用 `施` 还是 `投`（§6）。
