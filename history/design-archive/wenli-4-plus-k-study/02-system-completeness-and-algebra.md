# 问题二（数理与架构完备性）深度审计：`(境 × 衡 × 迭 × 格) ⋊ K` 的精确范畴语义、47 字核无情消融、丰富扩张缝隙、可判定界与向下收编裁决

> **定位与认识论标尺（[`AGENTS.md`](../../../AGENTS.md) 规则 1、2、4）：**
> 本文为「`K` 命名与系统完备性」专题研究组的 **数理与架构完备性报告（Part 2）**，直面核心拷问：**我们当下发现的七槽上下文–纤维算子机 $\mathcal{C} = (\mathbf{G}, \mathbf{V}, \mathbf{W}, \mathbf{T}, \mathbf{B}, \mathbf{\Sigma}, \mathbf{K})$（缩记为 `(境 × 衡 × 迭 × 格) ⋊ K`）+ 47 字封闭内核 $\mathcal{C}_0$ + 外环 $\mathcal{C}_\varepsilon$，究竟能否构成一个真正完整（complete）、自洽（self-consistent）、可执行（executable）的系统？**
>
> 全文严守四类认识论标签：**`[proved]`**（已直读核验之仓库 Lean 4 机检定理，默认 `0`-公理 `Init`，依赖 Mathlib `3` 公理者显式注明）、**`[argued]`**（严格数学/范畴论/数理逻辑推导与反例构造）、**`[conditional]`**（在显式模型或片段前提下成立）、**`[open]`**（真未决前沿或尚未落地的形式/工程缺口），以及公开规范立场 **`【立】`**（[`THEWAY.md`](../../../THEWAY.md)）。严守两道不可推硬界：**`验 ⊭`**（有限观测永不签发永恒安全证书）与 **`独 ⊭`**（纯动力学永不推出规范立向）。

---

## 执行裁决总览（先给直截了当的结论）

| 审计维度 | 简明诚实裁决 | 核心理由与硬证据 |
| :--- | :--- | :--- |
| **1. `(境 × 衡 × 迭 × 格) ⋊ K` 的精确数学结构** | **方向成立，但记法 `×` 与 `⋊` 均为过度简化的教学隐喻** `[argued]` | ① 四律**不是**笛卡尔直积 `×`，而是**双轴分级纤维超教义 + 松弛余代数/双不动点 + 有序标尺**：$\mathbf{Gr}_{\text{格}}(\int_{\text{境}}\text{衡} \bowtie_{\text{lax}} \text{迭})$；② `⋊ K` **不是**代数半直积（`fork_stack` 含对本体态 $O$ 的回滚快照，`以`/`移境`/`乎`/`矣` 效应异质，且 `MetaFork` 需吸收溢出元），其精确结构是**两层分离**：`K-1`（CwF 替换/拉链 + 有界非确定单子）与 `K-2`（**作用域代数效应处理器** Scoped Effects & Handlers）。 |
| **2. 47 字内核 $\mathcal{C}_0$ 极小性与完备性消融** | **既严重冗余（>52% 可减），又缺失 4 类关键不可约原语** `[argued]` + `[proved]` | ① 36 个结构算子中，**19 个严格可推导**（`观象异分逾唯且逆守退储耗补定略缺悖恒探`），可直接削出 Tier 0 降格为 Tier 1 衍生字；② **4 处真缺口**：`序` 推不出加法 `+` 无法写耗散律 `Inv-6`（须升格为 **`量`** `(零, 益, 不越)` + `离散量(一, 良基)`）；缺无环定义注册 **`谓`**（`DefEnv`）；缺语义层指数/抽象 **`者`** $(\Lambda,\mathrm{ev})$（否则写不出 `HorizonAtlas`/`GlobalSection`）；缺 Wall-3 隔离态 **`读 [U]`**，且 **`施`** 必暴露完整 `ModularSystem` 接口。真正极小基为 **16–18 个 Tier-0 本体生成元**（与 [`DESIGN.zh.md`](../wen-bootstrapping-seed-design/DESIGN.zh.md) 16 元 `S₀` 高度合流并补齐 3 处逻辑细缝）。 |
| **3. 丰富扩张缝隙 $\mathcal{C}_0 \hookrightarrow \mathcal{C}_\varepsilon$（`Prop → Cost/Prob`）** | **口号对 `Cost` 成立，对真随机 `Prob`（`噪/率`）严格不成立！** `[proved]` + `[argued]` | 必须劈分为**两次本质不同的数学提升**：① **Lift 1（`Cost` / `OrderedScale` 拟度量丰富化，`0`-ax）**仅改 `衡` 基底，`境·迭·格` 真保持不动；② **Lift 2（真随机 `Prob` / `EpsilonQuotient`，Mathlib `3`-ax）**必须将底范畴从笛卡尔范畴 $\mathbf{Set}$ 换为**马尔可夫范畴 $\mathbf{Stoch}=\mathbf{Kl}(\mathcal{D})$（或 `BaseNormSpace`）**：`境` 失去自然复制 $\Delta$ 与一般拉回，`迭` 变为马尔可夫核且商同态松弛为 $T\cdot\varepsilon$ TV 漂移，`衡` 转为测度–观测量对偶 + KL/退火 Ville（$\eta^*=e^\mu-1$）；唯 `格` 的双不推硬界（`验 ⊭`/`独 ⊭`）保持不变，但跨过 `0`-ax → Mathlib `归图` 缝隙。 |
| **4. 判别「未知古文是否讲理」的可判定界** | **全语言不可判定，但存在 4 层清晰可判定片段 + 诚实 `缺` 兜底** `[proved]` + `[argued]` | 含二元关系/算术/不动点的全语言撞上 Church–Turing / Trakhtenbrot / Matiyasevich 墙；但 **F0（语法/位格/DAG）+ F1（一元/EPR 完备小模型 + 有限域非对称反例）+ F2（`QF_LRA` 精确有理 Farkas + Presburger 算术）+ F3（有限 $\mu$-演算 + $O(|V|+|E|)$ 主 $G$-丛和乐 + 有限关系 CSP）+ F4（`QF_EUF` + `DCERT\x01` 双核验签）** 构成**绝对健全（绝不撒谎）且总停机**的裁决器，越界一律 fail-closed 退回诚实 **`缺`**。 |
| **5. 总体系统完备性裁定与向下收编** | **数理本体骨架已完备自洽；可执行端到端闭环尚差 3 块硬拼图** `[conditional]` + `[open]` | 今天已有 `Becoming.Kernel` × `WenLi`（228 定理 `0`-ax）× `SurgicalIntervention` × `EpsilonQuotient` × `Dao.Core.SituationOperator` × 冻结 `daoli-kernel` v1.1 与 `daoli-elab::fiber_ir`（`SealGate`）的坚实岩床；距离「完整、自洽、零正则可执行系统」还差：① `K` 作用域效应机与 `Inv-1..7` 的 Lean 形式化（`SeedMachine`）；② `wen_op_v0` 去括号升级为 `K` 组合子前端并接入 `wen-sitop.wasm`；③ 修复 `WENLI-CORE` §6.2 `施`（`app`）与 `施`（`do(a)`）的跨文档单字碰撞（建议 `app` 改用预审零冲突字 **`投`**）。 |

---

## 一、`(境 × 衡 × 迭 × 格) ⋊ K` 的精确范畴与代数语义

### 1.1 七槽机 $\mathcal{C}$ 到四律的准确还原：为什么 `境 × 衡 × 迭 × 格` 不是笛卡尔直积

原七槽上下文–纤维算子机 $\mathcal{C} = (\mathbf{G}, \mathbf{V}, \mathbf{W}, \mathbf{T}, \mathbf{B}, \mathbf{\Sigma}, \mathbf{K})$ 及其七条跨槽不变式（`Inv-1`..`Inv-7`）映射到仓库四律的槽位如下：

- **$\mathbf{G}$（载体与态射图）+ $\mathbf{V}$（活性观察窗与图册）$\longmapsto$ `境`**（`WenLi/Laws.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean#L48-L147`)、`WenLi/GluingBundle.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GluingBundle.lean#L45-L160`)）
- **$\mathbf{W}$（可行世界纤维、夹逼判断与依值欠债望远镜）$\longmapsto$ `衡`**（`WenLi/Laws.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean#L151-L463`)）
- **$\mathbf{T}$（时序演进、足迹退场与外科通道账本）+ $\mathbf{B}$（有序耗散标尺账本）$\longmapsto$ `迭`**（`WenLi/Laws.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean#L377-L403`)、`WenLi/Laws.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean#L512-L561`)、`SurgicalIntervention.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/SurgicalIntervention.lean#L51-L153`)、`DissipativeOpen.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/DissipativeOpen.lean#L61-L340`)）
- **$\mathbf{\Sigma}$（宇宙位格 × 模式污点格 × 严格提格引用与双防火墙）$\longmapsto$ `格`**（`WenLi/Laws.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean#L569-L728`)）
- **$\mathbf{K}$（焦点栈、回指、条件分叉与孔径栈）$\longmapsto$ 话语控制层 `K`**

**核心数理纠正 `[argued]`：** 把本体核写作直积 `境 × 衡 × 迭 × 格` 仅适合口语提纲，**在范畴论上严格错误**——因为四个轴之间存在强制的**索引依赖（indexing）、纤维化（fibration）与松弛兼容性（lax compatibility）**，删去任何一层依赖都会让 `Inv-1..7` 无法陈述。其精确范畴结构是四层咬合体：

$$\mathcal{O} \;=\; \mathbf{Gr}_{\text{格}}\!\Big(\;\underbrace{\int_{\text{境}} \text{衡}}_{\text{带覆盖纤维超教义 / 理解 CwF}} \;\bowtie_{\mathrm{lax}}\; \underbrace{\text{迭}_{(\mathrm{Coalg},\,\mu/\nu,\,\mathrm{OrderedScale})}}_{\text{余代数/外科透镜 + 双极不动点 + 耗散分级}}\;\Big)$$

逐层严格界定如下：

1. **底座 `境` = 带显示映射类与局部覆盖的有限积范畴 $(\mathcal{B}, \mathcal{D}, \mathcal{J})$ `[proved]`/`[argued]`：**
   - 对象为载体（`群`），态射为结构保持映射（`化`），有限积由 `合` 给出（`joinView`、`GluedView` 拉回）；
   - 显示映射类 $\mathcal{D}$ 为投影窗口 `View (Inner) (Outer)`（`里 → 表`），覆盖结构 $\mathcal{J}$ 为多片图册 `HorizonAtlas`（满足 `AtlasLocal`）；
   - 在证明相关层 `Type u` 上，`WenLi/UCICDerivation.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/UCICDerivation.lean#L59-L135`) 已 `0`-公理证成其构成 **理解范畴（Category with Families, CwF）** 的上下文望远镜（`TelExt`、`displayView`、`sectionMap`、`genericVar`）。
2. **`衡` 纤维化于 `境` 之上 = 一阶超教义（First-Order Hyperdoctrine）及其 `Type u` 理解提升 `[proved]`：**
   - `衡` 不是与 `境` 并列的积因子，而是逆变伪函子（在 `0`-ax `Init` 中为严格索引 Heyting 预序）$\mathcal{P} : \mathcal{B}^{\mathrm{op}} \to \mathbf{HeytPreord}$，将每个窗口 $v : \text{里} \to \text{表}$ 映为三连伴随：
     $$\Sigma_v \;\dashv\; v^* \;\dashv\; \Pi_v$$
     （`sigmaV_adj_pullback`、`pullback_adj_piV` `[proved]`），在拉回图上满足 Beck–Chevalley 条件；`DebtTel` 与 `ProbeSubst` 居于该纤维化的 **Grothendieck 构造** $\int_{\mathcal{B}}\mathcal{P}$ 中。
   - **因此 `境` 与 `衡` 的真实关系是 $\int_{\text{境}} \text{衡} \to \text{境}$，而非 `境 × 衡`**：离开 `境` 中的具体 $v$，连 `SigmaV v A`、`LueV v A`、`QueV v A b` 都无良类型定义。
3. **`迭` 耦合于 $\int_{\text{境}} \text{衡}$ = 关系/透镜余代数 + $\mu$-演算双不动点 + `OrderedScale` 分级耗散 `[proved]`/`[argued]`：**
   - **动力学 `动`：** 关系余代数 $R : S \to \mathcal{P}(S)$（即 `境` 中跨度 $S \leftarrow R \to S$，`Generative.Process`）；
   - **外科干预 `施`：** 将裸余代数升级为**分通道可覆写透镜系统** `ModularSystem`（`channel : (i:Idx) → S → Val i`、`override`、`doStep`），且 `Inv-5`（`ModularWriteIsolated`）在范畴上恰等价于**分离逻辑的 Frame Rule**（对非下游通道 $\neg\mathrm{CausalScope}(i,j)$ 保持读数不变，`SurgicalIntervention.lean` L71–76 `[proved]`）；
   - **双极不动点 `迭`：** 在每个超教义纤维 $\mathcal{P}(S)$ 上配备单调算子最小不动点 $\mu$（`StepReach`/`Lfp`，初代数）与最大不动点 $\nu$（`GfpViable`/`Gfp`，终余代数）；
   - **耗散账本 $\mathbf{B}$：** 取值于预序加性幺半群 `OrderedScale` $M=(V,0,+,\le)$ 的 **Willems 存储不等式**（`DiscreteDissipative`：`storage x' + outRate ≤ storage x + inRate`，或对偶储备下界形式）；
   - **`境` 与 `迭` 之间的松弛结合子 $\bowtie_{\mathrm{lax}}$：** 并非无约束直积，而是要求宏观商 `DynamicXiang` / `SurgicalFiberClosure` 满足**余代数等变同态图** $v \circ \mathrm{next} = \overline{\mathrm{next}} \circ v$（`dynamicXiang_exists_iff_fiber_closed`、`surgical_quotient_exists_iff` `[proved]`）——图闭合即为 `P1/P2` 讲理，图撕裂即为 `动裂`/`FiberSplit`。
4. **`格` 统摄全局 = 双轴分级模态索引范畴（Graded Multimodal Fibration）`[proved]`/`[argued]`：**
   - 沿用 Licata–Shulman–Riley / Gratzer 的分级模态纤维化观点，`WenLi/Laws.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean#L569-L728`) 的 `格` 由两根严格正交的分级轴构成：
     - **载体宇宙轴 `体_ℓ`**：`Sort ℓ`（`Sort 0 = Prop` 擦除见证 vs `Sort (u+1) = Type u` 保留证明区分）；
     - **认识–规范模式薄范畴 $\mathcal{M}$**：对象为 `ModeBase = {li n | n ∈ ℕ} ⊔ {yan, yuan, du}`，唯一态射由 `ModeHom` 给出（`li n₁ → li n₂` 当 $n_1 \le n_2$、`li n → yan`、四类自反；**严禁** `yan → li`、`li/yan → yuan`、`yuan → li`，且 `du` 完全孤立为离散连通分支），与 `DaoliUCIC.TaintEffect` 同步，并配有严格递增的分级引用模态 `称[v → n]`（`StrictQuote v n := v < n`），借此在同层切断 Lawvere 对角线悖论（`ge_diagonal_po_ge` `[proved]`）。

**七条跨槽不变式 `Inv-1..Inv-7` 的范畴身份对照表 `[argued]`：**

| 不变式 | 实质范畴/代数身份 | 对应已证 Lean 锚点 |
| :---: | :--- | :--- |
| **`Inv-1`**（良作用域） | 纤维化投影良型 + `DefEnv` 严格偏序无环（`rank d < rank sym`） | `WenLi.UCICDerivation`, `daoli-elab::fiber_ir` `E_CIRCULAR_DISCHARGE` |
| **`Inv-2`**（DPI 信息单调） | `RefinesView` 逆变保持 `LueV`/`DingV`；闭系统步进不自生新信息（`IsScaleDPI`） | `WenLi.Laws.refinesView_preserves_{lueV,dingV}`, `OperationalSpace.baseDist_dpi` |
| **`Inv-3`**（移境破 `略`） | `S2` 局部截面仅在 `LueGuard.scope` 内闭合，越界重开 `QueV` 且不伤 `S1` | `WenLi.Laws.shift_reopens_que`, `Dao.Core.SituationOperator.lueGuardShiftReopensQue` |
| **`Inv-4`**（时序退场 `退`） | 沿 `动` 余代数步推的见证生命周期收回与 `Footprint` 级联撤销（非静态 `⊥`） | `WenLi.Laws.{step_overwrite_consistent, footprint_cascade_retire}` |
| **`Inv-5`**（外科写隔离 `施`） | `ModularSystem` 上的分离逻辑 Frame Rule（`¬CausalScope i j` 通道读数不变） | `SurgicalIntervention.{ModularWriteIsolated, surgical_quotient_exists_iff}` |
| **`Inv-6`**（耗散枯竭 `储/耗/补`） | `OrderedScale` 蓄存不等式 + 阿基米德/离散良基有限步耗尽 | `DissipativeOpen.orderedScale_times_lfp`, `WenLi.Taxonomy.qi_finite_dissipation_fails_unfed` |
| **`Inv-7`**（双防火墙 + 提格） | $\mathcal{M}$ 中无 `yan→li` / `li,yan→yuan` 态射 + `StrictQuote v < n` | `WenLi.Laws.{wall1_*, wall2_*, ge_diagonal_po_ge, modeEffectHom_blocks_s1_to_s3}` |

---

### 1.2 `⋊ K` 究竟是什么数学运算？——半直积隐喻的失效与四处相干性阻障

记法 $\mathcal{O} \rtimes \mathbf{K}$（或 $\mathcal{O} \ltimes \mathbf{K}$）试图借用群/幺半群的**半直积**表达「话语焦点游标 $\mathbf{K}$ 驾驭并作用于四律世界 $\mathcal{O}$」。下面我们严格检验：把 11 个古典文言组合子（`者所之其` + `若既以而` + `也矣乎`）装进 `K` 后，它是否满足半直积（monoid semidirect product）、作用范畴（actegory）或余单子拉链（comonadic zipper）的结合律、单位律与相干律？

**结论：`⋊ K` 作为字面代数半直积或纯余单子拉链严格不成立 `[argued]`！** 它在四处撞上实质性代数阻障：

1. **阻障 1（循环依赖与事务回滚：`若 … 则 …` 击穿半直积与纯状态机）：**
   - 代数半直积 $O \rtimes_\alpha K$ 要求 $K$ 是独立于 $O$ 的幺半群，以自同态 $\alpha(k) \in \mathrm{End}(O)$ 作用在 $O$ 上，满足 $(o_1, k_1)\cdot(o_2, k_2) = (o_1 \cdot \alpha(k_1)(o_2),\, k_1 k_2)$。
   - 然而 `若 A 则 B；` 的语义是**假言分叉与事务回滚**：遇 `若` 时必须在 `K` 的 `fork_stack` 里**压入当前本体态 $O$ 的完整快照**（`Stack<O>`），在局部收窄态 $O' = \mathrm{narrow}(O, A)$ 内求值 $B$，遇外层闭叉符弹出快照、**丢弃 $O'$ 内部的一切瞬态改写**，仅向父态 $O$ 提交蕴涵命题 $A \to B$！
   - 这导致两个致命后果：① $K$ 的状态空间显式包含 $O$ 的栈（$K = K(O)$），不再是独立因子，不能写作 $O \rtimes K$；② 若假言分支 $B$ 内部触发了副作用——例如写入全局定义 `谓`（`def_env`）、推进时序步钟 `既…乃…`/`矣`（`T`）、触发外科覆写 `施`、或引入 `S3` 规范 `愿`——则**简单回滚与透传都会破坏相干性**：若 `def_env` 泄漏出 `若` 分支会破坏作用域卫生（`Inv-1`），若 `S3/U` 污点随分支回滚被擦除则会击穿 `Inv-7`（允许在假言内偷渡 `愿` 后无痕清除）！
   - **必须确立的假言卫生相干律（Fork Hygiene Law）：** `close_fork(open_fork(O), Δ)` 必须回滚 `W, T, B, def_env` 的瞬态写入，仅向父态 `W` 提交导出蕴涵，**同时将分支内出现的 `ModeEffect` 污点沿 `ModeHom` 向上并入父态（永不静默降级 `S2/S3/U`）**！

2. **阻障 2（孔径锁 `以 v` 的非交换性与 `Inv-3` 误伤冲突）：**
   - `以 v` 临时把当前观察窗锁定到视图 $v$（类似 Reader 单子的 `local`）。但 `WenLi.View` 上两个任意窗口 $v_1 : S \to O_1$ 与 $v_2 : S \to O_2$ **一般不可复合**（$O_1 \neq S$）！
   - 因此嵌套 `以 v₁（… 以 v₂ …）` 面临二选一语义抉择：① **窗覆盖**（`switch v₂ ∘ switch v₁ = switch v₂`，非交换，可能违反外层观察约束）；② **窗并合**（`joinView v₁ v₂ : S → O₁ × O₂`，满足交换律与 `RefinesView` 单调性，严格守住 `Inv-2`）。
   - 更尖锐的是 **`以 v`（瞬时孔径镜头）vs `移境 v'`（真实世界移境）的相干性冲突**：若在 `以 v_coarse` 内部检验一个原本在 `v_fine` 下 `略(v_fine)` 成立的命题，退出 `以 v_coarse` 后，外层 `S2` `LueGuard` 的 `closed` 位应当**恢复**（瞬时切换视角不应永久毁坏世界态的 `S2` 守卫），唯有真实演化/切换语境的 **`移境`** 才永久触发 `Inv-3` 置 `closed := false`！将二者混为同一 `horizon_stack` 写入操作会直接破坏相干性。

3. **阻障 3（句终三算子 `也 / 矣 / 乎` 与 `若 / 既` 的异质效应及非交换律）：**
   - `也`（静态断言提交：`SitOp.narrow`，对 `W` 幂等可交换）；
   - `矣`（时序演化完成提交：推进 `T` 步钟并级联 `StepRetired`/`Footprint`，**非交换、非幂等**）；
   - `乎`（只读询问/探查：必须满足**零副作用纯观察律** $\pi_{\mathcal{O}}(\mathrm{eval}(\text{乎}, (\mathcal{O}, K))) = \mathcal{O}$）。
   - 并且假言与时序显然**不可交换**：`若 A 则 (既 P 乃 Q)`（在假言分支内推进局部模拟步钟后回滚）与 `既 P 乃 (若 A 则 Q)`（先在真实时间线退场旧见证再立假言）语义完全不同！因此 `K` 绝非单一均匀幺半群，而是多类异质控制效应的组合。

4. **阻障 4（回指歧义 `其 / 之` 迫使 `K` 升入有界非确定单子，截断破坏结合律与健全性）：**
   - 纯余单子拉链（Store/Zipper）要求游标位置唯一确定。但自然文言中 `其` 面对多个同型候选实体时必然分叉为集合 `MetaForkSet`。
   - 若为控复杂度设束宽上限 $B_{\max}$ 并采用「超限静默截断」，则并行合并 $\oplus_{B_{\max}}$ **同时破坏结合律与推理健全性**（丢弃含反例的分支会导致错判 `定`！）。唯有引入显式吸收错误元 $\top_{\mathrm{err}} = \text{AMBIGUITY\_OVERFLOW}$（规定 $|A \oplus B| > B_{\max} \Rightarrow \top_{\mathrm{err}}$ 且 $\top_{\mathrm{err}} \oplus X = X \oplus \top_{\mathrm{err}} = \top_{\mathrm{err}}$），方能恢复严格的**结合幺半群单子律**并守住 fail-closed 健全性！

**精确范畴定名（替换松散的 `⋊ K`）`[argued]`：**
话语控制层 $\mathbf{K}$ 与四律本体 $\mathcal{O}$ 的严格数学关系，是**两层分离的作用域效应机器（Two-Layer Scoped-Effect Machine over the Graded Fibration $\mathcal{O}$）**：

- **层 `K-1`（无变量焦点与替换层：`者、所、之、其/此`）：** 本质上是 `境` 理解范畴（CwF）上的 **点自由替换演算 / 范畴组合子逻辑（Curien CCL）**（直接承接 `WenLi/UCICDerivation.lean` 的 `β/η/ζ` 定理），外包带吸收溢出元的**有界幂集错误单子** $\mathcal{M}_{\mathrm{amb}}(X) = \mathcal{P}_{\le B_{\max}}(X) + \{\top_{\mathrm{overflow}}\}$。在此层内，结合律、单位律与替换相干律严格成立。
- **层 `K-2`（作用域控制与效应处理器层：`若…则…`、`既…乃…`、`以`、`而`、`也/矣/乎`）：** 本质上是作用在分级态 $\mathcal{O}$ 上的 **作用域代数效应处理器（Scoped Algebraic Effects & Handlers，Wu–Schrijvers–Hinze / Piróg et al.）**，由四类效应签名合成：
  1. `ScopedAssume`（`若…则…`：操作非空快照栈 $\mathrm{StateT}(\mathrm{NonEmpty}\;\mathcal{O})$，满足假言卫生回滚 + `ModeEffect` 污点保守上并）；
  2. `ScopedLens`（`以 v`：局部只读/并合孔径 `localView`，与持久世界切换 `移境` 严格分离）；
  3. `CausalStep`（`既…乃… / 矣`：非交换步钟状态单子，内置 `Inv-4` `StepRetired` 级联）；
  4. `PureQuery`（`乎`：对 $\mathcal{O}$ 恒等的只读余代数观察算子，配 `也` 的幂等收窄 `SitOp.narrow`）。

---

## 二、47 字封闭内核 $\mathcal{C}_0$ 的无情消融与完备性审计

下面我们对提议的 **47 字内核 $\mathcal{C}_0$**（36 个结构算子 + 11 个 `K` 组合子）执行双向严苛检验：① **减法消融（Ablation）**——在仓库严格 `0`-公理直觉主义逻辑（无排中律 LEM、无 `Classical.choice`、无 `funext`）下逐字核验谁可完全推导；② **加法检漏（Missing Primitives）**——检验仅凭这 47 字究竟还表达不了哪些必达结构。

> **关键逻辑标尺前置声明（杜绝循环论证）：** 消融结果敏感依赖于两个精确逻辑开关——**① 构造性 `0`-ax（无 LEM）vs 经典逻辑（含 LEM）**；**② 严守一阶载体量化（`FO + LFP/GFP`，保可判定性与一阶 Padoa 证明）vs 证明相关依值类型论（`DTT/CwF`，允许对 `Prop` 证明与函数空间量化）**。下表对每一受影响的字均**显式标出两种开关下的精确地位**，绝不含糊。

### 2.1 全量 36 个结构算子逐字消融表 `[proved]` + `[argued]`

| 组别 | 候选字 | 裁定 | 精确构造性推导公式（`0`-ax `Init`）或不可约见证 | 逻辑开关备注 / 缺陷预警 |
| :---: | :---: | :---: | :--- | :--- |
| **A (6)** | **`群`** | **留 (Tier 0)** | 不可约：无载体声明则底范畴 $\mathcal{B}$ 为空。 | 裸载体即可，群运算/逆元可由 `合+化+皆+可+同` 公理化（见 §2.2）。 |
| | **`境`** | **留 (Tier 0)** | 不可约：指定活性投影窗 `View (Inner) (Outer)` 与 `S2` 作用域栈；同载体同态射下 `id` 窗（`定`）与 `fst` 窗（`缺`）不可分辨。 | 管辖 `enter` 与 `shift`（`Inv-3`）。 |
| | **`观`** | **删 → Tier 1** | **严格冗余：** `观(v, e) := 化(v.proj, e)`（对活性窗 `境` 的投影态射施用）。 | `WenLi/Laws.lean` 中并无独立于 `View.proj` 的 `Observe` 原语。 |
| | **`化`** | **留 (Tier 0)** | 不可约：跨载体态射构造、`id` 与**非交换**复合 `g ∘ f`。 | 承担投影、商映射、群同态与序列非交换性。 |
| | **`合`** | **留 (Tier 0)** | 不可约：有限积 `(×, ⟨,⟩, π₁, π₂)` + 合取 `∧`（给出 `joinView` 与二片拉回 `GluedView`）。 | **严禁暗中塞入 `HorizonAtlas`/`holonomy` 黑箱**（二者须显式展开）。 |
| | **`象`** | **删 → Tier 1** | **严格冗余：** `StaticXiang v A := ∀ x y, v(x)=v(y) → A x → A y`；`DynamicXiang` 等价于 `∀ s t a, v(s)=v(t) → v(next s a)=v(next t a)`（`OperatorFiber.lean` L84–129 `[proved]`）。 | 极重要的 Tier 1 衍生概念，非 Tier 0 生成元。 |
| **B (13)** | **`同`** | **留 (Tier 0)** | 不可约：外延等同 `Eq` + Leibniz 输运 `Eq.rec`，切出 `ViewAgree v x y := v(x) = v(y)`。 | 无 `同` 则 `Bool` 上 `id` 与 `const_false` 不可区分。 |
| | **`异`** | **删 → Tier 1** | **严格冗余：** `异(x, y) := 非(同(x, y))`（`0`-ax 精确）。 | 无条件可删。 |
| | **`分`** | **删 → Tier 1** | **严格冗余：** 纤维等价类即 `同(v(x), v(y))`；裂纤 `FiberSplit` 即 `有 x y, 同(v(x),v(y)) ∧ A(x) ∧ 非(A(y))`；窗口细化即新 `境` 或 `合(v₁,v₂)`。 | 无条件可删。 |
| | **`序`** | **⚠ 过弱 → 升格为 `量`** | 裸偏序 `≤` 可推 `P3` 反标量排序（`total_refutes_crossed_relations`），但**一阶逻辑下严格不可定义加法 `+`**（由 $\mathrm{Th}(\mathbb{N},0,S,\le)$ 量词消去），故**写不出 `Inv-6` 耗散律**！ | **必须替换为 `量` (`OrderedScale(零, 益, 不越)` + `离散量(一, 良基)`)**。 |
| | **`逾`** | **删 → Tier 1** | **严格冗余：** `逾(a, b) := 序(b, a) ∧ 非(同(a, b))`（偏序）或 `序(b, a) ∧ 非(序(a, b))`（预序）。 | 严防用 `不逾` 定义 `逾` 的自环！须锚定底层 `量.不越`。 |
| | **`皆`** | **留 (Tier 0)** | 不可约：全称量词 / 右伴随 $\Pi_v$（在 `0`-ax 直觉主义下不可由 `¬∃¬` 推导）。 | 建议统一回仓库 Ren 已定单字 **`凡`**（`WENLI-CORE` (`archive/v1-final:theories/becoming/daoli/WENLI-CORE.zh.md#L194`)）。 |
| | **`可`** | **留 (Tier 0)** | **在 `0`-ax 构造性逻辑下严格不可约**：左伴随 $\Sigma_v$（Kripke 树模型证 $\neg\forall x.\neg P x \not\vdash \exists x. P x$，且 `QueV` 须构造见证对）。仅在经典 LEM 下可删。 | 建议与仓库/《理经》对齐采用 **`有`**（避 `可` 与动态模态 `可及` 混淆）。 |
| | **`唯`** | **删 → Tier 1** | **严格冗余：** 唯一性 `唯(P, x) := ∀ y, P(y) → 同(y, x)`；`∃! x, P(x) := 有 x, P(x) ∧ 唯(P, x)`；`唯见 v` 即 `境(v)`。 | 无条件可删。 |
| | **`非`** | **留 (Tier 0)** | 不可约：构造性否定 `¬ P`（无 `非` 则剩余全为正单调算子，全真单点模型永不能表达 `异/缺/退/悖`）。 | 与 **`悖` (`⊥`)** 互推（见 `悖` 行），二者**只能留一**！ |
| | **`且`** | **删 → Tier 1** | **严格冗余：** 与 `合` 的命题层合取 `∧`（`Sort 0` 有限积）完全重合。 | 留 `合` 统摄 `(×, ∧)`，`且` 降为 Tier 1 表层连接字。 |
| | **`或`** | **条件留/删（IR 保留）** | **① 纯构造性一阶 IPC（无 `Bool`/`Nat`）下严格不可约**（De Morgan `¬(¬A∧¬B) ⊬ A∨B`！）；**② 具备 `离散量[Nat]`（有 `0≠1` 与分支消去）时，`0`-ax 可消去**为 `∃ n:Nat, (n=0→A) ∧ (n≠0→B)` `[argued]`。 | 理论极小基可消入 `离散量`，但工程求值 IR **必保留原生 `or`**（否则拖入算术量词毁掉可判定性！）。 |
| | **`则`** | **条件留/删（FO 留 / CwF 删）** | **① 严格一阶逻辑 `FO` 下不可约**（裸 `∀ x:C` 只能量化载体元素，推不出命题蕴涵 `P → Q`！除非 `凡` 签名硬编码守卫 `∀ x, guard→body`）；**② 依值类型 `CwF/DTT` 下严格冗余**（`P → Q` 即非依值积 `Π (_:P), Q`）。 | 必须明示 `FO` vs `CwF` 开关，不可静默偷渡！ |
| | **`逆`** | **删 → Tier 1** | **严格冗余：** `左逆(f, g) := ∀ x, 同(g(f(x)), x)`；`全逆(f, g) := 左逆(f,g) ∧ 左逆(g,f)`。 | 仅需 `{化, 皆, 同, 合}`；群逆元亦由 `∀ g, ∃ h, g•h=e ∧ h•g=e` 唯一决定。 |
| **C (8)** | **`动`** | **留 (Tier 0)** | 不可约：有向单步关系 $R : S \to S \to \mathrm{Prop}$ + 时钟步推；`SiblingCorruptSystem` `[proved]` 证全局动作不可化归为写隔离外科 `施`。 | 内置 `Inv-4` 步进见证生命周期规则。 |
| | **`迭`** | **留 (Tier 0)** | 不可约：一阶逻辑中由 $k$-EF 博弈（$C_{2^{k+1}}$ vs $C_{2^{k+1}}\sqcup C_{2^{k+1}}$）证 `Lfp`/`Gfp` 不可在 `FO` 定义；在 `CwF` 中锚定 `Type u` 初代数归纳律（`UCICDerivation.lean` §5）。 | （注：仅在非直谓高阶 `Prop` 中 `Lfp/Gfp` 可用二阶 `∀I/∃I` 编码，但不适用于一阶核心。） |
| | **`守`** | **删 → Tier 1** | **严格冗余：** `守(R, G, s) := GfpViable R G s ↔ ∀ t, StepReach R s t → G t`（`WenLi/Laws.lean` L532 `[proved]`）。 | 即 `迭.gfp` 对 `guardBoxOp` 的直接实例化。 |
| | **`退`** | **删 → Tier 1** | **严格冗余：** `StepRetired R P s₁ s₂ := P s₁ ∧ R s₁ s₂ ∧ ¬ P s₂`；`footprint_cascade_retire` 为 `皆+则` 直接推论（`WenLi/Laws.lean` L377–396 `[proved]`）。 | `Inv-4` 退场账本是 `动`/`矣` 步推时的状态机不变式，无须单设 Tier 0 结构原语。 |
| | **`施`** | **留 (Tier 0)** | 不可约：`ConfoundedRoosterModel` (`passive_closed_not_entails_surgical_quotient`) 与 `SiblingCorruptSystem` (`global_action_not_entails_modular_isolation`) 机检证其与 `动`/`观` 严格分离 `[proved]`。 | **必须暴露完整 `ModularSystem(Idx, channel, override, CausalScope)` 接口**，且须与 `WENLI-CORE` §6.2 `app` 消碰撞！ |
| | **`储`** | **删 → Tier 1** | **严格冗余（域过拟合）：** 即态射 `storage : X → V`（`化` 映入 `量`）。 | 拆成 3 个原语是把 `DiscreteDissipative` 的三个结构体字段误作公理！ |
| | **`耗`** | **删 → Tier 1** | **严格冗余（域过拟合）：** 即态射 `draw/outRate : U × Y → V`（`化` 映入 `量`）。 | 归入 Tier 1 结构 `器`（`DiscreteDissipative`）。 |
| | **`补`** | **删 → Tier 1** | **严格冗余（域过拟合）：** 即态射 `supply/inRate : U × Y → V`（`化` 映入 `量`）。 | 归入 Tier 1 结构 `器`。 |
| **D (4)** | **`定`** | **删 → Tier 1** | **严格冗余：** `DingV v A b := (∃ e, v(e)=b) ∧ (∀ e, v(e)=b → A e)`（`WenLi/Laws.lean` L195 `[proved]`）。 | Group D 四态全由 `境 + 衡` 生出，0 不可约！ |
| | **`略`** | **删 → Tier 1** | **严格冗余：** `LueV v A := ∀ x y, v(x)=v(y) → A x → A y`（`WenLi/Laws.lean` L210 `[proved]`）；`S2 LueGuard` 为其与 `境 + 验` 的配对。 | 无条件可删。 |
| | **`缺`** | **删 → Tier 1** | **严格冗余：** `QueV v A b := (∃ e₁, v(e₁)=b ∧ A e₁) ∧ (∃ e₂, v(e₂)=b ∧ ¬ A e₂)`（`WenLi/Laws.lean` L205 `[proved]`）。 | 无条件可删。 |
| | **`悖`** | **删 → Tier 1** | **严格冗余：** `⊥ ↔ 非(∀ x : C, 同(x, x))`（`0`-ax 即使对空载体 `C` 亦成立，因 `fun _ => rfl` 恒为 `∀ x, x=x` 的见证！）；`EmptyV`、`FalseV` 随之全推。 | （或反过来留 `悖+则` 删 `非`，但二者绝不可并列为 Tier 0！） |
| **E (5)** | **`验`** | **劈分：定理删 / 位格留** | ① 有限前缀截断投影 `prefixView T` 与 Wall-1 定理可由 `{境, 量[Nat], 化, 缺}` 推导；② **但 `ModeBase.yan [S2]` 位格标签**（`li n → yan` 但 `¬(yan → li n)`，`SealGate` 阻断经验边入 `DCERT`）属 `格` 的不可约模式构造子！ | 若将 `格` 视为 4 模式位格族 `{li n, yan, yuan, du}`，则 `验[S2]` 为其不可约一翼。 |
| | **`恒`** | **删 → Tier 1** | **严格冗余：** 轨上恒安即 `∀ t : 量[Nat], P(tr(t))`（`皆+化+量`）；步上恒存即 `GfpViable`（`迭+动`）。 | 无条件可删。 |
| | **`探`** | **删 → Tier 1** | **严格冗余：** 窗口细化 `RefinesView v₁ v₀`（`境+化+皆+同`）+ 欠债替换 `ProbeSubst`（`化`）+ 可选外科干预 `施` + `ModeBase.yan`（`OperatorFiber.lean` L361 `[proved]`）。 | 无条件可删。 |
| | **`称`** | **留 (Tier 0)** | 不可约：严格分层引用 `StrictQuote v n := v < n` 与无损解引 `unfold(quote e)=e`；`ge_diagonal_po_ge` / `strictQuote_irrefl` 证同层必撞 Lawvere 对角悖论 `[proved]`。 | Wall-4 支柱。 |
| | **`愿`** | **留 (Tier 0)** | 不可约：正交价值纤维 `ModeBase.yuan [S3]`（`lean_anchors = []`）；`ParamIndep.not_entails` / `xiang_vs_shu_stratum_separation` 证不可由任何 `S1/S2` 推出 `[proved]`。 | Wall-2 支柱（公开立场归 `【立】`）。 |

**消融硬统计：** 原 36 个结构算子中，**19 个严格冗余（52.8% 可直接做减法）**，**1 个（`序`）严格过弱须升格为 `量`**，**2 个（`或`、`则`）随逻辑开关条件化**，真正存活下来的结构核仅 **14–16 个**！

---

### 2.2 遗漏的不可约原语侦测（五大必检能力逐一拷问）`[argued]` + `[proved]`

反过来拷问：若**只给**这 47 个字，哪些支撑 `理` 直到 `fiber`、多群变换、`do(a)` 与自举的数学结构**根本表达不出来**？逐项检验提示词列出的五大探针及隐藏缺口：

1. **缺口 1（致命）· 有序加性标尺与离散有限计数 `量 = OrderedScale(零, 益(+), 不越(≤))` + `离散量(一, 良基)`：**
   - 47 字表仅有 `序`、`逾`、`储/耗/补`，**完全没有加法 `+`（`益`）和零/单位元（`零/一`）**！
   - **不可定义性证成 `[argued]`：** 一阶线性序理论 $\mathrm{Th}(\mathbb{N}, 0, S, \le)$ 或 $\mathrm{Th}(\mathbb{Q}, \le)$ 具量词消去，三元加法关系 $a + b = c$ 严格不可由 `≤` 定义——因此用 47 字连 `DissipativeOpen` 的基本平衡式 `storage x' + draw ≤ storage x + supply`、余裕 `∃ r > 0, 底 + r ≤ 储`、复调互养 `耗₁ + 耗₂ ≤ 补₁ + 补₂` 与前缀步数 $T+1$ 都**写不出来**！
   - **连续有理反例警示 `[argued]`：** 仅靠 `OrderedScale` 的 `(0, +, ≤)` 仍推不出 `Inv-6` 有限步枯竭——在 $\mathbb{Q}_{\ge 0}$ 上取 $R_0 = 1$、$\mathrm{supply}_t = 0$、$\mathrm{draw}_t = 2^{-(t+1)} > 0$，则步步正耗而 $R_t = 2^{-t} > 0$ 永不归零！对照 `DissipativeOpen.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/DissipativeOpen.lean#L131-L142`) 的 `orderedScale_times_lfp` `[proved]`，有限步耗尽必须显式依赖 **`hZeroLe : ∀ x, 0 ≤ x` + 统一步降下界 $\varepsilon > 0$ 的阿基米德界 `∃ m, ¬ (m·ε ≤ R₀)`**（在 `离散量` `natOrderedScale` 上由单位 **`一`** 与良基性自动满足！）。
   - *有限基数与鸽巢计数（如 $M > d$ 叠加混叠墙）：* 一旦拥有 `离散量[Nat]` 与 `化`，有限集基数 $|C| \le n$ 可直接由满射 `Fin n → C` 或单射 `C → Fin n` 表达，**无需另增 `数`/基数原语**。

2. **缺口 2（致命）· 函数空间/指数对象 `者` $(\Lambda, \mathrm{ev})$ 必须进入语义 Tier 0，不能只放进 `K` 语法栈：**
   - **局部 vs 全局粘合边界实检（`WenLi/GluingBundle.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GluingBundle.lean#L45-L160`)）：**
     - 二片拉回 `GluedView v₁ v₂ = {(x,y) : X₁×X₂ | v₁(x) = v₂(y)}` 仅需 `{群, 合, 化, 同}`；
     - **但多片图册 `HorizonAtlas`** 定义为 `admissible : Patch → (Claim → Val) → Prop` 且 `GlobalSection := ∃ global : Claim → Val, ∀ k, admissible k global`！同样，`DynamicXiang` 需 `∃ reduced : Q → Act → Q`，Lawvere 对角定理需 `ψ : A → (A → B)`！
     - 若 `者` 仅被当作 `K` 栈上的表面语序糖，则 36 字结构核缺失**指数对象 / 函子抽象 $(\Lambda, \mathrm{ev})$**，根本无法在一阶外形成函数载体 `Claim → Val`（除非仅对固定有限 `Claim` 手工展开为 $k$ 重积 `Val × … × Val`）！因此 **`者`（CwF $(\Lambda,\mathrm{ev})$，对齐 `WENLI-CORE` `函`）必须归位语义 Tier 0**（同时须严守一阶载体量化 vs 显式高阶模式参数的边界，避开 `DESIGN.zh.md` 审计 `B1` 的 Padoa 矛盾）。

3. **缺口 3（致命）· 自举定义注册算子 `谓`（分轨写入无环 `DefEnv`）与 Wall-3 隔离态 `读 [U]`：**
   - 47 字有元层引用 `称`（`v < n`），却**没有把衍生字（如 `象、守、器、生命、和`）按无环秩写入 `DefEnv` 并分轨 `S1 StructDef` / `S2 CalibratedDef` 的注册原语 `谓`**！无 `谓` 则 47 字无法自举长出 Tier 1+ 概念树；
   - 47 字缺少 `WenLi.ModeBase` 的第四构造子 **`读 [U]`（`ModeBase.du`）**，导致 Wall-3（孤立读解层禁止流入推理）在算子核里无处安放。

4. **探针检验（无需新原语，但暴露出 2 处隐藏陷阱）：**
   - **探针 (a) · 非交换性 / 先后序敏感（`先 / 后`）：** **无需新加 `先/后` 原语**——`化` 的态射复合 `g ∘ f` 与 `动` 的步进关系复合 $R_1 ; R_2$ 天然非交换，足以表达 $[f,g] \neq 0$（`QuantumOperatorLayer` `sharp_joint_iff_commute`）。**但致命陷阱在于：** 仓库既有 `wen_op_v0.json` (`refs/salvage/20261210-pre-v1-0415:Users/ren/theories/spec/wen_op_v0.json#L87`) 把 `而` 硬映射成可交换 `AND`，直接抹掉了先后序！必须把非交换串行复合（`化` 复合与 `既…乃/而后…`）与可交换合取（`合`/`且`）彻底切开。
   - **探针 (b) · 群单位元 / 群逆元 / 多群等变变换（`e, g⁻¹, •`）：** **逻辑上无需另增原语！** 仅凭裸载体 `群` + 有限积 `合` + 态射 `化` + `{皆, 可, 同}`，即可完全一阶公理化任意群 $(G, \mu:G\times G\to G, e)$、群作用 $\alpha : G \times X \to X$ 与多群等变同态 $f(\alpha_1(g,x)) = \alpha_2(\varphi(g), f(x))$。（如 [`DESIGN.zh.md`](../wen-bootstrapping-seed-design/DESIGN.zh.md#L46) 把可选 `GroupAction` 附在 `群` 上，仅属求解器快速通道优化，并非逻辑必需原语。）
   - **探针 (c) · `do(a)` 通道命名与写隔离：** 通道名即索引载体 `Idx` 中的元素（归 `群`），**无需新字**；但前提是 Tier 0 原语 **`施`** 必须显式公开 `SurgicalIntervention.ModularSystem` 的完整四元签名 `(Idx, channel, override, CausalScope)`——若把 `施` 简化为普通动作动词，立即退化为 Tier 2 全局动作商并击穿 `Inv-5`（`global_action_not_entails_modular_isolation` `[proved]`）。

5. **11 个 `K` 组合子的隐含缺口检出：**
   - `者所之其` + `若既以而` + `也矣乎` 中，缺少唯一无歧义外闭叉标点 **`；`** 与全核销 **`。`**（无 `；` 时 `若 A，则 B，C` 存在不可消除的归属歧义）、缺少时序退场配对字 **`乃`**（与 `既` 呼应）、缺少与瞬时镜头 `以 v` 区分的真实世界切换符 **`移境`**（`Inv-3`），以及在回指超过束宽 $B_{\max}$ 时的显式局域句柄（`此` 与天干 `甲/乙/丙`）。

---

### 2.3 最终极小生成基清单（Tier 0 本体极小核 vs Tier K 话语控制层 vs Tier 1 衍生字表）

经过上述一减一补，真正**无冗余、无缺口、零自环**的系统精确分层如下（与 [`DESIGN.zh.md`](../wen-bootstrapping-seed-design/DESIGN.zh.md#L40-L79) 16 元 `S₀` 交叉对账并标明 3 处逻辑细微差异）：

#### Tier 0 · 真正不可约的本体生成元（核心 16 元 + 显式开关/模式说明，共 16–18 元）

| 四律轴 | 编号 | 建议定字（括号为原47字对应） | 唯一数学接口 | 不可约分离见证（一阶 `0`-ax 有效） |
| :--- | :-: | :---: | :--- | :--- |
| **`境`（4）** | 1 | **`群`** | 载体引入 $C$（可选 `GroupAction` 加速标注） | 删之则底范畴 $\mathcal{B}$ 为空 |
| | 2 | **`化`** | 态射、`id` 与非交换复合 `g ∘ f` | 删之则无投影 $p$、商映射与非交换算子 |
| | 3 | **`境`** | 活性窗口 `View (Inner) (Outer)` + `enter / shift` | 同载体同态射下 `id` 窗（`定`）与 `fst` 窗（`缺`）不可分 |
| | 4 | **`合`** | 有限积 `(×, ⟨,⟩, π₁, π₂)` + 命题合取 `∧` | 删之无 `joinView`、`GluedView`、`G×X` 与合取 |
| **`衡`（4+2开关）** | 5 | **`同`** | 外延等同 `Eq` + `Eq.rec`（诱导 `ViewAgree`） | 无等号 FO 无法区分 `id` 与 `const_false` |
| | 6 | **`非`** | 构造性否定 `¬`（`悖 := 非(∀x, x=x)`） | 剩余皆正算子，全真模型不可表 `异/缺/退/悖` |
| | 7 | **`凡`**（`皆`） | 全称 / 右伴随 $\Pi_v$ | Kripke 模型证 `¬∃¬ ⊬ ∀`；**开关 A**：CwF 中吸收 `则`；严一阶 `FO` 中须带守卫或单计 **`则`**（7b） |
| | 8 | **`有`**（`可`） | 构造性存在 / 左伴随 $\Sigma_v$ | `0`-ax Kripke 模型证 `¬∀¬ ⊬ ∃`；**开关 B**：无 `离散量` 的纯 IPC 中 **`或`**（8b）不可约，有 `离散量` 时可消去但 IR 必保留 |
| **`迭`（4）** | 9 | **`动`** | 有向单步关系 $R : S\to S\to\mathrm{Prop}$ + 时钟（内置 `Inv-4` 退场） | `SiblingCorruptSystem` 证不可化归 `施` `[proved]` |
| | 10 | **`施`** | `ModularSystem(Idx, channel, override, CausalScope)` | `ConfoundedRoosterModel` 证不可化归 `动/观` `[proved]` |
| | 11 | **`迭`** | 双极不动点 `.lfp`（`StepReach`）与 `.gfp`（`GfpViable`） | $k$-EF 博弈证 FO 不可定义；`CwF` 锚定归纳三元组 |
| | 12 | **`量`**（替换 `序`） | `OrderedScale(零, 益(+), 不越(≤))` + `scale_kind ∈ {Nat[一,良基], Rat[δ], Real}` | $\mathrm{Th}(\mathbb{N},0,S,\le)$ 量词消去证 `+` 不可由 `≤` 定义 |
| **`格`（4+2模式）** | 13 | **`称`** | 严格升格引用 `StrictQuote v n := v < n` + 无损解引 | `ge_diagonal_po_ge` / `strictQuote_irrefl` `[proved]` |
| | 14 | **`愿`** | 正交价值纤维 `ModeBase.yuan [S3]`（`lean_anchors=[]`） | `ParamIndep.not_entails` (`独 ⊭`) `[proved]` |
| | 15 | **`者`**（从 `K` 升入） | CwF 抽象/指数 $(\Lambda, \mathrm{ev})$（受一阶/模式边界约束） | 无 $(\Lambda,\mathrm{ev})$ 无法封装带参算子与 `HorizonAtlas` 函数空间 |
| | 16 | **`谓`**（新增补漏） | 携 `body` 无环秩注册 `DefEnv`（分轨 `S1` / `S2`） | 无 `谓` 则无法自举任何衍生字表 |
| | *模式翼* | **`验[S2]` · `读[U]`** | `ModeBase` 其余二构造子（`li n → yan`, `¬(yan→li)`, `du` 孤立） | 与 `称[li n]`、`愿[S3]` 共同构成完整的 4-Wall 模式薄范畴 $\mathcal{M}$ |

> **与 `DESIGN.zh.md` 16 元 `S₀` 的精准对账：** 两者在主干 16 元（`群化境合 | 同非凡有 | 动施迭量 | 称愿者谓`）上实现 **16/16 独立收敛**；本文额外显性标出了三处不能扫进地毯的逻辑会计账：① 严一阶 `FO` 下 `则`（`→`）不能由裸 `∀` 推出（须绑定为守卫 `凡` 或明计 7b）；② `或` 仅借 `离散量[Nat]` 消去且 IR 必留原生节点；③ `ModeBase.yan [S2]`（`验` 的位格半身）与 `ModeBase.du [U]`（`读`）是 `格` 不可约的模式构造子，不应在计数时悄悄隐身。

#### Tier K · 古典文言话语控制与作用域效应层（独立于 Tier 0 本体计数）
- **K-1 焦点替换组合子：** `所`（受事翻转）、`之`（投影/域限）、`其 / 此`（远/近回指，超 $B_{\max}$ 退用 `甲/乙/丙`）、`者`（兼具 Tier 0 抽象与表层槽打包）；
- **K-2 作用域控制与标点：** `若…则…`（假言回滚）、`既…乃/而后…`（时序退场）、`以`（瞬时孔径镜头，严分于世界 `移境`）、`而`（非交换串行复合）、`也 / 矣 / 乎`（静断 / 动结 / 纯问）、**`；`**（唯一外闭叉符）与 **`。`**（全核销符）。

#### Tier 1 · 经典衍生字表（全部 19 个被消融字 + 核心高阶衍生词，100% 真诚长自 Tier 0）
- **原 47 字中降格为 Tier 1 的 19 字：**
  - *L1（秩 1）：* `观`（`境+化`）、`异`（`非+同`）、`逾`（`量.不越+异`）、`且`（`合` 之 `∧`）、`逆`（`化+凡+同+合`）、`悖`（`非(凡 x, 同 x x)`）、`守`（`迭.gfp`）、`退`（`动+合+非`）、`恒`（`凡+量+化` 或 `守`）、`储 / 耗 / 补`（三 `化` 映入 `量`，合成 `器`）；
  - *L2（秩 2）：* `分`（`同(p x, p y)` / `FiberSplit`）、`唯`（`凡+则+同`）、`定`（`DingV`）、`略`（`LueV`）、`缺`（`QueV`）；
  - *L3（秩 3）：* `象`（`StaticXiang` / `DynamicXiang` / `SurgicalXiang`）、`探`（`RefinesView` + `ProbeSubst` + 可选 `施` + `验[S2]`）、`验（前缀定理半身）`（`prefixView T` 上 `QueV` 证 `验 ⊭`）。
- **继续自举长出的标志性衍生结构：** `图册 / 步传 / 贯 / 阻 / 戾`（`HorizonAtlas` 与 `MobiusTriCycle`）、`止`（`施.channel` 静滞）、`器 / 竭 / 余`（`DiscreteDissipative`）、`生命`（锚定中立之开放自守耗散 `器`）、`和 / 齐同 / 锁 / 镜`（复调共生与敞镜）。

---

## 三、丰富扩张缝隙（`Prop → Cost/Prob`, $\mathcal{C}_0 \hookrightarrow \mathcal{C}_\varepsilon$）与可判定性定理

### 3.1 撕开漂亮口号：为什么 `Prop → Prob`（`噪 / 率`）绝不是「只换 `衡`、不动 `境·迭·格`」

提案中有一句极诱人的口号：*“加入 `噪 / 率` 从内核 $\mathcal{C}_0$ 扩到外环 $\mathcal{C}_\varepsilon$，只需把 `衡` 的丰富基底从 `Prop` 换成 `Cost/Prob`，保持 `境 · 迭 · 格` 不变。”*

直对照仓库机检代码 `Becoming/Kernel/Enriched.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Enriched.lean#L48-L62`)、`OperationalSpace/Base.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Base.lean#L20-L45`) 与 `CrossScaleUnification/EpsilonQuotient.lean` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/EpsilonQuotient.lean#L51-L317`)，我们给出**无情裁决：该口号混同了两种截然不同的范畴提升——它对 Lift 1（`Cost` 拟度量丰富化）成立，但对 Lift 2（真随机 `Prob` / `噪 / 率`）严格不成立！** `[proved]` + `[argued]`

| 对比维度 | **Lift 1：$\mathcal{C}_0 \hookrightarrow \mathcal{C}_{\mathrm{Cost}}$**（`Cost` / `OrderedScale` 量化丰富） | **Lift 2：$\mathcal{C}_0 \hookrightarrow \mathcal{C}_{\mathrm{Prob}} = \mathcal{C}_\varepsilon$**（真随机 `噪 / 率` / 量子通道） |
| :--- | :--- | :--- |
| **精确范畴机制** | **Quantale / 预序幺半群丰富化**：真值格 $\mathbf{2} \mapsto ([0,\infty]^{\mathrm{op}}, +, 0)$ 或任意 `OrderedScale` $M$ | **底范畴单子切换（Giry / 有限分布单子 $\mathcal{D}$）**：笛卡尔范畴 $\mathbf{Set} \mapsto$ **马尔可夫范畴 $\mathbf{Stoch} = \mathbf{Kl}(\mathcal{D})$**（或 `BaseNormSpace` + `PositiveUnitMap`） |
| **对 `境` 的冲击** | **真保持不动**：窗口仍是普通确定性映射 $v : \text{里}\to\text{表}$，拉回与 `joinView` 照常成立 | **实质改写！** 含噪观测 `观` 变为马尔可夫核 $q : S \to \mathcal{D}O$；**$\mathbf{Stoch}$ 非笛卡尔**——复制映射 $\Delta : X \to X\times X$ 对随机通道不再自然（$\Delta\circ f \neq (f\times f)\circ \Delta$），两扇含噪窗的 `joinView ⟨v₁,v₂⟩` 不再唯一存在（须明示联合耦合/条件独立！），且一般拉回 `GluedView` 不存在，须退为几乎必然分解（disintegration） |
| **对 `迭` 的冲击** | **真保持不动**：仍是普通确定性步/关系 `Process`，加 `IsScaleDPI`（$d(fx,fy)\le d(x,y)$）与 `VSimulation` | **实质改写！** ① 演化步从 `S→S→Prop` 变为**马尔可夫核 `K : S → Act → FinDist S`**，复合变为 Chapman–Kolmogorov 积分 `pushKernel`（**不可能用模糊真值格 $[0,1]$ 的 $\sup/\inf$ 模拟**：两条各占 $1/2$ 概率的互斥路径汇入同态必须满足线性加法 $1/2+1/2=1$，而非幂等并 $\max(1/2,1/2)=1/2$！）；② 精确商松弛为 **$\varepsilon$-近似 TV 商**（`IsEpsApproxQuotient`），$T$ 步偏移呈 $T\cdot\varepsilon$ 累积（`eps_quotient_t_step_tv_bound` `[proved]`）；③ 外科写隔离 `Inv-5` 从逐点相等变为**边缘分布相等**（`IsEpsApproxSurgicalQuotient` L74–76 `[proved]`） |
| **对 `衡` 的冲击** | 伴随三元组干净丰富为 $\inf \dashv v^* \dashv \sup$，`LueV` 变为零纤维振幅（或 $\le \varepsilon$） | 失去独立于先验的 $\Sigma_v \dashv v^* \dashv \Pi_v$ 伽罗瓦三元组：转为**测度前推与观测量拉回的对偶** $\langle q_*\mu, g\rangle = \langle \mu, q^* g\rangle$（贝叶斯逆 $q^\dagger$ 强依赖先验 $\mu$！）；`QueV` 升级为 KL 散度见证（`fiberSplit_iff_exists_kl_witness`）与非马尔可夫漂移下**退火 Ville 超鞅**及精确击穿半径 $\eta^* = e^\mu - 1$（`eps_quotient_ville_reserve_bridge` `[proved]`） |
| **对 `格` 与公理层的冲击** | **全保 `0`-ax `Init`**（`Becoming.Kernel.Enriched` `[]` 公理） | **双防火墙不变，但跨过公理与封存缝隙！** `eps_quotient_never_certifies_eternal`（`验 ⊭`）与 `eps_quotient_not_entails_normative`（`独 ⊭`）照常成立 `[proved]`，但数学基底从 `0`-ax `Init` 跃至 **Mathlib `3` 公理**（`ℝ, log, exp`），永久位于冻结 `DCERT\x01` 之外，经 `归图` 契约（`spec/guitu_registry.json`）桥接 |
| **保守嵌入性** | $\mathbf{2} \hookrightarrow \mathrm{OrderedScale}$ 保守嵌入 | 在 $\varepsilon = 0$ 与 Dirac 核 `diracDist` 上，**精确无损退回确定性商同态**（`eps_zero_recovers_exact_quotient` `[proved]`） |

**架构收束结论：** 不要用「只换 `衡` 基底」掩盖这道真实的范畴裂缝！系统应诚实声明**三阶同心架构**：
$$\mathcal{C}_0\;\text{(`0`-ax `Set`/`CwF`, 精确纤维)} \;\hookrightarrow\; \mathcal{C}_{\mathrm{Cost}}\;\text{(`0`-ax `OrderedScale` 丰富, 不动 `境·迭`)} \;\hookrightarrow\; \mathcal{C}_\varepsilon\;\text{(Mathlib `Stoch`/`BaseNormSpace` 马尔可夫单子提升, 含 `噪/率`)}$$
其中 $\mathcal{C}_0 \hookrightarrow \mathcal{C}_\varepsilon$ 在 $\varepsilon=0$ 上有 `eps_zero_recovers_exact_quotient` 机检保真，但 $\varepsilon>0$ 的真随机层必须接受 `境`（马尔可夫通道与显式耦合）、`迭`（核积分与边缘隔离）与 `格`（`归图` 3 公理边界）的同步显式升格！

---

### 3.2 判定「一篇未见古文是否讲理」的可判定性边界定理 `[proved]` + `[argued]`

设 $T$ 为一段已按 `K` 组合子解析为中间表示（`SeedFlowIR`）的未见古典文言，问：**能否设计一个总停机算法判定 $T$ 是否构成系统级 `理`（即同时通过 `P1–P4` 与 `Inv-1..Inv-7`）？**

#### A. 四道不可判定硬墙（为什么全系统永无单一全能判官）

1. **墙 U1（一阶关系有效性不可判定 `[proved]` 经典定理）：** 仅用 `{群, 化, 动, 同, 非, 凡, 有, 则}` 即可编码含单个二元关系 $R$（`动`）的完整一阶逻辑；依 Church–Turing 定理有效集仅半可判定（r.e.-完全），依 Trakhtenbrot 定理有限可满足集与普遍不可满足集不可递归分离。
2. **墙 U2（不动点 `迭` + 非线性算术 `量` 不可判定 `[proved]`）：** 在无穷载体上叠加 `Lfp`/`Gfp` 达 $\Pi^1_1$-难；在整数 `量` 上一旦引入变量间乘法（非线性丢番图方程）即撞 Matiyasevich 定理（希尔伯特第十问题）。
3. **墙 U3（高阶 `者` / 依值类型证明搜索不可判定 `[proved]`）：** μCIC 证明**检验**可判定（冻结 `daoli-kernel` v1.1），但自动**构造**任意高阶 `S1` 证明不可判定。
4. **墙 U4（经验真值与无穷未来 `验 ⊭` `[proved]`）：** 现实载体是否真满足 `ModularWriteIsolated`、已知漂移上界 $\eta$ 或 $T+1$ 步仍维持 `LueV`，在结构上永不可由有限日志判定（`wall1_prefix_split_refutes_eternal_cert`、`eps_quotient_never_certifies_eternal`）。

#### B. 精确可判定四片段（`F0–F4`）与「非对称健全 + 诚实 `缺` 兜底」定理 `[argued]` + `[conditional]`

尽管全语言不可判定，日常「讲理」的核心病灶（`P1–P4` 与 `Inv-1..7`）绝大多数落在以下 **四个精确边界的可判定片段** 内：

| 片段 | 覆盖的 `理` 机制与算子子集 | 精确算法与复杂度 | 完备性边界（`定` vs `⊥`/`缺`） |
| :---: | :--- | :--- | :--- |
| **F0 · 静态结构与防火墙门控** | `Inv-1`（良型、`DefEnv` 拓扑无环）、`Inv-3`（`LueGuard` 移境重开）、`Inv-4`（`StepRetired` 级联）、`Inv-7`（`ModeHom` / `S3` 零锚 / `U` 隔离 / `StrictQuote v < n`） | 拓扑排序 + 格单调传播 + 整数 `<` 比较；**$O(n \log n)$** | **对 `定` 与 `⊥` 双向完全且 100% 确定性可判定**（`daoli-elab::fiber_ir` `SealGate` 已落地核心）。 |
| **F1 · 小域有限模型与单调/EPR 片段（`P1` + `施`）** | **F1a（完备子片段）：** 一元一阶逻辑（$k$ 谓词有 $\le 2^k$ 有限模型性质）、无函数符 Bernays–Schönfinkel EPR（$\exists^*\forall^*$）、以及**显式声明有限基数界 `cardBound ≤ N`** 的系统（按算子元数分级：静态单窗 $N\le 6$（贝尔数 $B_6=203$）、动态单步/外科 $N\le 4$、群作用 $|G|\le 6$）；<br>**F1b（一般无界载体）：** 同上小域反例搜索 | 轨道规范形有限枚举 + 0-TCB 直接求值验算反例对 `(e₁, e₂)` | **F1a：对 `定`/`⊥`/`缺` 双向完全可判定**；<br>**F1b：严格非对称**——找到反例必为真 `⊥`/`缺`（`COUNTEREXAMPLE_EVAL_VERIFIED`），**搜不到反例绝不可宣称 `定`**，必须转 F2–F4 或退回 `缺`！ |
| **F2 · 线性算术耗散片段（`Inv-6` `量` 账本）** | **F2a (`QF_LRA`)：** 精确有理线性不等式（`储'+耗 ≤ 储+补`、`耗₁+耗₂ ≤ 补₁+补₂`、`底+r ≤ 储`、$T\cdot\varepsilon$ 界）；<br>**F2b（Presburger 算术 `PA`/`QF_LIA`）：** 离散 `量[Nat]` 线性算术与 `CutAt` 有限步耗尽 | 精确有理 Simplex（**须用 `BigRat` 或 `CheckedI64` 溢出即退 `缺`，严禁 `i64` 静默回绕！**）+ Farkas 证书；离散量附加整性核验 / Cooper 消去 | **`QF_LRA` 与 `PA` 均完全可判定**（`QF_LRA` 具 Farkas 不可满足证；`Nat` 反例必核整性）；一旦出现变量乘积即越界退 `缺`。 |
| **F3 · 有限 $\mu$-演算（`P2` `迭`）与有限图册粘合（`P3` `合/阻`）** | **F3a（有限态 `Lfp`/`Gfp`）：** $|S|=n$ 上 `StepReach`/`GfpViable`；<br>**F3b（主 $G$-丛双射图册）：** 如 `MobiusTriCycle`、任意 $N$ 环五度音差；<br>**F3c（一般关系型 `HorizonAtlas`）：** 如 `speckerAtlas`、`squareAtlas` | **F3a：** 单调不动点迭代至多 $n$ 步，$O(n\cdot|R|)$；<br>**F3b：** 生成树基本环路和乐积 $\mathrm{hol}(\gamma_e)\stackrel{?}{=}\mathrm{id}$，$O(|V|+|E|)$；<br>**F3c：** 有界回溯 CSP / CDCL（如 $|V|\le 12, |\mathrm{Val}|\le 3$） | **F3a/F3b 多项式完全可判定**；**F3c NP-完全**，有限预算内双向完全，超预算 fail-closed 退回 `缺 (BUDGET_EXCEEDED)`。 |
| **F4 · 等式同余与双核证签验证（`同/化` + 高阶 `S1`）** | **F4a (`QF_EUF`)：** 无量词等式/态射复合链（如 `非属求逆必悖` 的基例、换标不变）；<br>**F4b（显式证明项 `DCERT\x01`）：** 任意超出 F0–F3 的高阶 `S1` 定理 | E-Graph / Congruence Closure（$O(n\log n)$）；冻结 `daoli_kernel_wasm.wasm` × `wen-kernel.wasm` 双核检验 | **F4a 多项式完全可判定**；**F4b 对已给证明 100% 确定性可判定**（证明发现本身保持不可判定，未附证明则诚实吐 `缺`）。 |

**定理（总停机非对称健全裁决契约 `[argued]` + `[conditional]`）：**
令裁决器 $\mathcal{E}(T) \in \{\text{定},\; \text{略}(\text{境}),\; \text{⊥}(w),\; \text{缺}(\mathrm{subcode})\}$ 按 `F0 → F1/F2/F3/F4a → F4b` 级联运行，并满足四条铁律：
1. **零假 `定` 律：** $\mathcal{E}(T)=\text{定}$ 当且仅当 $T$ 落入某完备片段（`F0 / F1a / F2 / F3-within-budget / F4a`）且获得正面证书，或携 `F4b` 双核 `DCERT\x01`；
2. **零假 `⊥` 律：** $\mathcal{E}(T)=\text{⊥}(w)$ 必附可由独立 `0`-TCB 重放器校验的有限见证 $w$（如空纤/全假见证、和乐扭转环、Farkas 乘子、违规 `StrictQuote`/`ModeHom`）；
3. **局境守卫律：** 含任何 `S2` `CalibratedDef` 或 `LueGuard` 时，顶层徽章封顶于 `略(境)` / `S2_UNTRUSTED_SKETCH`，永不封入 `DCERT\x01`；
4. **诚实兜底律（`缺` 吸收不可判定界）：** 凡命中未映射实词（`UNMAPPED_YET` / `UNMAPPED_RUN` / `?op_如`）、回指超束宽（`AMBIGUITY_OVERFLOW`）、算术溢出（`ARITH_OVERFLOW`）、预算超限（`BUDGET_EXCEEDED`）、规范立向（`NORMATIVE_S3`）、或超出 `F0–F4` 的不可判定高阶目标，**一律确定性停机并输出 `缺(subcode)`**。由此系统在**永不自欺**的意义下完全自洽，且把真实不可判定性诚实暴露为开放欠债 `DebtTel`！

---

## 四、向下收编核验（Rule 4）与系统完备性终裁

### 4.1 与仓库六大既有基座的精确向下收编矩阵（绝不另立并行山头）

| 仓库既有基座（已直读核验） | 相对 `(境·衡·迭·格) + K` 的精确关系 | 能否干净向下收编？ | 暴露出的真实碰撞 / 缺口 |
| :--- | :--- | :--- | :--- |
| **1. [`Becoming.Kernel.*`](../../KERNEL.md)**（`Modal`, `DissipativeOpen`, `Enriched`, `Diagonal`, `FiniteCounting`） | **0-公理数学母核**：提供 `Closed/Gfp/Lfp/FiberSplit/ParamIndep`、`OrderedScale`、`QuasiDist/VSimulation`、Lawvere `gap_unsaid`、`CutAt` | **✅ 可干净收编**（`WenLi/Pillars.lean` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Pillars.lean`) 已桥接 `P1–P4` 与双防火墙） | ① 仅当把 `序` 升格为 `量` 后才能真正吸收 `DissipativeOpen`；② `Enriched`（`QuasiDist`/`VSimulation`）归入 **Lift 1 $\mathcal{C}_{\mathrm{Cost}}$**，尚待接回算子机状态层。 |
| **2. `WenLi` (`archive/v1-final:theories/becoming/daoli/WENLI-CORE.zh.md`)**（10 模块 `228` 定理 `0`-ax：`Laws`, `Naming`, `Pillars`, `Taxonomy`, `GluingBundle`, `UCICDerivation`, `Sealing`, `OperatorFiber`, `Cases`） | **四律本体核的现成 Lean 4 实现**（含 CwF `β/η/ζ`、`HorizonAtlas`/`MobiusTriCycle`、`StaticXiang`/`DynamicXiang`/`BoundShu`） | **✅ 即本系统的 `0`-ax 本体岩床**，严禁重复造轮！ | ① **关键单字碰撞须即刻消解：** `WENLI-CORE.zh.md` (`archive/v1-final:theories/becoming/daoli/WENLI-CORE.zh.md#L196`) §6.2 选 `施` 作 μCIC `app`（并留零冲突备选 **`投`**），而本算子机与 `wen_op_v0.json` 用 **`施`** 指外科干预 `do(a)`——**建议 μCIC `app` 定字采用预审零冲突的 `投`，把 `施` 专留外科 `do(a)`**；② `WenLi` 尚无 `K` 机状态步进与 `GroupFactorization`。 |
| **3. `ScaleRenormalization.SurgicalIntervention` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/SurgicalIntervention.lean`)**（`0`-ax `Init`） | **`Inv-5` 与原语 `施` 的精确定义与分离证成**（三层商阶梯、`ConfoundedRoosterModel`、`SiblingCorruptSystem`、`no_extraneous_roots_iff_injective`） | **✅ 零改动直接并入 Tier 0 `施`** | 前提：`施` 必须在 IR 中暴露 `(Idx, channel, override, CausalScope)` 完整接口，不可压扁成普通动作动词。 |
| **4. `CrossScaleUnification.EpsilonQuotient` (`refs/salvage/20261210-pre-v1-0415:experiments/integrated-correction/general-framework/generative-basis/lean/cross-scale-unification/CrossScaleUnification/EpsilonQuotient.lean`) & `OperationalSpace.Base` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Base.lean`)**（Mathlib `3`-ax） | **外环 $\mathcal{C}_\varepsilon$（Lift 2）的现成机检理论**（`IsEpsApproxQuotient`、$T\cdot\varepsilon$ 界、$\eta^*=e^\mu-1$、`BaseNormSpace` DPI、双不推） | **✅ 收编为外环 `Ext-Q`（经 `归图` 契约）** | 必须放弃「只换 `衡` 基底」的失实宣传，明示 Lift 2 为马尔可夫单子/正迹保映射提升，且以 `eps_zero_recovers_exact_quotient` 为 $\mathcal{C}_0 \hookrightarrow \mathcal{C}_\varepsilon$ 精确接榫点。 |
| **5. [`formal/Dao/Core/`](../../../formal/Dao/Core/WenSemantics/SituationOperator.lean)**（活 `main` 11 模块 `0`-ax 结晶核，尤以 `SituationOperator`） | **`SitOp` 静态+守卫快照核与 `Refines(π, H, A, B)` 主比较关系**（含非空见证防 $\bot\cong\bot$、`TrustBadge`、`epistemicClamp`、`lueGuardShiftReopensQue`） | **✅ 双向互补合并（绝不造第二套 `SitOp`！）** | ① `Dao.Core.SituationOperator` 已有本提案缺失的 **非空见证护栏（防空真同构）** 与 **4 级诚实 `TrustBadge`**；② 本提案为其补齐缺失的 `Inv-4` `StepRetired` 动态账本、`Inv-5` `ModularSystem` 通道隔离、`P3` `HorizonAtlas` 与无括号 `K` 前端；落地时应将 `K` 前端直接降维至扩展后的 `SitOp` + `FiberIR`。 |
| **6. `spec/wen_op_v0.json` (`refs/salvage/20261210-pre-v1-0415:Users/ren/theories/spec/wen_op_v0.json`) / `wenli_sitop_v1.json` (`refs/salvage/20261210-pre-v1-0415:Users/ren/theories/spec/wenli_sitop_v1.json`) & `daoli-elab::fiber_ir` (`archive/v1-final:daoli-wasm/crates/daoli-elab/src/fiber_ir.rs`)** | **现役确定性管线与唯一 `SealGate`**（复用 `lexer.wen`、零词禁、Rule 2 `如`、冻结 `daoli-kernel` v1.1 `178,251 B`、`wen-sitop.wasm` Ops `0..7`） | **✅ 原位演进升级**（保留 `lexer.wen`、`SealGate` 与冻结双微核） | ① `wen_op_v0` 仍重度依赖西式括号 `（…）` 与 ASCII 符号 `<= / + / *`，且把 **`而`** 误映成可交换 `AND`；② `wenli_sitop_v1` 的 `≤6!` 双射搜索搜不出 `归`（满射商）与 `属`（单射嵌入），且 `i64` 算术在多步 Simplex 下有溢出风险——均须原位升级而非另起新仓。 |

---

### 4.2 诚实终裁：离「完整、自洽、可执行系统」还差什么？

直接回答 Ren 的总问题——**我们现在的发现能不能构成一个完整、自洽、可执行的系统？**——答案不能笼统说「能」或「不能」，必须按三层诚实切开：

1. **数理本体自洽性：`[proved]` + `[conditional]`（已成立，前提是执行本文三刀修正）**
   - 修正记法为 **分级纤维超教义 + 松弛余代数/双不动点 + `OrderedScale` + 两层作用域效应 `K`**，把 36 个结构算子消融并补漏为 **16–18 元真正极小 Tier-0 基底**，并把外环扩张诚实劈分为 **Lift 1 (`Cost` 0-ax)** 与 **Lift 2 (`Prob` 马尔可夫单子 Mathlib)** 后，整套数学体系在 **无矛盾性、最小独立性、双防火墙隔离（`验 ⊭`/`独 ⊭`）与向下吸收仓库全部 `0`-ax 岩床** 上**完全自洽且闭合**。
2. **今天尚未完工的形式与工程拼图：`[open]`（可攻破，完工前不可宣称「已成可执行完备系统」）**
   - **缺口 G1（Lean 形式化拼图）：** 仓库尚未落地对 `K` 作用域效应机（`evalSeed` + `若/以/既/乎` 四条相干律）以及跨步执行保持 `Inv-1..Inv-7` 的 `0`-ax Lean 证明（即 [`DESIGN.zh.md`](../wen-bootstrapping-seed-design/DESIGN.zh.md#L311-L318) 规划的三块封顶石：`GroupFactorization.lean`、`SeedMachine.lean`、`SeedInfoBridge.lean`）；
   - **缺口 G2（无括号 `K` 组合子前端与单轨 SSOT 求解器）：** 现役 `wen_op_v0.json` 仍为括号语法，`wenli_kernel.py` / `wen_author.py` 仍有待退场之旧启发式，尚未将无括号 `K` 解析器 + `F0–F4` 分级求解器（含 `BigRat`/`CheckedI64` 防溢出、角色保型一般映射搜索、双轨 `2.3a` 群和乐 + `2.3b` 关系 CSP）落地到单一权威 `wen-sitop.wasm` + 独立 `0`-TCB 重放器；
   - **缺口 G3（单字碰撞与量化纪律锁死）：** 须在仓库 SSOT 中正式解决 `施`（μCIC `app` 改 `投` vs 外科 `do(a)` 留 `施`）、`皆`→`凡`、`可`→`有`、`序`→`量`、`而` 去交换性，并在 IR 中锁死「一阶载体量化 + 显式模式参数 + 非空见证防 $\bot\cong\bot$」。
3. **永久性的诚实开放界（绝非工程缺陷，而是数学与世界本身的硬边界）：`[proved]` / `[open]` / `【立】`**
   - **不可判定界（U1–U3）：** 全语言超出 `F0–F4` 的任意高阶/非线性问题必以诚实 `缺` 停机，永无全知静态判官；
   - **模世硬界（`验 ⊭`）与自由文本投影墙：** 机器只能对进入受控算子流（或显式标注 `S2_UNTRUSTED_SKETCH` 的草稿）的结构负责，无法替自由散文（`PEW1` `unparsed_paraphrase_wall`）或有限观测之外的现实未来签发永恒安全证书；
   - **律义硬界（`独 ⊭`）：** 无论系统多完备、多「讲理」，它永远只把通往 `存 / 锁 / 竭 / 阻` 的真实账本摊在阳光下；选择向 `生生`（`愿 [S3]`，`【立】`），永远属于活主体自身，不属于任何算子推演。
