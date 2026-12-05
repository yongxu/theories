# 认知生成文法形式规格 v1（`CGG2`）：动力学、衍生结构与有界重入的生成代数

> **定位与认识论边界（`AGENTS.md` Rule 1）：** 本文档是 **Row `CGG2`**（`.claude/worktrees/cgg2-grammar-spec-dissection/experiments/cognitive-grammar-dissection/`）的正式形式规格说明书，与协同实现线 `CGG1`（`02195a9c`）、`PRC1`、`PRC2` 及 `daoli-wasm` 相向而行且文件严格零重叠。文中引用的每一条数学边界（`Closed`、`Gfp`、`ContextEq`、`merged_reads_alike`、`exactSummary_iff_fibers`、`Kernel.Diagonal.gap_unsaid`、`ParamIndep.not_entails`、`PremiseRecognition`、`SymbolicFlow`、`OperationalSpace`、`ConstructiveSynthesis`）均指向仓内已由 Lean 4 机检通过的实名定理；**6 种认知类、5 类组合子代数与代价传播演算**本身属于认知中间表示（Cognitive IR）的形式规格设计，将在 Track B 中以全部 `74` 个胶水字与 `61` 条 `DaoliNative` 原生定理实测压力，并将撞墙结论反向回灌为第 9 节 Spec v1.1 增量。

---

## 一、立意总纲：拆穿“名词—动词”表层二分

传统语言学与早期形式前端把“名词（东西）”与“动词（动作）”视为先验对立的词类，再以形容词、介词、情态词打补丁。站在我们仓内一以贯之的**内在因果流**（`Becoming.Grammar`、[01-ROOT.md](../../theories/becoming/chapters/01-ROOT.md)、[08-METHOD.md](../../theories/becoming/chapters/08-METHOD.md)）视角下，这一二分必须被掀翻重建：

1. **动力学先在，结构是演化出来的稳定角色：** 山是极慢尺度的不变约束；河流是通过水流持续生灭而维持的等价续存类（`续 = 缘 ⊓ 类`）；生命是在守卫条件下不断再生自身边界的最大不动点（`核[守步]` / `Gfp`）。
2. **“把动力学抽象成结构”必须严格拆成两种性质相反的操作：**
   - **粗粒化 / 商化（`C3_QUOTIENT`）：** 通过摘要映射 $\pi : \alpha \to S$ 折叠微观差异，把复杂过程打包成宏观名词（如“河流”“市场”“安全分”）。**必然代价：产生盲区**——凡经摘要读取者，必无法分辨被摘要合并的纤维（已证：`Kernel.Modal.merged_reads_alike`、`exactSummary_iff_fibers`）。
   - **高阶对象化 / 反射提升（`C4_REIFY`）：** 把映射 $f : A \to B$、规则 $R$ 或策略 $\pi$ 本身提升为更高阶的载体，让元动力学 $F : f \to g$ 作用于其上。这一步**未必丢信息**，但一旦闭环自指或失去外部因果穿透，**必然撞上两堵硬墙**：表达上的 Lawvere 对角不完备（已证：`Kernel.Diagonal.gap_unsaid`）与动力学上的自指锁死/判断冻结（已证：`RuleCapture`、`SymbolicFlow.Tripartite.pure_self_refit_freezes_judgment_under_drift`）。
3. **现实—认知—语言三层统一于内在因果流：** 认知与语言不是站在现实之外的另外两套平行文法，而是生长在同一因果流内部的子系统：现实是底层耦合与耗散演化；认知是局部有界系统通过 `C3` 粗粒化 + `C2` 凝聚 + `C4` 高阶重入构建内部模型；语言是多个认知体之间对齐粗粒化结构与组合操作的公共路由协议（[SYMBOLIC-FLOW-AND-LIVE-DUALITY.md](../../theories/becoming/topics/SYMBOLIC-FLOW-AND-LIVE-DUALITY.md)）。

---

## 二、六个正交认知类（`S0..S5`）——取代传统十大词性

| 类 ID | 中文名 | 英文名 | 取代的传统词性 | 对应的 Lean 4 形式域 | 编译器类型硬约束 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `S0_CARRIER` | **位 / 态** | Carrier / State | 指示词、专名、具体个体名词 | $\alpha$、`State`、`Fin n`、`Trace`、高阶提升后的 `(A → B)` | 区分的基底载体；脱离关系无独立静态本质。 |
| `S1_DYNAMICS` | **际 / 化** | Dynamics / Channel | 动词、副词（演化约束）、动名词 | $R : \alpha \to \alpha \to \mathrm{Prop}$、`Process`、`KrausChannel`、映射 $f : A \to B$ | 第一生成原语；传统副词归约为对 `S1` 的约束或高阶修饰。 |
| `S2_STRUCTURE` | **界 / 形** | Derived Structure | 普通/抽象名词、形容词、空间介词 | 谓词 $P : \alpha \to \mathrm{Prop}$、`类`、`界`、`核`（`Gfp`）、子水平集 `储 ≤ R` | **禁止无源悬浮**：每个 `S2` 项在 AST 中必须绑定其构造组合子（`C1/C2/C3`）与来源动力学。 |
| `S3_SCALE` | **量 / 序** | Scale / Order / Measure | 程度量词、比较级、度量名词 | `OrderedScale`、`QuasiDist`、`BaseNormSpace`、概率 `率`、散度 `熵`、`耗/补/储` | 已于 `01-ROOT.md` 与 `KERNEL.md` 证明：纯关系文法无法表达平衡与抵消，必须显式带入标尺。 |
| `S4_CONTEXT` | **境 / 窗** | Immanent Context / Horizon | 代词、时态体貌、示证词 | 内在视点 `ctx`、有限时间窗 `窗[T]`、读出接口 `读`、局域视角 `内` | 强制落实内在性：任何观测都发生在因果流内部的有限接口上。 |
| `S5_ORIENTATION` | **愿 / 义 `[∅_dyn]`** | Stratum-3 Normative Offer | 伦理“应当”、规范祈使 | Stratum-3 定向字 `生` / `计` / `愿`（硬锁 `anchors == []`） | **Firewall 2 类型隔离锁**：不存在任何从 `S0..S4` 推导出 `S5` 的类型规则。 |

---

## 三、五类桥接组合子代数（`C1..C5`）

### 3.1 `C1_PROJ` —— 端点与关系投影（无损切片，动力学 → 结构）
- `能[R] := λ x. ∃ y, R x y`（施事/源域投影）
- `所[R] := λ y. ∃ x, R x y`（受事/产物像投影）
- `逆[R] := R˘`（关系逆转）
- `者[P] := {x // P x}`（子类型/承载实体化）
- `自[R] := λ x. R x x`（自反限制）
*古汉语印证*：「生」为裸关系 `S1`，「能生 / 所生」直接将其两端投影为 `S2`；「者」将谓词约束打包回载体 `S0`。无需为每个动词另造静态名词词根。

### 3.2 `C2_CONDENSE` —— 不变性与不动点凝聚（过程 → 稳态实体）
- `闭[R] P := ∀ x, P x → ∀ y, R x y → P y`（动力学下封闭的区域）
- `核[F] x := ∃ K, (∀ u, K u → F K u) ∧ K x`（Knaster–Tarski 最大不变不动点 `Gfp`）
- `及[R]` / `所闭[R]`（传递可达 / 自反传递可达）
- `守步[R, G] K x := G x ∧ Box_R K x`（守卫单步算子）
- **`AA` 叠字算子代数**：把静态词表升格为结构迭代组合子——`步步`（沿路径归纳 `«历之定前»`）、`代代`（按代际族求和 `LineageInflow`）、`阶阶`（封装树层级归纳 `SealTree`）、`缓缓`（参数趋近临界极限 `Tendsto`）、`生生`（在 `C2` 侧为续生 `Gfp` 迭代，在 `S5` 侧与伦理向度严格隔离）。

### 3.3 `C3_QUOTIENT` —— 粗粒化与商化打包（有损微观 → 宏观概念）
- `界[π] := λ x y. π x = π y` / `同[L] s t`（摘要划分与语境等价）
- `分[π] s := {x // π x = s}`（纤维拆解）
- `细[R', R]` / `宽[W, C]`（精化与扩宽序）
- **强制代价标签 `OBL_QUOTIENT_BLINDNESS`**：任何由 `C3_QUOTIENT` 构造的宏观名词 `S2`，编译器强制挂接纤维盲区账单，下游推理必须要么给出精确汇总条件 `拟确[L, π]`（`exactSummary_iff_fibers`）予以消解，要么将残余盲区显式保留到最终定理边界。

### 3.4 `C4_REIFY` —— 高阶重入与元提升（动力学 → 高阶载体）
- `升[f : A → B]`：将映射/规则打包成高阶载体 `S0_ho`
- `律[d, v]`：带动力学参数 $d$ 与评价参量 $v$ 的规则对象
- `策[G]`：作用在历史/信念空间上的高阶策略
- `指[ψ]` / `移[f]`：内部指称族（`Says`）与对角移位映射（`Moves`）
- **双重强制代价标签**：出现闭合自指即挂接 **`OBL_DIAGONAL_INCOMPLETENESS`**（Lawvere 遗缺界）；出现策略/规则仅依赖自身输出重拟合而缺乏外部因果穿透 $1 - \lambda > 0$ 时，挂接 **`OBL_SELF_REFIT_LOCK`**。

### 3.5 `C5_COMPOSE_MODAL` —— 耦合组合与三拆模态
- **耦合组合**：串行 `而[R, S]`、并行/交会 `合[R, S]`、双向/环路互耦 `相[R]`（强制挂接 **`OBL_CYCLIC_GAIN_DISSIPATIVITY`**，要求中性平衡 `耗 ≤ 补` 或小增益 $\gamma_1\gamma_2 \le 1$）。
- **把自然语言模糊的“情态词”严格三拆**：
  1. `必[R]`（动力学必然：$\mathrm{Box}_R$）
  2. `返[P, T]`（开放未来可达：`AG EF`，强于安全性 `Kernel`）
  3. `验[M, T]`（Rule 2 有限窗检核：只允许输出 `拒` 或 `未决`，强制挂接 **`OBL_FIREWALL1_NO_ETERNAL`**）
- **防火墙 2 门控**：`独[律]`（`ParamIndep`），强制挂接 **`OBL_FIREWALL2_NO_ENTAILS`**。

---

## 四、类型推导规则、义务账单传播与双防火墙硬锁

1. **反洗白单调传播规则（Anti-Laundering Obligation Propagation）：**
   $$\frac{\Gamma \vdash e_1 : \tau_1 \to \tau_2 \mid \Omega_1 \qquad \Gamma \vdash e_2 : \tau_1 \mid \Omega_2}{\Gamma \vdash e_1(e_2) : \tau_2 \mid \Omega_1 \cup \Omega_2}$$
   一切由粗粒化、高阶重入、环路耦合、有限窗检验生成的义务集合 $\Omega$ 沿语法树向上并集传播，**严禁在跨层组合中静默丢弃**；只有提供匹配的 Lean 级消解前提（如 `拟确`、`耗 ≤ 补`、`1 - λ > 0`），对应标签才可标记为已消解（discharged）。
2. **Firewall 1 硬锁（`OBL_FIREWALL1_NO_ETERNAL`）：** 任何输入仅来自有限窗 `窗[T]` 监视器 `验[M, T]` 的推断，类型系统永不签发 `∀ t, Guard(t)` 证书。
3. **Firewall 2 硬锁（`S5_ORIENTATION` 物理隔离）：** 任何标注为 `[S1]` 或 `[S2]` 的项若在核心类型或证明项中引用 `生 / 计 / 愿`，编译器直接拒绝，与 `check_daoli_native.py` Check 17 词法锁保持同构。

---

## 五、74 个“胶水字”的升格解剖原则

现行 `daoli-glyph-dag.json` 中 `strict_glue`（`74` 字）此前被当作无内部结构的语法填料。Spec v1 将其彻底拆解为四类（详见 [glue_74_anatomy.json](glue_74_anatomy.json) 与 [GLUE-74-ANATOMY.zh.md](GLUE-74-ANATOMY.zh.md)）：
1. **`Class_I_CognitiveCombinator`（一等认知组合子）**：直接升格为 Cognitive IR 核心算子（如 `所、能、相、自、者、而、与、或、非、不、无、必、可、凡、有、既、未、互、皆、单、全、各、每、常`）。
2. **`Class_II_BindingAndContext`（指涉绑定与语境标记）**：承接 `S0/S4` 变量绑定、领属链与内在视点定位（`之、其、为、于、以、从、由、在、至、如`）。
3. **`Class_III_QuantityOrderTemporal`（数量、序阶与时态体貌）**：锚定 `S3_SCALE` 与 `S4_CONTEXT`（`一、二、三、四、六、两、上、下、高、低、大、小、多、少、先、后、早、晚、已、方、仍、更、终、足`）。
4. **`Class_IV_RhetoricalSurface`（纯文言表层修辞糖）**：在规范 Cognitive IR 中无损脱糖消除（`乃、亦、仅、则、即、唯、当、得、故、然、虽、若、假、且、真、众`）。

---

## 六、`AB` 复合词生成代数与四通道表层对齐

- `C1 + S1`（`所生`、`能生`）→ 投影生成 `S2_STRUCTURE`；
- `C5(相) + S1`（`相生`、`相化`）→ 双向耦合动力学，自动绑定 `OBL_CYCLIC_GAIN_DISSIPATIVITY`；
- `S1 + S1`（`化生`、`止戈`）→ 串行或守卫转换复合；
- `S2 + S2`（`晦锁`、`枯锁`）→ 多维病态结构叠加（盲区 × 锁死、耗竭 × 锁死）。
- 表层投影严格兼容 `PRC1` / `PRC2` 四通道：`① 汉字原语与组合子`、`② 数学逻辑算子`、`③ 绑定变量`、`④ 标尺与语境参量`。

---

## 七、编译器迭代路线图（从词典宏到认知 IR）

1. **当前阶段（`DaoliL2` 宏前端）**：`233` 形式字 + `74` 无类型胶水 + `52` `@[app_unexpander]`。
2. **第一轮迭代（本规格 Spec v1/v1.1 + `PRC2` `zh_grammar.py`）**：把 `Class_I` 胶水正式纳入组合子 AST；为所有 `S2` 概念挂载来源组合子与义务账单；按 Track B 结果对冗余派生字做压缩归并建议。
3. **第二轮迭代（对接 `CGG1` `daoli-cgg` 与 `daoli-wasm`）**：将 6 类 + 5 组合子 + `OBL_*` 直接降维到 `daoli-kernel` `Term` 与 `TaintEffect`，在 `.dcert` 送入 Lean 4 核前完成盲区、耗散与双防火墙静态检查。

---

## 八、压力测试前显式待答问题（Track B 检验靶点）

1. 依赖类型与多参望远镜（`W1`）是否会击穿无点组合子的压缩率？
2. 连续实分析 `ℝ` 极限/散度/指数（`W2`）与量子非对易算子（`W3`）是否要求引入显式代数多态参数？
3. 博弈均衡（`W4`）与随机鞅/停时（`W5`）的“历史轨迹前缀视角”应归入 `S4_CONTEXT` 还是新增组合子？
4. 具体反例见证（`W7`）与多定理合取封装（`W8`）需要怎样的认知语法定位？

---

## 九、实证压力测试与 Spec v1.1 反向迭代增量 *(已由 Track B 实证核验填充)*

对全部 **`74/74`** 个 `strict_glue` 字符（[`glue_74_anatomy.json`](glue_74_anatomy.json)）与全部 **`61/61`** 条 `DaoliNative` 原生定理（[`dissection_61_theorems.json`](dissection_61_theorems.json)）的实证解剖及机器核验（[`verify_cgg_dissection.py`](verify_cgg_dissection.py)，`0` 例 Firewall 2 越界）得出如下实测数据与 **8 项 Spec v1.1 精确升级**：

### 9.1 实测统计基线
- **`74` 胶水字四分：** `Class_I_CognitiveCombinator = 28` (`37.8%`)、`Class_II_BindingAndContext = 10` (`13.5%`)、`Class_III_QuantityOrderTemporal = 29` (`39.2%`)、`Class_IV_RhetoricalSurface = 7` (`9.5%`，7 字在原生签名预览中的出现次数均为 `0`)。
- **`61` 条原生定理三模块分布：**
  - `DaoliNativeKernel.lean`（`41` 条，`0` 公理）：**`16` 全压缩** (`39.0%`) · **`10` 带标尺/语境半压缩** (`24.4%`) · **`15` 结构硬墙** (`36.6%`)；
  - `DaoliNativePeriphery.lean`（`10` 条，Mathlib `3` 公理）：**`0` 全压缩** · **`2` 半压缩** · **`8` 结构硬墙** (`80.0%`)；
  - `DaoliNativeSynthesis.lean`（`10` 条，Mathlib `3` 公理）：**`0` 全压缩** · **`1` 半压缩** · **`9` 结构硬墙** (`90.0%`)。
- **强制义务触发频次：** `OBL_QUOTIENT_BLINDNESS` (`18`) · `OBL_CYCLIC_GAIN_DISSIPATIVITY` (`11`) · `OBL_FIREWALL1_NO_ETERNAL` (`8`) · `OBL_DIAGONAL_INCOMPLETENESS` (`5`) · `OBL_FIREWALL2_NO_ENTAILS` (`4`) · `OBL_SELF_REFIT_LOCK` (`1`)。
- **撞墙频次（`32` 条撞墙定理多标签统计）：** `W1_DEPENDENT_TELESCOPE` (`14`)、`W2_ANALYTIC_CONTINUUM` (`14`)、`W7_WITNESS_CONSTRUCTION` (`13`)、`W8_META_CONJUNCTION_OR_BRIDGE` (`7`)、`W3_OPERATOR_NONCOMMUTATIVE` (`4`)、`W4_GAME_EQUILIBRIUM` (`3`)、`W5_STOCHASTIC_MEASURE` (`3`)、`W6_MULTISTEP_CATALYTIC` (`3`)、`W_OTHER` (`3`：`#25` 竞争时钟赛跑、`#28` `GF` 无限常现+外源补给、`#35` 线性系统层论粘合障碍)。

### 9.2 Spec v1.1 反向迭代增量（`U1..U8`）
1. **`U1`（`C5 × S4` 时钟竞赛与时态复现）：** 增设竞争时钟门 `几[τ_obs + τ_sw < min(τ_fail)]`、`GF` 复现算子 `屡[P]`、穿障事件 `穿障[V, U]` 与 `策[G]` 的因果非超前限定。
2. **`U2`（`C2 × S4` 步距催化与快照新鲜度）：** 将 `步步[k]` 参数化以承载 `借复块[D, σ, B]` 与 `2*k` 偶步采样，并在 `S4_CONTEXT` 区分 `序读` 与 `陈读`。
3. **`U3`（`S3_SCALE` 代数多态格）：** 将 `S3_SCALE` 分层参数化：`OrderedScale` → `AbelianGroup / Module ℝ`（承接 `#35` 线性粘合 `全合`/`抵证`）→ `BaseNormSpace`（承接 `#42` `渠[Φ]: S3₁ → S3₂`）。
4. **`U4`（`S0/S1/C1` 张量与非对易量子算子）：** 增设张量载体 `合态[A, B]`、部分迹 `迹左/迹右`、对易子 `易[A, B]` 与先验恢复映射 `挽[q, K]`（推广 `逆[R]`）。
5. **`U5`（`S3 × C2` 测度核、散度与连续极限）：** 增设 `FinDist`/`MarkovKernel`、`阶率[K, T]`、`熵`、`倾[π, ℓ, θ]` 及 `趋[f, x₀, 目标]`（`Filter.Tendsto`）。
6. **`U6`（`C4 × C5` 多主体博弈均衡）：** 增设 `众策[Fin n]`、单方偏离替换 `单偏[σ, i, σᵢ']` 与自生成集 `自复[G]`。
7. **`U7`（具体见证分层）：** 引入一级 `见证[T]`（Concrete Witness）元类别，把 `#21, #27, #29, #32, #34, #43, #45, #51, #53, #61` 等 `Fin n`/构造性反例与普遍规律显式分开。
8. **`U8`（`C5` 元封装与 `daoli-elab` 望远镜糖）：** 增设 `合包[T₁, ...]`（带 `半支`）、双射拉回 `互逆拉回[f, g]`，并在 `daoli-elab` 表层提供依赖望远镜语法糖 `显束[...]`。
*(逐条证据与详细墙分析见 [`THEOREMS-61-DISSECTION-REPORT.zh.md`](THEOREMS-61-DISSECTION-REPORT.zh.md)。)*
