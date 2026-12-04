# 61 条 `DaoliNative` 原生定理实证解剖报告（Track B）：压缩收益、撞墙图谱与 Spec v1.1 反向迭代

> **数据来源与机器核验：** 本报告全部定量结论均直接源自对 [`DaoliNativeKernel.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/DaoliNativeKernel.lean)（`41` 条，`0` 公理）、[`DaoliNativePeriphery.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/DaoliNativePeriphery.lean)（`10` 条，标准三公理）与 [`DaoliNativeSynthesis.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-l2/DaoliNativeSynthesis.lean)（`10` 条，标准三公理）共计 **`61`** 条原生定理的逐条解剖，完整结构化数据存放在 [`dissection_61_theorems.json`](dissection_61_theorems.json)，并经 [`verify_cgg_dissection.py`](verify_cgg_dissection.py) 与 live `.lean` 源码、[`daoli-glyph-dag.json`](../../theories/becoming/results/data/daoli-glyph-dag.json) `100%` 双向验真通过（`firewall2_violations == []`）。

---

## 一、全局实证总览（`61/61` 定理）

### 1.1 按模块拆分的压缩表现

| 模块文件 | 公理基线 | 总定理数 | `FULLY_COMPRESSED`<br>（纯动力学+组合子全压缩） | `PARTIALLY_COMPRESSED`<br>（需 `S3_SCALE`/`S4_CONTEXT`） | `STRUCTURALLY_RESIDUAL_WALL`<br>（撞上结构性硬墙） |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **`DaoliNativeKernel.lean`** | `0` (`Init`-only) | **`41`** | **`16`** (`39.0%`) | **`10`** (`24.4%`) | **`15`** (`36.6%`) |
| **`DaoliNativePeriphery.lean`** | 标准 `3` (Mathlib) | **`10`** | **`0`** (`0.0%`) | **`2`** (`20.0%`) | **`8`** (`80.0%`) |
| **`DaoliNativeSynthesis.lean`** | 标准 `3` (Mathlib) | **`10`** | **`0`** (`0.0%`) | **`1`** (`10.0%`) | **`9`** (`90.0%`) |
| **全脊梁合计** | — | **`61`** | **`16`** (`26.2%`) | **`13`** (`21.3%`) | **`32`** (`52.5%`) |

> **核心实证发现 1（“核心可全压，外核逼出多态，综合逼出新类”）：**
> - 在 `0`-公理关系核（`DaoliNativeKernel`）中，**`63.4%`（`26/41`）** 的定理可直接或带标尺/语境参量后被 Spec v1 干净吸收；
> - 而在 `Periphery`（`80%` 撞墙）与 `Synthesis`（`90%` 撞墙）中，**实分析极限、非对易量子渠道、博弈无限视界均衡、测度论超鞅与停时** 几乎全部越出了纯关系组合子的射程——这恰恰证明了“先做 Spec v1、再用 61 条定理实测撞墙来倒逼 Spec v1.1”路线的不可替代价值。

### 1.2 认知类、组合子与强制义务触发频次（`61` 条总计）

- **认知类（Sorts）出现频次**：`S0_CARRIER` (`60`) · `S2_STRUCTURE` (`58`) · `S1_DYNAMICS` (`54`) · `S3_SCALE` (`41`, 占比 **`67.2%`**！印证标尺在全图中的高渗透率) · `S4_CONTEXT` (`32`) · `S5_ORIENTATION` (`0` — Firewall 2 `100%` 隔离干净，4 条防火墙 2 定理只使用抽象谓词参数并用 `OBL_FIREWALL2_NO_ENTAILS` 标记)。
- **组合子代数（Combinators）出现频次**：`C5_COMPOSE_MODAL` (`61`) · `C2_CONDENSE` (`38`) · `C3_QUOTIENT` (`19`) · `C4_REIFY` (`16`) · `C1_PROJ` (`7`)。
- **强制义务账单（Obligations）触发频次**：
  - `OBL_QUOTIENT_BLINDNESS` (**`18`** 条)
  - `OBL_CYCLIC_GAIN_DISSIPATIVITY` (**`11`** 条)
  - `OBL_FIREWALL1_NO_ETERNAL` (**`8`** 条)
  - `OBL_DIAGONAL_INCOMPLETENESS` (**`5`** 条)
  - `OBL_FIREWALL2_NO_ENTAILS` (**`4`** 条)
  - `OBL_SELF_REFIT_LOCK` (**`1`** 条：`#25 察转早于三限`)

---

## 二、压缩红利：哪些地方被压得更透彻？（`16` 全压缩 + `13` 标尺/语境协同压缩）

1. **Modal 闭包、最大不动点与全迹守卫合一（`#1–#5`）：** `闭之及`、`闭即所闭`、`核即自守`、`核为至大守`、`核即全步守` 在 `S1_DYNAMICS + C2_CONDENSE(闭, 核, 及, 所闭, 守步) + C5(必)` 下实现零冗余全压缩。大量孤立的“区域/守卫/不变性”名词全被还原为动力学 $R$ 上的 `闭[R]` 与 `核[守步[R, G]]`。
2. **盲区、精确汇总与扩大序的统一（`#6–#11`）：** `闭不推`、`同盲不可两全`、`同盲三判`、`闭证即标闭`、`拟确即分同`、`宽界必分盲` 全部在 `C3_QUOTIENT(界/同/分/细/宽) + OBL_QUOTIENT_BLINDNESS` 下收拢，“Soundness/Completeness/Decoder” 等多领域术语坍缩为同摘要纤维不可分性。
3. **自指对角、Löb 框架与空前提坍塌（`#14–#15`, `#36`, `#39`）：** `移遗不言`、`自指无全言`、`及尽即自证`、`无实皆可推` 直接压入 `C4_REIFY(指, 移)` + `C2_CONDENSE(及, 尽)`。
4. **防火墙 2 与可撤销开放未来（`#22`, `#26`）：** `独不推义`（`独[律]` + `OBL_FIREWALL2_NO_ENTAILS`）与 `撤接保返`（`C4_REIFY` 态射提升 + `C5(返)` `AG EF`）无需多余领域名词即可无损表达。
5. **标尺与语境参数化的干净耦合（`#10, #12, #13, #16–#20, #30, #31, #42, #50, #52` 共 `13` 条）：** 在 `S3_SCALE`（`储/补/耗`、全序、基距 `距[B]`、二次增益 $\gamma_1\gamma_2 \le 1$）与 `S4_CONTEXT`（`窗[T]`、`界同[L]`）显式挂载后，耗散存续、有限鸽巢、甜点中界三明治、基距 DPI、小增益守核与信念核均可实现极简压缩。

> **对 `daoli-glyph-dag` 词表的压缩建议：** `30` 个核心极核中已有稳定地位的 `闭/核/同/界/盲/宽/遗/返/独` 外，大量派生字中关于“静态区域/证书/不变集”的词条实质上是 **`C2_CONDENSE(闭/核) + S1`** 或 **`C3_QUOTIENT(界/同) + S1`** 的组合表达，可在后续词典编译迭代中用组合子 AST 替代扁平衍生条目（详见 `glue_74_anatomy.json` 的 `28` 个 `Class_I` 组合子升格表）。

---

## 三、完整撞墙图谱（`32` 条撞墙定理，按墙类型多标签实测统计）

| 墙 ID | 中文名称 | 命中总次数 | Kernel (`41`) | Periphery (`10`) | Synthesis (`10`) | 典型撞墙定理实例与本质机理 |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| **`W1_DEPENDENT_TELESCOPE`** | 依赖类型与多量词望远镜墙 | **`14`** | `6` | `2` | `6` | `#21` (`conePlantPremise`), `#25` (`CompetingClocks`), `#33` (`借复守核`), `#37` (`裕足开界无封`), `#42` (`[AddCommGroup Vᵢ][Module ℝ Vᵢ]`), `#50` (`RelDissipative`), `#54–#60`（9+ 嵌套依赖前提与向量/代数型束） |
| **`W2_ANALYTIC_CONTINUUM`** | 实分析连续极限与拓扑墙 | **`14`** | `0` | `6` | `8` | `#46–#49` (`Real.log`, `exp`, `Tendsto`, `nhdsWithin 1 (Iio 1)`), `#50–#51` (`ℝ` 二次供需率与阿基米德逃逸), `#54–#61` (无限折现和 `InfiniteReturn`, `dvObjective`, `Real.exp`, `IsMuLCocoercive`) |
| **`W7_WITNESS_CONSTRUCTION`** | 具体有限反例与分离见证构造墙 | **`13`** | `7` | `3` | `3` | `#21` (`conePlant`), `#27` (`irreversibleBranchProcess`), `#29` (`ConcurrentSerialWitness`), `#32` (`facadePolicy`), `#34` (`catBuf B`), `#43` (`thirdMixture`), `#45` (`pauliX/Z`), `#51` (`gainComp`), `#53` (`probeGame`), `#61` (`quad1DGrad`) |
| **`W8_META_CONJUNCTION_OR_BRIDGE`** | 多定理元封装、双射拉回与校准墙 | **`7`** | `5` | `0` | `2` | `#23` (`四盲合一`), `#24` (`验独并锁`), `#38` (`码易律不异` 双射拉回), `#40` (`通而不封`), `#41` (`四盾判真伪`), `#56`/`#61`（多支合取/经典存在性转几何发散） |
| **`W3_OPERATOR_NONCOMMUTATIVE`** | 量子/算子非对易与渠道墙 | **`4`** | `0` | `4` | `0` | `#43` (`KrausChannel` + `partialTraceLeft/RightDensity`), `#44` (`Matrix n n ℂ` `A*B=B*A`), `#45` (`pauliX/pauliZ`), `#46` (Bayesian/Petz 恢复 `挽[q, K]`) |
| **`W4_GAME_EQUILIBRIUM`** | 多主体博弈均衡与折扣阈值墙 | **`3`** | `0` | `0` | `3` | `#54` (`自复即共衡` `IsPublicPerfectEq`), `#55` (`单偏止多偏`), `#56` (`折足自协` `gc2DeltaCrit ≤ δ`) |
| **`W5_STOCHASTIC_MEASURE`** | 随机过程、鞅与停时测度墙 | **`3`** | `0` | `0` | `3` | `#57` (`正鞅随限误` `IsNonnegSupermartingale` + `阶率`), `#58` (`止时不低于熵率` Wald–Chernoff), `#59` (`势障限穿率` 指数穿障上界) |
| **`W6_MULTISTEP_CATALYTIC`** | 多步催化块与历元借贷墙 | **`3`** | `2` | `1` | `0` | `#33` (`借复守核` `Epoch (σ t)` + 借贷缓冲 `R+B`), `#34` (`二步逾一步` 步距 2 分离步距 1), `#51` (`逾耦环必逸` `2*k` 偶步采样) |
| **`W_OTHER`** | **Spec v1 预料之外的新发现墙** | **`3`** | `3` | `0` | `0` | **`#25` 竞争时钟赛跑墙**（缺 `早于` 时钟竞赛与因果非超前限定）<br>**`#28` 时态 `GF` 复现与外源切面墙**（缺 `屡` $\forall N, \exists t \ge N$ 与 `外补[L,ds]`）<br>**`#35` 线性层论粘合/矛盾障碍墙**（缺 `Amounts`/`LinearSystem` 局部到全局粘合算子 `全合`/`抵证`） |

---

## 四、反向迭代：Spec v1.1 精确升级清单（由 Track B 实证倒逼产生）

Track B 证明 Spec v1（6 类 + 5 组合子 + 6 义务）在关系层很强，但要真正作为全仓 `61` 条定理的编译器前端（Cognitive IR），必须在 **Spec v1.1** 中落地以下 **8 项可追踪升级**（与 `CGG1` / `PRC1` / `PRC2` / `daoli-wasm` 无冲突对接）：

| 编号 | 倒逼来源定理 | Spec v1 缺口 | Spec v1.1 精确扩展方案 | 归属位置 |
| :---: | :--- | :--- | :--- | :--- |
| **U1** | `#25`, `#28`, `#36`, `#57–#59` | 只有 `必`/`返`/`验`，缺时钟竞赛、无限常现 `GF`、非先知性与停时 | 在 `C5_COMPOSE_MODAL` 与 `S4_CONTEXT` 增加：**时钟比较门** `几[τ_obs + τ_sw < min(τ_fail)]`、**`GF` 复现算子** `屡[P]`（$\forall N, \exists t \ge N$）、**停时穿障算子** `穿障[V, U]` 与 `因果非超前` 限定符 | `C5` × `S4` |
| **U2** | `#29`, `#32`, `#33–#34`, `#51` | 无“多步催化/历元步距/并发读旧快照”语义 | 在 `C2_CONDENSE` 增加 **步距算子** `步步[k]`（支持催化块 `借复块[D, σ, B]` 与 `2*k` 周期采样），在 `S4_CONTEXT` 增加 **读态新鲜度** `序读` vs `陈读` | `C2` × `S4` |
| **U3** | `#35`, `#17`, `#28`, `#42` | `S3_SCALE` 只够自然数储耗，缺群/模/线性系统与圆锥基距多态 | 将 `S3_SCALE` 参数化为代数层级格：`OrderedScale`（可加序）→ `AbelianGroup/Module ℝ`（线性粘合 `全合`/`抵证`）→ `BaseNormSpace`（正渠收缩 `渠[Φ]: S3₁ → S3₂`） | `S3_SCALE` |
| **U4** | `#43–#46` | 纯集合关系无法表达张量积、非对易性与伴随恢复 | 在 `S0`/`S1`/`C1` 增加 **张量载体** `合态[A, B]`、**部分迹投影** `迹左/迹右`（推广 `C1`）、**对易子** `易[A, B]` 与 **先验伴随恢复** `挽[q, K]`（推广 `逆[R]`） | `S0/S1/C1` |
| **U5** | `#46–#49`, `#58–#61` | 缺概率核、散度几何、指数倾斜与拓扑极限 | 在 `S3_SCALE` 增加 `FinDist`/`MarkovKernel`、`阶率[K, T]`、`熵[p, q]`、`倾[π, ℓ, θ]`、与 `C2` 对接的 **连续极限组合子** `趋[f, x₀, 目标]`（`Filter.Tendsto`） | `S3` × `C2` |
| **U6** | `#52–#56` | 缺乏多主体均衡与单步偏离视角 | 在 `C4_REIFY` 与 `C5` 增加 **玩家索引乘积** `众策[Fin n]`、**单方偏离替换** `单偏[σ, i, σᵢ']`、**承诺续集映射** `自复[G]` | `C4` × `C5` |
| **U7** | `#21, #27, #29, #32, #34, #43, #45, #51, #53, #61` | 把“具体有限反例构造”强行当规律压缩 | 新增一级构造分类标记 **`见证[T]`（Concrete Witness / Countermodel）**（对应 `PRC1` Target B `Fin n` 见证），与普遍规律（`律`）在 Cognitive IR 中显式分层 | `S0` / 元类 |
| **U8** | `#23, #24, #38, #40, #41` | 多定理合取封装与任意双射拉回导致重复展开 | 在 `C5_COMPOSE_MODAL` 增加 **元打包组合子** `合包[T₁, ...]`（配分支投影 `半支`）与 **双射拉回** `互逆拉回[f, g]`，同时在 `daoli-elab` 层提供 **依赖望远镜语法糖 `显束[...]`**（应对 `W1`） | `C5` / `daoli-elab` |
