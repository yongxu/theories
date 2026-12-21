# 文 4.0 总计划 · 第一篇：形式算子代数与全息信息流数学底座

> **文档定位：** 文 4.0（`Wen 4.0`）总架构计划第一轨道（形式底座与数学内核），承接 `v1.0` 形式化主干（`main` 基线 `fa8c2bd44c`、`docs/ONTOLOGY-100.zh.md`、`wen/crates/daoli-seed/src/canon.rs` `04c-first-principles`）与康熙 214 部首只读认知同构镜（`RADICAL-OPERATOR-SYSTEM.zh.md`），为第二篇（古汉语全息叙事与写史介质）、第三篇（超越 Lean 的证明机与图灵完备自举架构）及第四篇（实时信息流捕获与活体工作台）提供**零自欺、可机器核验的统一数学规范**。
>
> **认识论地位标签约定（严格遵守 `AGENTS.md` 原则 1–4 与 `二不推 ⊭`）：**
> - `[模内已证]`：已在 `v1.0` `formal/Dao/` 或 `wen/proofs/` 中经 Lean 4 机器核验（注明精确模块、声明名与公理预算）。
> - `[待 Lean 补证]`：本篇给出完整数学定义与证明构造，规划于 Phase-1 落地 Lean 4 核验。
> - `[论证]` / `[条件]`：结构论证或依赖明示前提（如模型表示、燃料上界、外部语义契约）的结论。
> - `[永久硬界]`：数学/计算上不可突破的客观定理边界（`验 ⊭`、`独 ⊭`、Lawvere/Gödel `P4`、停机/Rice 不可判定性、超越数连续测度边界），永不伪装成“待优化工程问题”。
> - `【立】`：公开价值立场（归位 `THEWAY.md`，绝不偷渡为 `理 [S1]` 定理）。

---

## 0. 深层理解：Ren 真正要的不是“中文版 Lean”，而是一套统一因果信息流机器

> “文自身，会变成比 lean 更好的证明机，同时还可以叙事，写史，写自己，图灵完备，同时，每一个字都是算子 - 每一个算子，都对应着一个可以形式化的数学函数，并且整个信息在经过算子时的全部变化，我都要实时捕捉。”

在既有计算与数学体系里，**五件本质同源的事被硬生生割裂在五个互不贯通的世界里**：

1. **形式证明（Lean / Coq）**：强于严格演绎，但强迫所有表达服从静态依赖类型与停机约束；不原生携带观测窗、纤维裂口、因果干预、证据退场与四壁隔离，写史与叙事沦为注释，证明过程的信息演化被战术元变量黑箱遮蔽。
2. **通用计算（Rust / Python / WASM）**：图灵完备、能跑能写自己，却把停机、不确定性与副作用直接混进值域，天生无法直接充当逻辑证明内核。
3. **写史与实证（史书 / 数据库 / 实验日志）**：记录随时间推移与多源视角交叠的有限经验前缀，却常在旧证更新时误触逻辑矛盾，或在“史实（验）—传闻（闻）—史评（愿）”之间暗度陈仓。
4. **叙事与文学（小说 / 戏剧 / 对话）**：承载多主体局部视角、戏剧反讽（认知盲区）、反事实推演与命运耗散，却长期被视作不可形式化的“软文本”。
5. **实时观测与调试（Tracer / Profiler）**：往往只是事后拼贴的日志字符串（例如 `v1.0` `wen/crates/daoli-seed/src/trace.rs` 尚停留在静态查表 `atom_delta(glyph) -> (&str, &str)`），而非算子本身的数学语义。

**文 4.0 的真正突破，绝不是把这五者糊成一锅失去逻辑一致性的大杂烩，而是证明：只要守住四壁格位（`理·验·愿·闻`）、执行效应隔离（`用/运`）与严格分层引用（`述`），这五者全都是同一套“带实时差分追踪的算子代数”的不同投影。** `[论证]`

### 反污染架构原则：纯粹本体核（`L0`）与实时执行态（`L2`）严格分界

延续 `docs/ONTOLOGY-100.zh.md` 的零污染纪律，文 4.0 坚持两层同态对应，绝不把编译器状态、词法游标或 AST 管道倒灌进宇宙/数学本体核：

- **纯粹本体核（`L0` · `formal/Dao/Core/`，`0` 公理 `Init`-only）** `[模内已证]` + `[待 Lean 补证]`：
  $$\mathcal{O} \;=\; \mathbf{Gr}_{\text{格}}\!\Big(\Big(\int_{\text{境}} \text{衡}\Big) \bowtie_{\mathrm{lax}} \text{迭}\Big)$$
  并在 `05` 版补齐两根真正不可约的数学骨头——**余积 `分`**（`Sum`）与**一等覆盖粘合 `覆`**（余极限/Čech 粘合），再在 Rank-1 `L0⁺`（`formal/Dao/Analysis/`）补齐**随机混合 `混`**与**独立张量 `并`**。此层只谈状态域、态射、观测纤维、不变量、覆盖粘合、耗散与四壁，**零字符、零词法游标、零语法树**。
- **操作语义与全息实时追踪态（`L2` · `wen/proofs/Wen4TraceSoundness.lean` + `daoli-seed`）** `[待 Lean 补证]`：
  将 `L0/L0⁺` 忠实提升为一个**小步带追踪状态-写入器机器（Traced State-Writer Kleisli Machine）** $(\mathcal{I}, \mathcal{T}_g, \Delta_g)$。每一字 $g$ 都在活体信息态 $\mathcal{I}$ 上执行一个**精确可形式化的数学函数**，同时吐出零丢失的结构差分 $\Delta_g$。

---

## 1. “每一字都是可形式化的数学函数”：活体信息态 $\mathcal{I}$ 与实时差分代数 $\Delta_g$

### 1.1 活体信息态 $\mathcal{I}$ 的 13 维数学定义 `[待 Lean 补证]`

文 4.0 的运行态不是孤立的符号栈，而是一个 **13 元依赖状态记录（Live Information State）**：

$$\mathcal{I} \;=\; \big(\mathcal{D},\; \mathcal{M},\; \mathcal{W},\; \mathcal{F},\; \mathcal{B},\; \mathcal{A},\; \mathcal{P},\; \mathcal{Q},\; \mathcal{L},\; \mathcal{G},\; \mathcal{R},\; \mathcal{H},\; \mathcal{V}\big)$$

每一维均对应一条明确可核验的数学对象（且可直接 1:1 映射为 Lean 4 `structure LiveInfoState` 与 Rust `daoli-seed` 持久化 DAG 节点）：

| 维序 | 符号 | 算子名 | 精确数学对象 | 追踪的核心变化 |
|---:|:---:|:---:|---|---|
| 1 | $\mathcal{D}$ | **域 / 群** | 有限或抽象状态载体族 $\{D_i\}$、对称群作用 $\{(G_k, \cdot_k)\}$ 与环境定义表 `def_env`（`谓`） | 新载体建立、群轨道划分、命名绑定 |
| 2 | $\mathcal{M}$ | **映 / 动 / 施** | 已注册态射 $f : D_i \to D_j$（`映`）、被动演化 $T : X \to X$（`动`）、断入边外科覆写 $\mathrm{do}(X_k \leftarrow v)$（`施`）与组合有向无环图 | 态射前推/复合、被动规律与外科干预边严格分轨 |
| 3 | $\mathcal{W}$ | **境** | 观测窗偏序族 $\{\pi_\alpha : X \to O_\alpha\}$、粗粒化链 $\pi_2 \circ \pi_1$ 与当前活跃焦点窗栈 | 切入更细/更粗视角、移境切换、窗栈进出 |
| 4 | $\mathcal{F}$ | **蕴** | 当前活跃窗 $\pi$ 诱导的纤维划分 $\{\pi^{-1}(o)\}_{o \in O}$ 及其相对于目标谓词/演化的闭合见证（`闭蕴`/`裂蕴`、`贯`/`阻`/`戾`） | 纤维合并（降维）、纤维切细（增辨）、裂口见证生成 |
| 5 | $\mathcal{B}$ | **分 / 或** | 构造性余积分支树（`Sum` 分支上下文 `inl`/`inr`、当前活跃分支路径及合流消除义务 `[f, g]`） | 排他分案展开、分支内局部推导、双支完备合流 |
| 6 | $\mathcal{A}$ | **覆** | 多视角覆盖图册 `CoverSite`（`HorizonAtlas` 推广）、局部截面族 $\{\sigma_i\}$、交叠迁移 $t_{ij}$ 与闭环和乐障碍追踪 | 局部贴片挂载、交叠一致性校验、`环贯/环阻/环戾` 判定 |
| 7 | $\mathcal{P}$ | **混 / 并** | `L0⁺` 活跃分布族 $\mu \in \Delta_{\mathbb{Q}}(X)$、Markov 核 `FinKernel`、独立张量积标记（`并` $\mu_1 \otimes \mu_2$）vs 相关联合态（`合` $\mu_{12}$）与 $\varepsilon$-商失真预算 | 随机前推、拷贝非自然性检测、独立性交叉乘积检验、TV 失真累计 |
| 8 | $\mathcal{Q}$ | **量** | 有序标尺值（`OrderedScale`）、单调收缩/不可逆耗散账本（TV / 线性超鞅储备 / 步耗）与 DPI 守恒检查 | 信息不可逆耗散记账、储备增减、反单调违例拦截 |
| 9 | $\mathcal{L}$ | **临** | 可逆反事实沙箱栈（`LinSection` 快照检查点、分叉卫生标志与预算上限） | 低代价预演分叉、受控回滚零泄漏（`linRollbackPreservesViabilityAndForkHygiene`） |
| 10 | $\mathcal{G}$ | **格** | **四壁 + 效应污染格（Powerset Join-Semilattice）** $\tau \in \mathcal{P}(\{\mathrm{S2},\mathrm{S3},\mathrm{U},\mathrm{Eff}\})$，按绑定与当前路径逐项精确记账 | 任何触及 `验/愿/闻/运` 的操作立即单调升污，`理 [S1]` 独占纯底元 $\emptyset$ |
| 11 | $\mathcal{R}$ | **述** | 当前层级 $n \in \mathbb{N}$ 与下层对象引用表（严格要求被引用项层级 $v < n$，`QuoteSeam.wellStratified`） | 跨层引用入表、同层/上行自指实时拦截 |
| 12 | $\mathcal{H}$ | **退** | 只增不删的历史退场账本 `List (Time × FactId × RetiredBy)` | 时序状态更新时旧见证体面退场，保留溯源而不触发伪 `⊥` |
| 13 | $\mathcal{V}$ | **证** | 构造性证明目标栈、三值裁决状态（`定`/`缺`/`谬`）、开放子码（`OpenSubcode`）、双核证书与显式反例见证库 | 证明义务消解、反例自动附着、缺失前提精准定位 |

#### 关键精化：为何维度 10（`格`）采用幂集并半格而非线性全序 `[论证]`

若把 `理·验·愿·闻·运` 压成一条线性全序链，就会在混合语境下丢失“究竟触碰了哪堵墙”的分辨力（例如同时包含历史记录 `验` 与史官评价 `愿` 的句子，线性序无法区分它是否也掺入了传闻 `闻` 或未证停机程序 `运`）。采用 **4 位幂集并半格**：

$$\mathcal{T}_{\text{wall}} \;=\; \mathcal{P}\!\big(\{\mathrm{S2}_{\text{验}},\; \mathrm{S3}_{\text{愿}},\; \mathrm{U}_{\text{闻}},\; \mathrm{Eff}_{\text{运}}\}\big), \qquad \tau_1 \sqcup \tau_2 \;=\; \tau_1 \cup \tau_2$$

- **唯一纯净证明底元**：$\emptyset \equiv \text{理}[S1]$（零经验依赖、零规范立向、零未核传闻、零未证停机计算）。
- **四壁 + 执行严格正交**：`验` $=\{\mathrm{S2}\}$、`愿` $=\{\mathrm{S3}\}$、`闻` $=\{\mathrm{U}\}$、`运` $=\{\mathrm{Eff}\}$ 互不包含，并运算保全部来源信息。
- **向下兼容 `v1.0` `Stratum`**：存在典范单调投影 $\mathrm{toStratum} : \mathcal{T}_{\text{wall}} \to \{\mathrm{s1}, \mathrm{s2}, \mathrm{s3}, \mathrm{uStratum}\}$（只要含 $\mathrm{U}$ 或 $\mathrm{Eff}$ 面向 `S1` 封签即降格拦截；不含 $\mathrm{U}/\mathrm{Eff}$ 时依 $\mathrm{S3} > \mathrm{S2} > \mathrm{S1}$ 映射回 `Dao.Core.SituationOperator.Stratum`）。

---

### 1.2 单字转移函数 $\mathcal{T}_g$、实时差分代数 $\Delta_g$ 与整篇复合律 `[待 Lean 补证]`

每一个文 4.0 字（算子）$g \in \Sigma_{05}$ 的数学定义，不再是静态词典释义，而是一个**全定义的纯数学函数**：

$$\mathcal{T}_g \;:\; \mathcal{I} \;\longrightarrow\; \mathcal{I}' \times \Delta_g$$

其中实时差分记录 $\Delta_g$ 属于自由组合幺半群（单步记录的有序张量/列表）$(\mathbf{\Delta}, \cdot, \varepsilon_\Delta)$，单步结构为：

$$\Delta_g \;=\; \Big(\underbrace{\Delta_{\text{域/映}}}_{\text{载体/态射增删}},\; \underbrace{\Delta_{\text{境/蕴}}}_{\text{窗口与纤维变动}},\; \underbrace{\Delta_{\text{分}}}_{\text{余积分枝/合流}},\; \underbrace{\Delta_{\text{覆}}}_{\text{贴片/和乐检验}},\; \underbrace{\Delta_{\text{混/并}}}_{\text{分布/张量/TV变动}},\; \underbrace{\Delta_{\text{量}}}_{\text{耗散/储备Δ}},\; \underbrace{\Delta_{\text{临/退}}}_{\text{沙箱/历史退场}},\; \underbrace{\Delta_{\text{格/述}}}_{\text{四壁污染与层级}},\; \underbrace{\Delta_{\text{证}}}_{\text{目标/裁决/见证}},\; \mathrm{sig}_I\Big)$$

其中**全息信息变化主签名** $\mathrm{sig}_I$ 将 `v1.0` 的 5 符号扩充为精确的 7 态代数分类：

| 签名 | 数学含义 | 典型触发算子 | 信息量 / 纤维效应 |
|:---:|---|---|---|
| `≡` | 等纤 / 可逆同构 / 纯结构重排 | `域、群、同、非、述、者、谓` | 零信息擦除，纤维基数守恒 |
| `▼` | 并纤 / 粗粒化 / 降维耗散 | `映`（非单射）、`动`、`极`、`量`、`混`、`退`、`凡/有` | 纤维合并或不可逆压束（$\Delta I \le 0$，守 DPI） |
| `▲` | 切纤 / 精化增辨 / 外科覆写 / 立向 | `境`（精化）、`合`、`施`、`并`、`愿`、`验` | 细分纤维或引入正交新轴（分辨力增） |
| `⊕` | 余积分枝 / 排他分案展开 | `分` | 路径显式分叉为 `inl`/`inr` 支义务 |
| `⋈` | 覆盖粘合 / 全局截面核验 | `覆` | 多片交叠一致性与闭环和乐判定 |
| `⚡` | 破律 / 裂蕴 / 逾壁 / 环戾 | 任何触发 `谬` 或墙违例之步 | 立即产出显式反例见证（`FiberSplit` / `TwistHolonomy` / `WallViolation`） |
| `◇` | 敞开未映 / 待补前提 / 越界诚实 | `如`、越 `F5` 超越边界、未证停机 `运` | 记入 `OpenSubcode`（`缺`），绝不静默伪造 `定` |

#### 整篇即算子复合定理（Traced Kleisli Composition Law）`[待 Lean 补证]`

对任意长度为 $n$ 的文 4.0 篇章 $W = g_1 g_2 \cdots g_n$，其整篇语义严格等于单字算子的带追踪复合：

$$\mathcal{T}_{g_1 g_2 \cdots g_n} \;=\; \mathcal{T}_{g_n} \circ_{\Delta} \cdots \circ_{\Delta} \mathcal{T}_{g_2} \circ_{\Delta} \mathcal{T}_{g_1}$$

展开即：对任意初态 $\mathcal{I}_0$，记 $(\mathcal{I}_k, \Delta_{g_k}) = \mathcal{T}_{g_k}(\mathcal{I}_{k-1})$（$k = 1,\dots,n$），则

$$\mathcal{T}_W(\mathcal{I}_0) \;=\; \big(\mathcal{I}_n,\; \Delta_{g_1} \cdot \Delta_{g_2} \cdot \cdots \cdot \Delta_{g_n}\big)$$

该复合律立刻给出四条**实时信息捕捉的数学保证**（为第四篇持久化 Hash-Consed DAG 引擎提供精确规格）：
1. **严格结合律与单位律**：$\mathcal{T}_{(W_1 W_2) W_3} = \mathcal{T}_{W_1 (W_2 W_3)}$，$\mathcal{T}_{\varepsilon}(\mathcal{I}) = (\mathcal{I}, \varepsilon_\Delta)$——**一个字、一句、一章、一部史书、一套自举编译器，是同一种数学对象**。
2. **前向单步可重放性（Zero-Loss Reconstruction）**：存在确定性应用函数 $\mathrm{applyDelta} : \mathcal{I} \times \Delta \to \mathcal{I}$，使得对每一步 $k$ 皆有 $\mathrm{applyDelta}(\mathcal{I}_{k-1}, \Delta_{g_k}) = \mathcal{I}_k$。因此第四篇工作台只需保存初态与结构共享的差分流，即可在任意第 $k$ 字瞬间重构整幅 13 维信息态。
3. **非回滚污染单调性（Wall Taint Monotonicity）**：除显式 `临` 回滚恢复检查点与经 `理` 证明停机的 `运 → 用` 升格外，每一步均满足 $\mathcal{G}(\mathcal{I}_{k-1}) \subseteq \mathcal{G}(\mathcal{I}_k)$，彻底封死“长文深处暗渡陈仓洗白 `验/愿/闻/运` 伪造 `理` 证明”的可能。
4. **首谬精准定址（Exact First-Obstruction Localization）**：若整篇终态落入 `谬` 或违墙，存在唯一最小下标 $k^* = \min\{k \mid \Delta_{g_k}.\mathrm{sig}_I = \lightning\}$，精确指向整条因果链上**第一个不讲理的字**。

---

### 1.3 `05` 终极算子全表：逐字数学函数规格

下表给出 `05` 终极词典全部核心单字算子的精确输入/输出数学变换、纤维效应、信息签名、四壁效应及 Lean 锚点（共 26 核心字 + 4 壁 + 2 复合状态词，零同名碰撞）：

| 字 | 层级 | 数学类型 / 在 $\mathcal{I}$ 上的函数变换 $\mathcal{T}_g$ | 纤维效应 $\Delta\text{蕴}$ | $\mathrm{sig}_I$ | 格位效应 $\Delta\text{格}$ | Lean 锚点 / 地位 |
|:---:|:---:|---|---|:---:|:---:|---|
| **域** | `L0` | $\mathcal{D} \mapsto \mathcal{D} \cup \{D_{\text{new}}\}$；声明基础状态载体（集合/有限类型） | 建平凡全纤维基座 | `≡` | 保 $\emptyset$ | `Dao.Core.Unfolding` `[模内已证]` |
| **群** | `L0` | $\mathcal{D} \mapsto \mathcal{D} \cup \{(G, \cdot, \text{act})\}$；声明对称群及轨道商分解 | 按群轨道切分等价纤维 | `≡` | 保 $\emptyset$ | `Dao.Core.GroupFactorization` (`onGroupKernelFactorization`) `[模内已证]` |
| **映** | `L0` | $\mathcal{M} \mapsto \mathcal{M} \cup \{f : D_1 \to D_2\}$；前推状态/态射复合 $g \circ f$ | 非单射时并纤（核等价类）；单射时等纤 | `▼`/`≡` | 保 $\tau$ | `Dao.Core.Observation`、`GroupFactorization.equivHomFactorizesGuiQiShu` `[模内已证]` |
| **境** | `L0` | $\mathcal{W} \mapsto \text{push}(\pi : X \to O, \mathcal{W})$；切换/精化或粗化观测窗 | 重算 $\pi^{-1}(o)$ 划分并检测 `FiberSplit` | `▲`/`▼` | 保 $\tau$ | `Dao.Core.Observation.Closed` / `FiberSplit`、`SituationOperator.SitOp` `[模内已证]` |
| **合** | `L0` | 构造笛卡尔积/合取/一般相关联合态 $(A \times B, P \wedge Q, \mu_{AB})$ | 交切纤维：$(\pi_1,\pi_2)^{-1}(o_1,o_2) = \pi_1^{-1}(o_1) \cap \pi_2^{-1}(o_2)$ | `▲` | $\tau_1 \cup \tau_2$ | `Dao.Core.Composition`、`ScaleUnit.coupledZiWriteIsolatedLift` `[模内已证]` |
| **分** | `L0` | **【05新骨】** 构造余积/构造性析取 $A + B$；展开 `inl`/`inr` 分支上下文与 `[f,g]` 消除义务 | 纤维不相交并划分；按支独立校验 | `⊕` | 支内各自计污，合流取并 | `Dao.Core.CoproductAndCovering` `[待 Lean 补证]` |
| **同** | `L0` | 构造等式/等价关系 $a = b$ 与商等价类 | 切出对角等价纤维，校验保等替换 | `≡` | $\tau_1 \cup \tau_2$ | `Dao.Core.Observation.quotRel`、`GroupFactorization.guiUniversalFactor` `[模内已证]` |
| **非** | `L0` | 构造性否定 $P \to \bot$ / 极性反转（零擦除对合于可判定子域） | 补集/反极性翻折（构造域内不含 `¬¬P → P`） | `≡` | 保 $\tau$ | `Dao.Core.Openness.movesNot` `[模内已证]` |
| **覆** | `L0` | **【05新骨】** 注册覆盖图册 `CoverSite`、局部截面与交叠迁移，求解全局粘合余极限 | 检查局部交叠同意与闭环和乐（`环贯/环阻/环戾`） | `⋈`/`⚡` | 取各贴片污集并 | `Dao.Core.CoproductAndCovering`（吸收 `ScaleUnit.HorizonAtlas`） `[待 Lean 补证]` |
| **凡** | `L0` | 右伴随全称量词 $\forall x \in D, P(x)$（沿拉回 $\pi^*$ 的右伴随 $\forall_\pi$） | 全纤维逐点夹逼（一处裂则全局否） | `▼` | 保 $\tau$ | `Dao.Core.Observation.readsOffIffFibers` `[模内已证]` |
| **有** | `L0` | 左伴随存在量词 $\exists x \in D, P(x)$（沿拉回 $\pi^*$ 的左伴随 $\exists_\pi$） | 纤维投影存证（构造性须附见证） | `▼` | 保 $\tau$ | `Dao.Core.Observation`、`Openness` `[模内已证]` |
| **动** | `L0` | 施加被动演化一步 $x \mapsto T(x)$（不切断上游因果入边） | 沿 $T$ 前推纤维；检被动闭合 `Closed` | `▼` | 保 $\tau$ | `Dao.Core.Unfolding`、`SurgicalIntervention.passiveClosedNotEntailsSurgicalQuotient` `[模内已证]` |
| **施** | `L0` | 施加外科干预 `doStep`（切断目标节点入边并覆写），检模块化写隔离 | 仅重写局部槽位，检验其余模块读出隔离 | `▲`/`⚡` | 保 $\tau$ | `Dao.Core.SurgicalIntervention`、`GroupFactorization.readoutIsolatedOfModularWriteIsolated` `[模内已证]` |
| **极** | `L0` | **【05定名】** 单调算子的极值不动点 `Lfp`（良基归纳）/ `Gfp`（余归纳维续核） | 压缩无限轨谱至最小/最大不变核 | `▼` | 保 $\emptyset$（全定义） | `Dao.Core.Persistence.Lfp` / `Gfp` / `neutralPairGfpViability` `[模内已证]` |
| **量** | `L0` | 映入有序标尺 `OrderedScale` / 拟距离 `QuasiDist` / 耗散与储备账本 $\mathcal{Q}$ | 压缩为有序标量并核查 DPI 单调收缩 | `▼`/`⚡` | 保 $\tau$ | `Dao.Core.Persistence.OrderedScale`、`Composition.IsScaleDPI`、`ScaleUnit.ziDiscreteUnfedExhausts` `[模内已证]` |
| **混** | `L0⁺` | **【05新骨】** 有限凸混合 $\sum p_i x_i$ / Markov 核前推 `pushKernel`（`F5` 精确 $\mathbb{Q}_{\ge 0}$） | 概率分布扩散并纤；计算精确 TV 收缩与 $\varepsilon$-商 | `▼` | 保 $\tau$（超 `F5` 标 `◇`） | `Dao.Analysis.Probability.FinKernel`、`QuantitativeLift`、`RationalStochasticSlice` `[模内已证]`+`[待 Lean 补证]` |
| **并** | `L0⁺` | **【05新骨】** 独立张量积 $\mu_1 \otimes \mu_2$ 与独立并行核 $K_1 \otimes K_2$（严格区别于相关 `合`） | 构造乘积纤维，显式断言无隐变量耦合 | `▲`/`⚡` | $\tau_1 \cup \tau_2$ | `Dao.Analysis.Probability.prodDist` / `tensorKernel`、`RationalStochasticSlice` `[模内已证]`+`[待 Lean 补证]` |
| **述** | `L0` | **【05定名】** 严格分层引用 `QuoteSeam`（把层级 $v < n$ 的文/迹/证封装为层级 $n$ 数据） | 冻结下层纤维为可检对象，阻断同层对角自指 | `≡`/`⚡` | 升层记入 $\mathcal{R}$；$v \ge n$ 拦 `⚡` | `Dao.Core.SituationOperator.QuoteSeam.wellStratified`、`GroupFactorization.quoteStratumSeparationWitness` `[模内已证]` |
| **愿** | `L0` | 在正交规范轴立向（价值/意图/史评），写入 `S3` | 引入与因果域正交的价值维度（`独 ⊭ 义`） | `▲` | 强制注入 $\{\mathrm{S3}\}$ | `Dao.Core.Boundaries.ParamIndep.notEntails`、`GroupFactorization.valueFiberSplitWitness` `[模内已证]` |
| **验** | `L0` | 引入有限观察记录/实证数据/历史史料前缀，写入 `S2` | 约束有限前缀反驳假说（`验 ⊭ 常`） | `▲` | 强制注入 $\{\mathrm{S2}\}$ | `Dao.Core.Boundaries.soundPrefixMonitorPassesBad` `[模内已证]` |
| **闻** | `L0` | 隔离未核实传闻、二手转述、不可靠叙事者视角，写入 `U` | 保留原貌记录，严禁提升为 `S1`/`S2` 事实 | `◇` | 强制注入 $\{\mathrm{U}\}$ | `Dao.Core.SituationOperator.Stratum.uStratum` `[模内已证]` |
| **用** | `L1/L2` | 全定义/已证停机的计算求值与定理施用（附带良基秩或有限燃料证书） | 按目标函数同步变换纤维，可入 `理 [S1]` | `▼`/`≡` | 保 $\tau$（不注 `Eff`） | `Dao.Core.CoproductAndCovering.rankedExecPromotesToTotal` `[待 Lean 补证]` |
| **运** | `L2` | 无界图灵完备执行算子（一般递归 / 寄存器机 / 状态循环，带步进追踪） | 逐微步记录 $\Delta_g$，允许永不停机 | `▼`/`◇` | **强制注入 $\{\mathrm{Eff}\}$**（禁入 `理`） | `Dao.Core.CoproductAndCovering.partialExecBlockedFromPureS1` `[待 Lean 补证]` |
| **临** | `L1/L2` | 压入可逆反事实沙箱帧 `LinSection`；退出时无污染回滚至快照 | 沙箱内自由探测纤维裂口与后果，回滚零残留 | `▲`→`≡` | 隔离沙箱内污集，回滚复原 | `Dao.Core.ScaleUnit.LinSection`、`linRollbackPreservesViabilityAndForkHygiene` `[模内已证]` |
| **退** | `L2` | 将过期事实/状态见证移入只增历史退场账本 $\mathcal{H}$，为时序更新让位 | 解除过时约束，防止动态史实触发伪 `⊥` | `▼` | 保 `S2`/历史轨迹，不删证 | `wen/proofs/Wen4TraceSoundness.lean` `[待 Lean 补证]` |
| **者 / 谓 / 如** | `L1/L2` | `者`：CwF 槽抽象施用；`谓`：写入 `def_env` 定义；`如`：显式标记规则 2 `unmapped_yet` 洞位 | `者/谓` 保纤重命名；`如` 显式挂起 `缺` | `≡`/`◇` | `如` 强制注 $\{\mathrm{U}\}$ | `Dao.Core.Openness.openLocusNotSilentUpgrade`、`SituationOperator.refinesLabelSwapEquiv` `[模内已证]` |

> **关键核查（单字无碰撞）**：上表 28 个核心单字（含四壁 `理·验·愿·闻`、`者·谓·如`）与宏观四轴（`境·衡·迭·格`）、裁决/结构结果词（`定·缺·谬`、`贯·阻·戾`、`和·齐同·乱`、`闭蕴·裂蕴`、`不逾`、`子·蕴`）之间**零歧义碰撞**。其中 `境` 兼作观测窗原语与观测轴名、`愿` 兼作立向原语与 `S3` 壁名，语义完全 1:1 同一；原 `04c` 中被重载的 `迭`（轴名 vs 不动点）、`群`（载体 vs 对称群）、`化`、`称`、`略` 均已在第 2.4 节完成彻底解耦。

---

## 2. `05` 终极算子升级：三根不可约数学骨头与五字零遗留审计

`v1.0`（`04c-first-principles`）已以 `0` 公理把因果观测、干预、群分解、尺度单元、覆盖扭结与四壁钉死在 Lean 4 中。但要让文 4.0 成为**完整的构造性证明机 + 物理/社会多视角建模语言 + 精确随机推理引擎**，还差三根真正不可约的数学骨头，以及五处旧符号张力的彻底收口。

---

### 2.1 第一根骨头：余积 `分`（`Sum` / 构造性 `∨`）与零公理独立性证明 `[待 Lean 补证]`

#### 为什么不能用 `非 + 合`（De Morgan）省掉 `分`？

在经典布尔逻辑里，人们习惯用 $\neg(\neg A \wedge \neg B)$ 定义 $A \vee B$，从而以为只需 `非` 与 `合`。但文 4.0 的 `L0` 内核是**严格构造性、零排中律（0-axiom `Init`）的**：
- 知道“不可能既无甲又无乙”（$\neg(\neg A \wedge \neg B)$），**根本给不出究竟是甲还是乙的见证**，因而无法驱动分案证明（case-split），更无法在图灵完备执行与实时信息流追踪中决定走进哪条分支（`inl` 还是 `inr`）！
- 必须把 **`分`（Categorical Coproduct `Sum A B` / 构造性 `∨`）** 立为 `L0` 一等原语，满足泛性质：
  $$\mathrm{Hom}(A + B,\; C) \;\cong\; \mathrm{Hom}(A,\; C) \times \mathrm{Hom}(B,\; C)$$
  附带双注入 $\mathrm{inl} : A \to A + B$、$\mathrm{inr} : B \to A + B$ 与合流消除子 $[f, g] : A + B \to C$。

#### 零公理独立性定理构造（5 元 Heyting 代数 $H_5$ 反模型，`Init`-only `0` 公理）`[待 Lean 补证]`

为用 Lean 4 **零公理直接证明**“`分` 绝不能从 `{⊥, ⊤, 合(∧), 蕴含(→), 非(¬)}` 推导出来”，无需任何外部模型论库，只需构造 V 形 3-世界 Kripke 框架（$w_0 < w_1,\; w_0 < w_2$）的上集 Heyting 代数 $H_5$：

- **5 个有限元素（纯 `inductive HeytingFive`）**：
  $$0 = \emptyset,\qquad a = \{w_1\},\qquad b = \{w_2\},\qquad m = \{w_1, w_2\},\qquad 1 = \{w_0, w_1, w_2\}$$
- **精确 Heyting 运算表**：
  - 交 `合`（$\wedge$）：集合交（$a \wedge b = 0,\; a \wedge m = a,\; b \wedge m = b$）。
  - 蕴含（$\to$）：$x \to y = \{w \mid \forall w' \ge w,\; w' \in x \Rightarrow w' \in y\}$，具体地：
    $$a \to 0 = b,\quad a \to b = b,\quad b \to 0 = a,\quad b \to a = a,\quad a \to a = b \to b = 1,\quad 0 \to y = 1,\quad 1 \to y = y$$
  - 否定 `非`（$\neg x := x \to 0$）：$\neg 0 = 1,\; \neg a = b,\; \neg b = a,\; \neg m = 0,\; \neg 1 = 0$。
  - 并 `分`（$\vee$）：集合并，尤其 **$a \vee b = \{w_1, w_2\} = m$**。
- **核心闭包引理（`regularFourClosed`）**：
  令 4 元真子集 $S = \{0, a, b, 1\} = H_5 \setminus \{m\}$。逐一枚举全部 $4 \times 4 = 16$ 对可见：
  1. $0 \in S$，$1 \in S$；
  2. $\forall x, y \in S,\; x \wedge y \in S$；
  3. $\forall x, y \in S,\; x \to y \in S$（从而 $\forall x \in S,\; \neg x \in S$）。
- **独立性主定理（`coproductNotDefinableFromNegAndProd`）**：
  对任意仅由变量 $\{p, q\}$ 与联结词 $\{\bot, \top, \wedge, \to, \neg\}$ 构成的公式 $\varphi$，在赋值 $v(p) = a \in S,\; v(q) = b \in S$ 下，由对 $\varphi$ 的直接结构归纳必有 $\llbracket \varphi \rrbracket_v \in S$；但 $\llbracket p \vee q \rrbracket_v = a \vee b = m \notin S$。故：
  $$\neg \exists \varphi \in \mathrm{Form}(\bot, \top, \wedge, \to, \neg),\quad \forall v : \{p,q\} \to H_5,\; \llbracket \varphi \rrbracket_v = v(p) \vee v(q)$$
  整个证明在纯 `Init` 下约 50 行即可完成，**绝对 `0` 公理（`[]`）**！

> **诚实补充（关于二阶全称编码）** `[论证]`：在非直谓高阶 `Prop` 中，虽然可以写出弱编码 $\forall C : \mathrm{Prop},\; (A \to C) \to (B \to C) \to C$，但这绝不能替代一等 `分`：（1）`Prop` 编码无法向承载数据与控制流的 `Type` 消除（Lean 禁止大消除），而直谓 `Type` 编码会抬升宇宙层级且失去可计算 `η` 唯一性；（2）在 `F0–F5` 可判定片段中不允许二阶命题量词，原生 `分` 才是同时保**构造性、数据承载与线性可判定性**的唯一解。

---

### 2.2 第二根骨头：一等覆盖与粘合 `覆`（余极限 / Čech 粘合接口）`[待 Lean 补证]`

`v1.0` 已在 `formal/Dao/Core/ScaleUnit.lean`（L774–1022）证明了 `HorizonAtlas`、`GlobalSection`、`TwistHolonomy` 与 `mobiusTricycleLocallyValidNoGlobal`（莫比乌斯三环局部皆通而全局无截面）。但在 `v1.0` 中，它还只是面向特化类型 `Claim → Val` 的一条定理；在 `05` 终极词典中，我们做**向下概括减法**（`AGENTS.md` 原则 4），把 **`覆`** 提升为 `L0` 一等覆盖粘合算子：

- **一般覆盖站点（`CoverSite`）**：
  给定贴片指标集 `Patch`、每个贴片的局部载体/域 `Local k`、交叠对象 `Overlap k₁ k₂` 及限制映射 `resL : Overlap k₁ k₂ → Local k₁`、`resR : Overlap k₁ k₂ → Local k₂`（以及可选的跨片迁移作用 `trans : Overlap k₁ k₂ → Val → Val`）。
- **相容局部截面族（`LocalCompatFamily`）与全局粘合（`GlobalGlue`）**：
  一组局部截面/态射 $\sigma_k : \mathrm{Local}\;k \to V$ 若在每块交叠上满足余圈相容条件
  $$\forall e \in \mathrm{Overlap}\;k_1\;k_2,\quad \sigma_{k_2}(\mathrm{resR}\;e) \;=\; \mathrm{trans}\;e\;\big(\sigma_{k_1}(\mathrm{resL}\;e)\big)$$
  且 `覆` 具有余极限/等化子泛性质，则：
  1. **平直粘合当且仅当成对相容（`globalGlueIffCompatCocone`）**：直接把 `HorizonAtlas.globalIffPairwiseAgree`（`ScaleUnit.lean:812`）收编为平直迁移（`trans = id`）特例。
  2. **闭环扭结和乐统一障碍（`coverTwistHolonomyRefutesGlue`）**：只要沿交叠链存在闭环使得复合单值变换 `loop.holonomy` 无不动点（`Openness.Moves Eq loop.holonomy`），则 **`¬ GlobalGlue`（`环戾`）**——直接把 `twistHolonomyRefutesGlobalSection`（`ScaleUnit.lean:864`）与 `mobiusTricycleLocallyValidNoGlobal`（`ScaleUnit.lean:1022`）收为特例。
  3. **跨领域大统一**：同一 `覆` 算子同时统一**物理规范场/重整化图册**、**多尺度系统 `P3` 粘合**、**写史中的多史源对勘**（《史记》/《汉书》/简牍交叠验证）与**叙事中的多主体罗生门视角**！

---

### 2.3 第三根骨头：`L0⁺` 随机混合 `混`、独立张量 `并` 与精确有理可判定片段 `F5`

#### （1）`混`（Markov 混合）与 `并`（独立张量 $\otimes$）为何必须双立、且严分于 `合`

依托已证的 `formal/Dao/Analysis/Probability.lean`（`FinDist`, `FinKernel`, `pushKernel`, `prodDist`, `tensorKernel`, `tvDist`, `tvDistPushKernelDobrushin`）与 `QuantitativeLift.lean`（`stochCopyNotNaturalWitness` L189, `detCopyNatural` L214, `probCompositionNotFuzzyMaxWitness` L233, `epsQuotientTStepTvBound` L384）：

- **`混`（随机混合 / Markov 核）**：有限凸组合 $\sum_i p_i \cdot x_i$（$p_i \ge 0, \sum_i p_i = 1$）与前推核 `pushKernel K μ`。已证其严格区别于确定性 `映`（拷贝不再自然：$\Delta \circ K \neq (K \otimes K) \circ \Delta$ `[模内已证]`）且严格区别于模糊逻辑 `max-min`（必须按 Chapman–Kolmogorov 乘加复合 `[模内已证]`）。
- **`并`（独立张量耦合 $\otimes$）严格区别于 `合`（一般相关耦合）**：
  - `合` 允许两个子系统共享隐藏因果源，对应任意联合分布 $\mu \in \Delta(A \times B)$；
  - `并` 强制声明两子系统因果统计独立，只允许乘积分布 $\mu_A \otimes \mu_B$（`prodDist`）与独立并行核 $K_1 \otimes K_2$（`tensorKernel`），满足精确二次分解不变量：
    $$\forall (a, b) \in A \times B,\qquad \mu(a, b) \;=\; \Big(\sum_{b'} \mu(a, b')\Big)\!\cdot\!\Big(\sum_{a'} \mu(a', b)\Big)$$
  - **最小严格分离见证（`corrJointNotIndependentProduct` & `corrJointTvToProductEqHalf`）** `[待 Lean 补证]`：
    在 `Bool × Bool` 上取完全相关硬币 $\mu_{\text{corr}}(0,0) = \tfrac{1}{2},\; \mu_{\text{corr}}(1,1) = \tfrac{1}{2},\; \mu_{\text{corr}}(0,1) = \mu_{\text{corr}}(1,0) = 0$。其两边缘分布皆为均匀 $(\tfrac{1}{2}, \tfrac{1}{2})$，故独立乘积 `并` 给出 $(\mu_A \otimes \mu_B)(0,0) = \tfrac{1}{4} \neq \tfrac{1}{2}$，且两者精确总变差距离
    $$\operatorname{TV}\!\big(\mu_{\text{corr}},\; \mu_A \otimes \mu_B\big) \;=\; \frac{1}{2}\Big(\Big|\tfrac{1}{2}-\tfrac{1}{4}\Big| + \Big|0-\tfrac{1}{4}\Big| + \Big|0-\tfrac{1}{4}\Big| + \Big|\tfrac{1}{2}-\tfrac{1}{4}\Big|\Big) \;=\; \frac{1}{2} \;>\; 0$$
    这个见证本身全部落在精确有理数 $\mathbb{Q}_{\ge 0}$ 内，**零浮点、零实数近似**！

#### （2）可判定精确有理随机片段 **`F5`** 的完整边界规格 `[待 Lean 补证]`

在 `v1.0` 已确立的可判定片段 `F0–F4` 之上，文 4.0 新增 **`F5`（精确有理有限随机片段）**，直接跑在 `daoli-seed` 的 `BigRat`（`wen/crates/daoli-seed/src/bigrat.rs`）零浮点内核上，并由 Rank-1 Lean 模块 `Dao.Analysis.RationalStochasticSlice` 证明其与实数概率理论的精确同态可靠（Soundness）：

| `F5` 内可判定项（100% 精确 $\mathbb{Q}_{\ge 0}$，零浮点，`0`-TCB 可重放） | 精确代数判定公式 / 复杂度 | 桥接的 `Dao.Analysis` 定理 |
|---|---|---|
| 1. 单纯形合法性 | $\forall i,\; w_i \ge 0 \;\wedge\; \sum_i w_i = 1$（$O(n)$ 精确通分） | `RatFinDist → FinDist` 嵌入 |
| 2. Chapman–Kolmogorov 混合步进（`混`） | $(K_2 \circ K_1)(a,c) = \sum_b K_1(a,b) K_2(b,c)$（$O(|A||B||C|)$） | `ratPushKernelSound` |
| 3. 独立性精确检验（`并` vs `合`） | $\forall (i,j),\; \mu(i,j) = \mu_A(i)\mu_B(j)$（$O(mn)$ 交叉乘法） | `ratIndependentCheckIff` |
| 4. 精确总变差距离 `tvDist` 与 Dobrushin 收缩 | $\operatorname{TV}(\mu,\nu) = \frac{1}{2}\sum_a |\mu(a)-\nu(a)| \le \rho$（$O(n^2)$） | `ratTvDistSound`、`tvDistPushKernelDobrushin` |
| 5. 精确 $\varepsilon$-商近似闭合检验 | $\max_{\pi(x)=\pi(x')} \operatorname{TV}(\pi_* K(x), \pi_* K(x')) \le \varepsilon$（$O(|X|^2 |O|)$） | `ratEpsQuotientCheckSound` → `epsQuotientTStepTvBound` |
| 6. 精确一步超鞅储备 / 线性耦合证书核验 | $\sum_y K(x,y) V(y) \le V(x)$；给定耦合 $\gamma \in \Delta_{\mathbb{Q}}(X \times Y)$ 核验边缘与费用界（$O(|X||Y|)$） | `ratSupermartingaleCheckSound` → `epsQuotientVilleReserveBridge` |

- **`F5` 的诚实永久边界（`[永久硬界]`）**：
  - 含对数/指数的超越量（精确 $\mathrm{KL}(\mu \| \nu)$、指数倾斜 $e^{\beta r}$、`concreteEtaStarPhaseWitness` 中的临界率 $\eta^* = e^\mu - 1$）以及不可数连续空间上的测度论积分，**不在 `F5` 精确有理等式判定域内**。
  - 越界处理铁律：绝不允许用 IEEE-754 浮点数混充 `理 [S1]` 证书！超出 `F5` 时仅允许三条诚实路径：（a）使用 Rank-1 Lean 预证的有理 Taylor/Padé 上下包络界转回 `F5`；（b）导出形式化证明目标交由 Lean/Mathlib 核验；（c）返回 `缺 [BOUNDARY_TRANSCENDENTAL]`。

---

### 2.4 五字遗留张力与新骨部首/隶变全面审计

严格依据 `RADICAL-OPERATOR-SYSTEM.zh.md`（§5.1 隶变陷阱清单、§5.2 四条只读工程边界）与 `kangxi_214_operators.json` 进行逐字审计。重申铁律：**部首同构永远只是只读认知教学镜，永不进入 `L0` 逻辑公理（`refinesLabelSwapEquiv` `[模内已证]`）**。

| 变更项 | 旧字 → 新字 | 康熙部首 / 构件（已核 `kangxi_214_operators.json`） | `linguistic_status` | 数学/语义纠偏理由 | 隶变陷阱与碰撞核查 |
|---|---|---|---|---|---|
| 1 | `迭`（原语）→ **`极`**（保留 `迭` 为轴名） | `极`：`木 #75` + `及`；`迭`：`辶 #162` + `失` | 会意/形声（木之屋脊极顶） | 消除 `迭` 同时指“动态演化轴”与“不动点原子”的重载；`极` 精准对应 `Lfp`/`Gfp` 极值不动核 | 零碰撞；无隶变陷阱（`木 #75` 清晰） |
| 2 | `化` → **`映`** | `映`：`日 #72` + `央`（旧 `化`：`亻 #9 + 匕 #21`） | 会意/形声（日光投映） | 旧 `化` 偏质变消融，易与 `动`/`施` 混淆；`映` 精确对应结构态射/投影 $f : A \to B$ | **隶变提示（§5.1）**：`映` 为窄长 **`日 #72`**，非扁宽 `曰 #73`；零碰撞 |
| 3 | `称` → **`述`** | `述`：`辶 #162` + `术`（旧 `称`：`禾 #115 + 尔`） | 会意/形声（循道转述） | 旧 `称` 兼含“称量”（撞 `量/衡`）与“命名”（撞 `谓`）；`述`（述而不作）精确对应严格分层引用 $v < n$ | 零碰撞；`辶 #162` 严分于 `廴 #54` |
| 4 | 退役 `略` → **`闭蕴`** | `闭`：`门 #169` + `才`；`蕴`：`艹 #140` + `缊` | 会意/义符（门闭 + 草蓄纤维） | 旧 `略`（`田 #102`）易被误读为“粗略省略”，与 `Closed`（无裂无损可读）意思相反；`闭蕴` 与 `裂蕴` 严格对偶 | **隶变提示（§5.1）**：`闭` 内为独字 `才` 非 `扌`；`蕴` 为真 `艹 #140` 非角羽隶变；`略` 归档退役 |
| 5 | 保留 **`域`**（分立 **`群`**） | `域`：`土 #32` + `或`；`群`：`羊 #123` + `君` | `域` 会意/义符；`群` 具身类符 | 延续 `04c` 正名：`域` 专司状态载体，`群` 专司对称变换群，根除“集合/群”混用 | **隶变提示（§5.1）**：`域` 从 **`土 #32`**（上短下长），非 `士 #33`；零碰撞 |
| 新骨 1 | **`分`** | `刀 #18` + `八 #12` | 双重会意/义符（刀剖+八分） | 不可约余积 `Sum` / 构造性分案 `∨` | 零碰撞；无隶变陷阱 |
| 新骨 2 | **`覆`** | `襾 #146` + `复` | 具身类符（盖覆扣合+反复） | 一等覆盖与余极限粘合 `CoverSite`/`GlobalGlue` | **高危隶变提示（§5.1）**：顶 `覀` 为 **`襾 #146`**（盖覆），**绝非 `网 罒 #122` 或方位 `西`**！ |
| 新骨 3 | **`混`** | `氵 #85` + `昆` | 会意/义符（流体融合） | `L0⁺` 有限凸混合与 Markov 核前推 | **隶变提示（§5.1）**：三点 **`氵 #85`**（流动）严分于两点 `冫 #15`（冻结） |
| 新骨 4 | **`并`** | 古文 `竝`（从二 `立 #117`）；康熙楷化归 `干 #51` | 古会意/楷化归部 | `L0⁺` 独立张量积 $\otimes$（二人并立互不粘连），严分于相关联合 `合` | **必标归部与退役提示**：只读部首镜须标明古形“从二立”同构义与楷书归 `#51 干` 之别；同步退役文 3.0 复合词 `并证` → 改立 **`合证`**，确保 `并` 永不与一般合取 `合` 混用 |
| 执行/史 | **`用 · 运 · 循 · 临 · 退`** | `用 #101`；`运`/`退` `辶 #162`；`循` `彳 #60`；`临` 目俯视 | 会意/义符 | 全定义执行 `用`、图灵完备效应轨 `运` 及循环组合子 `循`、反事实沙箱 `临`、历史见证退场 `退` | 零碰撞；另注 `有` 中之月实为 **`肉 ⺼ #130`**（§5.1 隶变分流），`理` 中左旁实为 **`玉 ⺩ #96`** 非君王 |

---

## 3. 零自欺化解五重核心张力：证明机、图灵完备、写史、叙事与写自己何以同生于一炉？

把“比 Lean 更好的证明机”“图灵完备”“写史”“叙事”“写自己”放进同一语言，表面存在三组致命的数学冲突：
1. **图灵完备 vs 逻辑可靠性**：允许任意非停机递归进入证明项，立刻导出 `⊥`（Curry 悖论 / `fix id : ⊥`）。
2. **写自己 vs 对角线悖论**：同层自指真值/可证性立刻触发 Lawvere 对角障碍（`Dao.Core.Openness.gapUnsaid` `[模内已证]`）与 Gödel/Tarski 不可定义性。
3. **写史/叙事 vs 严格逻辑一致**：历史状态随时间翻转、史料残缺或互搏、小说角色误判与抒情评论，在朴素形式逻辑里要么报错崩溃、要么污染定理。

文 4.0 不回避其中任何一条数学硬界，而是给出三条**结构性无矛盾定理**，让五者在同一算子代数下各安其位、互不侵越：

---

### 3.1 化解张力一：全定义 `极` 与效应隔离 `运` 的严格分轨（图灵完备不毁可靠性）

#### 机制设计：`极` / `用`（`理 [S1]` 内） vs `运`（`Eff` 效应墙内）`[待 Lean 补证]`

1. **证明层递归只认 `极`（`Lfp`/`Gfp`）**：
   - `Dao.Core.Persistence` 已以 `0` 公理证明单调算子的最小不动点 `Lfp`（良基归纳）与最大不动点 `Gfp`（受保护余归纳维续核）。`极` 永远停机或受保护高产，污染集为 $\emptyset$，可直接构造 `理 [S1]` 证明项。
2. **图灵完备计算全部运行于 `运`（Step-Indexed Fuel / 部分计算单子）**：
   - `运` 的形式语义是确定性小步状态机 `StepMachine`（等价于 Minsky 双计数器机 / Kleene $\mu$-递归 / WASM 字节码步进）。任意图灵可计算函数（包括解释器、编译自举、任意长循环搜索）都能写成有限条文 4.0 `运` 算子复合——**100% 图灵完备** `[条件：标准计算等价性]`。
   - **关键封锁（`partialExecBlockedFromPureS1`）**：任何调用无界 `运` 的转移 $\mathcal{T}_{\text{运}}$ 必然在输出格位 $\mathcal{G}(\mathcal{I}')$ 中写入 $\{\mathrm{Eff}\}$。`理 [S1]` 封签门（`SealS1`）严格要求 $\mathcal{G} = \emptyset$。因此**任何未证停机的 `运` 计算绝对不可能伪造一条 `理` 定理**！
3. **`理` 与 `运` 之间的两条合法安全桥梁** `[待 Lean 补证]`：
   - **安全桥 A（有限步追踪反射 `boundedFuelExecTotalInS1`）**：对任意具体步数 $k \in \mathbb{N}$，$k$ 步有界运行 `runFuel k p x` 是**完全全定义的原始递归函数**！因此 `理 [S1]` 可以对任意复杂图灵程序证明精确的有限轨迹定理（如“程序 $p$ 在第 $k$ 步停机于输出 $y$，且每步差分 $\Delta_i$ 皆满足不变量 $I$”），无任何可靠性风险。
   - **安全桥 B（良基秩证停升格 `rankedExecPromotesToTotal`）**：若作者在 `理 [S1]` 内给出良基秩函数 $r : S \to \mathbb{N}$ 并证明 $\forall s,\; \neg \mathrm{halt}(s) \implies r(\mathrm{step}(s)) < r(s)$，则由自然数良基归纳可证 `运` 必然停机；此时算子将 `运` 合法升格为全定义 **`用`**，消除 $\{\mathrm{Eff}\}$ 标记，使其返回值进入 `理 [S1]`。
4. **诚实永久硬界（`[永久硬界]`）**：由 **停机问题与 Rice 定理**，不存在通用算法判定任意 `运` 程序是否停机。文 4.0 绝不假装能自动证明任意循环停机：未获停机证的 `运` 代码可自由执行、实时捕迹，但在试图跨越 `理 [S1]` 门禁时诚实返回 `缺 [OPEN_UNPROVED_TERMINATION]`。

#### 为何这能让文 4.0 在其核心疆域“比 Lean 更好”（同时诚实界定 Mathlib 边界）`[论证]`

我们绝不空喊“全面取代 Mathlib”（200 万行现代数学库是宝贵资产，应通过导出桥双向协作）；文 4.0 在**架构级**超越 Lean 的三处根本优势在于：
1. **原生因果与认识论一等原语**：观测盲区（`裂蕴`）、被动演化 vs 外科干预（`动` vs `施`）、多源粘合和乐（`覆`/`环戾`）、反事实沙箱（`临`）与四壁防火墙（`理·验·愿·闻`）是语言级不可绕过的算子，而非可被用户无意破坏的普通库定义。
2. **全息实时可见的信息演化 + `F0–F5` 零 TCB 自动闭环**：Lean 战术脚本在推导中把大量状态变化隐藏在黑箱元变量里；文 4.0 的每个字都是显式函数 $\mathcal{T}_g : \mathcal{I} \to (\mathcal{I}', \Delta_g)$，既让人与 AI 实时看见每一步信息损益，又在 `F0–F5` 有限关系/群分解/覆盖/精确有理随机片段内直接自动产出可独立重放的极小见证。
3. **三值裁决与建设性反例的一等公民地位**：在 Lean 里，一个假命题或少前提的目标只是“战术失败报错”；在文 4.0 里，`定 / 缺 / 谬` 原生内置，自动给出显式 `FiberSplit` / `TwistHolonomy` / `ParamIndep` 反例见证或精确缺失前提子码（`OpenSubcode`）。

---

### 3.2 化解张力二：Wall-4 严格分层引用 `述`（写自己而不落入自指悖论）

`Dao.Core.Openness.gapUnsaid`（L55）与 `claimsIncomplete`（L81）已以 `0` 公理证死：任何单一层级内的自索引系统 $\psi : A \to A \to \mathrm{Prop}$ 均无法表达自身的否定对角线 `fun x => ¬ ψ x x` `[模内已证]`。

文 4.0 通过 **`述`（严格分层引用，$v < n$）** 区分“写自己”的两个完全不同层面，既实现完全自举，又零违反 `P4` 硬界：
1. **计算自举层（完全无阻，`运` 层实现）**：由于 `运` 图灵完备且算子表 `05` 自身是有限数据结构，第 $n$ 层文 4.0 可以完整写出文 4.0 自己的词法器、语法器、差分追踪机 $\mathcal{T}_g$ 与验证器代码，并完成 `stage2 == stage3` 字节级自举（第三篇详述）。
2. **元证明自述层（严格升层 `述[v < n]`，`理` 层实现）**：依托 `Dao.Core.SituationOperator.QuoteSeam.wellStratified`（$v < n$，L128）与 `quoteSeamWellStratifiedIrrefl`（$\neg (n < n)$，L131）`[模内已证]`，第 $n+1$ 层文 4.0 通过 **`述[n]`** 引用第 $n$ 层文 4.0 的语义机，在 `理 [S1]` 内严格证明第 $n$ 层文 4.0 的可靠性、污染单调性与无混淆性；当第 $n$ 层触及其对角缺口 `gap f (φ n)` 时，第 $n+1$ 层沿 `Unfolds.neverReturns`（`Openness.lean:151` `[模内已证]`）将其显式纳入展开，永不自封终结。
3. **诚实永久硬界（`[永久硬界]`）**：由 **Gödel 第二不完备定理与 Lawvere `P4`**，任何一致的第 $n$ 层系统**永远不能在第 $n$ 层内部证明自身的一致性 `Con(Wen_n)`**。任何企图写 $v \ge n$ 的同层/逆层自封引用，立即被 `述` 算子拦下并标 `⚡ [WALL4_STRATUM_VIOLATION]`。

---

### 3.3 化解张力三：写史（`史`）与自由叙事（`叙`）的精确算子代数语义

在文 4.0 中，写史与叙事**不是**游离于数学之外的注释，而是同一个 13 维活体信息态 $\mathcal{I}$ 在特定壁位与算子组合下的自然展开 `[论证]` + `[待 Lean 补证]`：

#### （1）写史（`史`）的五元算子结构

| 史学要素 | 对应文 4.0 算子与状态维 | 精确数学意义与防错机制 |
|---|---|---|
| **编年因果链** | `动`（自然演变）+ `施`（人为决策/政变/改制）于 $\mathcal{M}$ | 明确区分自然演化推力与关键主体的外科干预，避免把相关性误写成因果干预（`passiveClosedNotEntailsSurgicalQuotient` `[模内已证]`） |
| **时序变更不生伪矛盾** | **`退`** 写入只增历史账本 $\mathcal{H}$ | “前岁未称帝”与“今岁称帝”经 `施[称帝]` 后，旧见证由 `退` 标记生效终结时间并归档 $\mathcal{H}$，**绝不删除史迹，也绝不触发逻辑矛盾 `⊥`** |
| **史料有限性边界** | **`验 [S2]`**（简牍/正史/碑刻） | 所有实证史料严格落入 $\{\mathrm{S2}\}$；由 `soundPrefixMonitorPassesBad`（`Boundaries.lean:69` `[模内已证]`），史料可证伪历史规律假说，**永不偷证永恒历史宿命论（`验 ⊭ 常`）** |
| **传闻与疑史隔离** | **`闻 [U]`**（“或曰”“野史传闻”） | 未互证之传闻强制隔离在 $\{\mathrm{U}\}$ 槽位，保留文学与史源温度，却**零污染**已考证史实 `验 [S2]` |
| **多史源对勘** | **`覆`** 覆盖图册 $\mathcal{A}$ | 《史记》《汉书》与出土简牍分别作为贴片 $U_1, U_2, U_3$：交叠吻合出 **`环贯`**，纪年/事实闭环互搏出精确 **`环戾`** 扭结见证，史料空白处诚实留 **`缺 [MISSING_PREMISE]`** |
| **太史公曰（史评）** | **`愿 [S3]`** | 褒贬、哀悼与价值立向显式归位 $\{\mathrm{S3}\}$；由 `ParamIndep.notEntails`（`Boundaries.lean:174` `[模内已证]`），史实不偷渡价值，史评亦绝不篡改史实（`独 ⊭ 义`） |

#### （2）自由叙事（`叙`）的四元算子结构

| 叙事现象 | 对应文 4.0 算子与状态维 | 实时信息流 $\Delta_g$ 捕捉到的结构真相 |
|---|---|---|
| **人物即有界尺度单元** | `子`（`Dao.Core.ScaleUnit.Zi`）携带私有 `境_i`、`蕴_i`、`量_i`、`愿_i` | 每个角色都有自身有限的观测窗、内部盲区、生命/情感储备与意图方向 |
| **戏剧反讽 / 悬念 = 形式化 `裂蕴`！** | 世界窗 $\pi_{\text{世}}$ vs 角色窗 $\pi_i$ 之间的 **`FiberSplit`** | 世界已分清 $x_1$（毒酒/背叛）与 $x_2$（常酒/忠诚），而角色窗 $\pi_i(x_1) = \pi_i(x_2)$ 却关联相反命运 $P(x_1) \neq P(x_2)$——**悲剧与悬念在数学上就是跨视角纤维裂口**！真相揭晓的一字触发窗精化 `境`（`▲`），实时记录盲区崩塌的剧烈 $\Delta\text{蕴}$ 跃迁 |
| **谋划 / 幻想 / 对话 / 不可靠叙述** | `临`（反事实推演沙箱）+ `述`（分层转述）+ `闻`（未核主观） | 角色内心盘算对应 `临` 沙箱预演与回滚；角色对白是带发言者 `闻/愿` 污集的 `述[v < n]` 子流 |
| **多声部结局原型** | `和 / 齐同 / 乱` | 角色多视角经 `覆` 实现保异粘合为 **`和`**；强行并纤抹平差异为 **`齐同`**（反乌托邦）；和乐扭结（`环戾`）或储备枯竭（`ziDiscreteUnfedExhausts` `[模内已证]`）为 **`乱`**（悲剧崩塌） |

---

## 4. 认识论总账与 Phase-1 Lean 精确实施路线图（`formal/Dao/` + `wen/proofs/`）

### 4.1 全篇认识论地位总账

| 类别 | 核心条目与锚点 | 当前地位 |
|---|---|---|
| **已证本体地基（`v1.0` `main` `fa8c2bd44c`）** | `Dao.Core.Observation`（`Closed`/`FiberSplit`/`readsOffIffFibers`）、`Persistence`（`Lfp`/`Gfp`/`OrderedScale`）、`Composition`（`IsScaleDPI`）、`Openness`（`gapUnsaid`/`Unfolds.neverReturns`/`TriVerdict`）、`Boundaries`（`soundPrefixMonitorPassesBad`/`ParamIndep.notEntails`）、`SituationOperator`（`QuoteSeam.wellStratified`/`refinesLabelSwapEquiv`）、`SurgicalIntervention`、`GroupFactorization`（`readoutIsolatedOfModularWriteIsolated`）、`ScaleUnit`（`Zi`/`HorizonAtlas`/`TwistHolonomy`/`LinSection`）全部 `0`-ax `[]`；`Dao.Analysis.Probability` & `QuantitativeLift`（`FinKernel`/`prodDist`/`tensorKernel`/`stochCopyNotNaturalWitness`/`epsQuotientTStepTvBound`） | `[模内已证]` |
| **Phase-1 Lean 补证目标** | （1）`分` 的 5 元 Heyting 代数 $H_5$ 零公理独立性证明；（2）`覆` 一般余极限粘合接口并吸收 `HorizonAtlas`；（3）`极/用` vs `运` 四位污染格无干扰定理与良基秩升格定理；（4）`并` vs `合` 精确有理分离见证（TV $= 1/2$）与 `F5` 精确有理子片向 `FinDist/FinKernel` 的可靠嵌入定理；（5）13 维 $\mathcal{I}$ 与 $\mathcal{T}_g/\Delta_g$ 复合结合律、污染单调性与 `退` 无伪矛盾定理 | `[待 Lean 补证]` |
| **架构与跨学科映射** | 写史五元模型、叙事 `裂蕴`（戏剧反讽）同构、文 4.0 相对 Lean 在因果/全息追踪域的结构优势 | `[论证]` / `[条件]` |
| **永久不可突破硬界** | `验 ⊭ 常`（有限前缀永不签永恒安全证）、`独 ⊭ 义`（动力学推不出应当）、Lawvere/Gödel `P4`（无一致层可于同层自证一致性）、停机问题与 Rice 定理（无通用算法判定任意 `运` 停机）、`F5` 超越数与连续测度边界（$\mathrm{KL}$、$e^{\mu}-1$ 等不可用浮点伪充 `S1`） | `[永久硬界]` |
| **公开规范立场** | “生生”与“向〔生〕”、让生命与未来保持敞开（归位 `THEWAY.md`，0 `.lean`/`Dao.` 引用） | `【立】` |

---

### 4.2 Phase-1 Lean 精确文件与定理施工蓝图

全部规划文件、层级、公理预算与命名均已预检，**100% 符合 `formal/layers.toml` 与 `formal/scripts/check_architecture.py`**（纯 `camelCase`/`PascalCase`、零 `SESSION_PREFIX_RE` 短下划线前缀、零 `WAVE_SEGMENT_RE` 禁用波次词、Rank 0 零 `Repr`/零 `propext`、Rank 1 零 `ANALYSIS_FORBIDDEN_DOMAIN_TERMS` 领域词）：

#### 模块一：`formal/Dao/Core/CoproductAndCovering.lean`（Rank 0 · `Core` · `Init`-only · **`0` 公理 `[]`**）
- **依赖**：仅 `Dao.Core.Meta`, `Dao.Core.Openness`, `Dao.Core.Persistence`, `Dao.Core.ScaleUnit`, `Dao.Core.SituationOperator`（禁用 `deriving Repr`；全部模式匹配显式无重叠并设 `set_option backward.match.sparseCases false` 杜绝 `propext` 泄漏；`Iff` 改写一律使用 `.mp`/`.mpr`）。
- **精确声明清单**：
  1. **Section 1（`分` 余积泛性质与 0 公理独立性）**：
     - `inductive HeytingFive | bot | left | right | mid | top`
     - `def HeytingFive.meet / imp / neg / join`
     - `def HeytingFive.inRegularFour : HeytingFive → Prop`（断言 $\neq \mathrm{mid}$）
     - `inductive NegProdImpFormula`（`var (b : Bool) | bot | top | and | imp | neg`）
     - `def evalNegProdImpFormula`
     - `theorem regularFourClosed`（`bot, top, meet, imp, neg` 皆封闭于 `inRegularFour`）
     - `theorem coproductNotDefinableFromNegAndProd`（任何 `NegProdImpFormula` 在 `v false = left, v true = right` 下皆满足 `inRegularFour`，而 `join left right = mid` 不满足，故不可定义！）
     - `theorem coproductUniversalIff`、`theorem sumInlInjective`、`theorem sumInrInjective`、`theorem sumInlNeInr`
  2. **Section 2（`覆` 一等覆盖粘合与向下吸收 `HorizonAtlas`）**：
     - `structure CoverSite`、`structure LocalCompatFamily`、`structure GlobalGlue`
     - `theorem globalGlueIffCompatCocone`（`覆` 泛性质：`GlobalGlue ↔ ∃ compat`）
     - `def horizonAtlasToCoverSite`、`theorem horizonAtlasGlobalIffCoverGlue`（把 `ScaleUnit.HorizonAtlas` 无冗余收为特例）
     - `structure CoverTwistHolonomy`、`theorem coverTwistHolonomyRefutesGlue`（`P3` 扭结总障碍定理）
  3. **Section 3（四位污染格与全定义 `极/用` vs 部分 `运` 无干扰）**：
     - `structure WallTaint`（四布尔位 `hasS2 hasS3 hasU hasEff : Bool`，纯 `0`-ax `DecidableEq`）
     - `def WallTaint.pureS1`、`def WallTaint.join`、`def WallTaint.le`、`def WallTaint.toStratum`
     - `theorem wallTaintJoinComm / Assoc / LeLeft / LeRight`
     - `structure StepMachine (S : Type u)`（含 `step : S → Option S`，`none` 表停机）
     - `def StepMachine.runFuel : Nat → S → Option S`
     - `theorem partialExecBlockedFromPureS1`（只要 `t.hasEff = true`，必有 `t ≠ WallTaint.pureS1`）
     - `theorem boundedFuelExecTotalInS1`（固定燃料 $k$ 之 `runFuel k` 全定义且结果唯一）
     - `theorem rankedExecPromotesToTotal`（存在严格递减秩函数 `rank : S → Nat` 时，必存在停机燃料 $k \le \mathrm{rank}\;s$ 且输出独立于超额燃料，合法消除 `hasEff` 升格为 `用`！）

#### 模块二：`formal/Dao/Analysis/RationalStochasticSlice.lean`（Rank 1 · `Analysis` · Mathlib `≤ 3` 标准公理 · 严格零领域禁用词）
- **依赖**：`Dao.Core.Observation`, `Dao.Core.Composition`, `Dao.Analysis.Probability`, `Dao.Analysis.QuantitativeLift`, `Mathlib.Data.Rat.Cast.Order`。
- **精确声明清单**：
  1. **Section 1（`混` 凸混合与 `并` vs `合` 严格分离）**：
     - `noncomputable def convexMixDist`（$p \in [0,1]$ 时 `p * μ + (1 - p) * ν` 为合法 `FinDist`）
     - `noncomputable def marginalFst / marginalSnd`
     - `def IsIndependentProduct {α β} [Fintype α] [Fintype β] (μ : FinDist (α × β)) : Prop := μ = prodDist (marginalFst μ) (marginalSnd μ)`
     - `noncomputable def corrCoinJointDist : FinDist (Bool × Bool)`
     - `theorem corrJointNotIndependentProduct : ¬ IsIndependentProduct corrCoinJointDist`
     - `theorem corrJointTvToProductEqHalf`（精确 TV $= 1/2$）
     - `theorem tensorKernelPreservesIndependence`（`pushKernel (tensorKernel K₁ K₂) (prodDist μ₁ μ₂) = prodDist (pushKernel K₁ μ₁) (pushKernel K₂ μ₂)`）
  2. **Section 2（可判定精确有理子片 `F5` 同态可靠定理）**：
     - `structure RatFinDist (n : Nat)`（`w : Fin n → Rat`, `nonneg`, `sumEqOne`）
     - `def RatFinKernel (m n : Nat) := Fin m → RatFinDist n`
     - `noncomputable def ratToRealDist : RatFinDist n → FinDist (Fin n)`
     - `def ratPushKernel`, `def ratProdDist`, `def ratTensorKernel`, `def ratTvDist`
     - `theorem ratPushKernelSound`、`theorem ratProdDistSound`、`theorem ratTvDistSound`
     - `def checkRatIndependent : RatFinDist (m * n) → Bool` 与 `theorem ratIndependentCheckIff`
     - `def checkRatEpsQuotient` 与 `theorem ratEpsQuotientCheckSound`（对接 `QuantitativeLift.epsQuotientTStepTvBound`！）
     - `def checkRatSupermartingale` 与 `theorem ratSupermartingaleCheckSound`（对接 `QuantitativeLift.epsQuotientVilleReserveBridge`！）

#### 模块三：`wen/proofs/Wen4TraceSoundness.lean`（独立 `import Init` · **`0` 公理 `[]`** · 隔离于 `formal/Dao/Core/` 之外）
- **定位**：承接 `wen/proofs/SeedMachineSoundness.lean` 的纯净隔离模式，形式化证明文 4.0 活体信息态 $\mathcal{I}$、逐字转移 $\mathcal{T}_g$ 与实时差分流 $\Delta_g$ 的操作语义可靠性，零污染核心本体目录。
- **精确声明清单**：
  - `inductive GlyphOp`（完整枚举 `05` 26 核心算子 + 4 壁）
  - `inductive InfoSig`（`eqFiber | mergeFiber | splitRefine | branchSum | glueAtlas | faultObs | openLocus`）
  - `structure LiveInfoState`（13 维离散可计算抽象态）、`structure GlyphDelta`
  - `def stepGlyph : GlyphOp → LiveInfoState → LiveInfoState × GlyphDelta`
  - `def runGlyphSeq : List GlyphOp → LiveInfoState → LiveInfoState × List GlyphDelta`
  - `theorem runGlyphSeqNil`、`theorem runGlyphSeqAppend`（整篇即算子复合的严格结合律与同态性）
  - `theorem stepGlyphReplayExact`（`applyDelta s (stepGlyph g s).2 = (stepGlyph g s).1`，零丢失实时重建保证）
  - `theorem taintMonotoneOnActivePath`（非回滚、非证停升格步保持 $\mathcal{G}$ 单调不降）
  - `theorem linRollbackRestoresSnapshot`（`临` 沙箱退出精确复原状态与污染格）
  - `theorem retireWitnessNoFalseContradiction`（`退` 更新历史见证账本永不注入 `谬`）
  - `theorem quoteStratumStrictLtEnforced`（`述` 严守 $v < n$，拦截一切同层/逆层自指）。

---

### 4.3 Phase-1 强制验收门禁（全部必须 100% 绿灯才准合入）

| 门禁编号 | 检查命令 / 目标 | 通过硬标准 |
|:---:|---|---|
| **G1 · 架构与洁净度** | `python3 formal/scripts/check_architecture.py` | `0` 越层导入、`0` 禁用波次词、`0` 短下划线前缀、`0` `Dao.Analysis` 领域词泄漏、`THEWAY.md` `0` `.lean`/`Dao.` 引用 |
| **G2 · 核心零公理隔离编译** | `cd formal/core-isolated && lake build` | `Dao.Core.CoproductAndCovering` 纯 `Init`-only 零警告编过，无任何 Mathlib 依赖 |
| **G3 · 全量形式主干与公理清扫** | `cd formal && lake build && lake test` | 全量编过；`Dao.Test.Axioms` 清扫报告 Rank-0 全部常量严格 `[]`（含 `coproductNotDefinableFromNegAndProd` 等新定理），Rank-1 `RationalStochasticSlice` 仅用 $\le$ 标准 3 公理 `[propext, Classical.choice, Quot.sound]` |
| **G4 · 操作语义零公理独立核验** | `lean -DwarningAsError=true wen/proofs/Wen4TraceSoundness.lean` | 零警告通过，且所有主定理 `#print axioms` 输出严格为 `[]` |
| **G5 · `F5` 与 `daoli-seed` 跨内核对齐** | `cargo test -p daoli-seed` + `daoli-seed-wasm` 零浮点检查 | `canon_version` 升级至 `"05-wen4-first-principles"`；`F5` 精确 `BigRat` 测试全过（含 `corrCoinJointDist` TV $= 1/2$ 见证）；WASM `0` 外部导入、`0` 浮点指令 |

---

## 5. 与其余三轨的精确接口契约（供总整合直接对接）

- **对第二篇（`02-wen4-classical-medium-and-narrative-history.md`）**：
  - 锁定 `05` 终极词典 26+4 单字无碰撞表（正式启用 **`极、映、述、闭蕴、分、覆、混、并、用、运、临、退`**，保留 **`域`/`群`** 分立，退役 **`略`**、停用旧原子义 **`化/称/迭`**）；
  - 写史与叙事 5 篇全息基准文的逐字 $\Delta_k$ 追踪严格按 §1.2 的 7 态签名（`≡ / ▼ / ▲ / ⊕ / ⋈ / ⚡ / ◇`）与 4 位污染格（`理·验·愿·闻·运`）标注。
- **对第三篇（`03-better-than-lean-proof-and-turing-architecture.md`）**：
  - 证明目标栈 $\mathcal{V}$、`极` vs `运` 分轨、安全桥 A（有限步轨迹反射）与安全桥 B（良基秩升格 `运 → 用`）、Wall-4 严格分层 `述[v < n]` 及 `F5` 精确有理求解片段直接作为 `daoli-wen4-goal` / `daoli-wen4-elab` 与自举编译器的形式化规格。
- **对第四篇（`04-realtime-info-flow-capture-and-workbench.md`）**：
  - §1.1 的 13 维状态 $\mathcal{I}$ 与 §1.2 的差分结构 $\Delta_g$（含 `applyDelta` 精确重建律与 `first_unreasonable_idx` 首谬定址律）即为持久化 Hash-Consed DAG `GlyphTransition` 的数学原型；
  - §2.4 审计表及 `RADICAL-OPERATOR-SYSTEM.zh.md` §5.2 四条边界构成前端部首只读悬停镜（含 `覆` 之 `襾`、`映` 之 `日`、`并` 之古 `从二立`、`有` 之 `肉`、`理` 之 `玉` 等隶变分流规则）的唯一真源。
