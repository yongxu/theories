# 极小种子 → 生长压缩树：理想《文》第一性原理重构蓝图

> **定位与机器事实源（SSOT）：** 本蓝图系统阐明如何把当前《文 4.0》从“拟古文言语法解析器 + 混合内置原语栈”，重构为一套**表示无关（Representation-Agnostic）的最优世界压缩 DAG（生长压缩树）**；并从第一性原理同时打通 **B（前形式本体张力）→ A（绝对不可约 `3+1` 构造内核）**，沿着严格无环的 **7 级依赖梯（`Tier 0 → Tier 6`）**，零黑盒地长出 `数 → 量（Value）→ 四律 → 子/蕴/临 → 生生不息 → 智能与压缩律`。
>
> - **机器 DAG 注册表（SSOT）：** [`compression_tree_v1.json`](../../../wen/spec/compression_tree_v1.json)（33 节点 `Tier 0 → Tier 6` 全量无环结构、双射句柄、`lean_anchors` 与 `mdl_stats` 实测数据）
> - **零依赖静态核验器：** [`verify_compression_tree.py`](../../../wen/spec/verify_compression_tree.py)（在 `PYTHONDONTWRITEBYTECODE=1 python3 -B -O` 下运行无裸 `assert`）
> - **已合龙并行交付件（Track A / Track B）：**
>   - **Track A（`Wen-Core` 空白核表示无关引擎与双射皮肤）：** [`daoli-wen-core`](../../../wen/crates/daoli-wen-core/Cargo.toml)、[`wen/wen-core/`](../../../wen/wen-core/00_c0_bootstrap.wenc)（`00..04` 五个 `.wenc` 模块；`6/6` Gate 验收全通、`435` 条纯 `S1` 定理（含 `tier6_full_spine_master` 与 `C2-FIREWALL` 的两条边界定理）整库导出 0 公理 Lean 4 并通过 `lean -DwarningAsError=true` + `2` 条引用壁样的 `S2/S3` 标本律（`C2-FIREWALL` 的 fail-closed 标本，非结果）+ `24` 个凝结契约 `[模内已证]` + `[实测]`（`13` 挣得、`3` 终端、`8` 被引而未挣得，照实报告），全部 `437` 条定理经外置 [`skin_map.json`](../../../wen/wen-core/skin_map.json) 纯单语往返证书逐字节同一，`3` 道 `立封` 不透明屏障（`C1-INT-RAT` 的封量与 `C2-FIREWALL` 的两枚壁样），Rust + 零导入 WASM + Lean 4 三核门 [`test_wen_core_3kernel.mjs`](../../../wen/tests/test_wen_core_3kernel.mjs) 复核同一 `00..04` 工作区，契约依赖与本 DAG 祖先序一致，且契约的书写次序本身是本 DAG 的拓扑序（`gate6` 检查）；**`Tier 1–5` 全部 `24` 个 `0`-ax 节点已在 `Wen-Core` 内立契并实测**（尚未移植的定律见 §6.2），`C4-YUAN`（`【立】` `S3`）与 `C5-CONT-BRIDGE`（`[条件]` `3`-ax `归图`）按设计留在纯 `S1` 之外）
>   - **Track B（因果压缩与学习桥 Lean 形式化）：** [`CausalCompression.lean`](../../../formal/Dao/Core/CausalCompression.lean)（`0`-ax `Init`-only，4 剃刀 + 5 母定理）、[`CompressionBridge.lean`](../../../formal/Dao/Learning/CompressionBridge.lean)（Rank 2 神经网络学习桥 `[模内已证]`）
>
> **认识论地板（依 [`AGENTS.md`](../../../AGENTS.md) 规则 1、2、4）：** 全文严格标注每条判断的真实地位——**`[模内已证]`**（Lean 4 或 `daoli-kernel-v2` 机器核验，明注零公理或 Mathlib 3 公理）、**`[实测]`**、**`[条件]`**、**`[论证]`**、**`[开放]`** 与 **`【立】`**（[`THEWAY.md`](../../../THEWAY.md) 公开规范立场）。**诚实是地板，不是目标。**

---

## 导言：定位、核心判准与仓内诚实基线

### 1. 理想《文》是什么？
我们寻找的《文》，不是古人使用过的自然文言，也不是一套固定死的词典。它的真实本体是一张**随世界因果展开而生长的、表示无关的最优压缩有向无环图（Core Compression DAG）**：
- **压缩点（Compression Point）才是实体**：图上的每个节点是一条经过构造并自证接口的跨尺度规律或结构枢纽。
- **字词只是指针句柄（Handle）**：单字汉字（如 `数`、`量`、`境`、`蕴`、`子`、`和`）、极简英文词或数学记号，只是贴在同一个压缩点上的**双射可换标签（α-invariant skin）**——把所有中文标签双射置换成英文，底下的构造、依赖与证明 100% 不变。

### 2. 三步凝结律：什么才有资格“变成一个新字”？
在《文》里，一个概念不是因为好听或常见就单占一个字位，而是必须走完三步闭环：
1. **零黑盒构造（Zero-Blackbox Genesis）**：只能由低层已凝结节点构造出来，绝不从宿主编程语言（Rust/Python）或外部常识词典偷渡语义；
2. **凝结自证接口（Self-Proved Interface）**：必须在核心内真证出它所承诺的泛性质、不变量或代数公理（例如：只有当自己构造出来的 `自然数` 被证成满足 `量` 的全部公理时，它才真正“变成”一个合法的 `value / 量`）；
3. **压缩增益与复用（MDL Coalescence）**：封成节点后，上层无需再重复展开其内部构造细节，带来显著的描述长度下降与跨领域扇入复用。

这在信息论上是最小描述长度（MDL）凝结，在我们的本体论里恰好就是 **`闭蕴成象 → 涌现之子`**。**“造一个新字”与“涌现一个活单元 `子`”是同一枚构造规律的两面。** `[论证]`

### 3. 仓内现状的诚实基线（直接核对源码）
在设计重构蓝图前，先把今天仓库里真正落地与尚未打通的边界摊开：
- **100% 已真证的主干（Lean 4）**：[`Dao.Core`](../../../formal/Dao/Core.lean) 全部模块、[`RelationalGenesis.lean`](../../../formal/Dao/Learning/RelationalGenesis.lean) 与 [`Dao.Alignment.CoAlignment`](../../../formal/Dao/Alignment/CoAlignment.lean) 均为 **`0` 公理（仅 `Init`）** 机器核验通过；[`Dao.Analysis`](../../../formal/Dao/Analysis.lean) 及连续学习/对齐模块在标准 Mathlib `3` 公理下核验通过。
- **100% 真实的 0 公理微核（Rust/WASM）**：[`daoli-kernel-v2`](../../../wen/crates/daoli-kernel-v2/src/term.rs) 与 [`env.rs`](../../../wen/crates/daoli-kernel-v2/src/env.rs) 已经是一套货真价实的 `0` 公理 `μCIC + Quote(述) + WallTaint(格) + PrecondHeader` 校验器；[`tactic_engine.rs`](../../../wen/crates/daoli-wen4-elab/src/tactic_engine.rs) 已能让如 [`25_dep_tactics_list_tree_induction.wen4`](../../../wen/tests/wen4_corpus/25_dep_tactics_list_tree_induction.wen4) 与 [`26_dep_tactics_logic_cut_cases.wen4`](../../../wen/tests/wen4_corpus/26_dep_tactics_logic_cut_cases.wen4) 走通真实依赖类型归纳证明。
- **传统 `wen4` 栈还卡住的两处真缺口（绝不粉饰）**：
  1. **内置黑盒预装**：[`prelude.rs`](../../../wen/crates/daoli-wen4-elab/src/prelude.rs) 在 Rust 外壳里预装了 `Bool`、`Nat`、`DLe`、`Rat` 等类型与引理，尚未交还给《文》源文件自身从极小种子白手构造；
  2. **古文壳拖慢通用证明器，导致骨架退化**：[`elab.rs`](../../../wen/crates/daoli-wen4-elab/src/elab.rs#L4119) 在处理 [`文理四律.wen4`](../../../wen/wen4-li/文理四律.wen4)、[`文理子蕴.wen4`](../../../wen/wen4-li/文理子蕴.wen4)、[`归约保义.wen4`](../../../wen/wen4-meta/归约保义.wen4) 等多态高阶/记录投影定理时，大量退回到 [`build_relational_skeleton_ty_and_proof`](../../../wen/crates/daoli-wen4-elab/src/elab.rs#L7165-L7260)——把命题压成恒真连接词骨架（如 `(P <-> Q) -> (P <-> Q)`），再用恒等函项过核。

**本蓝图的使命，就是从最底层的 `B → A` 重立骨架，让《文》卸掉古文虚词包袱与 Rust 黑盒拐杖，走通一条干干净净的自证生长之路。**

---

## 第一部分 · 寻底（`B → A`）：从前形式母张力到不可约 `3 + 1` 最底核

### 1.1 `L_{-1}` 前形式母张力（`B` · 一元出发点） `[论证]` + `[开放]`

在任何语法、数字与公理出现之前，复杂适应系统与宇宙展开只有一道原初张力（即总纲所称 **`一动`** 的两面）：

> **流变展开（Unfolding · 关联贯通、生成变化） $\;\longleftrightarrow\;$ 有限立界（Distinction · 切分划界、驻留成象）**

为什么既不能只有“无边界的混一”，也不能只有“无关联的碎裂”？我们自己在零公理内核里已经给出了两端的冷硬反例 `[模内已证]`：
- **纯无边界混一（退化单点 / `const`）**：所有态塌成同一个点，信息熵与因果杠杆均为零，无法区分彼此，无规律可压缩；
- **纯无关联乱序（加密混沌 `scramblingBitCubeWitness`）**：在 [`Dao.Core.AdaptiveHorizons`](../../../formal/Dao/Core/AdaptiveHorizons.lean) 里，`cryptographicChaosForbidsQuotient` 与 `nflOffSampleInvolutionWall` 证明：一旦微观动力学把所有观察切片彻底打散，任何有限宏观商空间都不存在，任何局部样本都零可压缩性；
- **唯中间窄廊才有“活的压缩”**：[`Dao.Core.ImpermanentBecoming`](../../../formal/Dao/Core/ImpermanentBecoming.lean) 中的 `livingImpermanenceCorridorWitness` 刻画了夹在“绝对死僵（`恒僵`）”与“纯随机乱序（`纯乱`）”之间的窄廊——**既有局部可保持的边界（区分），又有跨边界的关系迁移（展开）**。这正是“世界为什么可压缩”的前形式起点。

### 1.2 从 `B` 投影到 `A`：为何“区分 + 展开”必然投影为 `3 + 1` 最底核？ `[论证]` + `[模内已证]`

把前形式张力 `立界 × 展开` 落到可由机器零公理核验的构造形式底座上，我们会发现一个令人惊喜的收缩：**连“5–6 个基础原语”（`Sort / Π / Σ / μ-ν / Eq / ¬`）其实还可以继续向下压扁——一直压到恰好 `3` 个不可约构造内核机制 + `1` 个不可约外部认识论隔离壳（记作 `3 + 1` 绝对底核）**，而这 `3 + 1` 个机制，恰好与 [`daoli-kernel-v2`](../../../wen/crates/daoli-kernel-v2/src/term.rs) 的底层数据结构一一严丝合缝。

```mermaid
flowchart TB
  L_NEG1["L₋₁ 前形式母张力: 展开(流变贯通) ↔ 立界(有限切分)"]
  L_NEG1 -->|"承载区分域 + 阻断同层自指"| K0_SORT["K0-SORT: 宇宙分层 Sort u & 严序述 Quote(v < n)"]
  L_NEG1 -->|"展开为依赖态射与抽象应用"| K0_PI["K0-PI: 依赖函数 Π / λ / App / Let"]
  L_NEG1 -->|"有界生成与枝分归纳基底"| K0_IND["K0-IND: 严格正归纳族 Ind / Rec"]
  L_NEG1 -->|"有限主体无法从纯推理自封真伪与善恶"| K0_WALL["K0-WALL: 四壁正交护栏 WallTaint(理·验·愿·闻·运) + PrecondHeader"]
```

这 `3 + 1` 个底层机制的数学本质如下：

1. **`K0-SORT` · 宇宙分层与跨层引用（`Sort u` + `述: v < n`）**
   - **来自何处**：“立界”首先把**世界载体/对象（`Type u = Sort (u+1)`）**与**关于对象的判断/证明（`Prop = Sort 0`）**区分开来；而当一个系统要把“判断与证明本身”也当成对象来讨论时，Lawvere 笛卡尔对角化（[`Dao.Core.Openness`](../../../formal/Dao/Core/Openness.lean) `gapUnsaid`）和 Girard 悖论强制要求层级必须严格递增（`v < n`）。
   - **对应硬件**：[`Term::Sort(Level)`](../../../wen/crates/daoli-kernel-v2/src/term.rs#L61) 与 [`Term::Quote { meta_stratum, target_stratum, .. }`](../../../wen/crates/daoli-kernel-v2/src/term.rs#L82-L86)。

2. **`K0-PI` · 依赖函数与局域绑定（`Π / λ / App / Let`）**
   - **来自何处**：“展开”在单步里就是态射 `A → B`；当目标域本身依赖前提或情境状态 `x : A` 时，自然推广为**依赖积 `Π (x : A), B x`**。
   - **一刀吞并五件表层词**：它同时就是静态映射（`映`）、全称量化（`凡`）、条件蕴涵（`若…则`）、函数抽象（`λ`）与施用（`App`）——无需单独给 `者` 或 `投` 设原语。

3. **`K0-IND` · 严格正归纳族（`Ind / Rec`）**
   - **来自何处**：一切离散分枝、构造配对、等同见证与良基有穷展开，本质上都是“按构造规则生成最小闭合族”。只要底层提供**严格正归纳定义与消除器（`InductiveInputV2`）**，加上 `Sort 0` 的非直谓性（impredicativity），下面 `7` 个看似独立的“原语”**全部自动退化为 `K0-IND` 的特例**：
     - **`⊥`（`False`）** = `0` 个构造子的归纳族；于是 **`非 P`（`¬P`）直接定义为 `P → ⊥`**，零单独原语！
     - **`⊤`（`Unit / True`）** = `1` 个无参构造子的归纳族；
     - **`然否`（`Bool`）** = `2` 个无参构造子的归纳族（`1 + 1`）；
     - **`分`（`A + B / P ∨ Q`）** = `2` 个单参构造子的参数化归纳族（注：[`CoproductAndCovering.lean`](../../../formal/Dao/Core/CoproductAndCovering.lean) 已用 `HeytingFive` 证出 `分` 不能由 `{⊥, ⊤, ∧, →, ¬}` 定义，但**`K0-IND` 统一生成了 `分` 与 `合` 双方**！）；
     - **`合 / 有`（`Σ (x:A), B x` / `A × B` / `∃ x, P x`）** = `1` 个多参构造子的归纳族；
     - **`同`（`Eq A x y`）** = `1` 个索引构造子 `refl` 的归纳族（等价于 Lawvere 对角左伴随 $\Sigma_\Delta(\top)$）；
     - **`数`（`Nat`）、`表`（`List`）、`树`（`Tree`）、`轨`（`Trace`）、`可达`（`Acc`）、`不逾`（`DLe`）** = 带递归参数的归纳族；
     - **惊人的减法——连 `Gfp`（`极_ν`，最大不动点）都不需要单独的余归纳内核原语！** 在 [`Persistence.lean`](../../../formal/Dao/Core/Persistence.lean) 中，`Gfp F x := ∃ K : S → Prop, (∀ y, K y → F K y) ∧ K x` 是直接用 **`K0-SORT(Prop) + K0-PI + K0-IND(Exists/And)`** 零公理构造出来的！

4. **`K0-WALL` · 外部四壁正交格与开放条件头（`WallTaint` + `PrecondHeader`）**
   - **为什么无法从前 3 个逻辑机制里推导出来？** 因为纯构造类型论内部没有“有限观测经验”、“非强迫规范价值”、“外来未经核传闻”和“可能不停机的一般计算”的概念。
   - **硬件落地**：[`WallTaint`](../../../wen/crates/daoli-seed/src/canon.rs#L75-L81) 四比特正交并半格（`理` 纯底 vs `验 [S2] / 愿 [S3] / 闻 [U] / 运 [Eff]`）以及只能经核检 `RankProof` 才放行的 [`RankProof`](../../../wen/crates/daoli-kernel-v2/src/env.rs#L27-L37)（`运 → 用`）。

### 1.3 不可约性反证：为什么不能再少于 `3 + 1`？ `[论证]` + `[模内已证]`

| 试图删去哪一根 | 立刻塌成什么病态 | 依据与见证 |
| :--- | :--- | :--- |
| 删 **`K0-SORT`**（变成无类型 $\lambda$ / SKI） | 出现不动点自指悖论 $Y (\neg)$，一切命题皆可证（`悖`） | Curry 悖论 / 无层阶同格对角自指 |
| 删 **`K0-PI`**（只剩静态代数和） | 无法表达依赖上下文的条件转化、高阶映射与全称量化 | 无法写出状态转移函子或泛性质 |
| 删 **`K0-IND`**（退化为纯 System F 多态 $\lambda$ 演算） | Church 编码无法证明归纳原理与 Peano 第三公理 `0 ≠ succ n`，也就造不出真正的 `数` 与 `分` | 构造类型论标准边界（`HeytingFive` 分离亦见于 [`CoproductAndCovering.lean`](../../../formal/Dao/Core/CoproductAndCovering.lean)） |
| 删 **`K0-WALL`**（纯裸类型论） | 有限样本 `验` 冒充永恒安全、价值偏好 `愿` 冒充物理定理、无穷死循环 `运` 借 `⊥` 搞假证明 | [`Boundaries.lean`](../../../formal/Dao/Core/Boundaries.lean)（`验 ⊭`、`独 ⊭`）与停机壁垒 |

> **诚实边界 `[开放]`：** 以上 `3 + 1` 极小性是在**构造性依赖类型论 / 纤维超教义（`μCIC`）**范式内的结论。至于现实物理世界中的“时空局域性、量子非对易性以及逻辑区分本身”是否还能从一个更深的前几何物理底座涌现，依然属于真正的基础科学 **`[开放]`** 问题。

---

## 第二部分 · 种子层减法审计：解剖现有 [`wen4_canon_05.json`](../../../wen/spec/wen4_canon_05.json) 全量算子

现有 `05-wen4-first-principles` 正典把 **底核机制、已构造数学对象、物理/数值切片、以及中文表面组合子** 混排在同一个平面里。按第一性原理重新分层审计如下：

### Group A · 真正的 `Tier 0` 不可约内核机制（`3 + 1`）

| 现正典符号 | 现分类 | 新归属 | 裁定理由 |
| :--- | :--- | :--- | :--- |
| **`域`** (`Sort u`) · **`述`** (`Quote_{v<n}`) | `L0` | **`K0-SORT`** | 载体宇宙分层与严格跨层引用，`v < n` 阻断自指。`域` 是 `Sort u` 载体的表层词 |
| **`映`** (`f:X→Y`) · **`凡`** (`Π / ∀`) | `L0` | **`K0-PI`** | 依赖积同时覆盖静态态射与全称量化，合为同一内核构造 |
| **`合 / 有 / 分 / 同 / 极_μ`** | `L0` | **`K0-IND`** | 全部由单一严格正归纳机制统一生成，无需分别写死为多套独立内核规则 |
| **`理 / 验 / 愿 / 闻 / 运`** | `格` 四壁 | **`K0-WALL`** | 不可约认识论与停机隔离半格，硬锁 `验 ⊭`、`独 ⊭`、`闻不入理`、`运` 隔离 |

### Group B · 从旧 `L0` 下放为“在《文》内构造出的压缩点”（`Tier 1–3`）

| 现 `L0` 符号 | 新归属 | 如何从 `Tier 0` 零黑盒构造出来？ |
| :--- | :--- | :--- |
| **`非`** (`~P`) | **`Tier 1`** (`C1-LOGIC`) | `K0-IND` 构造空类型 `⊥`，再由 `K0-PI` 定义 `P → ⊥`，零独立原语 |
| **`极_ν`** (`Gfp`) | **`Tier 2`** (`C2-PERSIST`) | 在 `Sort 0` 上由 `∃ K, (∀ y, K y → F K y) ∧ K x` 构造，零独立余归纳原语 |
| **`量`** (`OrderedScale`) + `(零, 益, 不逾, 一)` | **`Tier 1`** (`C1-SCALE`) | 用 `Σ` 构造带公理包的结构体（载体 + 零 + 加法 + 预序 + 单位 `一`），并由 `自然数` 自证实例化 |
| **`境`** (`p : S → B`) + **`蕴`** | **`Tier 2`** (`C2-HORIZON`) | 任意 `K0-PI` 映射 `p : S → B` 自动诱导出核等价 `p s₁ = p s₂` 与原像纤维 `Σ s, p s = b`（即 `蕴`） |
| **`动`** (`T : S → S` / `R : S → S → Prop`) | **`Tier 2`** (`C2-UNFOLD`) | `S → S → Prop` 关系及其自反传递闭包 `Trace`（`K0-IND`） |
| **`施`** (`do(a)`) | **`Tier 2`** (`C2-SURGERY`) | 带通道映射与写足迹隔离谓词 `¬ CausalScope i j` 的结构化算子记录 |
| **`覆`** (`CoverSite`) | **`Tier 2`** (`C2-COVER`) | 局部贴片族、相容条件与余锥粘合结构（[`CoproductAndCovering.lean`](../../../formal/Dao/Core/CoproductAndCovering.lean)） |

### Group C · 特定数值/物理切片压缩点（驻留 `Tier 1.5 / 2.5` 或显式 `归图` 桥，绝不进 `Tier 0`）

| 现正典符号 | 新归属 | 真实地位拆分 |
| :--- | :--- | :--- |
| **`先 · 隔 · 互饲`** | **`Tier 2`** (`C2-POSET`) | 100% 零公理构造于偏序与有理小增益之上（[`CausalPosetAndFeedback.lean`](../../../formal/Dao/Core/CausalPosetAndFeedback.lean)），属标准 `Tier 2` 异步因果压缩点 |
| **`混 · 并`**（`F5`） | **`Tier 1.5` + `归图`** | 有限有理单形混合与张量积在 `C1-INT-RAT` 上 **0 公理完全可构**；与测度论实值 KL/Pinsker 的等度对齐通过 `归图` 接 [`RationalStochasticSlice.lean`](../../../formal/Dao/Analysis/RationalStochasticSlice.lean) |
| **`导 · 夹 · 逼 · 指 · 取对`**（`F7`） | **`Tier 1.5` + `归图`** | 代数对偶环 `导`（[`DifferentialRing.lean`](../../../formal/Dao/Core/DifferentialRing.lean)）与有理区间 `夹/逼` 为 **0 公理纯构造**；超越函数 `指 (e^x)` / `取对 (ln y)` 严格有理界接 [`RationalIntervalSlice.lean`](../../../formal/Dao/Analysis/RationalIntervalSlice.lean) |
| **`对易 · 扰测 · 换位 · 序守 · 溯复`**（`F6`） | **`Tier 2.5` + `归图`** | 基于 `C1-INT-RAT` 的 4 元扩域 `ℚ(√2, i)` 有限矩阵代数可纯构造；无限维 Hilbert 空间/量子信息定理通过 `归图` 接 [`QuantumExactSlice.lean`](../../../formal/Dao/Analysis/QuantumExactSlice.lean) |

### Group D · 表面语法皮肤 vs 内生高阶压缩点（彻底剥离“古文解析税”）

- **剥离到 `Tier 6` 表面投影皮肤（不入 Core DAG）**：`所 · 者 · 使/令 · 以 · 于 · 其 · 倒装`（以及词法糖 `且/或/若…则`）。它们是“如何用优雅无括号古典文言把 Core DAG 念出来”的**双射表面组合子（中文皮肤）**；换用极简英文皮肤（`such_that`, `who`, `cause`, `via`, `at`, `it`），底层节点零变化。
- **保留为真高阶构造/机制的节点**：
  - `用` = 内核原生的 `RankProof` 升格门控（`Tier 0/2`）；
  - `循` = `Ind.rec`（证明内良基归纳）与 `Exec` 有界循环（`Tier 0`）；
  - `临` = `Tier 3` 涌现大 `子` 的有界低耗反事实沙箱；
  - `退` = `Tier 3` 只增纪年退场账本；
  - `喻` = `Tier 3` 带双账本 `(契, 裂蕴, 量容)` 的松弛函子；
  - `开维` = `Tier 4` 三票跨阶升维协议（`StageOpenCert`）；
  - 六裁决 `定 · 闭 · 缺 · 悖 · 退 · 逾` = 纤维求解器与 `PrecondNode` 对话界面输出标签。

---

## 第三部分 · 七级生长压缩树（`Tier 0 → Tier 6`）全景依赖图与规格卡

> 以下 33 节点结构、前驱有向边与 `zh_handle ↔ en_handle` 双射映射均以 [`compression_tree_v1.json`](../../../wen/spec/compression_tree_v1.json) 为机器单一事实源（SSOT）。

### 3.1 全景无环依赖图（`L_{-1} → Tier 0 → Tier 6`）

```mermaid
flowchart TD
  L_NEG1["L₋₁: 展开 ↔ 立界"] --> T0["Tier 0 · 3+1 极小种子 (K0-SORT · K0-PI · K0-IND · K0-WALL)"]

  T0 --> C1_LOG["C1-LOGIC: ⊥/⊤/然否/非/分/合/有/同"]
  C1_LOG --> C1_NAT["C1-NAT: 数 (Peano 零/继 · 算术 · 不逾)"]
  C1_NAT --> C1_SCALE["C1-SCALE: 量 (OrderedScale + 单位一 · 数自证入量)"]
  C1_SCALE --> C1_RAT["C1-INT-RAT: 整/有理数/二进区间"]

  C1_LOG --> C2_UNF["C2-UNFOLD: 动 (Process/Trace/Box/Closed)"]
  C1_NAT --> C2_UNF
  C1_LOG --> C2_HOR["C2-HORIZON: 境/蕴/裂蕴 (FiberSplit)"]
  C2_UNF --> C2_HOR
  C2_HOR --> C2_SURG["C2-SURGERY: 施 (写隔离干预)"]
  C2_HOR --> C2_ISO["C2-ISO: 归·契·属 (第一同构与迁律)"]
  C2_SURG --> C2_ISO
  C2_PER --> C2_ISO
  C1_SCALE --> C2_PER["C2-PERSIST: 极/守耗 (Gfp/Lfp/CutAt)"]
  C2_UNF --> C2_PER
  C2_HOR --> C2_PER
  C1_SCALE --> C2_COV["C2-COVER: 覆/环贯/环戾/反排序/鸽笼"]
  C2_HOR --> C2_COV
  C2_PER --> C2_COV
  C2_PER --> C2_POSET["C2-POSET: 先/隔/互饲 (类空与小增益)"]
  C1_SCALE --> C2_POSET
  C2_HOR --> C2_OPEN["C2-OPEN: 展 (Lawvere 对角/OpenLocus)"]
  C2_HOR --> C2_FW["C2-FIREWALL: 二不推 (验 ⊭ · 独 ⊭)"]
  T0 --> C2_FW

  C2_PER --> C3_ZI["C3-ZI: 子 (五判准活单元 · 自相似嵌套)"]
  C2_COV --> C3_ZI
  C2_ISO --> C3_ZI
  C3_ZI --> C3_LIN["C3-LIN: 临 (P2×P3 界内生反事实沙箱)"]
  C2_OPEN --> C3_LIN
  C2_HOR --> C3_MING["C3-MING-YU: 名/喻 (α-不变量名 & 双账松弛函子)"]
  C3_ZI --> C3_MING
  C2_PER --> C3_TUI["C3-TUI: 退 (时序退场 · 纪年不生假悖)"]
  C2_HOR --> C3_TUI

  C3_ZI --> C4_DB["C4-DBLIND: 双盲 (蕴_世 × 蕴_心)"]
  C2_OPEN --> C4_DB
  C4_DB --> C4_HE["C4-HE: 和 vs 齐同 (复调互镜 · 带牙护界)"]
  C2_COV --> C4_HE
  C4_HE --> C4_KW["C4-KAIWEI: 开维 (三票开放升维)"]
  C2_OPEN --> C4_KW
  C2_FW --> C4_YUAN["C4-YUAN: 愿 【立】 (THEWAY.md 自由承担)"]

  C2_HOR --> C5_AC["C5-ATTN-COMP: 注/缩 (切面交集 · 容迫压缩)"]
  C2_COV --> C5_AC
  C4_KW --> C5_AC
  C1_RAT --> C5_AC
  C5_AC --> C5_AD["C5-ADAPT: 适/局组 (局组破指数墙 · 轨道降维)"]
  C2_ISO --> C5_AD
  C5_AD --> C5_ORG["C5-ORGANS: 神经机官 (RelationalGenesis 0-ax)"]
  C3_ZI --> C5_ORG
  C4_HE --> C5_ORG
  C4_HE --> C5_COAL["C5-COALIGN: 敞镜/三难 (CoAlignment 0-ax)"]
  C3_LIN --> C5_COAL
  C3_TUI --> C5_COAL
  C1_RAT --> C5_BR["C5-CONT-BRIDGE: 连续分析桥 [归图] (Mathlib 3-ax)"]
  C5_ORG --> C5_BR

  C5_ORG --> C6_CO["C6-COALESCE: 凝结入树与向下折叠协议"]
  C2_OPEN --> C6_CO
  C5_COAL --> C6_SYM["C6-SYMBIOSIS: 神经提案 × 《文》因果沙箱共生"]
  C3_LIN --> C6_SYM
  T0 --> C6_SKIN["C6-SKIN: Core DAG ↔ 单字《文》 ↔ 极简英文双射皮肤"]
  C3_MING --> C6_SKIN
```

### 3.2 `Tier 0` · 极小种子（4 个内核机制）

| ID + 双射标签 | 前驱 | 零黑盒构造 | 凝结自证接口 | 压缩增益 | 现状诚实锚点 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`K0-SORT`**<br>`文`: 域阶/述<br>`EN`: `Sort/Quote`<br>`Math`: `Sort u`, `Quote_{v<n}` | `L_{-1}` | 内核内置宇宙层级序列 `Sort 0 (Prop), Sort 1 (Type 0), ...` 与严格分层引用项 `Quote(v < n)` | 类型检查器强制层级无环 `level_leq` 与 `target_stratum < meta_stratum` | 以 1 条宇宙规律防止一切同层自指悖论，同时提供通用跨层元理论接口 | `daoli-kernel-v2` ([`term.rs`](../../../wen/crates/daoli-kernel-v2/src/term.rs#L61-L86), [`level.rs`](../../../wen/crates/daoli-kernel-v2/src/level.rs))；`[模内已证]` |
| **`K0-PI`**<br>`文`: 凡/映<br>`EN`: `Pi/Fun`<br>`Math`: `Π(x:A), B x` | `L_{-1}` | 依赖函数类型、λ 抽象、应用与局部 `Let` 绑定 + 归约转换规则（$\beta/\zeta/\delta$） | 归约合流、类型保持、替代引理（内核判定 `is_def_eq_with_ctx`） | 单一原语吞并态射 `映`、全称 `凡`、条件 `→`、抽象 `λ` 与施用 `App` | `daoli-kernel-v2` ([`check.rs`](../../../wen/crates/daoli-kernel-v2/src/check.rs))；[`归约保义.wen4`](../../../wen/wen4-meta/归约保义.wen4) 暂仍部分 `骨架占位` |
| **`K0-IND`**<br>`文`: 归族<br>`EN`: `Ind/Rec`<br>`Math`: Strict-pos Inductive | `L_{-1}` | 声明严格正归纳族与构造子，内核自动生成归纳/分支消除器 `Rec`（单核大消去遵循 subsingleton 门禁） | 严格正性校验 + 归约律 `ι`-reduction + 无交造子分离（构造子不等） | 统一生成逻辑联结词、余积 `分`、依和 `合/有`、等式 `同`、以及 `数` 与所有树表 | `daoli-kernel-v2` ([`env.rs`](../../../wen/crates/daoli-kernel-v2/src/env.rs))；[`25_dep_tactics_list_tree_induction.wen4`](../../../wen/tests/wen4_corpus/25_dep_tactics_list_tree_induction.wen4) `[模内已证]` |
| **`K0-WALL`**<br>`文`: 格壁<br>`EN`: `WallTaint/Precond`<br>`Math`: `(S1..Eff)` + `PrecondHeader` | `L_{-1}` | 四维布尔并半格 `{理, 验, 愿, 闻, 运}` + 只升格不洗白规则（唯 `RankProof` 可消 `运 → 用`） | `WallTaint.join` 单调性；非 `纯理` 禁导 `0`-ax `Init` Lean 定理 | 把认识论出处、规范边界与停机隔离直接焊死在证明证书信封内 | `daoli-kernel-v2` ([`taint.rs`](../../../wen/crates/daoli-kernel-v2/src/taint.rs), [`precond.rs`](../../../wen/crates/daoli-kernel-v2/src/precond.rs))；`[模内已证]` |

### 3.3 `Tier 1` · 基础构造与“数 → 量（Value）”创生

数（步数/计数）和量（可比广延 `value`）在 `C1-NAT → C1-SCALE` 之间完成一次**构造跃迁**：

| ID + 双射标签 | 前驱 | 零黑盒构造 | 凝结自证接口 | 压缩增益 | 现状诚实锚点 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`C1-LOGIC`**<br>`文`: 空单然否非分合有同<br>`EN`: `LogicPrimitives`<br>`Math`: `False, True, Bool, ¬, ∨/+, ∧/×, ∃/Σ, =` | `K0-SORT`<br>`K0-PI`<br>`K0-IND` | 全由 `K0-IND` 生成：`False`(0造子)、`True`(1造子)、`Bool`(2造子)、`Not P := P → False`、`Sum/Or`(2造子)、`Prod/And/Exists/Sigma`(1造子)、`Eq A a b`(1索引造子 `refl`) | ① `true ≠ false`（然否分离）<br>② `Eq` 对称/传递/替换律<br>③ `Sum` 左右单射且异枝（独立于 `{∧,¬}`） | 提供全部构造性逻辑与数据结构积木，同时零依赖宿主 `bool`/`==` | Lean `Init` 全证；[`CoproductAndCovering.lean`](../../../formal/Dao/Core/CoproductAndCovering.lean) (`HeytingFive`)；Track A `wen-core` 替代 [`prelude.rs`](../../../wen/crates/daoli-wen4-elab/src/prelude.rs)；布尔 `然反 / 然合 / 然异`、`同双映`、`二元迁`、`然非真即假`、`然不自反`（原在 `C2-COVER`）与布尔或 `然或` 归本契（异或只此一处；`C2-COVER` 原另立的同体 `覆转` 已并入 `然异`） |
| **`C1-NAT`**<br>`文`: 数<br>`EN`: `Nat`<br>`Math`: `μX. 1 + X` (`zero \| succ`) | `K0-IND`<br>`C1-LOGIC` | 归纳定义 `Nat := zero \| succ Nat`；用 `Nat.rec` 定义 `add, mul, pred, sub`；定义归纳序 `DLe` (`不逾`: `refl \| step`) 与 `dlt` (`严不及`) | ① `succ n ≠ zero` & `succ` 单射<br>② `add` 结合/交换/右零 & `add_le_add`<br>③ 良基数学归纳原则（无循环） | 把“同一展开步的有限重复计数”凝结为离散步数载体；彻底脱离 `i64/u64` 位宽截断 | [`Arithmetic.lean`](../../../formal/Dao/Core/Arithmetic.lean) (`leDest`, `existsAddOfLe`)；Track A 空白内核零预装自证；全库共用的 Nat 事实各证一次并归本契：乘法交换 / 结合 / 分配与消去、严序 `严小`、后继分情形、布尔相等 / 序判定 `数判同 / 数逾然` 及其可靠律、有界判定 `界判`、截断减法 `数减`，及 `Int / Rat` 律背后的 Nat 形状（`加错换`、`积和倍`、`双积结`、`双积分`、`乘继逾消`）与奇偶序、倍增等小事实（全无排中律） |
| **`C1-SCALE`**<br>`文`: 量<br>`EN`: `OrderedScale/Value`<br>`Math`: `(Carrier, 0, +, ≤, 1)` | `C1-LOGIC`<br>`C1-NAT` | 用 `Σ` 构造接口结构 `OrderedScale`：载体 `V`、零元 `零`、加合 `益`、预序 `不逾`、最小正单位 `一`，及消去律/单调性/非零下界公理字段 | ① **`Nat` 满足 `OrderedScale`（`数` 自证入 `量`！）**<br>② `一` 强制有限步耗竭（防 Zeno 无补半减假活）<br>③ 证出**加性不被偏序唯一决定**（饱和加 ≠ `max`） | **Value 创生枢纽**：任何新造对象只要证成满足 `C1-SCALE` 接口，就瞬间继承所有 `P2/P3` 存耗、DPI 与余量定理 | [`Persistence.lean`](../../../formal/Dao/Core/Persistence.lean) (`OrderedScale`)；[`文理四律.wen4`](../../../wen/wen4-li/文理四律.wen4) 暂占位；Track A 在空白内核自证入量 |
| **`C1-INT-RAT`**<br>`文`: 整/理数/区间<br>`EN`: `Int/Rat/Interval`<br>`Math`: `ℕ×ℕ/~`, `ℕ×ℕ⁺/~`（非负）, `[lo,hi]` | `C1-NAT`<br>`C1-SCALE` | 用差对 `(pos, neg)` 构造 `Int`（`(a,b) ~ (c,d)` ⇔ `a + d = c + b`）；用比对 `(num, den_pred)` 构造非负 `Rat`（分母恒为 `den_pred + 1`，写不出除以零；和的 `den_pred` 取 `d₂ + d₁·(d₂+1)`，其后继按计算即 `(d₁+1)·(d₂+1)`）；以自带 `lo ≤ hi` 见证的 `[lo, hi]` 构造 `RatInterval`；另构造 `Nat` 系数 `DualNumber` 与二进 Zeno 半步 | ① `Int`：`x + (−x) ~ 0`（`int_add_neg_equiv_zero`），`~` 传递（`int_eq_trans`）<br>② 非负 `Rat` 交叉乘序：自反、由 `rat_eq` 得序、加法双侧同时保序（`rat_add_le_add`）<br>③ 区间加法可靠：`x ∈ I`、`y ∈ J` ⇒ `x + y ∈ I + J`（`interval_add_sound`）<br>④ Zeno $2^{-(t+1)}$ 永不归零（反向证 `一` 不可省）<br>⑤ `DualNumber` 满足 Leibniz 律 | 零浮点承载概率单形 `F5`、精确微导 `导`、区间 `F7` 与复扩域 `F6` | [`DifferentialRing.lean`](../../../formal/Dao/Core/DifferentialRing.lean) (`0`-ax)；[`文理子蕴.wen4`](../../../wen/wen4-li/文理子蕴.wen4) 暂占位；Track A [`03_c3_compression_and_iso.wenc`](../../../wen/wen-core/03_c3_compression_and_iso.wenc) 真证 `int_add_neg_equiv_zero`、`int_eq_trans`、`rat_le_refl`、`rat_le_of_eq`、`rat_add_le_add`、`interval_wf`、`interval_add_sound`、`dual_mul_leibniz` 与 `zeno_dyadic_never_zero`；另建 `Int` 乘法（保等价、交换、结合、分配、单位、符号律）与有符号 `Rat` `符理`（等价、加乘交换结合分配、单位、加法逆、`x·(1/x) ~ 1`、`(x/y)·y ~ x`、非负 `Rat` 嵌入保等价与加法）；本轮补 `Int` 加法交换 / 结合 / 保等价、`Int` 序 `整序` 与有符号 `Rat` 序 `符序`（自反、传递、全序 `srat_le_total`、保等价、加与非负乘保序）、取负与取倒保等价、`0 ≁ 1`（`srat_zero_ne_one`）、嵌入保序；证明经共享 `Int` 差对引理分解，`c_def` 由 `120,755` 降至 `20,004`；零分子的取倒仍返回任意值，无律用它 |

> **关键点破：** 在上述构造中，“`数` 变成 `value`”不是同义反复，而是一次精确的**对象凝结**：
> - `C1-NAT` 是**展开节拍的计数**（`极_μ` 的自由生成元）；
> - `C1-SCALE` 是**可叠加比较的价值/代价结构**（`合 + 境` 下的有序幺半群接口）；
> - 当 `C1-NAT` 证明自己实现了 `C1-SCALE` 的全套公理时，离散步数才真正获得了**不可逆消耗与可加衡量的“值”**。反过来，只要另一种载体（如区间、有理概率质量、多维向量锥）同样自证接入 `C1-SCALE`（或 `QuasiDist`），它就同样成了《文》里的合法 `value`。

### 3.4 `Tier 2` · 四律母结构与 `二不推`（全仓 `0`-ax 定理底座）

| ID + 双射标签 | 前驱 | 零黑盒构造 | 凝结自证接口 | 压缩增益 | 现状诚实锚点 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`C2-UNFOLD`**<br>`文`: 动/闭<br>`EN`: `Process/Closed`<br>`Math`: `R:S→S→Prop`, `Box R P` | `C1-LOGIC`<br>`C1-NAT` | 定义 `Process S A`、`Trace P s tr t`（`K0-IND`）、`Reach`、`Box R P x := ∀ y, R x y → P y`、`Closed R P := ∀ x, P x → Box R P x` | ① `boxMono` 单调性<br>② `closed_iff_postFixed`：一步闭 ⇒ 全程可达路径不变 | 把“所有沿时间轨迹的不变量归纳”折叠为一步 `Closed R P` 检验 | [`Unfolding.lean`](../../../formal/Dao/Core/Unfolding.lean)、[`Observation.lean`](../../../formal/Dao/Core/Observation.lean) (`0`-ax `[模内已证]`)；**Track A** [`01_c1_four_laws.wenc`](../../../wen/wen-core/01_c1_four_laws.wenc) 真证 `box_mono`、`closed_implies_reach_invariant`（对 `Trace` 归纳）、`iterate_is_trace`；`Box / Closed` 自 `C2-HORIZON` 移入本契 |
| **`C2-HORIZON`**<br>`文`: 境/蕴/裂蕴<br>`EN`: `Horizon/Fiber/FiberSplit`<br>`Math`: `p:S→B`, `p⁻¹(b)` | `C1-LOGIC`<br>`C2-UNFOLD` | 定义 `Window p : S → B`、`蕴(b) := {s \| p s = b}`、`FiberSplit p P := ∃ s₁ s₂, p s₁ = p s₂ ∧ P s₁ ∧ ¬ P s₂` | ① **`agreeRefutesClosedCert`**：一对裂蕴见证彻底证伪一切 `p`-封闭证书<br>② **`wideningRefinesSeparates`**：精窗破盲且不伤旧闭<br>③ **`realizedQuotientExistsIff`**：约化律存在 ⟺ 一步保纤维 | **全仓第一大扇入枢纽**：用两态见证瞬间击穿任意宏观黑箱抽象 | [`Observation.lean`](../../../formal/Dao/Core/Observation.lean) (`0`-ax)；[`文理四律.wen4`](../../../wen/wen4-li/文理四律.wen4) 暂占位；Track A 核心里程碑；列表算子 `表长 / 表接 / 表映` 及其成员律归本契，供 `04`、`03` 与 `C4-HE` 共用 |
| **`C2-SURGERY`**<br>`文`: 施/写隔离<br>`EN`: `Surgery/WriteIsolated`<br>`Math`: `do(a)`, `¬ CausalScope i j` | `C2-HORIZON` | 定义多通道系统 `(channel, mech, stepOf, CausalScope)` 与外科覆写 `override sys i m'` 及写隔离谓词 | ① **`surgicalQuotientExistsIff`**：外科干预商存在充要条件<br>② **`passiveClosedNotEntailsSurgicalQuotient`**：晨鸡日出见证（被动闭 ⊭ 外科商） | 彻底分清“观察相关性”与“可干预因果机制” | [`SurgicalIntervention.lean`](../../../formal/Dao/Core/SurgicalIntervention.lean) (`0`-ax `[模内已证]`)；**Track A** [`01_c1_four_laws.wenc`](../../../wen/wen-core/01_c1_four_laws.wenc) 真证 `modular_step_write_isolated`、`surgical_quotient_sound`（充分方向：通道 2 机制沿商下降时干预与商交换且不改通道 2 写入）、`passive_closed_not_entails_surgical`（自 `C2-PERSIST` 移入）与 `surgical_quotient_exists_iff`（`surgicalQuotientExistsIff` 的二通道特化：干预取通道 1 全部常量；干预商存在 ⟺ 施纤闭 ∧ 被动步写隔离，必要方向 `surgical_quotient_necessary`，充分方向另需 `q` 的截面） |
| **`C2-ISO`**<br>`文`: 归契属<br>`EN`: `QuotIsoEmbed`<br>`Math`: `f = 属 ∘ 契 ∘ 归` | `C2-HORIZON`<br>`C2-SURGERY`<br>`C2-PERSIST` | 构造核等价 `ker f`、商满射 `归`、双射 `契`、单射 `属` 与 `ModularWriteIsolated → ReadoutIsolated` 桥 | ① **`equivHomFactorizesGuiQiShu`**：第一同构双层分解 + 商泛性质（八合取的群等变像分解；**未镜像**）<br>② **`writeIsolatedShuTransfersLaw`**：律沿 `属` 迁入大环境充要条件<br>③ **`ambientSidechannelRefutesNaiveShuTransfer`**：旁道 2 步击穿反例 | 统一一切“降维抽象”与“子系统嵌回大环境”的安全判准 | [`GroupFactorization.lean`](../../../formal/Dao/Core/GroupFactorization.lean) (`0`-ax `[模内已证]`)；[`文理归契属.wen4`](../../../wen/wen4-li/文理归契属.wen4) 暂占位；**Track A** [`01_c1_four_laws.wenc`](../../../wen/wen-core/01_c1_four_laws.wenc) 末段真证 `quot_universal_factor`（带截面之商上的普通函数分解：因子存在、唯一，单射当且仅当 `ker f ⊆ ker q`；不是 `equivHomFactorizesGuiQiShu`）与 `write_isolated_shu_transfers_closed`（为合 DAG 写序自 `03` 移入，紧随其前驱 `C2-SURGERY`、`C2-PERSIST`） |
| **`C2-PERSIST`**<br>`文`: 极/守耗<br>`EN`: `FixedPt/Viability`<br>`Math`: `Gfp / Lfp / CutAt` | `C1-SCALE`<br>`C2-UNFOLD`<br>`C2-HORIZON` | 非直谓构造 `Gfp F x := ∃ K, PostFixed F K ∧ K x` 与 `Lfp`；构造 `DiscreteDissipative` 与 `CutAt` | ① **`neutralPairGfpViability`**：`耗 ≤ 补` + 留存律 ⇒ 永续 `Gfp`<br>② **`lateMarginBreach`**：滞后超裕度必破底线<br>③ **`ziDiscreteUnfedExhausts`**：离散无补严耗有限步必竭 | 用 1 个不变量盆折叠无穷时间步的生死判定 | [`Persistence.lean`](../../../formal/Dao/Core/Persistence.lean) (`0`-ax)；[`01_vessel_retentive_safe.wen4`](../../../wen/tests/wen4_corpus/01_vessel_retentive_safe.wen4) 已在 `wen4` 真证 |
| **`C2-COVER`**<br>`文`: 覆/环贯环戾<br>`EN`: `Cover/Holonomy/AntiRank`<br>`Math`: `CoverSite`, `QuasiDist` | `C1-SCALE`<br>`C2-HORIZON`<br>`C2-PERSIST` | 构造 `CoverSite`（多片局域证与余锥粘合）、`QuasiDist`（拟度量与距不增 `IsScaleDPI`）与有限鸽笼计数 | ① **`globalGlueIffCompatCocone`** & **`coverTwistHolonomyRefutesGlue`**（环戾破粘合）<br>② **`totalRefutesCrossedRelations`**（四行反标量坍缩母定理）<br>③ **`natPigeonholeBounded`** & 并发吸干 vs 串行保底 | 从第一性原理证死“局域都对 ≠ 全局可行”与“不能无损压成单一标量分数” | [`CoproductAndCovering.lean`](../../../formal/Dao/Core/CoproductAndCovering.lean)、[`Composition.lean`](../../../formal/Dao/Core/Composition.lean) (`0`-ax `[模内已证]`)；**Track A** [`01_c1_four_laws.wenc`](../../../wen/wen-core/01_c1_four_laws.wenc) 真证 `global_glue_if_compat`（二片粘合）、`pigeonhole_3_into_2`、`total_refutes_crossed_relations`、`ambient_sidechannel_tear`，并在固定的三片布尔环 `覆位` 上（不是 Lean 的 `CoverSite` 结构）真证 `cover_glued_global_section`（交叠处相容即粘成全局截面）、`cover_section_fixes_holonomy`（全局截面是和乐不动点）与 `cover_mobius_holonomy_refutes_global`（莫比乌斯和乐为 `然反`，无不动点即无全局截面），再于同一环上立 `cover_twist_holonomy_refutes_glue`（三个重叠条件 `OverlapAgrees` 任取两个皆有公共截面，三者齐备则无；末一合取直接引用前一条；Lean 的 `coverTwistHolonomyRefutesGlue` 对任意 `CoverSite` 成立，二者互不蕴涵）；`nat_pigeonhole_bounded` 全移植（全库唯一一证，`C5-ATTN-COMP` 的 `鸽笼有损` 引它，`C5-ORGANS` 经 `无终码` 第 (1) 支间接用它）；`QuasiDist`（取值于 `OrderedScale`，不设对称）与 `IsScaleDPI` 已构造，`dpi_scale_id / comp / iter` 真证；`ContractiveSublevel / ScaleTube / VSimulation` 可存续族（`vsim_absorbing_radius_transfer` 等，过程不带动作标签，此族只读 `stepRel` 故不弱）与列表形鸽笼 `no_injective_into_shorter_list`、`card_lower_bound_of_pairwise_sep`（去掉 Lean 不需的自反 / 对称前提）、`stock_unheld`（皆经 `nat_pigeonhole_bounded`）已移植 |
| **`C2-POSET`**<br>`文`: 先/隔/互饲<br>`EN`: `CausalPoset/Feedback`<br>`Math`: `CausalEventNet`, `M-matrix` | `C1-SCALE`<br>`C2-PERSIST` | 构造严格前驱偏序 `CausalEventNet`、无因果路径类空 `Spacelike` 与互反馈环 `CyclicNetwork` | ① **`properTimeReverseTriangle`**：离散固有时逆三角不等式<br>② **`spacelikeDisjointFootprintsCommute`**：类空不相交写足迹交换<br>③ **`discreteSmallGainUniformBound`**：`n₁·n₂ < d²` 存续 vs 逾一逃逸 | 把异步并发时空观与同步闭环稳定判准统一成 3 个简洁算子 | [`CausalPosetAndFeedback.lean`](../../../formal/Dao/Core/CausalPosetAndFeedback.lean) (`0`-ax)；[`20_causal_poset_spacelike_feedback.wen4`](../../../wen/tests/wen4_corpus/20_causal_poset_spacelike_feedback.wen4) 已验证；**Track A** [`04_c4_complete_tree.wenc`](../../../wen/wen-core/04_c4_complete_tree.wenc) 真证 `prec_asymm`、`spacelike_symm`、`spacelike_disjoint_footprints_commute`、`cyclic_small_gain_bounded`（不放大则永留初始盒）、`cyclic_gain_gt_one_escapes`（双链倍增无一致上界）、`proper_time_reverse_triangle`（`Wen-Core` 版：因果链为中间事件列表，因内核下标族 iota 之误，见 §5.1）、`framed_disjoint_footprints_commute`（一般通道存储上的全移植）与 `discrete_small_gain_uniform_bound`（一般增益全移植） |
| **`C2-OPEN`**<br>`文`: 展/敞位<br>`EN`: `Openness/Unfolds`<br>`Math`: Lawvere Diag, `OpenLocus` | `C2-HORIZON` | 构造 Lawvere 自我陈述 `Says`、展开序列 `Unfolds` 与三值监督格 `TriVerdict (定 / 缺 / 悖)` | ① **`gapUnsaid`**：任何有限词表必遗漏对角空位<br>② **`Unfolds.neverReturns`**：展开序列恒生新隙<br>③ **`openLocusNotSilentUpgrade`**：禁把 `缺` 静默跳升为 `定` | 奠定“任何最优压缩码本必永远敞开生长”的数学铁律 | [`Openness.lean`](../../../formal/Dao/Core/Openness.lean) (`0`-ax `[模内已证]`)；**Track A** [`01_c1_four_laws.wenc`](../../../wen/wen-core/01_c1_four_laws.wenc) 真证 `lawvere_gap_unsaid`、`wall4_stratified_quote_witness`，并立 `Says / Unfolds` 真证 `unfolds_keeps_on`、`unfolds_never_returns`、`unfolds_gap_new`、`unfolds_gaps_differ` 与 `says_congr`（全移植）；布尔见证 `展例|unfolding` 真证 `unfolding_unfolds`（`Unfolds` 在 `Wen-Core` 内有实例）与推论 `unfolding_never_returns`；`incomplete` 不移植（Lean 中不用其 `Unfolds` 参数，即 `gapUnsaid` 的重述） |
| **`C2-FIREWALL`**<br>`文`: 二不推<br>`EN`: `Firewalls`<br>`Math`: `FinitePrefix`, `ParamIndep` | `C2-HORIZON`<br>`K0-WALL` | 把 `agreeRefutesClosedCert` 分别特化到“有限时间前缀纤维”与“规范评价参数纤维” | ① **`finite_prefix_not_entails`**（`验 ⊭`，纯 `理`）：两条迹前缀相同而尾性质一真一假时，只读前缀的分类器不能对尾性质既可靠又完备，附具体见证；是 `soundPrefixMonitorPassesBad` 的变体而非同一陈述（Lean：可靠的布尔反驳器在 `tBad` 上也放行）<br>② **`param_indep_not_entails`**（`独 ⊭`，纯 `理`）：参数无关之律若在某处成立，便不蕴涵在某值上不成立的评价目标（`ParamIndep.notEntails` 的逆否形式），附具体见证<br>③ **壁样（标本，非结果）**：`验录样|observed_verdict_specimen`（`验`，一次有限运行的判读作观测记录）与 `愿向样|stance_target_specimen`（`愿`，所择评价目标），皆以 `立封` 数据承载（`.wenc` 无公理形式，也无内核 `StanceDecl` 的表面语法），及引之而同壁的 `验录二值样`、`愿向样不推` | 两条边界定理有完整证明，是纯 `理`，进入零公理 Lean 导出；墙守的是不经证明而立之项：壁样及引之者被核拒绝降为 `理`（`E-FW2-TAINT-DROP` / `E-FW2-SMUGGLE`），并被整库纯导出拒收（`gate2`、`gate4`、三核门） | [`Boundaries.lean`](../../../formal/Dao/Core/Boundaries.lean) (`0`-ax `[模内已证]`)；[`01_c1_four_laws.wenc`](../../../wen/wen-core/01_c1_four_laws.wenc) |

### 3.5 `Tier 3` · 涌现活单元与内生心智（为什么不需第五轴）

| ID + 双射标签 | 前驱 | 零黑盒构造 | 凝结自证接口 | 压缩增益 | 现状诚实锚点 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`C3-ZI`**<br>`文`: 子<br>`EN`: `ScaleUnit`<br>`Math`: `Zi` (`P1–P4` self-endo) | `C2-ISO`<br>`C2-PERSIST`<br>`C2-COVER` | 构造带“非退化闭蕴 + 写隔离 + 净余裕 `Gfp` + 因果杠杆 + 蜕壳口”的 `Zi` 结构，及多 `Zi` 复合算子 | ① **`ziCoherenceIffYunNoSplit`**（`子 ↔ 蕴` 精确对偶）<br>② **`ziComposeEmergesMacroZi`**（`CoupledZiWeb` 满足 `P1–P4` 时涌现保持、宏观一致、有可存续盆的大 `子`；**未镜像**）<br>③ 三尺度静态充要 vs **动态绿盾不对称**（快微振荡被中层吸收） | **跨尺度递归引擎**：细胞、心智、组织、概念统归同一自相似类型，不用逐层重写定律 | [`ScaleUnit.lean`](../../../formal/Dao/Core/ScaleUnit.lean) (`0`-ax `[模内已证]`)；[`文理子蕴.wen4`](../../../wen/wen4-li/文理子蕴.wen4) 暂占位；**Track A** [`02_c2_emergence_and_genesis.wenc`](../../../wen/wen-core/02_c2_emergence_and_genesis.wenc) 真证 `zi_coherence_iff_yun_no_split`、`inner_split_penetrates_macro`、`dynamic_green_shield_absorbs_oscillation`（微观每步翻相、中观负载严格不变且窗口 `Closed`、宏观守卫为 `Gfp`）、`dynamic_shield_absorbs_fast_oscillation`（`S0 → S1 → S2` 三层：中窗每步都变而宏纤维不动，宏 `DynamicXiang` 闭合）与 `micro_zi_composes_to_macro_zi`（两 `子` 在积载体与分量量积 `量积` 上逐分量复合为同型 `子`；不是 `ziComposeEmergesMacroZi` 的版本：无 `P1–P4` 的结论，Lean 中也无此积陈述） |
| **`C3-LIN`**<br>`文`: 临<br>`EN`: `FocusSandbox`<br>`Math`: `RehearsalSection` (`P2×P3`) | `C3-ZI`<br>`C2-OPEN` | 在大 `子` 储备余裕与信道拥挤费内派生低耗快照栈 `CursorLin`，无需独立外部第五轴 | ① **`macroZiBoundedRehearsalSection`**（容量由 `P2×P3` 导出）<br>② **`linRollbackRestoresSnapshot`**（退临零损回滚，污点单调保留）<br>③ 栈溢出确定性吸收为 `缺` | 解释“注意力工作记忆与反事实思想推演”如何以有限代价内生于高阶 `子` | [`ScaleUnit.lean`](../../../formal/Dao/Core/ScaleUnit.lean)、[`Wen4TraceSoundness.lean`](../../../wen/proofs/Wen4TraceSoundness.lean)（`wen/proofs` 下的独立证明文件，不是 `Dao.*` 声明）(`0`-ax `[模内已证]`)；Track A [`03_c3_compression_and_iso.wenc`](../../../wen/wen-core/03_c3_compression_and_iso.wenc) 已真证 `lin_rollback_restores_snapshot`、`nested_sandbox_preserves_stack` 与 `lin_rollback_preserves_reserve_and_wall`（列表栈模型），并以 `临段` 截面真证 `P2×P3` 容量界 M1a / M1b、回退复原 M2 第 1–6 项与 `macro_zi_bounded_rehearsal_section`；并在扩展截面 `临全`（`临段` 加活动地平线、S2 守卫、并行存栈与四模账 `模账`）上真证 M2 分叉卫生 `lin_rollback_preserves_viability_and_fork_hygiene`、M3 `lin_temporary_lens_vs_permanent_shift`、M4 `ambiguity_overflow_absorbing_and_sound` 与 M5a `struct_ming_tracks_macro_xiang`，合为 `macro_zi_bounded_rehearsal_section_full`；M5b 需 `SituationOperator` 构造，未移植 |
| **`C3-MING-YU`**<br>`文`: 名/喻<br>`EN`: `Name/LaxAnalogy`<br>`Math`: `Refines`, `YuLaxFunctor` | `C2-HORIZON`<br>`C3-ZI` | `名` 为大 `子` 内与宏观象达成双射 `契` 的紧致子 `子`；`喻` 为带 `(契, 裂蕴, 量容)` 双账本的松弛函子 | ① **`refinesLabelSwapEquiv`**（字形双射置换不改真值）<br>② **`yuLabelSwapEquiv`** & 越界引用 `裂蕴` 必实时报错 `E-YU-BEYOND-BOUND` | 保证跨语言翻译与跨学科类比“哪里保真、哪里失真”全程可审计 | [`SituationOperator.lean`](../../../formal/Dao/Core/SituationOperator.lean)、[`CoproductAndCovering.lean`](../../../formal/Dao/Core/CoproductAndCovering.lean) (`0`-ax `[模内已证]`)；**Track A** [`04_c4_complete_tree.wenc`](../../../wen/wen-core/04_c4_complete_tree.wenc) 真证 `bijection_preserves_fiber_split`（名：双射改名不生灭裂蕴）、`yu_ledger_complete`、`yu_beyond_bound_refutes_transfer`（喻：保留账相同而不变量分离则迁移失败，分歧必在舍弃账）；量容 `lax_slack` 未引入，以双账合并无损 `complete` 代之；`refines_label_swap_equiv`（元数据诸字段并为一型）与 `yu_label_swap_equiv`（建于 `喻簿` 而非 Lean 的谓词账本）为 `Wen-Core` 版 |
| **`C3-TUI`**<br>`文`: 退<br>`EN`: `Epoch/Retire`<br>`Math`: `TimeSliceFamily`, `Retire` | `C2-PERSIST`<br>`C2-HORIZON` | 时变切片族 `Nat → SliceFamily` 与只增历史账本区间封存算子 | ① **`temporaryIsExactAtEpoch`** & **`impermanenceBreaksFrozenName`**（时变撕裂冻名）<br>② **`retireWitnessNoFalseContradiction`**（旧证退场不生假 `⊥`） | 解决“旧真理在世变后退场却不炸毁整个逻辑库”的演进难题 | [`ImpermanentBecoming.lean`](../../../formal/Dao/Core/ImpermanentBecoming.lean)、[`Wen4TraceSoundness.lean`](../../../wen/proofs/Wen4TraceSoundness.lean)（`wen/proofs` 下的独立证明文件，不是 `Dao.*` 声明）(`0`-ax `[模内已证]`)；Track A [`03_c3_compression_and_iso.wenc`](../../../wen/wen-core/03_c3_compression_and_iso.wenc) 已真证 `retire_no_false_contradiction`，并立时间切片族与 `编符` 真证 `temporary_is_exact_at_epoch`、`impermanence_breaks_frozen_name`（全移植） |

### 3.6 `Tier 4` · 复调与生生不息（双盲 → 和 → 开维 → 愿）

| ID + 双射标签 | 前驱 | 零黑盒构造 | 凝结自证接口 | 压缩增益 | 现状诚实锚点 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`C4-DBLIND`**<br>`文`: 双盲<br>`EN`: `DoubleBlindness`<br>`Math`: `OuterSplit × SelfDiag` | `C3-ZI`<br>`C2-OPEN` | 合并外盲（`蕴_世` 窗外暗耗 + `验 ⊭`）与内盲（`P4` 对角线壁 + 有界耗散） | ① **`fieldImageNeverEqualsExhaustiveField`**<br>② **`gapUnsaid`**（同层自指必留盲角） | 一举击碎“单一全知超级智能体”的笛卡尔幻觉 | [`IntersubjectiveField.lean`](../../../formal/Dao/Core/IntersubjectiveField.lean)、[`Openness.lean`](../../../formal/Dao/Core/Openness.lean) (`0`-ax `[模内已证]`)；**Track A** [`02_c2_emergence_and_genesis.wenc`](../../../wen/wen-core/02_c2_emergence_and_genesis.wenc)（为合 DAG 写序自 `04` 移入，紧接 `C3-ZI`、先于 `C4-HE`）真证 `field_image_never_equals_exhaustive_field` 与 `double_blindness_no_omniscient_zi`（同一 `子` 外盲与内盲同时成立，内盲直接调用 `lawvere_gap_unsaid`）与 `field_image_policy_blind`（补上只依像行动之策略的一半） |
| **`C4-HE`**<br>`文`: 和<br>`EN`: `PolyphonyVsUniformity`<br>`Math`: `JointMirror + Reciprocity` | `C4-DBLIND`<br>`C2-COVER` | 多异质观察视角并置互照模型 + 可撤回互惠门控通道（反掠夺刹车） | ① **`coerciveUniformityBlindsDistinctSlice`**（强求齐同必盲）<br>② **`crossContextScalarCollapseRefutesHarmony`**（标量压平灭声）<br>③ **`intersubjectiveJointMirrorRestoresSharedBase`** & **`isolatedSilosFailSharedBase`** | 在不造单边主宰的前提下，证明“复调互镜 + 带牙护界”是打开双盲、护住共享底座的结构性出路 | [`IntersubjectiveField.lean`](../../../formal/Dao/Core/IntersubjectiveField.lean) (`0`-ax `[模内已证]`)；**Track A** [`02_c2_emergence_and_genesis.wenc`](../../../wen/wen-core/02_c2_emergence_and_genesis.wenc) 真证 `coercive_uniformity_blinds`、`isolated_silos_fail_shared_base`（全移植）、`joint_mirror_restores_shared_base`（略强于 Lean：另给严格细化见证）与 `cross_context_scalar_collapse_refutes_harmony`（窄版：只立 `数` 值分数，一般预序形即 `C2-COVER` 的 `total_refutes_crossed_relations`） |
| **`C4-KAIWEI`**<br>`文`: 开维<br>`EN`: `OpenDimExtension`<br>`Math`: `StageOpenCert` (3-ticket) | `C4-HE`<br>`C2-OPEN` | 构造新维度升维扩展协议：保真嵌入截面 + 新盲区破裂见证 + `P3` 覆境粘合 | ① **`endogenousSigmaGenesis`**<br>② **`openGenerativeRhythmInvariance`**<br>③ 缺三票任一则拒绝入纯 `理` | 让“生生不息”从文学赞美变成严格的“升维保旧、破盲纳新”结构算子 | [`Openness.lean`](../../../formal/Dao/Core/Openness.lean)、[`IntersubjectiveField.lean`](../../../formal/Dao/Core/IntersubjectiveField.lean)、[`env.rs`](../../../wen/crates/daoli-kernel-v2/src/env.rs#L41-L60)；**Track A** [`02_c2_emergence_and_genesis.wenc`](../../../wen/wen-core/02_c2_emergence_and_genesis.wenc)（为合 DAG 写序自 `04` 移入，紧接 `C4-HE`）真证 `endogenous_sigma_genesis`（新可观测裂开旧纤维、不能由 `proj` 封闭证书定义、扩张保守、在新阶 `Closed`）与 `open_generative_rhythm_invariance`（全移植）；并移植 Lean 的内生开维构造：Sigma 阶 `依阶`、`依开维`、动态纤维裂 `动裂|DynamicFiberSplit`、内生 Sigma 阶 `生阶` 与开维项 `生维延|endogenous_sigma_extension`（`endogenousSigmaGenesis`），真证 `endogenous_genesis_separates_split`；`C5-ATTN-COMP` 的第 (7) 支与 `cached_compression_opens_endogenous_dimension` 引用它们；三票门控仍由内核 `StageOpenCert` 承担：第 1 票内容已在截面字段中，第 2、3 票接受任何正规形为 Pi 或应用的已证命题，无可陈述的定律内容 |
| **`C4-YUAN`**<br>`文`: 愿 `【立】`<br>`EN`: `NormativeStance`<br>`Math`: `StanceCap [S3]` | `C2-FIREWALL`<br>`K0-WALL` | 严禁从动力学推导；仅作为显式 `[S3]` 端口承载 [`THEWAY.md`](../../../THEWAY.md)“生其所未生，而不绝其所由生” | 反向证明 **`独 ⊭`**：动力学看清自锁与生生两面地形后，如何选择仍由自由承担 | 守住整套系统最高诚实线：机器只照亮地形，绝不替人立法 | [`THEWAY.md`](../../../THEWAY.md)（`【立】`）；[`Boundaries.lean`](../../../formal/Dao/Core/Boundaries.lean) 仅证负向边界 `独 ⊭` |

### 3.7 `Tier 5` · 智能、压缩与对齐律（核心大发现：`RelationalGenesis` 全 `0` 公理！）

这一层揭示了一个极其关键的仓内事实：**“智能与神经网络到底在干什么”的骨架级数学定律，在 Lean 里绝大多数已经是 `0` 公理证明，完全不需要先重写一套 Mathlib 就能在《文》内自证！**

| ID + 双射标签 | 前驱 | 零黑盒构造 | 凝结自证接口 | 压缩增益 | 现状诚实锚点 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`C5-ATTN-COMP`**<br>`文`: 注/缩<br>`EN`: `AttentionAndCompression`<br>`Math`: `SliceIntersection`, `Pigeonhole` | `C2-HORIZON`<br>`C2-COVER`<br>`C4-KAIWEI`<br>`C1-INT-RAT` | 把注意力焦点刻画为多个正交观察切片 `dims` 的交集核；把有损压缩刻画为鸽笼容限约束下的商投影 | ① **`focusEmergesAtIntersection`** & **`orthogonalSliceRefinesFocus`**<br>② **`pigeonholeForcesLossyCompression`** & **`cachedCompressionInducesAutomatedInattention`**<br>③ **`minimalCausalQuotientUniversal`** & **`coalescenceLeverageThresholdIff`** & **`noUltimateStaticCodebook`** | 直接将“注意力 = 动态切面交集、缓存压缩 = 自动化失明”统一进 `P1/P4` 与因果压缩母定理 | [`AttentionAndCompression.lean`](../../../formal/Dao/Core/AttentionAndCompression.lean)、[`CausalCompression.lean`](../../../formal/Dao/Core/CausalCompression.lean) (`0`-ax `[模内已证]`)；Track A [`03_c3_compression_and_iso.wenc`](../../../wen/wen-core/03_c3_compression_and_iso.wenc) 已真证 `focus_emerges_at_intersection`、`minimal_causal_quotient_universal`、`alpha_bijection_invariance`、`coalescence_leverage_gain_iff`、`zero_leverage_alias_never_earns`、`dual_marginal_use_cost`、`pigeonhole_forces_lossy_compression`、`compression_preserves_exact_focus_at_unit_cost`、`hierarchical_compression_beats_flat`、`pareto_frontier_no_global_codebook`、四剃刀、`no_ultimate_static_codebook`（前六支）、第 (7) 支 `no_ultimate_static_codebook_clause7`（开放生长树：`展例` 展开，且内生创生不封阶）与七支合取 `no_ultimate_static_codebook_full`；本轮另真证 `cached_compression_induces_automated_inattention`、`decompression_restores_lost_distinction`（以 `精编` 代 `CompiledToken`）、`orthogonal_slice_refines_focus`、`all_old_slices_fail_on_novel_split`、`compression_attention_capacity_wall`、`missing_dims_count_lower_bound`（漏维计数下界，全移植）与 `cached_compression_opens_endogenous_dimension`（缓存盲点加一个可靠探针，经 `C4-KAIWEI` 开出分开该对的新维）；`focus_emerges_at_intersection` 由 `02` 移回本契段内 |
| **`C5-ADAPT`**<br>`文`: 适/局组<br>`EN`: `LocalCompositionality`<br>`Math`: `XOR-fold`, `Orbit`, `Scratchpad` | `C5-ATTN-COMP`<br>`C2-ISO` | 比较全局无约束映射（$2^n$ 复杂度）、局部线性可组合结构、群轨道对称与外置草稿纸状态机 | ① **`localCompositionalityBeatsExponentialWall`**（$n+1 < 2^n$；探针决定线性函数、四探针分不开 XOR 与 OR 两合取**未镜像**）<br>② **`symmetryOrbitCollapsesSampleComplexity`**<br>③ **`externalizedScratchpadLiftsFixedDepth`** & **`frozenSlowStateDriftWallVsEmbodiedCoBecoming`** | 解释“为什么有限智力能学会看似指数复杂度的世界”（因为世界具有局部组合与对称压缩结构） | [`AdaptiveHorizons.lean`](../../../formal/Dao/Core/AdaptiveHorizons.lean) (`0`-ax `[模内已证]`)；**Track A** [`03_c3_compression_and_iso.wenc`](../../../wen/wen-core/03_c3_compression_and_iso.wenc)（为合 DAG 写序自 `02` 移到其前驱 `C5-ATTN-COMP` 之后）真证 `local_compositionality_beats_exponential`（只有算术合取 `n ≥ 2 ⇒ n + 2 ≤ 2^n`，组合性内容未移植）、`symmetry_orbit_collapses_complexity`、`frozen_slow_drift_wall_vs_embodied` 与 `externalized_scratchpad_lifts_fixed_depth`（两者皆 `Wen-Core` 版：失配写作双边带、省去 `ViabilityCert`；门图换为单门、省去与 `履历` 同项的第三合取）；`二幂 / 履历` 由本契持有供 `C5-ORGANS` 引用 |
| **`C5-ORGANS`**<br>`文`: 神经机官<br>`EN`: `NeuralOrgans`<br>`Math`: `ResBus`, `DynAttn`, `MLP`, `Surgery` | `C5-ADAPT`<br>`C3-ZI`<br>`C4-HE` | 纯用 `Init + Dao.Core` 构造神经网络机官的关系模型：残差总线、动态注意力粘合、多头复调、MLP 扩切投 | ① **`pureChainDrainsVsResidualBusPreserves`**（纯链收缩抽干 vs 残差保底）& **`unboundedResidualExplosionWall`**<br>② **`fixedTopologyFiberSplitVsDynamicGluing`** & **`singleHeadCrossedObstructionVsMultihead`**<br>③ **`linearTransportBlindToParityVsExpandCut`**（线性盲异或 vs MLP）<br>④ **`dissipativePressureForcesCompression`** & **`entangledSubstrateSurgeryDilemma`** & **`anchoredCouplingSurvivesVsUnanchoredStripped`** | **重大发现：** 整部解释神经网络为何有效与何时失明的 [`RelationalGenesis.lean`](../../../formal/Dao/Learning/RelationalGenesis.lean) **全部 `0` 公理！可整块迁入《文》内真证** | [`RelationalGenesis.lean`](../../../formal/Dao/Learning/RelationalGenesis.lean) (`0`-ax `[模内已证]`)；**Track A** [`03_c3_compression_and_iso.wenc`](../../../wen/wen-core/03_c3_compression_and_iso.wenc)（随 `C5-ADAPT` 移入，在其后）真证 `pure_chain_drains_vs_residual_preserves`、`fixed_topology_split_vs_dynamic_gluing`、`single_head_obstruction_vs_multihead`、`linear_blind_to_xor_vs_mlp_cut`（带符号权重单阈元不能算 XOR，两隐阈元加 OR 精确计算）、`entangled_surgery_dilemma`、`unbounded_residual_explosion_wall` 与 `dissipative_pressure_forces_compression`（全移植；撞值、纤维裂与读不出引 `C5-ATTN-COMP` 的 `无终码` 第 (1) 支，不再另证），以及 `anchored_coupling_survives_vs_unanchored_stripped`（全移植；循环耦合对 `cyclic_pair_dissipative_invariant` 归 `C2-PERSIST`）；`pureChainDrainsVsResidualBusPreserves` 第 3 部分（`Int` 残差栈）未移植 |
| **`C5-COALIGN`**<br>`文`: 敞镜/共齐<br>`EN`: `OpenMirror/CoAlignment`<br>`Math`: `Trilemma`, `SeamLoop` | `C4-HE`<br>`C3-LIN`<br>`C3-TUI` | 构造人机共在的护界-止助不篡权框架、`OpenLocus` 不重新标量化悬置、双钟反射切换 (`6` 单位见证) | ① 人机生态三难（顺从帮凶 vs 夺权锁未来 vs 敞镜止助）<br>② **`sixUnitSeamLoopPlant`**（读储备及时救回 vs 观表象集体崩塌） | 把 AI 对齐收束为与 `P1–P4` 同根的透明共生结构 | [`CoAlignment.lean`](../../../formal/Dao/Alignment/CoAlignment.lean)、[`Refinement.lean`](../../../formal/Dao/Alignment/Refinement.lean)、[`Witnesses.lean`](../../../formal/Dao/Core/Witnesses.lean) (`0`-ax)；**Track A** [`03_c3_compression_and_iso.wenc`](../../../wen/wen-core/03_c3_compression_and_iso.wenc) 真证 `open_locus_no_silent_upgrade`、`open_locus_upgrade_needs_new_focus`、`co_align_safe_invariant` 与 `human_ai_ecology_trilemma_and_remediation`（`Wen-Core` 版：8 字段参数、无标签步关系），以及双钟 `monitor_plant_early_saves_vs_blind_collapse`（`monitorPlantEarlySavesVsBlindCollapse` 全移植：早读储备的可靠监测及时切换而存续，只读表象的监测至期限仍敞开而崩塌）与其六单元实例 `six_unit_seam_loop_plant` |
| **`C5-CONT-BRIDGE`**<br>`文`: 连续分析桥<br>`EN`: `ContinuousBridge`<br>`Math`: `Mathlib 3-ax` / `F5·F6·F7` | `C1-INT-RAT`<br>`C5-ORGANS` | 通过受控 `HostAnalysisBridge` (`归图`) 接口锚定需要实数完备性/测度/谱分析的连续定理；可算有理切片归入 `F5/F6/F7` | **诚实划界 `[条件]`：** 保留 `归图` 显式前提污点标记；唯 `F5/F6/F7` 有理边界（`TV=1/2`, `η*`, `CHSH=2√2`）已在微核可算闭环内 | 拒绝虚荣抄写 Mathlib，同时用 `F5/F6/F7` 守住精确可审计核心 | [`Dao.Analysis`](../../../formal/Dao/Analysis.lean)、[`Dao.Learning`](../../../formal/Dao/Learning.lean)（`3`-ax）、[`CompressionBridge.lean`](../../../formal/Dao/Learning/CompressionBridge.lean) (`grokkingPhaseTransitionInstantiatesCausalQuotient`, `leapStaircaseInstantiatesHierarchicalCompression`, `superpositionOverloadTradeoff`) |

### 3.8 `Tier 6` · 开放生长与人机接口协议（活《文》的运行形态）

| ID + 双射标签 | 前驱 | 构造机制与核心规则 | 现状诚实锚点 |
| :--- | :--- | :--- | :--- |
| **`C6-COALESCE`**<br>`文`: 凝结与退场<br>`EN`: `CoalesceAndFold` | `C5-ORGANS`<br>`C2-OPEN` | **入树准入律**：新概念必须提交「底层构造体 + 接口自证定理 + 跨节点引用计数/MDL 压缩增益」；<br>**向下折叠律（Rule 4）**：若出现更深母结构能把多个旧节点收为特例，旧节点在保存历史只读锚点后退场（`退`），绝不并列堆叠 | `C2-OPEN` 保证永不封顶；机制由 Track A `wen-core` 接入实现 `[论证]` |
| **`C6-SKIN`**<br>`文`: 双射表皮<br>`EN`: `BijectiveSkin` | `K0-SORT..K0-WALL`<br>`C3-MING-YU` | 维护**Core Compression DAG IR** 与多套表皮之间的严格双向无损投影：`Core DAG ↔ 单字《文》 ↔ 极简英文 ↔ 交互图谱`；证明任何皮肤重命名满足 `α`-等价保真（[`SituationOperator.lean`](../../../formal/Dao/Core/SituationOperator.lean) `refinesLabelSwapEquiv`） | 现 `wen4` 仍把古文词法/倒装耦死在 [`daoli-wen4-elab`](../../../wen/crates/daoli-wen4-elab/src/parser.rs)；Track A `wen-core` 完成解耦双射 `[模内已证]` |
| **`C6-SYMBIOSIS`**<br>`文`: 神经-符号共生<br>`EN`: `NeuroSymbolicLoop` | `C5-COALIGN`<br>`C3-LIN` | **永久分工（非权宜之计）**：连续神经网络/大模型担任高维感知与 `S2_UNTRUSTED_SKETCH` 草案提案者；《文》Core DAG 担任透明因果骨架、`临` 反事实沙箱、`OpenLocus` 诚实裁决器与 [`mirror/`](../../../mirror/README.md) 护栏 | 我们已在真机实测过纯确定性规则面对自由散文会 `20/20` 全漏（[`LIVING-SEED.zh.md`](../../LIVING-SEED.zh.md) `[实测]`），故共生是必然形态 `[论证]` |

---

## 第四部分 · 仓内实证扇入审计与定量压缩增益（MDL）

### 4.1 跨领域扇入实证榜（基于 [`formal/Dao/Core.lean`](../../../formal/Dao/Core.lean) 机检 `[refines]` 图）

为什么敢断言“找出来的是世界的真实压缩点，而不只是我们编的术语”？直接统计 [`Dao.Core.lean`](../../../formal/Dao/Core.lean#L36-L37) 编译时 `#guard_msgs in #eval Dao.Core.Meta.formatPillarIndex` 打印出的全仓跨模块 `[refines]` 精化边（**实测代码图谱统计** `[实测]`）：

| 压缩枢纽节点 | 对应核心定理锚点 | 直接/间接扇入规模 | 横跨的真实领域（已机检落地） |
| :--- | :--- | :---: | :--- |
| **`C2-HORIZON` · `境/裂蕴`** | `agreeRefutesClosedCert` & `wideningRefinesSeparates` | **19 直接 + 5 经由精窗 = 24 边** | 生态渔场、大模型评测伪装、注意力压缩失明、无常时变冻名、强行齐同盲区、语义比较、自由适应墙、三尺度宏子 |
| **`C2-FIREWALL` · `二不推`** | `ParamIndep.notEntails` (`独⊭`) & `soundPrefixMonitorPassesBad` (`验⊭`) | **10 直接边**（各 `5` 边） | 训练有限数据、注意力优先级、无常动力学、人机场共在、自由适应架构全部受此二界硬锁 |
| **`C2-PERSIST` · `极/守耗`** | `neutralPairGfpViability` | **4 直接边**（+ 诸多 `RelationalGenesis` 引用） | 耗散开放器、单极枯竭 vs 共轭循环、多微子涌现大 `子`、场象引导、残差总线与耦合共生 |
| **`C2-OPEN` · `展/开维`** | `gapUnsaid` & `endogenousSigmaGenesis` | **7 直接边**（相互级联） | 对角开放、无常生存窄廊、新漂移内生造轴、复合冲突辟新维、开放生成节律 |
| **`C2-COVER` · `覆/反序/鸽笼`** | `totalRefutesCrossedRelations` & `natPigeonholeBounded` & `coverTwistHolonomyRefutesGlue` | 多域枢纽（含 `Learning`） | 复调和谐反标量坍缩、有界容迫特征碰撞、多片图册莫比乌斯环戾 |

### 4.2 代表性定律与全量凝结节点复用杠杆实测审计（MDL Audit `[实测]`）

> **机测说明（`measured: true` 已回填）：** 下表由 Track A（[`daoli-wen-core`](../../../wen/crates/daoli-wen-core/src/coalesce.rs) `gate4_lean4_export_and_mdl_json_report`）在空白 `Env::new()` 上对 `00..04` 五个 `.wenc` 文件实际统计，并与 [`compression_tree_v1.json`](../../../wen/spec/compression_tree_v1.json) 同步（`cargo test` 逐节点比对 JSON 文本，`verify_compression_tree.py` 复核全部恒等式与合计）。口径即 [`CausalCompression.lean`](../../../formal/Dao/Core/CausalCompression.lean) 的 `EarnsCoalescence`：`c_def + k·c_ref + c_drift < k·c_inline`，取 `c_ref = 1`、`c_drift = 0`。
>
> - `c_def` = 契约成员（辖 + 律）的原始核 AST 节点（归纳型含构子类型）。律也计入：引用律而不为律付费会低估定义代价。
> - `uses`（`k`）= 契约外声明对成员（含成员归纳型的构子/递归子）的全部 `Const` 引用位点。
> - `inline_total_cost`（`Σ c_inline`）= 把**这一个**契约从码本中移除后每个位点的内联代价：`Def` 取其体、`Theorem` 取其证明项、归纳型取整条声明、构子/递归子取其类型，其中对**本契约其他成员**的引用逐层再展开，对**契约外**常量一律记 `1`，避免把别的契约的节省记到本契约名下。
> - `coalesced_total_cost` = `c_def + k`；`net_savings` = `max(inline − coalesced, 0)`；`is_terminal` ⇔ `k = 0`。
>
> **门禁（fail-closed）：** `verify_coalescence` 拒绝任何非终端的**零杠杆别名**（`inline ≤ k`，即每位点展开不超过 `c_ref = 1`，由 `zeroLeverageAliasNotOptimal` 永不挣得）；被引用而未挣得的契约照实报告、不拒收。`gate1` 与 `gate4` 对 `00..04` 跑这一形式；严格形式 `verify_coalescence_strict`（任何未挣得的非终端契约皆拒）由 `gate5` 在小例上检验：三次引用的 `别名 := 真` 两道门均拒，只被引一次的实体契约普通门放行而严格门拒绝，被引九次的同一契约挣得并过严格门。

> **为何旧表作废：** 旧表把「完全展开 AST」除以「1 + 辖数 + 律数」，分母与复用无关，任何契约都显得压缩百倍以上；旧 `tier5_emergence_master` 中 17 条从未使用的 `若` 绑定只为把各定理拉进单根导出锥，现已删除，改由整库导出覆盖全部纯 `S1` 定理。

| 代表定律（及所属 `Wen-Core` 凝结契约） | `Tier 0` 原生展开估算 | 凝结后 Tier 调用估算 | 折叠了哪几重结构复杂度？ | 所属契约实测 `c_def + k` / `Σ c_inline` | 所属契约杠杆比（`x100` 无浮点） |
| :--- | :---: | :---: | :--- | :---: | :---: |
| **1. `器守不竭`**<br>(`neutral_pair_gfp_viability` ∈ `C2-PERSIST` `极/守耗`) | 约 180–300 AST 节点 | `Tier 2`：~15–25 节点<br>（`C1-SCALE` $\Rightarrow$ `C2-PERSIST.Gfp`） | 折叠了 `Nat` 算术细节 + `OrderedScale` 消去律 + Knaster–Tarski 非直谓存在见证生成 | `6,244 / 27,506` | **`4.40×`** 挣得 |
| **2. `子蕴精确对偶`**<br>(`zi_coherence_iff_yun_no_split` ∈ `C3-ZI` `子`) | 约 400–700 AST 节点 | `Tier 3`：~20–30 节点<br>（`子连贯` $\leftrightarrow$ `子蕴无裂`） | 折叠了 `C2-HORIZON` 裂蕴反证构造 + `C2-PERSIST` 存续双射 + 五判准结构包 | `9,696 / 116,718` | **`12.03×`** 挣得 |
| **3. `三尺度内蕴上透`**<br>(`inner_split_penetrates_macro` ∈ `C3-ZI` `子`) | 约 800–1500 AST 节点 | `Tier 3`：~30–45 节点<br>（复合商窗裂蕴穿透） | 折叠了两级商空间复合 + 嵌套原像因子分解与跨尺度裂蕴见证 | `9,696 / 116,718` | **`12.03×`** 挣得 |
| **4. `残差总线 vs 收缩抽干`**<br>(`pure_chain_drains_vs_residual_preserves` ∈ `C5-ORGANS` `神经机官`) | 约 1000–2000 AST 节点 | `Tier 5`：~25–40 节点<br>（`单收缩链 ⊥极` vs `残差 ∈ 守耗`） | 一次性复用 `C1-NAT` 归零引理 + `C2-UNFOLD` 轨迹 + `C2-PERSIST` 存续核 | `23,399 / 3,507` | `0.14×` 未挣得（仅被总契引用，见读法） |
| **5. `极小因果商`**<br>(`minimal_causal_quotient_universal` ∈ `C5-ATTN-COMP` `注/缩`) | — | `Tier 5`：经 `Gfp` 的双模拟商 | 折叠了 `C2-PERSIST` 大不动点 + `C2-ISO` 商泛性质 + 读/步/施三重一致 | `43,661 / 66,926` | **`1.53×`** 挣得（仅经总契，见读法） |

**`Wen-Core` 24 个已凝结契约全量实测总账（`gate4_lean4_export_and_mdl_json_report`；`00..04` 五个 `.wenc` 模块，即 `Tier 1–5` 全部 `0`-ax 节点）：**

| 契约 ID（= 树节点 ID） | `zh_handle` | `en_handle` | `owned / laws` | `c_def` | `uses` (`k`) | `inline_total_cost` | `coalesced_total_cost` | `net_savings` | 杠杆比 | 挣得杠杆 | 终端 |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `C1-LOGIC` | `空单然否非分合有同` | `LogicPrimitives` | `15 / 12` | `1,082` | `27,104` | `508,290` | `28,186` | `480,104` | `18.03×` | 是 | 否 |
| `C1-NAT` | `数` | `Nat` | `13 / 65` | `14,064` | `23,195` | `3,552,518` | `37,259` | `3,515,259` | `95.34×` | 是 | 否 |
| `C1-SCALE` | `量` | `OrderedScale/Value` | `8 / 4` | `1,480` | `537` | `317,136` | `2,017` | `315,119` | `157.23×` | 是 | 否 |
| `C2-UNFOLD` | `动/闭` | `Process/Closed` | `7 / 4` | `1,117` | `629` | `34,105` | `1,746` | `32,359` | `19.53×` | 是 | 否 |
| `C2-HORIZON` | `境/蕴/裂蕴` | `Horizon/Fiber/FiberSplit` | `19 / 16` | `7,298` | `3,083` | `288,349` | `10,381` | `277,968` | `27.77×` | 是 | 否 |
| `C2-PERSIST` | `极/守耗` | `FixedPt/Viability` | `12 / 10` | `5,487` | `757` | `27,506` | `6,244` | `21,262` | `4.40×` | 是 | 否 |
| `C2-SURGERY` | `施/写隔离` | `Surgery/WriteIsolated` | `7 / 5` | `3,546` | `13` | `1,430` | `3,559` | `0` | `0.40×` | 否 | 否 |
| `C2-COVER` | `覆/环贯环戾` | `Cover/Holonomy/AntiRank` | `27 / 37` | `29,176` | `36` | `12,722` | `29,212` | `0` | `0.43×` | 否 | 否 |
| `C2-OPEN` | `展/敞位` | `Openness/Unfolds` | `4 / 12` | `3,133` | `68` | `11,545` | `3,201` | `8,344` | `3.60×` | 是 | 否 |
| `C2-FIREWALL` | `二不推` | `Firewalls` | `3 / 4` | `1,238` | `0` | `0` | `1,238` | `0` | `0.00×` | 否 | 是 |
| `C2-ISO` | `归契属` | `QuotIsoEmbed` | `4 / 2` | `1,390` | `21` | `3,897` | `1,411` | `2,486` | `2.76×` | 是 | 否 |
| `C3-ZI` | `子` | `ScaleUnit` | `13 / 6` | `9,451` | `245` | `116,718` | `9,696` | `107,022` | `12.03×` | 是 | 否 |
| `C4-DBLIND` | `双盲` | `DoubleBlindness` | `0 / 3` | `1,750` | `1` | `685` | `1,751` | `0` | `0.39×` | 否 | 否 |
| `C4-HE` | `和` | `PolyphonyVsUniformity` | `0 / 4` | `3,947` | `1` | `505` | `3,948` | `0` | `0.12×` | 否 | 否 |
| `C4-KAIWEI` | `开维` | `OpenDimExtension` | `32 / 8` | `9,053` | `161` | `1,676,465` | `9,214` | `1,667,251` | `181.94×` | 是 | 否 |
| `C1-INT-RAT` | `整/理数/区间` | `Int/Rat/Interval` | `53 / 90` | `20,004` | `224` | `56,364` | `20,228` | `36,136` | `2.78×` | 是 | 否 |
| `C3-LIN` | `临` | `FocusSandbox` | `73 / 28` | `64,289` | `27` | `13,043` | `64,316` | `0` | `0.20×` | 否 | 否 |
| `C3-TUI` | `退` | `Epoch/Retire` | `13 / 4` | `5,118` | `123` | `5,531` | `5,241` | `290` | `1.05×` | 是 | 否 |
| `C5-COALIGN` | `敞镜/共齐` | `OpenMirror/CoAlignment` | `38 / 14` | `32,169` | `2` | `1,488` | `32,171` | `0` | `0.04×` | 否 | 否 |
| `C5-ATTN-COMP` | `注/缩` | `AttentionAndCompression` | `35 / 38` | `43,627` | `34` | `66,926` | `43,661` | `23,265` | `1.53×` | 是 | 否 |
| `C5-ADAPT` | `适/局组` | `LocalCompositionality` | `17 / 13` | `10,598` | `98` | `3,450` | `10,696` | `0` | `0.32×` | 否 | 否 |
| `C5-ORGANS` | `神经机官` | `NeuralOrgans` | `20 / 21` | `23,396` | `3` | `3,507` | `23,399` | `0` | `0.14×` | 否 | 否 |
| `C2-POSET` | `先/隔/互饲` | `CausalPoset/Feedback` | `10 / 13` | `7,836` | `0` | `0` | `7,836` | `0` | `0.00×` | 否 | 是 |
| `C3-MING-YU` | `名/喻` | `Name/LaxAnalogy` | `17 / 8` | `11,696` | `0` | `0` | `11,696` | `0` | `0.00×` | 否 | 是 |
| **全部契约合计** | — | — | — | `311,945` | `56,362` | `6,702,180` | `368,307` | `6,486,865` | — | `13 / 24` | `3` |

**读法（2026-12-11 第二轮四条车道合入、契约按 DAG 拓扑序重排、第三轮三条车道片段插入后实测）：**
- **不依赖总契也挣得（`10` 个，真实底座）。** `C1-LOGIC`、`C1-NAT`、`C1-SCALE`、`C2-UNFOLD`、`C2-HORIZON`、`C2-PERSIST`、`C2-OPEN`、`C2-ISO`、`C3-ZI`、`C4-KAIWEI`。截去 `03` 末的 Tier-6 总契（`; --- 7. Tier-6 spine` 起的全部 `柱…` 定义与 `tier6_full_spine_master`）重测（临时截断后逐字节复原，以 `cmp` 核对），它们仍全部挣得。`C4-KAIWEI` 是本轮从“终端”转入这一组的：重排后它写在 `C5-ATTN-COMP` 之前，其内生 Sigma 创生被第 (7) 支与 `cached_compression_opens_endogenous_dimension` 引用 `161` 处（`c_def + k = 9,214` 对 `Σ c_inline = 1,676,465`，`181.94×`）。`C2-COVER` 从这一组掉出（见下）。
- **只经总契挣得（`3` 个，诚实注记）。** `tier6_full_spine_master` 以一条 `柱…` 命题定义逐条复述其写成时每条纯 `S1` 律的陈述，于是每条律都算其契约的一次外部引用；此后补入的律没有柱。截去总契重测：`C1-INT-RAT` 被引 `122` 处（`20,126` 对 `11,858`，`0.58×`），`C3-TUI` 被引 `80` 处（`5,198` 对 `300`），`C5-ATTN-COMP` 被引 `1` 处（`C5-ORGANS` 的 `耗散迫压` 引其第 (1) 支；`43,628` 对 `7,124`），三者皆被引而未挣得；带上总契后三者“挣得”，余量最薄的是 `C3-TUI`（`1.05×`）。“把各律合陈于一条总契”算不算真正的下游复用，是口径之外的问题 `[开放]`。
- **被引用而未挣得（`8` 个，`c_def + k ≥ k·c_inline`）。** `C2-SURGERY`（`do_ch1` 被 `C5-ORGANS` 的缠施两难引用）、`C2-COVER`（第三轮补入可存续族与列表形鸽笼后 `c_def` 由 `9,034` 升到 `29,176`，而 `C5-ORGANS` 改引 `无终码` 第 (1) 支、不再直接引其鸽笼，带总契被引 `36` 处、去总契 `10` 处）、`C4-DBLIND`（`场像不尽` 被 `C4-KAIWEI` 引用 `1` 次）、`C5-ADAPT`（`二幂 / 履历` 等共被引 `98` 处，去总契 `97` 处），以及只被总契引用的 `C4-HE`、`C3-LIN`（补入 M2–M5a 后 `c_def` 为 `64,289`）、`C5-COALIGN`（补入双钟后 `32,169`）、`C5-ORGANS`。这是口径的如实读数：更多的定律尚未被别的证明复用。它们过 `verify_coalescence`（无零杠杆别名），但过不了 `verify_coalescence_strict`；全库只跑普通门，严格门由 `gate5` 在小例上检验，`wen_core_dump`（三核门 Kernel 1）同样跑普通门并把 `earning / terminal / cited_not_earning` 计数写入 `meta.json`。截去总契时，`C4-HE`、`C3-LIN`、`C5-COALIGN`、`C5-ORGANS` 皆成终端。
- **终端（`3` 个，`k = 0`）。** `C2-FIREWALL`：两条边界定理已为纯 `S1`，但它不是任何引用方契约的祖先（`C5-ATTN-COMP` 第 (6) 支因此仍内联重证），两枚壁样及引之的标本律带 `S2/S3`，任何纯 `S1` 定理都不得引用；`04` 的 `C2-POSET`、`C3-MING-YU` 尚无外部引用。
- **一事一证：五条车道合入时的去重（2026-12-11）。** 五条车道互不可见地各写了一套工具，合入后每个概念与每条律只留一处，放在引用它的所有契约共同的最上游祖先里，其余引用改指该处：有界鸽笼 `nat_pigeonhole_bounded` 原在 `C2-COVER`、`C5-ORGANS`、`C5-ATTN-COMP` 各证一遍，留 `C5-ATTN-COMP` 车道的证明（换值归纳，最短）于 `C2-COVER`，另两证及其交换 / 判定辅助退场；`Says / Unfolds / never-returns` 留 `C2-OPEN` 的宇宙多态版，`C5-ATTN-COMP` 的单宇宙副本退场；Nat 上的布尔相等 / 序判定及其可靠律（三份）、序事实（`le_zero_eq` 三份、`le_succ_self` 与 `le_succ_cases` 各两份、`le_of_eq` 两份）、有界搜索（两份）、截断减法（两份）全部收入 `C1-NAT`，严序 `严小` 自 `C5-ATTN-COMP` 下移到 `C1-NAT`；列表 `表长`（三份）、`表接`（两份）、`表映` 及其成员律收入 `C2-HORIZON`；`C5-ADAPT` 的 `奇偶步` 即 `C5-ORGANS` 的 `然异`，异或只留 `C1-LOGIC` 的 `然异`；`乘换二` 是 `乘换` 的特例而退场。原先不属任何契约的 `00` 中 Nat 律与乘法律、`03` 开头的算术引理与 `乘一右`、`乘继消` 收为 `C1-NAT` 成员，`同双映 / 然反 / 然合 / 二元迁` 收为 `C1-LOGIC` 成员，`加差传 / 叉乘加保逾` 收为 `C1-INT-RAT` 成员。车道的母律陈述无一改变（`no_ultimate_static_codebook` 第 (5) 支以一个参数换序的 λ 转接 `unfolds_never_returns`）。第二轮合入时续行此律：`C1-INT-RAT` 与 `C5-ATTN-COMP` 车道的 Nat 形状（`加错换`、`积和倍`、`双积结`、`双积分`、`乘继逾消`、`偶奇分`、`增倍`、`一逾二`、`五不逾二`）收入 `C1-NAT`；`然不自反` 自 `C2-COVER` 移入 `C1-LOGIC`，`展例不归` 改引它；`覆转|cover_transport` 与 `然异` 同体，已并入 `然异`（只动定义体与 `环行定点` 的证明，未改任何定律陈述与柱文）；`约施|reduced_do_ch1` 与 `施一|do_ch1` 同体，已删去，`施商合` 的陈述改写为 `施一`；第三轮片段 `r3-lin` 的 `翻若|toggle_if` 即 `然异`，已删去。`00..04` 无重名符号与重名契约（`lawvere_gap_unsaid` 与 `wall4_stratified_quote_witness` 陈述同一，后者是 `展隙` 在第 `2` 层引语下的唯一正见证，保留）。
- **结构调整（Stage B）。** `Box / Closed` 从 `C2-HORIZON` 移入新契 `C2-UNFOLD`；二通道反例 `passive_closed_not_entails_surgical` 从 `C2-PERSIST` 移入新契 `C2-SURGERY`；`二幂 / 二幂正 / 幂大于己` 与 `履历` 从 `C5-ORGANS` 移入 `C5-ADAPT`；`列表 / 在表 / 切片族 / 焦蕴` 归 `C2-HORIZON`，原 `C4-HE ↔ C5-ATTN-COMP` 互依不再存在。`gate6_contract_dependency_dag_matches_spec` 核对每条跨契约依赖（含经由无契约辅助声明的传递依赖）都指向本 DAG 中的祖先。**书写次序（2026-12-11 第二轮）：** 此前无人核对契约在 `00..04` 中的书写次序与 DAG 是否相容，实际不相容，五处前驱写在后继之后（`C2-ISO` 在 `C3-ZI` 与 `C5-ADAPT` 之后，`C4-DBLIND` 在 `C4-HE` 之后，`C4-KAIWEI` 在 `C5-ATTN-COMP` 之后，`C5-ATTN-COMP` 在 `C5-ADAPT` 之后），另有两处成员散落在别的契约段中（`C2-PERSIST` 的 `Lfp / Gfp` 写在 `00` 末、早于其前驱 `C2-UNFOLD` 与 `C2-HORIZON`；`C5-ATTN-COMP` 的成员 `汇线成焦` 写在 `02`、早于其前驱 `C1-INT-RAT`），致使后继永远引不到这些契约。以最少的五次整段移动改正：`C2-ISO` 移到 `01` 末，`C4-DBLIND` 与 `C4-KAIWEI` 自 `04` 移入 `02`（`C3-ZI`、`C4-DBLIND`、`C4-HE`、`C4-KAIWEI`），`C5-ADAPT` 与 `C5-ORGANS` 自 `02` 移到 `03` 的 `C5-ATTN-COMP` 之后；`Lfp / Gfp` 移到 `01` 的 `C2-PERSIST` 段首，`汇线成焦` 移回 `C5-ATTN-COMP` 段内。现写序为 `00`：`C1-LOGIC`、`C1-NAT`、`C1-SCALE`；`01`：`C2-UNFOLD`、`C2-HORIZON`、`C2-PERSIST`、`C2-SURGERY`、`C2-COVER`、`C2-OPEN`、`C2-FIREWALL`、`C2-ISO`；`02`：`C3-ZI`、`C4-DBLIND`、`C4-HE`、`C4-KAIWEI`；`03`：`C1-INT-RAT`、`C3-LIN`、`C3-TUI`、`C5-COALIGN`、`C5-ATTN-COMP`、`C5-ADAPT`、`C5-ORGANS` 与 Tier-6 总契；`04`：`C2-POSET`、`C3-MING-YU`。`gate6` 另断言每个契约的 DAG 前驱其 `凝` 块与全部成员都写在该契约任何成员之前，写序不再能漂移。无一处因契约真引非祖先而须改 DAG。莫比乌斯环戾两证已在 2026-12-11 收于同一 `CoverSite`（`cover_twist_holonomy_refutes_glue` 的“无全局截面”一支直接引用 `cover_mobius_holonomy_refutes_global`）。
- 全库声明 `325,763` 个原始核节点，完全展开透明定义后 `12,334,644` 个（展开比 `37.86×`；`立封` 定义不展开）。全库 `3` 道 `立封` 屏障（`C1-INT-RAT` 的 `封量`；`C2-FIREWALL` 的两枚壁样 `验录样`、`愿向样`）。

---

## 第五部分 · 协调冲刺协同架构（Track A · Track B · Track C）

为同时打通**纯正引擎实现（Track A）**、**压缩母定理形式化（Track B）**与**压缩树设计及机器注册表（Track C）**，本轮重构按严格互不重叠的路径边界协同推进：

### 5.1 Track A · `Wen-Core` 空白核引擎与双射皮肤（*已合龙交付件*）
- **交付路径**：[`wen/crates/daoli-wen-core/`](../../../wen/crates/daoli-wen-core/Cargo.toml)、[`00_c0_bootstrap.wenc`](../../../wen/wen-core/00_c0_bootstrap.wenc)、[`01_c1_four_laws.wenc`](../../../wen/wen-core/01_c1_four_laws.wenc)、[`02_c2_emergence_and_genesis.wenc`](../../../wen/wen-core/02_c2_emergence_and_genesis.wenc)、[`03_c3_compression_and_iso.wenc`](../../../wen/wen-core/03_c3_compression_and_iso.wenc)、[`04_c4_complete_tree.wenc`](../../../wen/wen-core/04_c4_complete_tree.wenc)（*不改动 `daoli-kernel-v2` 冻结基线语义*）。
- **核心构造**：
  1. **零预装空白 `daoli_kernel_v2::Env` 启动**：彻底绕开 [`prelude.rs`](../../../wen/crates/daoli-wen4-elab/src/prelude.rs) 的宿主内置 `Nat/Bool/DLe`，直接从 `K0-SORT + K0-PI + K0-IND + K0-WALL` 现场构造并验证 `435` 条纯 `S1` 定理（以 `tier6_full_spine_master` 合陈 `00..03` 全部支柱，由 `export_workspace_pure_s1_with_report` 整库导出为单个零公理 `import Init` Lean 4 文件并通过 `lean -DwarningAsError=true`；含 `C2-FIREWALL` 的两条边界定理 `finite_prefix_not_entails`、`param_indep_not_entails`，代表律如 `nat_scale_satisfies_laws`、`agree_refutes_closed_cert`、`neutral_pair_gfp_viability`、`zi_coherence_iff_yun_no_split`、`pure_chain_drains_vs_residual_preserves`、`minimal_causal_quotient_universal`、`coalescence_leverage_gain_iff`），另有 `2` 条引用壁样的 `S2/S3` 标本律（`observed_verdict_specimen_bivalent`、`stance_target_specimen_not_entailed`），共 `437` 条。
  2. **表示无关 Core Compression IR**：每个凝结节点必须通过自证接口门禁（`verify_coalescence`，含零杠杆别名剃刀；被引而未挣得者照实报告，严格门 `verify_coalescence_strict` 见 §4.2）方可进入符号表，同时零浮点精确统计复用杠杆 `c_def / uses / inline_total_cost / coalesced_total_cost / net_savings / earns_leverage / is_terminal`（已回填 §4.2 与 `compression_tree_v1.json`）。
  3. **严格双向双射皮肤（`zh ↔ Core IR ↔ en`）**：中文单字句柄与极简英文句柄同态对应同一 Core 节点，同一份 Core 构造在双语皮肤下产生**逐比特一致**的 `"DCERT\x02"` 证书与 SHA-256 哈希。
  4. **纯单语皮肤 + 外置 `SkinMap`（零跨语泄漏）**：`project_module_pure` 把 `00..04` 投成纯 `zh`（零 `|`、零英文全局名、凝结契约只留 `zh_handle`）与纯 `en`（零 CJK 字符）；另一侧只经外置 [`skin_map.json`](../../../wen/wen-core/skin_map.json)（`SkinMap::from_registry(..).to_json()`，`1,068` 个符号对 + `24` 组 `node_id ↔ zh_handle ↔ en_handle`）由 `parse_module_with_skin_map` 与 `elaborate_modules_with_skin_map` 恢复。`gate3` 对全部 `437` 条定理验：内联 zh、纯 zh、纯 en、纯 zh→纯 en→纯 zh 往返四路的 `"DCERT\x02"`、`"DGOAL\x02"` 与 SHA-256 逐字节同一，往返源文本逐字同一，`skin_map.json` 与注册表重生成逐字一致。为此 `量立|OrderedScale.mk` 的四个与全局名同名的局部字段改名（`add → plus`、`le_refl → refl_le`、`le_trans → trans_le`、`add_le_add → plus_mono`；de Bruijn 项不变，证书不变）。
  5. **`立封` 抽象屏障（`transparent: false`）**：`03` 的 `C1-INT-RAT` 收 `封量型|SealedScale`、`封量|sealed_nat_scale`（`立封`）与 `封标|sealed_scale_of`，接口律 `封律消|sealed_scale_cancel`（右消去）与 `封律一|sealed_scale_unit`（单位 `= 1`）。体（`数自证入量`、`逾右消`、`同反`）只在声明 `封量` 时过核一次；此后 `daoli-kernel-v2` 永不 δ 展开 `封量`，下游 `封一非零|sealed_unit_ne_zero` 与 `封消一|sealed_cancel_unit` 只能用这两条律，并经 `柱…` 与 `tier6_full_spine_master` 引用。`gate2 (h)` 验：对 `立封` 常量用 `Eq.refl` 硬拆封被核以 `KernelErrorV2::TypeMismatch` 拒绝，而同体的 `立定` 孪生体被接受。**诚实边界**：屏障由本核强制；`export_v2_to_lean4` / 整库导出对 `立封` 仍输出 Lean `def`（Lean 侧可展开），所以 Lean 编译只证这些项在 Lean 中良型，不证 Lean 侧也守此屏障。`verify_coalescence` 逐契约记 `opaque_barrier_count`，全库 `total_opaque_barriers = 3`（`C1-INT-RAT` 的 `封量` 与 `C2-FIREWALL` 的两枚壁样 `验录样`、`愿向样`；`gate4` 断言 `>= 1` 并与 `compression_tree_v1.json` 的 `mdl_accounting.totals.opaque_barriers` 对齐）。**另一条诚实边界（`daoli-kernel-v2` 的 iota 缺陷，2026-12-11 已修，提交 `5c66dc3d92`）：** 修前，[`check.rs`](../../../wen/crates/daoli-kernel-v2/src/check.rs) 的 iota 步为下标归纳族的递归字段构造归纳假设时有三处错：代入指标项的循环逐轮递增目标下标，而 [`term.rs`](../../../wen/crates/daoli-kernel-v2/src/term.rs) 的 `subst_var` 每次代换后已把更高的下标降一，于是从第二轮起换掉的是错的变量；代入值没有越过高阶递归字段的内层绑定做移位；紧随其后构造绑定域的循环重复了同样的错。后果有两类，均已复现为测试：一类正确证明被拒（如带长度向量上本应由 `refl` 成立的 `len (cons a v) = succ (len v)`）；一个非严格正的归纳声明被接受（正性检查读的是字段类型的弱头范式，错的归约把含该归纳型的指标丢掉了）。修复把两处调用改走同一个辅助函数 `instantiate_prefix`（每轮代换同一个下标，代入值按深度移位），回归测试在 [`iota_indexed_ih.rs`](../../../wen/crates/daoli-kernel-v2/tests/iota_indexed_ih.rs)，含“同族上的假等式仍被拒”的反例；落地前串行通过了 v2 及其 WASM 构建、`daoli-wen-referee`、`daoli-wen4-elab`、`daoli-wen4-goal` 的测试、本库六道门与三核门。**仍未确立的：** 修前的内核能否被用来证出假定理。认真尝试过几类构造都被拒；“推不出”的理由（错的只在归纳假设里递归子调用的指标参数与包裹 λ 的域，归约从不读这两处）是论证，不是证明，也没有审过 `dcert.rs` 与 crate 外的调用方。`00..04` 修前无一处触发它（`C2-POSET` 的因果链当时为此改用列表，现在可以按下标族重写，尚未重写）。另：静态门的 `frozen_kernel_sha256` 钉的是 v1 的 WASM 产物，`daoli-kernel-v2` 的源码目前没有哈希守护。
  6. **Rust + WASM + Lean 三核门**：[`wen_core_dump`](../../../wen/crates/daoli-wen-core/src/bin/wen_core_dump.rs)（Kernel 1）从空 `Env::new()` 详述 `00..04`、跑 `verify_coalescence`、以 `verify_dcert_v2_against_goal` 原生复核总契与 `C2-FIREWALL` 两条 `S2/S3` 壁样标本律的 `"DCERT\x02"` / `"DGOAL\x02"`，并把纯导出拒收的项（恰为四项壁样，皆 `Tainted`）写入 `meta.json`；[`test_wen_core_3kernel.mjs`](../../../wen/tests/test_wen_core_3kernel.mjs) 再以零导入 `daoli_kernel_v2_wasm.wasm`（Kernel 2）复核同一字节并拒绝 1 比特篡改，最后在 Cargo 退出后以真 Lean 4（Kernel 3）编译整库导出，`#print axioms` 对 `104` 条关键定理（含 `C2-FIREWALL` 的两条边界定理、`prec_asymm`、`double_blindness_no_omniscient_zi`、`endogenous_sigma_genesis`，第一轮五条补全车道的 `39` 条母律，第二轮的双钟、展开见证与空位律、缓存压缩诸律、第 (7) 支与七支合取、`Int / Rat` 首要律，及第三轮片段的 `14` 条母律）报告无公理。

### 5.2 Track B · 因果压缩与学习桥 Lean 形式化（*已合龙交付件*）
- **交付路径**：[`CausalCompression.lean`](../../../formal/Dao/Core/CausalCompression.lean)（`0`-ax `Init`-only）、[`CompressionBridge.lean`](../../../formal/Dao/Learning/CompressionBridge.lean)（*经 `check_architecture.py` 架构纯度守护*）。
- **核心定理**：
  1. [`CausalCompression.lean`](../../../formal/Dao/Core/CausalCompression.lean) 零公理证成 **4 条反例剃刀**（`degenerateConstantNotFaithful`、`coCauseCorrelationTornBySurgery`、`zeroLeverageAliasNotOptimal`、`crossedContextNoSingleOptimalCodebook`）与 **5 大母定理**（`minimalCausalQuotientUniversal` + `paretoFrontierNoGlobalCodebook`、`coalescenceLeverageThresholdIff`、`hierarchicalCompressionBeatsFlat`、`alphaRepresentationInvariance`、`noUltimateStaticCodebook`）。
  2. [`CompressionBridge.lean`](../../../formal/Dao/Learning/CompressionBridge.lean) 证成神经网络学习桥接定理（`grokkingPhaseTransitionInstantiatesCausalQuotient`、`leapStaircaseInstantiatesHierarchicalCompression`、`superpositionOverloadTradeoff`），明确标定 `0`-ax 结构定理与 `3`-ax 连续分析边界。

### 5.3 Track C · 本蓝图与机器 DAG 事实源（本交付件）
- **交付路径**：本文档（`docs/design/wen-compression-tree/BLUEPRINT.zh.md`）、[`docs/design/README.md`](../README.md) 索引入口、[`wen/spec/compression_tree_v1.json`](../../../wen/spec/compression_tree_v1.json) 与 [`wen/spec/verify_compression_tree.py`](../../../wen/spec/verify_compression_tree.py)。

---

## 第六部分 · 依赖反查、诚实红线与施工门禁

### 6.1 四项架构反查清单（施工门禁）

1. **零循环依赖反查**：整张树严格满足拓扑序 `pred.tier <= node.tier` 且全图严格无环（`verify_compression_tree.py` 通过 Kahn 拓扑排序硬校验）。
2. **零内置黑盒反查**：目标状态下，[`prelude.rs`](../../../wen/crates/daoli-wen4-elab/src/prelude.rs) 不再向证明环境预装 `Nat / Bool / DLe / Rat` 或任何算术引理——全部由 `Tier 1` 源文件用 `K0-SORT + K0-PI + K0-IND` 现场生成并入库。
3. **零骨架拐杖反查**：彻底删掉或硬禁用 [`elab.rs`](../../../wen/crates/daoli-wen4-elab/src/elab.rs#L7165) 的 `build_relational_skeleton_ty_and_proof`；任何一条定理都必须以**完整未降维的目标类型**送入 `daoli-kernel-v2` 做独立核验。
4. **双防火墙硬锁反查**：壁标记一项**不经证明而立的方式**，不标记它谈论的话题。凡真正依赖经验观测（`验`）、价值立向（`愿`）、传闻（`闻`）、未证停机的运行（`运`）或分析桥（`归图`）而立的声明，以及引用它们的一切声明，必须保留对应 `WallTaint` 比特，绝不导出为 `0` 公理 `理 [S1]` 定理。**关于**这些边界的定理，若自显式前提有完整证明（如 `finite_prefix_not_entails`、`param_indep_not_entails`），是纯 `理`，照常导出。

### 6.2 三阶段最小施工路线

1. **Phase 1 · 剥离表皮与极简 Core Compression IR（Track A + Track C）**：建立表示无关 Core IR 与双射投影器（`单字《文》 ↔ Core IR ↔ 极简英文`），上线凝结门禁与 AST 节点计数。
2. **Phase 2 · `Tier 0 → Tier 1 → Tier 2` 零黑盒、零拐杖真自证原型（PoC）**：在空白 `daoli_kernel_v2::Env`（零 `prelude.rs` 预装）内自证 `Nat -> OrderedScale`、`agreeRefutesClosedCert` 与 `neutralPairGfpViability`，验证双语皮肤同证等价切换并回填 §4.2 MDL 实测数据。
3. **Phase 3 · 逐级上长至 `子 / 临 / 和 / RelationalGenesis`**：把 `Tier 2` 剩余核心 → `Tier 3`（`子 ↔ 蕴`、`临`、`喻`）→ `Tier 4`（`双盲`、`和`、`开维`）→ `Tier 5` 中全 `0` 公理的 [`RelationalGenesis.lean`](../../../formal/Dao/Learning/RelationalGenesis.lean) 与 `Dao.Core.CausalCompression` 逐块迁入活《文》压缩树。**现状（2026-12-11，第二轮四条车道合入、契约按 DAG 拓扑序重排、第三轮三条车道片段插入、两条边界定理改为纯 `理` 后）：** `Tier 1–5` 全部 `24` 个 `0`-ax 节点已各有一个 `(凝 ...)` 契约并实测，`00..04` 共 `437` 条定理（`435` 条纯 `S1`，另 `2` 条是引用壁样的标本律）。契约的书写次序是本 DAG 的拓扑序，由 `gate6` 检查。各节点与 Lean 之别在其 `epistemic_detail` 与 §3 规格卡中逐条注明。**尚未移植的全部前沿**（此处一处列全）：
   - `C3-LIN`：M5b `calibratedMingShiftReopensOpenLocusZeroS1Impact`（需 `SituationOperator` 的 `SitOp`、`LueGuard`、`trustBadgeClamp`，本契祖先中无对应；它不属 `macroZiBoundedRehearsalSection`，M1–M5a 已由 `macro_zi_bounded_rehearsal_section_full` 移植）；
   - `C5-ORGANS`：`pureChainDrainsVsResidualBusPreserves` 第 3 部分（`Int` 上的 Lipschitz 残差栈，需 `Dao.Core.Arithmetic.residualStackUniformFloor`，`Wen-Core` 无对应）；`finiteTrainingPrefixNeverCertifies`、`relationalGenesisNotEntailsOrientation` 与以它们为合取的 `relationalGenesisMasterTheorem` 尚未移植（`验 ⊭ / 独 ⊭` 边界定理的实例；原以为纯 `理` 副本会洗去污点而有意不移植，但有完整证明的边界定理本身是纯 `理`，故可以移植，尚未做）；
   - `C5-ATTN-COMP`：具体见证 `staleTokenGenesisWitness`、`triSliceFocalEmergenceWitness`、`focusIsCutRelative`、`compiledTwoSliceWitness`、`tokenDriftDecompressionWitness`、`hierarchicalCompressionWitness`；`novelDriftRefutesOldSlices` 不移植（`agreeRefutesClosedCert` 在一个动态纤维裂上的实例，内容已在 `闭蕴破证`）；`attentionZoomInVsZoomOutDuality`（纯 `And / Or` 恒等式）与 `attentionGeometryNotEntailsNormativePriority`（`独 ⊭`，带 `愿` 污点）不作纯 `理` 移植；
   - `C4-KAIWEI`：`endogenousGenesisHealsSplit` 与母引理 `endogenousGenesisOfAgreeWitness`（`DynamicFiberSplit.ofAgreeWitness` 即构子 `动裂立`，不另立）；内生开维只移植于宇宙 `零`；
   - `C4-KAIWEI` 的 `StageOpenCert` 三票门不作为定律移植：第 1 票的内容已在开维截面字段中，第 2、3 票内核接受任何正规形为 Pi 或应用的已证命题，没有可陈述的内容；
   - `C2-OPEN` 的 `Unfolds.incomplete` 与 `C5-ATTN-COMP` 的 `novelDriftRequiresEndogenousGenesis` 在 Lean 中即重述（前者不用其 `Unfolds` 参数、证明即 `gapUnsaid`；后者原样返回 `endogenousSigmaGenesis`），故有意不移植；
   - `C1-INT-RAT`：零分子的 `符倒` 返回任意值 `(0, D)/1`，无律用它；左侧加乘保序未单列（由交换与保等价即得）。

### 6.3 交接：下一批怎么取、门怎么跑、常见的坑

本节写给没看过 2026-12-10 至 12-11 这一轮的人：读完它和 §4.2、§5.1、§6.2 就能接着做。一天之内库从 `167` 条长到 `437` 条，做法是三轮并行车道加一个合入者；当天的工作底稿在临时目录里，已删，凡要用的都抄在这里。

**一、现状（`main`，2026-12-11 15:00 前后）**

- **数目。** `00..04` 五个模块共 `929` 条顶层声明，其中 `437` 条律：`435` 条纯 `S1`，整库导出为一个只 `import Init` 的 Lean 文件、零公理；另 `2` 条是引用壁样的标本律（`验录二值样`、`愿向样不推`）。`24` 个契约，`13` 挣得、`3` 终端、`8` 被引而未挣得（§4.2）；`3` 道 `立封`；`skin_map.json` `1,068` 个符号对；三核门对 `104` 条关键定理查 `#print axioms`。各模块行数：`00` `1,022`，`01` `2,762`，`02` `1,139`，`03` `6,257`，`04` `520`。
- **按契约的布局与写序。** 模块里的写序就是规格 DAG 的一个拓扑序，契约名单见 §4.2 末“书写次序”一条。`gate6` 断言两件事：每条跨契约依赖（含经由无契约辅助声明的传递依赖）指向规格里的祖先；每个契约的前驱，其 `凝` 块与全部成员都写在该契约任何成员之前。所以只要 `gate6` 绿，写序就不会再漂。各契约的成员不与别的契约的成员交错。不属任何契约的声明有 `72` 条（`16` 条律、`56` 条定义），其中 `40` 条是 Tier-6 总契（`39` 个 `柱…` 定义与 `全脊总契|tier6_full_spine_master`），其余 `32` 条是写在某契约段首的辅助（如 `积首`、`三阶…`、`动象…`、`子蕴正推`），以及写在 `C1-INT-RAT` 之后、只被总契引用的 `封一非零`、`封消一`。
- **内核的两次修。** `daoli-kernel-v2` 的 iota 缺陷修于 `5c66dc3d92`（经 Ren 同意，合入 `e29f3e73d2`；内容与仍未确立的事见 §5.1）。之后协调线落了 `f43f19ece7`：纯 `理` 污点下登记一个没有值的类比桥（`AnalogyBridge` 的设定）被拒（`E-POSIT-UNDER-LI`），除非准入时构造出它类型的一个居民；验证结果新增 `is_pure_badge()`，只看污点读“纯”的调用方列在协调线的路线记录里；语料证书字节不变。本分支在合入这两处之后重跑过 `daoli-kernel-v2` 全部测试（含 `iota_indexed_ih`、`posit_under_li`）与六道门，全过（六门 `2,537` 秒）。
- **两条边界定理。** `验不推常|finite_prefix_not_entails`、`独不推义|param_indep_not_entails` 自显式前提有完整证明、锥全纯，现为纯 `理`，导出并在三核门的关键定理里（`af77fe18ea`）。防火墙的 fail-closed 检验改在真正立于墙上的东西上做：`.wenc` 没有公理或设定的写法，所以两枚标本是值被设定而非推出的 `立封` 数据 `验录样`（`验`，一次记录下的监视读数）与 `愿向样`（`愿`，一个选定的评价目标），各被一条同墙的律引用。`gate2` 示内核拒绝引用它们的 `理` 律，`gate4` 与三核门核对被排除的恰是这四项。`C2-FIREWALL` 不是 `C5-ATTN-COMP` 的祖先，所以无终码第 (6) 支仍内联重证。
- **逐律对照表** [`wen_core_dao_map_v1.json`](../../../wen/spec/wen_core_dao_map_v1.json)：`173` 条律对到具名的 Dao 声明，`7` 条 `unmapped_yet`，`257` 条辅助（合计 `437`）。每条都把两边陈述并排读过（`checked: statements_compared`）。`relation` 的读法（经固定的载体编码之后比较陈述）：`same` 双向可推，不增删前提与结论（`103` 条）；`specialisation` Lean 推出《文》，《文》是 Lean 在受限数据上的形（宇宙 `零`、固定的两通道或具体载体，`25` 条）；`weaker` Lean 推出《文》，《文》丢了 Lean 的某些结论或方向（`20` 条）；`stronger` 《文》推出 Lean，加了结论或去了前提而不缩小一般性（`8` 条）；`variant` 两边互不显然可推（`17` 条），`difference` 字段说为什么。`review_flags` 记主干审阅给 Lean 一侧的判语（拼接合取、副本、近于恒真等）。§6.4 第 3 问的 `18` 个 `private` 目标也记在这个文件里。
- 尚未移植的前沿只在 §6.2 列，此处不重复。

**二、还欠的**

1. **`.wenz` 一侧的防火墙改动**：原生语料 [`01_c1_four_laws.wenz`](../../../wen/wen-native/01_c1_four_laws.wenz) 里两条边界定理仍带 `验 / 愿` 墙，没有标本；裁判按单元发证，标本须另立单元，且 `daoli-wen-dong` 的测试正拿这两条带墙律当样本。已交协调线，并入其第四批“整库机械转进原生栈”（[`ROUTE.zh.md`](../wen-unification/ROUTE.zh.md) 12-11 15:00 条）。原生语料其余与 `.wenc` 的分歧见 §6.4 第 1 问。
2. **`daoli-kernel-v2` 源码没有哈希守护。** 静态门的 `frozen_kernel_sha256` 只钉 v1 的 WASM 产物。路线记录的裁决是：等 `SPEC-0` 定稿、v2 成为冻结的裁判时再钉。
3. **修 iota 之前的内核能否证出假定理**仍是论证不是证明，`dcert.rs` 与 crate 外调用方没有审（§5.1）。
4. **`C2-POSET` 的因果链**当时为避开 iota 缺陷改用列表，现在可以按下标族重写，尚未重写；重写会改这些律的陈述，按“已移植的陈述不在原名下改”须用新名字，旧名退场前先看对照表与桥是否引用。
5. **截去总契重测是手工的。** §4.2 的“不依赖总契也挣得”等数字靠下面四.6 的手工步骤得来，没有门；总契自己只覆盖写成时已有的律（此后补入的律无柱）。要么把这一步做成 `gate4` 的一个开关，要么决定总契的去留（它让“被引”数里混进复述，见 §4.2 读法第二条）。
6. **`72` 条无契约声明**未归属：今天 `gate6` 顺着它们追依赖所以不报错，但转原生栈时每条都要进某个单元（§6.4 第 2 问给了归属规则）。
7. **`stable_list.json` 的两行要随之更新**：`ParamIndep.notEntails` 记为 `walled`（指原生一侧，待第 1 项）；`soundPrefixMonitorPassesBad` 记为 `no_counterpart`，而对照表把 `验不推常` 记为它的 `variant`，二者要对齐一种说法。
8. **对照表的 `18` 个 `private` 目标**要由 Lean 一侧去掉 `private` 或加公开别名，桥才能点名（§6.4 第 3 问）；这是主干线的文件，移植线不改。

**三、下一批怎么取**

- **现行裁决：** 协调线 12-11 13:55 的安排是两条边界定理改墙与规格措辞更正之后“暂不取新批次，等中心落稳”（[`ROUTE.zh.md`](../wen-unification/ROUTE.zh.md)）。**在协调线明说之前不开新的移植批次。**
- **下一批的组织中心**是 Lean 新落的中心：[`Dao.Core.JointKernel`](../../../formal/Dao/Core/JointKernel.lean)（`JointKernel`、`KnowsAlways`、`fourLevels`、`jointKernelIffObservedKernel`、`reachLiftIffReadableKernelsClosed`、`knowsAlwaysIsJointIff`、`readableLiveKernelsIff` 及四状态、六状态反例）、[`Dao.Core.Unit`](../../../formal/Dao/Core/Unit.lean)（`Triple`、`Triple.body`、`ZiCore`、`Triple.bodyIffOuter`）、[`Dao.Core.LandedCatch`](../../../formal/Dao/Core/LandedCatch.lean)（渔场的可行集版本），加上 [`stable_list.json`](../../../wen/bridges/stable_list.json) 里《文》没有对应律的 `15` 条母定理：`Observation` 的 `closedIffNotFiberSplit`、`readsOffIffFibers`、`exactSummaryIffFibers`、`realizedQuotientExistsIff`、`leastOfRoom`、`optimaLackIffBounded`；`Unfolding` 的 `projectionExactIff`、`localExactIffTraceExact`；`Persistence` 的 `kernelIffGfp`、`kernelIffCert`；`Boundaries` 的 `ParamIndep.entailsIffUniversal`、`prefixFactoredClosed`、`paramIndepIffClosed`、`soundPrefixMonitorPassesBad`（已有 `variant` 镜像 `验不推常`）；`Composition` 的 `totalSafeIffNested`。只在 Wen-Core、不在原生语料的 `2` 条（`展不归`、`极小因果商`）随转原生栈进桥。中心的 `JointKernel` 在 Lean 里落在已有的 `BestSound` 上；《文》一侧应落在 `C2-PERSIST` 的 `Gfp` 与 `C2-HORIZON` 的窗上，不另立平行的核。
- **等 Lean 先重述再移植的：** 带容许轨迹类的有限日志边界 M3；存续核沿精确投影下降（M5），它将作为 `localExactIffTraceExact` 的具名推论落在 Lean 里，移植时对它、不另立；`residualStackUniformFloor` 的整数分支（§6.2 的 `C5-ORGANS` 第 3 部分）。出处：[`SPINE-REVIEW.zh.md`](../formal-spine-review/SPINE-REVIEW.zh.md) §8.6、§9.7 第 3、4 条。
- **不移植的：** 闭律迁移的 iff（M4，§9.1 判为绑定元换序，内容在 `closureStepIffReach`）；`noUltimateStaticCodebook` 与 `relationalGenesisMasterTheorem` 作为单一发现（已有的七个分句与兼容入口保留）；各模块的边界副本；自由参数的相变见证（§8.6、§8.9 顺序问题一第 3 条）。§10.3 的表说明压缩树哪些锚点正是审阅判为副本、自然数事实或近于恒真的（`C2-COVER` 两锚点、`lateMarginBreach`、`endogenousSigmaGenesis`），移植时不要再为它们加律。
- 新律落下时，同一次改动里补对照表的条目（两边陈述并排读，写 `relation` 与 `difference`）。

**四、做法：一轮怎么跑**

1. **车道按契约段分，互相看不见。** 每条车道只改一个 `.wenc` 文件里点名的契约段；同一文件的车道各占不同段，由 git 合并。
2. **合入者在挪段时，车道交片段不交分支。** 片段是两份文件：`<lane>.wenc`（新声明整块、逐字、按序，与车道提交里的一致）与 `<lane>.md`（契约 ID；要加进 `辖` 与 `律` 名单的名字，按序；块里哪些辅助其实属上游契约、属哪个；车道报告；最后一行恰为 `STATUS: complete`，两份都定稿后才写）。
3. **合入者做的事，按序：** 合并或插入片段；**去重**，每个概念与每条律只留一处，放在引用它的所有契约共同的最上游祖先里，其余引用改指该处（§4.2“一事一证”记了实例）；跑 `gate6` 与快速循环；用 `gate3` 的写出开关重生 `skin_map.json`；从 `gate4` 的 `MDL_JSON_START … MDL_JSON_END` 抄出逐契约数与合计，写进 `compression_tree_v1.json` 的 `mdl_stats` 与 `mdl_accounting.totals`，逐字照 `gate4` 打印的写（`gate4` 与 `verify_compression_tree.py` 都会逐项比对）；更新 §3 规格卡、§4.2 总账与读法、§5.1 与 §6.2 的计数；三核门的关键定理名单加入新母律；按 6 重测截去总契的数；最后跑完整六门与三核门一次。
4. **车道简报要写的（当天简报的实质）：**
   - **目标：** 列出要移植的律与它们镜像的 Lean 定理；先读 Lean 的陈述与证明，移植同一数学内容。
   - **一条律算完成：** 内核检查过的真证明项，作为 `立律` 写在点名的契约段里，并列入该契约 `(凝 … (辖 …) (律 …))`（新定义进 `辖`，新律进 `律`）。陈述要带着 Lean 定理的内容：Lean 用到 Wen-Core 没有的机器（Mathlib、实数、类型类）时，造最小的诚实构造，让同样的前提做同样的功、得同样的结论。不得削弱到平凡，不得证 `真`，不得留无用的 `若` 绑定，不得把已有律换个名字重述。Lean 本身是见证或反模型陈述时可给具体见证，一般定理保持一般。车道内无法诚实移植的不打桩，留出并在报告里写明卡在哪里；标清楚的小而真的结果胜过大而可疑的。
   - **命名：** 每个全局符号在声明处写 `中文|english`，两边在 `00..04` 全局唯一；中文边无 ASCII，英文边无 CJK（规则见 [`skin.rs`](../../../wen/crates/daoli-wen-core/src/skin.rs)）。局部绑定名不得与全局英文名相撞。
   - **纯度：** 新加的一切是纯 `理`。
   - **依赖：** 一条律只能引本契约成员或规格 `predecessors` 传递闭包里的契约成员，且只能引按 `00,01,02,03,04` 写序在它之前的东西；诚实的证明需要非祖先契约时，停下来报告，不要自己挪契约。
   - **边界：** 只改自己的一个文件、自己的段；不碰 Tier-6 总契（`; --- 7. Tier-6 spine` 起）、规格 JSON、`skin_map.json`、`wen/crates/**`（临时测试除外）、本蓝图、任何 README、`formal/` 下任何东西、`daoli-kernel-v2`；不跑 Lean 或 `lake`；不 push、不 `clean / gc / prune`、不删任何 worktree。先搜上游已有的辅助（`C1-NAT` 的 Nat 事实、布尔相等与序判定、截断减法与乘法恒等式；`C1-LOGIC` 的布尔事实与异或；`C2-HORIZON` 的列表长度、接、映与成员律；`C2-COVER` 的 `鸽笼界`；`C2-OPEN` 的 `Says / Unfolds` 与不归），绝不重声明。
   - **快速循环：** 建临时测试 `wen/crates/daoli-wen-core/tests/zz_scratch_elab.rs`，运行时按文件名排序读入 `.wenc`，`parse_module(.., Skin::Zh)`、`Elaborator::elaborate_modules`、`verify_coalescence`，出错时打印（错误里带出错的声明名）。改 `.wenc` 后无需重编，约一秒：`cargo test --manifest-path wen/Cargo.toml -p daoli-wen-core --test zz_scratch_elab -- --nocapture`。提交前删掉。下面是当天用的版本（`WENC_DIR` 指向别处的一份拷贝时就读那份；`DUPS=1` 列出类型与值完全相同的重复声明）：

     ```rust
     use daoli_kernel_v2::{DeclKindV2, KernelBudget};
     use daoli_wen_core::{parse_module, verify_coalescence, Elaborator, Skin};
     #[test]
     fn scratch() {
         let dir = std::env::var("WENC_DIR")
             .unwrap_or_else(|_| concat!(env!("CARGO_MANIFEST_DIR"), "/../../wen-core").to_string());
         let mut paths: Vec<_> = std::fs::read_dir(&dir).unwrap().map(|e| e.unwrap().path())
             .filter(|p| p.extension().map(|x| x == "wenc").unwrap_or(false)).collect();
         paths.sort();
         let srcs: Vec<String> = paths.iter().map(|p| std::fs::read_to_string(p).unwrap()).collect();
         let mut mods = Vec::new();
         for (p, s) in paths.iter().zip(&srcs) {
             match parse_module(s, Skin::Zh) { Ok(m) => mods.push(m), Err(e) => panic!("PARSE {:?}: {}", p, e) }
         }
         let refs: Vec<_> = mods.iter().collect();
         let mut b = KernelBudget::default();
         let ws = match Elaborator::elaborate_modules(&refs, &mut b) { Ok(w) => w, Err(e) => panic!("ELAB: {}", e) };
         if std::env::var_os("DUPS").is_some() {
             let mut g: std::collections::BTreeMap<String, Vec<String>> = Default::default();
             for &id in ws.env.decl_order() {
                 let d = ws.env.get(id).unwrap();
                 let key = match &d.kind {
                     DeclKindV2::Theorem { .. } => format!("T{:?}", d.ty),
                     DeclKindV2::Def { val, .. } => format!("D{:?}{:?}", d.ty, val),
                     _ => continue,
                 };
                 g.entry(key).or_default().push(d.name.clone());
             }
             for (_, v) in g { if v.len() > 1 { println!("DUP {:?}", v); } }
         }
         let r = verify_coalescence(&ws).unwrap_or_else(|e| panic!("COAL: {}", e));
         for n in &r.nodes {
             println!("NODE {} earns={} terminal={} uses={} c_def={} inline={}", n.node_id,
                 n.earns_leverage, n.is_terminal, n.downstream_uses, n.def_cost, n.downstream_inline_cost);
         }
     }
     ```
     证明语言是显式 CIC，每个类型实参都写出。长而重复的项用仓外的小 Python 脚本生成；报 “expected `)`” 时，按顶层形式数括号找没闭合的那个。
   - **车道跑的两道门**（各一次，在末尾）：`gate1` 与 `gate6`（命令见五）。`gate3`、`gate4` 在合入者重生皮图与规格数之前必红，车道不跑也不修。
   - **交付：** 在自己 worktree 的分支上只提交自己那一个文件（`git commit --only <file>`，消息 `feat(wen-core): <lane> …`，无 `Co-Authored-By`），临时测试已删、`git status` 干净；合入者在挪段时改交片段（上面第 2 条）。报告是纯文本：分支与提交；每条律的 `中文|English`、契约、镜像的 Lean 定理（文件与名字）、一行普通数学语言的陈述、是“完全移植”“Wen-Core 版（写明差在哪）”还是“未做（写明卡在哪）”；每个新定义；`gate1` 的计数行与 `gate6` 结果；在既有段落里看到的不对之处（只报不修）。
5. **合入者不信车道的“完全移植”。** 逐条把两边陈述并排读，按对照表的 `relation` 口径定性；当天七处“说多了”的更正见 `804cb21113`。
6. **截去总契重测（手工）：** 把五个 `.wenc` 拷到临时目录，在拷贝的 `03` 里删去 `; --- 7. Tier-6 spine` 起到文件尾的全部内容，`WENC_DIR=<目录>` 跑快速循环，读 `NODE` 行（`uses`、`inline`、`earns`）。在原地截断再复原也可以，但复原后要用 `cmp` 对过原文件；拷贝的做法不碰工作区。

**五、门怎么跑、要多久**

以下都在 worktree 根目录，`export PATH="$HOME/.cargo/bin:/opt/homebrew/bin:$PATH"`，后台跑并写日志，等通知，不轮询。

- 单道门（车道用）：`CARGO_BUILD_JOBS=2 RUSTFLAGS="-D warnings" cargo test --manifest-path wen/Cargo.toml -p daoli-wen-core --test bootstrap_gates gate1 -- --test-threads=1 --nocapture`；把 `gate1` 换成 `gate6` 即另一道。`gate1` 打印 `GATE1_THEOREMS_VERIFIED=<n>`。
- 六道门、不带 Lean：同上去掉门名。带 Lean：加 `WEN_CORE_EXPORT_PATH=<临时目录>/wen_core_pure.lean`，等 Cargo 退出后再 `LEAN_NUM_THREADS=1 lean -DwarningAsError=true <该文件>`。`WEN_CORE_LEAN_CHECK=1` 会在 Cargo 测试进程里直接起 `lean`，只在机器上没有别的重活时用。
- 重生皮图：`WEN_CORE_WRITE_SKIN_MAP=$PWD/wen/wen-core/skin_map.json` 只跑 `gate3`（写完即返回，不做检查；之后再正常跑一次 `gate3`）。规格数：读 `gate4` 日志里 `MDL_JSON_START … MDL_JSON_END` 之间的 JSON。
- 动过内核时：`daoli-kernel-v2` 的测试与其 WASM 构建、`daoli-wen-referee`、`daoli-wen4-elab`、`daoli-wen4-goal` 的测试，串行，再六门与三核门。
- 三核门：`node --no-maglev wen/tests/test_wen_core_3kernel.mjs`。它先用 Cargo 跑 `wen_core_dump`（Kernel 1），用已建好的 `daoli_kernel_v2_wasm.wasm`（release 构建）复核（Kernel 2），Cargo 退出后才起 Lean（Kernel 3）；当天各段约 `15` 秒与 `5` 秒，不含编译。
- 四项 Python 检查：`PYTHONDONTWRITEBYTECODE=1 python3 -B -O wen/spec/verify_compression_tree.py --check-links`；`python3 -B -O formal/scripts/check_anchor_registry.py`；`PYTHONDONTWRITEBYTECODE=1 python3 -B -O formal/scripts/check_architecture.py`；`python3 -B -O wen/scripts/cutover_verify.py --static-only`。
- **耗时（机器负载下）：** `gate1` 单独 `13` 到 `40` 分钟（`gate1 + gate6` 一次 `2,307` 秒）；六门约 `40` 分钟（`2,480`、`2,537` 秒）；快速循环约一秒。
- **规矩：** 每次改动只跑它碰到的东西的聚焦检查（车道：快速循环、`gate1`、`gate6`；合入：六门、三核门、四项 Python）。完整的 `run_wen4_all.mjs` 只在一个阶段结束、协调线发信号时跑一次，在新 worktree 里跑前要先建种子 WASM 与 `web/dist` 产物。Cargo 与 Lean 不同时跑。`daoli-wen4-elab` 的测试自己会起真的 `lean` 进程，所以它本身就是“Cargo 加 Lean”，只在没有别的 Lean 在跑时跑。重活之前看 `uptime`、内存与 swap。

**六、当天真遇到的坑**

- **git 卡住。** 这些 worktree 里 git 会挂在 fsmonitor 上（`0%` CPU 不动）。一律 `git -c core.fsmonitor=false …`。
- **共享的内核预算耗尽。** 工作区变大后，详述整个 `00..04` 花掉的 `KernelBudget` 被后续检查接着用，检查因预算而红。每项独立检查用新的 `KernelBudget::default()`（`gate2` 的标本检查已如此，注释说明了理由）。
- **车道各写一套同样的辅助。** 五条车道互不可见，鸽笼、Nat 序事实、列表长度等各证了两三遍。简报里列出上游已有的辅助并要求先搜；合入时用 `DUPS=1` 找完全重复的，按“最上游共同祖先”去重。
- **契约引用了写在后面模块里的东西。** 当天发现五处前驱写在后继之后、两处成员散落在别的段里，后继因此永远引不到。现由 `gate6` 的写序断言拦住；动段落之后先跑 `gate6`。
- **总契逐字复述陈述。** 每个 `柱…` 定义抄着它那条律写成时的陈述，所以一条有柱的律不能改陈述，除非同时重生那根柱（以及 `全脊总契`）；`gate3` 的总契证书哈希也随之变。
- **锚点登记表把 `wen/spec` 下的 `<根>.lean` 当锚点。** `check_anchor_registry.py` 在 `wen/spec/*.json` 里把以 `Dao`、`Wen4TraceSoundness`、`SeedMachineSoundness` 开头、后接 `.名字` 的记号都当成 Lean 锚点；写 `Wen4TraceSoundness.lean` 这样的文件名就报未解析（`14154693db` 的修法：换成不带点的描述）。路径形式 `formal/Dao/…` 不受影响。
- **`.claude/` 下的代理 worktree 让静态门的 `root_entries` 变红。** 代理在仓库根下建的 worktree 目录算作根目录项；静态门要等这些 worktree 移走才绿。它不是代码的问题，报告时如实分开说。
- **`git worktree remove` 删掉被忽略的文件。** `tmp/`、`work/` 等忽略目录会无声消失；移除前 `git status --short --ignored`，把只在那里的东西拷出来。别的 session 的 worktree 不删（AGENTS.md 第 6 条）。
- **只跑了静态检查就快进 `main`。** 当天一次快进时，另一个 session 刚改过内核，本线没先在合流后的状态上跑内核测试与六门（事后补跑全过）。合入 `main` 之前先 `merge main`、在合流状态上跑聚焦检查的并集，再快进。
- **车道报告说“完全移植”，陈述其实更窄。** 例：`micro_zi_composes_to_macro_zi` 不是 `ziComposeEmergesMacroZi` 的版本，`quot_universal_factor` 不是 `equivHomFactorizesGuiQiShu`，`local_compositionality_beats_exponential` 只带算术那一支。办法是第四节第 5 条：比陈述，按对照表定性。
- **脚本生成的长显式项把定义代价吹大。** `C1-INT-RAT` 的有符号 `Rat` 证明逐条展开，`c_def` 从 `2,153` 涨到 `120,755`；把共享的 `Int` 差对引理提出来后，据车道报告降到 `22,241`（这个数本次没有复测）；合入时其中的 Nat 形状又移进 `C1-NAT`，今天的总账上是 `20,004`。生成器要先找可复用的引理，再生成调用它们的短项。
- **“挣得”的图景随律的增加而变。** 第三轮补入后 `C2-COVER` 掉出“不依赖总契也挣得”，`C4-KAIWEI` 从终端转入；`c_def` 涨而被引不涨的契约就掉。每轮合入后重测，读法照实改，不要沿用上一轮的说法。

### 6.4 问答：`.wenc` → `.wenz` 转换、单元划分、私有锚点

三个问题来自协调线（[`ROUTE.zh.md`](../wen-unification/ROUTE.zh.md) 12-11 13:55 条），供其第四批的机械转换使用。所据为 `daoli-wen-core` 的 `parser.rs`、`elab.rs`、`skin.rs`、`coalesce.rs`，原生栈的 `daoli-wen-skin`（`ast.rs`、`keywords.rs`、`parser.rs`、`elab.rs`、`table.rs`）、`daoli-wen-ti` 的提交检查、`daoli-wen-li`、[`daoli-wen-referee`](../../../wen/crates/daoli-wen-referee/src/lib.rs) 与 `wen/wen-native/*.wenz`；计数由脚本读源码得出，未跑任何检查器。

**问一：`03`、`04` 从 `.wenc` 转成 `.wenz` 是不是纯机械的？**

答：**词法与项的层面几乎全是机械的；声明头、单元的划分与归属、标本的写法要做决定；能不能过原生检查器要跑了才知道。**两种语言的项语法是同一套（同一批中文关键词、同样的绑定、`@` 实例化、`析` 与 `若` 的形状），差别集中在声明头和契约 / 单元这一层。

| `.wenc` 构造 | `.wenz` 对应 | 转换 |
| :--- | :--- | :--- |
| `(立型 名|en 归名|en.rec [u…] (墙) (参) : 型 (构 …)…)` | `(出 体 透 名|en 归名|en.rec [u…] (墙) (参) : 型 (构 …)…)`，构子写法相同 | 机械。归纳型要保持 `透`：裁判拒绝从单元外引用 `藏` 归纳型的构子与递归子 |
| `立定`（透明定义） | `出 用 透`，或 `内 用 透` | 头关键词机械；`出 / 内` 要决定（问二） |
| `立律` | `出 律 藏` | 机械。`.wenc` 的律在内核里是 `Theorem`，从不展开；`律 藏` 经裁判也成 `Theorem`，不丢任何东西 |
| `立封` 纯定义（`封量`） | `出 用 藏`（裁判译为 `Def { transparent: false }`，`WenLiLaw` 的 NbE 不展开 `藏`） | 机械 |
| `立封` 带墙的标本（`验录样`、`愿向样`） | `出 用 立`：设定、无值。`.wenz` 有 `立`，正是 `.wenc` 缺的写法；`理` 下的 `立` 被拒（`PositedUnderLi`），`闻` 必须是 `立` | 要决定：去掉 `.wenc` 里那个“被设定的值”，且标本单独成单元（问二） |
| 墙 `(理)` `(验)` `(愿)` `(闻)` `(运)`；英文 `S1 S2 S3 U Eff` | 中文同字；英文 `li yan yuan wen yun`；另有 `归` | 机械 |
| 每条声明上的 `(格 n)` | 只有单元级的 `(格 n)` | 无逐条对应。`00..04` 只有 `01` 的 `四壁分层证` 用到（与 `述` 一起），`03`、`04` 不涉及 |
| `(述 m n 项)` 引述 | 无（`Term` 里没有 `Quote`） | 无对应。只 `01` 一处。`SPEC-0` 审读的裁决是 `Quote` 不作原语、但保留严格的引述边（路线 12-11 13:10 条）；在规格给出写法之前，这一条不进原生栈 |
| `(前 (细化 …) …)` 前提头与 `PrecondExpr` | 无 | 无对应；`00..04` 一处也没用（`04` 里的 `细化` 是全局名 `细化|Refines`），无需转换 |
| `(凝 [ID : "zh" \| "en"] (辖 …) (律 …))` | 单元本身：`(子 ID|"zh"|"en" …)`，成员即单元里的声明 | 句柄机械搬到单元头；名单变成“哪些声明放进这个单元”。`72` 条无契约声明要归属（问二） |
| 宇宙参数 `[u v]`、`(@ 名 l…)`、级 `零 升 大`、数字级 `1` | 相同 | 机械。`.wenc` 的 `极`（imax）在 `.wenz` 是 `极大`，英文 `L0 LS LMax LIMax` 对 `0 succ max imax`；`00..04` 没用 imax |
| 项：`理境 型 界 全 函 箭`、应用 | 相同（英文 `Prop Type Sort forall fun ->` 也相同） | 机械 |
| `(析 s : 动机 [构 (字段… 归纳假设…) => 体] …)` | 同形，同样编译到递归子 | 机械；臂的绑定顺序两边都是“字段后归纳假设” |
| `(若 [x : T := v] 体)` | 同形（另收 `令`），保持为共享的 `Let` 节点 | 机械 |
| 声明处的 `中文|english` 与外置 `skin_map.json` | 声明处同样可写 `中文|english`（原生语料就这样写），名字另存于侧表 `SkinSideTable`，不进哈希 | 机械；`skin_map.json` 由侧表取代，`gate3` 那套逐字往返要在原生一侧另立 |
| — | `驻`（`运` 墙的不动点）、`内`、`藏`、`立`、`归` | `.wenc` 没有，转换不产生 |

两种语言的关键词作名字时不冲突：`03`、`04` 里出现的 `子` 是全局名 `子|ScaleUnit`，`.wenz` 只在顶层把 `子` 当关键词。最深的括号嵌套是 `39` 层（`全脊总契`），在 `.wenz` 解析器的 `MAX_PARSE_DEPTH = 64` 之内。

**要跑了才知道的：** 原生栈由另一个检查器 `WenLiLaw` 准入（β ζ δ ι Π-η 的 NbE、按步记账的燃料、按字面判定的正性），`kernel-v2` 接受的证明它不一定接受；转好的单元再经裁判回到 `kernel-v2`，裁判的 `Limits` 默认每项与全锥各 `2^20` 个节点。

**最难的四个测试样例：**

1. **`临全截面|macro_zi_bounded_rehearsal_section_full`**（`C3-LIN`）：全库最大的单个形式（`64,788` 字符、嵌套 `36` 层），脚本生成的长显式项。考 `WenLiLaw` 的燃料与裁判的规模上限。
2. **`全脊总契|tier6_full_spine_master` 与 `39` 个 `柱…`**：不属任何契约，逐字复述 `00..03` 的律陈述，锥是整个库。考裁判的全锥上限，也逼出一个决定：总契进不进原生栈、进则单独成单元（问二）。
3. **`封量` 一族**（`封量型`、`封量`、`封标`、`封律消`、`封律一`，加上无契约的 `封一非零`、`封消一`）：唯一的 `藏` 定义。要核对 `出 用 藏` 在原生栈里重现 `gate2 (h)` 的结论（硬拆封被拒，同体的 `透` 孪生体被接受），以及 `封标` 对 `透` 归纳型 `封量型` 的 `析` 照常归约。
4. **`链长接|chain_len_append`**（`04`，`C2-POSET`）：基例用 `同反` 直接算 `表长`、`表接`（`C2-HORIZON`）与 `数加`（`C1-NAT`），即跨单元经由导入的 `透` 定义做转换。考原生 NbE 是否按同样的方式展开别的单元的 `出 透` 项。同类的还有 `隔足交换`（单元内对 `写一 / 写二` 的 `同反`）、`C1-INT-RAT` 里对 `数加 (数继 k) 数零` 的 `同反`（跨单元算 `C1-NAT` 的 `数加`）与 `整等反`（单元内展开 `整等`）。

**已有的 `00..02` `.wenz` 与今天的 `.wenc` 已分叉。** 原生语料头注说它是从 `.wenc` 原样搬来、只换了声明头，但搬的是更早的状态：`13` 个单元用的是旧的切法与 ID（`C1-OBS-P1`、`C1-DISS-P2`、`C1-COVER-P3`、`C1-OPEN-P4`、`C1-FIREWALL-S2/S3`、`C2-PERSIST-FP`、`C2-HARMONY`、`C2-GENESIS` 等），不是今天的 `24` 个契约；`187` 条声明，今天 `00..02` 的 `309` 条里有 `159` 条它没有；还留着已退场的 `覆转|cover_transport`（已并入 `然异`）与 `乘换二|mul_two_comm`（`乘换` 的特例）；两条边界定理仍带墙，防火墙单元里没有标本；单元的中文标签与今天的 `zh_handle` 不同（如 `辑` 对 `空单然否非分合有同`），英文标签就是 ID。两边共有的名字英文一半全部一致。结论：转换应当从今天的 `.wenc` 整体重新生成 `00..04`，而不是在旧的 `.wenz` 上补。

**问二：单元怎么切？一个契约一个单元对不对？**

原生栈的单元（`子`）是一次提交、一次封装的内容寻址容器：`出` 项构成它的面（`FaceId` 只哈希 `出` 项的签名与 `透` 体），`内` 项不得被别的单元引用，`藏` 体只进 `RootId`、任何检查器都不展开（同一单元之内也不展开），`透` 体被展开。裁判按单元发证：它把锥里每个单元的每一项（`出` 与 `内`、`透` 与 `藏`）都译给 `kernel-v2`，任何一项不是纯 `理`、是 `立`、或含 `驻`，整个单元失败。

**答：一个契约一个单元作为默认是对的**，`24` 个单元按今天的写序就是一个合法的提交顺序（`gate6` 保证依赖只指向前面的契约），逐契约的 MDL 账也因此不变。今天诚实的答案是：**全部导出，定义透明，律不透明**，唯一的 `藏` 定义是 `封量`。具体：

- **律一律 `出 律 藏`。** 律是库的产品；没有任何 `.wenc` 证明经由律做计算（内核从不展开 `Theorem`），藏起来不损失什么。
- **归纳型一律 `出 体 透`**：别的单元要用其构子做 `析`。
- **定义默认 `出 用 透`。** 面闭合规则要求 `出` 律的签名与 `出 透` 体只引 `出` 项，而几乎每个定义都出现在某条律的陈述里，所以能做 `内` 的只是只在证明体里当动机或投影用、不进任何签名的辅助（原生语料里的 `然真`、`数非零谓`、`数前` 就是这种）。这一判别可以在详述之后由脚本机械算出。
- **必须保持透明的定义（证明直接算过它们）：** `C1-NAT` 的 `数加`、`数乘`；`C2-HORIZON` 的 `表长`、`表接`；`C2-POSET` 的 `写一 / 写二`；`C1-INT-RAT` 的 `整等`（`整等反` 的证明就是一个 `同反`）、`双乘` 与 `双值 / 双导`。例证见问一第 4 条。
- **藏在律后面的：** 今天只有 `封量`：它的体只在声明时过核一次，下游只经 `封律消`、`封律一` 用它。
- **会改变这个答案的证据：** 一次逐定义的“不透明扫描”：在临时拷贝里把每个 `立定` 依次改成 `立封`（可按契约二分），用快速循环详述；仍能通过的定义就是没有任何证明需要展开的，可以藏。值不值得藏，要看另一件事：`透` 体在面里，改一个透明定义的体会改它所在单元的 `FaceId` 和全部下游，而 `藏` 体只改 `RootId`。哪些定义的体预计会改，才是藏它们的理由。
- **按今天的源码统计**（文本统计，不计总契的引用）：被别的契约直接引用的成员很少。`C3-LIN` `101` 个成员、`C5-COALIGN` `52`、`C5-ORGANS` `41`、`C2-POSET` `23`、`C3-MING-YU` `25` 都没有被别的契约引用；`C1-INT-RAT` `143` 个成员中 `11` 个、`C2-COVER` `64` 个中 `5` 个、`C5-ATTN-COMP` `73` 个中 `1` 个被引用。所以“出”的面主要是律的陈述本身，而不是被下游当工具用的接口。
- **三处要偏离“一契约一单元”：**
  1. **`C2-FIREWALL` 拆成三个单元**：纯单元（`参无关`、`验不推常`、`独不推义`），`验` 单元（`验录样` 作 `立`，加 `验录二值样`），`愿` 单元（`愿向样` 作 `立`，加 `愿向样不推`，它导入纯单元的 `独不推义`）。带墙的标本必须自成单元：裁判整单元判，`理` 下又不许 `立`；放在一起，两条纯的边界定理也会随之不过。
  2. **`72` 条无契约声明的归属：** 写在某契约段首、且只被该契约（或其后继）引用的，进该契约的单元（`三阶…` 进 `C2-PERSIST`，`五非中…` 进 `C2-HORIZON`，`道二由一 / 二` 进 `C2-SURGERY`，`动象…`、`子蕴正推 / 反推`、`量零加 / 量加零` 进 `C3-ZI`，`然真`、`空消` 进 `C1-LOGIC`，`数非零谓` 进 `C1-NAT`）；全库都用的 `积首 / 积次`、`依首 / 依次` 进 `C1-LOGIC` 并 `出`；`封一非零`、`封消一` 进 `C1-INT-RAT`。
  3. **Tier-6 总契：** 要么单独成最后一个单元，要么不进原生栈。它的面依赖每条被复述的律陈述，是最脆的单元；它在 MDL 上的作用见 §4.2 读法第二条。这一条要协调线定。

**问三：对照表里指向 `private` Lean 声明的 `18` 条**

逐条读过 Lean 文件，确认是 `private theorem`。`private` 声明不能从模块外点名，所以桥要么由主干线去掉 `private`，要么加一个公开别名。两条 `firstPos` 的律还多一个障碍：它们陈述里的 `firstPos` 本身是 `private def`，也要公开。`natTwoMul` 的内容就是 Lean 核心的 `2 * m = m + m`，桥也可以直接对 `Nat.two_mul` 一类的核心引理。建议的别名在 `formal/` 里都还没有被用过。同一份清单写在 `wen_core_dao_map_v1.json` 的 `private_dao_targets` 里。

| 《文》律 | 契约 | Lean 声明（`private theorem`） | 文件:行 | 桥需要 |
| :--- | :--- | :--- | :--- | :--- |
| `帧耗下界\|uniform_frame_upkeep_le_total` | `C3-LIN` | `Dao.Core.ScaleUnit.uniformFrameUpkeepLeTotal` | `ScaleUnit.lean:1777` | 去 `private`，或别名 `rehearsalDrawGeUniformUpkeep` |
| `账并秩升\|ledger_join_core_rank_monotone` | `C3-LIN` | `Dao.Core.ScaleUnit.forkJoinRankMonotone` | `ScaleUnit.lean:1880` | 去 `private`，或别名 `forkJoinStratumRankMonotone` |
| `歧溢右吸\|amb_overflow_absorbs_right` | `C3-LIN` | `Dao.Core.ScaleUnit.ambBindRightOverflowList` | `ScaleUnit.lean:2031` | 去 `private`，或别名 `ambBindRightOverflow` |
| `首位在内\|first_pos_lt_of_mem` | `C5-ATTN-COMP` | `Dao.Core.AttentionAndCompression.firstPos_lt_of_mem` | `AttentionAndCompression.lean:504` | 去 `private`（连同 `private def firstPos`，`:497`），或别名 `firstPosLtLength` |
| `首位定元\|first_pos_injective_on_mem` | `C5-ATTN-COMP` | `Dao.Core.AttentionAndCompression.nthEq_of_firstPos` | `AttentionAndCompression.lean:518` | 同上（`firstPos`），或别名 `firstPosInjOnMem` |
| `覆漏和\|covered_add_uncovered` | `C5-ATTN-COMP` | `Dao.Core.AttentionAndCompression.countCovered_add_uncovered` | `AttentionAndCompression.lean:587` | 去 `private`，或别名 `countCoveredAddUncovered` |
| `覆空零\|covered_nil_zero` | `C5-ATTN-COMP` | `Dao.Core.AttentionAndCompression.countCovered_nil` | `AttentionAndCompression.lean:602` | 去 `private`，或别名 `countCoveredNil` |
| `覆接界\|covered_cons_aux` | `C5-ATTN-COMP` | `Dao.Core.AttentionAndCompression.countCovered_cons_aux` | `AttentionAndCompression.lean:608` | 去 `private`，或别名 `countCoveredCons` |
| `覆不逾长\|covered_le_length` | `C5-ATTN-COMP` | `Dao.Core.AttentionAndCompression.countCovered_le_length` | `AttentionAndCompression.lean:641` | 去 `private`，或别名 `countCoveredLeLength` |
| `冻慢恒\|frozen_slow_constant` | `C5-ADAPT` | `Dao.Core.AdaptiveHorizons.frozenSlowOrbit_invariants` | `AdaptiveHorizons.lean:616` | 去 `private`，或别名 `frozenSlowOrbitInvariants` |
| `顺链至\|follow_chain_good` | `C5-ADAPT` | `Dao.Core.AdaptiveHorizons.followHops_chainGood` | `AdaptiveHorizons.lean:1075` | 去 `private`，或别名 `followHopsChainGood` |
| `断链前\|follow_chain_bad_le` | `C5-ADAPT` | `Dao.Core.AdaptiveHorizons.followHops_chainBad_le` | `AdaptiveHorizons.lean:1083` | 去 `private`，或别名 `followHopsChainBadLe` |
| `两倍加\|two_mul_eq_add` | `C5-ORGANS` | `Dao.Learning.RelationalGenesis.natTwoMul` | `RelationalGenesis.lean:86` | 去 `private`，或别名 `natTwoMulEqAdd`，或改对 Lean 核心引理 |
| `纯链幂界\|pure_chain_pow2_le` | `C5-ORGANS` | `Dao.Learning.RelationalGenesis.pureChainPow2Le` | `RelationalGenesis.lean:328` | 去 `private`（名字可原样公开） |
| `范夹界\|norm_clamp_bounds` | `C5-ORGANS` | `Dao.Learning.RelationalGenesis.normClampBounds` | `RelationalGenesis.lean:456` | 去 `private`（名字可原样公开） |
| `残差史长\|residual_history_grows` | `C5-ORGANS` | `Dao.Learning.RelationalGenesis.unboundedResHistoryGe` | `RelationalGenesis.lean:478` | 去 `private`（名字可原样公开） |
| `无锚伴史\|unanchored_partner_history` | `C5-ORGANS` | `Dao.Learning.RelationalGenesis.unanchoredPartnerEq` | `RelationalGenesis.lean:943` | 去 `private`（名字可原样公开） |
| `锚步保守\|anchored_step_preserves_guard` | `C5-ORGANS` | `Dao.Learning.RelationalGenesis.anchoredDetPreservesGuard` | `RelationalGenesis.lean:1011` | 去 `private`（名字可原样公开） |

这些陈述里其余的定义（`RehearsalFrame`、`totalRehearsalDraw`、`stratumRank`、`forkJoinStratum`、`ambBind`、`countCovered`、`frozenSlowOrbit`、`followHops`、`chainGood`、`chainBad`、`natPow`、`historyAt`、`normClamp`、`residualBusStep`、`CoopState`、`unanchoredStep`、`coopGuard`、`anchoredDetStep`）都是公开的。文件都在主干线的 `formal/` 下，改动由主干线做；最省事的是去掉 `private`，`firstPos_lt_of_mem` 一类带下划线的名字若嫌不合 Core 风格，再在同一次改动里加别名。

---

## 第七部分 · 原生《文》内核四层栈重构（`体 / 理 / 皮 / 证` `[已合龙]`）

顺应“AST 与 μCIC 皆从《文》自身演化而出，而非先建外部 1D 核再套《文》壳”的原生路径，在保持既有 [`daoli-kernel-v2`](../../../wen/crates/daoli-kernel-v2/Cargo.toml) 与 [`daoli-wen-core`](../../../wen/crates/daoli-wen-core/Cargo.toml) 冻结基线零改动的前提下（四层栈建成之时如此；此后 `daoli-kernel-v2` 于 2026-12-11 修过一处 iota 归约缺陷，见 §5.1），新增四层原生《文》Rust 架构（全量 `#![no_std]` + `alloc`、`#![forbid(unsafe_code)]`、零浮点、零外部 crate 依赖，`wasm32-unknown-unknown` 全通过）：

| 层级 | Crate | `src/` 实测行数 | 构造机制与边界 |
| :--- | :--- | :---: | :--- |
| **Layer 0 · 体** | [`daoli-wen-ti`](../../../wen/crates/daoli-wen-ti/Cargo.toml) | `1,692` | 逻辑盲、无字符串的细胞膜内容寻址容器：`Zi<N>` 双 SHA-256（`FaceId` 仅哈希 `Out` 签名与 `Shown` 体 / `RootId` 另封 `Hidden` 内部）、`Yun::close` 拓扑两带隔离、结构化 `TanView`/`Addr` 只读对外暴露、5-bit 格点递增壁格（`理/验/愿/闻/运/归`）、作用域沙箱 `Lin`、仅追加退役 `Delta::Tui`、确定性重放与 MDL 台账；通过 `Node::visit_items` 在 Layer 0 强制传播同单元 `ItemRef`/`ItemCtor`/`ItemRec` 壁污与层级。 |
| **Layer 1 · 理** | [`daoli-wen-li`](../../../wen/crates/daoli-wen-li/Cargo.toml) | `2,216` | 可插拔判准律 `WenLiLaw`：`Xing` 无名图节点（de Bruijn `Var`、`Let` 共享、`Ind` 名义 `tag` + `SelfInd` + `ItemCtor/Rec`、`Fix` 严限 `Wall::YUN`）、基于 de Bruijn 层的无替换 NbE（`β + ζ + δ + ι + Π-η`，永不展开 `Hidden`/`Posited`/`Fix`）、Lean 4 严格正性与 Prop 单例大消去判准；采用持久共享 `Spine`（O(1) 克隆）与无递归迭代析构（`Edge` / `Spine` / `Env` `reap`），核心可信 TCB（`体 + 理`）合计 **`3,908` 行**。 |
| **Layer 2 · 皮** | [`daoli-wen-skin`](../../../wen/crates/daoli-wen-skin/Cargo.toml) | `3,370` | 完全可逆表面皮肤（不依赖 `daoli-kernel-v2`）：解析顶层 `(子 …)` 封装的 `.wenz` 语法、外置双射名称边表 `SkinSideTable`、`zh ↔ en` 无损往返重编译产出逐比特相同的 `FaceId` 与 `RootId`；含线性括号深度预检（`MAX_PARSE_DEPTH = 64`）、全操作步数记账与非递归迭代 `Tm` 析构。 |
| **独立裁判 · 证** | [`daoli-wen-referee`](../../../wen/crates/daoli-wen-referee/Cargo.toml) | `1,204` | 仅限纯 `理` 扇入的 Fail-Closed 桥接（拒绝一切 `验/愿/闻/运/归`、`Posited`、`Fix` 与隐藏归纳构造器）：保留 `Let` 共享线性化为 `DeclInputV2::{Def, Theorem, Inductive}`，运行冻结 `daoli-kernel-v2` `encode_dcert_v2` + `verify_dcert_v2_against_goal` 双重验证，并经 `export_v2_to_lean4` 导出零公理 Lean 4（`src/` 合计四层共 `8,482` 行）。 |

### 7.1 全库自举与三方同构验证结果（`[实测]`）
- **原生语料**：[`00_c0_bootstrap.wenz`](../../../wen/wen-native/00_c0_bootstrap.wenz)、[`01_c1_four_laws.wenz`](../../../wen/wen-native/01_c1_four_laws.wenz)、[`02_c2_emergence_and_genesis.wenz`](../../../wen/wen-native/02_c2_emergence_and_genesis.wenz) 共 `13` 个封装 `子` 单元、`187` 条声明、`90` 条定理（`88` 条纯 `理` 定理 + `C1-FIREWALL-S2` `验` 与 `C1-FIREWALL-S3` `愿` 防火墙），全部从空 `Store::new(WenLiLaw)` 现场自举入库，并与 `zh ↔ en ↔ zh` 往返取得逐比特一致的 `FaceId` / `RootId`。
- **独立裁判与零公理 Lean 4 核验**：[`native_corpus_e2e.rs`](../../../wen/crates/daoli-wen-referee/tests/native_corpus_e2e.rs) 在冻结 `daoli-kernel-v2` 中验证全部 `11` 个纯 `理` 单元（`181` 项对外目标、全部 `88` 条纯 `理` 定理），在 `C1-FIREWALL-S2`（`验`）与 `C1-FIREWALL-S3`（`愿`）严格 Fail-Closed 拦截；导出的全部 `88` 条独立纯 `理` 定理通过 `lean -DwarningAsError=true` 编译，`#print axioms` 核验 `210 / 210` 定理声明实例均为零公理。
- **对抗式审计与定点加固**：经独立模型对抗式全文审计后，已修复并加测同单元壁污/层级传播（Layer 0 `visit_items` 封堵以 `闻` 公理伪证 `理` 定理）、NbE 持久共享脊与 `Edge`/`Spine`/`Env` 迭代析构、皮肤预算记账与扁平链迭代析构、构造器 `(@ I ...)` 宇宙参数核验以及 Lean 关键词与尺度上限加固。
