# 《文理总纲》—— `文理`（`WenLi`）纯化四律（`境 · 衡 · 迭 · 格`）、表里投影、双边反 Cyc 构名树与八阶闭环

[工作总纲](../../../AGENTS.md) · [现行术语对照](../../../TERMINOLOGY.md) · [项目方向](../../../_process/DIRECTION.md) · [公开立场 `THEWAY`](../../../THEWAY.md) · [实证与败绩 `TESTS`](../../../TESTS.md) · [形式内核 `KERNEL`](../KERNEL.md) · [经纬活镜](../LIVING-LENSES.zh.md) · [字根图谱](DAOLI-GLYPH-ATLAS.zh.md) · [双镜自证架构](../../../daoli-wasm/WEN-SELF-VERIFICATION-ARCHITECTURE.zh.md) · [`WenLi` 零公理 Lean 包](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/README.md) · [构名树 SSOT](../../../spec/wenli_naming_tree.json) · [文理引擎 `wenli_kernel.py`](../../../daoli/semantic_compiler/wenli_kernel.py) · [古典「文」自述篇](../../../daoli-wasm/examples/wen_living_canon/06_wenli_self_statement.wen) · [敞镜 `Open Mirror`](../../../tools/non_sovereign_mirror/README.md) · [原话存证](../../../sources/15-codex-theory-conversations/2026-12-09-wenli1-grand-convergence.md)

> **地位、核验账本与边界声明（[`AGENTS.md`](../../../AGENTS.md) 规则 1、2）：**
> 本文为 `WENLI1` 大合流唯一主干总纲，将早期并行原型 `DFIB1`、`WENFIB1`、`WENFIB2` 统一收束于本土命名 **`文理`（`WenLi`）**、**`表 / 里`** 与纯化四律 **`境 · 衡 · 迭 · 格`** 之下。文中每项结论均显式标定所处地位：
> - **`[proved]`（0-公理机器证成）**：独立 `Init`-only Lean `4.30.0-rc2` 8 模块核心包 [`WenLi`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/README.md)（直连 `Becoming.Kernel.*`、`DaoliUCIC.*`、`DaoliNativeKernel`、`DaoliGrammar.FiniteBasisRefinement`，零重复造轮）：**`166` 条定理、`126` 个定义、`35` 个类型（共 `327` 项）、`292/292` `#print axioms` 全为 `[]`、`-DwarningAsError=true` 零警告、`14/14` 负向篡改全拦**（见 [`wen-li-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/wen-li-verification.json)）。
> - **`[tested]`（实测通过）**：
>   1. 规范构名树 [`spec/wenli_naming_tree.json`](../../../spec/wenli_naming_tree.json) + 组合式文理引擎 [`wenli_kernel.py`](../../../daoli/semantic_compiler/wenli_kernel.py) + 回归套件 [`test_wenli_kernel.py`](../../../daoli/semantic_compiler/tests/test_wenli_kernel.py)：**`24/24` unittest 绿**（含 6 组核心案例、7 构造子 `ucic_seven_constructors` 完整性、全量负向闸门与双核实时封存）、`daoli_spec_gen.py --check` 绿；
>   2. 纯古文体 Unified Wen 3.0 + `WEN9` 自述篇 [`06_wenli_self_statement.wen`](../../../daoli-wasm/examples/wen_living_canon/06_wenli_self_statement.wen)：**`wen3_repl.mjs` 双镜三角实测通过**（`goal_origin: daoli-goal`，`dcert = 11436 B`，`goal = 5445 B`，冻结 Rust [`daoli-kernel`](../../../daoli-wasm/crates/daoli-kernel/src/term.rs) v1.1 `178,251 B` × 自举 `wen-kernel.wasm` `op1=true | op2=true`，导出 0-ax Lean 4）。
> - **`[contract]`（工程契约 / 开放接线）**：[`tools/non_sovereign_mirror/`](../../../tools/non_sovereign_mirror/README.md) 敞镜可选 `--mode deep` 接线与 `unmapped_edge → 3阶 CalibratedEdge [S2]` 反馈提案；以及 `归图` 外部域（[`spec/guitu_registry.json`](../../../spec/guitu_registry.json)）隔离契约。
> - **`[deferred L1–L3]`（明确延后地平线）**：`L1` 自编下沉 `daoli-elab`/`wen-compiler`、`L2` `wen-core/` 45 律全折叠与 `wen-meta/` 自证、`L3` 由真实敞镜日志按需生长 `3阶` 域节点，均留待真实使用反馈后自然生长，本文不做超前宣称。
> - **核心立场——道理有对错，但无执宰：** **无执宰（Non-Sovereignty）绝不等于相对主义。** 同境矛盾（`⊥`）就是错，表同里异的商盲就是盲，无补耗散却幻想永存就是错，被现实反例击穿就是错；所谓「无执宰」，是指裁决对错的不是任何权威的私意，而是**任何人、任何机器皆可独立复验的结构、因果不变量与现实反例**；标出 **`缺`** 是诚实承认当前表层信息不足以裁断，必须等待补充或探验。
> - **双不推硬界：** 任何有限机检永不签发永恒安全证书（**`验 ⊭`** / `NEVER_CERTIFIED_BY_FINITE_LOGS`），纯动力学规律永不推出规范立向（**`独 ⊭`** / [`THEWAY.md`](../../../THEWAY.md)）。

---

## 一、从「拼装语言」直抵「表里四律」：正名 `文理` 与纯化 `境 · 衡 · 迭 · 格`

沿着 [`AGENTS.md`](../../../AGENTS.md)「顺道做减法」的方向，我们连续做了四刀剥离：从 `431` 闭集削至 `WFB1` `34` 元基底，从外挂 CIC 补丁削至开放框，从左右拼接的 `3 + 3` 元削至单一投影映射的几何自身，最终完成**去翻译腔的正名**：

- **确立 **`文理`（`WenLi`）** 与 **`表 / 里`**（废止早期草案中的 `WenFib` 与 `纤 · 伴 · 迭 · 升`）：**
  - 一切观察、摘要、语句与编码，本质上都是从**内部贯通因果（`里` / `Inner`）**到**外显投影界面（`表` / `Outer`）**的映射 $p : \text{里} \to \text{表}$。**`表里如一` 即闭合/确定（`略 / 定`），`表里不一` 即裂纤/商盲（`缺 / 盲`）。**
  - 淘汰 `纤`（*fiber* 截词腔）→ 改 **`境`**（`环境 / 语境 / 处境 / 境界 / 绝境`）；
  - 淘汰 `伴`（*adjoint* 截词腔，易误作对称陪伴）→ 改 **`衡`**（`衡量 / 平衡 / 失衡 / 权衡 / 制衡`，并将 [`DAOLI-GLYPH-ATLAS.zh.md`](DAOLI-GLYPH-ATLAS.zh.md) 旧窄义收编为其特例）；
  - 保留 **`迭`**（`迭代 / 更迭 / 迭进 / 迭起`）；
  - 淘汰 `升`（已在图谱中占作单向衍生字 `升/降`）→ 改全仓零冲突的 **`格`**（`格局 / 规格 / 位格 / 提格 / 破格 / 出格`），同时将原混入 `升` 的 `DebtTel` 与 `验 ⊭ / 独 ⊭` 归回 `境 + 衡`。

---

## 二、终极基岩：纯化四律（`境 · 衡 · 迭 · 格`）与共享类型契约 `[proved]`

在核心内部，语言是**「无名之始」的纯匿名结构**（纯位置坐标与映射几何，不预先绑定任何汉字、英文字符串或词典前提）。以下四律已在 [`WenLi/Laws.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean) 零公理证成（`59` 条定理、`34` 个定义、`13` 个类型）：

| 序号 | 原生单字 | 数学本质（[`WenLi/Laws.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean)） | 删去它会崩塌什么？ | 直接生出的核心结构 |
| :-: | :---: | :--- | :--- | :--- |
| **1** | **`境`** | **表里投影、拉回与跨界粘合**<br>`View (Inner[里]) (Outer[表])`、`pullback`（`Sort 0`）、`StrictDescent`（`Sort ≥ 1` 经 `Eq.rec`，**0 `funext`**）、`RefinesView`、`joinView`、`GluedView` | 失去观察窗口与跨界面耦合，退回无分辨的死平面 | 语境望远镜 `Γ`（`Var/Let`）、观察窗 `观`、换窗 `迁_境`、**`P3` 合与阻**；四壁与文本解析统一为投影：$p_{\text{验}} = \mathrm{prefix}_T$、$p_{\text{独}} = \pi_{\mathrm{Dyn}}$、$p_{\text{读}} = U_{\mathrm{isolated}}$、$p_{\text{文}}$ |
| **2** | **`衡`** | **两翼上下界夹逼三元组**<br>`SigmaV ⊣ pullback ⊣ PiV` + 依值欠债望远镜 `DebtTel` + 逆变健全替换 `ProbeSubst`（`debt_probe_sound_under_neg`） | 既无依值推演，也无内/外逼近缝隙，判不出对错、省略与盲区 | `Pi / Lam / App`、**严格三层状态契约（`定/略/缺` + `⊥` + `退`）**、`P1` 商盲、`NoErasure` 上下文核销、**`验 ⊭` 与 `独 ⊭`** |
| **3** | **`迭`** | **沿演化收束与绵延的双不动点**<br>最小不动点 `StepReach`（`Lfp`）与最大不动点 `GfpViable`（`Gfp`）+ `step_overwrite_consistent` | 既无归纳数据与计算，也立不住永恒维续 `存` 与有限载体耗散 | 归纳 `型/归/量/及`、余归纳 `存`（`P2` 存与耗）、有限具身载体 **`器`**（`储/耗/补` ⇒ `器必有毁`）、跨步演进 `迁_步` 与退场 **`退`** |
| **4** | **`格`** | **严格正交双轴分层**<br>载体位格 `体_ℓ`（`Sort ℓ`）× 反思格局 `ModeBase := li (n : Nat) \| yan \| yuan \| du` + `ModeEffect`（复用 `DaoliUCIC.TaintEffect`）+ `StrictQuote v n := v < n` | 撞上 Russell / Lawvere 对角线悖论；混淆「一动」擦除与元层自证 | `体₀ = 命`（`Prop` 擦除见证）vs `体_{u+1}`（`Type u` 保留区分）；Wall 4 提格引用 `称[v → n]`（`v < n`）；Lawvere 对角线 **`破格 / 出格`**（`名可名，非常名`）；`yuan/du` 恒保持 `lean_anchors = []` |

### 2.1 `衡` 的核心推论：严格三层状态契约与表里判准 `[proved]`

给定投影 $p : \text{里} \to \text{表}$ 与性质 $A : \text{里} \to \text{Prop}$，站在粗视野 $b \in \text{表}$ 观照纤维 $p^{-1}(b)$，所有真伪与信息状态在 Lean 与「文」之间保持 **1-to-1 精确契约**：

- **Layer 1（内核认识态 `EpistemicStatus`）**：`{定, 略, 缺}`，在 [`WenLi/Pillars.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Pillars.lean) 零公理证成与 [`WFB1.TriState`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/FiniteBasisRefinement.lean) 的显式双射（`epistemic_triState_bijection`，`⊥ := Empty : Sort 0`）。
- **Layer 2a（静态纤维五态/四果）**：

| 纤维 $p^{-1}(b)$ 判定 | 几何与表里真相 | 状态与真伪判准 | 信息论含义 |
| :--- | :--- | :--- | :--- |
| **`EmptyV`**（$\neg\Sigma_p(\top)(b)$） | 纤维为空（过约束无解） | **`⊥`（错 · 假性精确冲突）** | 同境硬并排斥条件导致自相矛盾 |
| **`DingV`**（$\Sigma_p(\top)(b) \land \Pi_p(A)(b)$） | 纤维非空且全真 | **`定`（对 · 表里如一）** | **信息未擦除（`NoErasure`）**：上下文足够判对，无隐藏前提 |
| **`FalseV`**（$\Sigma_p(\top)(b) \land \neg\Sigma_p(A)(b)$） | 纤维非空且全假 | **`⊥`（错 · 全纤证伪）** | 上下文明确排除 $A$ 成立的全部可能（如 `见飞鸟，抓则稳`） |
| **`QueV`**（$\Sigma_p(A)(b) \land \Sigma_p(\neg A)(b)$） | 纤维内有真有假（`FiberSplit`） | **`缺 / 盲`（表里不一）** | **信息被压缩擦除**：吐出依值欠债望远镜 `D`，须经 `探` 细化投影 |
| **`LueV`**（$\forall b, \Sigma_p A b \to \Pi_p A b$） | 局境常值（`Closed` / `StrictDescent`） | **`略(境)`（局境安全省略）** | 表层虽省细节但纤维常值未失明；**一旦移境无维持见证即刻退回 `缺`** |

- **Layer 2b（动态演进账本 $W_t$）**：沿时间/动作 **`迁_步`** 演进时增加 **`退`**（`StepRetired` + `Footprint` 级联收回）——新事件改写旧状态（如 `索断`、`折翼`）时，先收回旧见证及其依赖链再判下一步，避免把正常演化误判为静态矛盾 `⊥`；**`退` 永不直接封存进 `S1` `DCERT\x01`**。

### 2.2 两条防火墙 = 两条投影裂纤定理 `[proved]`

在 [`WenLi/Laws.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean) 与 [`WenLi/Pillars.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Pillars.lean) 中，两条核心边界不再是外挂补丁，而是特定 `View` 投影上的必然推论，并零修改桥接 `Becoming.FinitePrefixFirewall` 与 `Becoming.EvaluativeIndependence`：
1. **`验 ⊭`（Wall 1）**：有限前缀截断投影 $p_{\text{验}} = \mathrm{prefix}_T$ 上，只要 $T+1$ 步仍存在失败轨迹，永恒安全必落入 `QueV`（裂纤），故任何有限观测监控器永不能签发永恒安全证书。
2. **`独 ⊭`（Wall 2）**：遗忘评价参量投影 $p_{\text{独}} = \pi_{\mathrm{Dyn}} : \text{Dyn} \times \text{Val} \to \text{Dyn}$ 上，纯动力学律可沿拉回进入带价值空间（`S1 ≤ S3`），但真依赖 `Val` 的规范立向必裂纤无法下降回纯动力学（`ParamIndep`）。
3. **两轴正交（Wall 4）**：`ModeBase` 映射为 `li 0 → S1`、`li (n≥1) → S1@n`（强制 `StrictQuote v n := v < n`，堵死同层自指）、`yan → S2`、`yuan → S3 [lean_anchors=()]`、`du → U [isolated, lean_anchors=()]`，与载体位格 `体_ℓ`（`Sort ℓ`）严格正交。

---

## 三、三阶自生 `名` 与反 Cyc 双边构名树 `[proved]` `[tested]`

### 3.1 零循环三阶自生 `名`（[`WenLi/Naming.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Naming.lean) `[proved]`）

1. **`0阶`（无名之始）**：底层只有匿名的 `境 · 衡 · 迭 · 格` 四律，零汉字、零英文、零外部词典前提。
2. **`1阶`（核内自生 `InternalName`）**：由 `格`（`称 / 解`，满足 `unfold (quote e) = e` 无损还原）与 `境 + 衡`（商投影 $p_{\text{名}}$，名实相符定义为 `ExactName := LueV`）在核内生出「命名抽象」本身。
3. **`2阶`（挂字自举 `PublicLabel` · `公 ⇄`）**：外部中文单字与精准英文记号作为公共贴纸挂到内部句柄上，位于真值核之外，满足 **`label_swap_preserves_truth`**（桥接 `DaoliNativeKernel.«码换律不异»`）——中英文天然同源无损互译（`解("盲") ≡ 解("FiberSplit")`）。

### 3.2 杜绝 Cyc 脆弱常识的「双边」结构树（[`spec/wenli_naming_tree.json`](../../../spec/wenli_naming_tree.json) `[tested]` × [`WenLi/Naming.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Naming.lean) `[proved]`）

为了彻底杜绝 Cyc 式把脆弱经验常识平铺成硬逻辑公理（例如把「生命 ⇒ 不可抓稳」写死从而误判 `古松`），`NameNode` 将所有父边严格拆为两类：

- **`StructEdge [S1]`（`ModeBase.li n`，解析必然、严格无环 DAG）**：
  - 仅承载由 `境·衡·迭·格` 结构定义推出的必然蕴涵，循环依赖一律由 `E_CIRCULAR_DISCHARGE` 拦截。
  - 核心 `2阶` 结构节点：**`生命`** = 开放耗散 `器`（`储/耗/补` + `存`），**对是否固着（`Anchored`）与是否承重（`LoadBearingAnchor`）保持严格中立**；**`飞`**（`迁_空`）⇒ `¬Anchored`；**`小体量未固着体`** ⇒ `¬Anchored ∧ ¬LoadBearingAnchor`；**`刚体有界器`** ⇒ `DiscreteDissipative`（有限寿命）。
- **`CalibratedEdge [S2]`（`ModeBase.yan`，经验标定、永不混入 `DCERT\x01`）**：
  - 按需挂载 `3阶` 具体名词（绝不预填百科词典），每条边强制携带局境守卫 **`horizon_guard: LueV(境)`** 与 **`provenance_sha256`**（严格留在 `DCERT\x01` 之外的 `BridgeAudit`）。
  - 一旦移境或出现反例，由 **`calibratedEdge_shift_reopens_que`** 仅裂开 `S2` 边并细化分类，**0 伤 `S1` 内核**。

### 3.3 六大统一案例与文言试金石（Lean [`WenLi/Cases.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Cases.lean) `[proved]` × [`wenli_kernel.py`](../../../daoli/semantic_compiler/wenli_kernel.py) `[tested]`）

| 案例 | 触发机制（双边树 / 动态账本 / 模式分栏） | 精确输出与对错/信息判定 |
| :--- | :--- | :--- |
| **1. `古松`**（攀崖抓古松） | `生命` 对固着中立 ∧ `CalibratedEdge(刚体固着承重)` 在崖境 `LueV` 成立 | **`定`（`DingV`）**：证明 `生命` 不会错误排斥固着承重 |
| **2. `飞鸟`**（见飞鸟，抓则稳） | `StructEdge [S1]`: `飞 → ¬Anchored` 撞翻 `抓则稳` 固着前提 | **`⊥`（`FalseV`）**：全纤证伪，精准指明崩塌前提 |
| **3. `石雕鸟`**（表似鸟，里为刚体石雕） | `表 ≠ 里` 在粗名 `p_名("鸟")` 上裂纤 | **`缺`（`QueV`）→ `探` 查实 `里 = 刚体固着` → `定`（`DingV`）** |
| **4. `折翼鸟`**（飞鸟折翼） | `迁_步` 将 `飞` 标为 **`退`**，但仍保留 `生命 ∧ 小体量未固着体` | 判 `抓则稳` 仍为 **`⊥`（`FalseV`）**；判 `必飞` 由 `略 → 缺 → ⊥` |
| **5. `企鹅`**（不能飞之鸟） | `验` 反例裂开 `S2` `CalibratedEdge("鸟" → "飞")` | 细化 `p_名("鸟")` 为 `飞鸟 / 泳鸟`，**0 伤 `S1`** |
| **6. `断铁索`**（见铁索，抓之，索断，乃坠） | `迁_步` 覆盖 `完好(索)`，先将旧 `稳` 见证及 `Footprint` 标为 **`退`** | **零假 `⊥`**，顺理成章导出 **`坠`**（`StepRetired`） |
| **扩展试金石** | • 孤句 **`抓则稳`**：粗投影反推依值欠债 `D` → **`缺`**<br>• **`天行健，君子以自强不息`**：逐约束 `μ` 无损分栏 `S1` 与 `S3 [lean_anchors=()]`<br>• **裸 `当`** vs `稳当`/`当今`/`或`：元层外分叉 `⟨F₁∥F₂⟩` 严分于对象层 `或`<br>• **`道可道，非常道`** / **`和而不同`** / **`假如…`**：`S1@1` 提格 / `P3` `合` / Rule 2 隔离 **`?op_如`** | 全部 `24/24` 在 [`test_wenli_kernel.py`](../../../daoli/semantic_compiler/tests/test_wenli_kernel.py) 实测通过 |

---

## 四、完备八阶闭环：`道 · 律 · 愿 · 法 · 术 · 器 · 验 · 名` `[proved]`

站在 `境 · 衡 · 迭 · 格` 之上，八阶概念母树与反馈闭环自然长出（全部定理已在 [`WenLi/Taxonomy.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Taxonomy.lean) 与 [`WenLi/Cases.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Cases.lean) 零公理证成，并与 [`TERMINOLOGY.md`](../../../TERMINOLOGY.md) 1-to-1 对齐：`道`=整体展开、`理 ⊢`=`律/法`、`向〔生〕`=`愿`、`用 ▷`=`术/器/验`、`公 ⇄`=`名`）：

```mermaid
flowchart TD
    Root["纯化四律: 境 · 衡 · 迭 · 格 (表 / 里 · 核内无名之始)"]
    Root --> Dao["道: 跨一切尺度与格局的整体开放展开"]
    Root --> Ming["名: 称/解句柄 + 商投影 p_名 (公 ⇄ 三阶自举)"]
    Dao --> Lu["律: 整族境上 Π_p 恒真不变量 (理 ⊢ · 独⊭不越界)"]
    Dao --> Yuan["愿: Val 纤维公开立向 (向〔生〕 · lean_anchors = [])"]
    Lu --> Fa["法: 顺律而建的跨境通用策略 (带适用境域 B · 君子不器)"]
    Yuan --> Fa
    Fa --> Shu["术: 落入局境 σ_0 的特化技艺 (借 略(σ_0) 提速 · 刻舟失略)"]
    Shu --> Qi["器: 术所依附的有界耗散载体 (储/耗/补 · 器必有毁)"]
    Qi --> Yan["验: 有限前缀实证反馈 (经 探 证伪 ⊥ · 验⊭不证常)"]
    Yan -->|"eightfold_cycle_feedback: 证伪 ⊥ / 细化 境 与 名"| Lu
    Yan -->|"验 → 名: unmapped_edge 生长 3阶 S2 节点"| Ming
    Qi -->|"器必有毁 → 回法换新器 (君子不器)"| Fa
```

八阶核心定理速览（`[proved]`）：
1. **`道`**（`dao_ke_dao_slice_true` & `dao_fei_chang_dao_unexhausted`）：任一有限分辨率与格局下皆有真伪截面（`可道`），但因 `境` 与 `格` 不封顶永无单一穷尽编码（`非常道`）。
2. **`律`**（`lu_pullback_preserved` & `lu_falsified_by_counterexample`）：沿拉回不变，单枚反例即破；受 `独 ⊭` 约束不越界代立价值。
3. **`愿`**（`lu_blocks_yuan`）：立于 `Val` 纤维（如 `生生`），驻于 [`THEWAY.md`](../../../THEWAY.md)，严禁偷渡为 `律`（`lean_anchors = []`）。
4. **`法`**（`FaPrinciple`）：顺 `律` 承 `愿`，显式携带适用境域 $\mathcal{B}$ 与检验契约。
5. **`术`**（`ke_zhou_qiu_jian_shift_breaks_shu` & `fa_instantiates_new_shu_on_new_window`）：`法` 在局境 $\sigma_0$ 上借 `略(σ₀)` 特化；移境失略即成**刻舟求剑**，握 `法` 者可于新境 $\sigma_1$ 当场生出新 `术'`。
6. **`器`**（`qi_finite_dissipation_fails_unfed` & `non_vessel_fa_survives_qi_break`）：无外补（`补=0`）而有正耗（`1≤耗`）之有限载体必在 `初储+1` 步内坏毁（**器必有毁**）；依 `法` 随境换新器则存道不绝（**君子不器**）。
7. **`验`**（`yan_refutes_false_claim` & `yan_blocks_eternal_cert`）：单次反例即可证伪，但永不签发永恒安全证书（`验 ⊭`）。
8. **`名`**（`ming_ke_ming_fei_chang_ming` & `eightfold_cycle_feedback`）：由 `格`（Lawvere 对角线）证成任何固定格局命名必留未言之缝；而 `验` 的反例持续驱动 `律`、`境`、`名` 与换 `器` 的八阶闭环演化。

> **一例贯通八阶（`IronChainCase`，[`WenLi/Cases.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Cases.lean) `[proved]`）：** 悬崖力学与生命维续为 **`道`**；刚性固着承重不坠为 **`律`**；保住生命与退路为 **`愿`**；优先辨认完好固着外体、断即切换为 **`法`**；主索完好时“见索即抓”为 **`术`**；有限寿命 `储=3, 耗=1, 补=0` 的具体铁索为 **`器`**；抓飞鸟证伪却永不能由前 `T` 步不断签永恒绿灯为 **`验`**；粗名「可抓之物」裂纤而精名「完好固着铁索」闭合为 **`名`**。

---

## 五、诚实文本投影 `p_文` 与零重造封存桥（`Seal ∘ Embed_n = id`）

### 5.1 诚实文本投影 `p_文 : SurfaceText → OpenFrameSet` `[tested]`

在 [`wenli_kernel.py`](../../../daoli/semantic_compiler/wenli_kernel.py) 中，自然中文/文言进入文理核严守四道防幻觉闸门（组合复用 [`refinement.py`](../../../daoli/semantic_compiler/refinement.py) 与 [`canonical_lexicon.py`](../../../daoli/canonical_lexicon.py)，零硬编码分支）：
1. **`Norm_0`**：1-to-1 繁简归一与真合并字消歧，**永不改写 `如`**；
2. **`Lex_0`**：最长匹配词法切分，不可逆古文习语（`东西/所以/自然/君子`）锁为原子拦截强拆（`E_IDIOM_SPLIT`），Rule 2 隔离 **`如`** 为 `unmapped_yet` 洞位 `?op_如`，并执行不可绕过的 `S3/U` 与 `FW1` 预扫；
3. **元分叉 vs 内析取隔离**：词义歧义表示为元层外分叉 `MetaFork ⟨F₁ ∥ F₂⟩`（如裸 `当` 拆 `今/即/应`），严格区别于对象层构造性析取 **`或`**；
4. **双层残差求解**：`T_0` 零公理骨架仅吐诚实 `缺(bridge)`，绝不臆造物理常识；`T_dom` 经验标定边全部留于 `S2` 与 `BridgeAudit`，永不污染 `S1`。

### 5.2 零重造封存桥（[`WenLi/Sealing.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Sealing.lean) `[proved]`）

`WenLi.Sealing` **直接 import [`DaoliUCIC.{LevelAlgebra, TaintLattice, Syntax}`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-ucic-metatheory/DaoliUCIC/Syntax.lean)**（零重复 AST/替换代码），证成离散零欠债纯 `S1` 切片与冻结 μCIC 微核的精确同构：
- **封存条件**：当且仅当窗口离散（`p = id`）、状态 `定`（`DingV`）、欠债清零 `D = []`（或经 `closeCleanS1DebtWithPi` 纯 `S1` 全称闭合）、模式 `ModeBase.li n`（Wall 4 `v < n`），且**不含任何 `S2 / S3 / U / QueV / StepRetired / 如 / 未核销略(境)`** 时，满足 **`seal_embed_id`**（`Seal ∘ Embed_n = id`）与 **`embed_seal_id`**，可直出 `DCERT\x01` 经冻结 Rust [`daoli-kernel`](../../../daoli-wasm/crates/daoli-kernel/src/term.rs) v1.1（`178,251 B`，永久 0 字节改动）× 自举 `wen-kernel.wasm` × 0-ax Lean 4 三角互验。
- **外部域隔离 `[contract]`**：超出 Wall 3 或依赖 Mathlib 连续测度的 `94` 个扩展域永久走 `归图` 契约（[`spec/guitu_registry.json`](../../../spec/guitu_registry.json)），外部定律在 `DCERT\x01` 内封为全称 `Π`-前提，仅在宿主 Lean 4 单轨显式披露公理账本。

---

## 六、七构造子 μCIC 自 `境 · 衡 · 迭 · 格` 推导与定字考 `[proved]` · **`待 Ren 定字 / proposed v1`**

冻结微核 [`DaoliUCIC.Term`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-ucic-metatheory/DaoliUCIC/Syntax.lean) 的全部 7 个构造子（`sort`, `var`, `const`, `pi`, `lam`, `app`, `letIn`）并非外部拼接，而是 `境 · 衡 · 迭 · 格` 在离散理解范畴（comprehension telescope `Γ_n = (Γ_{n-1}.A_{n-1}) —p_{n-1}→ … → Γ_0 = 1`，展示映射 `displayView := ⟨Sigma.fst⟩`，右伴随 `p_A* ⊣ Π_{p_A}`）上的必然导出。

### 6.1 0-公理形式化推导（[`WenLi/UCICDerivation.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/UCICDerivation.lean) `[proved]`）

该模块零公理证成了全部 7 构造子的穷举归源（`termLawOrigin` 7 分支无通配、`all_seven_ucic_ctors_derived`、`lawOrigin_surjective`）、`CoreTerm` 7 构造子 `IsCleanS1Term` 闭性、定义级 `rfl` 归约律（`fibrational_beta`、`fibrational_eta`、`fibrational_zeta`、`fibrational_let_equals_beta`，0 `funext`），以及 `DeclKind` 归纳三元组（`.inductive / .ctor / .recursor`）归属于 `迭`（`declKind_inductive_triad_anchored_in_die`）：

1. **`sort (l : Level)` ← `格`**：载体位格 `体_ℓ`（`Sort ℓ`），受 `DaoliUCIC.Level` 与 `StrictQuote v n := v < n` 约束，底格 `体₀ = 命 = Prop`。
2. **`var (i : Nat)` ← `境`**：沿语境望远镜 `Γ_n → … → Γ_{n-i}.A_i → A_i` 的迭代投影 `π_i`（`genericVar`）；`Term.rename / shift` 即沿弱化投影的拉回 `p*`。
3. **`const (id, lvls, effs)` ← `迭` + `格`**：指向已封存全局环境 `Env` 的声明（`def_ / thm` 与 `迭` 初代数/双不动点生出的 `inductive / ctor / recursor`），按 `格` 实例化宇宙层级与污点效应（拒绝 `U`）。
4. **`pi (role, domEff, latentEff, dom, cod)` ← `衡`**：依值积函子 `Π_{p_A}`，为 `境` 拉回 `p_A*` 的**右伴随**（`p_A* ⊣ Π_{p_A}`），宇宙规则由 `格` 的 `imax` 定型。
5. **`lam (role, domEff, captureEff, dom, body)` ← `衡`**：右伴随转置 `Φ`（`piTranspose`），将纤维截面 `b : ∀ (γ, a), B (γ, a)` 柯里化为 `Π_{p_A} B` 的截面。
6. **`app (fn, arg)` ← `衡` + `境`**：沿截面 `sectionMap a = ⟨id_Γ, a⟩` 拉回右伴随余单位 `ε_B : p_A*(Π_{p_A} B) → B`（`piApp`），三角恒等式直接给出 `β` 归约。
7. **`letIn (dom, val, body)` ← `境`**：沿截面 `s = ⟨id_Γ, val⟩` 直接重索引 `s*(body)`（`letSection`），不绕经 `Π_p`，直接给出 `ζ` 归约。

### 6.2 七构造子单字定名碰撞审计表（**`待 Ren 定字 / proposed v1`**）

经对全仓 6 份规范（[`spec/wen_atoms.json`](../../../spec/wen_atoms.json)、[`spec/surface_keywords.json`](../../../spec/surface_keywords.json)、[`DAOLI-GLYPH-ATLAS.zh.md`](DAOLI-GLYPH-ATLAS.zh.md)、`IDEAL-WEN-ARCHITECTURE.zh.md`、`daoli-elab/src/surface.rs`、[`FiniteBasisRefinement.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/FiniteBasisRefinement.lean)）逐字程序化碰撞审计，拟定如下 **`{体, 此, 典, 凡, 函, 施/投, 令}`** 方案供 **Ren 拍板定字**（与 `境·衡·迭·格`、`定·略·缺·探·退`、`表·里`、`理·用·向·读`、`FW2` 禁词 `当` 及已弃 `升/纤/伴` 零重叠，7 字两两互异）：

| μCIC 构造子 | 归源根律 | 拟定主字（`proposed v1`） | 字义与结构理据 | 碰撞审计状态 | 备选方案与权衡 |
| :--- | :---: | :---: | :--- | :--- | :--- |
| **`sort`** | **`格`** | **`体`**（`体_ℓ`） | 载体/宇宙位格（`体₀ = 命`，`体_{ℓ+1} = Type ℓ`），承接 `WFB1` `B0_12` 与字谱 Tier B0 | `existing_aligned`（与 `B0_12` 对齐，关键字表 0 冲突） | **`宇`**（全域 0 冲突，但断 `WFB1` `体` 延续）；**`品`**（全域 0 冲突，偏等级） |
| **`var`** | **`境`** | **`此`**（`此_i`） | 语境望远镜内焦点指针 `π_i : Γ → A_i`，承接 `WFB1` `B0_22` 与 `wen_atoms` `K1.This` | `existing_aligned`（`B0_22` / `K1.This` 对齐） | **`项`**（全域 0 冲突，表槽位项）；**`其`**（已作回指 `K1.Anaphor`，略重载） |
| **`const`** | **`迭 + 格`** | **`典`**（`典_id`） | 全局环境 `Env` 中已封存典册条目（统摄 `Def/Thm/Ind/Ctor/Rec`），避开 `定`（状态）与 `名`（`Kw::Def`） | `new_zero_collision`（全仓 6 规范 0 碰撞） | **`铭`**（全域 0 冲突，偏文学）；**`名`**（`surface.rs` 已绑 `Kw::Def`，表达式位有风险；避 `定`/`常`） |
| **`pi`** | **`衡`** | **`凡`**（`凡 x:A, B`） | 依值全称积 `Π_p`（“凡 `x` 属 `A`，皆有 `B x`”） | `existing_aligned`（`expr.forall` / `B0_04` / `Kw::Forall`） | **`统`**（全域 0 冲突，失 `∀` 直觉）；**`皆`**（`K1.ForallAll`，头语法较弱） |
| **`lam`** | **`衡`** | **`函`**（`函 x:A => b`） | 依值抽象 / 右伴随转置 `Φ`（涵摄映射 `x` 至 `b`） | `existing_aligned`（`expr.lambda` / `decl.fn` / `Kw::Fun`） | **`者`**（`WFB1` `B0_06`，但 `wen_atoms` 用作后缀名词化）；**`寓`**（0 冲突，偏古僻） |
| **`app`** | **`衡 + 境`** | **`施`**（`施 f a`）或 **`投`**（`投 f a`） | 沿截面 `a` 施加余单位 `ε` 求值（`施` 与 `用 [S2]` 严格分离；`投` 完全避开策略头） | `施`：`disambiguated_by_position`（`tac.apply` 策略位，表达式位 0 冲突）；`投`：`new_zero_collision` | **推荐 Ren 在 `施` / `投` 二选一**；避免 `以`（已在 `fw2_dual_guard` 与结构算子表登记） |
| **`letIn`** | **`境`** | **`令`**（`令 x:A := v; b`） | 局部截面绑定 `s*(b)`，与因果使动 `使` 严格分离 | `existing_aligned`（`expr.let` / `Kw::Let`） | **`设`**（`expr.let` 中文别名，0 冲突）；**`置`**（全域 0 冲突） |

---

## 七、与敞镜（`Open Mirror`）联动、延后地平线与已知硬边界

### 7.1 直连 `DIRECTION.md` 首要指向：敞镜联动 `[contract]`

不让内部形式脚手架挤压真实世界对齐推进。[`tools/non_sovereign_mirror/`](../../../tools/non_sovereign_mirror/README.md) 保持默认 **0 外部依赖** 与 1 行 `[敞镜 · 澄明]` 体验，同时通过两条可选契约与 `文理` 贯通：
1. **表里措辞对齐 + `--mode deep` 可选中文深度检视**：惰性调用 `wenli_kernel.evaluate_wenli`，把 `表里不一 = 盲/缺`、`表里如一 = 闭/略/定` 与依值欠债清晰呈现（不可用时优雅降级）；
2. **`验 → 名` 活核生长入口**：`mirror_log_feedback` 捕获的 `unmapped_edge` 经 `propose_name_node_from_feedback` 生成 `3阶 CalibratedEdge [S2]` 候选记录（`status = "unmapped_yet_candidate"`，绝不改写 `S1` 或进入 `DCERT\x01`）。

### 7.2 明确延后地平线（`[deferred L1–L3]`：「三自一延」）

- **`L1`（自编）**：将 `境·衡·迭·格` 与 `E-OPEN-LOCUS` 下沉进 `daoli-elab` Rust 表面语法 / `daoli-wasm/wen-compiler/*.wen` 并重跑 `wen-stage2 == stage3` 自举；
- **`L2`（自述 / 自证）**：在 `.wen` 内把 `wen-core/` 45 律进一步折叠为四律组合子，并在 `wen-meta/`（`Sort (u+1)`）内证成 `文理核` 健全性与擦除定理；
- **`L3`（延道）**：仅由真实敞镜 `unmapped_edge` 日志与预注册盲测（[`TESTS.md`](../../../TESTS.md)）按需生长 `细胞 / 市场` 等 `3阶` 域节点。

### 7.3 必须直面的已知硬边界

1. **古籍词法七道实测墙**：据 [`strong-character-blind-trial/RESULTS.md`](../../../experiments/strong-character-blind-trial/RESULTS.md)，单字组合无法独自解决未登记习语漂移、裸多义字、多对一繁简合并（`發/髮`、`後/后`）、71%+ 领域 OOV、无标点逗号 `交` vs `迁_步` 歧义、长程零指代及 `unmapped_yet` 保护字 **`如`**；本架构一律暴露带类型的 **`缺(...)`** 洞位，绝不幻觉猜测。
2. **Type 级余归纳边界**：冻结 `daoli-kernel` v1.1 不原生支持 `Type` 级余归纳；命题型 `存` 用 0-公理 `Prop-Gfp` 表达，计算流用 `Nat → A` 或煤代数载体。
3. **有限检验永不封顶（`验 ⊭`）与规范独立（`独 ⊭`）**：全部形式核验与案例实测只保证所测结构之精确与无内部矛盾，永不替现实系统签发永恒安全证书，也不替代人的价值抉择。

---

## 八、可复现验证命令与历史溯源

- **0-公理 Lean 核心验证（`166` 定理 / `292/292` `#print axioms == []` / `14/14` 篡改全拦）：**
  ```bash
  PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/check_wen_li.py
  PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/test_wen_li_tampers.py
  ```
- **双边构名树、6 组案例、负向闸门与规范一致性：**
  ```bash
  python3 tools/daoli_spec_gen.py --check
  PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest daoli/semantic_compiler/tests/test_wenli_kernel.py -v
  ```
- **古典「文」自述篇双镜三角实测（冻结 Rust v1.1 × 自举 `wen-kernel.wasm`）：**
  ```bash
  node --no-maglev daoli-wasm/scripts/wen3_repl.mjs --file daoli-wasm/examples/wen_living_canon/06_wenli_self_statement.wen
  ```
- **原话存证（Rule 5 原文零删改合编）：**
  - [`2026-12-09-wenli1-grand-convergence.md`](../../../sources/15-codex-theory-conversations/2026-12-09-wenli1-grand-convergence.md)（完整合编 `2026-12-09-wenfib-four-fiber-laws-core.md`、`2026-12-09-wenfib-four-fiber-laws-and-naming.md` 及 7 构造子 μCIC 推导定字原话）
