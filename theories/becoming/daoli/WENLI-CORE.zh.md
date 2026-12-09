# 《文理总纲》—— `文理`（`WenLi`）纯化四律（`境 · 衡 · 迭 · 格`）、表里投影、双边反 Cyc 构名树与八阶闭环

[工作总纲](../../../AGENTS.md) · [现行术语对照](../../../TERMINOLOGY.md) · [项目方向](../../../_process/DIRECTION.md) · [公开立场 `THEWAY`](../../../THEWAY.md) · [实证与败绩 `TESTS`](../../../TESTS.md) · [形式内核 `KERNEL`](../KERNEL.md) · [经纬活镜](../LIVING-LENSES.zh.md) · [字根图谱](DAOLI-GLYPH-ATLAS.zh.md) · [多纤算子图谱](SLOT-FIBER-OPERATOR-ATLAS.zh.md) · [双镜自证架构](../../../daoli-wasm/WEN-SELF-VERIFICATION-ARCHITECTURE.zh.md) · [文理自证报告](../../../daoli-wasm/wen-li/WENLI-SELF-VERIFICATION-REPORT.md) · [`WenLi` 零公理 Lean 包](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/README.md) · [构名树 SSOT](../../../spec/wenli_naming_tree.json) · [文理引擎 `wenli_kernel.py`](../../../daoli/semantic_compiler/wenli_kernel.py) · [经验生长引擎 `wenli_growth.py`](../../../daoli/semantic_compiler/wenli_growth.py) · [古典「文」自述篇](../../../daoli-wasm/examples/wen_living_canon/06_wenli_self_statement.wen) · [敞镜 `Open Mirror`](../../../tools/non_sovereign_mirror/README.md) · [原话存证](../../../sources/15-codex-theory-conversations/2026-12-09-wenli1-grand-convergence.md)

> **地位、核验账本与边界声明（[`AGENTS.md`](../../../AGENTS.md) 规则 1、2）：**
> 本文为 `WENLI1` 大合流唯一主干总纲，将早期并行原型 `DFIB1`、`WENFIB1`、`WENFIB2` 统一收束于本土命名 **`文理`（`WenLi`）**、**`表 / 里`** 与纯化四律 **`境 · 衡 · 迭 · 格`** 之下。文中每项结论均显式标定所处地位：
> - **`[proved]`（0-公理机器证成）**：独立 `Init`-only Lean `4.30.0-rc2` 9 模块核心包 [`WenLi`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/README.md)（直连 `Becoming.Kernel.*`、`Becoming.Context`、`DaoliUCIC.*`、`DaoliNativeKernel`、`DaoliGrammar.FiniteBasisRefinement`，零重复造轮）：**`209` 条定理、`159` 个定义、`53` 个类型（共 `421` 项）、`368/368` `#print axioms` 全为 `[]`、`-DwarningAsError=true` 零警告、`17/17` 负向篡改全拦**（含 `WenLi.GluingBundle` P3 原生合阻纤维丛 `28` 定理 / `24` 定义 / `8` 类型，见 [`wen-li-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/wen-li-verification.json)）。
> - **`[tested]`（实测通过）**：
>   1. 规范构名树 [`spec/wenli_naming_tree.json`](../../../spec/wenli_naming_tree.json)（`42` 条 `WenLi.*` 锚点 **0 悬空**）+ 组合式文理引擎 [`wenli_kernel.py`](../../../daoli/semantic_compiler/wenli_kernel.py) + 统一原生 IR 薄桥 [`fiber_ir_bridge.py`](../../../daoli/semantic_compiler/fiber_ir_bridge.py)（接 Rust [`daoli-elab::fiber_ir`](../../../daoli-wasm/crates/daoli-elab/src/fiber_ir.rs) + `daoli-elab-wasm` `op=7`）：**`cargo test -p daoli-elab -p daoli-elab-wasm` `41/41` 绿**，**`test_wenli_kernel + test_wenli_growth + test_fiber_ir_bridge` `42/42` `-B -O` unittest 绿**、`daoli_spec_gen.py --check` 绿；
>   2. 纯古文体 Unified Wen 3.0 + `WEN9` 自述篇 [`06_wenli_self_statement.wen`](../../../daoli-wasm/examples/wen_living_canon/06_wenli_self_statement.wen)：**`wen3_repl.mjs` 双镜三角实测通过**（`goal_origin: daoli-goal`，`dcert = 11436 B`，`goal = 5445 B`，冻结 Rust [`daoli-kernel`](../../../daoli-wasm/crates/daoli-kernel/src/term.rs) v1.1 `178,251 B` × 自举 `wen-kernel.wasm` `op1=true | op2=true`，导出 0-ax Lean 4）。
> - **`[contract]`（工程契约 / 开放接线）**：[`tools/non_sovereign_mirror/`](../../../tools/non_sovereign_mirror/README.md) 敞镜可选 `--mode deep` 接线与 `unmapped_edge → 3阶 CalibratedEdge [S2]` 反馈提案；以及 `归图` 外部域（[`spec/guitu_registry.json`](../../../spec/guitu_registry.json)）隔离契约。
> - **`[horizon-2 WENLI2]`（`L1–L3` 二期实证落地）**：`L1` `daoli-elab` 原生 `体` 表层与 `E-OPEN-LOCUS`/Wall-4 卫生（`30/30`）；`L2` [`daoli-wasm/wen-li/`](../../../daoli-wasm/wen-li/WENLI-SELF-VERIFICATION-REPORT.md) 古典「文」3.0 双镜自证与可执行 `文理执核.wen`（`7,818 B` WASM、`6/6` 夹逼态 + `7/7` 悬崖用例）；`L3` [`wenli_growth.py`](../../../daoli/semantic_compiler/wenli_growth.py)（`5/5` 预注册盲测）+ 敞镜可选 `grow-candidates` / `mirror_grow_candidates`（`29/29`）。
> - **`[horizon-4 WENLI4]`（`P3` 纤维丛合阻与原生 `FiberIR` 统一落地）**：`WenLi.GluingBundle`（`[proved]` 0-ax：`HorizonAtlas`/`TwistHolonomy`/`MobiusTriCycle`、`GluedView` 二片下折、零重复桥接 `Becoming.Context.{Glues,Specker,Square}` 及 `P1×P3` `twisted_atlas_refutes_flat_lueV`）+ 古典「文」[`文理合阻.wen`](../../../daoli-wasm/wen-li/文理合阻.wen)（`11` 源码 `律` / `14` 导出定理，5 模块合验 **`134` 源码定理 / `192` 导出 0-ax 定理 / `27/27` 篡改全拦**）；原生 [`daoli-elab::fiber_ir`](../../../daoli-wasm/crates/daoli-elab/src/fiber_ir.rs) + `SealGate` + WASM `op=7` + [`fiber_ir_bridge.py`](../../../daoli/semantic_compiler/fiber_ir_bridge.py)（`[tested]` `#![no_std]` `#![forbid(unsafe_code)]` 零浮点零外依，统一强制 `S2/S3/U/StepRetired/如/未核销略(境)/Wall-4/QueV` 闸门与 `closeCleanS1DebtWithPi` 经冻结 `daoli-kernel` v1.1 `DCERT\x01` + `daoli-goal` 校验，`wenli_kernel.py` 折叠重复门控退为薄桥；受 `验 ⊭` 与 `独 ⊭` 约束，不因 `FiberIR` 编译通过而签发永恒现实保证）。
> - **`[horizon-5 WENLI5]`（`28` 字正交句法槽位多纤算子图谱与古典「文」人体工学）**：详见 [**《多纤算子图谱》**](SLOT-FIBER-OPERATOR-ATLAS.zh.md) —— 4-way SSOT [`spec/slot_fiber_atlas.json`](../../../spec/slot_fiber_atlas.json)（`28` 核心多义汉字 × `19` 正交句法槽位 × `83` 义项，0 浮点）+ 0-ax [`WenLi/SlotFiberAtlas.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/SlotFiberAtlas.lean)（`WenLi` 扩展至 `10` 模块 **`230` 定理 / `190` 定义 / `76` 类型 = `496` 声明、`420` `#print axioms == []`、`20/20` 篡改全拦**）+ 古典「文」[`文理多纤.wen`](../../../daoli-wasm/wen-li/文理多纤.wen)（`6/6` 模块 `daoli-goal` `S1` 洁净、`146` 源码定理 / `222` 导出 0-ax 定理、`37/37` 篡改全拦）+ Rust [`daoli-elab::slot_dispatch`](../../../daoli-wasm/crates/daoli-elab/src/slot_dispatch.rs) / WASM `op=8` / 古典「文」人体工学（`如 P 则 Q`、`甲 如[p] 乙`、`如证 w 曰 pf`、裸 `如` `?op_如`、`x 之 f`、`有`、`而`、`证有`/`对称`/`传递`，`47/47` Rust 绿、`daoli-kernel`/`daoli-goal` 0 字节改动）+ Python [`slot_fiber_dispatch.py`](../../../daoli/semantic_compiler/slot_fiber_dispatch.py)（`-B -O` `52/52` 全绿）及预注册盲测（`Rule 2` & `FW2` `10000 bps` 零泄漏，`SCH1 L2b` 由 `1923 bps` 升至 `7821 bps`，公开记录 `DEFEATED_RU_PROSE_WALL` 与 `DEFEATED_BARE_HOMOGRAPH_WALL`，`NEVER_CERTIFIED_BY_FINITE_LOGS`、`独 ⊭`）。
> - **核心立场——道理有对错，但无主自协：** **无主自协（不设凌驾之权威）绝不等于相对主义。** 同境矛盾（`⊥`）就是错，表同里异的商盲就是盲，无补耗散却幻想永存就是错，被现实反例击穿就是错；所谓「无主自协」，是指裁决对错的不是任何凌驾于上的权威私意，而是**任何人、任何机器皆可独立复验的结构、因果不变量与现实反例**；标出 **`缺`** 是诚实承认当前表层信息不足以裁断，必须等待补充或探验。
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

在核心内部，语言是**「无名之始」的纯匿名结构**（纯位置坐标与映射几何，不预先绑定任何汉字、英文字符串或词典前提）。以下四律已在 [`WenLi/Laws.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean) 零公理证成（`60` 条定理、`34` 个定义、`13` 个类型）：

| 序号 | 原生单字 | 数学本质（[`WenLi/Laws.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Laws.lean)） | 删去它会崩塌什么？ | 直接生出的核心结构 |
| :-: | :---: | :--- | :--- | :--- |
| **1** | **`境`** | **表里投影、拉回与跨界粘合**<br>`View (Inner[里]) (Outer[表])`、`pullback`（`Sort 0`）、`StrictDescent`（`Sort ≥ 1` 经 `Eq.rec`，**0 `funext`**）、`RefinesView`、`joinView`、`GluedView` 与多片丛束 [`WenLi/GluingBundle.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GluingBundle.lean)（`HorizonAtlas`、`TwistHolonomy`、`MobiusTriCycle`） | 失去观察窗口与跨界面耦合，退回无分辨的死平面 | 语境望远镜 `Γ`（`Var/Let`）、观察窗 `观`、换窗 `迁_境`、**`P3` 合与阻**（含 `P1×P3` `twisted_atlas_refutes_flat_lueV`）；四壁与文本解析统一为投影：$p_{\text{验}} = \mathrm{prefix}_T$、$p_{\text{独}} = \pi_{\mathrm{Dyn}}$、$p_{\text{读}} = U_{\mathrm{isolated}}$、$p_{\text{文}}$ |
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
| **扩展试金石** | • 孤句 **`抓则稳`**：粗投影反推依值欠债 `D` → **`缺`**<br>• **`天行健，君子以自强不息`**：逐约束 `μ` 无损分栏 `S1` 与 `S3 [lean_anchors=()]`<br>• **零词禁多纤维消歧**：`稳当`/`当今`/`当且仅当` 等上下文闭合用法解析为 `定`，裸歧义 `当` 吐元层外分叉 `⟨F₁∥F₂⟩`（严分于对象层 `或`）与 **`缺`**<br>• **`道可道，非常道`** / **`和而不同`** / **`假如…`**：`S1@1` 提格 / `P3` `合` / Rule 2 隔离 **`?op_如`** | 全部 `24/24` 在 [`test_wenli_kernel.py`](../../../daoli/semantic_compiler/tests/test_wenli_kernel.py) 实测通过 |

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

### 5.1 诚实文本投影 `p_文 : SurfaceText → OpenFrameSet` 与零词禁多纤维原则 `[tested]`

在 [`wenli_kernel.py`](../../../daoli/semantic_compiler/wenli_kernel.py)、[`spec/daoli_lexicon.json`](../../../spec/daoli_lexicon.json) 与 [`spec/wenli_naming_tree.json`](../../../spec/wenli_naming_tree.json) 中，自然中文/文言进入文理核严守四道防幻觉闸门（组合复用 [`refinement.py`](../../../daoli/semantic_compiler/refinement.py) 与 [`canonical_lexicon.py`](../../../daoli/canonical_lexicon.py)，零硬编码分支）与**零词禁多纤维原则（Zero-Lexical-Ban Multi-Fiber Principle）**：
1. **`Norm_0`**：1-to-1 繁简归一与真合并字消歧，**永不改写 `如`**；
2. **`Lex_0`**：最长匹配词法切分，不可逆古文习语（`东西/所以/自然/君子`）锁为原子拦截强拆（`E_IDIOM_SPLIT`），Rule 2 隔离 **`如`** 为 `unmapped_yet` 洞位 `?op_如`，并执行不可绕过的 `S3/U` 与 `FW1` 预扫；
3. **零词禁多纤维坐标与上下文路由**：所有高频古典算子（**`当、常、欲、敢、应、宜、勿、莫`**，连同 **`则、为、故、上、而、以、可、必、宁、微、诚、信`**；其中 **`莫`** 已从 `banned_nicknames` 释放，仅保留 `13` 个西方音译绰号 `克凯厄吕康斯泡洛箭铃阿马鸽`）全部上表并携带显式语境纤维——**`S1`**（动力学/逻辑）、**`S2`**（有限经验实证）、**`法`**（显式 `Val` 条件策略，如 `既欲V，宜A勿B`）与 **`S3`**（无条件规范立向，`forbid_lean_anchors = true`、`lean_anchors = []`）：
   - **上下文闭合即解为 `定`**：`当且仅当` = `IFF`（`Sym::Iff` / `Core.Iff`）、`当此/当际/稳当/得当/妥当` ∈ `S1`、`当下/当前/当时` ∈ `S2`、`甲欲X` = `Val(agent)`（`frame.agent_preference_desire`）、`知危而敢行` = 险阈行动（`frame.risk_threshold_daring`）、`相应/应对/适应/应之` = 因果响应（`frame.causal_response`）、`器宜其境/相宜/适宜` = 结构适配（`frame.structural_horizon_fit`）、`既欲V，宜A勿B` = 条件 `法`（`frame.fa_conditional_strategy`）、`莫不/莫能/莫非` = `S1` 全称否定（`K1.NoExists`）。
   - **裸字或真歧义永不做词禁**：真正裸露、无定指或上下文仍歧义的用法吐出 **`缺` / `MetaFork ⟨F₁ ∥ F₂⟩` / `OPEN_LOCUS`**（与 **`如`** 同一原则，严分于对象层构造性析取 **`或`**；在 [`daoli-elab`](../../../daoli-wasm/crates/daoli-elab/src/surface.rs)/[`daoli-goal`](../../../daoli-wasm/crates/daoli-goal/src/lex.rs) 中，绑定态 `(当 : 命)` 正常编译，未绑定裸 `当` 报 `E-ELAB-UNKNOWN-IDENT` 而非词法禁令），绝不凭单字黑名单封杀整字。
   - **Firewall 2（`独 ⊭`）纯在语义与污点层强制**：`S3` 零 `lean_anchors`、严禁无条件 `S1 → S3` 偷渡、`[U]` 严格孤立（`E-READ-IMPORT` / `E-FW2-SMUGGLE` / `E-FW2-TAINT-DROP`）。
4. **双层残差求解**：`T_0` 零公理骨架仅吐诚实 `缺(bridge)`，绝不臆造物理常识；`T_dom` 经验标定边全部留于 `S2` 与 `BridgeAudit`，永不污染 `S1`。

### 5.2 零重造封存桥（[`WenLi/Sealing.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/Sealing.lean) `[proved]`）

`WenLi.Sealing` **直接 import [`DaoliUCIC.{LevelAlgebra, TaintLattice, Syntax}`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-ucic-metatheory/DaoliUCIC/Syntax.lean)**（零重复 AST/替换代码），证成离散零欠债纯 `S1` 切片与冻结 μCIC 微核的精确同构：
- **封存条件与原生 `SealGate` 统一实现**：当且仅当窗口离散（`p = id`）、状态 `定`（`DingV`）、欠债清零 `D = []`（或经 `closeCleanS1DebtWithPi` 纯 `S1` 全称闭合）、模式 `ModeBase.li n`（Wall 4 `v < n`），且**不含任何 `S2 / S3 / U / QueV / StepRetired / 如 / 未核销略(境)`** 时，满足 **`seal_embed_id`**（`Seal ∘ Embed_n = id`）与 **`embed_seal_id`**。在工程侧，[`daoli-elab::fiber_ir`](../../../daoli-wasm/crates/daoli-elab/src/fiber_ir.rs)（`#![no_std]` + `#![forbid(unsafe_code)]`，`DebtTelescope` + `LueGuard` + `SealGate`）及 `daoli-elab-wasm` `op=7` 成为唯一封存门控主干，经冻结 Rust [`daoli-kernel`](../../../daoli-wasm/crates/daoli-kernel/src/term.rs) v1.1（`178,251 B`，永久 0 字节改动）× 自举 `wen-kernel.wasm` × 0-ax Lean 4 三角互验（Python 侧 [`fiber_ir_bridge.py`](../../../daoli/semantic_compiler/fiber_ir_bridge.py) 与 [`wenli_kernel.py`](../../../daoli/semantic_compiler/wenli_kernel.py) 折叠为薄桥，不重复实现门控逻辑）。
- **外部域隔离 `[contract]`**：超出 Wall 3 或依赖 Mathlib 连续测度的 `94` 个扩展域永久走 `归图` 契约（[`spec/guitu_registry.json`](../../../spec/guitu_registry.json)），外部定律在 `DCERT\x01` 内封为全称 `Π`-前提，仅在宿主 Lean 4 单轨显式披露公理账本。

---

## 六、七构造子 μCIC 自 `境 · 衡 · 迭 · 格` 的 CwF 解释与定字考 `[proved]` · **`已获 Ren 确认选用 (v1)`**

冻结微核 [`DaoliUCIC.Term`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-ucic-metatheory/DaoliUCIC/Syntax.lean) 的全部 7 个构造子（`sort`, `var`, `const`, `pi`, `lam`, `app`, `letIn`）与 `境 · 衡 · 迭 · 格` 在概念和结构上严丝合缝。诚实划界：`Laws.lean` 中的 `SigmaV ⊣ pullback ⊣ PiV` 作用在 `Sort 0`（`Prop`）；[`WenLi/UCICDerivation.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/UCICDerivation.lean) 将该伴随结构提升至带证明相关性的 `Type u` 理解范畴（comprehension CwF：`TelExt`、`displayView`、`sectionMap`、`PiFam`、`piTranspose`、`piCounit`、`piApp`、`letSection`），在覆盖全部 7 种 `DaoliUCIC.Term` 形式的带类型核心片段 `TypedCoreCtx` / `TypedCoreTerm` 上证成语法到 CwF 语义的 `β`/`η`/`ζ` 健全性（`evalCoreTerm_beta_sound` / `evalCoreTerm_eta_sound` / `evalCoreTerm_zeta_sound`，`rfl`、0 公理、0 `funext`）及遗忘擦除 `TypedCoreTerm.toUCIC` 与无类型 `DaoliUCIC.Term` 上 7 分支无通配 `termLawOrigin` 的完全对齐，并以 `StepReach`（`迭`）初代数归纳律（`stepReach_ind` / `stepReach_ind_base` / `stepReach_ind_step`）锚定 `DeclKind.{inductive, ctor, recursor}`。完整的无类型 μCIC 类型检查器健全性仍保留在 [`DaoliUCIC.CarneiroSoundness`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-ucic-metatheory/DaoliUCIC/CarneiroSoundness.lean)，本模块不越界重复宣称。

### 6.1 0-公理形式化 CwF 解释与 7 构造子桥（[`WenLi/UCICDerivation.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/UCICDerivation.lean) `[proved]`）

该模块零公理证成了 `Type u` 理解范畴定义级 `rfl` 归约律（`fibrational_beta`、`fibrational_eta`、`fibrational_zeta`、`fibrational_let_equals_beta`，0 `funext`）、带类型 7 构造子核心片段 `TypedCoreCtx` / `TypedCoreTerm` 的构造性 CwF 语义求值与 `β`/`η`/`ζ` 健全性（`evalCoreCtx`、`evalCoreTerm`、`TypedCoreTerm.toUCIC`、`typedCoreTerm_toUCIC_matches_origin`、`evalCoreTerm_beta_sound`、`evalCoreTerm_zeta_sound`）、无类型 `DaoliUCIC.Term` 的全部 7 构造子穷举归源（`termLawOrigin` 7 分支无通配、`all_seven_ucic_ctors_derived`、`lawOrigin_surjective`）与 `CoreTerm` `IsCleanS1Term` 闭性，以及 `StepReach` 初代数归纳律（`stepReach_ind`、`stepReach_ind_base`、`stepReach_ind_step`、`declKind_triad_realized_by_stepReach`）对 `DeclKind` 归纳三元组（`.inductive / .ctor / .recursor`）的锚定：

1. **`sort (l : Level)` ← `格`**：载体位格 `体_ℓ`（`Sort ℓ`），受 `DaoliUCIC.Level` 与 `StrictQuote v n := v < n` 约束，底格 `体₀ = 命 = Prop`。
2. **`var (i : Nat)` ← `境`**：沿语境望远镜 `Γ_n → … → Γ_{n-i}.A_i → A_i` 的迭代投影 `π_i`（`genericVar`）；`Term.rename / shift` 即沿弱化投影的拉回 `p*`。
3. **`const (id, lvls, effs)` ← `迭` + `格`**：指向已封存全局环境 `Env` 的声明（`def_ / thm` 与 `迭` 初代数/双不动点生出的 `inductive / ctor / recursor`），按 `格` 实例化宇宙层级与污点效应（拒绝 `U`）。
4. **`pi (role, domEff, latentEff, dom, cod)` ← `衡`**：依值积函子 `Π_{p_A}`，为 `境` 拉回 `p_A*` 的**右伴随**（`p_A* ⊣ Π_{p_A}`），宇宙规则由 `格` 的 `imax` 定型。
5. **`lam (role, domEff, captureEff, dom, body)` ← `衡`**：右伴随转置 `Φ`（`piTranspose`），将纤维截面 `b : ∀ (γ, a), B (γ, a)` 柯里化为 `Π_{p_A} B` 的截面。
6. **`app (fn, arg)` ← `衡` + `境`**：沿截面 `sectionMap a = ⟨id_Γ, a⟩` 拉回右伴随余单位 `ε_B : p_A*(Π_{p_A} B) → B`（`piApp`），三角恒等式直接给出 `β` 归约。
7. **`letIn (dom, val, body)` ← `境`**：沿截面 `s = ⟨id_Γ, val⟩` 直接重索引 `s*(body)`（`letSection`），不绕经 `Π_p`，直接给出 `ζ` 归约。

### 6.2 七构造子单字定名碰撞审计表（**`已获 Ren 确认选用 (v1)`**）

经对全仓 6 份规范（[`spec/wen_atoms.json`](../../../spec/wen_atoms.json)、[`spec/surface_keywords.json`](../../../spec/surface_keywords.json)、[`DAOLI-GLYPH-ATLAS.zh.md`](DAOLI-GLYPH-ATLAS.zh.md)、`IDEAL-WEN-ARCHITECTURE.zh.md`、`daoli-elab/src/surface.rs`、[`FiniteBasisRefinement.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/FiniteBasisRefinement.lean)）逐字程序化碰撞审计，并获 **Ren 确认选用 `{体, 此, 典, 凡, 函, 施, 令}`**（保留 `投` 作为 `app` 的无策略重名备选；与 `境·衡·迭·格`、`定·略·缺·探·退`、`表·里`、`理·用·向·读`、多纤维算子（`当、常、欲、敢、应、宜、勿、莫` 等）及已弃 `升/纤/伴` 零重叠，7 字两两互异；旧 `fw2_banned_bare` 词禁已由 [`spec/wenli_naming_tree.json`](../../../spec/wenli_naming_tree.json) 退场并收束为 `multi_fiber_operators` 与显式 `Val` `predicate_frames`）：

| μCIC 构造子 | 归源根律 | 选用主字（`v1`） | 字义与结构理据 | 碰撞审计状态 | 备选方案与权衡 |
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

### 7.2 地平线二期（`WENLI2`：`L1–L3` 已落地实证与边界）

在 `WENLI1` 基础上，`WENLI2` 已将原延后的 `L1 / L2 / L3` 三个切面逐一落地并保持全部硬边界（`验 ⊭`、`独 ⊭`、冻结内核 0 字节改动）：

- **`L1`（表层对齐 `[tested]`）**：[`daoli-elab`](../../../daoli-wasm/crates/daoli-elab/src/surface.rs) 原生支持 Ren 确认的宇宙位格字 **`体`**（`体` / `体 0` / `体 u` / `体 (u + 1)` 对应 `Type`，对 `刚体`/`载体` 等复合标识符零碰撞，保留独立 `daoli-goal` 校验与 `E-OPEN-LOCUS` / Wall-4 诊断卫生，`cargo test -p daoli-elab` **`30/30`** 全绿）。
- **`L2`（古典「文」双镜自证与自举可执行核 `[verified: dual-kernel WASM, EXACT_LEAN=0]`）**：详见 [`daoli-wasm/wen-li/WENLI-SELF-VERIFICATION-REPORT.md`](../../../daoli-wasm/wen-li/WENLI-SELF-VERIFICATION-REPORT.md) —— 4 份古典「文」3.0 证明模块（`文理四律.wen`、`文理七子.wen`、`文理名树.wen`、`文理总纲.wen`，共 **`122` 条源码 `律`** / `110` `定` / `38` `型/构`，`4/4` `daoli-goal` `S1`，含向下收四柱 `文理收四柱` 与 Wall-4 `Sort (u+1)` 分层自证）经冻结 Rust `daoli_kernel_wasm.wasm`（`178,251 B`）× 自举 `wen-kernel.wasm`（`194,449 B`）双核 `op 1 + op 2` 100% 字节一致导出 `165` 条 0-ax Lean 4 定理，**`19/19`** 负向篡改双核全拦，`wen-stage2 == stage3`（`112,967 B`）字节不动点一致；可执行 [`文理执核.wen`](../../../daoli-wasm/wen-li/文理执核.wen) 编译为 `7,818 B` 零导入零浮点 WASM，实测通过 `6/6` 认知夹逼态与 `7/7` 悬崖六案。
- **`L3`（诚实 `验 → 名` 经验生长与反例裂分 `[tested]`）**：纯标准库 `-B -O` 模块 [`daoli/semantic_compiler/wenli_growth.py`](../../../daoli/semantic_compiler/wenli_growth.py) 与预注册盲测 [`test_wenli_growth.py`](../../../daoli/semantic_compiler/tests/test_wenli_growth.py)（**`5/5`**）按需读取追加式敞镜 `unmapped_edge` JSONL 日志（零预填 Cyc 常识袋），聚合生成带 `LueV(境)` 守卫与规范 `provenance_sha256` 的 `3阶 CalibratedEdge [S2]` 候选补丁（`outside_dcert = true`、`mutates_s1 = false`、`lean_anchors = []`）；硬闸门强制拦截 `E_S1_IMMUTABLE`、`E_FW2_BLOCK` 与 `NEVER_CERTIFIED_BY_FINITE_LOGS`，`apply_counterexample_split`（`shift_reopens_que`）在 `企鹅` 与市场机制漂移反例下将 `S2` 裂分为细化子境并永久留存失败账本（0 伤 `S1`）；并已作为可选 CLI `grow-candidates` 与 MCP 工具 `mirror_grow_candidates` 接入 [`tools/non_sovereign_mirror/`](../../../tools/non_sovereign_mirror/README.md)（**`29/29`** 绿，保留默认 0 依赖体验）。
- **`WENLI4`（`P3` 纤维丛合阻与 `daoli-elab::fiber_ir` 统一落地 `[proved]` `[tested]`）**：
  - *理论侧 `[proved]`*：[`WenLi/GluingBundle.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/GluingBundle.lean)（`28` 定理 / `24` 定义 / `8` 类型，0 公理）在律一 `境` 原生给出 `HorizonAtlas`、`LocalTriviality`、`PairwiseOverlapConsistent` 与 `TwistHolonomy`，证成二片 `GluedView` 等价折回（`gluedView_iff_twoPatch_globalSection`）、具体 0-公理 `MobiusTriCycle` 局部一致而无全局截面（`mobius_tricycle_locally_valid_no_global`）、零重复向下桥接 `Becoming.Context.{Glues, Specker, Square}` 与 `P1 × P3` 统一（`twisted_atlas_refutes_flat_lueV`）；古典「文」[`文理合阻.wen`](../../../daoli-wasm/wen-li/文理合阻.wen)（`11` 源码 `律`、`14` 导出 0-ax 定理）与总纲 [`文理总纲.wen`](../../../daoli-wasm/wen-li/文理总纲.wen) 并入双镜自证（5 模块共 `134` 源码定理 / `192` 导出定理、`27/27` 篡改双核全拦）。
  - *编译侧 `[tested]`*：原生 Rust [`daoli-elab::fiber_ir`](../../../daoli-wasm/crates/daoli-elab/src/fiber_ir.rs) + `SealGate` + `daoli-elab-wasm` `op=7` 与 Python 薄桥 [`fiber_ir_bridge.py`](../../../daoli/semantic_compiler/fiber_ir_bridge.py) 统一 `wenli-fiber-ir-v1` 语义流，强制全部 `S2/S3/U/StepRetired/如/未核销略(境)/Wall-4/QueV` 拦截与 `closeCleanS1DebtWithPi` 经冻结 `daoli-kernel` v1.1 `DCERT\x01`（`goal_origin == "daoli-goal"`）核验，`wenli_kernel.py` 折叠重复逻辑（`41/41` Rust、`42/42` Python `-B -O`，0 字节改动 `daoli-kernel`/`daoli-goal`）；并严守 `验 ⊭` 与 `独 ⊭` 硬界。
- **`[horizon-5 WENLI5]`（`28` 字正交句法槽位多纤算子图谱与古典「文」人体工学 `[proved]` `[tested]`）**：详见 [**《多纤算子图谱》**](SLOT-FIBER-OPERATOR-ATLAS.zh.md) —— 将 [`spec/slot_fiber_atlas.json`](../../../spec/slot_fiber_atlas.json)（`28` 字 × `19` 槽 × `83` 义项，0 浮点）1-to-1 贯通于 0-ax [`WenLi/SlotFiberAtlas.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/WenLi/SlotFiberAtlas.lean)、古典「文」[`文理多纤.wen`](../../../daoli-wasm/wen-li/文理多纤.wen)、Rust `#![no_std]` [`daoli-elab::slot_dispatch`](../../../daoli-wasm/crates/daoli-elab/src/slot_dispatch.rs) / WASM `op=8` 与 Python [`slot_fiber_dispatch.py`](../../../daoli/semantic_compiler/slot_fiber_dispatch.py)；证成 `slotDecoder_exact_iff_disjoint`、`bare_ru_forgetting_slot_creates_queV`、`dangChang_s1_slot_not_entails_s3` 与四组解锁算子（`HorizonMorphism`、`SupposeHorizon`、`ZheSlice/SuoImage`、`InterveneVsObserve`），落地古典「文」槽位语法糖，并在预注册盲测 [`experiments/slot-fiber-atlas-eval/RESULTS.md`](../../../experiments/slot-fiber-atlas-eval/RESULTS.md) 中以 `10000 bps` 守住 Rule 2 `?op_如` 与 `FW2` 零泄漏（公开记录自由散文撞墙与裸同形字弃权边界，`NEVER_CERTIFIED_BY_FINITE_LOGS`）。

### 7.3 必须直面的已知硬边界

1. **古籍词法七道实测墙**：据 [`strong-character-blind-trial/RESULTS.md`](../../../experiments/strong-character-blind-trial/RESULTS.md)，单字组合无法独自解决未登记习语漂移、裸多义字、多对一繁简合并（`發/髮`、`後/后`）、71%+ 领域 OOV、无标点逗号 `交` vs `迁_步` 歧义、长程零指代及 `unmapped_yet` 保护字 **`如`**；本架构一律暴露带类型的 **`缺(...)`** 洞位，绝不幻觉猜测。
2. **Type 级余归纳边界**：冻结 `daoli-kernel` v1.1 不原生支持 `Type` 级余归纳；命题型 `存` 用 0-公理 `Prop-Gfp` 表达，计算流用 `Nat → A` 或煤代数载体。
3. **有限检验永不封顶（`验 ⊭`）与规范独立（`独 ⊭`）**：全部形式核验与案例实测只保证所测结构之精确与无内部矛盾，永不替现实系统签发永恒安全证书，也不替代人的价值抉择。

---

## 八、可复现验证命令与历史溯源

- **0-公理 Lean 核心验证（`230` 定理 / `420/420` `#print axioms == []` / `20/20` 篡改全拦）：**
  ```bash
  PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/check_wen_li.py
  PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/wen-li/test_wen_li_tampers.py
  ```
- **原生 `daoli-elab::{fiber_ir,slot_dispatch}`、`op=8` WASM、双边构名树、槽位盲测与规范一致性（`47/47` Rust / `52/52` Python `-B -O`）：**
  ```bash
  PATH="$HOME/.cargo/bin:$PATH" CARGO_TARGET_DIR=/tmp/wenli5-shepherd-cargo cargo test --manifest-path daoli-wasm/Cargo.toml -p daoli-elab -p daoli-elab-wasm
  python3 tools/daoli_spec_gen.py --check
  PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest daoli/semantic_compiler/tests/test_wenli_kernel.py daoli/semantic_compiler/tests/test_wenli_growth.py daoli/semantic_compiler/tests/test_fiber_ir_bridge.py daoli/semantic_compiler/tests/test_slot_fiber_dispatch.py -v
  EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/slot-fiber-atlas-eval/run_eval.py --check
  ```
- **古典「文」自证六模块与自举 WASM 互验（`EXACT_LEAN=0`：`146` 源码定理 / `222` 导出 0-ax 定理 / `37/37` 篡改）：**
  ```bash
  EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O daoli-wasm/wen-li/verify_wen_li_self.py
  ```
- **古典「文」自述篇双镜三角实测（冻结 Rust v1.1 × 自举 `wen-kernel.wasm`）：**
  ```bash
  node --no-maglev daoli-wasm/scripts/wen3_repl.mjs --file daoli-wasm/examples/wen_living_canon/06_wenli_self_statement.wen
  ```
- **原话存证（Rule 5 原文零删改合编）：**
  - [`2026-12-09-wenli1-grand-convergence.md`](../../../sources/15-codex-theory-conversations/2026-12-09-wenli1-grand-convergence.md)（完整合编 `2026-12-09-wenfib-four-fiber-laws-core.md`、`2026-12-09-wenfib-four-fiber-laws-and-naming.md` 及 7 构造子 μCIC 推导定字原话）
