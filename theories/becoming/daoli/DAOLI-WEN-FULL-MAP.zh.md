# 《文之全图》（`Daoli-Wen 2.0` · `M5.0` 权威中文规范）

[Home](../../../README.md) · [English](DAOLI-WEN-FULL-MAP.md) · [自述活规范 `.wen`](DAOLI-WEN-FULL-MAP.wen) · [Wall 3 极小正交代数](../../../experiments/wall3-fixed-point/WALL3-GLYPH-ALGEBRA.md) · [W3F1 汇流报告](../../../experiments/wall3-fixed-point/CONVERGENCE-REPORT.md) · [形式内核 `KERNEL`](../KERNEL.md) · [《智慧内核》](WISDOM-KERNEL.zh.md) · [《道理总图》](THE-MAP-OF-WISDOM.zh.md) · [《道理罗塞塔》](DAOLI-ROSETTA.zh.md) · [术语标准](../../../TERMINOLOGY.md) · [原话存证](../../../sources/15-codex-theory-conversations/2026-12-05-wen2-full-map-before-decoder.md)

> **已汇流 `W3F1`（`main @ 5f384b6a42`）基线：**
> 本规范已直接变基至 `W3F1`（`HC-TRAIN-33`，`main @ 5f384b6a42`）：[`daoli-glyph-dag.json`](../results/data/daoli-glyph-dag.json) 已在主仓升版至 **`schema_version: "3.0.0"`**（`431` 闭集 = `30` 极核 + `247` 衍生 + `154` 词汇基底，依 Rule 2 保留 `unmapped_yet = "如"`，且 **Task A `10` 项审计缺陷已在 `main` 清零**）；临时表层 `C1`–`C8` 列表正式退役并统一编译至 `W3F1` 从 Lean 证成的 **`8` 个 `0`-公理 Padoa 独立正交生成元（`K_1..K_5` + `K_6a`/`K_6b`/`K_6c`）**（全面消解 Opus `P0-2`、`P1-4`、`P1-5`、`P1-6`、`P1-11`、`P1-12`）；**`83/83` 个 Wall 3 `0`-公理 Lean 模块实现 `100%` 结构覆盖**；完整承接 `5` 大算子簇、`归图` 外来精符号协议（`P0-1` 实仓验真锚点）与自述活规范 [`DAOLI-WEN-FULL-MAP.wen`](DAOLI-WEN-FULL-MAP.wen)。

> **核心方法论总纲（`M5.0` 先行 · 12 月 5 日）：** **「“文字系统”的智慧是我们创造解码器的前提。」** 在写下一行 Phase 5 解码器代码（`M5.1`–`M5.5`）之前，`M5.0` 先把整个**算子—变化—代数—归图**符号系统彻底映射清楚，使它的内在核心**就是《见道》全图本身，并能通过分层 `L_{n+1}`（`称/曰`）以文述文**。此后的词法器、形态解构器、细化器、独立目标解码器（`daoli-goal`）、SMT 证明自动化（`算`）、Stage 2 自举追平与 LSP/IDE 工具链，全都作为这套内在代数的**忠实逆映射与核验机器**自然派生，**严禁膨胀冻结微核**（编译产物 `daoli_kernel_wasm.wasm` 为 `155,753 B`，SHA-256 `ed668410e1ad01cec9e37883c45215913d46d58f8e87087c58f1d6e3435745aa`；源码仓 [`daoli-kernel/src/`](../../../daoli-wasm/crates/daoli-kernel/src/lib.rs) 共 `12` 个 `.rs` 文件合计 `200,430 B`，其中 `lib.rs` 为 `1,103 B`，`0` 外部 crates.io 依赖，`0` WASM 主机导入，`0` 浮点类型/指令，7 个 μCIC 构造子 `Sort | Var | Const | Pi | Lam | App | Let` + `"DCERT\x01"`）。

> **证据分级与边界声明（`AGENTS.md` 规则 1、2）：**
> - **(a) 已在 Lean 4 机检证成的底座（`main @ 5f384b6a42`）：** 关系素核（`Becoming.Kernel.{Modal,DissipativeOpen,Enriched,Diagonal,FiniteCounting}`）、`DaoliGrammar`（`28` 模块、`393` 审计定理 / `418` 源码定理、`0` 公理 `[]`，含 **`8/8` Padoa 独立性定理 `CognitiveGrammar.wall3_k1_app_pi_independent` .. `CognitiveGrammar.wall3_k6c_wall4_gate_independent`** 与 **`CognitiveGrammar.wall3_ast_decode_encode_roundtrip`**）、`CP1`（[`CHARACTER-POLYMORPHISM.zh.md`](../topics/CHARACTER-POLYMORPHISM.zh.md)，`69` 定理）、`NDB1`（[`NON-DOMAIN-STRUCTURAL-BASIS-SPEC.zh.md`](../../../drafts/2026-12-05-non-domain-structural-basis/NON-DOMAIN-STRUCTURAL-BASIS-SPEC.zh.md)，`58` 定理 / `0` 公理 `[]`，含 `StructuralBasis.MinimalGenerators` `core_not_independent` .. `core_ought_independent` 与定义等价 `fouze_iff_not_then`）与 `BC1`（[`BOUNDARY-CALCULUS-AND-WORDS.zh.md`](../topics/BOUNDARY-CALCULUS-AND-WORDS.zh.md)，`48` 定理 / `0` 公理 `[]`）均已在主仓证成。
> - **(b) 实仓基线程序审计（`v3.0.0`，`431` 闭集）与 `.wen` 当前检查状态：** [`daoli-glyph-dag.json`](../results/data/daoli-glyph-dag.json) `v3.0.0`（`154` 词汇基底 + `30` 极核 + `247` 衍生 = `431` 闭集，`daoli_glyph_dag.py --verify` `24/24` 全绿）与 [`unified_wen.py`](../../../daoli/unified_wen.py)（`verify_fiber_context_disjoint()` `ok == true`、`48` 条目）已落主。[`DAOLI-WEN-FULL-MAP.wen`](DAOLI-WEN-FULL-MAP.wen) 目前**已通过 `validate_wen2_full_map.py` 的句法与结构检查，尚未经 `daoli-kernel` 细化或核验**（微核实编将在 `M5.1`–`M5.3` 落地）。
> - **(c) `M5.0` 设计契约（按 `M5.1`–`M5.5` 增量落地）：** `M5.1` 精准限定为增量交付（`legacy_307_aliases`、`foreign_precision_registry` `归图`、`daoli/wen2_morphology.py`、`daoli contract` 与 `7` 个 `.wasm` / `web/dist/`），紧接 `M5.2`–`M5.5`（§5）。有限测试通过永不签发永恒绿灯（`Wall 1`、`验 ⊭`、`NEVER_CERTIFIED_BY_FINITE_LOGS`），零命中语料条目始终保留为 `unmapped_yet`（`依然未知`），绝不妄断为 `死字`。

---

## 一、六条同源主线汇流、正交坐标、`v3.0.0` 实况与完备性解答（`P0-2`）

### 1.1 汇流仓内六条同源主线至 `Daoli-Wen 2.0`（`main @ 5f384b6a42`）

1. **`CGG1`–`CGG7`（[`COGNITIVE-GENERATIVE-GRAMMAR.zh.md`](../topics/COGNITIVE-GENERATIVE-GRAMMAR.zh.md)、[`2026-12-04-cognitive-generative-grammar-and-compiler.md`](../../../sources/15-codex-theory-conversations/2026-12-04-cognitive-generative-grammar-and-compiler.md)）：** 彻底摆脱静态名词/动词切分，从“一脉流上的过程算子与动态凝结（`Obj(dyn)`，如 `河` 是由持续 `流` 维持之结构）”出发，给出 `抽 / 聚 / 定 / 展` 与结构映射（`CGG4`）。
2. **`CP1`（[`CHARACTER-POLYMORPHISM.zh.md`](../topics/CHARACTER-POLYMORPHISM.zh.md)）：** 证成纤维语境不相交律 `FiberContextDisjoint`（$H(M \mid S, C) = 0$）：当共享同一汉字的不同语义落入不相交的句法纤维时，合法的 `Operator ⊥ Domain` 多态可实现 $O(k) \to O(1)$ 压缩与跨区无损迁移；反之，同纤维碰撞（如 `当[↔]` vs `当[now]` vs `当[O]`）形成混淆团并击穿确定性解码，偶合异义字（`false_isomorphism_breaks_transfer`）则破坏迁移。
3. **`NDB1`（[`NON-DOMAIN-STRUCTURAL-BASIS-SPEC.zh.md`](../../../drafts/2026-12-05-non-domain-structural-basis/NON-DOMAIN-STRUCTURAL-BASIS-SPEC.zh.md)）：** 以 Erlangen 变换不变层级（`G0`–`G5`）取代西方词性，钉死三层单向依赖律（`Tier A → Tier B0 → Tier B1 → Tier C`），隔离 `16` 个跨 Firewall-2 双面字槽位（`17` 汉字），解放被窄领域劫持的通用过程字，并建立 `189` 槽零碰撞正交矩阵（`F1`–`F16`）、「身在流中」坐标（`此/彼/我/己/今/何/孰`）与 `MinGen11 + 2 OpenSlot`。
4. **`BC1`（[`BOUNDARY-CALCULUS-AND-WORDS.zh.md`](../topics/BOUNDARY-CALCULUS-AND-WORDS.zh.md)）：** 将 `6` 层 × `12` 算子（`65+` 认知、情感与人际边界词：`爱`、`敬`、`恕`、`信`、`哀`、`勇`、`谦`、`感恩`）形式化为架设在 `K_1..K_5 + K_6a/b/c` 之上的**衍生 Tier C 宏**，**零新增原语汉字**。
5. **`W3F1`（[`WALL3-GLYPH-ALGEBRA.md`](../../../experiments/wall3-fixed-point/WALL3-GLYPH-ALGEBRA.md)、[`CONVERGENCE-REPORT.md`](../../../experiments/wall3-fixed-point/CONVERGENCE-REPORT.md)）：** 确立**双向不动点（`Lean ⇄ 文字系统`）**：向下塌缩 `5` 簇 Task B 重复群，以 `8` 个 Lean `0`-公理 Padoa 独立生成元（`K_1..K_5 + K_6a/b/c`）取代临时 `C1`–`C8` 规则，验真 `83/83` Wall 3 `0`-公理模块（`100%`），证成 `RoleSlot` `23 ↔ 11 ↔ 8` 收缩，并将 `daoli-glyph-dag.json` 升至 `v3.0.0`。
6. **[`daoli-glyph-dag.json`](../results/data/daoli-glyph-dag.json)（`v3.0.0`，`431` 闭集）：** 物化 `154` 词汇基底 + `30` 极核 + `247` 衍生 = `431` 闭集（依 Rule 2 保留 `unmapped_yet = "如"`）、`57` A 级 + `2` B 级古典归约（`否则 := 不+然+则`）、`189` 槽核算、`18` 条 `syntactic_fibers`、`cp1_fiber_table` 与 `K_1..K_6c` `algebra_schema` + `idiom_drift`（`24/24` 校验全绿）。

### 1.2 五元组正交坐标、2D 骨架与 `RoleSlot` (`23 ↔ 11 ↔ 8`) 收缩律

`Daoli-Wen 2.0` 中每一个合法的 `(字, 位)` 皆携带 **5 元组正交坐标**（彻底废除印欧词类）：

$$\mathrm{Coord}(g, s) = \big(\text{簇} \in \{\text{化, 形, 关, 合, 界}\},\;\; \text{Erlangen} \in \{G_0,\dots,G_5, G_{\mathrm{dom}}\},\;\; \text{层级} \in \{A, B_0, B_1, C\},\;\; \text{域} \times \text{角色},\;\; \text{纤维}\big)$$

- **2D 认知 × 组合骨架（[`2026-12-04-seeing-the-way-2d-skeleton-and-naming.md`](../../../sources/15-codex-theory-conversations/2026-12-04-seeing-the-way-2d-skeleton-and-naming.md)、[`TERMINOLOGY.md`](../../../TERMINOLOGY.md)）：**
  - **三域一公（`Reg`）：** 形式理域 **`理 ⊢`**（`S1`）、经验用域 **`用 ▷`**（`S2`）、规范立向 **`向〔生〕 ∅_dyn`**（`S3`）、无主公共 **`公 ⇄`**（`META`/`U`），由**二不推**（模型–世界 **`验 ⊭`** FW1 与 律–义 **`独 ⊭`** FW2）严格隔开。
  - **三组合角色（`Role`）：** **`本`**（`"invariant"`，已在 `168` 条目取代旧 `"map"`）、**`影`**（*Projection*）、**`构`**（*Construction*），并列 **`向`**（*Orientation*，`S3` `∅_dyn`）。
  - **解耦依赖层级（`dep_tier`）：** `Init_0ax`（`素核 ⊢₀`）、`Mathlib`（`算核 ⊢_op` / `算析拓域`）、`Empirical`（`试界场` / `护轨`）、`S3`（`∅_dyn`，强制 `lean_anchors == []`）。
- **`NDB1` 单向依赖铁律：**
  $$\mathrm{Tier\ A\ (虚,\;零动力学)} \longrightarrow \mathrm{Tier\ B_0\ (7\ 不可约动基)} \longrightarrow \mathrm{Tier\ B_1\ (41\ 通用过程)} \longrightarrow \mathrm{Tier\ C\ (20\ 分域公理根)} \longrightarrow \mathrm{领域定理}$$
- **`CP1` 七大句法纤维正交（$H(M \mid S, C) = 0$）：**
  $$\mathrm{Fiber} \in \{\mathtt{DeclHead},\;\mathtt{ExprHead},\;\mathtt{TacticHead},\;\mathtt{RegisterTag},\;\mathtt{MorphOp},\;\mathtt{SlotCarrier},\;\mathtt{MetaQuote}_n\}$$
- **`RoleSlot` 三层收缩律（`23 ↔ 11 ↔ 8`，`W3F1` §4.1）：**
  - 冻结 `daoli-kernel`（`8` 槽）：`Any, Premise, Witness, Domain, Value, Proof, Motive, Elim`（经 `embedRoleSlot` 双射嵌入 `DaoliGrammar` `11` 槽）。
  - `DaoliGrammar`（`11` 槽）经 `projectRoleSlot` 投影至 `8` 槽（`subject, scale ↦ Domain`；`rel ↦ Premise`）；`daoli/zh_grammar.py`（`23` 角色）经 `project_zh23_to_cgg11` 投影至 `11` 槽。
  - **收缩与无损往返不变量：** `project_cgg_to_kernel ∘ embed_kernel_to_cgg = id_8` 在全部 `8` 个微核槽上成立，而反向会把 `{subject, rel, scale}` 折叠至 `{domain, context}`。因此，**Wall 3 中间 IR（`zh ⇄ math ⇄ ascii ⇄ Lean`）满足严格无损往返**（`CognitiveGrammar.wall3_ast_decode_encode_roundtrip` `0` 公理证成），而降入冻结 `daoli-kernel` 为保持污点单调的可靠收缩（除非以 `Term.Const` 包装保留细子角色）。

### 1.3 五大算子与变化簇总表（`化 / 形 / 关 / 合 / 界`）

| 算子簇 | 本质（过程–认知视角，非词性） | Erlangen 不变阶 | `NDB1` 层级 | 2D 骨架席位 | 核心生成元与完整槽位覆盖 | 形式 μCIC / `K_1..K_6c` 签名 |
| :--- | :--- | :---: | :---: | :--- | :--- | :--- |
| **① `化` · 演化与变换** | 状态、形态、视角、尺度或资源的动态转换、因果干预与时相变迁 | $G_1$（互模拟）、$G_2$（速率/变化）、$G_4$（取舍行动）、$G_{\mathrm{dom}}$ | **Tier A**（`F4`, `F5`）、**Tier B0**（`化 反 成 坏 立`）、**Tier B1**、**Tier C1/C3**（`耗 补 失 读 选`） | `理×本`, `理×影`, `理×构`, `用×构` | • **B0 不可约动基（5）：** `化`（$A \to B$）、`反`（$\sigma^2=\mathrm{id}$/负反馈）、`成`/`坏`（涌现成型 vs 溃散）、`立`（证立 `⊢`）<br>• **B1 通用过程（本表列 `35` 字 / `b1_process_duals` 去重 `41` 字）：** `动/静, 存/亡, 变/定, 往/来, 进/退, 升/降, 聚/散, 起/止, 续/断, 顺/逆, 返/环/流, 显/隐, 行/作/取/舍/观/遇/承, 通/闭/开`（另 `离/隔/越/跨` 经 `F7`/`关` 联动，及 `虚/实`）<br>• **F4 因果干预（7）：** `因 依 使 许 阻 被 辄`<br>• **F5 时相步态（26）：** `既 乃 先 后 早 晚 仍 已 常 终 尽 增 减 逾 始 今 曾 将 永 暂 遂 待 再 渐 顿 愈`<br>• **C1/C3 域转算子：** `耗 补 失 读 选` | $f : A \to B$（`化`）、`际 : α → α → Prop`、$\mathrm{do} : \mathrm{Act} \to \alpha \to \alpha$（`使`）、`K_1`/`K_5` 迁移 |
| **② `形` · 凝结与边界载体** | 将持续动态凝结为可再观测、可再组合的稳定载体、类型、边界与度量空间（`CGG1` `Obj(dyn)`） | $G_2$（Presburger/基数）、$G_3$（商/载体）、$G_{\mathrm{dom}}$ | **Tier A**（`F3` 部分整体, `F15`, `F16`）、**Tier B0**（`体 用`）、**Tier C1–C3**（`量 限 储 率 距 熵 正 内 代 害`） | `理×本`, `理×影`, `理×构`, `用×本` | • **B0 体用二分（2）：** `体`（承载本体）、`用`（功能接口——与 `RegisterTag: 用` 纤维隔离）<br>• **核心载体（`R1`/`F15`–`F16`）：** `形 体 界 核 态 步 位 端 本 情 物 事 域 层 序 律` + 数词 `零 一 二 三 四 五 六 七 八 九 十 半 倍 级 上 下 大 小 高 低 多 少 众 单`<br>• **C1–C3 域公理载体：** `量 限 储 率 距 熵 正 内 代 害`<br>• **句法凝结头（`DeclHead`）：** `型`（`Ind`）、`构`（`Struct`）、`类`（`Class`）、`系`（`Sys`）、`尺`（`Scale`）、`函`（`Fn/Def`） | $\alpha : \mathrm{Sort}(u)$、$\mathrm{Obj}(\mathrm{dyn}) : \mathrm{Type}_u$、`K_2.Subtype`、`K_4.Quot`、`Struct` $\hookrightarrow \mathrm{Ind}_1$ |
| **③ `关` · 关系、拓扑与流内坐标** | 连接、对比、切分、定位并锚定因果流内部说话者的 `de se` 视角与主动探询 | $G_0$（`同`）、$G_1$（`际 及`）、$G_3$（`分 界 内 外 隔 跨`）、$G_4$（`此 彼 我 己 今 何 孰 谁`） | **Tier A**（`F1`, `F7`, `F9`, `如` 留于 `unmapped_yet`）、**Tier B1**（`离 隔 越 跨`）、**旧极核**（`际 同 分 界 入`） | `理×本`, `用×影`, `公×影` | • **F1 范畴与关系（30）：** `从 至 由 而 自 互 相 为 之 其 者 所 于 在 以` + `合 同 分 界 入` + `逆 异 并 粗 细` + `映 属 含 等` + `如`（`unmapped_yet`）<br>• **F7 指示与拓扑（22）：** `内 外 闭 开 通 连` + `此 彼 他 己 我 汝 旁 向 临 隔 跨 沿 归 离 近 远`<br>• **F9 主动探询（6）：** `何 孰 谁 乌 岂 乎`<br>• **核心关系原语：** `际`（单步）、`及`（`K_5.Lfp(际)` 传递可达）、`如`（依 Rule 2 明文留存于 `lexical_substrate.unmapped_yet`，由 `unmapped_yet_frame` 承接） | $R : \alpha \to \beta \to \mathrm{Prop}$、`K_4.ContextEq`、$\mathrm{Index}_{\text{de se}} : \mathrm{Ctx} \to \alpha$、`Query` |
| **④ `合` · 组合代数与递归生成** | 高阶组合子、K3/反事实逻辑、量词、角色抽取、替换、递归及 `K_1..K_5` 正交代数 | $G_0$（$\mathrm{Sym}(\alpha)$）、$G_1$（$\mu$-递归）、$G_3$（函子/遗忘） | **Tier A**（`F2`, `F3`, `F6a`, `F10`–`F14`） | `理×本`, `理×构`, `公×构` | • **F2 逻辑/K3/反事实（22）：** `非 不 无 且 与 或 若 则 即 故 亦 虽 然 真 假 未 是 抑 苟 倘 悖 设`<br>• **F3 量词与部分论（18）：** `凡 皆 全 各 每 有 唯 仅 多 少 众 单 任 某 俱 兼 体 半`<br>• **F6a 动态/认知模态（13）：** `可 能 得 必 足 容 极 须 固 堪 盖 殆 疑`<br>• **F10–F14 高阶算子（12+4）：** `递 迭`（$\mu$/迭代）、`略 除 滤`（遗忘/差/滤）、`反 顺 左 右`（手性/逆）、`替 换 例`（代换/例化）+ `CGG` `抽 聚 定 展`<br>• **Wall 3 正交代数（`K_1..K_5`）：** `K_1`（`Π/λ/App`）、`K_2`（`Subtype/▷/Restrict`）、`K_3`（`×/∧/⊗`）、`K_4`（`Quot/FiberPin`）、`K_5`（`Lfp/Gfp`）<br>• **策略组合头（`TacticHead`）：** `引 施 确 分 归 自反 决 改写 合一 算 化 得 链` | `DaoliGrammar.Metatheory` `Init 0-ax` 正交构造子 `K_1..K_5` |
| **⑤ `界` · 双防火墙与分层元语** | 钉死两条非蕴含断崖（`验 ⊭`, `独 ⊭`）、隔离 `G5` 规范槽、并提供防 Wall 4 悖论的 $L_{n+1}$ 自述引用 | $G_5$（评价参量 $v$, FW2）、分层 $L_{n+1}$（Wall 4）、K3 监视（Wall 1） | **Tier A**（`F6b` FW2, `F8` 元语言）、**Tier C4**（`验 义 生[∅_dyn]`） | `验 ⊭`, `独 ⊭`, `向〔生〕`, `公 ⇄` | • **Wall 1（`K_6a`, `验 ⊭`）：** `验`（有限监视）、`未`（`.u` 待决）、`实`（解放为 `有限实`）、`测 监 试 讹`<br>• **Wall 2（`K_6b`, `独 ⊭` + `F6b`）：** `独 义 生[∅_dyn] 计 愿` + 隔离槽 `normative_modals_fw2`（`勿 应 宜 欲 敢`）+ **16 跨 FW2 双面 `(字, 位)` 守卫槽（17 汉字）**<br>• **Wall 4（`K_6c`, `F8` 分层元语言 $L_{n+1} \to L_n$）：** `称[n+1] 曰 谓 名 言 辞 也 矣 焉 耳` + `读 [U]`（禁止跨层引入）+ `归图`（外来精符号回归卡） | `K_6a`（`WindowClosed`）、`K_6b`（`ParamIndep` / `TaintEffect`）、`K_6c`（`Quote_n`） |

#### Erlangen 变换不变层级（`G0`–`G5` + `G_dom`）

- **`G0`（全对称群 $\mathrm{Sym}(\alpha)$）：** 任意元素置换不变（`不 且 凡 同` 及导出 `有 无 或 则 唯 非 莫 皆 各`），纯 `Init` 多态逻辑。
- **`G1`（`际` 互模拟不变）：** 保持单步演化图结构（`必 可 及 先 后 成 坏 动 静 存 亡`、`Gfp`、`Bisim`）。
- **`G2`（基数与可加测度不变）：** 计数与 Presburger 不等式界（`多 少 半 过 足 倍 零 一 二 三 …`、`Farkas`）。
- **`G3`（语境因子与商划分不变）：** 边界分割与覆盖（`内 外 分 合 因 以 界 体 用`、`Sheaf`、`Sunyata`）。
- **`G4`（流内 `de se` 本质索引）：** 锚定流内此时此身（`此 彼 我 己 今 昔 往 来 孰 谁 何`）。
- **`G5`（外部评价参量 $v$ — FW2 严格隔离）：** 依赖规范估值 $v$（`宜 应 勿 当[O] 欲 敢`、`Dharma@S3`）。
- **`G_dom`（领域公理层级）：** 需要超越裸转移的领域公理（`熵 储 耗 率 距 正 代 害`、`Hilbert`、`Kraus`、`Gauge`、`Spinor`、`Topos`、`Noether`）。

### 1.4 零碰撞核算：`189` 槽、`16/17` FW2 护栏、`9` 解放过程字与 `307` 旧锚点兼容契约

1. **已物化 `189` 槽零碰撞矩阵（`F1`–`F16`）+ `18` `syntactic_fibers`（`v3.0.0` `slot_matrix_189`）：**
   - `52` 洁净 `v2.5.0` 旧基底字（`54` 字扣除污染裸 `当` 与量词变体 `两`，保留 `如` 于 `unmapped_yet`），
   - `+ 8` 跨层 `ROOT` 指针（`合 同 分 界 入 内 序 量`），
   - `+ 34` 跨层 `DER` 指针（`逆 异 并 粗 细 真 假 未 多 少 众 单 先 后 早 晚 仍 已 常 终 尽 增 减 逾 足 容 极 外 闭 开 通 连 高 低`），
   - `+ 84` `[NEW-S1]` 非领域结构算子，
   - `+ 6` `[NEW-NUM]`（`零` 彻底拆离 $0 \neq \emptyset \neq \neg\exists$，另 `五 七 八 九 十`），
   - `+ 5` `[NEW-S3·FW2]`（`勿 应 宜 欲 敢`，严格隔离于 `normative_modals_fw2`）。
   - **合计：** $52 + 8 + 34 + 84 + 6 + 5 = \mathbf{189}$ 槽（**0** 内部碰撞，**0** `banned_nicknames` `13` 枚西方音译绰号 `克凯厄吕康斯泡洛箭铃阿马鸽` 碰撞；古典全称否定 **`莫`**〔`莫不/莫能/莫非` → `K1.NoExists`〕已从 `banned_nicknames` 释放并按多纤维入表），显式纳入已在 `lexical_substrate` 中的 `7` 个洁净 `v2.6` 扩展字（`两我汝承用行遇`，共 `154` 洁净基底字、`v3.1.0` 扩展至 `162` 字），并在 `syntactic_fibers` 正交索引 **`18` 个 `unified_wen.py` 句法/域标头**（`形关称构类型函系尺监锚令配施前链理公`）。
2. **`16` 个跨 FW2 双面守卫槽位（`17` 汉字，拆分 `FW2-15a 诚` / `FW2-15b 信`）与零词禁多纤维路由（`当/常/欲/敢/应/宜/勿/莫`）：**
   - **「当」三拆历史沿革与零词禁多纤维原理（`FW2-01`）：** 在 `v3.0.0` 基线中，裸 `当` 曾从 `lexical_substrate.structural_relators` 移出，依 `StructuralBasis.FiberPolysemy.dang_split_restores_lossless_and_fw2` 路由为 `即`、`今` 与 `应`。在现行**零词禁多纤维原则**下，`当` 与 `常、欲、敢、应、宜、勿、莫`（及 `则、为、故、上、而、以、可、必、宁、微、诚、信`）均按显式语境纤维入图，**废止整词词法禁令**：
     - **`S1`（动力学/逻辑）**：`当且仅当`（`IFF` / `Core.Iff`，亦作 `当@即`/`即`）、`当此/当际`（`t = now`，亦作 `当@今`/`今`）、`稳当/得当/妥当`、`甲欲X`（`Val(agent)`）、`知危而敢行`（险阈行动）、`相应/应对/适应/应之`（因果响应）、`器宜其境/相宜/适宜`（结构适配）、`勿使X`（`RestrictTransitions`）、`莫不/莫能/莫非`（`K1.NoExists`）；
     - **`S2`（经验窗口）**：`当下/当前/当时`、`欲往而未果`、`见险敢越`、`测得相应/适宜`、`有限窗莫见违`；
     - **`法`（显式 `Val` 条件策略）**：`既欲V，宜A勿B` / `既欲V，当A/应A/莫为B`；
     - **`S3`（无条件规范立向）**：`当为/应当`（亦作 `当@应`/`应`）、`normative_modals_fw2`（`勿 应 宜 欲 敢`）及无条件规范 `常/莫`，恒守 `forbid_lean_anchors = true`、`lean_anchors = []`。
     - **裸歧义与污点防线：** 真正裸露或语境未闭合的歧义用法吐出 `缺 / MetaFork / OPEN_LOCUS`（与 `如` 同理；在 `daoli-elab`/`daoli-goal` 中绑定态有效，未绑定裸 `当` 报 `E-ELAB-UNKNOWN-IDENT`），绝不作词法禁词；Firewall 2（`独 ⊭`）纯在语义与污点层强制（`S3` 零 `lean_anchors`、禁止无条件 `S1 → S3` 偷渡、`[U]` 隔离）。
   - **其余 15 个双面槽（16 字）：** 基底内 `8` 字（`则 为 故 上 而 以 可 必`）+ 隔离/扩展 `8` 字（`宜 应 勿 宁 微 诚 信 常`）。
3. **解放 `8 + 1`（`9`）个被窄领域劫持的 Tier B 通用过程字（已在 `v3.0.0` 完成）：**

| 回归 Tier B 裸字 | `v3.0` 窄领域复合别名 | 解放后的 Tier B 通用过程义（`Init 0-ax`） | 原窄领域 Lean 锚点（已在 `v3.0.0` 迁移） |
| :---: | :---: | :--- | :--- |
| `退` | `退相` | 通用退步 / 回撤 / 退出边界（与 `进` 对偶） | 量子退相干捏缩通道（`QuantumOperatorLayer/Dephasing.lean`: `pinch`） |
| `聚` | `鞅聚` | 通用汇聚 / 聚集（与 `散` 对偶） | 正上鞅后验收敛（`ratio_supermartingale`） |
| `破` | `扰破` | 通用破局 / 打破边界 | 量子不相容测扰破缺（`incompatible_implies_instrument_disturbs`） |
| `显` | `共显` | 通用显现 / 显明（与 `隐` 对偶） | 联合 POVM 相容无扰（`JointPOVMCompatiblePair`） |
| `隐` | `界隐` | 通用隐微 / 隐藏（与 `显` 对偶） | 视角报告遗漏外态（`cycle_two_reports_of_omission`） |
| `源` | `外源` | 通用本源 / 来处 | 多代流外源补给（`Course / Balances / givenOver`） |
| `开` | `补开` | 通用拓扑开放 / 开启（与 `闭` 对偶） | 外有补流之无尽闭破除（`cycle_reading_not_finite`） |
| `易` | `对易` | 通用变易 / 易换 | 算子对易子 $[A, B] = 0$（`Daoli.NativePeriphery.«对易»`, `«码换律不异»`） |
| `实` *（v2.6.0 第 9 字）* | `有限实` | 通用充实 / 实况（与 `虚` 对偶） | 有限步实验（`Takes / fixes_of_takes`） |

4. **`307` 旧锚点只读兼容契约（`M5.1` 增量交付）：**
   - 历史 `v2.5.0` 单字锚点（**`30` 极核 + `223` 衍生 + `54` 基底 = `307`**）在封存收据（`results/records/*.json`）与 `treatise_40` 链接中保持不变；`M5.1` 在 `daoli-glyph-dag.json` 与 `daoli/wen2_morphology.py` 提供只读 `legacy_307_aliases`（`legacy_v25_aliases`）映射层，新 `Daoli-Wen 2.0` 源码收回被窄域劫持之过程字并依**零词禁多纤维原则**路由（上下文闭合用法如 `当且仅当`、`当此`、`稳当` 解为 `定`，真正裸歧义用法吐出 `缺 / MetaFork / OPEN_LOCUS`，而非单字词禁）。

### 1.5 `W3F1`（`5f384b6a42`）在 `daoli-glyph-dag.json v3.0.0` 已落地的十项修复

全部 **10 项 `v2.6.0` 审计缺陷**已在 `main @ 5f384b6a42` 完成清零（`tools/research/daoli_glyph_dag.py --verify` 机读表见 `experiments/wall3-fixed-point/wall3_glyph_algebra.json#task_a_10_defects_resolution`；现已升级至零词禁多纤维检校）：

1. **移除 `structural_relators` 裸 `当`（历史 `v3.0.0` 基线 `16 -> 15` 字，基底在 `v3.0.0` 共 `154` 字、`v3.1.0` 共 `162` 字）：** `B-03/15/45` 改 `即`，`B-29` 改 `应为`；现行 SSOT 已在此基础上补全 `当且仅当`（`S1` `IFF`）、`当此`/`当际`/`稳当`/`得当`/`妥当` 及 `当/常/欲/敢/应/宜/勿/莫` 多纤维坐标（无词禁）。
2. **补齐 Tier B0/B1 幽灵名单并去重 `动`（`42 -> 41` 唯一）：** 将缺失于 `v2.6.0` `408` 形式闭集的 **`24`** 字（`4` Tier B0 `化, 成, 坏, 立` + `17` Tier B1 `作, 动, 取, 变, 存, 定, 往, 散, 断, 来, 舍, 虚, 观, 起, 越, 进, 降` + `3` `non_cwm \ (B0∪B1)` `利, 寡, 损`）以零环、零 OOV 接入 `derived`（`223 -> 247`，闭集 `408 -> 431`）。
3. **解放 9 劫持裸字并迁移窄领域别名：** `退相/鞅聚/扰破/共显/界隐/有限实/外源/补开/对易` 与 `native_kernel_bindings`（`«码换律不异»`、`«非对易实证»`、`«对易»`）全部正名。
4. **消除 Tier B → Tier C 向上泄漏并 34 处拆分 `更`：** 重写 `开`、`及`（断绝 `及→多→量`）、`升`、`降`、`增`、`减` 纯落于 `序/步/际`，`借` 归入 Tier C1，`更` 拆为动词 `变/换` vs 迭代度 `再/愈/迭`。
5. **修复 `否则` 闭集逃逸：** `否则 := 不 + 然 + 则`（`StructuralBasis.MinimalGenerators.fouze_iff_not_then`：基于 `genNot P → Q` 的定义等价 `Iff.rfl`，以 `不然则` 为闭集内展开）。
6. **统一 `"role": "map"` → `"invariant"`（`SK1`）：** 迁移 `29` 极核 + `124` 衍生 + `5` 叠词 + `10` 复合词共 **`168`** 处（`0` 残留 `"map"`）。
7. **统一 FW2 双面计数表述：** **`16` 个双面守卫槽位（`FW2-01..FW2-16`），覆盖 `17` 个受护汉字**（含 `FW2-15a 诚` / `FW2-15b 信`）。
8. **确立 `CP1` 纤维表（`用, 读, 引, 假`）：** 落入 `cp1_fiber_table` 并机检 `FiberContextDisjoint`。
9. **物化 `189` 槽矩阵与 `18` 句法/域标头：** 写入 `slot_matrix_189`（含 `两我汝承用行遇`）与 `syntactic_fibers`。
10. **升级 `compounds` 代数模式与 Check 15 过渡：** `compounds.algebra_schema` 升级为 `K1_App .. K6c_Wall4` + `idiom_drift` + `unmapped_yet`，并新增 `TIER_B_PROMOTED` / `HOMOGRAPH_SPLIT`（`舍`）。

### 1.6 诚实回答「文字集是否已完全闭合？」（`P0-2`）

基于 `W3F1` 普查收据（[`wall3_census.json`](../../../experiments/wall3-fixed-point/wall3_census.json)、[`WALL3-GLYPH-ALGEBRA.md`](../../../experiments/wall3-fixed-point/WALL3-GLYPH-ALGEBRA.md) §5），给出精确可证伪的边界答复：

- **Wall 3 内 `83/83` 个 `0`-公理 Lean 模块实现 `100%` 覆盖：** 在全仓普查的 `97` 个 Lean 模块（`325` 类型构造子、`2,495` `def`/`abbrev` 算子、`4,372` 证成定理、`0` `sorry`、`0` 自撰公理）中，全部 **`83/83`（`100%`）** Wall 3 内部 `0`-公理 `Init` 模块（`BecomingKernel` `7`、`BecomingSpine` `23`、`Becoming` `1`、`DaoliGrammar` `28`、`StructuralBasis` `5`、`BoundaryCalculus` `1`、`CompilerTarget` `2`、`DaoliUCIC` `12`、`DaoliL2` `3`、`CharacterPolymorphism.Core` `1`）均可无损编译至 **`MinGen11 + 2 OpenSlot` 与 `8` 个正交生成元（`K_1..K_5 + K_6a/b/c`）** 构成的 `431` 字闭集之上。
- **Wall 3 之外（`12` 个 `host_lean_only`/Mathlib 模块 + 皮亚诺乘法）：** `12` 个外部桥接模块（`CharacterPolymorphism.InformationBounds`、`DaoliDSL`、`DaoliL2HostBridge`、`DaoliL2Periphery`、`DaoliNativePeriphery`、`DaoliNativeSynthesis`、`DaoliUCIC.CarneiroSoundness`、`DaoliUCIC.ClassicalConsistency` 等）以及任意变量乘法（`OpenSlot.乘`）、非 Miller 高阶统一（Goldfarb）、全关系一阶逻辑（Church）与无限维连续分析显式越出 Wall 3 可判定界，必须经 `host_lean_only` 委托或 Path B `域桩` 显式引公理。
- **Wall 4 单层不可自证（`2` 个 `Diagonal` 模块）：** `Becoming.Kernel.Diagonal` 与 `Becoming.Diagonal`（`OpenSlot.称`、`K_6c`）处于单层自指界之外：任何层 $L_n$ 均不能在层内无外援自证自身一致性 $\mathrm{Con}(T)$ 或定义同层全局真（`「层内可闭，层间不封；闭则不自称，自称则不闭」`）。
- **Rule 2 语料可证伪性（`unmapped_yet`）：** `83` 个形式 Lean 模块的 `100%` 覆盖**绝不等于**对自然汉语或未来未知现象的封闭完备（`Finite ⊭ Eternal`，`Wall 1`）。`如` 依 Rule 2 明确保留在 `lexical_substrate.unmapped_yet`（`依然未知`），不可逆习语则标 `idiom_drift` 而不强拆。

---

## 二、四道数学界限 vs. Paper 15 五道经验硬墙

| 界限墙 | 精确数学刻画 | 闭合能力与架构落地（`K_6a/b/c` 与 Wall 3） |
| :--- | :--- | :--- |
| **Wall 1 · 经验边界（`K_6a`, `验 ⊭`）** | `Finite ⊭ Eternal`（`Becoming.PremiseRecognition`）：有限通过前缀仅得 `.u`（待决）或实测反驳，永不证成永恒真。 | 全局锁定 `NEVER_CERTIFIED_BY_FINITE_LOGS`；零命中条目留作 `unmapped_yet`（`如`，`依然未知`，绝不视作 `死字`）；不可逆历史习语显式标 `idiom_drift`。 |
| **Wall 2 · 规范边界（`K_6b`, `独 ⊭`）** | `Dynamics ⊭ Orientation`（`Becoming.EvaluativeIndependence`, `ParamIndep`）：评价参量无关的动力学律永不蕴含规范目标。 | `16` 个双面字槽位（`17` 字，含 `当 -> 即/今/应` 与多纤维 `当/常/欲/敢/应/宜/勿/莫`）按上下文纤维隔离（`S1`/`S2`/`法`/`S3`），**不做词法禁词**；污点格 `S1 ≤ S2 ≤ S3` 单调传播，而 `U`（`界读`）**严格孤立且不可跨层引入**（`forbidReadingU`，`join(U, non-U) = none`，`E_READ_IMPORT`）；`S3` 强制 `lean_anchors == []`。 |
| **Wall 3 · 算法可判定墙** | **墙内：** 三值/布尔 + Presburger/`QF_LRA` + `EUF` + 模态 $\mu$-演算 + Miller 统一 + 有限见证 + 显式 μCIC 证明项（覆盖 `83/83` 内部模块）。<br>**墙外：** 任意乘法（`OpenSlot.乘`，Gödel）、非 Miller 高阶统一（Goldfarb）、全关系一阶逻辑（Church）、无限维连续分析（`host_lean_only`）。 | **墙内 100% 自动闭合且经冻结微核核验**（`算` 将 `daoli-smt` Farkas/EUF 见证译为纯 μCIC 证明项）；触墙即显式停机（`E_WALL3_UNDEC` / `WALL_UNDECIDABLE_DELEGATE`），过静态防火墙后单轨委托主机 Lean 4。 |
| **Wall 4 · 自指与元理论墙（`K_6c`）** | Lawvere / Tarski 对角线（`Becoming.Kernel.Diagonal`）与 Gödel II：单层不可构造无分层自真谓词（`不+自+者`）或无外援自证 $\mathrm{Con}(T)$。 | **「层内可闭，层间不封；闭则不自称，自称则不闭」**：第 $n$ 层由第 $n+1$ 层（`称[n+1] ... 曰`）分层引用与描述（逆层/同层自指报 `E_WALL4_STRATA`），实现可信度通过三实现异构差分互验（`daoli-kernel` WASM × `referee-py` × `0`-ax `KernelSoundness.lean` 行为一致互验，而非孤立系统自身一致性证明）加以校验。 |

> **与 Paper 15 五道经验硬墙的区分（[`paper15-compositional-alignment-formal-answer-and-five-walls.md`](../../../papers/compositional-alignment-formal-answer-and-five-walls/paper15-compositional-alignment-formal-answer-and-five-walls.md)）：** Paper 15 的 Wall 3（授权通道内容重叠）与 Wall 4（前沿非凸训练动力学与延迟净收益上限）属于物理/经验世界不可消除的硬界；`Daoli-Wen 2.0` 证死其不可行边界并编译 $O(n)$ 零导入运行时护轨，绝不宣称纯语法能够消除物理世界的通道重叠。

---

## 三、`W3F1` 极小正交代数（`K_1..K_5` + `K_6a`/`K_6b`/`K_6c`，取代临时 `C1`–`C8`）

### 3.1 `8` 个 Lean `0`-公理 Padoa 独立生成元与 `MinGen11 + 2 OpenSlot`

`W3F1` 退役了临时的 `C1`–`C8` 表层规则集，将全部组合形态无例外地编译到 **`5` 个核心正交构造生成元（`K_1`–`K_5`）+ `3` 个独立检验的边界门（`K_6a`、`K_6b`、`K_6c`）= `8` 个不可约代数生成元**，坐落于 **`MinGen11`（`11` 个一阶词法原子 `不 且 凡 同 · 者 · 际 及 分 量 · 此 · 宜`，在 `StructuralBasis.MinimalGenerators` 由 `core_not_independent` .. `core_ought_independent` 证成 `0` 公理独立，外加定义等价 `fouze_iff_not_then`）+ `2` 个开放槽（`称`、`乘`）** 之上。在非非预测类型签名（`Sort(Level)`）下，这 `8` 个代数生成元与 `MinGen11` 已在 `DaoliGrammar.Metatheory`（`CognitiveGrammar.wall3_*`）全部证成 **`0`-公理 Padoa 独立**：

| 编号 | 形式代数构造子 | μCIC / `CGGExpr` 接地 | 承接之旧 `C1`–`C8` 模式 | `0`-公理 Padoa 独立定理（`CognitiveGrammar.*`）与双模型分离 |
| :---: | :--- | :--- | :--- | :--- |
| **`K_1`** | 非预测角色类型抽象与应用（`Π / λ / App`；导出 `Let`） | `DaoliUCIC.Term.{pi, lam, app}`、`CGGExpr.roleApp` | `C5`（λ/角色绑定）、`C8`（受事位置 `生之`）、`C6` 有向 `相_dir` | `wall3_k1_app_pi_independent` — `(fun f x => f x)` vs 常值塌缩分离 `App` |
| **`K_2`** | 单载体子类型与非对称纤维限定（`Subtype / ▷ / Restrict`） | `CGGExpr.{guard, restrict, bearer, domProj, codProj}` | `C1`（`A ▷ B ≠ B ▷ A`）、`C2`（`Rel ▷ Carrier`）、`C5`（`DynObj`/子类型） | `wall3_k2_sigma_refine_independent` — `{b : Bool // b = true}`（`Restrict(true, b)`）vs `{b : Bool // True}` 分离单载体限定 |
| **`K_3`** | 笛卡尔积与合取（`× / ∧ / ⊗`；导出 `Swap`） | `CGGExpr.{prod, meet, converse, mutual}` | `C6` 对称 `相_sym`/`互`、`zh_grammar.COORDINATE` | `wall3_k3_prod_sym_independent` — 双载体积与 `&&`/`||`（双向 `R x y ∧ R y x` vs 单向）分离 `K_3` 与 `K_2` |
| **`K_4`** | 商划分、语境摘要与纤维标定（`ContextEq / ExactSummary / (字, 位)`） | `CGGExpr.{quotPack, classPack, contPack, atCtx, seq}` | `C3` 商盲 `界盲` 与极性、`C8` `字@境` | `wall3_k4_quotient_fiber_independent` — 细商 `Prod.fst` vs 平凡商分离 `K_4` |
| **`K_5`** | 归纳 / 余归纳不动点（`Lfp / Gfp`；导出 `及`、`Box`） | `CGGExpr.{lfp, gfp, redup}` | `C7` 叠词迭代 `AA`（`步步`、`代代`） | `wall3_k5_fixpoint_independent` — 无界 `Lfp`/`Gfp`（`«及» chainStep2`）vs 单步 `(0, 2)` 分离 `K_5` |
| **`K_6a`** | **Wall 1 经验门**（`WindowClosed` / `.u` / `finiteWindow`） | `CGGExpr.monitor`、`LossTag.finiteWindow` | Wall 1 有限前缀监视隔离（`Finite ⊭ Eternal`） | `wall3_k6a_fw1_gate_independent` — `WindowClosed` / `WindowEq`（`PrefixAgree T trGood trBad`）在 `S2` 强迫 `.u` 而在 `T+1` 分离 |
| **`K_6b`** | **Wall 2 规范门**（`ParamIndep` / `TaintEffect` / `∅_dyn`） | `CGGExpr.offerNode`、`TaintEffect`（`S1 ≤ S2 ≤ S3` + 独立 `U`） | Wall 2 污点隔离（`生生[S3]`、`爱情[S3]`、`计失[S3]`） | `wall3_k6b_fw2_gate_independent` — 对评价参量 `v : Bool` 保持 `ParamIndep` |
| **`K_6c`** | **Wall 4 分层门**（`Quote_n` / `L_{n+1}` `称·曰` / `Level`） | `Sort(Level)`、`CGGExpr.metaLift` | 分层元引用（`L_{n+1}` 引 `< n`；阻断 `Con(T)`） | `wall3_k6c_wall4_gate_independent` — `natLe` + `Diagonal.gap_unsaid`（`quoteValid 1 0 = true` vs 平坦塌缩）在 `K_1..K_6b` 全同而分离 `K_6c` |

- **导出组合子（`:=`）：**
  - `Let(x : A := v, b) := K_1.App(K_1.Lam(.any, A, b), v)`
  - `Swap(p) := K_3.Pair(K_3.Snd(p), K_3.Fst(p))`
  - `Box(R, P, x) := K_1.Pi(y, R x y → P y)`
  - `及(R) := K_5.Lfp(λ X x z, x = z ∨ ∃ y, K_3.Meet(R x y, X y z))`
  - `C1` (`A ▷ B`) `:= K_2.Subtype(head=B, pred=K_2.Restrict(A))`
  - `C5` 角色名物化：`所(V) := K_2.Subtype(Patient(V), K_1.Lam(.patient, V))`、`能(V) := K_2.Subtype(Agent(V), K_1.Lam(.agent, V))`、`者(P) := K_2.Subtype(Subject(P), K_1.Lam(.subject, P))`
  - `C6` 对称互耦：`相_sym(V) := K_1.Lam(x, K_1.Lam(y, K_3.Meet(K_1.App(V, x, y), K_1.App(Swap(V), x, y))))`

### 3.2 表层文法与优先级阶梯

```ebnf
Module        ::= { Decl } ;
Decl          ::= RegisterHdr? DeclCore ( ";" | Block ) ;
RegisterHdr   ::= "[" ("理" | "用" | "向" | "公") ("×" ("本" | "影" | "构"))? "]" ;
DeclCore      ::= "引" ModulePath | "序" | "归图" ForeignSym "{" GuituFields "}"
                | "型" Ident LevelEff? Params ":" Expr "曰" CtorList
                | "构" Ident LevelEff? Params "曰" FieldList
                | "类" Ident LevelEff? Params "曰" FieldList
                | "例" Ident? ":" Expr ":=" Expr
                | "函" Ident LevelEff? Params ":" Expr ":=" Expr
                | "律" Ident LevelEff? Params ":" Expr ("证" TacticSeq | ":=" Expr)
                | "测" Ident ":" Expr | "监" Ident ":" Expr
                | "愿" Ident ":=" StringLit | "读" Ident ":=" StringLit
                | "称" "[" NatLit "]" Ident "曰" QuoteBody ;

(* 优先级：14 字@境 (K_4) > 13 Iter (K_5) / 所·能·者 (K_2+K_1) > 12 相_sym (K_3) / 有·无·非·不 (K_1)
          > 10..9 ▷_fib / ▷ (K_2.Sigma/Fiber) > 8 App (K_1) > 7..1 Rel / ¬ / ∧ / ∨ / → / ↔ / ⊢, ⊭ *)
```

### 3.3 `C1`–`C8` 典型用例无例外编译、同纤维极性定型与污点隔离

所有 `K_1..K_5 + K_6a/b/c` 构造严格保持三元格 $(\{\mathtt{S1} \sqsubseteq \mathtt{S2} \sqsubseteq \mathtt{S3}\},\, \sqcup)$ 内的 FW2 污点单调性；而 **`U`（`界读`）严格孤立于该格之外、不可跨层引入**（`forbidReadingU`，`join(U, non-U) = none`，任何 `S1`/`S2`/`S3` 声明引用 `U` 均以 `E_READ_IMPORT` 静态拒收）。

| 旧式 | 用例 | `W3F1` Wall 3 正交代数编译（`K_1..K_5 + K_6a/b/c`） | 层级与污点 | 消解说明 |
| :---: | :--- | :--- | :---: | :--- |
| **C1** | `蜂蜜` ≠ `蜜蜂` | `蜂蜜 := K_2.Sigma(蜜, Restrict(蜂))` ≠ `蜜蜂 := K_2.Sigma(蜂, Restrict(蜜))` | `S1 / cleanS1` | 消解 `P0-2`：`蜂/蜜` 驻于域词典（`zh_grammar_golden_v1`），经 `K_2` 编译而无需临时表 |
| **C2** | `爱情` / `友情` | `爱情[S1] := K_2.Fiber(IsNonPossessiveLove, 情)`；`爱情[S3] := K_6b.Offer(爱_norm, 情)[∅_dyn]`；`友情[S1] := K_2.Fiber(CoRegulation, 情)` | `S1`（力学）\| `S3`（愿向） | **消解 `P1-4`：** `爱情[S1]` 锚定 `BoundaryCalculus.IsNonPossessiveLove`；`爱情[S3]` 带 `S3` 污点且 `anchors == []` |
| **C3** | `有情` / `无情` / `非闭` / `界盲` | `有情 := K_1.App(有, K_4.FiberPin(情))`；`无情 := K_1.App(无, K_4.FiberPin(情))`；`非闭 := K_1.App(非, K_5.Closed)`；`界盲 := K_4.QuotBlind(Agree s t ∧ P s ∧ ¬ P t)` | `S1 / cleanS1` | **消解 `P1-6`：** 同纤维极性定型 + `▷`（`K_2`）vs `∘`（`K_1/K_4`）vs `⊗`（`K_3`）+ 商盲 `界盲` |
| **C4** | `假如` / `如果` / `如何` | `unmapped_yet_frame(假, 如)`、`unmapped_yet_frame(如, 果)`、`unmapped_yet_frame(如, 何)` | `S1 / cleanS1` | 依 Rule 2 将 `如` 明文保留于 `unmapped_yet`，不妄称裸 `如` 已有封闭 `K_4` 定律 |
| **C5** | `所生` / `能生` / `观者` | `所生 := K_2.Sigma(Patient, K_1.Lam(.patient, 生_mech))`；`能生 := K_2.Sigma(Agent, K_1.Lam(.agent, 生_mech))`；`观者 := K_2.Sigma(Subject, K_1.Lam(.subject, 观))` | `S1 / cleanS1` | 类型化 `RoleSlot` 投影；若 `生` 为 `向〔生〕`，`K_6b` 阻断剥除 `S3` |
| **C6** | `相生` / `相助` / `互补` / `储耗` | `相生 := K_3.Meet(生_mech, Swap(生_mech))`；`相助 := K_1.App(助, partner)`（有向 `相_dir`）\| `K_3.Mutual(助)`（对称 `相_sym`）；`互补 := K_3.Meet(补, Swap(补))`；`储耗 := K_3.Prod(储[D](x') + 补 ≤ 储[D](x) + 耗)` | `S1 / cleanS1` | **消解 `P1-5`：** 纤维标定精准区分 `相_sym`（`K_3`）与 `相_dir`（`K_1`），对接 `DissipativeOpen` `储耗` |
| **C7** | `步步` / `生生` | `步步 := K_5.Lfp_Iter(步)`；`生生 := K_6b.Offer(S3, K_5.Gfp_Open(生[∅_dyn]))` | `S1`（`步步`）\| `S3`（`生生`） | **消解 `P1-4`：** `Taint.join` 跨 `K_5` 迭代保 `S3`（`lean_anchors == []`） |
| **C8** | `生之` / `当@今` / `当且仅当` vs `当@应` | `生之 := K_1.roleApp(.patient, 生_mech, 之[.patient])`；`当且仅当 := Core.Iff` / `当@今 := K_4.FiberPin(当→今, S1)`；`当@应 := K_6b.Offer(当→应, S3)` | `S1` \| `S3`（`应`） | 零词禁多纤维路由（承接 `dang_split_restores_lossless_and_fw2`）：上下文闭合用法（`当且仅当`、`当@即`/`当@今`、`当此`、`稳当` 等）入 `S1`；`当@应` 仅限 `S3`（`lean_anchors == []`）；裸歧义发 `缺/MetaFork` |
| **P1-12** | `否则` | `否则 := 不 + 然 + 则`（闭集内展开 `不然则`） | `S1 / cleanS1` | **消解 `P1-12`：** 消除超集外 `否`（`fouze_iff_not_then`：基于 `genNot P → Q` 的 `Iff.rfl`） |

- **同纤维极性定型（`P1-6`）：** `不 : Prop → Prop`（`¬ P`，谓词/句否定如 `不闭`）；`非 : ∀ {α}, α → α → Prop` / `(α → Prop) → α → Prop`（`x ≠ y`、`¬ C x`，类别/系词排斥如 `非对易`、`非闭`）；`无 : ∀ {α}, (α → Prop) → Prop`（`¬ ∃ x, P x`，存在/通道关闭如 `无情`）；`有 : ∀ {α}, (α → Prop) → Prop`（`∃ x, P x`，通道开启如 `有情`）。

### 3.4 `idiom_drift` 四项判据（`T1`–`T4`，`PRC7` `P1-11` 与 Rule 2）

依 Wall 1 / Rule 2（`道可道，非常道`），凡经历历时不可逆语义漂变的固定多字词，**绝不强拆为 `K_1..K_5`**（强拆 `东▷西` 触发 **`E_IDIOM_SPLIT`**），而是依 **`T1`–`T4`** 标为 `idiom_drift` 并原子绑定：

1. **`T1` · 非可组合性：** $\forall f_1\,f_2\,k,\; \mathrm{meaning}(AB) \neq \mathrm{eval}(K_k(\mathrm{decode}(A, f_1), \mathrm{decode}(B, f_2)))$。
2. **`T2` · 历时不可逆性：** 历史漂变已切断共时可组合线索（如 `东西` 与 `马上` 已不可从字面义逆推）。
3. **`T3` · 整体原子绑定：** 编译为 `Term.Const(holistic_id)` 直接映射其全图坐标，不产生子字 AST 拆解。
4. **`T4` · Rule 2 与防火墙诚实性：** 必须显式标 `tag = "idiom_drift"`，绝不伪装成 `C1`–`C8`/`K_1`–`K_5`，也绝不删改 `unmapped_yet`。
- **典型 `idiom_drift` 见证（严格对齐 `daoli-glyph-dag.json v3.0.0` `compounds.idiom_drift.canonical_examples`）：** **`东西`**（器物/载体 `物`，非空间合取）、**`马上`**（顿/即刻，非 `OrderPolarity(上) ▷ Entity(马)`）、以及 **`左右`**（`idiom_drift_when_approx`：约略 `略近/上下` 义标 `idiom_drift`，与手性对 `左 ⊗ 右` 经 `CP1` 区分）。

### 3.5 默认自然书写、4 类最小消歧触发器与 Rule 2 `unmapped_yet`

默认源码自然书写连续汉字词（`假如/如果/如何/蜂蜜/蜜蜂/爱情/友情/有情/无情/生生`），仅当出现以下 4 种情况之一时才要求显式加 `▷` / `∘` / `@`：
1. `AMBIG_PARSE_SPLIT`（3 字及以上产生 $\ge 2$ 棵合法 `K_1..K_5` 树）；
2. `AMBIG_INTRA_FIBER`（同一纤维内同字多义，如 `假@值` vs `假@设`、`干@乾` vs `干@幹`）；
3. `AMBIG_FW2_DUAL`（裸露且语境未闭合之双面算子在 `S1`/`S3` 均能解析而无上下文定纤时，吐出 `缺 / MetaFork / OPEN_LOCUS` 或要求 `@`/`▷` 消歧；上下文已闭合之 `当且仅当`、`当此/当际`、`稳当/得当/妥当`、`甲欲X`、`知危而敢行`、`相应/应对`、`器宜其境`、`既欲V，宜A勿B`、`莫不/莫能` 等直接解为 `定`，不再因词禁阻断）；
4. `AMBIG_ZERO_SLOT`（普通及物应用与 `K_1` 受事/意动位置槽存在双解）。
- **Rule 2 `unmapped_yet`（`依然未知`）：** 有限语料中零命中永不等于 `死字`（[`2026-12-05-no-dead-characters-still-unknown.md`](../../../sources/15-codex-theory-conversations/2026-12-05-no-dead-characters-still-unknown.md)）。在 `daoli-glyph-dag.json v3.0.0` 中，**`如` 明确保留于 `lexical_substrate.unmapped_yet`**，`假如`/`如果`/`如何` 通过 `unmapped_yet_frame` 编译而不妄称裸 `如` 已有封闭 `K_4` 规律。

---

## 四、外来精符号（罗马拼写优先）与强制「归图」契约

### 4.1 四条正字与锚定铁律

1. **罗马拼写优先 + 国际数学单符：** 外来精符号以无变音符的规范 ASCII 拼写作为主标识符（`[A-Z][A-Za-z0-9_]*`；**绑定变量须匹配 `[a-z][A-Za-z0-9_]*`**，禁用大写 `P`/`R`），并支持标准希腊/逻辑单符（`α..ω`, `∀ ∃ λ → ↔ ⊢ ⊭ ⊗ ∘ ▷ :=`）。原始变音符与原语文字（`Śūnyatā`、`शून्यता`、`Pratītyasamutpāda`、`धर्म`）无损保留在 `metadata.original_script` / `native_spellings` 中。
2. **与中文算子零摩擦混写：** 外来精符号作为一等原子直接参与 `K_1..K_5` 与中文算子组合（如 `∀ (h : Hilbert), Kraus 映 h → 正`、`Ville ▷ 监`、`SmallGain ▷ 环环`、`Sunyata ∘ 界`）。
3. **强制「归图」契约（无一字悬空）：** 未在作用域内登记有效 `归图` 卡的外来符一律以 **`E_GUITU_MISSING`** 拒收。内置豁免项（`Type`, `Nat`, `Prop`, `Sort`, `Bool`, `True`, `False`, `G0`–`G5`, `G域`, `S1`–`S3`, `U`, `L0`–`L2`, `PathA_Expansion`, `PathB_DomainStub`, `E_*`）与 `validate_wen2_full_map.py` 的 `BUILTIN_WEN_ROMAN_TOKENS` 一一对应（另含层级/基底词 `Init_0ax`, `Mathlib`, `Empirical`, `S3_EmptyDyn`, `MinGen11`, `K_1`..`K_5`, `K_6a`..`K_6c`），且**绑定变量严格匹配 `[a-z][A-Za-z0-9_]*`**（严禁使用大写 `P`/`R` 绑定变量）。每张卡必须提供完整 `coords`（`register/role/cluster/erlangen_grade/dep_tier`）及**唯一回归路径**：
   - **路径 A · 组合展开（`:=`）：** 完全由全图已有算子与 `Init_0ax`/`Mathlib` 原语展开，不新增域公理；
   - **路径 B · 显式域桩（`域桩`）：** 必须声明 `axioms_added`、满足 Tier A+B 却反驳该桩的 `countermodel_witness`、Rule 2 `failure_boundary`、`host_lean_only`（越出 Wall 3 时为 `true`），以及跨传统术语的 `tradition_residue`（凡 `S3`/`U`〔`界读`〕必保证 `lean_anchors == []`）。
4. **三表面无损透传：** 罗马精符号在 `文 ⇄ 中文骨架 ⇄ EN ASCII` 三表面间原样不变透传（`project_unified_wen` / `projectUnifiedSurface`）。

### 4.2 首批 `22` 个具体外来精符号全表（`11` 路径 A `:=` + `11` 路径 B `域桩`）

- **路径 A · 组合展开（`:=`，11 个）：**
  1. `Entropy`（`理×本`, `形`, `G_dom`, `Mathlib`, `S1`）：`函 (q p : 分布) => ∑ i, 率 q i · 距_log (率 q i) (率 p i)`（*最邻域对应 Lean 锚点：* `ProbabilityCore.RelativeEntropyDPI.divergence_kpush_le`, `Becoming.FreeEnergy.freeEnergy_eq_divergence`）。
  2. `Martingale`（`理×构`, `化`, `G_dom`, `Mathlib`, `S1`）：`函 (m : 步 → 态 → 率) (滤 : 步 → 态 → 命) => ∀ t, 率_期 (m (t + 1)) (滤 t) ≤ m t ∧ 正 (m t)`（锚 `ConstructiveSynthesis.Ville.IsNonnegSupermartingale`）。
  3. `Ville`（`理×构`, `界`, `G_dom`, `Mathlib`, `S1`）：`函 (m : 步 → 态 → 率) (际 : 步 → 态 → 命) (α : 正率) => Martingale m 际 → 率 (∃ t, m t ≥ 1 / α) ≤ α · m 0`（锚 `ConstructiveSynthesis.Ville.anytime_ville_inequality`；受 FW1 限制，有限前缀仍为 `.u`）。
  4. `SmallGain`（`理×本`, `合`, `G_dom`, `Mathlib`, `S1`）：`函 (c₁ c₂ : 耗散系) (γ₁ γ₂ : 正率) => γ₁ · γ₂ ≤ 1 ∧ 环环 c₁ c₂ → 守核 (储_加权 c₁ c₂)`（锚 `OperationalSpace.Willems.quadratic_small_gain_certifies_kernel`）。
  5. `Markov`（`理×本`, `关`, `G3`, `Init_0ax`, `S1`）：`函 (r : 态 → 态 → 命) (b : 态 → 界) (x y z : 态) => 界同 b x y → 独_条 z x y | b(x)`（*最邻域对应 Lean 锚点：* `Becoming.Blanket.Blanketed.internal_through_blanket`）。
  6. `Bayes`（`理×影`, `化`, `G_dom`, `Mathlib`, `S1`）：`函 (h_prior obs : 分布) => 率 (后 h_prior obs) = (率 (似然 obs h_prior) · 率 h_prior) / 率 obs`（*最邻域对应 Lean 锚点：* `ProbabilisticLearning.PosteriorConcentration.posterior_tail_tends_to_zero`，专属 Bayes 定理待后续补齐）。
  7. `Farkas`（`理×构`, `合`, `G2`, `Init_0ax`, `S1`）：`函 a b => (¬∃ x, 0 ≤ x ∧ a·x ≤ b) ↔ (∃ y, 0 ≤ y ∧ 0 ≤ yᵀ·a ∧ yᵀ·b < 0)`（锚 `[]` / `planned_m53_smt`，Wall 3 墙内，驱动 `M5.3` `算`）。
  8. `Congruence`（`理×构`, `关`, `G0`, `Init_0ax`, `S1`）：`函 {α : Type} (r : α → α → 命) (f : α → α) => ∀ x y, r x y → r (f x) (f y)`（*最邻域对应 Lean 锚点：* `Becoming.Kernel.Modal.ContextEq`，专属 EUF 同余定理待后续补齐）。
  9. `Bisim`（`理×本`, `关`, `G1`, `Init_0ax`, `S1`）：`函 {α β : Type} (r₁ : α → α → 命) (r₂ : β → β → 命) (sim : α → β → 命) => ∀ x y, sim x y → (∀ x', r₁ x x' → ∃ y', r₂ y y' ∧ sim x' y') ∧ (∀ y', r₂ y y' → ∃ x', r₁ x x' ∧ sim x' y')`（*最邻域对应 Lean 锚点：* `Becoming.Kernel.Enriched.VSimulation`，双系统互模拟专属定理待后续补齐）。
  10. `Gfp`（`理×本`, `合`, `G1`, `Init_0ax`, `S1`）：`函 {α : Type} (f_op : (α → 命) → (α → 命)) (x : α) => ∃ s_set : α → 命, (∀ u, s_set u → f_op s_set u) ∧ s_set x`（锚 `Becoming.Kernel.Modal.Gfp`）。
  11. `Willems`（`理×本`, `化`, `G_dom`, `Mathlib`, `S1`）：`函 {α β γ : Type} (储 : α → 整数) (补 : β → γ → 整数) (耗 : α → 整数) (x : α) (u : β) (y : γ) (next : α → α) => 储 (next x) - 储 x ≤ 补 u y - 耗 x`（锚 `OperationalSpace.Willems.RelDissipative`）。
- **路径 B · 显式域桩（`域桩`，11 个）：**
  12. `Hilbert`（`理×影`, `形`, `G_dom`, `Mathlib`, `S1`, `host_lean_only: true`, `anchors: []`）：复完备内积空间；反模型为有限离散转移图。
  13. `Kraus`（`理×影`, `化`, `G_dom`, `Mathlib`, `S1`, `host_lean_only: true`, *最邻近仓内 Lean 锚点：* `OperationalSpace.Quantum.no_broadcasting_noncommuting`，专属 Kraus 表示定理待后续补齐）：CPTP 量子通道；反模型为正但非完全正之转置映射。
  14. `Gauge`（`理×影`, `关`, `G_dom`, `Mathlib`, `S1`, `host_lean_only: true`, `anchors: []`）：主 $G$-丛联络与规范冗余；反模型为无平行移动的普通商集 `界`。
  15. `Spinor`（`理×影`, `形`, `G_dom`, `Mathlib`, `S1`, `host_lean_only: true`, `anchors: []`）：$\mathrm{Spin}(p,q) \to \mathrm{SO}(p,q)$ 双重覆盖；反模型为普通矢量。
  16. `Topos`（`理×影`, `形`, `G_dom`, `Mathlib`, `S1`, `host_lean_only: true`, `anchors: []`）：初等意象（有限极限、指数对象、$\Omega$）；反模型为裸预序 `序`。
  17. `Sheaf`（`理×影`, `合`, `G3`, `Mathlib`, `S1`, `host_lean_only: true`, 锚 `CatClosure.SheafGluing.glues_iff_compatible_family`）：局部相容唯一粘合层；反模型为全局粘合受阻的预层。
  18. `Noether`（`理×影`, `界`, `G_dom`, `Mathlib`, `S1`, `host_lean_only: true`, `anchors: []`）：可微作用量对称守恒流；反模型为离散耗散系统（`耗 > 0`）。
  19. `Presburger`（`理×本`, `合`, `G2`, `Init_0ax`, `S1`, `host_lean_only: false`, `anchors: []` / `planned_m53_smt`）：$(\mathbb{Z}, +, <, 0, 1)$ 可判定一阶理论；越入乘法即撞 Gödel 墙。
  20. `Pratityasamutpada`（`Pratītyasamutpāda` / `缘起`，`公×影`, `关`, `G1`, `U`〔`界读`〕, `host_lean_only: false`, `lean_anchors: []`）：`S1` 力学切面对应 `Becoming.Lone`（无孤立自持节点）；`tradition_residue`（`U`）保留十二因缘解脱义不并入动力学。
  21. `Sunyata`（`Śūnyatā` / `शून्यता` / `空性`，`公×影`, `界`, `G3`, `U`〔`界读`〕, `host_lean_only: false`, `lean_anchors: []`）：力学挂接对应 `OpenOntology.open_ontology_universal_non_sealing`（反实体化无封）；中观四句与实证禅观保留于 `tradition_residue`。
  22. `Dharma`（`धर्म` / `法`，`公×影`, `界`, `G5`, `U`〔`界读`〕, `host_lean_only: false`, `lean_anchors: []`）：跨传统剩义（`taint = U`, `anchors = []`）；**`M5.1` 编译器预处理器**在污点计算之前将 `Dharma@S1` $\rightsquigarrow$ `律`（`S1`）、`Dharma@S3` $\rightsquigarrow$ `义/宜`（`S3`, `lean_anchors == []`），而 **`M5.0` 静态 `.wen` 校验器**在 `S1`–`S3` 直接拒收未脱糖的 `Dharma`（`E_FW2_DUAL_BARE` / `E_READ_IMPORT`），绝不允许带 `U` 污点的 `Dharma` 进入 `S1`/`S3`。

---

## 五、自述活规范与 `M5.1`（纯增量）–`M5.5` 解码器派生契约

### 5.1 [`DAOLI-WEN-FULL-MAP.wen`](DAOLI-WEN-FULL-MAP.wen) 四卷分层结构（严守 Wall 4）

> **当前验证状态：** `.wen` 文件已通过 `validate_wen2_full_map.py` 的**句法与结构一致性检查，尚未经 `daoli-kernel` 细化或核验**（实编核验将在 `M5.1`–`M5.3` 展开）。

- **`序 ;` + `卷零`（`[Reg×Role] 归图 <Sym> { ... }`）：** 注册全篇自述用到的外来精符号，零悬空标识符；内置豁免（`Type`、`Nat`、`Prop`、`Sort`、`Bool`、`True`、`False`、`G0`–`G5`、`G域`、`S1`–`S3`、`U`、`L0`–`L2`、`PathA_Expansion`、`PathB_DomainStub`、`E_*`）与 `BUILTIN_WEN_ROMAN_TOKENS` 一一对应（另含 `Init_0ax`、`Mathlib`、`Empirical`、`S3_EmptyDyn`、`MinGen11`、`K_1`..`K_5`、`K_6a`..`K_6c`），且绑定变量匹配 `[a-z][A-Za-z0-9_]*`（禁用大写 `P`/`R`）。
- **`卷一`（$L_0$ 见道全图自述）：** 直接以 `Daoli-Wen 2.0` 写出 `三域`、`三角色`、`依赖层`、`三值`、`一脉流`、`闭之及`、`界盲无全证`、`验不推常`（`验 ⊭`）、`律不推义`（`独 ⊭`）、`愿 生生之向`（`[向×本]`）与 `读 道可道之读`（`[公×影]`）。
- **`卷二`（$L_1$ 分层元语自述 `称[1] ... 曰`）：** 严格在 $L_1$ 谈论 $L_0$ 的 `算子簇`、`不变阶`、`基底三层`、`语法纤维`、`词形树`（已收束至 `W3F1` `K_1..K_5 + K_6a/b/c`、`习语冻`、`归图符` 与 `偏正非交换` 见证）、`污点格`（`S1清`、`S2验`、`S3向` 与正交独立不可引入的 `读隔离` `U读`）与 `禁同层自指`（`引层 < 外层`，由 `Nat.lt_irrefl` 证成）。
- **`卷三`（$L_2$ 解码器派生契约 `称[2] 解码器派生契约 曰`）：** 写死 `往返同构律`（含跨表面不变性 `解 (印 t s₁) = 解 (印 t s₂)` 与单表面往返单射性 `∀ t₁ t₂ s, 解 (印 t₁ s) = 解 (印 t₂ s) → t₁ = t₂`）、`污点单调不失`、`独立核验契约`（`daoli-goal`）、**13 条必拒收码**与异构`三裁判互验`（`daoli-kernel` WASM × `referee-py` × `KernelSoundness.lean` 的三实现差分互验）。

### 5.2 下游里程碑派生总契约（`M5.1` 纯增量至 `M5.5`）

> **`W3F1` 范围校准：** 因 `daoli-glyph-dag.json v3.0.0`（`431` 闭集、10 项 Task A 修复）与 `PRC1`/`PRC2` 归档已随 `W3F1`（`5f384b6a42`）落入 `main`，**`M5.1` 严格限定为纯增量落地**。

1. **`M5.1`（纯增量：`legacy_307_aliases` + `归图` + `wen2_morphology.py` + `daoli contract` + `7` `.wasm`）：** 在 `daoli-glyph-dag.json`（`v3.0.0`, `431` 闭集）增量补齐 `legacy_307_aliases` 与 `foreign_precision_registry`（22 张 `归图` 卡，Check 24 已在主仓同步 `daoli/prc_v3_adt_schema.json` 与 `daoli/zh_grammar_golden_v1.json`）；实现 `daoli/wen2_morphology.py`（直接编译至 `W3F1` `K_1..K_5 + K_6a/b/c`、执行 `idiom_drift` `T1`–`T4`、保留 `如` 于 `unmapped_yet_frame`、`validate_guitu_card`、`307` 只读兼容）；统一 `daoli contract` 并严格保持 `EXPECTED_FROZEN_SHA256` 历史收据不变；刷新 7 个 `.wasm` 与 `web/dist/`（`copy_wasm.mjs` 将 `daoli_cgg_wasm` 改为强制非可选）。
2. **`M5.2`（独立目标解码器 `daoli-goal` + `KernelSoundness.lean` `P1-13` 定界）：** 新增 `< 350` 行 `#![no_std]` `#![forbid(unsafe_code)]` 零外部依赖 crate `daoli-wasm/crates/daoli-goal/`（仅依赖 `daoli-kernel`，严禁导入 `daoli-elab` 等前端），内嵌 `PRELUDE_DCERT` 覆盖 `ConstId 1..35`（`DBool 1..4`、`DNat 10..13`、`dadd 14`、`bnot 15`、`band 16`、`DEq 20..22`、`DFalse 23..24`、`DTrue 25..27`、`DAnd 28..30`、`DOr 31..34`、`dnot 35`），用户声明从 `ConstId >= 40` 起编，剥离 `Thm`/`律` 证明体后直接接入 [`bundle.rs`](../../../daoli-wasm/crates/daoli-elab/src/bundle.rs)；`G-ATK-1..4` 100% 触发 `E_CERT_ROOT_MISMATCH`；新增独立 `import Init` `0`-公理 `KernelSoundness.lean`（不新增 `lakefile.toml`，定界为配合 `DaoliUCIC` 元理论的 `DCERT\x01`/归约/FW2 操作健全性伴侣模块）通过三实现差分互验。
3. **`M5.3`（多文件模块 `引` + `构/类/例` + `算/化/得/链`）：** 实现 `引` 拓扑 DAG（禁环 `E-MODULE-CYCLE`）、内容哈希 `.dcert` 缓存与跨模块 FW2 污点单调继承；通过向后兼容的 `#![no_std]` 虚拟模块 JSON 信封 `{ "entry", "modules": {...}, "cache": {...}, "guitu": [...] }` 驱动 `daoli-elab-wasm` 与 `daoli/wasm_dispatch.py`；将 `构` 降维为单构造子 `Inductive` + 投影、`类`/`例` 有界搜索（`MAX_INSTANCE_DEPTH = 16`）；保持 [`daoli-smt/src/cert.rs`](../../../daoli-wasm/crates/daoli-smt/src/cert.rs) `ConstId 1..52`（`PRELUDE_NEXT_ID = 60`）纹丝不动。完整冲突区间为：`smt` `DBool 1..4`（共享）、`DCmp 5..9`、`DPos 10..14`（`ID_DPOS_REC = 14`）、`DNat 15..18`、未用槽 `19`、`DEq 20..22`（共享）、`DAnd 23..25`、`DFalse 26..27`、`DTrue 28..30`、`DOr 31..34`（共享）、`ID_DPOS_SUCC 35` 及 `36..52` 对照 `elab` `DBool 1..4`、`DNat 10..13`、`dadd 14`、`bnot/band 15..16`、`DEq 20..22`、`DFalse 23..24`、`DTrue 25..27`、`DAnd 28..30`、`DOr 31..34`、`dnot 35` 及用户声明 `>= 40`。在 `daoli-elab/src/smt_bridge.rs` 中，一元 `DNat`（`daoli-elab`）与二元 `DPos`/`DNat`（`daoli-smt`）之间**必须经由 `daoli-kernel` 核验的语义等价转换引理翻译**，而非仅做 `ConstId` 编号重排；连同 `化`/`得`/`链` 生成纯 μCIC 证明项直过冻结微核。
4. **`M5.4`（Stage 2 自举追平）：** 在 `daoli-wasm/wen-compiler/` 实现多态 `Eq.rec`、Scratch→Result 真实 `promote` 深拷贝与基于词法 Token 树的 Prelude 扫描，保留 9 段 / 5 导出 ABI 与 `K-ATK-15` 锚点，确保 `wen-stage2.wasm == wen-stage3.wasm` 比特级不动点与 `K-ATK-1..15` 全过。
5. **`M5.5`（`daoli lsp` + VS Code 插件 + 离线 IDE v2 + 真人盲读）：** 零依赖 `daoli lsp`、本地 VS Code 高亮插件（严守 Rule 7 不发布）、严格 CSP（`default-src 'self'`）离线 `见道` IDE v2（同步 `worker.mjs::projectUnifiedSurface` 至 `v3.0.0`），并向 Ren 呈交 15 分钟 [`HUMAN-BLIND-PACKET.md`](../../../experiments/prc-phase3-eval/HUMAN-BLIND-PACKET.md)（实事求是归档至 `tests.json`/`tests.zh.json` -> [`TESTS.md`](../../../TESTS.md)，未实测绝不编造分数）。

### 5.3 十三条强制拒收码（`卷三 · 拒收码`）

*（标识符映射约定：`.wen` 构造子名使用下划线 `E_*`，而 Rust/Python/CLI JSON 诊断码使用连字符 `E-*`，例如 `E_FW2_DUAL_BARE` $\leftrightarrow$ `E-FW2-DUAL-BARE`、`E_CERT_ROOT_MISMATCH` $\leftrightarrow$ `E-CERT-ROOT-MISMATCH`、`E_GUITU_MISSING` $\leftrightarrow$ `E-GUITU-MISSING` / `E-GUITU-UNANCHORED`、`E_FIBER_COLLISION` $\leftrightarrow$ `E-CONSTR-AMBIG` / `E-FIBER-AMBIG`。）*

`E_FW1_CERT`（有限日志伪造永恒绿灯，`K_6a`） · `E_FW2_SMUGGLE`（`S1` 偷引 `S3` 或 `S3` 卡携带 `lean_anchors`，`K_6b`） · `E_FW2_DUAL_BARE`（未脱糖 `Dharma` 或双面字无条件偷渡 `S3` 规范态；依零词禁多纤维原则，上下文闭合之 `当/常/欲/敢/应/宜/勿/莫` 正常分纤解析，真正裸歧义吐出 `缺/MetaFork/OPEN_LOCUS`，或未绑定裸 `当` 在 `daoli-elab` 报 `E-ELAB-UNKNOWN-IDENT`） · `E_FW2_UNKNOWN_DECL`（未识别声明头或声明前语句，防未知声明头绕过 FW2） · `E_READ_IMPORT`（`U`/`公`/`界读` 卡携带 `lean_anchors` 或 `S1`/`S2`/`S3` 非法引入 `[U]` `读`，`forbidReadingU`） · `E_IDIOM_SPLIT`（强拆 `idiom_drift` 冻结习语如 `东▷西`） · `E_GUITU_MISSING`（外来精符号未注册 `归图` 卡；内置豁免 `Type`/`Nat`/`Prop`/`Sort`/`Bool`/`True`/`False`/`G0`–`G5`/`G域`/`S1`–`S3`/`U`/`L0`–`L2`/`PathA_Expansion`/`PathB_DomainStub`/`E_*` 与 `BUILTIN_WEN_ROMAN_TOKENS` 一一对应，另含 `Init_0ax`/`Mathlib`/`Empirical`/`S3_EmptyDyn`/`MinGen11`/`K_1`..`K_5`/`K_6a`..`K_6c`，且绑定变量匹配 `[a-z][A-Za-z0-9_]*`） · `E_GUITU_ANCHOR_MISSING`（`归图` 非空锚点非完整 `Namespace.Decl` 标识或未见于实仓 Lean 4 声明） · `E_FIBER_COLLISION`（违反 `CP1` `FiberContextDisjoint` 或纤维冲突） · `E_TIER_LEAK`（`Tier B` 向上泄漏依赖 `Tier C`） · `E_WALL3_UNDEC`（越出 Wall 3 可判定墙） · `E_WALL4_STRATA`（同层自指或逆层引用，`K_6c`） · `E_CERT_ROOT_MISMATCH`（`G-ATK-1..4` 证明包与独立 `daoli-goal` 目标不匹配）。
