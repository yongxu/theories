# 文 4.0 总计划 · 第五篇：红队对抗可行性审计与跨轨合龙裁定书

> **文档定位：** `Wen 4.0 Master Plan` Wave 2 红队对抗审查报告（独立审计员：`verifier-carbon`，日期：2026-12-10）。  
> **审查对象：**  
> - Track 1 [`01-operator-algebra-and-info-flow.md`](01-operator-algebra-and-info-flow.md)（形式算子代数与 13 维信息流底座）  
> - Track 2 [`02-wen4-classical-medium-and-narrative-history.md`](02-wen4-classical-medium-and-narrative-history.md)（无括号古典活介质与五篇全息标杆）  
> - Track 3 [`03-better-than-lean-proof-and-turing-architecture.md`](03-better-than-lean-proof-and-turing-architecture.md)（超越 Lean 证明机、零 TCB 膨胀编译与图灵完备全自举）  
> - Track 4 [`04-realtime-info-flow-capture-and-workbench.md`](04-realtime-info-flow-capture-and-workbench.md)（逐字信息流实时捕捉引擎与离线活体工作台）  
> **核验真源：** 已合入 `v1.0` `main @ fa8c2bd44c` 之真实源码（`wen/crates/daoli-kernel/src/{taint,dcert,env,term,lean_export}.rs`、`wen/crates/daoli-kernel-wasm/src/lib.rs`、`wen/crates/daoli-goal/src/{lib,types}.rs`、`wen/crates/daoli-seed/src/{canon,bigrat}.rs`、`wen/crates/daoli-seed-wasm/src/lib.rs`、`wen/referee-py/wen_witness_replay.py`、`formal/Dao/Core/ScaleUnit.lean`、`formal/Dao/Test/Axioms.lean`、`formal/scripts/check_architecture.py`）及康熙 214 部首审校真源 `RADICAL-OPERATOR-SYSTEM.zh.md`。  
> **认识论标注约定（遵 `AGENTS.md` 规则 1–4）：** `[实仓已测]` 真实代码与行号事实 · `[模内已证]` 既有 Lean 4 / 微核定理 · `[红队发现]` 抓出的冲突、漏洞或不可解析暗礁 · `[必修方案]` 可直接写入最终总计划的确定性修复规约 · `[永久硬界]` 不可逾越的数学/计算/认识论边界。

---

## 0. 红队总裁定（Executive Verdict）

四份 Wave 1 设计稿在核心方向上高度同频：它们准确抓住了 Ren 真正想要的**不是“套汉服的 Lean + 外挂脚本”**，而是**把每一个汉字立为作用在共享活信息态 $\mathcal{I}$ 上的形式数学函数 $\mathcal{T}_g : \mathcal{I} \to (\mathcal{I}', \Delta_g)$**，让**证明（`理`）、图灵完备计算（`用/运`）、写史（`验+退+闻+愿`）、叙事（`子+境+裂蕴+临+和`）与分层自述（`述 v < n`）**成为同一无括号算子信息流在四壁与停机屏障下的五种自然投影。

**但是，直接把 `01–04` 逐篇对照 `v1.0` 实仓源码与零故事词确定性解析标准做零情面压力测试后，暴露出 `8` 项 `[BLOCKER / HIGH]` 级硬冲突（含 `4` 项若不先行修正会在编码第一周直接撞毁冻结核或解析器的 `[BLOCKER]`）、`5` 项 `[MEDIUM]` 级性能/复杂度/架构门禁缺口与 `2` 项 `[LOW / NOTE]` 字源与标点细则。**

| 严重度 | 数量 | 核心问题摘要 | 合龙处置要求 |
| :---: | :---: | :--- | :--- |
| **`[BLOCKER]`** | **4** | ① 4-bit 幂集污点格 `{S2,S3,U,Eff}` 与冻结 `178,251 B` 微核 `TaintEffect`/`Env::add_decl` 线格式及拒绝律直接冲突；<br>② `02` 与 `03` 各自发明了一套互不兼容的无括号顶层句法与证法起止符；<br>③ `02` 五篇标杆存在无空格分词歧义、隐式省字段（`后储`）、未定界代词 `其`、静默算术化归及自由古文混入 `明理文 4.0`；<br>④ 去掉 `.{u,v}` 与 `{S:Type u}` 后，无单合一的 `daoli-wen4-goal` 与带推断的 `daoli-wen4-elab` 宇宙参数必失配，触发冻结核 `E-CERT-ROOT-MISMATCH`。 | **合成最终总计划时必须逐条采纳本报告给出的统一协议，严禁带病进入编码。** |
| **`[HIGH]`** | **4** | ⑤ `04` 的 `SESSION_ARENA` 撞上 `daoli-seed-wasm` 全局分配器 `daoli_reset()` 整堆清零机制（必致内存踩踏）+ `03` 误把冻结核 `128 MiB` 堆上限写成 `16 MiB`；<br>⑥ `01` 的 `CoverSite` 漏掉片内关系容许谓词 `admissible` 且在 Rank-0 `Dao.Core` 不可用 `Quot.sound`；<br>⑦ `wen_witness_replay.py` 实测已达 `195` 行（距 `<200` LOC 硬线仅余 4 行）且 `03`/`04` 见证字段名分叉、重复造 `holonomy_cycle`；<br>⑧ `01–04` 存在 4 处跨轨口径碰撞（13 维 vs 10 根、`略` 退役未同步、`03` L286 误留旧 `化/迭/称`、阶段名与 `CANON_VERSION` 漂移）。 | **在最终总计划中锁定唯一数据结构、唯一词典表与唯一 `< 190` LOC 重放器表驱动预算。** |
| **`[MEDIUM]`** | **5** | ⑨ 5,000 字文卷首/中段改 1 字将击穿 `04` `ClauseCache` 摘要短路，导致 $O(N)$ 重算突破 `SLA-1`（`4.5 ms`），且 `W4TR\x01` 1 字节摘要带仅留 2 bit 装不下 4-bit 污点幂集；<br>⑩ `F5` 连续 `并` 张量积 $d^m$ 指数爆炸与 `BigRat` `MAX_LIMBS = 64` 分母溢出风险；<br>⑪ `H_5` 独立性证明需补齐直觉主义可靠性伴随引理，且 `RationalStochasticSlice.lean` 注释须严防 `check_architecture.py` 领域禁用词误杀；<br>⑫ `applyDelta` 零丢失宣称与 `ValSummary` 摘要截断的诚实边界 + `7,415` LOC 自举编译器/微核所需位运算子句法与机械转译种子；<br>⑬ 既有 `v1.0` 测试套件与双工作台平滑过渡及 `refs/salvage/` 退役契约。 | **直接编入最终总计划的架构规格与 CI 强制验收门禁。** |
| **`[LOW / NOTE]`** | **2** | ⑭ `05` 新增 9 字（`映/述/闭/分/混/并/极/运/循`）须补入 `kangxi_214_operators.json`（`62 → 71` 字），补齐简体 `运`（`運 = 辶+軍` 非 `云`）分流闸，并严分部首级 `role_kind` 与单字级 `formation_kind`；<br>⑮ `02` 标点白名单漏列自身标杆高频使用的中文冒号 `：` 并混入破折号 `——`。 | **在词法规格与只读部首 JSON 构建阶段一并收口。** |

---

## 一、`[BLOCKER / HIGH]` 级致命阻断项与精确可执行修复方案

### `[BLOCKER-1]` 冻结核兼容性铁闸：4-bit 污点幂集 `{S2, S3, U, Eff}` 与冻结 `daoli_kernel_wasm.wasm`（`178,251 B`）线格式及 `Env::add_decl` 拒绝律的正面冲突

- **实仓代码核验 `[实仓已测]`：**
  1. **`Stratum` 单字节硬编码：** `wen/crates/daoli-kernel/src/taint.rs`（L21–59）与 `dcert.rs`（L348–355）将 `Stratum` 硬编码为单字节枚举 `{1 => S1, 2 => S2, 3 => S3, 4 => U}`，任何位掩码字节（如 `0` 或 `5..15`）解码即报 `E-CERT-INVALID-TAG`。
  2. **`U` 非并半格顶元，且 `Offer` / `Reading` 在 `Env::add_decl` 中被无条件拒收：** `01`（§1.1 L68–75）与 `04`（§1.2 L134）定义 `格` 为幂集并半格 $\mathcal{P}(\{\mathrm{S2},\mathrm{S3},\mathrm{U},\mathrm{Eff}\})$，以集合并 $\cup$ 为全定义并运算，并声称存在单调投影 `toStratum`。但在冻结核 `taint.rs`（L167–204）中，`Stratum::U` 与 `{S1, S2, S3}` **严格不可比**，`TaintEffect::join(U, S*)` 直接抛错 `KernelError::ReadImport`！更隐蔽的陷阱在于：虽然 `dcert.rs`（L266–283, L647–664）支持编解码 `DeclInput::Offer`（`tag 4`）与 `DeclInput::Reading`（`tag 5`），但 **`dcert.rs:754-756` 与 `daoli-kernel-wasm/src/lib.rs:366-368` 调用的 `Env::add_decl`（`env.rs:233-242, 317`）无条件拒绝任何 `Offer`（`E-FW2-OFFER-IN-LOGICAL-ENV`）、任何 `Reading`（`E-READ-IMPORT`）以及任何 `declared_eff.stratum == Stratum::U` 的声明进入 `.dcert` 或 `.goal.dcert`！**
  3. **`Eff` 绝不可编码为 `Totality::Partial` 或 `eff_vars`，且 `op 2`/`op 6` Lean 导出仅放行纯 `S1`：**
     - `dcert.rs`（L589）虽能解码 `Totality::Partial`，但 `env.rs:309-311` 立即抛 `KernelError::PartialInLogicalEnv`；
     - `TaintEffect.eff_vars`（`taint.rs:144-150`）是受 `eff_param_count` 作用域约束的多态效应变量下标，并非图灵部分性标志位；
     - `lean_export.rs:126-133` 强制执行 `!decl.declared_eff.is_clean_s1() || decl.eff_params > 0 => Err(TaintDrop / OfferLeanAnchor)`——即便是 `op 1`/`op 5` 允许验签的 `S2`（`验`）或带 `offers` 的 `S3`（`愿`）声明，一旦送入三极裁判的极 C（`op 2`/`op 6` Lean 导出）也会立即被冻结核拒收（已由 `daoli-kernel-wasm/src/lib.rs:608-615` 单测锁死）。
- **`[必修方案]`（零字节改动冻结核的精确两层分流与 `projectToKernelTaint` 协议）：**
  1. **明确划清两套格的职责边界：** 4-bit 幂集半格 $\tau \in \mathcal{P}(\{\mathrm{S2},\mathrm{S3},\mathrm{U},\mathrm{Eff}\})$ 是 **`L2` 活体信息态 $\mathcal{I}$（`daoli-seed` / 工作台 / 轨道 C 史叙账本）** 的全息追踪格；冻结核 `TaintEffect` 是 **轨道 A 逻辑证书 `"DCERT\x01"`** 的封存格。两者之间不是全映射，而是带硬门禁的**偏态射 `sealToKernelTaint(τ, offers)`**：
     - **第一道上游硬闸（`Eff` 拦截层）：** 必须在 **`daoli-wen4-goal`（词法扫描遇 `立运曰` 直接进入 `SkipExecDecl`）** 与 **`daoli-wen4-elab`（类型检查器遇未升格 `运` 符号跨入逻辑项立即抛 `E-TOTALITY-LEAK`）** 彻底拦截 `{Eff}`。**严禁**向 `.dcert`/`.goal.dcert` 写入 `Totality::Partial` 或借 `eff_vars` 伪装 `Eff`。唯有经 `rankedExecPromotesToTotal`（良基秩证明）或 `boundedFuelExecTotalInS1`（固定燃料 $k$ 展开）消去 `Eff` 位后的全函数 **`用`**，方可作为 `Totality::Total` 编译入 `"DCERT\x01"`。
     - **第二道上游硬闸（`闻 [U]` 与无体 `愿 [S3]` 剥离层）：** 同篇混写的 `闻`（流言/未核史源）与独立“太史公曰” `愿` 立言，由统一前端分流至 **轨道 C `MetadataSidecar` 与历史事件账本**，**绝不编码为 `CertBundle.decls` 内的 `DeclInput::Reading`（`tag 5`）或 `DeclInput::Offer`（`tag 4`）**。
     - **精确内核投影表（写死进总计划编译规范）：**

| 活信息态污点集 $\tau$ | 允许进入 `"DCERT\x01"`？ | 冻结核 `TaintEffect` 编码 | 可过 `op 1/5` 双微核验签？ | 可过 `op 2/6` 导出 `0`-ax Lean？ | 归属轨道 |
| :--- | :---: | :--- | :---: | :---: | :--- |
| **$\emptyset$（纯 `理 [S1]`）** | **是** | `Stratum::S1, offers: ∅, eff_vars: ∅` | **是** | **是（完整三极合议）** | 轨道 A（纯定理） |
| **`{S2}`（含 `验` 前提）** | **是** | `Stratum::S2, offers: ∅, eff_vars: ∅` | **是** | **否**（`lean_export.rs:131` 硬挡） | 轨道 A-Emp（受限经验推演） |
| **`{S3}` 或 `{S2, S3}`** | **仅带证条件命题** | `Stratum::S3, offers: non_empty` | **是** | **否**（`OfferLeanAnchor` 硬挡） | 轨道 A-Norm / 轨道 C（无体立言不入包） |
| **含 `U`（`闻`）** | **否（硬拦）** | 禁止入核（违者 `E-READ-IMPORT`） | 否 | 否 | 轨道 C（史/叙隔离舱） |
| **含 `Eff`（未证停机 `运`）** | **否（硬拦）** | 禁止入核（上游拦 `E-TOTALITY-LEAK`） | 否 | 否 | 轨道 B（图灵 `wasm32` 执行轨） |

---

### `[BLOCKER-2]` 跨轨句法脑裂：`02` 与 `03` 定义了两套互不兼容的「文 4.0」顶层语法与五大证法习语

- **红队对比发现 `[红队发现]`：**
  把 `02` 第三节的五篇标杆文直接喂给 `03` §2.3–2.4 设计的 `daoli-wen4-goal` 与 `daoli-wen4-elab`，会 **100% 解析失败（提取出 `0` 条 `律` 目标且无法剥离证明体）**：
  1. **顶层声明关键字不一致：**
     - `02`（L78, L111–121, L169）：使用 `立域曰器…`、`立映曰进…`、`立动曰步进…`、`设长轨为…`、`欲证…`、`故…，定。`、`立运曰更相减损…`（全文无 `律 <名>` 头，亦无 `证 … 毕。` 闭合块，且篇一 L116 在 `欲证` 之后先插了一段未封闭的 `先立单步减储引理：…`！）；
     - `03`（L238–239, L346–352）：状态机硬匹配顶层起手字 `域 / 型 / 定 / 律 / 归图 / 退 / 运`，并依赖 **`证 … 毕。`** 触发 `SkipProofBody` 丢弃证明体（防 `G-ATK-7`）。
  2. **五大古典证明习语字面不一致：**
     - 归纳：`02` 写 `循数而归：初立于零…次设于某步已立，进至其继…` vs `03` 写 `循数甲而归：零时，…；继时，承前设…`；
     - 分案：`02` 写 `分此态为二枝：或…；或…；两枝合归` vs `03` 写 `分乙而论之：若左，则…；若右，则…`；
     - Wall-4 自述：`02` 写 `处上格理二，述下格理一之文曰「…」` vs `03` 写 `升格而述：于高阶观低核…`。
- **`[必修方案]`（在总计划中冻结唯一无括号文法 `wen4_grammar_v1`）：**
  取 `02` 的古典文气（`曰` 定名法）与 `03` 的严格可剥离块界（`立律曰…证：…毕。`），合并为**唯一无歧义句法契约**：
  - **顶层声明统一起止式：**
    - 载域/记录：`立域曰<名>，具<槽一>、<槽二>…，皆属<域>。`
    - 归纳代数型：`立型曰<名>：或曰<造子一>…；或曰<造子二>…。`
    - 定义/态射：`立映曰<名>，自<源>至<靶>，谓…。` / `立定曰<名>，…，谓…。`
    - 定理与可剥离证明块：**`立律曰<名>：<目标命题>。证：<证明步骤>毕。`**（篇内局部引理必须要么前置为独立 `立律曰单步减储：…证：…毕。`，要么在 `证：` 内部以显式闭合子块 `先证<子命题>：…小毕；` 书写，确保 `daoli-wen4-goal` 的 `SkipProofBody` 是简单 1-计数器确定性自动机！）
    - 宿主桥接：`归图曰<名>，隶理，寄宿主，验于<桩名>。`
    - 图灵执行块：`立运曰<名>，入<参>…：…乃止。`（`daoli-wen4-goal` 见 `立运曰` 直跳至配对 `乃止。`）
  - **五大证明习语统一规范词：** `循<名>而归：于<造子>，…；合归。` · `分<名>为枝：或属<左>，…；或属<右>，…；合归。` · `反设<名>：…遂悖。` · `由<因>，得<果>`（含 `易<甲>为<乙>`） · `处上格理<n>，述下格理<v>曰「…」`。

---

### `[BLOCKER-3]` 零故事词确定性解析红队攻击：`02` 五篇标杆中的 4 处真实解析暗礁与硬修法

对 `02` 第三节五篇标杆逐字模拟无词典、零故事词、零单合一的 `#![no_std]` 解析器（`daoli-wen4-goal` + `daoli-seed`），抓出 4 处人脑能顺读但机器必然歧义或挂起 `缺` 的暗礁：

1. **暗礁 3A —— 无空格黏连分词与隐式省字段（篇一 L111–113 `使后储益耗不逾前储益补`）：**
   - L111 声明了载体 `器` 与字段 `储、耗、补`，L112 声明了参数 `自前器至后器`，紧接着写出 **`后储`** 与 **`前储`**（人脑自动脑补为 `后器之储`、`前器之储`），且裸写 **`耗`** 与 **`补`**（未指明属 `前器之耗` 还是 `后器之耗`）！在无空格古文中，若不禁止隐式缩略词，词法器面对 `后储益耗` 根本无法在不靠领域词表的情况下判定切分点是 `后储 | 益 | 耗` 还是 `后 | 储益 | 耗`。
   - **硬修法（`曰` 定名 + 强制 `之` 领属律）：** 规定一切用户标识符**必须且只能**在首次绑定处由 `曰<名>`（或 `具<名一>、<名二>` / `入<名>`）显式引入符号表，终止于句读或固定功能虚字（`自/至/以/于/为/由/得/之/而/皆/具/不逾/逾/同/异/益/损/乘`）；一切记录字段投射**必须显式写 `前器之储`、`前器之耗`、`前器之补`**，严禁未声明缩略 `后储`！如此无需任何现代分词词典，纯靠已注册符号前缀表即可实现 **100% 确定性零歧义切词（遇最长前缀冲突静态报 `E-WEN4-LEX-COLLISION`）**。
2. **暗礁 3B —— 算术优先级缺失、代词 `其/本身` 多先行词歧义与静默“化归”（篇一 L113, L117–120）：**
   - `02` §2.2 未定算术与逻辑优先级，而 `03` L244 的优先级链漏了 `益/损/乘` 与后缀 `之继`；
   - L119 连续出现三次 `其`（`进至其继`、`得其继步之储之继不逾某步之储`、`其继步益其继步之储`），同时作用域内有 `长轨`、`前器`、`某步` 三个名词，L120 还出现未绑定反身词 `本身`；
   - L119 写 `两边同益某步，化归得其继步益其继步之储不逾初储`：从 $(\text{储}_{k+1} + 1) \le \text{储}_k$ 两边加 $k$ 只得到 $(\text{储}_{k+1} + 1) + k \le \text{储}_k + k$，要得到 $(k + 1) + \text{储}_{k+1} \le \text{储}_0$，中间省掉了加法交换结合律与同归纳假设 $k + \text{储}_k \le \text{储}_0$ 的传递律！冻结核 `daoli-kernel` **没有内置 `omega` / `ring`**，若不显式生成相等与不等式引理项，内核必报 `TypeMismatch`！
   - **硬修法：**
     1. **完整 9 级算子结合优先级（由紧到松）：** `之`（左结合字段/方法投射） `>` 单目 `继` `>` 介词格槽 `以/于/自/至` `>` `乘` `>` `益/损` `>` 关系词 `同/异/逾/不逾/属` `>` `非` `>` `合/且` `>` `或` `>` `若…则…` `>` 量词 `凡…， / 有…，`。
     2. **代词铁律：** 废除自由 `本身`；限制 `其` 仅允许指向当前句内**唯一最近量词（`凡/设`）绑定元**，若活跃局部绑定元 $\ge 2$ 且类型同域，静态直接吐 `缺 [E-WEN4-PRONOUN-AMBIG]` 强制写明本名（如 `某步之继`）。
     3. **`算得 / 化归` 的 LCF 证迹重建：** 在 `daoli-wen4-elab` 中规定 `算得` 调用 `F3` 线性算术规范化器，将 `Nat` 交换律/结合律/`le_trans` 逐步展开为基础归纳证明项写入 `"DCERT\x01"`（零信任扩展）。
3. **暗礁 3C —— 篇四《长平绝粮纪》与篇五《寒驿共炉》将“自由文学古文”直接标为 `【明理文 4.0 正文】`：**
   - 篇四 L204 `设奇兵二万五千绝赵后路——此系对赵军补给通道之外科实施，令赵军日补骤归于零，而四十万众日耗逾千` 与篇五 L229–234 `雪夜孤驿，风雪断途…燃及潮炭则毒烟塞室`，包含大量未定义自然语汇。在严守 **Gate 1（零故事词）** 下，确定性前端绝不可能从“毒烟塞室”推出耗散穿底，否则就是偷塞故事词正则！
   - **硬修法（「经传双织 / 史辞明界」机制，兼得古典文采与 100% 机器可验）：**
     直承《春秋》（经：严格形式算子句）与《左传》（传：文学铺陈辞）传统，在 `wen4_grammar_v1` 中设立显式 **`辞曰「……」`**（文学/史传描摹帧，`ΔI` 记为纯叙事肌理 `≡` 或按需挂 `闻[U]`，不假装从中提取算术前提），而将一切参与因果推演的状态变迁写为紧随其后的无括号受控算子句（如 `辞曰「秦暗以白起设奇兵绝赵后路」；施于赵军之日补为归零，验赵军之日耗逾千。历四十六步，由器无补必竭律，得赵军之粮储必竭。`）。这样既 **100% 保住五篇标杆的文学感染力**，又保证 **0 故事词、100% 确定性过核**！

---

### `[BLOCKER-4]` 无括号去 `.{u,v}` 后的宇宙多态与隐式参数失配陷阱（`daoli-wen4-goal` vs `daoli-wen4-elab`）

- **实仓代码核验 `[实仓已测]`：**
  检视 `dcert.rs:762-774`（`verify_dcert_against_goal_bundle`）：冻结核强校验 `.goal.dcert` 与 `.dcert` 的 `root_decl.level_params == levels`、`root_decl.level_constraints == constraints` 且 `is_def_eq(root_decl.ty, ty)`。
  在旧版 `Wen 3.0` 中，源码头显式写着 `.{u,v} {S:Type u}`，故无类型推断的 `daoli-goal` 能轻易产出与 `daoli-elab` 完全一致的 `level_params = 2` 与 `Term::Sort(Level::Param(0))`。而 `03` 一方面宣称彻底删去 `.{u,v}` 与 `{S:Type u}`，由 `daoli-wen4-elab` 自动完成宇宙多态泛化（`03` L74），另一方面又要求 `daoli-wen4-goal` 零 `elab` 依赖、零启发式单合一（`03` L229, L245）。若 `elab` 通过证明体单合一推导出宇宙约束（尤其 `wen-meta/` 293 条跨 `Sort u` 与 `Sort (u+1)` 的 Wall-4 定理！），而只看声明头的 `goal` 编出不同的 `Level` 表达式，**三极核会 100% 拒绝签收（`E-CERT-ROOT-MISMATCH`）！**
- **`[必修方案]`（在 `spec/` 中锁死纯句法确定性宇宙分配律）：**
  宇宙参数决不允许靠证明体反向单合一猜！在 `wen4_grammar_v1` 声明头中规定 **100% 纯句法决定律**（`daoli-wen4-goal` 与 `daoli-wen4-elab` 共享同一 30 行无状态规则）：
  1. 凡写 `立通域曰甲`（多态域），按声明头中首次出现的先后顺序确定性分配 `Level::Param(0), Level::Param(1), ...`；凡写 `立定域曰甲` 或具体归纳型（如 `自然数`、`布尔`），固定居 `Sort(1)`（`Type 0`），不增 `level_params`；
  2. 凡写 `处上格理二，述下格理一…`（Wall-4 升格），下格对象域固定绑 `Level::Param(u)`，上格元域确定性绑 `Level::Succ(Level::Param(u))`；任何额外层级序关系必须在声明头以无括号句式 `且甲阶不逾乙阶` 明示写入 `level_constraints`。如此 `goal` 与 `elab` 产出的目标签名比特级 100% 恒等！

---

### `[HIGH-1]` `04` 会话内存池与 `daoli-seed-wasm` 全局分配器 `daoli_reset()` 的内存踩踏冲突 + `03` 冻结核堆上限基线勘误

- **实仓代码核验 `[实仓已测]`：**
  1. 检视 `wen/crates/daoli-seed-wasm/src/lib.rs`（L25–40, L60–64, L135–141）：`RequestArena` 被注册为整个 WASM 模块唯一的 **`#[global_allocator]`**！宿主（`runtime/daoli_host.mjs` 与 `wen/bridge/seed_bridge.py`）在每次 `daoli_invoke` 读取返回值后都会调用 `daoli_reset()`，直接执行 `*self.cursor.get() = *self.base.get(); *self.free.get() = [0; CLASSES];`。若 `04`（§2.1 L164, §4.1 L283）用常规 `alloc::vec::Vec` / `BTreeMap` 保存跨调用的 `PersistentStatePool` 与 `ClauseCache`，第一次 `daoli_reset()` 后下一次 `daoli_alloc` 就会把请求字节直接写进 `PersistentStatePool` 的活节点内存上，造成灾难性静默内存破坏！
  2. **实仓数据勘误：** `03`（L24, L210, L249, L413）四次将冻结 `daoli_kernel_wasm.wasm` 的内存预算上限写为 `16 MiB`。实查 `wen/crates/daoli-kernel-wasm/src/lib.rs:41-54`，冻结核的 `MAX_HEAP_BYTES` 实为 **`128 MiB`**（`DEFAULT_MAX_ALLOC_BYTES = 32 MiB`，`CEILING_MAX_ALLOC_BYTES = 1 GiB` 累计计量上限）；`16 MiB` 实为 `daoli-seed-wasm` 的 `MAX_HEAP_BYTES` 及 `WEN7` 单模块门禁水位。
- **`[必修方案]`：**
  1. **物理双区隔离分配（零 `unsafe` 泄漏入 `daoli-seed`）：** 保持 `daoli-seed-wasm` 的 `#[global_allocator] RequestArena`（缩至 `4 MiB`）专供单次请求输入/输出与临时 `Vec` 使用，继续由 `daoli_reset()` 每轮清零（使 `Ops 0..9` 与 `daoli_host.mjs` 100% 零改动兼容）；将 `SessionWorkspace` 放入**独立于全局分配器的静态定长页池**（或由 `SplitAllocator` 在 `base + 12 MiB` 处切开：低 `12 MiB` 为仅受 `Op 15 compact/drop` 管理的 `SessionSlab`，高 `4 MiB` 为 `daoli_reset()` 清零的 `ScratchArena`，总线性内存严格 $\le 16\text{ MiB}$），且 `PersistentStatePool` 内部全部采用定长槽数组 + `NodeId(u32)` 索引（**零堆指针跨区引用**）。
  2. 在总计划基线表中修正冻结核实测堆参数为 `MAX_HEAP_BYTES = 128 MiB / DEFAULT_ALLOC = 32 MiB`，同时保留单模块 `k1_alloc < 16 MiB` 作为主动性能自律门禁。

---

### `[HIGH-2]` 数学收编缺口：`01` 的 `CoverSite` 无法无损吸收 `ScaleUnit.HorizonAtlas`，且 Rank-0 `Dao.Core` 严禁触发 `Quot.sound`

- **实仓代码核验 `[实仓已测]`：**
  检视 `formal/Dao/Core/ScaleUnit.lean`（L753–869）与 `formal/Dao/Test/Axioms.lean`（L23–28）：
  1. `HorizonAtlas Patch Claim Val` 不仅有覆盖关系 `covers : Patch → Claim → Prop`，更核心的是带有**片内关系容许谓词 `admissible : Patch → (Claim → Val) → Prop`**！在 `ScaleUnit.lean:820-826` 的 `TransportStep` 与莫比乌斯三环反例中，扭结约束恰恰写在**同一贴片内部两点之间**（`g dst = step (g src)`），而贴片交叠处采用平直相等 `PairwiseOverlapAgree`（`(σ k₁).sec c = (σ k₂).sec c`）。`01` §2.2（L201–208）把 `CoverSite` 局部截面设成无约束函数 $\sigma_k : \mathrm{Local}\;k \to V$、仅把扭结放在片间 `trans` 上，这会导致 `01` L371 规划的 `horizonAtlasToCoverSite` **丢掉 `admissible` 片内局部律，无法真正向下收编 `HorizonAtlas`**！
  2. `HorizonAtlas.globalIffPairwiseAgree`（`ScaleUnit.lean:812-817`）之所以能做到 **`0` 公理 `[]`**（不用 `Classical.choice` 也不用 `Quot.sound`），是因为它显式接收了构造性选片函数 `home : Claim → Patch` 与 `hCov : ∀ c, A.covers (home c) c`。若在 `Dao/Core/CoproductAndCovering.lean` 中用 `Quot` 构造一般范畴余极限商集，会立刻引入 `Quot.sound`，导致 `Dao.Test.Axioms`（要求 `Dao.Core.*` 除 `*.injEq` 外严格 `axioms == #[]`）直接红灯！
- **`[必修方案]`：**
  在 `formal/Dao/Core/CoproductAndCovering.lean`（Rank 0，`0`-ax `[]`）中：
  1. 为 `CoverSite` 补齐片内局部容许谓词 `localValid : (k : Patch) → (Local k → Val) → Prop`（既支持片内关系约束 `HorizonAtlas.admissible`，又支持片间余圈迁移 `trans : Overlap k₁ k₂ → Val → Val`，实现双向真概括！）；
  2. 以基底投射 `baseProj : (k : Patch) → Local k → Base` 配**显式构造性选片见证 `chartOf : (b : Base) → Sigma (fun k => { x : Local k // baseProj k x = b })`** 陈述 `globalGlueIffCompatCocone`（100% `0` 公理 `[]`，直接将 `(home, hCov)` 收为特例）；若需含 `Quot` 的抽象余极限商构造，置于 Rank 1 `Dao.Analysis` 层。

---

### `[HIGH-3]` `wen_witness_replay.py` `< 200` LOC 硬红线极限审计（当前已 `195` 行！）与 `03`/`04` 见证协议统一

- **实仓代码核验 `[实仓已测]`：**
  直接读取 `wen/referee-py/wen_witness_replay.py`（全文件共 **`195` 行**，距 `test_gate7_holdout.mjs` 强制执行的 `< 200` LOC 天花板仅剩 **4 行空间**！）：
  1. **已有功能勿重复造轮子：** 实仓 L147–165 **已经实现了 `_verify_holonomy_cycle`**（支持任意长闭环校验、$S_n$ 置换复合 `cur != list(range(n))` 以及模 $m$ 群和乐缺陷 `total != 0`）！`03` L301 提议新增 `cycle_holonomy` 属于未查实仓的重复建设。
  2. **`03` 与 `04` 见证命名冲突：** `03`（L299–302）命名新原语为 `sum_tag / sum_val / cycle_holonomy / simplex`，而 `04`（L284, L328）命名为 `coprod_branch / stoch_coupling_gap`。
- **`[必修方案]`（精确到行的 `≤ 188` LOC 减法重构预算）：**
  统一 `daoli-seed` `05` 与 `wen_witness_replay.py` 的反例见证 JSON 契约，不增冗类：
  1. **余积 `分` 反例：** 直接复用现有 `finite_countermodel`（`_eval` L74–76 仅需 **+3 行** 支持 `{"op": "inl"|"inr", "arg": ...}` 与 `{"op": "case_sum", ...}`），无需另起顶层 `_verify_*` 函数；
  2. **覆盖 `覆` 反例：** 直接复用现有 `holonomy_cycle`（L155–161 仅需 **+3 行** 放宽为：当 `mode == "general_map"` 时校验任意有限映射复合无不动点 `all(cur[x] != x for x in range(n))`，对应 `Openness.Moves Eq loop.holonomy`，同时兼容原双射检验）；
  3. **随机 `混·并` 反例：** 新增唯一顶层见证类型 **`stoch_simplex`**（**+15 行**，纯 `fractions.Fraction` 校验：① 单纯形合法性 $p_i \ge 0 \wedge \sum p_i = 1$；② 独立张量缺陷 `indep_defect`: $\exists (i,j),\; \mu_{ij} \neq \mu_X(i)\mu_Y(j)$；③ 总变差/核步进违例 $\frac{1}{2}\sum |\mu_i - \nu_i| > \varepsilon$）；
  4. **减法腾挪（-28 行）：** 合并 `_parse_rat` 分支（L27–46 压至 12 行）、合并 `yun_split_pair` 属性提取（L116–124 压至 5 行）、表驱动合并 `verify_witness` 分派（L178–188 压至 7 行）——重构后全文件约 **`185–188` LOC（稳居 `< 195 < 200` LOC 硬门禁内）**，且 `18 + 12` 条既有 `04c` 见证 100% 零回归！

---

### `[HIGH-4]` `01–04` 四处跨轨概念、词典与里程碑冲突统一表

| 冲突点 | 各轨现存分歧 `[红队发现]` | 最终总计划唯一锁定口径 `[必修方案]` |
| :--- | :--- | :--- |
| **1. `05` 基础原子表** | `01`/`02` 已将 `化→映`、`迭→极`（留 `迭` 作轴名）、`称→述`、`略→闭蕴` 替换；但 **`03` §2.5 L286 误写成“在保留 `04c` 全部 14 枚 `S0_ATOMS` 基础上纳入 `极/映/述/…`”**，导致新旧同义字并存违背规则 4！且总字数出现 `28`（`01`）vs `58`（`02`）两种口径。 | **严格替换，绝不并存：** `05` 纯 `L0` 原子共 **`16` 枚** = `域 · 映 · 境 · 合 · 分 · 覆 · 同 · 非 · 凡 · 有 · 动 · 施 · 极 · 量 · 述 · 愿`（外加标尺助字 `零·益·不逾·一`、`L0⁺` 随机双元 `混·并`、四壁 `理·验·愿·闻`、执行/沙箱/史账 `用·运·循·临·退`；派生词统一收于 `CANON_TABLE` L1–L5，旧 `化/称/略` 仅留只读历史兼容别名，退出主表）。 |
| **2. 裁决枚举与 `略` 退役** | `01` 用 `定/缺/谬`（撤 `略`）；`02` 用 `定/闭/缺/空/悖`（撤 `略`）；**`03` L80/L106 仍保留 `略`**；`04` 用 `定/缺/⊥` + `退`。 | 统一五态认识论裁决为：**`定`（已证）· `闭`（`闭蕴`，粗粒化保真闭合，正式取代 `略`）· `缺`（前提不足/越可判定界）· `悖`（`⊥`，附可重放反例见证，取代 `谬`）· `退`（已卸入历史退账）**。 |
| **3. 活信息态维数（13 vs 10）** | `01` 定义 $\mathcal{I}$ 为 13 元组（**漏列独立图灵存储维 $\mathcal{E}_{\text{运}}$**）；`04` 将其打包为 10 个 `NodeId` 根 `StateRoots`（含 `turing_exec_root`）。 | 在数学层将 `01` 补齐为 **14 逻辑分量**（增补 $\mathcal{E}_{\text{运}}$ 图灵寄存器/环境存储），并明示到 `04` **10 物理持久化根 `StateRoots (48 B)`** 的固定满射归组表：`1:(域·群+映·动·施)`, `2:(境+蕴)`, `3:(分)`, `4:(覆)`, `5:(混·并)`, `6:(量)`, `7:(临+退)`, `8:(格+述)`, `9:(证)`, `10:(运)`。 |
| **4. `CANON_VERSION` 与阶段编号** | 版本串出现 `"05-wen4-first-principles"`（`01`）、`"05-wen4-operator-algebra"`（`03`）、`"05"`（`04`）；阶段名出现 `Phase-1`（`01`）、`Phase A–F`（`03`）、`Phase A–C`（`04`）。 | 版本串唯一锁为 **`"05-wen4-first-principles"`**；总计划统一采用单一主脊里程碑 **`M0 → M6`**（`M0` 语法与 `05` SSOT → `M1` Lean 形式补骨 → `M2` `daoli-seed` `F0–F5` + 持久差分引擎 → `M3` `daoli-wen4-goal/elab` → `M4` 逻辑层 `wen4-li/meta` 与五标杆全通 → `M5` 编译器 `stage2==stage3` 与 `wen4-kernel` 自举 → `M6` 四视图工作台合龙与 `Wen 3.0` 归档退役）。 |

---

## 二、`[MEDIUM]` 级工程/复杂度约束与 CI 必设门禁

### `[MEDIUM-1]` 长文首段改 1 字的 $O(N)$ 级联重算风险（冲击 `SLA-1` `4.5 ms`）与 `W4TR\x01` 位宽不足

- **问题剖析 `[红队发现]`：**
  1. `04` §2.1（L168–170）依赖 `C_{m-1}.end_roots.state_digest64` 不变来短路后续句段。但在 5,000 字长卷**首段或中段**改 1 字（非包裹在 `暂临…退临` 回滚块内）时，`end_roots` 必然改变，导致后续数千字全部失配重算！现行 `Op 8` 跑 ~80 字已需 `3.01 ms`，同步重跑 5,000 字的 `F1–F5` 求解必达 `30–120 ms`，击穿 `SLA-1`（`p99 ≤ 4.5 ms`）。
  2. `04` §4.2（L302）设计的 `W4TR\x01` 单字节 `u8` 摘要带仅给四壁分配了 **`2 bit`**（`S1/S2/S3/U` 4 态），无法无损编码 `01`/`04` 自己刚升级的 **4-bit 污点幂集 `{S2, S3, U, Eff}`（16 态）**！
- **`[必修方案]`：**
  1. **符号读写足迹跳步 + 前后台双速求值：** 为每个缓存句段 `ClauseCache` 记录 `(read_sym_bloom64, write_sym_set)`；当上游编辑仅改动符号集 $\Delta S$ 时，任何 `read_syms ∩ ΔS == ∅` 的下游句段仅做 `O(1)` 根句柄嫁接而免重新解析求解；且 `Op 10` 同步热路径仅跑 `F0`（词法/槽位/四壁污点/结构根更新，保证 5,000 字 `< 3 ms`），重型 `F1–F5` 模型搜索与 `运` 燃料片由 `wen4_worker.mjs` 异步流式回填。
  2. **`W4TR\x01` 扩为 `u16`（2 Bytes/字，万字仅 `20 KB`）：** `bits 0..2` = 7 极 `InfoPolarity`，`bits 3..6` = 完整 4-bit `{S2, S3, U, Eff}` 掩码，`bit 7` = `述` 升格标记，`bits 8..15` = `changed / has_witness / has_turing_loop / is_retired / quote_level`。

### `[MEDIUM-2]` `F5` 有理随机切片的张量积指数爆炸与 `BigRat` `64`-Limb 精度边界

- **实仓核验与发现 `[实仓已测]` + `[红队发现]`：**
  `wen/crates/daoli-seed/src/bigrat.rs`（L11–12）硬设 `BASE = 10^9, MAX_LIMBS = 64`（上限 576 位十进制数，超界返 `Err("ARITH_OVERFLOW")`）。若用户连续对 20 个二元变量施 `并`（$\bigotimes_{i=1}^{20} \mu_i$），稠密展开将产生 $2^{20} \approx 10^6$ 项 `BigRat`，瞬间撑爆 `16 MiB` WASM 堆；若在多步 Markov 链 `混` 中连乘素分母矩阵逾百步，通分分母亦会触发 `ARITH_OVERFLOW`。
- **`[必修方案]`：**
  1. **惰性张量积表示：** `StochCouple` 对独立 `并` 保持**因式分解存储** $(\mu_1, \dots, \mu_k)$（空间 $O(\sum |X_i|)$，天然 `rank1_defect = 0`），仅在遭遇相关耦合 `合` 或非可分联合核时按需物化，并硬设 `MAX_JOINT_SUPPORT = 1_024`（超界诚实吐 `缺 [F5_SUPPORT_BOUND_EXCEEDED]`）。
  2. **多步解析界替代暴力乘幂：** 显式矩阵连乘步数封顶 `MAX_F5_HORIZON = 64`（大步数 $T$ 自动切换为已证单步 $\varepsilon$-商线性上界 $T \cdot \varepsilon$），且任何 `BigRat` `ARITH_OVERFLOW` 统一安全降级为 `缺 [F5_BIGRAT_PRECISION_CAP]`，绝不崩溃或误判 `悖`。

### `[MEDIUM-3]` `H_5` 零公理独立性证明完备化与 Lean 4.30 / `check_architecture.py` 隐藏红线

- **数学与实仓门禁核验 `[实仓已测]`：**
  1. 我们已穷举复核 `01` §2.1 的 5 元上集格 $H_5 = \{0, a, b, m, 1\}$：$S = \{0, a, b, 1\}$ 在 `{⊥, ⊤, ∧, →, ¬}` 下 $4 \times 4 = 16$ 对运算 100% 封闭，而 $a \vee b = m \notin S$，数学完全严密！但为防止质疑“$H_5$ 只是人为凑出的真值表”，应在 `CoproductAndCovering.lean` 中多加 15 行零公理引理 **`heytingFiveAdjunction`（$\forall z, x, y \in H_5,\; z \wedge x \le y \iff z \le (x \to y)$）+ `intuitionisticDeductionSound`**，证死一切无 `∨` 直觉主义可证式在 $H_5$ 上恒取 `1`。
  2. **两条极易踩中的实仓 CI 红线：**
     - **Lean 4.30 `_sparseCasesOn` 漏 `propext`：** 对 5 构造子 `HeytingFive` 做含通配符 `_` 的匹配会自动生成依赖 `Classical.em`/`propext` 的辅助常元，直接令 `Dao.Test.Axioms`（`Axioms.lean:27-28`）失败！必须文件头声明 `set_option backward.match.sparseCases false` 且显式穷举分支，不用 `decide` 偷带 `propext`。
     - **`Dao.Analysis` 注释禁用词扫描：** 实查 `formal/scripts/check_architecture.py:45-71, 637-651`，该脚本对 `Dao/Analysis/*.lean` 扫描的是 **`raw_lines`（含 `--` 行注释与 `/-! ... -/` 文档串！）**！一旦 `RationalStochasticSlice.lean` 的英文注释出现 `safety`、`agent`、`alignment`、`trust`、`cliff`、`cognitive`、`neural`、`attention` 等 25 个词中的任何一个，门禁 G1 立即挂掉！此红线必须写进 `M1` 施工规范。

### `[MEDIUM-4]` `applyDelta` 重构边界诚实化与 `7,415` LOC 自举核/编译器系统子句法

- **问题与方案 `[必修方案]`：**
  1. **区分内核态 $O(1)$ 根寻址与序列化 `ValSummary`：** `04` `TuringExec` 中的 `ValSummary` 若对长字节数组做摘要截断，则仅凭导出 JSON `DeltaFrame` 不能反推全内存字节；应在总计划中诚实写明：**WASM 内任意步零丢失还原靠 `PersistentStatePool` 的 `StateRoots`（100% 比特精确），`applyDelta` 等式成立域为有限离散 `L2` 语义态（在未截断大字节块的精确差分模式下）**。
  2. **补齐底层位运算与机械转译种子：** `wen-compiler`（`2,482` LOC）与 `wen-kernel`（`4,933` LOC，含 `sha256.wen` 32 位旋转异或及 `dcert.wen` 字节流编解码）共 **`7,415` LOC**。`wen4_grammar_v1` 必须明确纳入系统级无括号原语（`定整 / 字列 / 序阵`、`位与 / 位或 / 异或 / 左移 / 逻辑右移`、`令<名>为<流>。` 顺序绑定），并在 `M5`（原 `Phase D`）先写一个 **150 行 Rust `wen3_to_wen4_transpiler` 机械生成无括号初稿 + 人工雅化校订**，避免手工重写 7,400 行底层代码引入微妙 off-by-one 漏洞。

### `[MEDIUM-5]` 存量 `v1.0` 工作台与测试套件零破坏双轨过渡契约

- **`[必修方案]`：** 在 `M0–M5` 推进期间，严禁破坏现有 `wen/web/living_workbench.mjs`、`wen/web/seed_workbench.mjs`、`wen/referee-py/test_referee_py.py` 与 `wen/tests/test_gate7_holdout.mjs`；唯有当 `M6` 全量三极差分、`stage2 == stage3` 与 `Golden-5` 套件 100% 绿灯后，方可先打 `refs/salvage/wen3-pre-retirement-YYYYMMDD` 备份引用（遵 `AGENTS.md` 规则 5，严禁 `git prune`），再将旧 `Wen 3.0` 语法模块归档入 `history/`。

---

## 三、`[LOW / NOTE]` 语文学透视镜与句读细则

1. **`[LOW-1]` `kangxi_214_operators.json` 从 `62` 字扩至 `71` 字 + 简体「运」字源防误读闸：**
   - `01`、`02`、`04` 均 100% 守住了 `RADICAL-OPERATOR-SYSTEM.zh.md` §5.2“只读悬停镜、零字节入核、`非/凡/而/不` 标 `[假借约定]`、14 组隶变前置分流”红线。
   - 需补两处细节：① `05` 启用了 9 枚不在 `04c` 62 字表中的核心单字（**`映 · 述 · 闭 · 分 · 混 · 并 · 极 · 运 · 循`**），须在 JSON 中补齐至 **71 字正典剖析表**，并注意区分部首级 `role_kind`（如 `#123 羊`、`#146 襾` 为 `具身类符`）与单字级 `formation_kind`（`群` 为 `形声归类`，`覆` 为 `会意同构`，修正 `01` L258/L260 的混标）；② **简体字源陷阱补充：** **`运`** 繁体为 **`運`（`辶 #162` + `軍`，从车从冖，军旅车阵移转之声兼义）**，简体借“云”表音，只读透视镜必须前置拦截，严禁把 `运` 拆成“云彩在路上走”！
2. **`[LOW-2]` 古典句读白名单对齐：**
   - `02` §2.1（L59）仅列 `{。 ， 、 ； 「 」}`，但其自身五篇标杆大量合法使用了中文冒号 **`：`**（引领 `循数而归：`、`分枝：`）与引号 **`『 』`**，同时混入了现代破折号 `——`（L204, L230, L234）。应在 `wen4_grammar_v1` 中正式将中文标点白名单定为 **`{ 。 ， 、 ； ： ？ ！ 「 」 『 』 }`**（严禁 ASCII `:` `;` `,` `.` `()` `{}` `[]`），并在受控 `明理文 4.0` 中以 `，` 或 `辞曰「…」` 取代现代破折号 `——`。

---

## 四、供最终总计划直接采用的「M0–M6 合龙依赖脊」

```mermaid
flowchart LR
  M0["M0：冻结 wen4_grammar_v1 与 05 正典 SSOT (16 L0 原子 + 曰定名/之投射 + 确定性宇宙律)"]
  M1["M1：Lean 4 形式补骨 (CoproductAndCovering 0-ax + RationalStochasticSlice + Wen4TraceSoundness)"]
  M2["M2：daoli-seed 05 (F0-F5 惰性张量 BigRat + 12MiB 静态会话池 + Ops 10..15 + <=188 LOC 重放器)"]
  M3["M3：无括号证明双核前端 (独立 no_std daoli-wen4-goal + daoli-wen4-elab + SealToDCert 分流闸)"]
  M4["M4：Golden-5 五体标杆 + wen4-li (222 定理) + wen4-meta (293 Wall-4 定理) 全过冻结三极核"]
  M5["M5：图灵自举双闭环 (转译种子 -> wen4-compiler stage2==stage3 -> wen4-kernel.wasm 三角差分)"]
  M6["M6：四视图 wen4_workbench (u16 时间旅行 + 71 字只读部首镜) & salvage 备份后退役 Wen 3.0"]

  M0 --> M1
  M0 --> M2
  M0 --> M3
  M1 --> M2
  M2 --> M3
  M3 --> M4
  M3 --> M5
  M4 --> M5
  M2 --> M6
  M5 --> M6
```

**审计签收结论：** 只要最终合成的《文 4.0 完整落地总计划》将上述 **`[BLOCKER 1–4]`** 与 **`[HIGH 1–4]`** 的确定性协议直接焊入正文，把 **`[MEDIUM 1–5]`** 列为 `M1–M6` 硬性退出门禁，整个计划在数学零公理可靠性、`178,251 B` 冻结核零膨胀兼容性、无括号零故事词可解析性、`16 MiB / < 4.5 ms` 逐字实时捕捉性能与诚实认识论边界（`验 ⊭`、`独 ⊭`、Wall-3/4、停机硬界）上**完全自洽、零自欺、可直接开工落地**。
