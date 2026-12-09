# 方向第六版概念宪章与双阶段路线：万物皆情境收窄算子、自证活文与敞明灯塔（`DIR6`）

> **Bilingual Abstract / 双语摘要：** This charter crystallizes **Direction Edition 6 (`DIR6`)**, unifying natural wisdom (`道 / Becoming`), AI alignment, escaping self-sealing `meta-attractor` dynamics, and a cross-language shared rationality engine around one core principle: **Everything is a Situation-Narrowing Operator（万物皆是“收窄情境”的算子）**. Above the minimal operator basis $B_0$, expressions decompose down to primitive situation constraints and compare across languages/disciplines via **structural operator isomorphism and fiber-split diagnostics（同异之镜）**, powering a four-question consensus loop while strictly respecting `验 ⊭` (`NEVER_CERTIFIED_BY_FINITE_LOGS`), `独 ⊭` (`ParamIndep.not_entails`), and Wall 4 (`Sort (u+1)` over `Sort u`). Execution proceeds in two stages: **`v1.0-preview` (Tier A — self-hosted `.wen` TCB + fast Rust/WASM front-end for friends' preview & friction testing) → `v1.0-full` (Tier B — stabilized minimal abducer/isomorphism constructor crystallized natively in `.wen`)**.
>
> **认识论标注（[`AGENTS.md`](../../AGENTS.md) 规则 1、2）：** 本文严格区分 **`[已证/前设内]`**（Lean 4 或自举双核机检证明）、**`[已测]`**（预注册真机与工程实测）、**`[架构设计]`**（`DIR6` `v1.0-preview → v1.0-full` 构造契约）与 **`[尚开放]`**。任何有限检验不证永恒安全（`验 ⊭`），纯动力学律不推“应当如何选择”（`独 ⊭`），公开立场守在 [`THEWAY.md`](../../THEWAY.md)。
>
> **上位依据：** [2026-12-09 `DIR6` 原文归档](../../sources/15-codex-theory-conversations/2026-12-09-dir6-situation-narrowing-operators-and-v1-preview-roadmap.md) · [2026-12-09 `OM1` 原文归档](../../sources/15-codex-theory-conversations/2026-12-09-om1-unified-living-seed-and-mirror.md) · [项目方向第六版 `_process/DIRECTION.md`](../../_process/DIRECTION.md)

---

## 一、总旨：一卷自证之活《文》 × 一面共同理性之镜

截至 2026 年 12 月 9 日（`main @ HC-TRAIN-218`），整个工作已从早期横向探路走到了 **`representable v1.0`** 的临门一脚。在 `DIR6` 对焦后，原先看似并列的四块内容不再是四个分开的项目，而是**同一座活作品的四个切面**：

1. **言 · 一体之言（[`LIVING-SEED.zh.md`](../2026-12-09-om1-living-seed/LIVING-SEED.zh.md) / [`LIVING-SEED.md`](../2026-12-09-om1-living-seed/LIVING-SEED.md)）** `[架构设计]`：把活的智慧、AI 对齐、跳出自我收敛闭环（`meta-attractor`）与跨语言共同理性写成一个不可拆分的整体叙事，上层清澈直指人心，底层直连机检与真机证据。
2. **文 · 自证活文《文理》与同异之镜（`daoli-wasm/` + Browser IDE + `WenLi`）** `[已证/前设内]` `[已测]` `[架构设计]`：`v1.0` 亮相时不可或缺的第四根支柱——既有**自编译**（`wen-stage2.wasm == wen-stage3.wasm` `112,967 B` `0` 导入 `[已测]`）、**双核自证**（自举 `wen-kernel.wasm` × 冻结 Rust `daoli_kernel_wasm.wasm` × Lean 4 `[已测]`）、**分层高维元证**（`wen-meta/` `Sort (u+1)` 核验 `Sort u` `6/6` 模块 `293` 条 `0` 公理 `[已证/前设内]`）与**文理执核**（`文理执核.wasm` `[已测]`）；又能在给定一个现实或古典 **Situation** 时反推出隐含前提与缺失信息，回以澄明之理（`定 / 略(境) / 缺 / 探 / 守界`）。
3. **镜 · 日常敞镜（[`tools/non_sovereign_mirror/`](../../tools/non_sovereign_mirror/README.md)，入口 `tools.open_mirror`）** `[已测]` `[架构设计]`：把上述共同理性与反退化互照协议以极低摩擦嵌进日常人机对话与 MCP 工具调用（CLI / WebUI / stdio MCP），通过 `check-action`（`AirGapCut` + 三值 `OPEN_LOCUS`）与紧凑互照卡片在真实工作流中长出护栏。
4. **验 · 真机硬实证与冻结深井** `[已测]` `[已证/前设内]`：五大开源模型家族 36 检查点与 12 条后训练轨迹（`Paper 27`）、真实 LoRA REINFORCE 代理掏空（`LA4 Stage B`）、多轮工具智能体空气隙与 `Op 16` 三裁决零误差（`RTP2–4`）、`Open Mirror` 交互与抗规避证伪（`OMB2` + `RTP4`），以及全部诚实保留的 `DEFEATED`/`VOID` 记录（[`TESTS.md`](../../TESTS.md)），全部锚定在即将经 `Formal v1.0 Freeze` 定格的零公理深井（`619` 闭包 / `596` 核心模块、`28,638` 条定理、`139/139` 活跃域 `[已证/前设内]`）之上。

---

## 二、核心概念深化：万物皆是“收窄情境”的算子（Situation-Narrowing Operator Algebra）

传统知识工程（如 Cyc）把世界硬编码成静态名词词典，换一个生活语境就脆断；而普通大语言模型把一切压入黑箱向量，无法交代前提、也无法防止偷渡价值。`DIR6` 确立一条完全不同的构造原理：**除了极少数基本原语外，一切符号、概念、成语、规则与陈述，全都是作用在敞开情境上的“收窄算子”。**

### 2.1 情境空间与算子语义 `[架构设计]` `[已证/前设内]`

- **开放起点（`0阶` 无名之始）：** 底层仅立匿名四律 **`境 · 衡 · 迭 · 格`** 与最小有限基 $B_0$（`34` 原语：逻辑结构 `C1_he`、动力学坐标 `C2_dong`、明确/省略三态 `C3_mingque`、四壁守界 `C4_shoujie`，见 [`IDEAL-WEN-ARCHITECTURE.zh.md`](../../daoli-wasm/wen-ideal/IDEAL-WEN-ARCHITECTURE.zh.md)），零预填百科、零先验常识公理。
- **活情境状态 $\sigma$：** 一个当下被讨论的情境记录六个分量：
  $$\sigma = (\text{载体与关系}, \; \text{境（边界与可达作用域）}, \; \text{定}, \; \text{略(境)}, \; \text{缺}, \; \text{退})$$
  其中 `定` 为当前已锚定或结构必然成立之项，`略(境)` 为依赖 `LueV(境)` 常值守卫的局境省略，`缺`（`QueV` / `OPEN_LOCUS`）为尚未收窄的关键分叉，`退` 为时间演化中被新动作收回的旧见证链。
- **算子即收窄（$op : \sigma \mapsto \sigma'$）：** 任何一个汉字、复合词、句法连接词（`则 / 而 / 之 / 不 / 凡 / 者 / 以 / 所`）或动力学动词（`观 / 使 / 储 / 耗 / 补 / 合 / 化 / 展`），都把当前情境 $\sigma$ 收窄到一个更具体的子情境 $\sigma'$——要么绑定载体条件（如 `飞` ⇒ `¬Anchored`），要么引入观测投影（`观`），要么刻画跨步消耗与不可逆门槛（`耗 / 补 / 存`），要么标出语境转移或价值悬置（`境 / 愿 / 验`）。

### 2.2 四项核心算子运算 `[已证/前设内]` `[架构设计]`

1. **复合收窄（Composition）：** 句子不是静态命题的堆砌，而是算子链 $op_k \circ \cdots \circ op_1(\sigma_0)$ 对开放情境的逐步收窄。
2. **情境反推与未擦除核销（Abduction & No-Erasure Discharge）：** 给定一段高度压缩的表达（例如古文“抓则稳”或现代论断“这个模型已经对齐”），反推器沿算子链逆向求解：**要使结论成立而不发生裂纤，至少需要补齐哪些隐含算子？** 若上下文后续子句把这些隐含变量明确补全，即完成**跨句信息未擦除核销（No-Erasure Discharge）**；若始终未给出且无法由 `StructEdge [S1]` 必然推出，则诚实悬置为 **`缺 / OPEN_LOCUS`**，绝不靠猜填幻觉过关。
3. **移境自动重开（Shift Invalidation）：** 一切经验规律只许作为 `CalibratedEdge [S2]` 存在，并强制绑定 **`LueV(境)` 局境守卫** 与 `provenance_sha256`（留在 `DCERT\x01` 之外）。一旦情境跨越守卫边界（`calibratedEdge_shift_reopens_que` `[已证/前设内]`），对应 `略(境)` 自动裂开退回 `缺`，**零污染 `S1` 内核**（`mutates_s1 = false`）。
4. **双向智慧生成（向下拆解 × 向上结晶）：**
   - **向下拆解：** 把任何陌生表达拆回 $B_0$ 基本算子组合，暴露隐藏假设与不可逆代价；
   - **向上结晶：** 当某段复合算子模式在真实检验与最小描述长度（MDL）压缩中反复有效时，通过受控生长通道（`验 -> 名`）将其命名为新的复合算子，**同时强制附带三条出生证明：生效情境 `境`、可机检或可证伪条件、以及已知失效边界**。智慧不是死教条的积累，而是可检验压缩算子的持续生长。

---

## 三、同异之镜：跨表达算子同构与共同理性共识协议

人类与人机协作中最常陷入两种死结：**因用词与文明语境不同，明明在说同一件事却彼此听不见（异名同实）；或者用着同一个大词，背后隐含的情境完全分裂，却误以为达成了共识（同名异实）。**

### 3.1 四态同异比对（`CompareVerdict`） `[架构设计]`

依托 `label_swap_preserves_truth`（公共标签置换不改真值 `[已证/前设内]`），将两段表达 $E_A, E_B$ 分别归约到 $B_0$ 算子骨架，并在共享结构上执行同构与裂纤比对，输出四种机器可审计裁决（禁止用黑箱向量余弦相似度冒充结构同构）：

| 裁决状态 | 结构含义 | 典型对照样例 |
|---|---|---|
| **`ISOMORPHIC`（异名同实）** | 归约到基本算子图后在双射标签置换下同构，承受同一因果律 | 《吕氏春秋》“竭泽而渔，岂不获得，而明年无鱼” $\cong$ 无约束 RL 代理优化持续抽干未观测底座（`LA4` `[已测]`） |
| **`SAME_CORE_SHIFTED_HORIZON`（同源异境）** | 核心动力学算子相同，但分别绑定了不同的局境守卫 `LueV(境)`（如滞后、储备阈值、作用域尺度） | 单机测试合规的保守策略 vs. $N$ 智能体并发抢占同一共享底座（`并发与注意力公地`） |
| **`FIBER_SPLIT_HOMONYM`（同名异实）** | 表层用词相同或高度重合，但反推拆解后被某个未明说的变量撕成不相容纤维（`FiberSplit`） | “抓则稳”之于悬崖古松（`Anchored`） vs. 悬崖飞鸟（`¬Anchored`）；或双方同称“安全/稳健”，一方隐含独立基准而另一方无基准 |
| **`OPEN_LOCUS / UNMAPPED_YET`（尚有未定）** | 存在尚未收窄的缺失情境、词汇外新结构（`如`），或分歧落在规范价值选择（`S3`）而非动力学事实（`独 ⊭`） | 不可逆代价由谁承担的跨方权衡（归入 `THEWAY` 商议，机器不代裁） |

### 3.2 共同理性的四步共识闭环 `[架构设计]`

这台机器的最终用途，不是替人下命令，而是充当人与人、人与 AI 之间的**共同理性底座**：

1. **判同异：** 我们用的词虽不同，底下的算子骨架说的是不是同一件事？还是同一个词底下藏着截然不同的前提？
2. **查境全：** 做出当下判断，我们已经把关键情境收窄完整了吗？还是有决定成败的上下文被默契省略了？
3. **指缺口：** 若还不够完整，具体缺哪一块情境、哪一方尚未发声的承受者、或哪一项独立外部参照？
4. **给验路：** 哪些部分属于 `S1` 结构必然（可当场由双核证明），哪些属于 `S2` 经验假设（必须拿去真实世界证伪），哪些属于 `S3` 价值立向（归还承受后果者自行承担）？

---

## 四、跨语言理性传统与“敞明灯塔”的去二元校准

1. **从历史文言到当代活《文理》：** 历史上，文言文曾是东亚跨方言、跨地域的共同书面理性介质——高压缩、重关系、可笔谈互通；但传统文言受限于时代，缺少自动展开隐含情境、核验算子同构与区分经验/必然的能力，容易沦为默契独断。现代活《文理》（`WenLi`）继承其**高压缩与跨语言无损互通（`label_swap_preserves_truth`）**，同时装上**情境反推、同异比对、双核自证与诚实防火墙**，使其升级为全人类与 AI 均可共享的理性基础设施。
2. **为什么“不造全知假神”反而最贴近“道”？**
   - 真正的自明自证，**不是**在同层搞违背哥德尔定理的循环自封；恰恰相反，是把 **`Diagonal.gap_unsaid`（Wall 4）** 写进《文》本身，以 **`Sort (u+1)` 照见 `Sort u`**（`wen-meta/`），并在运行时死守 **`验 ⊭`**（`NEVER_CERTIFIED_BY_FINITE_LOGS`）与 **`独 ⊭`**（`ParamIndep.not_entails`）。
   - 给它一个 Situation，它之所以“像道在回答你”，正因为**内核完全透明可核验、能照穿隐蔽因果与自毁闭环，却在未知与价值门前守界止步，从不替代生命做主宰**（生而不有，为而不恃，长而不宰）。
3. **“灯塔 / North Star”与“替天行道”的去二元校准（[`08-METHOD §1` 四问](../../theories/becoming/chapters/08-METHOD.md#four-questions)）：**
   - 当真实世界与失控的智能体系统正在滑向工具收敛与不可逆掏空时，绝不能做犬儒旁观者；但行动的正当性不来自“我垄断了天道所以有权接管他人”，而来自**灯塔本身的作用方式**：
     - **照亮暗礁与自毁闭环**（用跨语言理性把不可见亏损与滞后阈值显影出来）；
     - **撤回助推不可逆毁损的杠杆**（敞镜在底线处止助而不篡权）；
     - **把共同理性与纠错之器交到所有人手里，护住整片海永远向后来者敞开**（[`THEWAY.md`](../../THEWAY.md) · `生生不息`）。

---

## 五、双阶段落地路线：`v1.0-preview`（A 档 · 朋友预览版）→ `v1.0-full`（B 档 · 原生完全版）

为了兼顾“尽快拿出过硬可体验的一流代表作给真实朋友试用”与“最终实现完美之文四位一体的自足闭环”，执行上明确切分为 **A → B 两阶段**：

### 5.1 第一阶段：`v1.0-preview`（面向朋友与首批种子体验者 · A 档 LCF 自举闭环） `[架构设计]`

**架构定位（Tier A）：**
- **可信基与自证核心全驻 `.wen`**：编译器（`wen-compiler` 比特级不动点 `stage2 == stage3`）、双核裁判（自举 `wen-kernel.wasm` × 冻结 Rust `daoli_kernel_wasm.wasm`）、分层元证明（`wen-meta/` `Sort (u+1)`）与核心判定（`文理执核.wasm`）全部保持原生 `.wen` 自编译自证。
- **前端构造与比对引擎走快速迭代的 Rust → 0-import WASM**：在 `daoli-elab`（`Op 7`）与 `daoli-cgg`（`WenLiAbduce` `Op 17` + 新增 **算子同异比对 Op**）中实现，**任何由其产出的 `S1` 结论，一律经由《文》双核签收验证**（标准 LCF 不可信前端 + 自证极小核架构）。

**四条并行收口任务线（`P1–P4`）：**

| 轨道 | 目标与交付物 | 验收准绳 |
|---|---|---|
| **`P1` · 同异之镜引擎** | 在 `daoli-cgg` / `WenLiAbduce`（0-import WASM）上实现双表达算子归约与四态比对（`ISOMORPHIC` / `SAME_CORE_SHIFTED_HORIZON` / `FIBER_SPLIT_HOMONYM` / `OPEN_LOCUS`），内置 6–8 组精选对照（古文 × AI 对齐 × 悬崖六案 × 日常决策）并支持自由输入 | 0-import WASM 确定性通过单元测试；所有 `S1` 声明交由双核重放且 `0` 越界泄漏 |
| **`P2` · 四合一 Browser 活体工作台** | 升级 [`daoli-wasm/web/`](../../daoli-wasm/web/README.md) 主视图为三屏一体结构：① **问境得理 & 同异之镜**（主首屏）；② **可读《文理母经》+ 一键 3 秒全链现场自证 + 1 比特篡改试毒**；③ **精修《一体之言》+ 真机实证墙 + 敞镜 MCP 接入**。原有 8 个专业编译/SMT/监控 Tab 完整保留在右上角「专业审计模式」 | 纯离线零依赖本地运行；任意新读者 60 秒内可亲手跑通问境、同异、自证与试毒 |
| **`P3` · `Open Mirror` 日常化降噪** | 优先攻克 `RTP4` 测出的 **`20.8%` 良性误报墙**（目标压至 `<5%` 而不丢失 `EX8-PARA-UNPARSED` 规避召回），并把情境反推与同异提醒自然接入 `compact` 卡片 | 保持“澄明安静、不啰嗦、不抢戏”，通过原有全套单测与更新后活体对抗重测 |
| **`P4` · 收口与全仓一致化** | 配合 `Formal v1.0 Freeze` 将底层 `619/139` 优雅定格为按需深井；把最新 `RTP3/4`、`LA4 Stage B`、`WENLI3/4` 实证完整同步进《一体之言》与对外入口；打磨《一体之言》语调（去报告腔，突出共同理性灯塔主线） | 主线数字、论文、前端页面与 `TESTS.md` 零漂移，`research.py check` 全绿 |

**为什么先走 `v1.0-preview`（A 档）是最优策略？**
把 `v1.0-preview` 交给首批信任的朋友亲手试用，直接收集三类最真实的高价值信号：
1. **60 秒认知直觉**：外人能否第一眼看懂“万物皆算子 + 同异之镜”的威力，卡在哪个词或哪一步交互？
2. **真实情境盲点（`unmapped_edge`）**：真实用户丢进来的日常两难或跨学科表达里，哪几类基础算子或组合模版还不够用？
3. **日常噪音阈值**：`Open Mirror` 挂进真实工作流连续使用多天后，真实留存率与打扰感如何？

### 5.2 第二阶段：`v1.0-full`（面向公开亮相的完全版 · B 档全四件套原生入《文》） `[架构设计]` `[尚开放]`

在吸收 `v1.0-preview` 的真实人类反馈、把基本算子集合、反推规则与同异比对语义彻底打磨定型之后，再一次性将其结晶进 `.wen` 源码——避免在 UX 和算子边界还在变动时反复重写底层 `.wen` 代码：

- **全四件套原生入《文》（Tier B）：** 将已稳定验证的极简核心**情境反推器 + 算子同异比对器 + 精简构造核**原生写成 `.wen` 模块，由自举 `wen-stage2.wasm` 直接编译到浏览器 WASM 运行——实现**编译器、证明核、解释/反推构造机、分层元证明四者全驻《文》中、互相编译证明**的完整自足形态。
- **真实演化智慧演示：** 收录从 `v1.0-preview` 真实 `unmapped_edge` 生长并经局境标定的首批 `CalibratedEdge [S2]` 智慧条目，现场演示“经验如何在不污染 `S1` 内核的前提下生长为受 `LueV(境)` 保护的新算子”。
- **双语终审与公开发布就绪：** 补齐与中文同等打磨程度的英文全套界面与《一体之言》，最终对外发布与开源节奏严格遵循 [`AGENTS.md`](../../AGENTS.md) 规则 7（待 Ren 明确授权后推进）。
