# 「文 4.0」超越 Lean 的证明机、`daoli-kernel v2` 验证与图灵完备全自举架构

> **归属轨道：** `Wen 4.0 Master Plan` · Track 3（证明机优势、`daoli-kernel v2` 演进与三极验证、图灵完备执行轨与全量自举）  
> **修订说明（2026-12-10 · 遵循 Ren #127 全员纠偏）：** 彻底废除旧版“永久冻结 `178,251 B` 微核不可改动”与一切人为字节/行数压缩红线（`≤ 195 LOC`、`≤ 220 KiB`、`≤ 400 KiB`、`16 MiB` 手铐等）。依 `AGENTS.md` “一切皆在演化与生成、反惯性”原则，旧 `daoli-kernel v1.1` 仅作历史回归对照，**「文 4.0」堂堂正正演进原生 `daoli-kernel v2`（`05` 正典、开放条件纤维头、四壁外护栏与 `运` 单向隔离、`"DCERT\x02"`）与开放无损结构化 `FullGlyphDelta`**，内核与重放器只追求**数学极简、逻辑清晰、零 `unsafe`、零浮点、可审计与零公理可靠**。  
> **对应愿景（Ren 2026-12-10 原话）：** *「文自身，会变成比 lean 更好的证明机，同时还可以叙事，写史，写自己，图灵完备，同时，每一个字都是算子 - 每一个算子，都对应着一个可以形式化的数学函数，并且整个信息在经过算子时的全部变化，我都要实时捕捉。」*  
> **关联文档：** Track 1 [`01-operator-algebra-and-info-flow.md`](01-operator-algebra-and-info-flow.md)（算子代数与 `05` 典范）· Track 2 [`02-wen4-classical-medium-and-narrative-history.md`](02-wen4-classical-medium-and-narrative-history.md)（无括号古典语体与史/叙范式）· Track 4 [`04-realtime-info-flow-capture-and-workbench.md`](04-realtime-info-flow-capture-and-workbench.md)（逐字信息流捕捉与离线工作台）· 总蓝图 [`WEN4-MASTER-PLAN.zh.md`](WEN4-MASTER-PLAN.zh.md)  
> **实仓真源依据：** `v1.0` `main @ fa8c2bd44c`（`wen/README.md`、`wen/WEN-SELF-VERIFICATION-ARCHITECTURE.zh.md`、`wen/wen-meta/M4-SELF-PROOF-REPORT.md`、`wen/wen-li/WENLI-SELF-VERIFICATION-REPORT.md`、`wen/crates/daoli-{kernel,goal,elab,seed,stage0}/`、`wen/spec/guitu_registry.json`、`wen/referee-py/wen_witness_replay.py`）

---

## 零、地位标尺、实仓精确基线与“西方骨架 `Wen 3.0`”诊断

为严守 [`AGENTS.md`](../../../AGENTS.md) 规则 1、2（「诚实是地板，不是目标；每句论述标明所处地位」），本文全文严格使用五枚地位标记：

- **`[已证]`**：已获 Lean `4.30.0-rc2`（`#print axioms == []`）或冻结双核机器校验通过的既有定理/证书。
- **`[已测]`**：已在 `v1.0` `main @ fa8c2bd44c` 实测复现的二进制尺寸、SHA-256、测试数与源码行数。
- **`[架构设计]`**：本文为「文 4.0」给出的确定性工程架构、类型分轨规则、协议与编译管线设计。
- **`[待实装]`**：尚未落地的代码改造、迁移文件与门禁测试项。
- **`[永久硬界]`**：任何工程演进都不可能逾越的数学与认识论边界（**`验 ⊭`** 有限观察不签永恒证书、**`独 ⊭`** 纯动力学不推规范立场、**Wall-3** 构造有限切片边界、**Wall-4** 对角线禁止同层自证 $\mathrm{Con}(T)$、图灵完备轨的停机不可判定性）。

### 0.1 `v1.0` `main` 已有硬核底座（绝不推倒重来）

| 底座构件 | 实仓路径 | `[已测]` 精确度量（`main @ fa8c2bd44c`） | 不可动摇的工程价值 |
| :--- | :--- | :--- | :--- |
| **历史基线 Rust 微核 `daoli-kernel` v1.1** | `wen/crates/daoli-kernel/` | `daoli_kernel_wasm.wasm` = **`178,251 B`**，SHA-256 `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`，`0` imports，`#![no_std]`，`#![forbid(unsafe_code)]`，`0` 外部 crate | `v1.0` 历史回归对照基线；已验证 `"DCERT\x01"`、7 构造子 μCIC、符号 `Level`、FW2 `TaintEffect` 与 `0`-ax Lean 4 导出；**「文 4.0」将在其清晰 LCF 结构之上演进 `daoli-kernel v2`，不被旧二进制尺寸束缚** |
| **自举古典微核 `wen-kernel.wasm`** | `wen/wen-kernel/` | **`194,449 B`**，SHA-256 `7a785413e29753c8820d77307f8a962cdccb5aed4e8e9593578c947d9e2b1fa4`，`0` imports，`0` floats；`9` 个 `.wen` 文件共 **`4,933` LOC** | 与冻结 Rust 核在 `104 + 149` 差分套件、`K-ATK-1..15`、`A-1..A-7` 与全量双核篡改上裁决 100% 字节一致 |
| **自举编译器 `wen-stage2 == stage3`** | `wen/wen-compiler/` | **`112,967 B`**，SHA-256 `a2289b411366244a8ff0d0f0212dc55e3b22a5c5d1f6df93e9438bab155a6571`，`0` imports，`0` floats；`7` 个 `.wen` 文件共 **`2,482` LOC** | 已验证 `stage2 == stage3` 比特级精确不动点，支持 `op 1` MVP、`op 2` ANF 污点审计、`op 3` 元数据、`op 4` tail-call |
| **独立目标解码器 `daoli-goal`** | `wen/crates/daoli-goal/` | `8` 个 `.rs` 文件共 **`4,989` LOC**，`#![no_std]`，`#![forbid(unsafe_code)]`，仅依 `daoli-kernel`、零 `daoli-elab` 依赖 | 独立剥离证明体并产出 `goal_origin === "daoli-goal"`，与 `prune_bundle_to_root` 联合阻断 `G-ATK-1..4` |
| **Wall-4 分层自证 `wen-meta/`** | `wen/wen-meta/` | `6` 个 `.wen` 文件共 **`3,272` LOC**，`298` 源码 `律` / **`293` 导出 `0`-ax Lean 定理**（`621,680 B`），`6/6` 双核篡改全拦 | 已证明 `Sort (u+1)` 核验 `Sort u` 级微核不变量（`层次代数` / `污点不干涉` / `受限可靠` / `擦除保义` / `文核规约` / `解码归约规约`），实测 `3.41x` token / `2.58x` byte 压缩 |
| **四律收束 `wen-li/`** | `wen/wen-li/` | `6` 证明文件共 **`2,348` LOC**（`146` 源码 `律` / **`222` 导出 `0`-ax Lean 定理**，`37/37` 篡改全拦）+ 可执行 `文理执核.wen`（**`7,818 B`** WASM） | `境·衡·迭·格` 四律向下收束四柱，并验证同源双轨（证明 + 可执行 WASM） |
| **收敛种机栈 `daoli-seed` (`04c`)** | `wen/crates/daoli-seed/` & `wen/referee-py/` | `daoli_seed_wasm.wasm` = **`277,600 B`**（`0` imports、`0` floats、`9` `.rs` 文件 **`6,978` LOC**，`14` `S0_ATOMS`、`4` walls、`BigRat` 单纯形）；`wen_witness_replay.py` = **`197` LOC**；`SeedMachineSoundness.lean` = **`3,048` 行 / `72` 定理 / `282/282` `[]` 公理** | 实时精确有限模型 + 有理线性求解器 + 纯 Python 零依赖 `0`-TCB 独立重放器已合入 `main` |

### 0.2 为什么必须彻底替代“西方骨架 `Wen 3.0`”？

直接检视 `v1.0` `main` 现有 `.wen` 源码，就能清楚看到 **`Wen 3.0` 仍披着两套西方编程语言的语法骨架**：

1. **执行层（`wen-compiler/main.wen`、`wen-kernel/check.wen`）是 C / ML / Rust 骨架换了个中文字头 `[已测]`：**
   ```text
   函 compileChecked(op:i64, checked:Lowered) -> Bytes {
     返 配 checked {
       LowerError(code) => compilerError(code);
       Checked(entry,arity,result,workers,audit) =>
         若(eq(op,2),audit,emitModule(entry,arity,result,workers,eq(op,4)));
     };
   }
   ```
   全篇充斥 `(...)`、`{...}`、`;`、`:`、`->`、`=>` 与 ASCII 标识符（`OptTerm`、`ForkMap`、`compileChecked`），汉语只剩 `函/返/配/若/型/令` 几个关键字贴皮。
2. **证明层（`wen-li/文理总纲.wen`、`wen-meta/*.wen`）是 Lean 4 / Coq 骨架换了个中文字头 `[已测]`：**
   ```text
   律 fold_p1_adjoint_gap_refutes_closed_cert.{u,v} {S:Type u} {Q:Type v}
       (q:S→Q) (P:S→命) (b:Q) (hQ:QueV.{u,v} (@View.mk.{u,v} S Q q) P b) ... :
       ~((∀ s:S, P s → cert s) ∧ (∀ s:S, cert s → P s)) 证
     入 hPair、拆 hPair 曰 ⟨hC,hS⟩、确 (hnp2 (hS e2 ...))。
   ```
   仍然依赖 `.{u,v}` 显式宇宙后缀、`{S:Type u}` 隐式花括号、`@View.mk.{u,v}` 显式前缀、`:` 类型冒号、`⟨hC,hS⟩` 尖括号以及深层嵌套圆括号 `(...(...(...)))`。

**根本症结：** 只要语法骨架还是西方括号树，(a) 每个汉字就不是独立可追踪的一等数学算子；(b) 证明、程序、写史与叙事就永远割裂成“写证明像写 Lean、写程序像写 Rust、写文章只能另开 Markdown”；(c) 逐字信息流追踪只能沦为“对括号 AST 的事后注释”，做不到 Ren 要的“每个字都是算子、每过一字全部信息变化实时捕捉”。

「文 4.0」的工程总纲因此非常明确：**保留 LCF 极小可信边界与异构三极互验原则，堂堂正正演进原生 `daoli-kernel v2`（`05` 正典 + 开放条件纤维头 + 四壁外护栏与 `运` 单向隔离 + `"DCERT\x02"`），彻底替换上层西方骨架前端、目标解码器、证明细化器、种机求解器与自举编译器源码，使纯无括号古典算子文成为证明、计算、写史、叙事与自举的唯一源介质；每个字产出开放无损结构化 `FullGlyphDelta`，绝不做任何削足适履的字节/行数压缩。**

---

## 一、“比 Lean 更好的证明机”究竟好在哪里（硬核、诚实、绝不吹牛）

声称一门语言“比 Lean 更好”，如果不落在**具体机制、可核验对比与诚实边界**上，就是空谈。Lean 4 是当代极优秀的通用依赖类型定理证明器；「文 4.0」并非在所有维度上取代 Lean，而是在**五个 Lean 架构本身难以原生获得的结构性维度**上实现实质超越，同时在经典数学百科库维度上**诚实承认 Lean/Mathlib 的优势并通过 `归图` 无缝桥接**。

### 1.1 五个实质超越维度

#### 维度 1：无括号古典算子直写 — 消除语法噪音，让每个字直接是态射 $\mathcal{T}_g$ `[架构设计]` + `[已测基线]`

- **Lean 4 的结构性痛点：** 即使在高度打磨的 Lean 4 中，写一条涉及宇宙多态、纤维拉回或类型类约束的定理，仍需付出大量“括号与记号税”：`universe u v`、`.{u, v}`、`{α : Type u}`、`@Func.mk`、多层 `(...)` 与 `⟨...⟩`、隐式参数下划线 `_`。读证明时人脑被迫充当括号配对栈，语义流被符号噪声打断。
- **「文 4.0」的实质超越：**
  - **纯句读 + 槽位纤维代替括号树：** 利用汉语天然句读（顿号 `、` 列表/并列、逗号 `，` 语境延续与子句推进、分号 `；` 分案/并列脉络、句号 `。` 命题/步骤收束）与 `spec/slot_fiber_atlas.json` 的互斥槽位纤维（已由 `文理多纤.wen` 证明 `slotDecoder_exact_iff_disjoint` `[已证]`），彻底消灭 `()`、`{}`、`⟨⟩`、`@`、`:`、`->`、`=>`、`.{u}`；
  - **单字即算子：** 文本中每一个实义算子字 $g_k$ 都对应明确的状态变换函数 $\mathcal{T}_{g_k} : \mathcal{I}_{k-1} \to (\mathcal{I}_k, \Delta_{g_k})$（详见 Track 1），声明与证明按因果信息流线性展开，不再要求作者手动管理 6 层括号嵌套或宇宙下标；
  - **可核验压缩红利：** 在尚未去掉西方括号的 `Wen 3.0` 阶段，`wen-meta/` 已实测较导出 Lean 4 实现 **`3.41x` token 压缩 / `2.58x` 字节压缩** `[已测]`，`wen-core/` 以 **`45` 条母律映射 `373` 条 L0 定理（`8.29x` 生成元比）** `[已测]`；「文 4.0」进一步剥离残留括号、宇宙后缀与显式类型冒号，并在 `daoli-wen4-elab` 中自动完成宇宙多态泛化与语境载体（`其`）回填，使人眼可读性与形式严谨度首次重合。

#### 维度 2：活体反例纤维 / 环阻 / 概率耦合显微镜 — 把“晦涩类型报错”升级为“秒级认识论诊断” `[架构设计]` + `[已测底座]`

- **Lean 4 的结构性痛点：** 当你在 Lean 里试图证明一个其实**漏了前提或本身为假**的命题时，Lean 只会在某一步抛出晦涩的 `type mismatch`、`unsolved goals` 或 `failed to synthesize instance`。你往往花一小时调 tactic，最后才发现命题根本不成立。Lean 主流程没有内生、零浮点、确定性的反例构造器与纤维显微镜。
- **「文 4.0」的实质超越：**
  - **证明机与反例显微镜共生：** 「文 4.0」在编译/细化管线前置原生挂载 `daoli-seed`（`#![no_std]` WASM，零浮点，毫秒级），对任何待证陈述实时输出认识论裁决 **`定`（在给定碎片可证）/ `闭`（`闭蕴`，窗内保真封闭）/ `缺`（信息不足、缺中介或越出可判定碎片）/ `逾`（同域越 `量` 界）/ `悖`（`⊥`，直接反证或域正交）** 与 **`退`（前提已过期退场）**；
  - **结构化反例见证，而非空洞报错：** 当命题不成立或漏掉关键假设时，系统不吐晦涩 unification 错误，而是直接呈递可机检的最小反例对象：
    - **商盲/纤维分裂见证（`蕴` 裂纤）：** 精确给出 $(s_1, s_2)$ 使得观测投影相同 $q(s_1)=q(s_2)$ 而性质相异 $P(s_1) \wedge \neg P(s_2)$；
    - **局部相容但全局不可粘合见证（`覆` 环阻）：** 给出具体有限覆盖图册与非平凡全纯环路（如莫比乌斯三环扭转），直观暴露“局部全对却无全局截面”；
    - **耗散穿底见证（`量` 枯竭）：** 精确给出步数 $t^*$ 与每步储/耗/补账本（纯 `BigRat` / `Nat`），标出底座在哪一步被掏空；
    - **概率独立性/耦合违例见证（`混·并`）：** 精确给出有限有理联合分布矩阵 $P(x,y) \in \mathbb{Q}_{\ge 0}$，直接算出 $P(x,y) - P_X(x)P_Y(y) \ne 0$；
  - **反例本身同样独立可验：** 所有反例见证均可交付纯 Python 零依赖、零浮点的 `wen_witness_replay.py` 独立重放验真（以代码清晰、无启发式、可逐行人工审计为准绳，不设人为行数红线），彻底杜绝“假反例误导作者”。

#### 维度 3：内生四壁防火墙（`理·验·愿·闻`）+ 历史退场（`退`）— 在内核层面根除跨层偷渡 `[已证底座]` + `[架构设计]`

- **Lean 4 的结构性痛点：** Lean 的核心逻辑只区分 `Prop` 与 `Type u`，它**没有认识论分壁概念**。用户完全可以把一条“在 100 个样本上观测成立”的经验断言（`验`）或一条价值偏好（`愿`）写成 `axiom` 或 `variable`，与纯数学定理混在同一个环境里推演；若不额外人工跑 `#print axioms` 并逐条审查假设语义，经验有限性（`验 ⊭`）与规范独立性（`独 ⊭`）极易被悄悄偷渡成“已证定理”。同时，Lean 没有内建的“旧命题随新反例退场”状态机。
- **「文 4.0」的实质超越：**
  - **四壁写入内核类型与证书字节流：** 冻结微核 `daoli-kernel` 已原生携带 FW2 污点格 **`S1`（`理`）≤ `S2`（`验`）≤ `S3`（`愿`）** 与隔离层 **`U`（`闻`/未核外部读入）** `[已证]`。每一条声明在 `"DCERT\x01"` 里都携带规范排序的 `TaintEffect`；任何试图在 `S1` 纯定理中引用 `S2`/`S3` 污点或在受限语境读取 `U` 的尝试，会在内核层直接被 `E-FW2-TAINT-DROP` / `E-READ-IMPORT` 机械阻断（`wen-li/` `37/37`、`wen-meta/` `6/6` 篡改实测 100% 拦下 `[已测]`）；
  - **FW1（禁有限充永恒）：** 任何经有限前缀观测得到的 `S2` 记录，绝对无法自动晋升为全称永恒 `S1` 安全证书（与 `NEVER_CERTIFIED_BY_FINITE_LOGS` 同构）；
  - **内生 `退`（`StepRetired`）：** 当新证据证伪旧规律或边界条件变更时，`退` 算子将该节点标记为历史退场（留存史册可查，但静态阻断继续被新证明引用，已在 `文理执核.wen` `op=0` 实测 `11111 → 退` `[已测]`）。这是 Lean 原生环境完全缺失的“活体知识代谢机制”。

#### 维度 4：跨尺度 `子↔蕴` / 耗散 `量` / 覆盖 `覆` / 外科手术 `施` / 概率 `混·并` 一等算子 + `F0–F5` 自动决策级联 `[架构设计]`

- **Lean 4 的结构性痛点：** 在 Lean 中，商纤维盲区（`FiberSplit`）、耗散储耗界（`DissipativeOpen`）、局部覆盖粘合（`HorizonAtlas` / Čech 环阻）、反事实 `do`-干预（外科手术）与有限概率独立耦合都是用户自己手写的库定义，每次使用都必须手写繁琐的 `structure` 实例、引理展开与战术组合，缺乏面向复杂适应系统母结构的统一自动化决策碎片。
- **「文 4.0」的实质超越：**
  - **把《见道》母结构升格为语言一等算子：** 写复杂系统、AI 对齐、博弈、因果或分布式协议时，`子↔蕴`（尺度展开与粗粒化纤维）、`量`（储/耗/补/余裕账本）、`覆`（局部图册粘合与环阻）、`施`（无污染反事实外科手术干预）、`混·并`（有理概率单形与独立张量 vs 相关耦合）开箱即用；
  - **`F0–F5` 确定性决策与反例级联（LCF 零 TCB 膨胀）：**

| 碎片层级 | 覆盖算子域 | 决定算法与求解器引擎 | 命中后输出 | TCB 边界 |
| :---: | :--- | :--- | :--- | :--- |
| **`F0`** | 词法槽位 + 四壁（`理·验·愿·闻`）+ `退` + Wall-4 阶层 | 确定性有限状态机 + 格偏序检查（`daoli-wen4-goal` / `elab`） | 静态通过，或精确报错 `E-WEN4-SLOT-AMBIG` / `E-FW2-TAINT-DROP` / `E-WALL4-STRATA` | `daoli-wen4-goal` 属独立目标 TCB |
| **`F1`** | 有穷域 `域` + 态射 `映` + 商纤维 `蕴` / `闭蕴` + 伴随三元组 `Σ ⊣ p* ⊣ Π` | 有穷载域精确枚举 + 纤维等值类划分（`daoli-seed` Tier 1） | `定/略` 产出 `"DCERT\x01"` 有限见证项；`⊥` 产出精确纤维分裂对 `(s₁, s₂)` | 证明项进冻结核；反例进 `0`-TCB 重放器 |
| **`F2`** | 余积 `分` + 多片覆盖 `覆`（局部截面与环阻） | 有穷标签分案 + 约束图/全纯环路搜索（`daoli-seed` `OverlapIR`） | `定` 产出全局截面构造证项；`⊥` 产出不可粘合环路（Čech 1-上循环见证） | 同上，求解器永不入 TCB |
| **`F3`** | 耗散 `量`（`储/耗/补/余裕`、`零/益/不逾/一`） | 精确 `BigRat` 单纯形法 + 单调储耗不变式检验（`daoli-seed` `bigrat.rs`） | `定` 产出算术不变式证项；`⊥` 产出精确穿底步数与全步账本 | 同上，零浮点 |
| **`F4`** | 外科手术 `施`（反事实干预）+ 临态沙箱 `临` | 因果 DAG 切边重算 + 沙箱栈隔离对比（`daoli-seed` `dag.rs`） | `定` 产出前后态差异证项；`⊥` 产出干预反例对（且原态 0 污染） | 同上 |
| **`F5`** | 有理概率 `混` + 独立张量 `并` vs 相关耦合 `合` | 精确 `BigRat` 单纯形归一化、边缘和与张量差值检验（`daoli-seed` `05` 扩展） | `定` 产出有理代数等式/不等式证项；`⊥` 产出精确联合分布反例矩阵 | 同上，越出有理切片的连续 $\log$/KL-DPI 诚实标 `缺` 并导引至 `归图` |

#### 维度 5：证明 × 执行 × 写史 × 叙事四合一于同一源介质 `[架构设计]`

- **Lean 4 的结构性痛点：** Lean 4 虽有强大的元编程与 `IO` 执行能力，但仍呈三层割裂：(1) 证明靠 tactic DSL；(2) 可执行系统与证明项分离编译，且不自带“逐字信息态演化轨迹”；(3) 史学记录与人类思想叙事只能写在外部 Markdown/PDF 里，文字与形式证明一旦分离便立刻开始漂移。
- **「文 4.0」的实质超越：**
  - **一源三投影，永不漂移：** 同一篇无括号「文 4.0」篇章，静态 `理 S1` 轨道由三极核签发零公理 `"DCERT\x02"`，动态 `用/运` 轨道经 `Wen4-ANF` 编译为零导入图灵完备 `wasm32`，历史叙事轨道 `史/叙` 自动导出带因果前驱哈希的事件账本与逐字开放无损 **`FullGlyphDelta`** 信息流（见第三章与 Track 4）；
  - **文即活系统：** 写下的既是一篇人类可读的古典论说/史传，又是经过机器核验的定理体系，还是能直接运行的程序和可时间旅行的实时信息流显微镜。

### 1.2 诚实边界：Lean / Mathlib 不可替代之处与 `归图` 桥接契约 `[永久硬界]` + `[已测机制]`

绝不吹牛、绝不试图在「文 4.0」内重造一个 Mathlib：

| 维度 | Lean 4 + Mathlib 的持久优势 | 「文 4.0」的诚实定位与应对策略 |
| :--- | :--- | :--- |
| **庞大经典连续数学库** | 20 万+ 经过社区长期打磨的实复分析（`ℝ`/`ℂ`）、勒贝格测度、泛函分析、算子代数（CPTP Kraus 通道）、实数 KL-DPI、矩阵集中不等式、代数几何与同调代数定理（含本仓 `106` 个 Mathlib 扩展域） | **不重造轮子，走 `归图` 桥接。** 这些连续与经典公理域天然越出 Wall-3 零公理构造核心（需要 `Classical.choice` / `propext` / `Quot.sound`），一律通过 `wen/spec/guitu_registry.json`（`schema_version: "wen9_guitu_registry_v1"`）以显式 `PathB_DomainStub` 隔离对接宿主 Lean 4 |
| **通用重型交互式 tactic 生态** | `aesop`、`ring`、`linarith`、`nlinarith`、`positivity`、`grind`、`Mathlib` 巨型类型类推理网，适合探索开放前沿纯数学猜想 | 「文 4.0」主攻母结构与 `F0–F5` 确定性碎片；对超出 `F0–F5` 的通用纯数学大证明，通过冻结微核 `op 2`/`op 6` 导出标准 `0`-ax Lean 4 文件，无缝交由宿主 Lean 4 生态继续深化或建 `↔` 双向桥 |
| **形式系统固有硬界** | 两者共同受制于哥德尔不完备定理、停机问题与休谟律义鸿沟 | 「文 4.0」把 **`验 ⊭`**、**`独 ⊭`**、**Wall-4 `E-WALL4-STRATA`** 显式焊进编译器与证书格式，宁可诚实返回 **`缺`**，绝不伪造确定性 |

**`归图`（`wen/spec/guitu_registry.json`）无缝桥接契约（已有实仓基线 `[已测]` → 接入 Wen 4.0 `[架构设计]`）：**

1. **严格登记字段（100% 沿用现行 `wen9_guitu_registry_v1` 契约）：** 每一个越出 Wall-3 `Init_0ax` 的外部 Mathlib 概念（现已登记 `OperationalSpace_KL_DPI`、`QuantumOperator_KrausChannel`、`StatLearning_FiniteWidthNTK`、`CatClosure_SheafGluing` 等 `[已测]`），必须具备：
   - `symbol`、`stratum`、`host_lean_only: true`
   - `lean_file` 与 `lean_theorems`（精确指向宿主 Lean 4 仓内已证定理）
   - `axioms_added`（诚实公开引入的经典公理，如 `Classical.choice` / `propext` / `Quot.sound`）
   - `why_outside_wall3`（说明为何越出有限构造核）
   - `countermodel_id`（配套反模型见证：一旦去掉某前提该定理即破）
2. **Wen 4.0 无括号声明形式 `[架构设计]`：**
   - 取代旧版 `归图 OperationalSpace_KL_DPI : Type 0 曰 域桩("...")。` 的冒号与括号，改为纯无括号声明：
     ```text
     归图 运空散度单调，隶理，寄宿主，验于 运空散度单调桩。
     ```
   - `daoli-wen4-goal` 在解码阶段直接校验 `guitu_registry.json`；缺失登记或空锚点静态触发 `E-GUITU-MISSING` / `E-GUITU-UNANCHORED`（复用现有 `daoli-goal/src/lib.rs` L36–48 语义 `[已测]`）；
   - **零泄漏铁律：** `host_lean_only: true` 的 `归图` 域桩永远只作为透明接口占位参与宿主 Lean 4 联合装配，绝不向 `S1` 零公理核心注入任何隐藏 `axiom`；由三极核 `op 2`/`op 6` 导出的 Lean 4 代码在无 `归图` 时始终满足 `#print axioms == []`。

---

## 二、彻底替代西方骨架 `Wen 3.0` 的端到端编译与 `daoli-kernel v2` 验证架构

### 2.1 端到端分层架构总览 `[架构设计]`

```mermaid
flowchart TD
    SRC["纯无括号「文 4.0」单一源码（证明·计算·写史·叙事同源）"]

    FRONT["统一无括号前端 L1：词法 + 句读分节 + 槽位纤维分发 + 无损 FullGlyphDelta 流"]

    SRC --> FRONT

    subgraph T_PROOF["轨道 A：理 S1 停机证明流（Total-Only · 清晰 LCF 分离）"]
        GOAL["独立目标解码器 daoli-wen4-goal（no_std · 零 elab 依赖 · 直连 v2）"]
        ELAB["无括号细化器 daoli-wen4-elab（非 TCB · 五习语下编 + LCF 策略）"]
        SEED["daoli-seed 05（非 TCB 预言机 · F0-F5 · 分/覆/混·并 精确 BigRat）"]
        REPLAY["0-TCB 独立重放器 wen_witness_replay.py（纯 Python Fraction · 清晰可审计）"]
    end

    subgraph T_REFEREE["演进式三极异构裁判底座 daoli-kernel v2（零公理可靠 · 历史 v1.1 留作对照）"]
        K_RUST["极 A：Rust daoli-kernel v2（no_std · 0 unsafe · 原生 05 / 四壁 / 运隔离 / 开放纤维头）"]
        K_WEN["极 B：自举 wen4-kernel.wasm（纯无括号 Wen 4.0 编写 · 0 导入 · 0 浮点）"]
        K_LEAN["极 C：原生 Lean 4.30.0-rc2（op 2/6 导出重放 · 0 axioms + 归图接 Mathlib）"]
    end

    subgraph T_EXEC["轨道 B：用/运 图灵完备执行流"]
        ERASE["「一动」类型相关性擦除 + 停机/非停机分轨（擦除 Prop/Type 但保留 FW2 污点账本）"]
        ANF["Wen4-ANF + 闭包提升 + 尾调用优化"]
        WASM["自举 wen4-stage2 == stage3 编译器（产出 0-import 0-float wasm32）"]
    end

    subgraph T_HIST["轨道 C：史/叙 账本与实时全量无损信息流"]
        LEDGER["不可篡改事件账本 + 退场快照 + 开放结构化 FullGlyphDelta（ΔΦ·Δ信·Δ变·Δ子）"]
    end

    FRONT --> GOAL
    FRONT --> ELAB
    FRONT --> ERASE
    FRONT --> LEDGER

    ELAB <-->|"请求证明重建 / 秒级反例"| SEED
    SEED -->|"精确反例与模型见证"| REPLAY

    GOAL -->|".goal.dcert2"| K_RUST
    GOAL -->|".goal.dcert2"| K_WEN
    ELAB -->|"DCERT v2"| K_RUST
    ELAB -->|"DCERT v2"| K_WEN
    K_RUST -->|"op 2/6 导出 0-ax Lean"| K_LEAN
    K_WEN -->|"op 2/6 字节一致导出"| K_LEAN

    ERASE --> ANF --> WASM
    WASM -.->|"编译自举"| K_WEN
```

### 2.2 演进式三极裁判底座 `daoli-kernel v2` 与 LCF 可审计边界 `[架构设计]`

「文 4.0」坚持 **LCF 可信计算基分离（细化器与求解器永远不被信任，裁判核必须逻辑极简、清晰可审计）**，但**彻底抛弃“旧 `v1.1` 二进制一字节都不能动”的教条手铐**：

1. **为什么演进 `daoli-kernel v2`（而不是拿畸形补丁迁就旧 `v1.1`）：**
   - 旧 `daoli-kernel v1.1`（`178,251 B`，SHA-256 `18a4c306...`，`"DCERT\x01"`）在 `v1.0` 阶段已经出色完成了历史使命，继续作为**历史回归基线**保留；
   - 为了迁就旧 `v1.1` 的线缆格式，不得不发明 `sealToKernelTaint` 妥协降维、强行把 `运` 与无体 `愿` 塞进旁路、`DoubleKernel` `15` 项卡死在旧预算瓶颈等扭曲绕路；
   - **`daoli-kernel v2`（`"DCERT\x02"`）堂堂正正原生承载「文 4.0」所需的一等内核能力：**
     1. 完整继承 7 构造子 μCIC、符号 `Level`、严格正性、`Prop` 子单例大消去与 `0`-ax Lean 4 导出；
     2. 原生支持 **4-bit 四壁外护栏幂集半格 `WallTaint`（`{S2, S3, U, Eff}`，纯 `理 = ∅`）** 与显式单向停机屏障（含 `Eff` 项永不可入 `理 S1` 封签与 `0`-ax 导出，仅可经良基秩或定燃料桥升格）；
     3. 原生承载**开放条件纤维头（`PrecondFiber` 签名引用）**与 `退` 历史退场标记，不再需要前端做畸形编码绕路；
     4. 修复旧 `v1.1` 中 `mentions_const_normalized` 性能瓶颈（线性化/记忆化），允许按需设定合理运算预算，不再为凑二进制体积去牺牲算法清晰度或正确性。
   - **唯一准绳：** 内核该多大就多大——只看**逻辑极简、数学纯净、`#![no_std]`、`#![forbid(unsafe_code)]`、零浮点、可读可审计、与极 B / 极 C 100% 一致**，绝不设任何人为字节上限。
2. **三极合议铁律（破除 Ken Thompson 信任盲区）：**
   - 任意 `.dcert2` 与 `.goal.dcert2` 仅当 **极 A（Rust `daoli-kernel v2`）接受 ∧ 极 B（纯无括号 Wen 4.0 自举 `wen4-kernel.wasm`）接受 ∧ 双核 `op 2`/`op 6` 导出之 Lean 源码字节一致且在极 C（Lean `4.30.0-rc2`）以 `0` axioms 通过** 时，方获 `定` 签收；
   - 极 A 与极 B 保持同源同步演进，并通过 `wen4-meta/` 的 Wall-4 `Sort (u+1)` 分层自证与 `K-ATK`/`G-ATK` 全量负向套件锁死正确性。
3. **清晰 LCF TCB 账本（以逻辑极简与可审计为准，取消人为字节/行数红线）：**

| 构件 | 是否在 TCB 内 | 核心质量准绳（无体积/行数枷锁） | 信任理由与独立防护 |
| :--- | :---: | :--- | :--- |
| Rust `daoli-kernel v2`（极 A） | **是（主逻辑 TCB）** | `#![no_std]`、`#![forbid(unsafe_code)]`、零浮点、零外部 crate、逻辑极简可审计 | 原生理解 `"DCERT\x02"`、四壁 `WallTaint` 与 `运` 隔离；保留 `v1.1` 作历史对照 |
| 自举 `wen4-kernel.wasm`（极 B） | **是（异构互验极）** | 纯无括号 Wen 4.0 编写、`0` imports、`0` floats、代码清晰无黑箱 | 与极 A、极 C 三角差分互验 + `wen4-meta/` `Sort (u+1)` 分层自证 |
| 宿主 Lean `4.30.0-rc2`（极 C） | **是（外部独立重放极）** | 外部独立 C++/OCaml 工具链 | 零公理校验（`-DwarningAsError=true` + `#print axioms == []`） |
| 独立目标解码器 `daoli-wen4-goal` | **是（目标忠实性 TCB）** | `#![no_std]`、`#![forbid(unsafe_code)]`、物理零 `elab`/`seed`/`smt` 依赖 | 独立解析声明头、开放条件纤维头与 `归图`，彻底剥离证明体 |
| 独立反例重放器 `wen_witness_replay.py` | **是（反例忠实性 TCB）** | 纯 Python 3.11+ 标准库 `Fraction`、零浮点、零 `assert`、零求解启发式、清晰直白可逐行审计 | 独立重放一切有限反例、环阻见证、有理单纯形与贝叶斯逆推，不玩行数压缩高尔夫 |
| `daoli-wen4-elab` / `daoli-seed` / `daoli-smt` / `wen4-compiler` / 工作台 UI | **否（0 逻辑信任）** | 无 TCB 信任假设 | 证明输出必须全量过三极核；反例输出必须全量过 `wen_witness_replay.py`；编译器输出 `wen4-kernel.wasm` 必须与极 A 100% 差分一致 |

### 2.3 独立无括号目标解码器：`daoli-wen4-goal` `[架构设计]` + `[待实装]`

**为什么必须独立存在：** 如果让 `daoli-wen4-elab` 自己既生成证明、又生成待验证的目标帧 `.goal.dcert`，细化器中的一个 bug（或恶意逻辑）就可以把用户想证的难题 $P$ 悄悄改写成平凡命题 `True`（`固`），然后交给冻结内核验证“完美通过”。`daoli-goal` 的唯一存在价值就是**只读源码的“要证什么”（目标头），闭眼丢弃“怎么证”（证明体），独立签发目标帧**。

#### 2.3.1 Crate 物理隔离契约

- 新建 `wen/crates/daoli-wen4-goal/`（`#![no_std]`，`#![forbid(unsafe_code)]`，零浮点）；
- `Cargo.toml` 依赖白名单：**仅允许** `daoli-kernel` 与只读机械生成常量包 `daoli-spec`；CI 静态审计禁止出现 `daoli-wen4-elab`、`daoli-elab`、`daoli-seed`、`daoli-smt` 或 `std`；
- 目标帧溯源字段升级为 **`goal_origin === "daoli-wen4-goal"`**（迁移过渡期与旧 `"daoli-goal"` 并行可辨，旧版退役后唯一保留 `"daoli-wen4-goal"`）。

#### 2.3.2 无括号目标独立解码四步状态机

由于「文 4.0」彻底去掉了 `()` / `{}` / `:`，目标解码器不能再靠扫描 `:` 到 `证` 之间的括号表达式来提取命题，而采用确定性四步无括号状态机：

1. **词法与分壁/退场头扫描（`lex_wen4.rs`）：**
   - 按汉语句读（`、` `，` `；` `。` `「」`）切分语句；
   - 识别顶层声明起手字：`域`（载域/语境）、`型`（归纳/代数类型）、`定`（定义头）、`律`（定理目标头）、`归图`（Wall-3 外宿主桩）、`退`（显式历史退场标记）、`运`（非停机计算实现 — **目标解码器直接跳过，严禁进入逻辑目标环境**）；
   - **硬剥离原则：** 遇到 `证`、`循步而归`、`分而论之`、`反设遂悖`、`由` 等证明体起手字后，立即进入 `SkipProofBody` 状态直至对应句末收束符（如 `毕。` 或顶层段落边界），证明体中任何 token 零参与目标构造。
2. **槽位纤维互斥消歧（`slot_decode.rs`）：**
   - 直接消费 `spec/slot_fiber_atlas.json` 生成的静态查找表，按“算子所处句法槽位（主载/前提/结论/观镜/量度/覆盖/概率/分案）”唯一确定多义字语义（例如 `如`、`当`、`分`、`并`）；
   - 保持 `FiberContextDisjoint` 不变量：任何一处出现两义冲突或悬空无槽位的裸字，**拒绝猜测**，静态直接返错 `E-WEN4-SLOT-AMBIG`。
3. **无括号前缀/中缀优先级折叠与隐式参数确定性还原（`goal_lower.rs`）：**
   - 「文 4.0」目标头遵循固定、无歧义的句读优先级层级（由松到紧）：`若…则…`（蕴含 `→`）< `或`（析取 `∨`）< `且`（合取 `∧`）< `非`（否定 `¬`）< `等/不逾/属`（关系谓词）< `之/以/于`（领属与算子施用）；
   - 不使用任何启发式搜索或 SMT；对语境块 `境 …` 引入的隐式载域/宇宙参数，按声明字典序做确定性绑定（与 `daoli-wen4-elab` 共享同一 `spec/` 规范序，绝不靠搜索猜）；
   - 同步执行 `FW2` 污点核算与 `归图` 登记表核查：若 `S1` 目标头引用了 `S2/S3/U` 符号、已 `退` 退场符号、或 `用/运` 非停机 `partial` 符号，立即拒收（`E-FW2-TAINT-DROP` / `E-RETIRED-REF` / `E-TOTALITY-LEAK`）。
4. **独立编码 `.goal.dcert2` 与可达锥剪枝：**
   - 调用 `daoli_kernel` v2 编码产出仅包含目标依赖声明头、开放条件纤维头与 `root_id` 类型的 `.goal.dcert2`；
   - 复用并适配现有 `prune_bundle_to_root` 可达锥剪枝（实仓 `素核总纲.wen` 已验证 `12.89x` 剪枝比 `[已测]`），保持证书清晰精炼（不再受旧 `v1.1` `16 MiB` 死上限捆绑）。

#### 2.3.3 抗 `G-ATK` 扩展对抗门禁矩阵 `[待实装]`

| 攻击编号 | 攻击手法 | 预期强制拒收机制 |
| :--- | :--- | :--- |
| **`G-ATK-1..4`**（沿用实仓） | 跨模块互换 `.goal.dcert`、空化结论为 `固`、删减前提、篡改 `goal` 字节或校验和 | 三极核 100% 触发 `E-CERT-ROOT-MISMATCH` / `E-CERT-BAD-CHECKSUM` |
| **`G-ATK-5`**（Wen 4.0 新增） | **槽位歧义注入**：构造双义字句诱使 `elab` 与 `goal` 解析成不同命题 | `daoli-wen4-goal` 静态拒绝 `E-WEN4-SLOT-AMBIG`；即便绕过也必触发 `E-CERT-ROOT-MISMATCH` |
| **`G-ATK-6`**（Wen 4.0 新增） | **伪造 `退` / 偷渡 `运`**：在目标头中混入已退场前提或图灵轨非停机函数 | `daoli-wen4-goal` 静态拒绝 `E-RETIRED-REF` / `E-TOTALITY-LEAK` |
| **`G-ATK-7`**（Wen 4.0 新增） | **无括号断句偷换**：在证明体内部偷偷夹带伪造 `律` 头试图劫持目标根 | `SkipProofBody` 状态机硬隔离证明体，独立根比对 100% 拦下 |

### 2.4 无括号证明细化器：`daoli-wen4-elab` `[架构设计]` + `[待实装]`

`daoli-wen4-elab` 永久驻留 Rust 非 TCB 层（`#![no_std]`、`#![forbid(unsafe_code)]`、零浮点，并编译为 `daoli_wen4_elab_wasm.wasm` 供浏览器离线工作台调用）。它接管并重构现有 `daoli-elab` 的类型推断、单合一（`unify.rs`）、模块图编译（`module_graph.rs`）与 LCF 策略引擎（`tactic.rs`），将纯无括号古典证明语篇确定性下编为 `"DCERT\x01"`。

#### 五大无括号古典证明习语 → 7 构造子 μCIC / `"DCERT\x01"` 下编规约

| 古典证明习语 | 纯无括号「文 4.0」典型句式 | `daoli-wen4-elab` 下编目标（μCIC / `"DCERT\x01"`） | 诚实边界与防偷渡守门 |
| :--- | :--- | :--- | :--- |
| **`循步而归`**<br>（结构归纳 / 良基归迭） | `循数甲而归：零时，…；继时，承前设，得…。` | 查表定位目标类型 `甲` 的归纳消去子 `T.rec.{u}`；自动合成 motive `Lam x => Goal(x)`；将各构造子域与归纳假设绑定到局部 `Ctx`；支持 `Acc.rec` 良基度量归纳（需用户提供下降度量或由 `F3` 自动合成） | 仅允许结构严格递减或已证 `Acc` 良基关系；非良基自调用静态拒收 `E-NON-STRUCTURAL-REC`，严禁混入图灵轨 `循` |
| **`分而论之`**<br>（余积 `分` / 析取 / 构造子分案） | `分乙而论之：若左，则…；若右，则…。` | 依据 `乙` 的类型自动下编为 `Sum.rec` / `Or.rec` / `Ind.casesOn`；逐分支核查目标归约与完备性 | 若漏写分支或分支条件未覆盖全空间，`daoli-wen4-elab` 立即调用 `daoli-seed` `F2` 生成**缺失分支的精确反例见证**反馈给作者 |
| **`反设遂悖`**<br>（归谬 / 否定引入） | `反设丙，由…遂得悖。` | 当待证目标为 `¬丙`（即 `丙 → 悖`）时，下编为 `Lam h : 丙 => proof_of_False`；当待证目标为肯定命题 `丙` 且语境中存在可判定见证 `hDec : Dec 丙` 时，下编为 `Dec.rec` 排中分案并由 `False.elim` 消去 `¬丙` 支 | **零公理铁律：** 当目标是肯定命题 `丙` 且语境**无** `Dec 丙` 时，严禁偷偷注入 `Classical.byContradiction`！静态报 `E-WALL3-NO-DEC-DNE`，提示补证 `Dec` 或经 `归图` 移交宿主 Lean |
| **`由…得…`**<br>（正向链式推演 / 等式代换） | `由甲、乙，得丙；承丙，易丁为戊，遂得己。` | 编译为线性 `Let` 绑定链 + 隐式参数/语境载体自动回填（双向类型推断 + 局部单合一）；`易…为…` 自动合成 `@eq_subst` / `@eq_trans` / `@eq_symm` 应用树 | 每一步中间推导类型实时记录到 `StepTrace`，与 Track 4 逐字信息流同步；无未解元变量残留方可进入编码 |
| **`升格而述`**<br>（Wall-4 分层元证明） | `升格而述：于高阶观低核，证其污点不降。` | 自动为对象语言声明引入显式宇宙参数 `u`，并将元定理放置于 `Level::Succ(Param(u))`；自动对对象层编码项做层级偏移对齐 | 编译期强制运行 `E-WALL4-STRATA` 门禁：任何 `target_level >= meta_level` 的同层/逆层自指陈述静态直接拒收 |

**LCF 预言机闭环（`daoli-wen4-elab` × `daoli-seed` `F0–F5`）：**
- 当证明中出现 `算得`、`验得` 或需要自动化解有限商/耗散/覆盖/概率子目标时，`daoli-wen4-elab` 将当前归一化子目标序列化发给 `daoli-seed` `05`；
- 若 `daoli-seed` 返回 **`定`**：必须附带**有限构造证迹（proof trace）**（例如有限枚举分支表、单纯形 Farkas 乘子、有理代数归一化等式链），由 `daoli-wen4-elab` 重建为原始 μCIC 证明项塞入 `"DCERT\x01"`，再交三极核验真——**内核对 `daoli-seed` 的信任度严格为 `0`**；
- 若 `daoli-seed` 返回 **`⊥`**：立刻终止证明搜索，直接将反例见证返回给用户与 `wen_witness_replay.py` 独立重放；
- 若 `daoli-seed` 返回 **`缺`**（超出有限/有理边界）：如实保留为未闭目标孔（`缺`），提示人工补充 `循步而归` / 引理或经 `归图` 对接 Lean/Mathlib。

### 2.5 `daoli-seed` (`05`) + `daoli_seed_wasm.wasm` + 清晰无枷锁 `0`-TCB 重放器升级 `[架构设计]` + `[待实装]`

基于 `v1.0` `main` 已收敛的 `04c-first-principles` 实仓基线（`daoli_seed_wasm.wasm` = `277,600 B`，`9` 模块 `6,978` LOC，`11/11` `cargo test`，`wen_witness_replay.py` = `197` LOC，`SeedMachineSoundness.lean` = `3,048` 行 / `72` 定理 / `0` 公理 `[已测]`），`05` 升级精确锁定四项任务：

1. **典范升级（`crates/daoli-seed/src/canon.rs`）：**
   - `CANON_VERSION = "05-wen4-first-principles"`（与 Track 1 及 `wen/spec/wen4_canon_05.json` 共享单一真源）；
   - 纳入 `05` 完整算子正典与开放条件纤维 `PrecondFiber` DAG：**`分`**（余积直和）、**`覆`**（多片覆盖图册与全纯环阻）、**`混`**（有理概率单形分布）、**`并`**（独立张量积；同步退役 `Wen 3.0` 证明策略旧词 `并证` 改为 `合证`，杜绝与耦合 `合` 冲突，与 Track 2 对齐）、**`极`**（有界不动点）、**`映`**（显式态射）、**`述`**（分层元陈述）、**`闭`**（`闭蕴`，闭商不变量）、**`域`**（载域）；
   - **零故事词红线：** 保持 `daoli-seed` 与 `wen_witness_replay.py` 源码中**绝对零故事词**（绝不硬编码特定案例名词），一切求解只认通用代数/图论/有理单纯形 IR。
2. **求解器 `F0–F5` 与无损 `FullGlyphDelta` 升级（`crates/daoli-seed/src/solver.rs` + 新增 `prob.rs` / `atlas.rs` / `sealed_slab.rs`）：**
   - **`F2`（`分` + `覆`）：** 将 `04c` 中仅支持二元 `Eq/Neq` 的 `AtlasEdgeIR` 扩展为通用有限纤维丛重叠转移表 `OverlapTransferIR`（任意有限纤维上的允许转移双射/关系），用确定性 DFS/约束传播在有界步数内要么构造全局截面（`定` + 构造见证），要么提取最小不可粘合环路（`悖` + Čech 环阻见证）；同时新增 `SumIR` 支持 `分` 余积的互斥标签检查与分案反例提取；
   - **`F5`（`混·并` 精确有理概率切片与古典有理贝叶斯逆推，零浮点）：**
     - 纯用既有 `bigrat.rs`（`BigRat` 任意精度有理数，零 `f32`/`f64`）表达有限支撑概率分布 $\mu : X \to \mathbb{Q}_{\ge 0}$，验证非负性 $\mu(x) \ge 0$ 与归一性 $\sum_{x \in X} \mu(x) = 1$；
     - 精确计算边缘分布、独立张量积（`并`）、总变差距离 $\mathrm{TV}(\mu, \nu) \in \mathbb{Q}_{\ge 0}$、`ε`-商近似闭合检验、有限态有理超鞅检验与经典有理贝叶斯逆推（`ratBayesRecover`，Petz 通道对角特例，对应 `Dao.Analysis.RationalStochasticSlice`）；
     - **诚实有理边界：** 对于涉及超越函数 $\ln / \log$ 的连续 KL 散度、非交换量子 CPTP 恢复界或大维连续分布，绝不用浮点近似糊弄，越界则诚实返回 `缺` 并导引至 `归图`。
   - **开放无损结构化 `FullGlyphDelta`：** 每个字产出的跃迁直接作为完整结构化对象记录 `ΔΦ / Δ信 / Δ变 / Δ子`，**彻底废除任何 2 字节 / `u16` 位图压缩**，确保对信息、变化与 `子` 的零漏捕。
3. **WASM 工程质量红线（取消人为字节上限）：** 升级后 `daoli_seed_wasm.wasm` 须继续严守 `0` imports、`0` floats（WASM 字节码扫描验证零 `f32`/`f64` 指令）、`#![no_std]`、`#![forbid(unsafe_code)]` 与确定性步数终止保护；**不设任何人为 KiB 体积天花板**，一切以数学完整与无损捕捉优先。
4. **清晰可审计 `0`-TCB 重放器升级（`wen/referee-py/wen_witness_replay.py`）：**
   - **取消 `< 200` / `≤ 195` LOC 人为行数红线：** 不为了凑行数去把可读逻辑挤成晦涩单行压缩码；
   - 以清晰、直白、零启发式、纯 `fractions.Fraction` 的结构化函数支持 `05` 全部新见证：
     1. `sum_tag` / `sum_val`（校验 `分` 余积标签互斥与对应分支求值）；
     2. `cycle_holonomy`（校验 `覆` 环阻见证：逐边查转移表，确认首尾绕环一圈后状态不等 $s_{\text{end}} \neq s_{\text{start}}$）；
     3. `simplex` / `bayes_recover`（校验 `混·并` 单纯形、张量积差值与有理贝叶斯细致平衡）；
   - 保持零 `float`、零 `assert`、零外部依赖、零本机用户目录绝对路径、`-B -O` 安全、`python3 -B -O wen/bridge/test_seed_bridge_and_replayer.py` 全绿，并同步扩展 `wen/proofs/SeedMachineSoundness.lean` 与 `wen/proofs/Wen4TraceSoundness.lean`。

---

## 三、图灵完备执行轨与全量自举（含“写自己”三层闭环）

### 3.1 单一无括号前端的三轨投影与安全分轨机制 `[架构设计]`

要同时实现“比 Lean 更好的证明机”、“图灵完备编程语言”和“写史、叙事、实时捕捉信息流”，最危险的架构错误是**把非停机计算混进逻辑内核（立即摧毁一致性，推导出 `悖`）**，或**把证明语言和编程语言裂成两套语法（退回 `Wen 3.0` 的双面割裂）**。

「文 4.0」采用**单一无括号古典前端 +「一动」类型相关性擦除 + 单向停机屏障**解决这一根本张力：

```text
                       纯无括号「文 4.0」单一源码 (算子流 g_1, g_2, ..., g_n)
                                             │
                 ┌───────────────────────────┼───────────────────────────┐
                 ▼                           ▼                           ▼
      【轨道 A · 理 S1 (Total)】   【轨道 B · 用/运 (Turing)】   【轨道 C · 史/叙 (Ledger)】
      · 仅许 循步而归 / 极 / 良基   · 开放 循 (无界尾递归/μ-算子)  · 保留全部叙事语篇与时间序
      · 禁止一切 partial / IO       · 开放 bytes/vec/闭包/整数     · 不可篡改因果哈希链 + 退 归档
      · 产出 "DCERT\x01" 过三极核   · 经「一动」擦除 Prop/Type     · 实时发出 GlyphTransition Δ_k
                 │                 · 擦除前将 FW2 污点记入 Ledger  · 零逻辑权限，零热点开销
                 │                 · 编成 0-import wasm32
                 └─────── 单向安全抽取 ──────► (已证停机函数与不变式零成本汇入轨道 B)
                       ◄─── 严禁回流 ───✕ (轨道 B 之 循/partial 绝不可入轨道 A: E-TOTALITY-LEAK)
```

#### 三项核心机制细则

1. **「一动」类型相关性擦除与污点守恒（继承并无括号化 `wen-compiler/taint_anf.wen` `[已测基线]`）：**
   - 当一条函数声明同时带有逻辑前提（如“给定 `甲` 满足不变量 `护`”）与计算载体（如“返回新状态 `乙`”）时，编译器先在 `理 S1` 轨验证逻辑前提与证明项；
   - 进入 `用/运` 编译轨时，所有 `Sort _` 类型参数与 `命`（`Prop`）证明项被完全擦除为运行期零字节开销；
   - **擦除不洗白污点（已由 `wen-meta/擦除保义.wen` `29` 条元定理自证 `[已证]`）：** 在擦除任何证明参数之前，必须先将其承载的 FW2 `OfferSet` 并入当前函数的 `Ledger`，杜绝“把带 `S2/S3` 污点的前提藏在被擦除的证明参数里偷渡”的漏洞。
2. **图灵完备性的严格充要构造（零浮点、零外部导入的 `wasm32`）：**
   - 「文 4.0」执行轨通过四个纯无括号原语构成严格图灵完备计算模型：
     1. **一般无界递归 / 循环算子 `循`**：在无括号句法下写为 `循 … 至 … 则止，否则易 … 复循。`，下编为 `Wen4-ANF` 尾调用闭包与 WASM `return_call`（`op 4` tail-call profile）或状态机循环（`op 1` MVP profile），等价于克林 $\mu$-算子；
     2. **代数数据类型 `型` 与模式分派 `配`**：任意递归树、列表、哈希 BST（如 `wen-kernel/check.wen` 里的 `EnvMap`）的无括号原生表达；
     3. **一等闭包与词法捕获**：自动闭包提升（closure conversion）为顶层 `Workers` 表；
     4. **线性内存与字节/向量原语**（`字列` / `序阵` / `定整` 对应 `bytes.*` / `vec.*` / `i64/i32`）：全零浮点，保证跨平台比特级确定性，足以编写自举编译器与 μCIC 微核本身。
3. **一源三轨示意（纯无括号「文 4.0」概念示例 `[架构设计]`，精确句法细节与 Track 2 对齐）：**
   ```text
   史记 耗散储界初立，纪元二零二六，隶验不越理。

   域 器者，有储、有耗、有补，皆自然数。
   定 步进，承旧器与新器，谓旧储益旧补，不逾旧耗则竭，余为新储。
   律 断补必竭，若历步补皆为零，耗皆逾零，则无永存之轨。
     证 循旧储而归：零时，耗逾零而补为零，反设遂悖；
       继时，由步进得新储减于旧储，承前设，遂得悖。毕。

   运 算器历步，承初储、定耗，循步扣耗，至储不及耗则止，返所历步数。
   ```
   - **轨道 A（`理 S1`）：** `daoli-wen4-goal` 跳过 `史记`、`证 … 毕。` 与 `运 …`，独立锁定 `律 断补必竭` 目标帧；`daoli-wen4-elab` 将 `循旧储而归` 与 `反设遂悖` 编成 `"DCERT\x01"` 送入三极核签收并导出 `0`-ax Lean 4；
   - **轨道 B（`用/运`）：** `wen4-compiler` 擦除 `律` 之证明体，将 `运 算器历步` 编为零导入 `wasm32`（同时保留 `律 断补必竭` 的静态终止界元数据供调试/文档索引）；
   - **轨道 C（`史/叙`）：** 自动登记 `史记` 不可篡改事件头，并在工作台中逐字输出 `域→定→律→证→运` 全过程的信息态跃迁 $\Delta_k$。

### 3.2 “写自己”的三层闭环（拒绝循环论证的真自举）`[架构设计]`

「文 4.0」兑现“写自己”绝不是“用自己的二进制给自己发安全证书”的循环把戏，而是拆分为三个互相校验、各守边界的严密闭环：

| 自举闭环 | 回答的问题 | 自写源码范围（100% 纯无括号 Wen 4.0） | 打破循环的外部硬锚 | 硬性通过判据 |
| :--- | :--- | :--- | :--- | :--- |
| **闭环 1：工具链写自己**<br>（编译器自举不动点） | 「文 4.0」能否不借西方语法写出编译自身为机器码的图灵完备编译器？ | `wen4-compiler/`（`7` 个核心模块：词法、句法、解析、污点擦除、执时、码发、总枢） | 过渡期由冻结 `wen-stage2.wasm`（`112,967 B`）或 Rust `daoli-stage0` 产 `stage1` | **`wen4-stage2.wasm == wen4-stage3.wasm`** 比特级 SHA-256 精确一致，`0` imports、`0` floats |
| **闭环 2：裁判写自己**<br>（异构三角微核自举） | 「文 4.0」能否写出验证自身全部定理的极小可信检查核，且无 Ken Thompson 后门？ | `wen4-kernel/`（`9` 个核心模块：层阶、污点、项树、散列、环境、核验、证书、导码、核枢） | 独立 Rust 工具链编译的 **`daoli-kernel v2`** × 独立 C++/OCaml **Lean `4.30.0-rc2`**（保留 `v1.1` 作历史对照） | `wen4-kernel.wasm` 由 `wen4-stage2.wasm` 现场编出，与极 A 在全量语料及 `K-ATK-1..15` / `G-ATK-1..7` 上 100% 同裁决，与极 C 零公理重放一致 |
| **闭环 3：元理与世界观写自己**<br>（Wall-4 分层自证 + 全图自述） | 「文 4.0」能否在自身内部形式证明自己的微核不变量、四律公理系与种机健全性？ | `wen4-meta/`（`6` 模块 `Sort (u+1)` 自证）、`wen4-li/`（四律 + 收四柱 + `文理执核`）、`wen4-seed-spec/`（种机健全性自述） | **Wall-4 纵向宇宙升阶**（`Sort (u+1)` 证 `Sort u`，禁同层自证 `Con(T)`）× Lean `0`-ax **`↔` 双向等价桥** | 全量过闭环 2 三极核 + Lean `4.30.0-rc2` `#print axioms == []` + 逆层测试 100% 触发 `E-WALL4-STRATA` |

### 3.3 全仓迁移清单、依赖拓扑与彻底退役 `Wen 3.0` 路线图 `[待实装]`

#### 3.3.1 存量模块精确盘点与 Wen 4.0 映射清单

下表所有存量文件数与行号均核自 `v1.0` `main @ fa8c2bd44c` `[已测]`：

| 现行路径 / 构件 | 存量规模 `[已测]` | 现存西方骨架特征 | Wen 4.0 迁移目标 | 直接上游依赖 | 退役条件 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `wen/spec/` + `daoli-spec` | SSOT JSON（`wen_atoms`, `slot_fiber_atlas`, `guitu_registry`） | 缺 `05` 算子（`分/覆/混/并`）与无括号句读表 | `spec/` v4.0 SSOT（单一机械真源 + `--check` 零漂移） | 无（L0 根） | 同步升级，零重复硬编码 |
| `wen/crates/daoli-goal/` | `8` `.rs` / `4,989` LOC | 绑定 Wen 3.0 `:` / `()` / `.{u}` 词法 | 新建 `crates/daoli-wen4-goal/`（`#![no_std]`，零 `elab` 依赖，直连 `daoli-kernel v2`，`goal_origin="daoli-wen4-goal"`） | `daoli-kernel v2`、`daoli-spec` | `wen4-*` 全切 `daoli-wen4-goal` 后旧 `daoli-goal` 退入 `history/` |
| `wen/crates/daoli-elab/` | Tri-surface + LCF 细化器 | 含三套旧表层与括号解析器 | 新建 `crates/daoli-wen4-elab/`（无括号五习语 + `F0–F5` LCF 桥，直连 `daoli-kernel v2`） | `daoli-kernel v2`、`daoli-spec`、`daoli-seed` | 覆盖全部旧定理复验后旧前端解析器退场 |
| `wen/crates/daoli-seed/` + `wen_witness_replay.py` | `9` `.rs` / `6,978` LOC（`277,600 B` WASM）+ `197` LOC Py + `3,048` 行 Lean | `04c` 仅含 `14` 原子与二元 `s2_edges`，缺 `分/覆/混·并` | 升级为 `05` 典范 + `FullGlyphDelta` + `mod sealed_slab` + `F0–F5` 精确 `BigRat` 求解器 + 清晰无行数枷锁 `wen_witness_replay.py` + `SeedMachineSoundness.lean` 扩证 | `spec/` v4.0 | 保持 `0` 浮点、`0` 故事词、`0` 隐蔽位压缩与全量重放全绿 |
| `wen/wen-li/` | `6` 证明 `.wen`（`2,348` LOC：`文理四律` `612`、`文理七子` `246`、`文理名树` `638`、`文理合阻` `407`、`文理多纤` `288`、`文理总纲` `157`）+ `文理执核.wen`（`7,818 B` WASM） | `.{u,v}`, `{C:Type u}`, `@Exists`, `⟨,⟩`, 括号嵌套 | 迁移为纯无括号 `wen4-li/`（同样 6 证明模块 + `文理执核`），保持 `146` 源码律 / `222` 导出 `0`-ax 定理 100% 覆盖与 `↔` 桥 | `daoli-wen4-goal`、`daoli-wen4-elab`、三极核、`wen4-compiler`（执核） | `6/6` 双核字节一致 + `37/37` 篡改全拦 + `文理执核` WASM 6/6 + 7/7 案例全绿 |
| `wen/wen-meta/` | `6` 元理论 `.wen`（`3,272` LOC：`层次代数` `510`、`污点不干涉` `514`、`受限可靠` `413`、`擦除保义` `436`、`文核规约` `609`、`解码归约规约` `790`） | Lean 风格括号与显式宇宙下标 | 迁移为纯无括号 `wen4-meta/`（用 `升格而述` 重写全部 `298` 源码 `律` / `293` 导出 `0`-ax 定理） | `daoli-wen4-goal`、`daoli-wen4-elab`、三极核 | `6/6` Wall-4 自证过三极核 + `E-WALL4-STRATA` 负向全拦 + `6/6` 双核篡改全拦 |
| `SeedMachine` 规约自述 | 现仅在 Lean `proofs/SeedMachineSoundness.lean`（`3,048` 行 / `72` 定理） | 尚未在「文」内以无括号自述 | 新增纯无括号 `wen4-seed-spec/`，在「文 4.0」内形式自述种机核心健全性并与 `SeedMachineSoundness.lean` 建 `0`-ax `↔` 桥 | `daoli-wen4-elab`、`daoli-seed` `05` | 全部核心健全性定理建立 `0`-ax `↔` 双向桥 |
| `wen/wen-compiler/` | `7` `.wen`（`2,482` LOC：`syntax` `34`、`main` `50`、`lexer` `184`、`wasm_emit` `340`、`parser` `386`、`runtime` `414`、`taint_anf` `1,074`） | 重度 C/ML 括号、`;`、`->`、`=>`、ASCII 标识符 | 迁移为纯无括号 `wen4-compiler/`（`句法`、`词法`、`解析`、`污点擦除`、`执时`、`码发`、`总枢`），开放 `循` 与 `史/叙` 旁路元数据发射 | 过渡 seed（`wen-stage2.wasm` 或 `daoli-stage0`）+ `spec/` v4.0 | **`wen4-stage2.wasm == wen4-stage3.wasm`** 比特级精确不动点、`0` imports、`0` floats |
| `wen/wen-kernel/` | `9` `.wen`（`4,933` LOC：`sha256` `184`、`main` `240`、`taint` `309`、`term` `386`、`level` `537`、`lean_export` `601`、`dcert` `692`、`env` `788`、`check` `1,196`） | 重度 C/ML 括号、`;`、`->`、`=>`、ASCII 标识符 | 迁移为纯无括号 `wen4-kernel/`（实现与 `daoli-kernel v2` 等价之极小核：`散列`、`污点`、`项树`、`层阶`、`环境`、`核验`、`证书`、`导码`、`核枢`） | `wen4-compiler/`（`wen4-stage2.wasm`）、`daoli-kernel v2` | 编出零导入 `wen4-kernel.wasm`，与 Rust `daoli-kernel v2` 全量差分 100% 一致 |
| 历史收束目录（`wen-core/`, `wen-becoming/`, `wen-ideal/`） | 四柱生成核 `15` 文件 + 逐条镜像 `373` 定理 + MDL 压缩与 `6` 短篇 | `Wen 3.0` 语法 | 按 `AGENTS.md` 规则 4 做减法折叠：保留 `wen4-core/`（45 母律无括号版）+ `wen4-ideal/` 零噪声篇章迁移，逐条冗余旧稿经 `wen4-li/` 收四柱与 `↔` 桥确认覆盖后归档入 `history/` | `wen4-li/`、`wen4-meta/` | `0` 覆盖缺口、全量 `↔` 桥无退化后旧目录归档（绝不 `git prune`） |

#### 3.3.2 严格依赖拓扑 DAG `[架构设计]`

```mermaid
flowchart LR
    PA["Phase A：spec v4.0 + daoli-kernel v2 + daoli-wen4-goal + daoli-wen4-elab"]
    PB["Phase B：daoli-seed 05 (FullGlyphDelta + F0-F5) + 清晰 0-TCB 重放器 + Lean 扩证"]
    PC["Phase C：逻辑层无括号迁移（wen4-li + wen4-meta + SeedMachine 自述）"]
    PD["Phase D：编译器无括号自举（wen4-compiler stage2 == stage3）"]
    PE["Phase E：自举微核无括号迁移（wen4-kernel.wasm × daoli-kernel v2 三极差分）"]
    PF["Phase F：0 西方骨架门禁 + 退役 Wen 3.0 至 history + 全量封印"]

    PA --> PB
    PA --> PC
    PB --> PC
    PA --> PD
    PD --> PE
    PC --> PE
    PE --> PF
```

#### 3.3.3 六阶段推进顺序与硬性退出门禁（Exit Gates）`[待实装]`

| 阶段 | 执行顺序与核心工程动作 | 必须全部绿灯的退出门禁（Exit Gates） |
| :---: | :--- | :--- |
| **Phase A** | 冻结 `spec/` v4.0 SSOT（含 `05` 算子与无括号文法）；演进原生 **`daoli-kernel v2`**（`"DCERT\x02"`、四壁外护栏与 `运` 隔离、开放条件纤维头）；实现直连 `v2` 的独立 `#![no_std]` `daoli-wen4-goal` 与 `daoli-wen4-elab`（五大古典习语下编 + 无括号 `归图` 解析） | 1. `daoli_spec_gen.py --check` `0` 碰撞；<br>2. `daoli-kernel v2` `#![no_std]`、`0` `unsafe`、`0` 浮点、逻辑极简可审计；<br>3. `daoli-wen4-goal/Cargo.toml` 审计 `0` `elab`/`seed`/`smt` 依赖，且 `G-ATK-1..7` 100% 拒绝；<br>4. 五习语微语料（含 `E-WALL3-NO-DEC-DNE`、`E-WALL4-STRATA`、`E-TOTALITY-LEAK` 负向用例）全量通过 `daoli-kernel v2` 与 `0`-ax Lean 导出 |
| **Phase B** | `daoli-seed` 升级 `05`（`mod sealed_slab` 差分即执行 + 开放无损 `FullGlyphDelta` + `PrecondFiber` DAG + `ZiRippleEngine` + `分/覆/混·并` 精确 `BigRat` `F0–F5`）；升级清晰无行数枷锁的 `wen_witness_replay.py`；扩展 `SeedMachineSoundness.lean` | 1. `daoli_seed_wasm.wasm` `0` imports、`0` floats、`0` 故事词、`0` 固定位压缩简化；<br>2. 完整捕捉探针（`P-SILENT-WRITE` / `P-FRAME-LEAK` / `P-ZIP-RIPPLE` / `P-ORTHO-DOMAIN`）全绿；<br>3. `python3 -B -O wen/bridge/test_seed_bridge_and_replayer.py` 全绿；<br>4. `SeedMachineSoundness.lean` 与 `Wen4TraceSoundness.lean` 保持 `import Init` `0` axioms |
| **Phase C** | 将 `wen-li/`（`6` 证明模块）、`wen-meta/`（`6` Wall-4 元理论模块）与 `SeedMachine` 核心规约重写为纯无括号 Wen 4.0（并行保留旧目录作逐定理回归对照） | 1. `wen4-li` `146` 源码律 / `222` 导出定理、`wen4-meta` `298` 源码律 / `293` 导出定理全部 `goal_origin === "daoli-wen4-goal"`、`S1` 洁净；<br>2. `daoli-kernel v2` 校验 + Lean `4.30.0-rc2` `#print axioms == []`；<br>3. 全部 `↔` 双向等价桥回归 100% 绿灯 |
| **Phase D** | **编译器两步过渡自举（关键风险控制）：**<br>① 先给现有 `wen-compiler`（或 Rust `daoli-stage0`）加一个一次性无括号 Wen 4.0 前端桥，编出 `wen4-stage1.wasm`；<br>② 用纯无括号 Wen 4.0 重写全部 `7` 个编译器模块为 `wen4-compiler/`，依次跑 **`wen4-stage1` 编自己 → `wen4-stage2.wasm`**、**`wen4-stage2` 编自己 → `wen4-stage3.wasm`**；<br>③ 同批迁移可执行 `文理执核.wen` 至无括号版并验证其运行结果一致 | 1. **`sha256(wen4-stage2.wasm) == sha256(wen4-stage3.wasm)`**（`bit_exact = true`）；<br>2. `0` imports、`0` floats、`WebAssembly.validate === true`；<br>3. `op 1`（MVP）、`op 2`（ANF 污点审计）、`op 3`（元数据）、`op 4`（tail-call）全量测试通过；<br>4. 擦除污点测试（`S2/S3` 隐藏于被擦除证明参数）100% 保留于 `Ledger` |
| **Phase E** | 将 `wen-kernel/` 全部 `9` 个模块重写为纯无括号 `wen4-kernel/`（对齐 `daoli-kernel v2` 语义），由 `wen4-stage2.wasm` 现场编译出零导入 `wen4-kernel.wasm`；合龙三极裁判（Rust `daoli-kernel v2` × `wen4-kernel.wasm` × Lean `4.30.0-rc2`） | 1. `wen4-kernel.wasm` `0` imports、`0` floats；<br>2. 与 Rust `daoli-kernel v2` 在全量差分套件、`K-ATK-1..15`、`A-1..A-7`、`wen4-li`/`wen4-meta` 与 `2,271+` `lean-dcert-census` 上裁决 100% 一致；<br>3. `op 2`/`op 6` 导出 Lean 4 与极 A 字节一致且 Lean `4.30.0-rc2` `0` axioms 重放全通 |
| **Phase F** | **西方骨架 `Wen 3.0` 正式退役与减法封印：**<br>① 启用全仓活跃 `.wen` 源码静态零西方骨架门禁（零 `{}` / `->` / `=>` / `.{` / `@` / 语句分号 `;`）；<br>② 依 `AGENTS.md` 规则 4、5，将旧 `Wen 3.0` 源码、过渡解析器与 `v1.1` 历史回归基线完整归档至 `history/wen3-archive/`（先建 `refs/salvage/` 备份，绝不执行 `git prune` / `git clean`）；<br>③ 切换 `run_all.mjs` 主干至 Wen 4.0 全链 | 1. 全量内环 `EXACT_LEAN=0 node --no-maglev wen/tests/run_all.mjs --tier inner` 与封印全量 `node --no-maglev wen/tests/run_all.mjs --tier all` 100% 绿灯；<br>2. `python3 -B -O wen/bridge/test_seed_bridge_and_replayer.py` 全绿；<br>3. 全仓活跃代码/测试/文档零本机绝对路径泄漏；<br>4. 三极异构核（Rust `daoli-kernel v2` × `wen4-kernel.wasm` × Lean `4.30.0-rc2`）全量差分与零公理重放 100% 绿灯 |

> **工程踩坑防线（承继 `v1.0` 实测教训 `[已测]`）：**
> 1. Node 23 执行 WASM 回归门禁一律加 **`--no-maglev`**（`node --no-maglev`），防止 Maglev JIT 偶发 WASM 边界退化；
> 2. 独立运行重放器/桥接单测一律使用 `python3 -B -O wen/bridge/test_seed_bridge_and_replayer.py` 或 `python3 -B -O -m unittest discover -s wen/bridge -p test_seed_bridge_and_replayer.py`（避免直接 `-m unittest wen/bridge/...` 触发旧 `wen/bridge/__init__.py` 遗留导入）；
> 3. 所有测试、文档与脚本严格使用仓内相对路径，静态门禁强制 **`0` 处本机用户目录绝对路径泄漏**。

---

## 四、结语：不可逾越的诚实硬界声明 `[永久硬界]`

当上述 Phase A–F 全部走完，「文 4.0」将同时成为**无括号古典算子证明机、零浮点反例显微镜、图灵完备自举系统、与全量无损 `FullGlyphDelta` 活体史/叙介质**，核心逻辑建立在清晰可审计的 **`daoli-kernel v2` × `wen4-kernel.wasm` × Lean `4.30.0-rc2`** 异构三极之上。但在庆祝它超越现有工具的五个实质维度时，必须同时把四条永恒界碑刻在首页：

1. **模世之界（`验 ⊭`）：** 无论 `wen4-stage2 == stage3` 跑通多少次、`2,271+` 项证书与全量门禁多么全绿，有限测试永不构成现实系统的永恒安全证书（`NEVER_CERTIFIED_BY_FINITE_LOGS`）。
2. **律义之界（`独 ⊭`）：** 证明机、图灵执行轨与信息流显微镜全属于形式与工具底座（`理 ⊢` 与 `公 ⇄`）；关于生命与未来敞开的公开价值立场永远留在 [`THEWAY.md`](../../../THEWAY.md)（`向〔生〕 ∅_dyn`），绝不借“比 Lean 更好的证明机”偷渡成定理。
3. **自证之界（Wall-4）：** `wen4-meta/` 永远只在更高宇宙层 `Sort (u+1)` 证明低层 `Sort u` 微核性质，绝不宣称在系统内无外援证明了自身一致性 $\mathrm{Con}(T)$。
4. **计算与连续之界（Wall-3 & 停机不可判定）：** 图灵完备执行轨 `用/运` 的任意 `循` 程序天然不存在通用停机判定器，因此**停机屏障必须永远保持单向**；超出有限构造与精确 `BigRat` 的连续分析领域，继续诚实依托 **`归图`** 桥接 Lean 4 / Mathlib，不造幻觉、不丢精度。
