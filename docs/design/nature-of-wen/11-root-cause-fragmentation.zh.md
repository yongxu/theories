# 根因解剖：为何《文 1》至 Wave 4 反复裂解为互不相通的子系统

> **定位：** Wave 5 独立概念与范畴根因解剖（严格基于仓内源码、形式定理与历史台账；非代码修补清单，亦不读同波次其他文件）。  
> **对照基线：** [`AGENTS.md`](../../../AGENTS.md)、[`dead-ends-and-retractions.zh.md`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)（`DE-01`–`DE-33`）、[`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md)、[`KERNEL-0.zh.md`](../wen-unification/KERNEL-0.zh.md)、[`10-conclusions-and-native-wen.zh.md`](10-conclusions-and-native-wen.zh.md)、[`NATIVE-WEN-BLUEPRINT.zh.md`](NATIVE-WEN-BLUEPRINT.zh.md)。  
> **写作纪律：** 不使用空洞的平滑流形/曲率/量子修辞；所有定理边界与源码缺陷均锚定至本次实读文件与精确行数。

---

## 一、总诊断：「非法坍缩 ↔ 过度割裂」的摆锤病理

从《文 1》一路走到《文 4》、`KERNEL-0` 再到 Wave 4 [`NATIVE-WEN-BLUEPRINT.zh.md`](NATIVE-WEN-BLUEPRINT.zh.md)，系统之所以反复裂解成「证明核 / 执行编译器 / 表层语法 / 回执账本 / 敞镜 / 演化引擎」六七张互不相通的皮，**根本原因不是某几行 Rust Bug，而是一种反复重演的范畴切分病理（Categorical Pendulum）：**

1. **先发生「非法坍缩」（把定理禁止合并的两样东西硬塞进同一个盒子）：** 例如把纯形式推理（`理`）直接当作现实成立（`验`），把不可逆物理落刀混作可逆认知推演，把不同证明实现坍缩成单一 `FaceId`，或把无括号文言修辞直接当成类型化语法。
2. **漏水爆雷后，反向做出「过度割裂」（把原本是同一个结构的东西劈成两套互不认账的子系统）：** 例如因为一般递归会击穿逻辑一致性，就把「程序执行（`立运曰`）」整条劈成另一门语言与编译器；因为外部前提会变化，就把「算子适用条件」从类型里抽出来做成字符串树和 JSON 元数据；因为文言难解析，就在六个地方各写一套互不共享的读者和启发式路由。

**每一次「切出一道墙来堵上一个洞」，都同时把一个完整的数学对象劈成了两半；下一代为了把两半接回来，又造出一个新的胶水 crate 或元语言——结果就是 28 个 crate（[`wen/Cargo.toml`](../../../wen/Cargo.toml) 所在工作区）、6 套不共享代码的 `.wen4` 读法、以及一份接一份的保真欠账。**

### 1.1 《文 1》→ Wave 4 历代演化与裂解图谱

| 代际与核心锚点 | 当时想解决的真实张力 | 犯下的错误范畴切分（Category Cut Mistake） | 直接导致的子系统割裂与实证病灶 |
|---|---|---|---|
| **文 1 / Phase 4A–4B**<br>([`daoli-kernel`](../../../history/wen-legacy-archive-20261226/crates/daoli-kernel/src/lib.rs), [`daoli-core`](../../../history/wen-legacy-archive-20261226/crates/daoli-core/src/lib.rs), [`daoli-stage0`](../../../history/wen-legacy-archive-20261226/crates/daoli-stage0/src/lib.rs), [`daoli-smt`](../../../history/wen-legacy-archive-20261226/crates/daoli-smt/src/lib.rs)) | 既要零公理 μCIC 核，又要三面解析、有限反例搜索与 WASM 执行 | 把「认识论来源污点（`Stratum`）」与「编程语言高阶闭包效果（`dom_eff`/`capture_eff`/`OfferId`/`EffVarId`）」塞进同一套 `Term::Pi/Lam/Const`（[`DESIGN.md`](../../../wen/DESIGN.md#L28-L76)）；同时将「可证停机的全函数语义」与「宿主 WASM 编译」一刀切为两套 AST | 证明核（`daoli-kernel`）、三面解析器/反例引擎（`daoli-core`）、SMT（`daoli-smt`）、策略展开器（`daoli-elab`）、执行器（`daoli-stage0`）各立 AST 与各自的条件/焦点栈拷贝（[`ONE-WEN.zh.md §2`](../wen-unification/ONE-WEN.zh.md#L62-L63)） |
| **文 2 / 文 3 (`WEN1–9`)**<br>([`STEP4.md`](../../../history/wen-legacy-archive-20261226/docs/STEP4.md), [`STEP6A.md`](../../../history/wen-legacy-archive-20261226/docs/STEP6A.md), [`STEP6B.md`](../../../history/wen-legacy-archive-20261226/docs/STEP6B.md), [`history/wen3-archive/`](../../../wen/history/wen3-archive/README.md)) | 要中/英/数三面严格往返，且要编译器自举（`stage2 == stage3`） | 把**「受控语法表层的词法双射（`TriSurfaceRoundtrip`）」**误当成**「纸上陈述的语义保真」**，把**「可执行二进制不动点（`stage2 == stage3`）」**误当成**「编译语义与证明核等价」** | 自举编译器（`wen-compiler`）与自举核（`wen-kernel`）靠固定点互证，但 [`STEP6A.md`](../../../history/wen-legacy-archive-20261226/docs/STEP6A.md#L67) 明记三项编译器正确性定理留待后续；「表层词典」「推理核」「执行轨」三条线从未在语义上对齐 |
| **文 4 (`05-wen4-first-principles`)**<br>([`WEN4-MASTER-PLAN.zh.md`](../../../history/design-archive/wen4-master-plan/WEN4-MASTER-PLAN.zh.md), [`daoli-kernel-v2`](../../../wen/crates/daoli-kernel-v2/src/lib.rs), [`daoli-wen4-elab`](../../../wen/history/wen4-archive/crates/daoli-wen4-elab/src/elab.rs), [`daoli-wen4-exec`](../../../wen/history/wen4-archive/daoli-wen4-exec/src/parser.rs), [`daoli-seed`](../../../wen/crates/daoli-seed/src/lib.rs)) | 废除西方括号，同时统一「证明 + 叙事 + 写史 + 图灵完备 + 实时全息信息流」 | **三处致命错切同时爆发：**<br>1. 迷信无括号文言原生即逻辑语法（[`DE-23`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L130)）；<br>2. 把 `ExecDecl` / `StanceDecl` / `ChronicleNotice` / `HostAnalysisBridge` / `AnalogyBridge` / 字符串 `PrecondHeader` 全塞进 `daoli-kernel-v2`（12 类声明）；<br>3. 把实时信息流拆进完全独立的 `daoli-seed`（`sealed_slab` + 10 `StateRoots`） | 1. 一份 `.wen4` 出现 **6 套互不共享读法**（[`ONE-WEN.zh.md §1`](../wen-unification/ONE-WEN.zh.md#L44)）；<br>2. 展开器退回形状模板与 `P→P` 骨架，**`172 / 256` 证书不核对原句（[`DE-27`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L141)）**；<br>3. 执行编译器静默丢弃 **`368 / 4,038` 子句 + `482` 次读零回落（[`DE-28`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L142)）**，`C09` 执行得 `4` 而证得 `10`（[`wen/README.md`](../../../wen/README.md#countdown)） |
| **`Wen-Core` + `daoli-wen-*` + `KERNEL-0`**<br>([`BLUEPRINT.zh.md`](../wen-compression-tree/BLUEPRINT.zh.md), [`daoli-wen-ti`](../../../wen/crates/daoli-wen-ti/src/lib.rs), [`daoli-wen-dong`](../../../wen/crates/daoli-wen-dong/src/verdict.rs), [`KERNEL-0.zh.md`](../wen-unification/KERNEL-0.zh.md)) | 彻底减法：恢复 3 类极小核，提出「设定 = 开前提，境 = 闭前提」 | 1. `daoli-wen-core` 依赖 9,084 行 `kernel-v2` 且导出泄密（[`lean_export.rs#L282-L287`](../../../wen/crates/daoli-wen-core/src/lean_export.rs#L282-L287)）；<br>2. `daoli-wen-ti` 将 `FaceId` 当仓库唯一键硬拒 `DuplicateFace`（[`store.rs#L324`](../../../wen/crates/daoli-wen-ti/src/store.rs#L324)），并用 5 比特 `Wall(u8)` 压扁设定且硬禁 `ImportOfWen`（[`store.rs#L354`](../../../wen/crates/daoli-wen-ti/src/store.rs#L354)）；<br>3. `KERNEL-0` 把静态证明核当成整个系统，未给**串行上下文动力学**与**现实应用-回执账本**立一等结构 | 1. `daoli-wen-dong` 被迫粘贴 95 行 `twin_gates`（[`verdict.rs#L220-L248`](../../../wen/crates/daoli-wen-dong/src/verdict.rs#L220-L248)）；<br>2. `read_ask` 在同面双根时返回错误根（[`KERNEL-0-PLAN.zh.md §4`](../wen-unification/KERNEL-0-PLAN.zh.md#L113)）；<br>3. **0 公理纯 `理` 定理无现实桥账本拦截**，导致雪蟹 `S3-ADV-04`（[`09-slice3`](09-slice3-blind-guardrail-test.zh.md#L18)）被静态探针放行为 `GROUNDED` |
| **Wave 4 总蓝图**<br>([`NATIVE-WEN-BLUEPRINT.zh.md`](NATIVE-WEN-BLUEPRINT.zh.md)) | 撤回「六器官不可约」，收敛为 4 层正交架构（3+1），补上 `UseId` 与 `ReceiptLedger` | 见第三节硬核审阅：正确治愈了身份三分、回执语义正交与翻译出核；但**将 `WIR-1` 仿射/模态规则、`BridgePosit`、Layer 3 状态机与 `运` 执行轨重新切成了「核外 Rust/JSON 墙」** | 下文 §3.2 逐项剖析 |

---

## 二、全史接缝分类账：真本体壁垒 (A) vs. 错误范畴切分 (B)

判断一道接缝该「死守」还是该「拆掉重并」，只有一个准绳：**看它是不是由定理或不可化约的计算/认识论事实强制立起的。**

### (A) 定理强制的真本体壁垒（合并必致「过家家」）

以下 **6 道接缝**是真实的数学与认识论边界，任何试图把两边揉进同一层、或让左边自动推导出右边的做法，都会在零公理定理或盲测面前直接垮塌：

| 编号 | 真壁垒 | 强制它的已证定理 / 实证铁证 | 为何强行合并必成「过家家」 |
|---|---|---|---|
| **A1** | **纯演绎内部自洽（`理`） $\neq$ 外部现实前提成立（`验`）** | [`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean)（`agreeRefutesExactClassifier`, `soundPrefixMonitorPassesBad`, `extractorBlindspotWall`）；[`FiniteLog.lean`](../../../formal/Dao/Core/Kernel/FiniteLog.lean)（`splitPassesBad`, `exactRange`）；[`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean)（`closedIffNotFiberSplit`） | 任何仅读有限前缀/观察商 `q` 的判定器都在 `q`-纤维上取常值；只要两条容许轨迹共享 `q` 而分裂于 `Safe`，声称内部无误即签发永恒安全证书必定漏放坏轨迹（如 `MultiSeasonRegen` 的 0 公理闭门海湾模型外推至东白令海雪蟹 `-1,276.15M lbs` / `11.304×` 坍塌，[`09-slice3`](09-slice3-blind-guardrail-test.zh.md#L18)，以及 [`DE-20`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L127)–[`DE-26`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L133)） |
| **A2** | **动力学与事实描述（`理 / 验`） $\neq$ 价值取舍与立向（`愿`）** | [`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L148-L160)（`ParamIndep`, `paramIndepIffClosed`, `ParamIndep.notEntails`, `ParamIndep.entailsIffUniversal`）；[`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean#L16)（`optimumEndsBeyond`）；[`ONE-WEN.zh.md §6`](../wen-unification/ONE-WEN.zh.md#L162-L167)（引 `totalRefutesCrossedRelations`） | 对评价参数 `v : V` 无关的动力学律在切换 `v → v'` 下封闭，因而推不出该选哪个 `v`；且仅在可见维求最优会把不可见条件压穿底线。因此**纯 `说` 只能交回无默认赢家的帕累托前沿**，单数「最好」必须显式挂 `愿` 设定（违反即重演 [`DE-02`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L86)、[`DE-03`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L87)、[`DE-18`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L116)） |
| **A3** | **可逆认识试探（`ScopedCharts`） $\neq$ 不可逆物理落刀（`Cut`）** | [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean#L213-L403)（`pushPopRollbackExact`, `absorbingCutBlocksReturn`, `irrevCutEscapesRollback`, `lossySealCreatesFiberSplit`） | 在 `World × ScopedState Epi F` 上，认识回滚只把 `Epi` 恢复为 `epi₀`；一旦 `World` 经落刀进入吸收态 `dead ≠ alive`，则 `¬ Reach P dead alive` 永久成立。同时，只暴露简化面的有损封口（`lossyFaceSeal`）必然制造 `FiberSplit`。把物理落刀当成可回滚局部变量，会在推理里伪造「撤回已造成的不可逆损害」 |
| **A4** | **三重基础空间三分：`语境` $\neq$ `世界状态` $\neq$ `观察窗`** | [`ONE-WEN.zh.md §2`](../wen-unification/ONE-WEN.zh.md#L67)；[`ONTOLOGY-100.zh.md §1.1`](../../ONTOLOGY-100.zh.md#L34-L39)；[`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean#L92-L265)（`syncedIffJointReset`, `surjectiveStreamNeverSyncs`, `crossingSpansNotProperlyNested`） | **语境 $\Gamma$** 是嵌套、可抽象、用完即撤的假设望远镜；**世界状态 $W$** 是相继演化、不可逆消耗的单线轨迹；**观察窗 $p : \text{里} \to \text{表}$**（及多片覆盖 `CoverSite`）是商映射与交叉粘合底座（既决定纤维盲区 `蕴`，又击穿 LIFO 嵌套栈 `crossingSpansNotProperlyNested`）。三者在语义上虽可作纤维化底变换阅读，但在数据结构上合并即混同局部假设、物理不可逆与观测商盲区 |
| **A5** | **层级/自指边界（`v < n`）与良基全证（`理/极`） $\neq$ 一般递归（`运`）** | [`BLUEPRINT.zh.md §1.2`](../wen-compression-tree/BLUEPRINT.zh.md#L71)（`gapUnsaid` / Lawvere 对角边界）；[`KERNEL-0.zh.md §6`](../wen-unification/KERNEL-0.zh.md#L204)；[`DESIGN.md §1.3`](../../../wen/DESIGN.md#L82-L88) | 足够表达算术的一致系统无法在同层内自证一致性，必须守住 `v < n` 相对层级；且正如 `DESIGN.md §1.3` 指出的 `partial def boom : Unit → {n : Nat // False}` 攻击，任何未证明停机的一般递归常量只要以 `Type` 返回进入证明环境，就会直接造出 `False`。一般计算（`运`）必须隔离在全序核之外，除非经全函数 `StepMachine` + 核检 `RankProof` 升格 |
| **A6** | **开放自然语言 / LLM 草稿（`S2`） $\neq$ 显式键控受控入口（`S1` / 准入前置）** | [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean#L33-L76)（`bareStreamExactIffKeyIndep`, `ablationNotBareRepresentable`）；切片 2（[`08-slice2`](08-slice2-admission-test.zh.md#L18-L20)：24 则真实古文 `0/24` 落地 `定`）；切片 3（[`09-slice3`](09-slice3-blind-guardrail-test.zh.md#L18)：`Arm4` `DEFEATED / STOP`） | 裸字流在数学上不能独立恢复丢失的 `(Cover, Prior₀, Alt)` 键；无结构化键控的开放古文或 LLM 散文，要么诚实停在 `0/24` `缺/未`，要么靠暗度关键词模板强行洗白成 `GROUNDED`（`prose_normative_s3` / [`DE-23`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L130) / [`DE-24`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L131)） |

---

### (B) 错误范畴切分造成的人为裂解（该合一的被劈散，不该合一的被硬装）

以下 **6 道历史裂口**没有任何定理支撑，纯粹源于设计阶段把范畴切错位：

1. **裂口 B1 · 把「带类型依赖前提」人为劈成四份互不相认的副产品：**
   - **本质上是一件事：** [`KERNEL-0.zh.md §4`](../wen-unification/KERNEL-0.zh.md#L155-L165) 已经指明，「设定（Posit）」和「前提（Context）」只是同一个东西的开与闭（`设定 甲₁…甲ₙ ⊢ 证 : C` $\Longleftrightarrow$ `⊢ λ 甲₁…甲ₙ. 证 : Π 甲₁…甲ₙ. C`）。算子适用条件、定理前提、模块参数、外部经验设定在类型层面上都是带标签的依赖项。
   - **错误切分：** 《文 1–4》把函数参数放进 `Term::Pi`，把开放算子条件（`须`）剥离到类型旁边的**无类型字符串树** `PrecondHeader`（[`daoli-kernel-v2`](../../../wen/crates/daoli-kernel-v2/src/lib.rs#L9-L10)）并把定理本体记成 `True / True.intro`（[`ONE-WEN.zh.md §3`](../wen-unification/ONE-WEN.zh.md#L85)）；同时 `daoli-seed` 又维护平行的 `PrecondNode` DAG（[`daoli-seed`](../../../wen/crates/daoli-seed/src/lib.rs#L23)），`daoli-elab` 再维护 `DebtTelescope`（[`daoli-elab`](../../../history/wen-legacy-archive-20261226/crates/daoli-elab/src/lib.rs#L37)），而 `daoli-wen-ti` 又用 5 比特 `Wall(u8)`（[`wall.rs#L10-L24`](../../../wen/crates/daoli-wen-ti/src/wall.rs#L10-L24)）代替具体设定集合且硬禁 `ImportOfWen`（[`store.rs#L354`](../../../wen/crates/daoli-wen-ti/src/store.rs#L354)）。
   - **后果：** 同一条「适用前提」在仓库里有三份不相通的拷贝，且 `254 / 256` 条旧定理的前提头完全脱离核内类型检查（[`KERNEL-0.zh.md`](../wen-unification/KERNEL-0.zh.md#L146)）。

2. **裂口 B2 · 把 `FaceId`（命题契约）、`RootId`（证明实现）与 `UseId`（现实应用）混为一槽：**
   - **错误切分：** `daoli-wen-ti` 把公开陈述哈希 `FaceId` 直接当作仓储主键，在 [`store.rs#L324-L326`](../../../wen/crates/daoli-wen-ti/src/store.rs#L324-L326) 硬拒 `DuplicateFace`，假定「同陈述即同实体」；另一方面，`daoli-kernel-v2` 与 `Arm4` 又把纯定理 `FaceId` 当作现实适用凭证，抹掉了「载体结构字段也是现实假设」这一事实。
   - **后果：**
     - 前半截错切逼得 [`daoli-wen-dong/src/verdict.rs#L220-L248`](../../../wen/crates/daoli-wen-dong/src/verdict.rs#L220-L248) 粘贴 95 行 `twin_gates` 绕过仓库，且在同面双根时仍可能返回错的根（[`KERNEL-0-PLAN.zh.md`](../wen-unification/KERNEL-0-PLAN.zh.md#L113)）；
     - 后半截错切直接制造了 `S3-ADV-04` 事故——`BayTraj.regen : Nat → Nat`（[`MultiSeasonRegen.lean#L105-L110`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L105-L110)）把闭合非负假设藏在归纳字段里，让 0 公理定理被当成现实海湾的绝对真理。

3. **裂口 B3 · 因为必须隔离 `partial` 停机边界（壁垒 A5），就把「程序语义」也一并劈出证明核之外：**
   - **错误切分：** 正确做法是把**「全状态步进机语义（`StepMachine : S → W → S` + `Trace` + `RankProof`）」留在纯核内**，只把**「无界燃料调度器 / WASM 宿主执行」留在核外**。但《文 1–4》错把整条 `立运曰` 劈成另一套独立语言（`daoli-stage0` / `daoli-wen4-exec`），连自己的解析器、类型系统和变量环境都另起炉灶。
   - **后果：** `C09` 出现「执行得 `4`、核内证明得 `10`」的平行现实（[`wen/README.md`](../../../wen/README.md#L41)）；更讽刺的是，[`daoli-wen4-exec/src/parser.rs`](../../../wen/history/wen4-archive/daoli-wen4-exec/src/parser.rs) 在自举编译器 `stage1 == stage2 == stage3` 全绿的同时，静默吞掉 `wen4-kernel` **`24.71%`** 的子句与全库 `482` 处读零回落（[`exec_noop_ledger.json`](../../../wen/spec/exec_noop_ledger.json#L5-L15)，[`DE-28`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L142)）。

4. **裂口 B4 · 把「人机可逆表层记法（皮）」塞进受信路径，再在各处复制 6 套不共享的读法：**
   - **错误切分：** 把「如何给人看/写（`.wen4` / `.wenz` / `.wenc`）」与「核检查什么（无名内容寻址 DAG）」混为一谈，且将解析器/展开器放在受信核之前而无独立逆投影核验。
   - **后果：** 面对文言无括号歧义，[`daoli-wen4-elab/src/elab.rs`](../../../wen/history/wen4-archive/crates/daoli-wen4-elab/src/elab.rs#L3545-L3580) 偷偷长出形状模板（Route 6）和恒真式骨架兜底（`P → P`），导致 [`statement_fidelity_ledger.json#L2371-L2380`](../../../wen/spec/statement_fidelity_ledger.json#L2371-L2380) 记录的 **`172 / 256` 假保真证书**（[`DE-27`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L141)）；而浏览器工作台甚至用 JavaScript 自行拼证书徽章（[`ONE-WEN.zh.md §3`](../wen-unification/ONE-WEN.zh.md#L87)）。

5. **裂口 B5 · 把「`境 ⊢ 路 : 结论` 的三种读法（`证/懂/说`）」拆散，又把核外结构塞进 `kernel-v2` 与平行引擎 `daoli-seed`：**
   - **错误切分：** `证 / 懂 / 说` 本质是对同一个已过核判断三元组 `(Γ, p, C)` 的不同投影查询（[`ONE-WEN.zh.md §1`](../wen-unification/ONE-WEN.zh.md#L32-L38)）；`开维 / 立喻 / 归图 / 纪年` 则是核上层的构造与账本操作。但 `daoli-kernel-v2` 把 12 种高阶/外层协议硬塞进 `DeclKindV2`（9,084 行），而 `daoli-seed` 又绕开类型核另建一套 10 根全息状态引擎（`sealed_slab`），彼此没有共享规范字节。
   - **后果：** 每新增一种对齐能力（`喻`、`覆`、`开维`），就要在 `daoli-kernel-v2`、`daoli-wen4-goal`、`daoli-wen4-elab`、`daoli-seed` 与 `wen4_workbench` 五处同步重写一遍，且 [`StageOpenCert`](../../../wen/crates/daoli-kernel-v2/src/lib.rs#L45) 退化为浅层 `Pi/App` 伪三票（[`NATIVE-WEN-BLUEPRINT.zh.md §5.2`](NATIVE-WEN-BLUEPRINT.zh.md#L363)）。

6. **裂口 B6 · 混淆「模内四值见证（`定/悖/缺/未`）」与「模外现实回执状态（`Valid/Stale/Refuted/Conflicted`）」：**
   - **错误切分：** [`10-conclusions-and-native-wen.zh.md`](10-conclusions-and-native-wen.zh.md#L75) 把「外部回执失灵」一律写成把结论降为 `缺`；而在工作区现役代码中，[`mirror/thermometer.py#L113-L119`](../../../mirror/thermometer/operational.py#L113-L119) 与 [`mirror/receipt_adapters.py#L414-L433`](../../../mirror/verifiers/receipt_adapters/__init__.py#L414-L433) 只检查 `r.verified and not r.stale and not r.mismatched`，不核对目标命题归属与支持/驳回极性。
   - **后果：** 前者混淆了「持有双边 `FiberSplit` 见证的 `缺`」与「桥设定被驳斥后退回的带洞 `未`」；后者直接放出一份**明确驳斥雪蟹闭合模型（`standing="FEILI"`）**的回执，去把一张无关表格认证为 `EXACT_ON_DECLARED_CLASS`（[`NATIVE-WEN-BLUEPRINT.zh.md §1.1 #4`](NATIVE-WEN-BLUEPRINT.zh.md#L19)）。

---

## 三、对 Wave 4《原生完整版〈文〉总蓝图》的冷峻审阅

Wave 4（[`NATIVE-WEN-BLUEPRINT.zh.md`](NATIVE-WEN-BLUEPRINT.zh.md)）综合四模型红队审阅后，比 [`10-conclusions`](10-conclusions-and-native-wen.zh.md) 诚实得多，也收束得多。但若从**元范畴统一性**而非仅从 Rust crate 整洁度来审视，必须直截了当地分清：**哪些断裂它真的治好了，哪些断裂它只是用更整洁的 Rust crate 边界和 JSON Schema 重新包了一层壳。**

### 3.1 Wave 4 真正愈合的 5 处概念断裂

1. **翻译层彻底退出受信基，且堵死了 `DE-27` 的闭环自证：** 双钥匙（`daoli-wen-kernel` NbE + 净室 `daoli-wen-check2` Subst+WHNF）直接读取同一份自足 `&[u8]` 规范字节，同时由独立的 `decompile(CanonicalBytes, Sidecar)` + 语义变异测试门核对纸面原意（[`NATIVE-WEN-BLUEPRINT.zh.md §3.1, §3.2.3`](NATIVE-WEN-BLUEPRINT.zh.md#L120-L123)）。这真正消除了「两个检查器一起对错同一句假翻译」的漏洞。
2. **`KERNEL-0` 瘦身回「3 类条目 + 精确 `posit_cone`」，治愈裂口 B1 的核内半边：** 剥离字符串 `PrecondHeader`、5 比特 `Wall` 掩码、`ImportOfWen` 硬禁、`Fix` 与 `Quote`；统一为 `Def / IndDesc / Posit{Yan, Yuan, Wen}`，将条件前提收回类型望远镜，并用精确 `PositId` 集合相等（`inferred_cone == declared_cone`）取代模糊掩码（[`§3.1`](NATIVE-WEN-BLUEPRINT.zh.md#L104-L119)）。
3. **建立 `FaceId / RootId / UseId` 三分身份，直接击中裂口 B2 与 `S3-ADV-04`：** 命题公开签名归 `FaceId`，具体证明体与依赖锥归 `RootId`（隐藏数据默认单根锁），现实对象应用归 `ApplicationRecord (UseId)` 并强制把 `BayTraj.regen` 等载体结构前提显式列为 `BridgePosit`（[`§2.2 #3, §3.3.1`](NATIVE-WEN-BLUEPRINT.zh.md#L86,L175-L191)）。
4. **廓清四值裁决与回执状态的严格正交性（治愈裂口 B6 + `P0-4`）：** 纠正 `10-conclusions` 误把回执失效标成 `缺` 的错误——桥失效使应用结论退回带失效洞的 **`未`** 而非 `缺`，纯 `理` 原定理本身保留 `定`；并修复 `has_verified_receipt` 的极性/命题/口径漏洞（[`§3.3.2, §3.4`](NATIVE-WEN-BLUEPRINT.zh.md#L196-L205,L237)）。
5. **实施顺序倒置（`v0.1` 先行）+ 量化硬停机线：** 拒绝绿地重写 `KERNEL-0` 盲跑数月再撞墙，要求先在现有底座用 3 个真实案例（雪蟹、`prose_normative_s3`、`DE-18`）击败「人工备忘录 + `rg`」与 `ProvenanceOnly` 基线，并用 `S1-STOP-1`（`3×` 礼仪税红线）防止 `.wen1` 演成新官僚语法（[`§5.3`](NATIVE-WEN-BLUEPRINT.zh.md#L373-L426)）。

---

### 3.2 Wave 4 仅包进更干净 Rust / JSON 墙里的 6 处未愈合裂口

把「六个不可约器官」合并成「四层架构」并划清 5 个新 crate，**并没有自动消除以下 6 处深层概念断层：**

#### 裂口 W1 · Layer 1（非线性 `KERNEL-0`）与 Layer 2（仿射/模态 `WIR-1`）之间的双类型系统断层
- **蓝图做法：** [`NATIVE-WEN-BLUEPRINT.zh.md §3.2.2`](NATIVE-WEN-BLUEPRINT.zh.md#L149) 明言：「在 `KERNEL-0` 非线性类型系统下复用 `w0` 伪造物理回滚」，因此把 `WorldToken` 的**仿射单次消费**和 `ModalCap::Rehearsal`（`scope` 内禁 `cut`）全放在核外的 `WIR-1`（`daoli-wen-stream`）里静态检查，然后降落为 `Prelude-0` 里「只增 `Trace` 项」的普通归纳数据。
- **被掩盖的真问题：** 一旦越过 Layer 2 → Layer 1 边界进入 `CanonicalBytes`，**仿射性与模态隔离在类型层面就被抹平了**。双钥匙（`daoli-wen-kernel` + `daoli-wen-check2`）只验证 `Prelude-0` 的普通 `μCIC` 项，**根本不复核 `WIR-1` 的仿射与模态不变式**！也就是说，最关键的物理不可逆防线（Wall A3）实际上是单实现前端静态检查（`daoli-wen-stream`）担保的——如果绕过 `.wen1` 直接构造 `CanonicalBytes`，或者 `daoli-wen-stream` 本身出现仿射跟踪漏网，Layer 1 双核照样放行。蓝图既未给出「合法 `Prelude-0` `Trace` 项在核内自身即禁止复用 `w0`」的证明，也未把 `WIR-1` 纳入双核验证。

#### 裂口 W2 · `CoverSite` 与 `ScopedCharts` 只是并排塞进 `.wen1` 语法，缺乏统一的几何/算子代数
- **蓝图做法：** 在 [`§3.2`](NATIVE-WEN-BLUEPRINT.zh.md#L136-L149) 与 [`§4` 案例一](NATIVE-WEN-BLUEPRINT.zh.md#L259-L281) 中，`.wen1` 把 `cover ... span ... overlap`、`scope ... push ... pop`、`cut`、`prior`、`alt` 并列写成五个块关键字，由 `daoli-wen-stream` 各自做一遍有限求解或栈检查（只加了一条禁令：禁止跨未闭合 `scope` 引用内栈变量）。
- **被掩盖的真问题：** `CoverSite`（空间多片重叠粘合）和 `ScopedCharts`（时间/认知压栈与有损封口）本是同一张上下文纤维/覆盖几何上的两种局部态射，但 Wave 4 只是把 [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean) 里各自独立的几节定理直接「翻译成五个 `.wen1` 语法糖」。`overlap` 在经过一次 `LossySeal` 后怎么变换？`alt` 槽位在跨 `cover` 粘合时如何传播？`Prior₀` 子集求差与 `Cover` 细分是不是同一种覆盖细化？蓝图没有统一回答，所以只能用 `S1-STOP-1`（超过 `3×` 就退化成薄信封）做外部止损。

#### 裂口 W3 · `KERNEL-0::Posit`（Layer 1）与 `Layer3::BridgePosit` 把「外部假设」重新劈成两套平行账本
- **蓝图做法：** Layer 1 里有 `Posit { tag: Yan | Yuan | Wen, posit_id, ty }`（[`§3.1`](NATIVE-WEN-BLUEPRINT.zh.md#L110)）；Layer 3 的 `ApplicationRecord (UseId)` 里又新建一套 `bridge_posits: Vec<BridgePosit>`，每条**同样带 `PositTag ∈ {验, 愿, 闻}` 与独立 `PositId`**（[`§3.3.1`](NATIVE-WEN-BLUEPRINT.zh.md#L183-L184)）。
- **被掩盖的真问题：** 这几乎原样复制了以前 `PrecondHeader`（核外字符串）vs `Term::Pi`（核内类型）的双轨分裂，只是换成了更漂亮的 Rust struct + JSON！看蓝图自己举的雪蟹案例（[`§4` 案例二](NATIVE-WEN-BLUEPRINT.zh.md#L304-L315)）：
  - `bp1`（闭合非负假设）如何精确对应到 `BayTraj.balance` 结构字段？
  - `bp2`（「NOAA 调查存量年份与商业捕捞年统计口径完全对齐」）甚至**压根不在 `BayTraj` 的类型里**，而是靠 Python 脚本 [`receipt_adapters.py`](../../../mirror/verifiers/receipt_adapters/__init__.py) 比对 JSON 字符串 `"2018".."2021"` vs `"2017/18".."2020/21"`！
  - 换言之，Layer 1 的 `KERNEL-0` 还是看不见 `BridgePosit` 与模型载体字段/测量口径之间的**类型化解释态射（Interpretation Morphism）**。如果人在建 `ApplicationRecord` 时漏填一条隐含载体假设（或者写了一条和 `BayTraj.balance` 并不等价的 `bp1` 描述），`KERNEL-0` 完全无法检查 `BridgePosit` 是否真的覆住了该定理所需的全部外部前提——这仍是人工纪律在兜底，而不是结构保证。

#### 裂口 W4 · 宣称「唯一真正回答 Alignment 的 Layer 3」，却没有任何双核或形式不变式保证
- **蓝图做法：** 把 `证/懂/说`、`Prior₀` 握手、`验路` 探针，加上整套 Layer 3（`ApplicationRecord`、`ReceiptLedger`、4 态 `Cut` 状态机、Post-Cut Impact Notice、`解字/开维/凝结/退`）全装进一个 ~3,800 LOC 的 Rust crate `daoli-wen-inquiry`（[`§5.1`](NATIVE-WEN-BLUEPRINT.zh.md#L342)），再外挂若干 Python 回执适配器。
- **被掩盖的真问题：** Layer 1 有双钥匙 + Lean，Layer 2 有 `decompile()` + 变异门；偏偏承担最致命风险（`Cut` 幂等与 `Indeterminate` 不双花、反向失效传播零竞态、迟到失效必触达 `ActionPermit`、`P0-4` 极性/单位核对）的 Layer 3，在蓝图里是**单实现命令式代码 + JSON 胶水**。既没有用 `KERNEL-0` 对 `ReceiptLedger` / `4-state Cut` 的状态转移不变式做核内证明，也没有独立第二把钥匙对账。只是把旧分散脚本收拢进一个叫 `daoli-wen-inquiry` 的大包里。

#### 裂口 W5 · 「全计算执行轨（`运`）」与「证明核（`理`）」的裂缝被冻结推迟，而非真正治愈
- **蓝图做法：** [`§5.2`](NATIVE-WEN-BLUEPRINT.zh.md#L364) 与 [`§5.3 M3`](NATIVE-WEN-BLUEPRINT.zh.md#L431) 坦承 `wen4-kernel/`、`wen4-compiler/`、`daoli-wen4-exec`（当前仍含 `24.71%` 静默丢词，[`DE-28`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L142)）继续冻结守门，等未来「梯子第 3/4 级」再接棒。
- **被掩盖的真问题：** 蓝图中的 `.wen1` / `WIR-1` 只覆盖了 `SerialStream` 类的作用域与 `Cut` 协议，**根本没有说明一般图灵程序（如 `C09` 或自举编译器）在原生《文》里怎么写、如何共享同一份 `StepMachine` 定义，并由 `RankProof` 升格回 Layer 1**。结果是「能证的 `.wen1` / `wen-k0`」与「能跑的自举执行 `wen4-exec`」依然活在两套互不连通的源语言里。

#### 裂口 W6 · `开维`（经验破盲）与 `凝结`（DAG 压缩）被强行串进一条管道，却量着两把不同的尺子
- **蓝图做法：** [`§3.3.4`](NATIVE-WEN-BLUEPRINT.zh.md#L215-L227) 将演化闭环写成 `解字 → 默认 退 应用 → 可选 开维（三票 OpenDimCert + 留出检验 + 上限 3）→ 凝结（coalesce.rs）→ 退`。
- **被掩盖的真问题：** `开维` 解决的是**语义认识论问题**（旧观察商存在 `FiberSplit`，需引入新的可测区分维 `mort : Nat → Nat` 才能在留出集上降低碰撞）；而迁自 `daoli-wen-core` 的 `coalesce.rs` 公式 `c_def + uses * c_ref + c_drift < uses * c_inline` 测的是**语法 DAG 节点数压缩**。一条毫无现实预测力、但被库里重复引用十次的语法别名可以轻易过 `EarnsCoalescence`；反过来，一个真正破盲的外部维度 `mort` 在刚进入库时可能只服务一个领域（`uses = 1`），在语法 MDL 上根本「不挣压缩」。两者没有统一成同一个「基于独立观察纤维与压缩杠杆的测度」，只是在流程文档里按序号排在了一起。

---

## 四、给后续重构的五道硬考题（破除摆锤病理的最低收敛判准）

任何试图在 Wave 4 之上彻底统一「基本范畴」与「拓扑-动力学图景」的新设计，只有正面答穿下面五道题，才算真正不再重演《文 1–4》的裂解：

1. **线性与模态考题（针对 W1）：** `WorldToken` 的单次不可逆消费与 `Rehearsal` 禁 `Cut` 约束，能否直接成为核内 `Prelude-0` 证明项/类型家族本身的不变式（使非法轨迹在双核下本身不可构造），而不只靠核外 `WIR-1` 单边保证？
2. **覆盖与作用域考题（针对 W2）：** `CoverSite`（跨区重叠粘合）、`ScopedCharts`（局部限制与回滚/有损封口）与 `(Prior₀, Alt)` 能否放进**同一套观察拓扑/覆盖位（Site）与状态煤代数（Coalgebra）**里，说清 `LossySeal` 对 `Cover` 与 `Prior₀` 的精确函子效应？
3. **单一 `Posit` 与解释态射考题（针对 W3）：** 能否消灭 `KERNEL-0::Posit` 与 `Layer3::BridgePosit` 的双套平行结构——让一个应用记录 `UseId` 直接表达为从「纯条件律的抽象前提望远镜 $\Gamma$」到「带实测口径与有效窗的现实设定簇」的**显式解释态射（Interpretation）**，使漏列载体假设在类型上即留出可机检的洞？
4. **可执行 `StepMachine` 统一考题（针对 W5）：** 能否让「核内可证的全步进机定义」与「外部宿主可编译执行的程序」共享**唯一一份源码与字节表示**（零双轨解析器、`0` 静默丢词），仅把「无界循环驱动/I/O」留在宿主薄壳？
5. **Layer 3 自身的可核验性考题（针对 W4 & W6）：** `ReceiptLedger` 反向失效、`4-state Cut` 防双花、以及 `解字/开维/凝结/退` 的状态迁移，能否本身作为一条 `StepMachine` 不变式交由核检查（彻底堵死 `P0-4` 与单实现胶水），并把「语义破盲增益」与「语法 DAG 压缩」拆开记账、各归其位？
