# 基础张力审计：静态 CIC 核（`KERNEL-0`）还是过程/双原语核？

> **定位：** Wave 5 独立基础审计（严格隔离：未读取同轮 `11`–`13`、`15` 号兄弟文件；严格只读：未建 `.lean`、未改代码或他文、未跑构建/测试、未 `git add/commit`）。  
> **红线遵守：** [`AGENTS.md`](../../../AGENTS.md)、[`DE-23`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L130)、[`DE-24`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L131)、[`DE-27`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L141)–[`DE-31`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L145)。  
> **地位标注：** 〔已核〕本轮直接读源码/Lean 文件核对；〔论〕架构与数学论证；〔证伪条件〕可推翻本裁决的实证/构造门槛。

---

## 0. 一页核心裁决

**对原问的直答：** `KERNEL-0` 与 Wave 4（[`NATIVE-WEN-BLUEPRINT.zh.md`](NATIVE-WEN-BLUEPRINT.zh.md)）最深未明言的前提，是把**「静态 Martin-Löf / μCIC 闭合项判型」等同于整个系统的唯一第一性内核**，并默认一切动力学与现实证据要么能塞进 `Prelude-0` 归纳编码，要么可以作为「不受信的读法/账本」安全地挂在核外。

这**确实**是 Wave 4 被迫在 `KERNEL-0` 外叠出 `WIR-1`、`Prelude-0`、`ApplicationRecord` 等碎片层的直接根因——但**不是全部外层的根因**：

- **被静态 CIC 硬塞出来的碎片（可削减）：** ① `Cut/Scope` 在 `Prelude-0`（`Trace` 项）、非受信 `WIR-1`（仿射消费与模态隔离）和 Layer 3（四态执行机）之间的**三分裂与 TCB 绕过**；② `Posit` 在核内 `Posit/posit_cone` 与核外 `ApplicationRecord/BridgePosit` 之间的**双轨撕裂**（直接制造了 `P0-1` 同面多根污染与 `P0-3` 雪蟹零公理偷渡）；③ `.wen1 → Prelude-0` 降落膨胀对 `decompile()` 造成的额外礼仪税负担。
- **任何核都消不掉的客观边界（不可削减）：** ① 外部实证回执与有效窗（`ReceiptLedger`，来自 [`FiniteLog.splitPassesBad`](../../../formal/Dao/Core/Kernel/FiniteLog.lean#L96-L102) 的 `验 ⊭` 与物理口径漂移）；② 非受信敞镜 `mirror/`（来自 `DE-23` / `DE-24` 对自然语言与静态护栏的证伪）；③ 原句到核项的保真核验（`decompile()` / 绑定重放，来自 `DE-27` / `P0-2`）。

**三种基础架构对比裁决：胜出者为 Foundation III（极小双原语核：`理` + `事/验`，经由单一显式模型–世界解释函子 `Φ` 耦合）。**

- **淘汰 Foundation II（过程/观测点原生核）：** 其「0-效应演绎片段」仍须完整承担 `KERNEL-0` 的依值函数、带指标归纳族与宇宙层级（才能表达 [`Dao.Core`](../../../formal/Dao/Core/Kernel/Observation.lean)），同时还把线性模态、`CoverSite` 与 `Cut` 塞进双核 TCB，既重演 `daoli-kernel-v2`（`9,084` 行）膨胀与 `DE-29` 风险，又破坏 Lean 4 导出（Key 3），且**照样挡不住 `S3-ADV-04`（载体偷渡）**。
- **淘汰维持现状的 Foundation I（Wave 4 现状）：** 核内保留 `Posit` 却又必须在核外另立 `BridgePosit`，且 `KERNEL-0` 自身并不核验 `WIR-1` 的仿射 `World` 与 `Rehearsal` 隔离不变量。
- **采纳 Foundation III 的决定性工程收益：** 从 `KERNEL-0` 切除 `Posit / Wall / posit_cone`（退纯为仅 `2` 类条目 `Def | IndDesc` 的 **`KERNEL-0⁻` 纯 `理` 核**），让一切前提（含载体）明写进 `Δ_formal`；将有限 `CoverSite`、仿射 `WorldToken`、`Rehearsal/Cut` 四态协议与 `ReceiptLedger` 收敛为**单一非 CIC 运营原语 `事/验`**；用**单一第一等接口 `Φ : (FaceId, RootId, Δ_formal) ↦ (WorldTarget, CarrierBindings, Receipts, ActionPermit)`** 统合掉 `KERNEL-0` 设定锥与 Layer 3 `BridgePosit` 的双轨分裂。

---

## 一、解剖 `KERNEL-0` 与 Wave 4 的最深未明言前提

### 1.1 `KERNEL-0` 对比表背后的隐含假设

[`KERNEL-0.zh.md §2.1`](../wen-unification/KERNEL-0.zh.md#L60-L66) 确实对比过四条路线（μCIC、逻辑框架+重写规则、描述宇宙、Metamath Zero），但请注意那张表的**共同分母**：四者全都是**静态证明验证器（static proof checkers）**。设计者从未把「动态演变、带边界覆盖、不可逆落刀、现实反证」当作可能要求**第二种基础原语**的东西来审视；[`KERNEL-0.zh.md §6`](../wen-unification/KERNEL-0.zh.md#L208) 直接拍板：

> 「这只是读法：核不变，动力学不进受信的部分。」

而 [`ONE-WEN.zh.md §2`](../wen-unification/ONE-WEN.zh.md#L67) 早已发出过相反的提醒：仓库的数学把**嵌套的前提语境**、**相继不可逆的世界状态**、**商映射观察窗**严格分开，并明确标注「能否在更深处收成一种，〔开放〕」。Wave 4（[`NATIVE-WEN-BLUEPRINT.zh.md`](NATIVE-WEN-BLUEPRINT.zh.md)）为了兑现 [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean) 的四大分离，在**保留 `KERNEL-0` 静态非线性的前提下**往外打补丁，结果显影出 7 个外部层/组件。

### 1.2 逐层诊断：哪些是静态 CIC 强塞出的病灶，哪些是不可消去的边界？

| Wave 4 外挂层 | 它真实解决什么问题 | 究竟是不是静态 CIC 造成的？ | 若不改基础，留下的结构伤痕 |
|---|---|---|---|
| **`Prelude-0`** (`SerialStream` 族/定义) | 把覆盖、作用域、轨迹写成库内归纳数据 | **是（部分）**：数学定理确实需库编码，但把*每次运行态动作*也降成 `Prelude-0` 项是 CIC 中心主义 | 正常语句降落后膨胀成深层 `App/Pi` 望远镜，直接推高 `decompile()` 读回难度与 `S1-STOP-1` 礼仪税风险 |
| **`WIR-1`** (仿射 `WorldToken` + `ModalCap`) | 阻止 `scope` 内 `cut` 与 `cut` 后复用 `w0`（[`review-neon §1.2`](review-neon.zh.md#L30-L33)） | **是（100%）**：`KERNEL-0` 非线性、无模态，完全不懂消费与不可逆 | **TCB 绕过裂缝**：`WIR-1` 声明**非受信**；任何绕过 `WIR-1` 或由 `WIR-1` bug 吐出的 `CanonicalBytes` 若复用旧世界状态，`KERNEL-0` Key 1/2 **照常 `Accept`** |
| **`KERNEL-0` 内 `Posit` + `posit_cone` vs Layer 3 `BridgePosit`** | 标记「立在哪些外部设定上」 | **是（100%）**：因核只懂闭合项里的自由变元，才把外部前提硬做成第 3 类核内条目 `Posit` | **双轨撕裂与两处 `P0`**：① [`daoli-wen-ti/src/store.rs#L324-L326`](../../../wen/crates/daoli-wen-ti/src/store.rs#L324-L326) 硬拒 `DuplicateFace`，逼出 [`daoli-wen-dong/src/verdict.rs#L224-L247`](../../../wen/crates/daoli-wen-dong/src/verdict.rs#L224-L247) `twin_gates`（`P0-1`）；② [`MultiSeasonRegen.lean#L105-L110`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L105-L110) 把闭合假设写进 `BayTraj.regen : Nat → Nat` 结构字段，`posit_cone = ∅`，导致靠核内锥扫描**必漏 `S3-ADV-04`**（`P0-3`），最后只能在核外再建一套 `BridgePosit` |
| **`Sidecar` + `decompile()`** | 恢复无名字节的人类可读陈述并防止 `DE-27` | **混合**：无名内容寻址加剧了 `Sidecar` 依赖，但**源语保真门禁本身不可省** | [`daoli-wen-core/src/elab.rs`](../../../wen/crates/daoli-wen-core/src/elab.rs) 自产 `expected_ty`（`P0-2`）证明：任何编译到内部核心的系统都需要独立逆投影/重放 |
| **`ApplicationRecord` + `ReceiptLedger` + `Cut` 四态协议** | 绑定现实目标、有效窗、非二值回执与防重放落刀 | **否（对现实边界）/ 是（对双轨重复）**：外部观测与 `Indeterminate` 网络态客观在核外 | 在 Wave 4 中与核内 `Posit`、`WIR-1` `IrrevCut` 各自为政，导致回执与核内墙无法由同一契约统管（现役 [`mirror/thermometer.py#L113-L119`](../../../mirror/thermometer/operational.py#L113-L119) 甚至让雪蟹反驳回执误认证无关表，即 `P0-4`） |
| **`mirror/` (S2 敞镜)** | 自由文本显影与按决策相关性排序 | **否（不可省）**：`DE-23` / `DE-24` 已证自由文本与静态探针不可进受信基 | 必须保留为纯非受信前端 |

〔已核/论〕**诊断结论：** Wave 4 之所以显得臃肿，不是因为外部现实本身复杂（那是客观的 `验 ⊭`），而是因为 **`KERNEL-0` 把「需要静态证明的纯理」和「需要受控资源/现实绑定的事验」搅在同一个非线性的库里**：一方面把 `Posit` 塞进证明核却管不住 `BayTraj` 载体，另一方面把本应属于运行时/接口层的 `CoverSite`、`ScopedCharts`、`Cut` 强行编码进 `Prelude-0` 再靠核外非受信的 `WIR-1` 补牢。

---

## 二、三种基础架构正面交锋（No-Strawman Comparison）

为避免稻草人论证，三种方案均按各自**最强工程形式**参与评估。

### 2.1 Foundation I：静态 CIC 核心 + 外部动力学外壳（Wave 4 方案）

- **最强形态：** [`NATIVE-WEN-BLUEPRINT.zh.md`](NATIVE-WEN-BLUEPRINT.zh.md) 的 3+1 四层架构：Layer 1 `KERNEL-0`（7 项 / 5 层级 / 5 转换 / 3 条目 + `FaceId/RootId` + 双钥匙同字节 + Key 3 Lean 导出）；Layer 2 `.wen1` / `WIR-1` / `Prelude-0` / `decompile()` / `inquiry`；Layer 3 `ApplicationRecord(UseId)` / `ReceiptLedger` / `Cut` 4 态机；Layer 4 `mirror/`。
- **真正优势：**
  1. 受信核（Key 1 `~2,600` LOC + Key 2 `~1,000` LOC）在理论与工程上极小且成熟，强规范化与主题归约清晰；
  2. 与 Lean 4（CIC）天然同构，[`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean)、[`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean)、[`CoproductAndCovering.lean`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 等 0 公理定理可零阻抗对齐；
  3. 不可变存储（`KERNEL-0`）与可变世界状态（`ReceiptLedger`）物理分离。
- **结构性死穴：**
  1. **信任裂口：** `WIR-1` 对 `WorldToken` 的仿射检查与 `Rehearsal` 禁 `Cut` **不在受信路径内**，无法阻止畸形但良型的 `CanonicalBytes` 伪造世界复用；
  2. **双轨 `Posit` 冗余与盲区：** 核内 `Posit` 与核外 `BridgePosit` 各自维护一套依赖图与 `PositId`；若不靠 Layer 3 强制拦截，0 公理定理（`MultiSeasonRegen`）永远逃逸核内扫描；
  3. **过度降落开销：** 连单次操作流程都要降成 `Prelude-0` 依值项过双核，引发 `S1-STOP-1`（3× 样板膨胀）风险，且新设 `5` 个干净 Rust crate（估 `~10,200` LOC）战线偏长。

---

### 2.2 Foundation II：过程 / 观测点原生核心

- **最强形态（绝非玩具）：** 构建一个受 [`Dao.Core.Unit`](../../../formal/Dao/Core/Kernel/Unit.lean) 与 [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean) 启发的**分阶模态–线性别依值核心（Graded Modal-Linear Core）**。核内原生一等对象就是：
  1. `Site / Cover`（有限片区、重叠与兼容上锥/环戾检查）；
  2. `Process / Obs`（转移系统与观察商映射 `q : S → O`，原生输出 `FiberSplit` 四值裁决）；
  3. `Modality & Linearity`（核内直接区分 `Pure(0)`、`Rehearsal(k)` 与线性消耗 `World` 的 `Cut`，把 `Cut`-in-`Rehearsal` 判为**核内类型错**）；
  4. 静态数学推导作为其中的 `0`-效应（`Pure(0)`）子片段，并向 Lean 导出定理。
- **真正优势：**
  1. `WIR-1` 的仿射/模态约束与 `CoverSite` 粘合直接进入**单层受信核**，消除 Foundation I 的 `WIR-1` TCB 绕过裂缝；
  2. `FiberSplit`（`缺`）与 `CoverTwistHolonomy`（`悖`）无需再套一层 `Prelude-0` 编码即可由核原生识别。
- **为什么在严格审计下被淘汰（四处硬伤）：**
  1. **「0-效应片段」并不比 `KERNEL-0` 小，它就是 `KERNEL-0` 本身：** 要在 0-效应片段内证明并核验 [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean)、[`FiniteLog.lean`](../../../formal/Dao/Core/Kernel/FiniteLog.lean)、[`JointKernel.lean`](../../../formal/Dao/Core/Kernel/JointKernel.lean)（含 `BestSound` 最大不动集的多态不直谓命题与带指标归纳族 `Trace` / `Reach`），0-效应片段**必须**保留依赖函数 `Pi`、受限大消去归纳族、宇宙层级 `imax` 与 `β/δ/ι/ζ/η` 归约。也就是说，Foundation II **一寸都没有缩小 μCIC**，只是把线性上下文分裂（substructural context splitting）、模态分级与覆盖片区判定器**硬加进**两个独立受信检查器（Key 1 与 Key 2）里！这会直接把双核推回 [`daoli-kernel-v2`](../../../wen/crates/daoli-kernel-v2/src/lib.rs)（`9,084` 行）的多态补丁泥潭，极大推高 `DE-29`（仅靠差分才能抓到的核漏洞）概率。
  2. **Key 3（Lean 4 导出）发生严重语义失配：** Lean 4 本身是直觉主义非线性 CIC，**原生既无仿射 `WorldToken` 也无 `Rehearsal` 模态**。要把 Foundation II 的非 0-效应证明导出到零公理 Lean 4，导出器必须把线性/模态原语重新翻译成类似 `World × ScopedState Epi F` 和 `Trace` 的编码——相当于在导出端**被迫重建一套 `Prelude-0`**，且丢掉「`KERNEL-0` 转换规则严格是 Lean 的子关系」这一条简单健全性担保。
  3. **仍旧抓不住 `S3-ADV-04`（`BayTraj.regen`），且制造「世界在核内」的幻觉：** 哪怕 `Process` 是核原语，用户依然可以在 0-效应片段定义一条把 `regen : Nat → Nat` 写死进状态类型的 `Process` 并宣称雪蟹满足它——核内依然看不到外部 NOAA 统计年口径；同时核内的 `Cut` 仍然只是符号句柄，碰不到宿主网络超时后的 `Indeterminate` 状态（[`review-neon §4.5`](review-neon.zh.md#L734-L741)）。把 `Cut` 放进核，反而容易滋生「核验收即物理安全」的 `DE-22` / `DE-26` 幻觉。

---

### 2.3 Foundation III：极小双原语核（纯演绎 `理` + 有类型转移/观测 `事/验`）+ 单一显式解释函子 `Φ`

- **最强形态：** 彻底承认 [`ONE-WEN.zh.md §2`](../wen-unification/ONE-WEN.zh.md#L67) 揭示的二元事实——**「无条件闭合的数学必然性（`理`）」与「有条件、有限窗、不可逆的现实与观察过程（`事/验`）」在本体与信任模型上是两种不同的原语**，不再强迫一方伪装成另一方：

```text
┌─────────────────────────────────────────────────────────────────────────┐
│ 原语 A · 纯演绎核 [KERNEL-0⁻ / 理] (静态、纯函式、不可变内容寻址)        │
│   · 仅 2 类条目: Def / IndDesc (彻底切除核内 Posit / Wall / posit_cone!) │
│   · 所有条件与载体全在显式望远镜 Δ_formal 中: FaceId(Δ_formal ⊢ C)       │
│   · Key 1 (NbE) + Key 2 (Clean Subst) 同字节校验 + Key 3 纯 Lean 导出    │
└────────────────────────────────────┬────────────────────────────────────┘
                                     │
         单一第一等接口 · 模型–世界解释函子 Φ (InterpFunctor / UseId)
         · 递归展开 Δ_formal 中透明结构字段 (含 BayTraj.regen / balance 等载体!)
         · 将每个未闭合参数/载体约束映射为 事/验 义务槽 (带单位/口径/时间窗/极性)
         · 任何一项为 未 / 悖 / Stale / Conflict → Φ 失灵，结论退回条件 理 (未)
                                     │
┌────────────────────────────────────▼────────────────────────────────────┐
│ 原语 B · 有类型转移与观测引擎 [事/验] (非 CIC、有限可判定、仿射、记账)   │
│   · 无依值类型/无 NbE: 仅有限 CoverSite 粘合/分裂、ScopedCharts 排练栈、  │
│     仿射单次 WorldToken + Cut 四态协议 (Prepared→Auth→Sub→Conf/Indet)、 │
│     Post-Cut Impact Notice 与非二值 ReceiptLedger (定/缺/悖/未/ValidWin) │
└─────────────────────────────────────────────────────────────────────────┘
```

- **核心机制拆解（为什么这比 Wave 4 更简单、更诚实）：**
  1. **将 `KERNEL-0` 进一步砍薄为 `KERNEL-0⁻`（`3` 类条目 → `2` 类）：**
     正如 [`KERNEL-0.zh.md §2.5`](../wen-unification/KERNEL-0.zh.md#L107) 与 [`§4`](../wen-unification/KERNEL-0.zh.md#L164) 早已指出的：「判型部件看不到墙，它只看到带类型的参数」。Foundation III 顺着这条理走到底——**把 `Posit`、`Wall` 和 `posit_cone` 全部移出证明核**！在 `理` 中，任何依赖观察、立场或外部设定的命题，一律只以显式参数望远镜 `Δ_formal ⊢ C` 的闭合形式入库。
     - **直接收益 A（消解 `P0-1`）：** 不再有「同一 `FaceId` 下两个隐藏体引用不同 `验 a` / `验 b`」的依赖污染问题（任何影响结论逻辑前提的设定都已在 `FaceId` 的公开 `Δ_formal` 中；同面多根只反映证明技巧差异，不改变外部依赖集）。
     - **直接收益 B（净化 Key 3 Lean 导出）：** 无需在导出器里做任何 `Posit` 拓扑排序与望远镜抽象，每条纯库条目 1:1 直接导出为 Lean 的 `def` / `inductive` / `theorem` / `opaque`。
  2. **终结 `Cut/Scope` 的三分裂与 `WIR-1` 的假安全：**
     关于过程、栈与覆盖的**一般数学定理**（如 [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean) 的 `pushPopRollbackExact`、`irrevCutEscapesRollback`）照常作为 `理` 中的纯库定理检查；而**具体的实时排练栈、有限 `CoverSite` 跨度检查与不可逆 `Cut` 执行**直接活在原语 B（`事/验`）的原生状态机里——**由 `事/验` 原生强制仿射 `WorldToken` 与 `Rehearsal` 禁 `Cut`，不再把每一次运行时动作强行编码成 `Prelude-0` `CanonicalBytes` 塞进 `KERNEL-0`！**
  3. **用单一解释函子 `Φ` 正面击破 `P0-3`（雪蟹）与 `P0-4`：**
     - 在 Wave 4 中，[`MultiSeasonRegen`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean) 因 `posit_cone = ∅` 漏过核内检查，只能靠 Layer 3 人工手写 `BridgePosit` 补救；
     - 在 Foundation III 中，**没有任何定理能绕过 `Φ` 声称现实结论**：`Φ` 机械展开 `Δ_formal` 中的透明结构体（例如展开 `b : BayTraj` 显露出 `stock`、`harvest`、`regen : Nat → Nat`、`harvestLe`、`balance` 五个槽位），强制为每个未在 `理` 内闭合的字段绑定 `事/验` 的 `EvidenceRequirement`（附时间/单位/口径/极性检验，封死 [`mirror/thermometer.py#L113-L119`](../../../mirror/thermometer/operational.py#L113-L119) 的 `P0-4` 跨命题误放）。`EBS-SNOW-CRAB-V1` 的 `11.304×` 残差直接击穿 `Φ(b.balance)` 与 `Φ(b.regen)` 为 `悖`，同时 `MultiSeasonRegen` 本身的纯 `理` 地位分毫不受污染。
  4. **也老实承认 `Φ` 的能力极限（反通胀）：** `Φ` 展开结构字段能自动堵住 `BayTraj.regen` 这类**型内显式载体假设**，但**不能**自动从 `Nat → Nat` 读出「`2018` 日历年 vs `2017/18` 季度口径」或「NOAA 调查漏计了底温迁出」——此类语境/单位/边界对齐仍必须作为 `Φ` 的显式世界侧声明由人或脚本登记并受回执核验（守 `DE-30` 与 `验 ⊭`）。

---

### 2.4 三方架构十维硬对照矩阵

| 对比维度 | Foundation I（Wave 4 现状） | Foundation II（过程/位点原生核） | Foundation III（`理` + `事/验` + `Φ`） |
|---|---|---|---|
| **受信核原语** | 7 项 / 5 级 / **3 条目（含 `Posit`）** | 依值演算 + 原生 `(Site, Process, Split, Cut)` 模态/线性 | **2 条目纯 `理`（`Def/IndDesc`）** + 轻量确定性 `事/验` 引擎 |
| **双核差分实现难度** | 低（Key 1+2 仅纯 CIC + 锥并集） | **极高**（Key 1+2 须同时独立实现线性模态分裂与位点判定，极易犯 `DE-29`） | **最低**（`KERNEL-0⁻` 纯 CIC 更小；`事/验` 无依值类型与 NbE） |
| **Lean 4 零公理导出（Key 3）** | 好（需在导出器重抽象 `Posit` 锥） | **差**（须把线性/模态原语逆译回 CIC 编码） | **最优**（无 `Posit`，`1:1` 映射 `def/inductive/theorem/opaque`） |
| **仿射 `World` 与 `Rehearsal` 隔离保证** | **存在裂缝**（靠非受信 `WIR-1` 守，`KERNEL-0` 本身不查） | 核内强制（代价是 TCB 膨胀） | **在 `事/验` 执行层原生强制**（不让非受信预处理器与非线性 CIC 互相擦屁股） |
| **同面多根墙污染（`P0-1`）** | 须靠 `FaceId/RootId/UseId` 三分与 `twin_gates` 替换解决 | 若核内含经验设定，仍需同样三分 | **源头消解**：`理` 无隐藏 `Posit`，依赖全显式在 `FaceId` 的 `Δ_formal` 中 |
| **雪蟹载体偷渡（`P0-3`）** | `KERNEL-0` 锥扫描必漏，靠外挂 `ApplicationRecord` 补救 | **依然会漏**（0-效应 `Process` 载体字段同样逃避设定） | **`Φ` 结构展开暴露载体槽位** + 单一世界侧绑定，无双轨分裂 |
| **四值裁决（`定/缺/悖/未`）纯度** | `KERNEL-0` 证数学四值 + Layer 3 判证据状态（易混淆，曾误写回执失败→`缺`） | 试图在同核内混合形式分裂与过程状态 | **清晰分层**：`理` 内只出数学见证；`事/验` 与 `Φ` 出证据态与可行动许可 |
| **日常定理书写礼仪税** | 高风险（`S1-STOP-1`：正常算术被迫配 `Cover/Alt` 与 `WIR-1`） | 极高（一切皆过程/位点） | **最低**：纯数学用干净 `理` 写；仅涉现实应用与落刀才走 `Φ` + `事/验` |
| **与 `v0.1` 倒置路线兼容性** | 需先建 5 个 crate 再收敛 | 须绿地推翻重写（重演 `DE-14`/`DE-32`） | **无缝兼容**：`v0.1` 先建 `事/验` + `Φ`（接现役 Lean 定理），随后按真实接口倒推极小 `KERNEL-0⁻` |
| **最大残余风险** | 5 个层互相胶着、维护成本高 | TCB 失控崩溃 | 若存在「证明内部必须耦合活 `Cut` 历史」的案例，`Φ` 分界线会被迫回流（见 §4 F-III-1） |

---

## 三、最终建议与从 `NATIVE-WEN-BLUEPRINT` 收敛的最小改刀点

**裁决：采纳 Foundation III，并以 `NATIVE-WEN-BLUEPRINT.zh.md` 的 `v0.1` 现实止血切片为第一落地步。**

这**不是**要求推翻 [`NATIVE-WEN-BLUEPRINT.zh.md`](NATIVE-WEN-BLUEPRINT.zh.md) 另起第 7 套绿地设计（严守 `DE-32`/`DE-33`），而是在蓝图现有的 3+1 收束上**做四刀减法与合并**，使其正式落入 Foundation III：

1. **Kernel 减法（Layer 1）：** 在启动 `M0` 时，把 `KERNEL-0` 中的第 3 类条目 `Posit`、`PositTag`、`posit_cone` 拓扑并集验证及其 Lean 导出抽象全部拿掉，收敛为 **纯 `2` 类条目（`Def`、`IndDesc`）的 `KERNEL-0⁻`**；[`daoli-wen-ti`](../../../wen/crates/daoli-wen-ti/src/wall.rs) 的 5 位墙不再迁入新版 `KERNEL-0⁻`（`理` 中唯一保留的标签只是纯库外部的来源注释，不进字节、不进 `FaceId`）。所有 `验 / 愿 / 闻` 标签全部归位到 **`Φ`（`ApplicationRecord`）的绑定槽**。
2. **停止把「活会话动作」硬降落进 `Prelude-0`（Layer 2 砍薄）：**
   - `Prelude-0` 仅保留**证明数学性质**所需的库定义（如 `SerialStream` 与 `CoverSite` 族，供 `S1-T1` 形式证明用）；
   - **日常受控书写与运行时排练/落刀**不再通过 `.wen1 → WIR-1 → Prelude-0 CanonicalBytes` 绕一大圈，而是由 **`事/验` 运行引擎**原生维护 `CoverSite` 有限校验、`ScopedCharts` 栈、仿射 `WorldToken` 与 4 态 `Cut`；仅当作者显式要对某段规程**证明**一般不变式时，才提取为 `理` 定理再经 `Φ` 回绑。这直接把 [`NATIVE-WEN-BLUEPRINT.zh.md §2.2`](NATIVE-WEN-BLUEPRINT.zh.md#L84) 担忧的 `S1-STOP-1` 礼仪税消解于无形。
3. **双轨合一（Layer 1 `Posit` + Layer 3 `BridgePosit` → 单一解释函子 `Φ`）：**
   - [`ApplicationRecord`](NATIVE-WEN-BLUEPRINT.zh.md#L179-L188) 升级为正式的 `InterpFunctor (Φ)`：强制读取 `(FaceId, RootId)` 的 `Δ_formal`（机械展开透明 `structure` 参数的所有字段），要求**100% 覆盖每个开放前提与载体约束**，并直连 `ReceiptLedger`（修复 `P0-4` 后的版本）。
   - `daoli-wen-inquiry`（`证/懂/说`）因此一分为二且更清晰：在 `理` 上做纯望远镜 `usage/shift/recognize`（产出经核检查的带洞余律 `未`）；在 `Φ` 上做现实适用检查、决前 `验路` 探针与 `deadline` 排序。
4. **保持执行顺序不变（`v0.1` 先行）：** 先不动新核，按 `NATIVE-WEN-BLUEPRINT.zh.md §5.3` 用 `事/验 + Φ` 原型跑通 `v0.1` 三真案（雪蟹 `S3-ADV-04` + `P0-4`、`prose_normative_s3` `解字`、`DE-18` 跨会话 `退`），让 `Φ` 的真实调用需求反过来锁定 `KERNEL-0⁻` 必须暴露的精确 `Δ_formal` 元数据接口。

---

## 四、可证伪失败检验（Falsification Tests）

按 [`AGENTS.md#when-to-continue`](../../../AGENTS.md#when-to-continue) 与 `DE-31`，以下三条明确检验只要任一命中，即立刻推翻本审计对应裁决并转向：

1. **检验 F-III-1（`理 ↔ 事/验` 可分性击穿检验 → 推翻 Foundation III）：**
   - **操作：** 拿 [`ONE-WEN.zh.md §6`](../wen-unification/ONE-WEN.zh.md#L188-L202) 的「明示后再选（belief-along-trace + deadline）」真实多步协议与雪蟹多季配额 `Cut` 场景，尝试按 Foundation III 拆为「`理` 中纯不变式定理 + `事/验` 运行态 + `Φ` 单步/窗口绑定」。
   - **推翻条件：** 若在真实多步决策中，**判定第 $k+1$ 步是否安全必须把第 $0..k$ 步的物理 `Cut` 状态机与 `CoverSite` 粘合过程重新塞进 `理` 的依值证明项内部才能由 `Φ` 放行**，导致 `事/验` 与 `理` 再次出现两份相同状态机（代码/规范膨胀超过直接写 Foundation I 的 `WIR-1`），或发生 **$\ge 1$ 例「`理` 证通过、`Φ` 绑定正确，但跨步衔接处漏放非法 `Cut`」** 的漏洞——则撤回 Foundation III，评估重回 Foundation I（加强 `WIR-1` 与 `Kernel` 合并）或受限 Foundation II。
2. **检验 F-III-2（`v0.1` 增量实证检验 → 推翻自定义 `KERNEL-0⁻ + Φ` 工程必要性，守 `DE-24`）：**
   - **操作：** 在 `v0.1`（C1–C3 + 与设计隔离的盲锁留出集）上，正面对比 **「Lean 定理 + 简单结构展开回执账本（无自研 `KERNEL-0⁻`）」** 与 **「`ProvenanceOnly` 基线」**。
   - **推翻条件：** 若以下两项之一发生——(a) 机械展开 `Δ_formal` 在真实案例中依然漏掉绝大多数致命失效（即真正的失效几乎全在 `2018` vs `2017/18` 这类形式类型之外的外部口径，使 `Φ` 对 `Δ_formal` 的自动结构展开相比人工清单毫无增量）；或 (b) 整个 `事/验 + Φ` 账本在盲锁留出集上不能显著击败 `ProvenanceOnly`（`p ≥ 0.05` 或良性误报反升）——则**立即停止自研 `KERNEL-0⁻` 与原生《文》全套扩张**，仅保留轻量回执与 `Post-Cut Impact Notice` 工具。
3. **检验 F-II-1（Foundation II 唯一翻案条件）：**
   - 仅当出现一种**无需完整 μCIC 即可表达 [`Dao.Core`](../../../formal/Dao/Core/Kernel/Observation.lean) 核心边界**的新型极小过程/位点演算，并且能实证同时做到：① 双独立核合计 `< 3,000` LOC 且随机差分 0 分歧；② 无需借用外部公理即可在 Lean 4 证明其转换/推导可靠性（`#print axioms` 为空）——才允许重新开启 Foundation II。否则不碰。

---

## 附：本轮实际核对范围与限制

- **已直读核对文件：** [`AGENTS.md`](../../../AGENTS.md)、[`docs/LOOP.md`](../../LOOP.md)、[`NATIVE-WEN-BLUEPRINT.zh.md`](NATIVE-WEN-BLUEPRINT.zh.md)、[`KERNEL-0.zh.md`](../wen-unification/KERNEL-0.zh.md)、[`KERNEL-0-PLAN.zh.md`](../wen-unification/KERNEL-0-PLAN.zh.md)、[`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md)、[`review-neon.zh.md`](review-neon.zh.md)、[`review-opus.zh.md`](review-opus.zh.md)、[`review-astra.zh.md`](review-astra.zh.md)、[`dead-ends-and-retractions.zh.md`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)（`DE-11..DE-33`）、[`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean)、[`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean)、[`FiniteLog.lean`](../../../formal/Dao/Core/Kernel/FiniteLog.lean)、[`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean)、[`CoproductAndCovering.lean`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)、[`JointKernel.lean`](../../../formal/Dao/Core/Kernel/JointKernel.lean)、[`Continuation.lean`](../../../formal/Dao/Core/Kernel/Continuation.lean)、[`Openness.lean`](../../../formal/Dao/Core/Kernel/Openness.lean)、[`Unit.lean`](../../../formal/Dao/Core/Kernel/Unit.lean)、[`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean)、[`wall.rs`](../../../wen/crates/daoli-wen-ti/src/wall.rs)、[`store.rs`](../../../wen/crates/daoli-wen-ti/src/store.rs)、[`verdict.rs`](../../../wen/crates/daoli-wen-dong/src/verdict.rs)、[`thermometer.py`](../../../mirror/thermometer/operational.py)。
- **未做事项：** 严格未读取同轮兄弟稿（`11`–`13`、`15`）；未创建或修改任何代码/Lean 文件；未运行 Cargo/Lean/Python 构建或测试套件。
