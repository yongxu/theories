# 《文》的最小正交元范畴体系：全仓切分审计、统一本体与五锚点压力测试

> **所属批次：** Wave 5 · 第一性原理元范畴独立推导（严格独立完成：未阅读同批 `11`、`12`、`14`、`15` 号文档）  
> **参考基线：** [`AGENTS.md`](../../../AGENTS.md)、[`KERNEL-0.zh.md`](../wen-unification/KERNEL-0.zh.md)、[`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md)、[`NATIVE-WEN-BLUEPRINT.zh.md`](NATIVE-WEN-BLUEPRINT.zh.md)、[`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean)、[`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean)、[`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean)、[`FiniteLog.lean`](../../../formal/Dao/Core/Kernel/FiniteLog.lean) 与红牌登记簿 [`DE-23`–`DE-31`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L130-L145)  
> **证据地位标注：** `[Dao 已证]`（仓内无公理 Lean 定理）、`[读码·已核]`（直接读源码或 JSON 账本核实）、`[实证锚点]`（仓内实测/原典记录）、`[构造/推演]`（第一性原理推导）、`[可证伪/开放]`（待后续实测检验或可推翻条件）。

---

## 零、一页总览：六个不可合并的元范畴、三条横贯纪律与五种操作

为终结历代《文》中「表面术语不断增殖、底层却把不能混的混在一起、把本是一体的拆成两半」的分裂病灶，本文件审计全仓四代范畴切分后，推导出**最小、正交且彼此可分离的六元范畴底座**（`[构造/推演]`，遵守 [`DE-30`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L144)：不宣称神学式的「终极穷尽」，而是为每一条边界给出仓内定理或故障反例，并附文末可证伪停机线）：

| 编号 | 元范畴 | 核心定义（回答什么原问题） | 在系统中的最小承载 | 绝不可合并的对象（隔离铁证） |
|---|---|---|---|---|
| **C1** | **理式 (`Form`)** | 什么推导仅凭构造与转换规则成立？ | `KERNEL-0` 的 7 项 / 5 层级 / 5 转换 / `Def`（含「律」）与严正性 `IndDesc` | ≠ `C4` 设定（[`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean) `验 ⊭` / `独 ⊭`）；≠ `C2` 表层图册（`M1-STOP-2`） |
| **C2** | **境域 (`Context-Atlas`)** | 当下可逆地持有何种前提、导入先验与片区覆盖？ | `Γ` 望远镜、`Prior₀`、统一图册 `ChartAtlas`（含 `CoverSite` 与 `ScopedCharts`） | ≠ `C3` 观窗（`语境 ≠ 观察窗`）；≠ `C5` 世行（[`SerialStream.lean#L391`](../../../formal/Dao/Core/Communication/SerialStream.lean#L391) `irrevCutEscapesRollback`） |
| **C3** | **观窗 (`Window`)** | 哪个商投影遮蔽了哪些差异、还缺什么、能否下判？ | 商映射 `obs : S → Q`、`Alt` 备选空间、有损封口 `lossyFaceSeal`、带见证四值裁决 `{定, 缺, 悖, 未}` | ≠ `C2` 境域（[`Observation.lean#L117`](../../../formal/Dao/Core/Kernel/Observation.lean#L117) `closedIffNotFiberSplit`）；≠ `C6` 外证回执态 |
| **C4** | **设定 (`Posit`)** | 哪条非推导的开放承诺正在支撑结论或世界绑定？ | 统一 `(PositId, Tag ∈ {验, 愿, 闻}, Pred)`（**合一流内 `Posit` 与桥接 `BridgePosit`**） | ≠ `C1` 理式（`理 ≠ 验 ≠ 愿`）；≠ `C6` 外证（一个 `Posit` 可对应 `0`/冲突/驳斥回执） |
| **C5** | **世行 (`World-Cut`)** | 哪个不可逆的现实对象被绑定或被不可逆地改变了？ | `WorldToken`（仿射单次消费）、`ApplicationRecord (UseId)`、四态 `Cut` 协议 | ≠ `C2` 境域（`可逆推演 ≠ 不可逆落刀`，[`SerialStream.lean#L225`](../../../formal/Dao/Core/Communication/SerialStream.lean#L225)） |
| **C6** | **外证 (`Receipt`)** | 外部观测或宿主运行究竟支持、模糊还是驳斥某条 `验` 设定？ | `RealityReceipt`（`Supports / Refutes / Straddles / Conflict / Unrun`、口径/单位/有效窗）与 `S2/S1` 适配器 | ≠ `C3` 形式四值（驳回桥设定不让纯理变 `缺`）；≠ `C4` 设定本身（堵死 `P0-4`） |

**三条横贯全系统的结构纪律（不是第 7 个元范畴，而是跨越 `C1`–`C6` 的不变量）：**
1. **三分内容寻址身份：** `FaceId`（锚定 `C1` 公开陈述） / `RootId`（锚定 `C1` 具体证明与所选 `C4` 锥） / `UseId`（锚定 `C5` 应用记录及其 `C4` 桥设定与 `C6` 有效窗快照）。
2. **`S2 / S1` 信任边界：** 自由文本解析、[`mirror/`](../../../mirror/legacy/mirror_core.py) 敞镜提议、`WIR-1` 展开器属**非信任 `S2`**；双核 `daoli-wen-kernel + check2` 与核验后的 `ReceiptAdapter` 属**受信 `S1`**，绝不倒置。
3. **只增纪年与留败：** 跨 `C1/C4/C5/C6` 的每次退场（`退` / `Delta::Tui`）、碰撞与已落刀影响均只增不擦（守 [`DE-18`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L116)、[`DE-32`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L153)）。

**五种操作模态（不是五个独立世界，而是上述 6 元底座上的操作）：**
- **证 (`Verify`)：** `C1 × C4 → Verdict ∈ {定, 缺, 悖, 未}`；
- **懂 (`Understand`)：** 对已准入 `(FaceId, RootId)` 查询 `C1` 中实际用到的 `C2` 子集、`shift` 消融余律与跨度 provenance；
- **说 (`Speak`)：** 从当下 `(C2, C3, C4)` 向库中 `(FaceId, RootId)` 做部分辨认，输出按 `理 / 验 / 愿` 分层的帕累托前沿、`FiberSplit` 见证、最粗 `验路` 与 `Cut` 期限；
- **行 (`Act`)：** 分流同一类型化步进机 `step : S → W → S`——可逆推演进 `C2` (`Rehearsal`)，现实落刀必经 `C5` (`UseId + 4-state Cut`)；
- **演化 (`Evolve`)：** 由 `C6` 撞墙驱动的只增账本流（`撞墙 → 解字 [查 C3 有损闭面] → 默认退 UseId → 可选开维 [标闻 + 预注册留出检验 ≤ 3] → 凝结 [+c_drift]`）。

---

## 一、全仓现有范畴切分审计

下表逐一审计仓内四套主要切分方案，明确指出「哪些切分被数学或事故证为必需保留」「哪些属于冗余或造成断裂的假分裂」：

### 1.1 `KERNEL-0` 切分（[`KERNEL-0.zh.md`](../wen-unification/KERNEL-0.zh.md)、[`KERNEL-0-PLAN.zh.md`](../wen-unification/KERNEL-0-PLAN.zh.md)）
- **现有切分：** `7` 种项（`Sort/Var/Ref/Pi/Lam/App/Let`）、`5` 种层级（含 `Prop = Sort(Zero)` 与 `imax`）、`5` 条转换（`βζδι` + `Π-η`），加上 **3 类条目**：`Def`（含「律」= 藏命题）、`IndDesc`（格式即严正性，含 `NominalTag`）、`Posit{验, 愿, 闻}`（含独立 `PositId`）。已果断删去 `Fix`、`Quote`、第 4 类条目「律」、第 4 面墙 `运` 与 `归`（[`ONE-WEN §7.1`](../wen-unification/ONE-WEN.zh.md#L223)）。
- **审计结论：**
  - **真核心（全部保留入 `C1` 与 `C4`）：** `Def + IndDesc` 足以生成构造性数学与库；`Posit` 作为「带标签且带唯一 `PositId` 的开放自由变元」把 `理` 与 `验/愿/闻` 在准入层干净切开，而判型器不看标签、只做依赖锥求并，非常干净。
  - **未尽之口（必须在核外补全，绝不塞回核内）：** ① `Posit` 仅覆盖了**显式声明在律内**的设定，管不到「把 0 公理纯 `理` 定理（如 `BayTraj`）套用到现实对象时藏在载体类型里的隐含前提」；② 核内没有连续流式覆盖（`CoverSite`）与不可逆落刀（`Cut`）的模态区分。

### 1.2 `ONE-WEN` 切分（[`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md)）
- **现有切分：** 单一判断 `境 Γ ⊢ 路 p : 结论 C`；**三物分立**（[`§2 L67`](../wen-unification/ONE-WEN.zh.md#L67)）：`语境`（嵌套、用完即撤）≠ `世界状态`（相继、提交即变）≠ `观察窗`（商映射，即本体稿本义之「境」）；**四值裁决** `{定, 缺, 悖, 未}`（[`§4.7`](../wen-unification/ONE-WEN.zh.md#L106-L112)）；以及基于同一判断的三种读法 `证 / 懂 / 说`。
- **审计结论：**
  - **最深洞见（完全保留）：** `ONE-WEN` 最早指出「不要强行合一语境、世界状态与观察窗」，并严格分清了 `缺`（有双边分裂或缺失中介见证）与 `未`（未搜到或尚缺义务，即 `unmapped_yet`）。
  - **现实断层：** ① 彼时仓库尚未落地统一机制，导致 `daoli-wen4-elab`（[`statement_fidelity_ledger.json`](../../../wen/spec/statement_fidelity_ledger.json)：`172/256` 骨架/模板）、`daoli-wen4-exec`（[`parser.rs#L967`](../../../wen/history/wen4-archive/daoli-wen4-exec/src/parser.rs#L967) 静默丢句）与 `daoli-wen-dong` 各自为政；② `ONE-WEN §2` 对「世界状态」「观察窗」尚未展开 `ApplicationRecord` 与非二值 `Receipt` 的闭环接口。

### 1.3 `SerialStream` 切分（[`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean)）
- **现有切分：** 四元组键控 `(Cover, w, Prior₀, Alt)`（[`ablationStep`](../../../formal/Dao/Core/Communication/SerialStream.lean#L52-L75)）；`ContractiveSync`（`Synced ↔ 联合商重置`，单射/双射步进永不同步）；`FalseConsensusAndCuts`（表面 `Prod.fst` 假共识 vs 决前探针 `preCutProbeRestoresShared` vs 吸收态 `irrevCutEscapesRollback`）；`CrossingVsStack`（`Span`、`ProperlyNested`、交叉 `(0,2)/(1,3)` 击穿栈嵌套并诱发 `FiberSplit`）；`ScopedCharts`（`ScopedState`、`ChartOp{inner, push, pop}`、`rollbackSeal` vs `lossyFaceSeal`）。
- **审计结论：**
  - **不可替代的定理锚点（`[Dao 已证]` `#[]` 公理）：** `irrevCutEscapesRollback` 证明了可逆试探栈与不可逆世界落刀不可合一；`crossingSpansNotProperlyNested` 证明了交叉跨度 `(0,2)` 与 `(1,3)` 不满足树状嵌套（`constantMapMergesPositions` 只说常映射分不出位置 0、2 与其余位置，与跨度无关）；`lossySealCreatesFiberSplit` 证明了有损封口必生纤维分裂。
  - **表层过载风险（[`review-opus §2.2`](review-opus.zh.md#L42-L50)、[`review-astra`](review-astra.zh.md#L562)）：** `ablationStep` 把 `cover, prior, alt` 写成 3 个 `xor` 比特，仅证了「步进依赖哪个键就得传哪个键」（`bareStreamExactIffKeyIndep`），并未证明受控表层语法必须把四元组逐句硬塞成 4 项样板。在我们的体系里，`(Cover, Prior₀, Alt)` 被还原为正交元范畴上的坐标投影，而非强加于所有算术表达式的语法税。

### 1.4 Wave 4 切分（[`NATIVE-WEN-BLUEPRINT.zh.md`](NATIVE-WEN-BLUEPRINT.zh.md)、[`review-astra.zh.md`](review-astra.zh.md)、[`review-opus.zh.md`](review-opus.zh.md)）
- **现有切分：**
  1. 撤回「六个不可约器官」（`DE-30`），收束为工程四层（Layer 1 `KERNEL-0` / Layer 2 `.wen1 + WIR-1 + 证懂说` / Layer 3 `ApplicationRecord + ReceiptLedger + Cut + 演化` / Layer 4 `mirror/`）；
  2. `FaceId / RootId / UseId` 三分身份（解决 Astra `P0-1`：`daoli-wen-ti`[`store.rs#L324`](../../../wen/crates/daoli-wen-ti/src/store.rs#L324) 硬拒 `DuplicateFace` 与 `daoli-wen-dong`[`verdict.rs#L224`](../../../wen/crates/daoli-wen-dong/src/verdict.rs#L224) 粘贴 `twin_gates` 的撕裂）；
  3. `ApplicationRecord (UseId)` + `BridgePosit` + `ReceiptLedger`（解决雪蟹 `P0-3` 0 公理载体漏洞，以及 `10` 把回执失败一律标 `缺` 的四值混淆）；
  4. `Cut` 四态协议（`Prepared → Authorized → Submitted → Confirmed|Failed|Indeterminate`）+ Post-Cut Impact Notice；
  5. `mirror/` 字节锁边界（`MIR-RRI-2` SHA-256 锁住 `mirror_core.py` & `action_gate.py`）+ `P0-4` 跨命题误放漏洞修复（[`thermometer.py#L113-L119`](../../../mirror/thermometer/operational.py#L113-L119)、[`receipt_adapters.py#L414-L426`](../../../mirror/verifiers/receipt_adapters/__init__.py#L414-L426)）。
- **审计结论：** Wave 4 工程架构极强，但在概念本体层仍留有**两处未彻底收口的术语裂口**：一是 `Posit`（核内）与 `BridgePosit`（应用记录）在名义上仍像两类不同实体；二是 Layer 2 中的 `CoverSite` 与 `ScopedCharts`（及 `(Cover, w, Prior₀, Alt)`）未在元范畴层明确收归同一 `ChartAtlas` 谱系。这两处正是下文第二节、第三节要彻底打通的关键。

---

## 二、第一性原理推导：六个正交元范畴与隔离铁证

### 2.1 为什么恰好是这六个元范畴？（生成原理推导）

从总纲「由已知求其所以然，由所以然推及未见」出发，任何有限理性主体（人或 AI）在「文」中做判断并改变世界，必须同时回答**六个彼此独立的问题**：

1. **凭规则能推什么？（`C1 · 理式 Form`）**  
   无歧义、上下文自足的形式构造与类型推导：`Sort / Var / Ref / Pi / Lam / App / Let`、5 种宇宙层级、5 条转换、`Def`（`transparent = false` 且 `ty : Sort(Zero)` 即「律」）与格式即严正性的归纳族 `IndDesc`（带 `NominalTag`）。**`C1` 不含名字、不含字符串、不含现实测量。**
2. **此刻在哪个局部作用域与覆盖关系里？（`C2 · 境域 Context-Atlas`）**  
   承载当前有效的局部假设链 `Γ`、导入先验集合 `Prior₀`（防 `B3` 跨学派同字异核冲突），以及将一维符号流切分、嵌套或交叉粘合的图册 `ChartAtlas`——包含可逆退栈的 `ScopedCharts`（`ProperlyNested` 特例）与跨度交叠粘合的 `CoverSite`（`CompatCocone`）。**`C2` 是可逆的、认识论层面的构境，绝不等于已发生的物理世界变更。**
3. **通过什么有损或无损的窗口看它，看到了什么裁决？（`C3 · 观窗 Window`）**  
   由观察商映射 `obs : S → Q`（等价关系 `Agree`）、显式未出场对比集 `Alt`（防 `B4` 盲区）与有损封口投影 `lossyFaceSeal` 共同构成。所有形式/局部判断经过 `C3` 后，落地为**带核内可查见证的四值裁决 `Verdict ∈ {定, 缺, 悖, 未}`**：`定`（闭合证明项）、`悖`（反驳项 `C → Empty` 或越界反例）、`缺`（双边 `FiberSplit` 不可分见证或明确缺失中介）、`未`（带洞望远镜余律 `Π missing, C` 或未定型记录）。
4. **哪些前提不是推出来的，而是立在那里的开放承诺？（`C4 · 设定 Posit`）**  
   统一一切未证明而立的假定：`Posit := (PositId, Tag ∈ {验, 愿, 闻}, Pred)`。唯一 `PositId` 防止同类型不同观察塌缩为 `refl`；三类墙标签严格划分认识论来源：经验边界（`验`）、价值/阈值立向（`愿`）、传闻/AI 提议（`闻`）。无论它挂在一条定理的内部依赖锥（原 `Posit`），还是挂在一次现实应用记录的载体桥接处（原 `BridgePosit`），**它在本体上都是同一个 `C4` 对象**。
5. **什么把规律落到具体世界，且落刀后不可反悔？（`C5 · 世行 World-Cut`）**  
   由仿射单次消费的 `WorldToken`、把 `(FaceId, RootId)` 绑定到具体 `WorldTarget` + `ValidityWindow` + `C4` 桥设定的 **`ApplicationRecord (UseId)`**，以及运行时四态不可逆协议 **`Cut`**（`Prepared → Authorized → Submitted → Confirmed | Failed | Indeterminate`）构成。一旦进入 `Submitted`，即受吸收态定理保护，不可凭 `C2` 回滚撤销。
6. **世界给出了什么非二值回执，且谁有资格采信它？（`C6 · 外证 Receipt`）**  
   外部观测、可重跑脚本或宿主执行返回的 **`RealityReceipt`**，其独立状态空间为 `{Valid(window), Stale, Refuted, Straddles, Unrun, Conflicted}`，必须经过命题归属、极性（`Supports` vs `Refutes`）、时空口径/单位与独立性四重校验。`C6` 运行在 **`S2`（非信任提议，如 [`mirror/native_wen_proposer.py`](NATIVE-WEN-BLUEPRINT.zh.md#L233)）与 `S1`（受信双核与强校验适配器）的严格分界之上**。

### 2.2 成对不可合并铁证矩阵（Pairwise Non-Collapsibility）

> **方法论声明：** 六元之所以正交，不靠文字修辞，而靠**逐对合并即触发已证定理矛盾或已知实测事故**。

| 不可合并边界 | 仓内定理 / 源码实证见证 | 若强行合并会发生什么致命故障 |
|---|---|---|
| **`C1 理式` ≠ `C4 设定` (`理 ≠ 验 ≠ 愿`)** | [`FiniteLog.exactRange`](../../../formal/Dao/Core/Kernel/FiniteLog.lean#L146) / [`Boundaries.agreeRefutesExactClassifier`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L48)（`验 ⊭`）；[`ParamIndep.notEntails`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L164)（`独 ⊭`） | 混淆「模型内 0 公理推演」与「开放未来成立 / 价值最优」，正是 [`ONE-WEN §3 L90`](../wen-unification/ONE-WEN.zh.md#L90) 误标墙及雪蟹 `S3-ADV-04` 漏放的根源 |
| **`C2 境域` ≠ `C5 世行` (`可逆推演 ≠ 不可逆落刀`)** | [`SerialStream.pushPopRollbackExact`](../../../formal/Dao/Core/Communication/SerialStream.lean#L347) vs [`irrevCutEscapesRollback`](../../../formal/Dao/Core/Communication/SerialStream.lean#L391)（`absorbingCutBlocksReturn`） | 在 `scope` 反事实推演中执行现实动作，或以为认识论回滚能恢复已枯竭的真实鱼群/雪蟹存量 |
| **`C2 境域` ≠ `C3 观窗` (`语境 ≠ 观察窗`)** | [`Observation.closedIffNotFiberSplit`](../../../formal/Dao/Core/Kernel/Observation.lean#L119)、[`wideningRefinesSeparates`](../../../formal/Dao/Core/Kernel/Observation.lean#L289)、[`Boundaries.extractorBlindspotWall`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L120) | 把「观察窗口太粗导致的不可分辨分裂（`缺`）」误判为「还没补充某个前提（`未`）」，且丢失 `Alt` 缺席对比信号（`B4`） |
| **`C3 观窗` ≠ `C5 世行` (`观察商 ≠ 世界变更`)** | [`SerialStream.surfaceSyncAllowsDecisionConflict`](../../../formal/Dao/Core/Communication/SerialStream.lean#L202)、`samplingDeadlineInstance` | 混淆「此刻还能看见什么」与「在截止期限前是否已经执行不可逆提交」 |
| **`C4 设定` ≠ `C6 外证` (`Posit ≠ Receipt`)** | [`mirror/thermometer.py#L113-L119`](../../../mirror/thermometer/operational.py#L113-L119) & [`receipt_adapters.py#L414-L426`](../../../mirror/verifiers/receipt_adapters/__init__.py#L414-L426)（Astra `P0-4` 实证） | 把「脚本可重跑且 `verified=true`（但极性为 `Refutes` 驳回雪蟹）」当成「前提为真」，跨命题误签 `EXACT_ON_DECLARED_CLASS`；或把桥被驳斥误标成定理 `缺` |
| **`C1 理式` ≠ `C2 境域` (`核内演算 ≠ 表层图册`)** | [`KERNEL-0 §2.1`](../wen-unification/KERNEL-0.zh.md#L53)、[`NATIVE-WEN-BLUEPRINT` `M1-STOP-2`](NATIVE-WEN-BLUEPRINT.zh.md#L413) | 若把 `CoverSite` / `ScopedCharts` / `Prior₀` 塞进受信核，将重演 [`daoli-kernel-v2`](../../../wen/crates/daoli-kernel-v2/src/lib.rs) `9,084` 行膨胀与非均匀归纳漏洞（[`DE-29`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L143)） |

### 2.3 三条横贯纪律：三分身份、信任分界与只增纪年

这三条纪律不新增元范畴种类，而是把 **C1–C6** 钉死在工程可重放轨上：

1. **三分身份与引用纪律（落实 [`review-astra` `P0-1`](review-astra.zh.md#L54-L120)）：**
   - `FaceId` 索引 **`C1` 公开契约**（演算版、公开签名/归纳描述、`NominalTag`；不包含隐藏证明与名字）；
   - `RootId` 索引 **`C1` 具体证明体 × 所选上游 `RootId` 列表 × 精确 `C4` `PositId` 集合 `posit_cone`**（仅命题条目与可观察等价接口允许一 `Face` 多 `Root`，消灭 [`store.rs#L324`](../../../wen/crates/daoli-wen-ti/src/store.rs#L324) 硬拒与 [`verdict.rs#L224`](../../../wen/crates/daoli-wen-dong/src/verdict.rs#L224) 粘贴 `twin_gates`）；
   - `UseId` 索引 **`C5` 现实应用记录**（`law_face, law_root, WorldTarget, BridgePosits (C4), ReceiptBindings (C6), ValidityWindow`）。
2. **`S2 / S1` 信任墙纪律（守 [`DE-24`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L131)、[`DE-27`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L141)）：**  
   任何来自 `S2`（[`mirror/native_wen_proposer.py`](NATIVE-WEN-BLUEPRINT.zh.md#L233) 提议、`.wen1` 展开器）的产物都**没有 `定` 的签章权**；`C1` 过双核加独立 `decompile()` + 语义变异测试方入 `S1`，`C6` 过四重口径极性校验方入 `ReceiptLedger`。
3. **只增纪年纪律：**  
   任何已入库的 `FaceId / RootId / PositId / UseId / RealityReceipt` 与 `Cut` 状态永不覆写删除；失效或退场只通过只增 `退` 事件（附 `heir` 与原因）与反向索引传播（[`store.rs#L287`](../../../wen/crates/daoli-wen-ti/src/store.rs#L287) `Delta::Tui` 理念核外化）。

---

## 三、诊断与消解三组人为撕裂

### 3.1 为何 `Posit` 与 `BridgePosit` 会分裂？如何统一？

- **病灶诊断（`[读码·已核]`）：**  
  在 [`KERNEL-0.zh.md`](../wen-unification/KERNEL-0.zh.md#L155) 中，`Posit` 被定义为「库内条目中的自由带标假定」，其典型场景是一条定理由 `axiom / posit` 起步；而 [`MultiSeasonRegen.lean#L105-L110`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L105-L110) 把封闭非负假设 `regen : Nat → Nat` 编码进结构体字段类型 `BayTraj`，使定理成为 **0 公理纯 `理`**（核内 `posit_cone = ∅`）。  
  [`10-conclusions`](10-conclusions-and-native-wen.zh.md#L75) 仅扫描核内 `posit_cone`，因而对雪蟹 `S3-ADV-04` 完全盲视；Wave 4（[`review-opus §3.1`](review-opus.zh.md#L63-L77)、[`NATIVE-WEN-BLUEPRINT §3.3`](NATIVE-WEN-BLUEPRINT.zh.md#L175-L192)）为堵此洞在 Layer 3 增设 `BridgePosit`，却保留了「核内 `Posit` vs 核外 `BridgePosit`」的两套命名与两套数据表错觉。
- **第一性原理统一（`[构造/推演]`）：**  
  `KERNEL-0 §4` 早已点破：**「设定和前提是同一样东西的开与闭」**。
  - **律内 `Posit`**：在构造 `RootId` 时尚未被 `Π`-抽象闭合的开放承诺；
  - **桥接 `BridgePosit`**：把一条已闭合的纯 `理`（`Π (x : Carrier), C x`）**重新实例化到现实对象 `W`** 时，为了证明 `W` 满足形式载体 `Carrier` 及其隐含不变量（以及预注册容差 `愿`）而**重新打开的开放承诺**。
  - 两者在数学与认识论上**完全是同一个元范畴 `C4 · 设定`**：同数据结构 `(PositId, PositTag ∈ {验, 愿, 闻}, TypedPred)`，共享同一套 `C6` 回执状态机（`未 / 缺 / 悖 / 验(ValidWindow)`）与同一条反向失效链 `PositId → {RootId, UseId} → Verdict/ActionPermit`。唯一区别仅在于**挂载点（`RootId` 内锥 vs `UseId` 应用边界）**，绝不分裂为两种本体。

### 3.2 为何 `Cover` 与 `Scope` 会分裂？如何统一而不破坏正交性？

- **病灶诊断（`[读码·已核]`）：**  
  在 [`02-scope-and-multiscale.zh.md`](02-scope-and-multiscale.zh.md#L216) 与 [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean#L233-L405) 中，存在两套看起来平行且摩擦的机制：处理交叉绑定（`互文`）与多断句的 **`CoverSite`**，以及处理局部试探回滚的 **`ScopedCharts`**（`push/inner/pop`）。[`07-adversarial-critique.zh.md`](07-adversarial-critique.zh.md#L43) 尖锐指出：Wave 2 把两者并排焊死，却给不出何时压栈、何时开交叠片的调度判据；而在四元组 `(Cover, w_t, Prior₀, Alt)` 中，`Cover` 又成了孤立的外部输入键。
- **第一性原理统一（`[Dao 已证]` + `[构造/推演]`）：**  
  [`SerialStream.lean#L241-L264`](../../../formal/Dao/Core/Communication/SerialStream.lean#L241-L264) 已经给出了精确的数学分水岭——**`ProperlyNested a b`**（两跨度不交或严格真嵌套）：
  1. **`Scope` 不是独立于 `Cover` 的另一个宇宙，而是 `ChartAtlas` 在「跨度满足 `ProperlyNested` 且处于可逆推演模态（`Rehearsal`）」时的树状 LIFO 特化。** 在此特化下，`CoverSite` 的重叠粘合退化为 `pushPopRollbackExact`（保存外栈并在退出时精确还原）。
  2. **一旦跨度违反 `ProperlyNested`（如交叉跨度 `(0,2)` 与 `(1,3)`，`crossingSpansNotProperlyNested`），就不能写成嵌套的单个 `Scope`**（若把所有位置并成一个值，位置之间的区别会丢失，见 `constantMapMergesPositions`；它没有证明任何压平都会如此）；此时 `ChartAtlas` 机械路由至一般 **`CoverSite` 重叠图册**，要求显式给出 `CompatCocone` 粘合见证（否则输出 `缺` 或 `悖` 或 `?h_glue`）。
  3. **把误焊进 `Scope` 的另外两件事剥回各自元范畴：**
     - `lossyFaceSeal`（只保留 `Prod.fst` 的有损封口）不是栈操作本身，而是退栈边界处施加的一次 **`C3 · 观窗` 商投影**（检查 `kept_preds` 封闭性，若撕裂即出 `lossySealCreatesFiberSplit` → `缺`）；
     - `cut`（世界变更）不是 `Scope` 的另一端，而是被 **`WIR-1` 硬性逐出 `Rehearsal` 模态之外的 `C5 · 世行` 动作**（`E_CUT_IN_SCOPE`）。
  4. **四元组 `(Cover, w_t, Prior₀, Alt)` 随之消融：** `w_t` 是步进算子/词元（驱动 `C1/C5`），`(Cover, Prior₀)` 即 `C2 · 境域`（片区拓扑与导入先验），`Alt` 即 `C3 · 观窗`（对比空间）。四元组不再是「第五种正交理论」，而是流式步进在 `C1/C2/C3/C5` 上的截面坐标。

### 3.3 为何 `证 / 懂 / 说 / 行 / 演化` 会分裂为五个不相容的世界？

- **病灶诊断（`[读码·已核]`）：**  
  仓库旧栈中这五件事确实裂成了五个互不相通的代码世界：
  - **证：** `daoli-wen4-elab`（含 [`elab.rs#L3552`](../../../wen/history/wen4-archive/crates/daoli-wen4-elab/src/elab.rs#L3552) 第 6 路模板与恒真骨架，[`DE-27`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L141)）+ `daoli-kernel-v2` + `daoli-wen-ti/li`；
  - **懂：** `daoli-wen-dong` 为绕过 `DuplicateFace` 被迫粘贴 95 行 `twin_gates`（[`verdict.rs#L224`](../../../wen/crates/daoli-wen-dong/src/verdict.rs#L224)）；
  - **说：** `daoli-wen-dong` 只产出 `定/未`、无法自主搜 `缺`（[`ONE-WEN §6 L175`](../wen-unification/ONE-WEN.zh.md#L175)），且缺少带 `Alt` 的 `验路` 探针与期限；
  - **行：** `daoli-wen4-exec` 另起一套无类型 `立运曰` 解析器，导致 `wen4-kernel` 静默丢弃 `24.71%` 子句（[`DE-28`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L142)）；
  - **演化：** `Delta::Tui` 混在 `wen-ti` 核内存储、`coalesce.rs` 绑死在 `daoli-wen-core`（无 DAG 去重且无 `c_drift`）、`StageOpenCert` 伪装在 `kernel-v2` 内部。
- **统一本体视图（`[构造/推演]`）：**  
  在六元正交底座上，**这五者不再拥有各自的解析器或真值体系，而是同一批底层对象上的五种操作模态**：

| 操作 | 读写哪些元范畴 | 输入与输出（全程过 `S1` 校验或只增记账） | 为什么绝不再裂 |
|---|---|---|---|
| **证 (`Verify`)** | 读 `C1, C4`；写 `C1` 库 + `C3` 裁决 | `(Γ, p, C)` 经 `WIR-1` 全量词元交代（零丢弃）→ 双核 `KERNEL-0` + `decompile()` 变异门 → `(FaceId, RootId, posit_cone, Verdict)` | 与 `行` 共享同一套 `C1` 项格式与类型检查，消灭第 6 路模板与双系统漂移 |
| **懂 (`Understand`)** | 只读 `C1, C2, C4` | 给定 `(FaceId, RootId)`：反推实际引用到的 `Γ/Prior₀/PositId`（`[充分]`；仅附独立性反例才标 `[最小]`）、`shift` 删前提产出的核验余律、`Cover/Scope` 跨度 provenance | 按 `RootId`（而非仅 `FaceId`）追溯，消灭 `twin_gates` 与跨根污染 |
| **说 (`Speak`)** | 读 `C1, C2, C3, C4, C5` | 将当前 `(Γ, Prior₀, obs, Alt)` 与库内 `(FaceId, RootId)` 辨认对齐：全对上产实例；部分对上产帕累托前沿（按 `理/验/愿` 三层严格隔离）+ `FiberSplit` 双半（`缺`）+ 最粗 `验路` 探针 + 距 `C5` `Cut` 期限 | `证` 查闭项，`说` 产带洞项与 `FiberSplit` 见证并交回 `证` 核验——两者共享同一项语言与四值契约 |
| **行 (`Act`)** | 模态分流：`C2` 可逆推演 vs `C5` 不可逆 `Cut` | 统一基于 `C1` 全类型化步进机 `step : S → W → S`：`scope` 内部走 `C2` 精确回滚（禁 `cut`）；现实行动必须建 `C5` `ApplicationRecord (UseId)`、实时核对 `C4×C6` 有效窗，再走四态 `Cut` | 彻底废除独立的 `立运曰` 无类型解析器，消除「编译通过但 `24.71%` 子句静默蒸发」的双轨灾难 |
| **演化 (`Evolve`)** | `C6 → C4 → C3/C5/C1` 只增流 | ① `C6` 撞墙标 `C4` 为 `悖/Stale` → 重开 `C5` `UseId` 为 `未` 并发 Post-Cut 通告；② `解字` 核查是否经过 `C3` 有损闭面；③ 默认 `退` 掉 `UseId`（保留纯 `理`）；④ 可选 `开维`（标 `闻` + `OpenDimCert` + 预注册留出检验，同域未凝上限 `3`）；⑤ `凝结`（DAG 去重 + `c_drift > 0` + 显式独立性）进 `C1` | 演化全部落在核外只增账本，不再污染 `C1` 极小核，且每步受 `DE-14`/`DE-18`/`DE-24` 硬停机约束 |

---

## 四、五大真实锚点压力测试（Stress Tests）

### 4.1 锚点 (a)：`闭蕴破证`（纯逻辑）

- **仓内锚点（`[读码·已核]` + `[Dao 已证]`）：** [`wen/wen-native/01_c1_four_laws.wenz#L144-L175`](../../../wen/wen-native/01_c1_four_laws.wenz#L144-L175)（`agree_refutes_closed_cert`）、[`wen/bridges/AgreeRefutesClosedCert.lean`](../../../wen/bridges/AgreeRefutesClosedCert.lean)、[`Observation.lean#L258-L266`](../../../formal/Dao/Core/Kernel/Observation.lean#L258-L266)（`agreeRefutesClosedCert`）。
- **六元体系拆解与通过验证：**
  1. **`C1 理式`：** `闭蕴破证` 是一条 `Def`（`transparent = false`, `ty : Sort(Zero)` = 「律」），其望远镜 `Γ` 显式列出 `(U, Agree, PropU, u1, u2, hAgree, hYes, hNo, cert, hClosed)`，构造三合取证明项。
  2. **`C4 设定`：** `posit_cone = ∅`（纯 `理`）。虽然命题内容谈论观察等价 `Agree` 与证书 `cert`，但**墙标签标记的是认识论依赖来源而非主题词**——六元模型从结构上禁止重演 [`ONE-WEN §3 L90`](../wen-unification/ONE-WEN.zh.md#L90) 把「`验不推常` / `独不推义`」误标成 `验/愿` 墙的错误。
  3. **`C2 境域` & `C3 观窗` & `说`：** 当实际处境只给了前 9 项而缺 `hYes : PropU u1` 时（见 [`NATIVE-WEN-BLUEPRINT` 案例一](NATIVE-WEN-BLUEPRINT.zh.md#L279-L291)），`说` 不得乱判 `定` 或 `缺`，而是交给 `C1` 双核检验一条带洞余律 `Π (hYes : PropU u1), RefutePair cert`（`C3` 裁决为 `未`），并输出最粗 `验路` 问题：`PropU u1` 是否成立？
  4. **多根同面检验：** 若为同一公开陈述提交第二份证明实现 `RootId_B`，`FaceId` 保持不变、`RootId` 精准切换，彻底告别 `DuplicateFace` 硬拒与 `twin_gates`。

### 4.2 锚点 (b)：`民可使由之不可使知之`（无标点多覆盖）

- **仓内锚点（`[实证锚点]` + `[Dao 已证]`）：** [`04-classical-text-anatomy.zh.md#L96-L112`](04-classical-text-anatomy.zh.md#L96-L112)（对抗例 `B1`）、[`FiniteLog.lean#L71-L102`](../../../formal/Dao/Core/Kernel/FiniteLog.lean#L71-L102)（`PrefixSplit` / `splitPassesBad`）。
- **六元体系拆解与通过验证：**
  1. **`S2` 原始字流 ≠ `C1`：** 10 字无标点序列本身只是非信任 `S2` 输入（进入 `mirror/native_wen_proposer.py`），绝不直接进 `KERNEL-0` 强行定型。
  2. **`C2 境域` 显影互斥覆盖：** 同一字流合法诱导两套不兼容的 `Cover` 切分：
     - `Cover_A`：`[民可使由之] [不可使知之]`（`可` 为助动词，整体为禁令）；
     - `Cover_B`：`[民可] [使由之] [不可] [使知之]`（`可` 为条件谓词，整体为分岔启发）。
  3. **`C3 观窗` 判定为精确 `缺`（`FiberSplit`）：** 在「无标点原始字流」这一粗糙观察商映射 `obs_raw` 下，`obs_raw(Reading_A) = obs_raw(Reading_B)`，而目标规范谓词 `AllowUnderstand` 一真一假（精确实例化 `PrefixSplit`）。六元体系**诚实判为 `缺`（附双边覆盖见证 `(Cover_A, Cover_B)`）**，既不靠启发式猜一个「唯一正解」，也不隐瞒另一半可行解（守 `splitPassesBad` 与 [`DE-23`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L130)）。
  4. **`C4 设定` 消解路径：** 在受控入口 `.wen1` 中强制作者写死 `Cover` 边界（从源头堵死歧义）；若在语料标注中择一而读，必须显式记入一条带出处的 `闻`/`验`（学派先验 `Prior₀`）或 `愿`（政策选择）`Posit`，绝不可冒充纯 `理`。

### 4.3 锚点 (c)：`秦时明月汉时关`（交叉绑定 / `互文`）

- **仓内锚点（`[构造/推演]` + `[Dao 已证]`）：** [`02-scope-and-multiscale.zh.md#L131-L135`](02-scope-and-multiscale.zh.md#L131-L135)、[`SerialStream.lean#L235-L264`](../../../formal/Dao/Core/Communication/SerialStream.lean#L235-L264)（`Span`、`ProperlyNested`、`crossingSpansNotProperlyNested`、`constantMapMergesPositions`）。
- **六元体系拆解与通过验证：**
  1. **为什么单树 `Scope` 必败：** 若按相邻字序强切成两棵互斥树 `[秦时 明月]` 与 `[汉时 关]`，语义退化为错误的字面拼凑；若把语义依赖写成交叉跨度 `(0, 2)`（`秦时—汉时`）与 `(1, 3)`（`明月—关`），`crossingSpansNotProperlyNested` 直接证伪了 `ProperlyNested`，而若压平时把所有位置并成一个值，就分不出哪些位置相关（`constantMapMergesPositions` 只证了这种常映射的情形）。
  2. **统一 `C2 境域`（`ChartAtlas`）的无缝路由：** 由于跨度不满足 `ProperlyNested`，`C2` **自动不走 LIFO `Scope` 栈**，而是切入一般 **`CoverSite` 交叠图册**：建立时间维片区 `U_time = [秦时, 汉时]` 与物象维片区 `U_obj = [明月, 关]`（或交叉跨度 `[0..2]` 与 `[1..3]` 的笛卡尔乘积重叠域），经 `CompatCocone` 粘合为直积语义 `(秦时 ⊕ 汉时) × (明月 ⊕ 关)`。
  3. **向 `C1` 与 `C3` 的干净降落：** 粘合结果通过 `Prelude-0` 的普通 `CoverSite` / `Prod` 归纳项进入 `C1`（`KERNEL-0` 零新增算子）；`C3` 按 `Glued / Ambiguous / Incompatible / Unknown` 返回相应见证，且 `C5 世行` 全程不介入。

### 4.4 锚点 (d)：`EBS-SNOW-CRAB`（`BayTraj.balance` 0 公理纯定理 vs `11.304×` 现实崩盘）

- **仓内锚点（`[Dao 已证]` + `[实证锚点]` + `[读码·已核]`）：** [`MultiSeasonRegen.lean#L105-L110`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L105-L110)（`BayTraj.balance`）、[`PREMISE-REJECTION.md`](../../../empirical/ecological/ebs-snow-crab-v1/PREMISE-REJECTION.md)、[`verify_balance_rejection.py`](../../../empirical/ecological/ebs-snow-crab-v1/verify_balance_rejection.py)、[`receipt_adapters.py#L397-L434`](../../../mirror/verifiers/receipt_adapters/__init__.py#L397-L434)、[`thermometer.py#L113-L129`](../../../mirror/thermometer/operational.py#L113-L129)。
- **为什么旧方案漏放、六元体系如何一次性击穿：**
  1. **`C1 理式` 纹丝不动：** `MultiSeasonRegen` 把非负闭合补充 `regen : Nat → Nat` 写进了结构体 `BayTraj` 的字段类型，因此是 **0 公理纯 `理`**（`posit_cone = ∅`）。现实生态崩溃**没有推翻**这条条件定理，它在 `C1` 中依然是 `定`（[`PREMISE-REJECTION.md#L16`](../../../empirical/ecological/ebs-snow-crab-v1/PREMISE-REJECTION.md#L16)）。
  2. **`C5 世行` + `C4 设定` 强制显影载体偷渡洞（封死 `S3-ADV-04`）：** 任何声称「`MultiSeasonRegen` 适用于 `EBS 2018–2021`」的世界论断，在 `C5` 中必须建立 `ApplicationRecord (UseId)`，把隐含在 `Nat` 载体里的边界全部显式登记为统一的 **`C4 · 设定`**：
     - `bp1 (验)`：季间非负闭合平衡 `stock(k+1) ≥ stock(k) - harvest(k)`；
     - `bp2 (验)`：NOAA 调查存量与商业上岸统计的年份/口径一致；
     - `bp3 (愿)`：预注册允许未建模损耗容差阈值（价值立向，守 `独 ⊭`）。
     无 `UseId` 的裸定理世界外推直接停在 `未`。
  3. **`C6 外证` 双向碰撞与根除 `P0-4`：** `verify_balance_rejection.py` 与 `receipt_adapters.py` 复算 `2018–2021` 调查骤降 `1,400M lbs` vs 累计商业捕捞 `123.85M lbs`，净残差 `1,276.15M lbs` 达累计捕捞的 **`28000 / 2477 ≈ 11.304×`**，将 `bp1` 的回执标为 `Refutes`（`standing = "FEILI"`）→ **`bp1 = 悖`**；同时旧报告年度键（`"2017/18".."2020/21"`）与验证器日历年键错位使 `bp2 = Stale / 未`。因 **`C6` 严格校验 `(proposition_match && polarity == Supports && scope_aligned)`**，雪蟹驳斥回执虽 `verified=true`，却**绝不可能**跨命题把无关的 `thermometer` 表误签为 `EXACT_ON_DECLARED_CLASS`（堵死 `P0-4`）。
  4. **`C3 观窗` 四值不混淆 + `C5` 不可逆通告 + `演化`：**
     - `bp1 = 悖` 使 `UseId` **撤销实例化并退回带失效桥梁说明的 `未`**（既不放行 `定`，也不冒充持双边分裂见证的 `缺`）；同时诚实放行承认拒斥的 `S3-BEN-10`；
     - 若此前已有 `2019` 配额 `Cut` 进入 `Submitted/Confirmed`，`irrevCutEscapesRollback` 触发 **Post-Cut Impact Notice**；
     - 演化通道默认**`退` 掉本次 `UseId` 应用**，而非自动编造新维（防 `DE-14` 本轮）；只有外部生态学提出新维度并附预注册可输留出检验时才允许标 `闻` 申请 `开维`。

### 4.5 锚点 (e)：`DE-28`（`stage1 == stage2 == stage3` 伴随 `24.71%` 静默子句丢弃）

- **仓内锚点（`[实证锚点]` + `[读码·已核]`）：** [`dead-ends-and-retractions.zh.md#L142`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L142)（`DE-28`）、[`exec_noop_ledger.json#L5-L53`](../../../wen/spec/exec_noop_ledger.json#L5-L53)、[`docs/LOOP.md#L23`](../../LOOP.md#L23)（`L3`）。
- **六元体系拆解与根治：**
  1. **病灶定位（跨越 3 个元范畴的混淆）：**
     - *表层与执行分家（`行` 脱离 `C1`）：* 旧 `daoli-wen4-exec` 在 `KERNEL-0` 之外另起无类型 `立运曰` 解析器，导致 Round 2B 修复后 `wen4-kernel` 仍有 **`194 / 785 = 24.71%`** 子句静默落入 `NoOp`/跳过并伴随 `211` 次回落（全量 `16` 文件合计 **`368 / 4,038 = 9.11%`** 丢弃、**`482`** 次回落读零/其他）；
     - *`C3 观窗` 盲区与 `C6 外证` 偷换：* [`docs/LOOP.md#L23`](../../LOOP.md#L23) 记录 `stage1 == stage2 == stage3` 在字节上已完全一致。在「忽略未识别子句、只看编译产物字节」的粗糙窗口 `obs_selfhost` 下，丢失 `24.71%` 语义与完整保留语义位于**同一根纤维**上（`extractorBlindspotWall`）；把自举不动点哈希当成「语义保真回执」，正是在 `C6` 上犯了 `S3-ADV-11/12` 式的可重跑不等于忠实（[`review-opus §3.3`](review-opus.zh.md#L95-L99)）。
  2. **六元体系如何彻底杀死 `DE-28`：**
     - **取消独立的 `立运曰` 解析器：** 可执行步进函数直接写为 `C1` 里的全函数 `step : S → W → S`（`行` 与 `证` 共用同一份 `C1` 项），从根本上消灭双轨解析；
     - **在 `S2 → S1` 降落接口（`C2` / `WIR-1`）立硬不变量：** 输入源码的每一个字节跨度必须**全量交代**进 `{Semantic | Structural | CommentOrWhitespace | Unresolved | ExplicitReject}`，遇未识别子句或未绑定字段**当场报错或退回无类型化 `未` 洞**，严禁 `NoOp` 与静默读 `0`（`dropped == 0`）；
     - **降级自举不动点并补齐保真回执（`C3 + C6`）：** 在六元账本里，`stage1 == stage2 == stage3` 最多只代表「确定性复现」，对「陈述保真」记为 **`Unrun / Incomplete`（`未`）**；唯一能作为 `Supports` 回执的是**独立 `decompile()` 逆投影 + 语义变异测试**（任改一子句/臂体/前提，输出 `FaceId` 必须变化或报错，否则阻断）。

---

## 五、诚实边界与可证伪停机条件（`DE-30` Compliance）

本文提出的六元正交体系（`C1 理式`、`C2 境域`、`C3 观窗`、`C4 设定`、`C5 世行`、`C6 外证`）**不是**宣称「世界只能有六个元素」的先验形而上学。下列任意一条真实观察出现，即构成推翻或修正本设计的**硬反例（`[可证伪/开放]`）**：

1. **正交性被击穿（可继续化简）：** 若能在不违背 `验 ⊭`、`独 ⊭`、`irrevCutEscapesRollback` 与 `P0-4` 极性校验的前提下，构造出把任意两个元范畴彻底合并且所有 5 个压力锚点依然全过的更小集合（例如 `5` 元），本体系应立即缩编。
2. **完备性不足（必须扩元或扩核）：**
   - 若库内实际涌现出一种条目/约束，其准入或解除规则既不能化归为 `C1` 构造证明、也不能用 `C4 {验, 愿, 闻}` 加上 `C6` 检查器/口径集合表达（[`ONE-WEN §7.1`](../wen-unification/ONE-WEN.zh.md#L230)）；
   - 或在 `M0/M1` 落地中发现受控 `.wen1`（`C2`）无法在「非嵌套 `IndDesc` + 3× 礼仪税红线（`S1-STOP-1`）」内写出 `SerialStream` 与真实多跨度句子（[`review-opus §2.2`](review-opus.zh.md#L51)）。
3. **无基准增益（`DE-24` 红线）：** 若在盲锁留出集或 `v0.1` 三真案对照中，整套结构未能比「`B5c_provenance_only` / 人工前提备忘录 + `rg`」多抓出真实错位而反而制造更高误报疲劳，应立即停止语言层扩张，仅保留轻量化 `C4 × C6` 应用–回执账本（[`NATIVE-WEN-BLUEPRINT` `v0.1-STOP`](NATIVE-WEN-BLUEPRINT.zh.md#L385)）。
