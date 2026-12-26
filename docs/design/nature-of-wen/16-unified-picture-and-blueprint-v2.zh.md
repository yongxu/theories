# 统一全景与原生《文》蓝图 v2（Wave 5 终局综合与底座裁决）

> **状态提示：** 本文已依次经 Cycle-A/B 审阅修订为 [`19-blueprint-v3.zh.md`](19-blueprint-v3.zh.md) 与终定收敛版 **[`22-blueprint-v4.zh.md`](22-blueprint-v4.zh.md)**（请以 V4 规格与 `v0.1` 起手方案为准）。
> **日期：** 2026-12-17  
> **地位：** Wave 5 五轨独立深度重构与 Codex Astra (`gpt-6.3-astra`, `high`) 审阅的终局综合；对 [`NATIVE-WEN-BLUEPRINT.zh.md`](NATIVE-WEN-BLUEPRINT.zh.md)（下称 **v1**）执行本体修正与底座收敛，确立 **Foundation III** 统一规范与 **v2** 修订清单。  
> **工作区基线：** `HEAD = 980210efc5a2c1e5b4e70a393bd85db56e00ddbb`（修正 v1 第 5 行声明的 `cda2dfaf...`）。  
> **红线声明（[`AGENTS.md`](../../../AGENTS.md)、[`DE-14`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L105)、[`DE-18`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L116)、[`DE-23`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L130)、[`DE-24`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L131)、[`DE-27`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L141)–[`DE-33`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L154)）：** 本文不推翻重起第 7 套绿地重写，而是在 v1 上切除假分裂、统一语义接口；严格区分 `[已证]`（`formal/Dao/` 零公理 `Init` 定理）、`[实证/读码]`（仓内脚本与源码实核）、`[构造/规范]`（数学与工程规格）与 `[可证伪边界]`。  
> **综合来源：** [`11-root-cause-fragmentation.zh.md`](11-root-cause-fragmentation.zh.md)、[`12-complete-topo-dynamics.zh.md`](12-complete-topo-dynamics.zh.md)、[`13-fundamental-categories.zh.md`](13-fundamental-categories.zh.md)、[`14-foundation-tension-audit.zh.md`](14-foundation-tension-audit.zh.md)、[`15-deep-review-astra.zh.md`](15-deep-review-astra.zh.md)。

---

## 一、为什么之前几代《文》（含 Wave 4 蓝图）总会割裂：概念与范畴的根病灶

历代《文》反复分裂成「证明核 / 执行编译器 / 展开器 / 账本 / 敞镜 / 演化引擎」六七套互不认账的子系统，**根本病灶不是 Rust 代码债务，而是两层叠加的错误假设**：

### 1.1 总病理：「非法坍缩 ↔ 过度割裂」摆锤（[`11`](11-root-cause-fragmentation.zh.md#L9-L26)）

每一代设计都沿着同一条轨迹来回摆动：
1. **先做「非法坍缩」**——把定理明确禁止合并的东西硬塞进同一个概念或数据结构：把纯演绎成立（`理`）当作现实成立（`验`），把价值立向（`愿`）混作动力学推论，把可逆认知推演混作不可逆物理落刀（`Cut`），把 `FaceId`（陈述契约）、`RootId`（证明实现）与 `UseId`（现实应用）混为一槽，或把无括号文言修辞直接当成无歧义逻辑语法（`DE-23`）。
2. **漏水爆雷后，反向做「过度割裂」**——为了堵洞，把原本是同一个结构的东西劈成几套互不相通的系统：因为一般递归会击穿逻辑一致性，就把「程序执行（`立运曰`）」整条劈成另一门无类型语言（[`daoli-wen4-exec`](../../../wen/history/wen4-archive/daoli-wen4-exec/src/parser.rs) 静默丢弃 `368/4,038` 子句、`482` 次读零回落，[`DE-28`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L142)）；因为外部前提会变化，就把算子条件从类型参数剥离成无类型字符串树（[`daoli-kernel-v2`](../../../wen/crates/daoli-kernel-v2/src/lib.rs) `PrecondHeader`）；因为文言难解析，就在 6 处各自长出读法和骨架模板（`172/256` 假保真证书，[`DE-27`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L141)）。

### 1.2 最深未明言前提：把静态 CIC 类型核（`KERNEL-0`）当成整个系统的唯一第一性底座（[`14`](14-foundation-tension-audit.zh.md#L11-L47), [`15`](15-deep-review-astra.zh.md#L20-L93)）

[`KERNEL-0.zh.md`](../wen-unification/KERNEL-0.zh.md#L208) 认为「核不变，动力学只是核外读法」。Wave 4 蓝图 v1 虽然撤回了「六器官不可约」（`DE-30`）、建立了 `FaceId/RootId/UseId`、修正了 `P0-4` 与 `v0.1` 顺序，却依然保留了 **`3+1` 工程分层**，导致六处未愈合的裂口仅被包进了更整洁的 Rust crate 与 JSON Schema：

| v1 未愈合病灶 | 直接根因与源码/定理实证 | 为何这必然导致下一次分裂 |
|---|---|---|
| **1. `3+1` 混淆四条非正交轴**（[`15 §3.1`](15-deep-review-astra.zh.md#L66-L93)） | Layer 1（信任边界）、Layer 2（语法/IR/搜索）、Layer 3（世界应用/治理/动作）、Layer 4（输入源）是工程分工，不是正交语义范畴；`Cut` 横跨全部四层。 | 动力学被劈在 Layer 2（`WIR-1` `WorldToken`/`ScopedCharts`/`Trace`）与 Layer 3（`ApplicationRecord`/4 态 `Cut`/`ReceiptLedger`）之间，**两者没有共同的 `Process/Observation` 语义**。 |
| **2. `WIR-1` TCB 绕过裂缝**（[`11 W1`](11-root-cause-fragmentation.zh.md#L100-L102), [`14 §1.2`](14-foundation-tension-audit.zh.md#L41)） | `KERNEL-0` 非线性且无模态；v1 让**非受信**的 `WIR-1` 检查仿射 `WorldToken` 与 `Rehearsal` 禁 `cut`，再把一切抹平降落成普通 `Prelude-0` `Trace` 项。 | 一旦越过 Layer 2 → Layer 1 边界，双核（Key 1/2）根本不核查仿射与模态不变式；且日常每次操作都要降成深层 `Prelude-0` 项，直接推高 `S1-STOP-1`（3× 礼仪税）。 |
| **3. `Posit` vs `BridgePosit` 双轨与无守卫的模型对应**（[`11 W3`](11-root-cause-fragmentation.zh.md#L108-L113), [`15 §3.4, §4.2`](15-deep-review-astra.zh.md#L179-L219,L404-L503)） | `KERNEL-0` 有核内 `Posit` 与 `posit_cone`，Layer 3 又新建平行的 `Vec<BridgePosit>`；且 `ApplicationRecord` 只靠人/AI 手填列表，没有检查「原律类型经这些桥后凭什么推出目标现实主张」。 | Astra 直接击穿了 v1 §4 案例二：**从一般 `BayTraj`（模型 A）跳到 `FisheryParams` 的 `harvest ≤ regenGain`（模型 B），漏掉了必要条件 `broodMin + harvest ≤ initStock`**（手算反例 `initStock=6, broodMin=5, harvest=2, regenGain=2, floor=5`）；并把 `1400/123.85 ≈ 11.304` 与 `1276.15/123.85 ≈ 10.304` 混为一谈。即便回执全绿，对应关系本身也可以是错的。 |
| **4. 案例一传感器自相矛盾与类型错配**（[`15 §4.1`](15-deep-review-astra.zh.md#L343-L401)） | v1 §4 案例一中 `North`（`0,2`）与 `South`（`1,3`）在重叠 `[1..2]` 逐点相反（`?h_sensor_agree` 对该组截面已是 `悖` 而非开放洞）；`ScopedState (Prod Bool Bool) Bool` 与 `save id` 不满足 `pushPopRollbackExact` 的 `ScopedState S S` 类型约束。 | 表明 v1 没有把「指定截面相容性」「全局存在性」「对当前任务同答」分开，也没有按真实类型签名统一约束 `ScopedCharts`。 |
| **5. `LossySeal` 与执行轨迹缺少后续保持（`Continuation.Same`）与宿主对应**（[`15 §3.3, §5.6`](15-deep-review-astra.zh.md#L149-L176,L763-L853)） | v1 `kept_preds` 只查当前谓词对 `face` 的封闭性；`WIR-1 → Prelude-0` 只管 `Trace` 存在，不管宿主实际执行是否保持可观察结果。 | Astra 构造 `swap(x,y)=(y,x)` 反例（`q(x,y)=x, P ↔ x=true`）：`s=(0,0), t=(0,1)` 当前同答，但一步 `swap` 后分裂；`C09` 执行得 `4` 证得 `10` 的执行保真裂缝在 v1 被冻结推迟（[`11 W5`](11-root-cause-fragmentation.zh.md#L119-L121)）。 |
| **6. 身份不可变性与四维度裁决混写，以及演化双尺混同**（[`11 W6`](11-root-cause-fragmentation.zh.md#L123-L125), [`15 §3.6, §9`](15-deep-review-astra.zh.md#L280-L306,L1246-L1281)） | `UseId` 一方面称不可变、一方面自带可变 `status`；回执、应用、行动四态仍未彻底分开；`开维`（语义破盲）与 `coalesce.rs`（语法 DAG 压缩）量着两把尺子。 | 允许同一个 `UseId` 悄悄变态，或混淆「某证明根过期」与「整个命题退场」。 |

---

## 二、「文」的完整拓扑与动力学全景图（零伪术语、真数学）

彻底废弃伪几何修辞（光滑流形、切丛、曲率、Morse 临界点、未定义度量 $\prod \lambda_k \to 0$，守 [`07`](07-adversarial-critique.zh.md)）。在受控表达、证明、过程、观察、现实应用与承诺这一完整问题域内，「文」的数学本体是一套**双层带纤维观察站点转移系统（Two-Layer Fibered Observation-Site Transition System）** $\mathfrak{W}$ `[构造/规范]`（综合 [`12`](12-complete-topo-dynamics.zh.md) 与 [`15 §5`](15-deep-review-astra.zh.md#L506-L965)）：

$$\mathfrak{W} = \Big(\,\underbrace{(W, \text{Act}, R_{\text{world}}, D)}_{\text{过程与容许经历}},\;\; \underbrace{(\text{Epi}, F, \text{ScopedState})}_{\text{可逆认识试探层}},\;\; \underbrace{(\pi, \tau_\pi, \Omega(\mathcal{P}))}_{\text{划分拓扑与承诺格}},\;\; \underbrace{\mathcal{C}_{\text{site}}}_{\text{离散覆盖站点}},\;\; \underbrace{\text{Same}_{\text{future}}}_{\text{后续等价与更新封闭}},\;\; \underbrace{\mathcal{T}_{\text{key}}}_{\text{键控转移算子}}\,\Big)$$

### 2.1 空间与开集：两条真实的离散拓扑 `[已证]`
1. **划分观察拓扑 $\tau_\pi$（[`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean#L36), [`FiniteLog.lean`](../../../formal/Dao/Core/Kernel/FiniteLog.lean#L71)）：**  
   设 $X \subseteq \Sigma = W \times \text{ScopedState}(\text{Epi}, F)$（或容许轨迹空间 $D \subseteq \Omega$），有限观察/前缀读出映射 $\pi : X \to Q$ 诱导核等价 $x \sim_\pi y \iff \pi(x) = \pi(y)$，生成**观察划分拓扑** $\tau_\pi := \{\pi^{-1}(V) \mid V \subseteq Q\} = \{U \subseteq X \mid \text{Closed}(\sim_\pi, U)\}$。
   - **点：** 完整状态或完整容许轨迹；**极小开邻域：** 纤维 $\pi^{-1}(\pi(x))$；
   - **近邻（非 $T_0$！）：** 当前观察不可分辨 $y \in \pi^{-1}(\pi(x))$（不是欧氏距离小）；
   - **聚焦 / 精化：** 用更细投影 $\pi_{\text{fine}}$ 收缩纤维（`wideningRefinesSeparates`）；一般语境族 `live` 诱导特化预序 `ContextDominates`（[`Observation.lean#L312`](../../../formal/Dao/Core/Kernel/Observation.lean#L312)）。
   - **时间前缀拓扑（[`15 §5.4`](15-deep-review-astra.zh.md#L670-L692)）：** 当截至时刻 $T$ 的前缀映射 $\pi_T : \Omega \to Q_T$ 满足跨时刻**截断一致性**（较长前缀可恢复较短前缀）时，兼容集 $B_T(h) = \{x \in \Omega \mid D(x) \land \pi_T(x) = h\}$ 构成容许轨迹空间的基本开集。
2. **前提与阶段精化 Alexandrov 开集格 $\Omega(\mathcal{P})$（[`CoproductAndCovering.lean#L64-L518, L935-L961`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)）：**  
   `PrecondFiber` 构成反单调精化偏序（`precondFiberAddConstraintRefines`）；信息阶段偏序上的向上封闭集构成 **Alexandrov 拓扑 / Locale**。`HeytingFive` 零公理证明分支覆盖 `分`（$\lor$）不能由 $\{\bot,\top,\land,\to,\neg\}$ 定义（`coproductNotDefinableFromNegAndProd`）。

### 2.2 单步键控算子与三障碍分家 `[已证]` + `[构造/规范]`
- **单步键控部分算子 $\mathcal{T}(\mathcal{C}_{\text{cover}}, w_t, \text{Prior}_0, \text{Alt}(w_t))$：**  
  [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean#L33-L75) 的 `bareStreamExactIffKeyIndep` 与 `ablationNotBareRepresentable` 证明：**若转移确实依赖上下文键，裸字流绝不可替代键控**；同时如 [`15 §6`](15-deep-review-astra.zh.md#L951-L965) 所指出，`ablationStep` 是三比特异或，仅证不可随意丢弃任一输入，不强制把四元组硬写成所有算术句的逐字语法税。单步遇键缺失/多解时**严禁静默丢词或回落读零**（`DE-28`），必须输出带核查见证的 `{定, 缺, 悖, 未}`（其中 `resolveFocus` 平局出 `.openLocus` 即 `缺`）。
- **三类「局部顺、全局坏」障碍的严格拓扑分家：**
  1. **障碍 I · `FiberSplit / PrefixSplit`（`验 ⊭`，判 `缺`）：** 单一粗投影 $\pi$ 下同纤维两状态在目标 $P$ 上一真一假（[`FiniteLog.lean#L71-L147`](../../../formal/Dao/Core/Kernel/FiniteLog.lean#L71-L147) `splitPassesBad`、`exactRange`；需 $P$ 满足双重否定稳定）。这里无环路，只是开集太粗。
  2. **障碍 II · `CoverTwistHolonomy`（Čech 环路单值化，判平直截面 `悖`）：** 固定同一值域 `Val` 的离散站点上局部截面处处存在甚至两两相容（`mobiusPairwiseOverlapConsistent`），但沿闭环复合局部限制映射所得单值化 $h_{\text{loop}} : \text{Val} \to \text{Val}$ **无不动点**（`Moves Eq loop.holonomy`，[`CoproductAndCovering.lean#L648-L664`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)）。
  3. **障碍 III · 跨类型谓词偷换（如《白马论》`B2`）：** 不同类型签名强行拼合，直接在判型期 `Rejected`，绝不伪装为站点环戾。

### 2.3 `CoverSite` vs `ScopedCharts` 与 `Continuation.Same` `[已证]` + `[构造/规范]`
- **统一路由判据 `ProperlyNested`（[`SerialStream.lean#L241-L264`](../../../formal/Dao/Core/Communication/SerialStream.lean#L241-L264)）：**  
  - 交错跨度（如 `互文`、`秦时明月汉时关` `(0,2)/(1,3)`）违反 `ProperlyNested`（`crossingSpansNotProperlyNested`），不能按嵌套栈处理（`constantMapMergesPositions` 只说常映射分不出位置，没有证明压平入栈必生 `FiberSplit`），故设计上路由至离散站点 **`CoverSite`** 做无序层粘合（`globalGlueIffCompatCocone`），并明确区分**「指定截面相容」「全局解释存在」「全部合法解释对当前任务同答」**三件事（[`15 §5.5`](15-deep-review-astra.zh.md#L749-L760)）。
  - 严格嵌套且处可逆推演模态时，退化为认识层 **`ScopedCharts`**（`outerFramesPreserved`、`pushPopRollbackExact` 要求 `ScopedState S S` 或单射恢复截面 `restore(mkFrame(s)) = s`）。
- **有损封口 `lossyFaceSeal` 的双层保真门槛：**  
  `lossyFaceSeal` 是作用于退栈边界的观察商投影：除当前步无 `FiberSplit`（`exactSealIffNoFiberSplit`）外，还必须按 [`Continuation.lean`](../../../formal/Dao/Core/Kernel/Continuation.lean#L26-L79) 满足**后续同答 `exactSummaryIffSame`**（防 `swap` 反例！）以及**摘要自更新封闭性** $q(s)=q(t) \implies q(f(s,a))=q(f(t,a))$（若要在摘要上直接继续演算）。

### 2.4 不可逆 `Cut`、跨主体同步与自反演化 `[已证]` + `[不可自动化的外部边界]`
- **过程可达与不可逆 `Cut`（[`Unfolding.lean#L23-L382`](../../../formal/Dao/Core/Kernel/Unfolding.lean#L23-L382), [`SerialStream.lean#L213-L403`](../../../formal/Dao/Core/Communication/SerialStream.lean#L213-L403), [`Persistence.lean#L904-L1290`](../../../formal/Dao/Core/Kernel/Fixpoint.lean)）：**  
  一般过程由转移关系 $R : S \to A \to S \to \text{Prop}$ 生成有限经历 `Trace`（拼接必须经可达中间状态相接，`traceAppendIff`）与未来可达锥 $\text{Cone}^+(w) = \{u \mid \text{Reach } R\ w\ u\}$。**不可逆性一般定义为 $\text{Reach}(s,t) \land \neg\text{Reach}(t,s)$**（吸收态 `dead` 即 `absorbingCutBlocksReturn` 为特例）；`irrevCutEscapesRollback` 证明认识层回滚绝不挽回物理已逝状态；有效干预受竞争期限 `CutAt t < t_dead` 约束，且必须计入可计算性、探针耗时与等待后剩余共同可行动作（[`15 §5.7`](15-deep-review-astra.zh.md#L884-L898)）。
- **跨主体 1D 同步（[`SerialStream.lean#L93-L211`](../../../formal/Dao/Core/Communication/SerialStream.lean#L93-L211), [`Observation.lean#L802-L846`](../../../formal/Dao/Core/Kernel/Observation.lean#L802-L846)）：**  
  `Synced ↔ ResetsOn`——1D 串行流通过**非单射商压缩**把异构内部状态重置到公共读出纤维（满射/对合步进永不同步 `surjectiveStreamNeverSyncs`）；其阴影是隐藏维上的 **`Response.conflict`**（`surfaceSyncAllowsDecisionConflict`）。须注意：不同解释给出不同推荐动作（如 `{等待, 停止}` vs `{继续, 停止}`）只要仍存共同可行动作 `停止` 即不属行动冲突，真正冲突是**不存在依赖可见观察的统一规则 `Response.Shared`**。决前探针 `preCutProbeRestoresShared` 仅对已登记维度有效（`SLICE3-BLIND-V1` `DEFEATED / STOP`）。
- **自反演化即 $(\tau_\pi, \mathcal{C}_{\text{site}}, D_{\text{active}})$ 的四项合法改写：**
  1. **`解字`（Un-coarsening）：** 仅当有记录在案的有损压扁历史时，展开还原更细划分 $\tau_{(\text{token},\text{slice})}$（`decompressionRestoresLostDistinction`）；无记录诚实报 `未`。
  2. **`开维`（Local Fiber Splitting + Site & Continuation Re-check）：** 当旧切片全盲（`allOldSlicesFailOnNovelSplit`）时，**探针 `probe : S → Bool` 只能来自外部现实碰撞或标 `闻` 人工提议并过预注册留出检验（同域未凝上限 3，防 `DE-14`）**——绝不可从旧系统内无中生有（`[不可自动化的外部边界]`）。拿到 `probe` 后，仅在碰撞等价类上生长 `ULift Bool` 相依纤维（`Openness.openByProbe`），用 `CoverStageExpansion` 三票重验 `CoverSite`，**并依 [`Continuation.extensionIff`](../../../formal/Dao/Core/Kernel/Continuation.lean#L101-L105) 对所有既有摘要重检「新问题与新操作是否破坏原有 `Same` 同答关系」**（[`15 §5.6`](15-deep-review-astra.zh.md#L841-L852)）。
  3. **`凝结`（Causal Quotient Coalescence）：** 纯管因果等价商上的**独立重复杠杆压缩**（`EarnsCoalescence` + DAG 子项去重 + `c_drift > 0` + 跨独立情境），与 `开维` 破盲严格拆开记账。
  4. **`退`（Monotonic Chronicle Retirement）：** 只增纪年撤出被证伪覆盖与 `UseDecl`，保留纯 `理` 定理不撤、发出 Post-Cut Impact Notice，并永久保留反例防跨会话复活（`DE-18`）。

```text
                [ 外部世界 World (R_world, Reach, 非二值 RealityReceipt) ]
                     │                                           ▲
        ① 碰撞/回执 (Supports/Refutes/                   ⑤ 不可逆 Cut (Reach(s,t)∧¬Reach(t,s),
           Straddles/Conflict/Unrun)                        4 态机 + 契/责授权 + Post-Cut 通告)
                     │                                           │
                     ▼                                           │ (须在 CutAt t < t_dead 内触发探针)
┌────────────────────┴───────────────────────────────────────────┴────────────────────┐
│                    单一型化解释接口 Φ (Interpretation Contract)                       │
│   强制 5 项保持: ①前提代入 ②步进模拟(I,J) ③观察保持 ④结论搬运 ⑤历史/后续(FiniteLog+Same) │
└────────────────────┬───────────────────────────────────────────┬────────────────────┘
                     │                                           │
                     ▼                                           ▼
┌────────────────────────────────────────┐ ┌──────────────────────────────────────────┐
│ 原语 A · 理 [KERNEL-0⁻] (纯 2 条目库)   │ │ 原语 B · 事/验 [统一过程与观察站点引擎]    │
│ · Def (含藏命题「律」) + 严正性 IndDesc  │ │ · CoverSite(全局胶合/环戾) ⇄ ScopedCharts │
│ · 零 Posit/Wall; 所有条件在 Δ_formal    │ │ · 仿射 WorldToken + 4 态 Cut + 宿主执行   │
│ · Key1 NbE + Key2 Subst + Key3 Lean1:1 │ │ · τ_π / 截断前缀 / Continuation.Same / Alt│
└────────────────────┬───────────────────┘ └─────────────────────┬────────────────────┘
                     │                                           │
                     └───────────────┬───────────────────────────┘
                                     ▼
        ⑦ 演 化 (解字还原记录 / 外部 probe→开维→Cover+Continuation重验 / 凝结 / 只增退场)
        + 独立规范维度 契/责 (愿阈值 + Authorized/Committed/Affected/CanRevoke, 独 ⊭)
```

---

## 三、极简正交元范畴表（最终范畴划分）

综合 [`13`](13-fundamental-categories.zh.md)、[`14`](14-foundation-tension-audit.zh.md) 与 [`15`](15-deep-review-astra.zh.md)，**四项不可约语义责任（由一对核原语 + 解释契约 + 独立规范轴承载）**构成最终元范畴划分：

### 3.1 最终四元语义责任 + 一座显式解释桥梁 + 三条横贯纪律

| 元范畴 | 核心原问 | 最小系统承载（不跨界） | 与 [`13`](13-fundamental-categories.zh.md) `C1–C6` 的精确映射 |
|---|---|---|---|
| **M1 · 理 (`Form`)** | 凭规则与显式前提能推出什么？ | `KERNEL-0⁻`（`7` 项 / `5` 层级 / `5` 转换 / **纯 `2` 类条目 `Def \| IndDesc`**），所有前提全在显式望远镜 `Δ_formal` 内；含全函数 `StepMachine` 定义 | `C1 理式` + `C2` 中的纯逻辑语境 `Γ` |
| **M2 · 事／流 (`Process & World-Cut`)** | 什么可能发生、如何可逆试探、什么构成不可逆落刀？ | 过程 `(S, A, R)`、`Trace`、`Reach`；可逆试探栈 `ScopedCharts`（`ProperlyNested` 特例）；仿射 `WorldToken` 与宿主执行四态 `Cut`（`Prepared → Authorized → Submitted → Confirmed \| Failed \| Indeterminate`） | `C2` 中的可逆 `ScopedCharts` + `C5 世行`（可执行部分） |
| **M3 · 验 (`Observation, Cover & Receipt`)** | 凭当前观察与历史/覆盖能分辨什么，外部回执支持还是驳斥？ | 观察映射 `obs: S→Q`、`CoverSite` 交叠站点、`FiniteLog` 前缀、`Continuation.Same`、`Alt` 对比集；带具体目标与见证的四值判断 `{定, 缺, 悖, 未}`；核外非二值 `RealityReceipt`（`Valid/Stale/Refuted/Straddles/Conflicted/Unrun`） | `C2` 中的 `CoverSite` + `C3 观窗` + `C6 外证` |
| **M4 · 契／责 (`Normative & Attribution`)** | 该选哪个目标、容差底线在哪里、谁授权并承担后果？ | `愿` 阈值设定、`闻` 来源署名，以及独立领域谓词 `Authorized(i,a,h)`、`Committed(i,c,h)`、`Affected(j,a,h)`、`CanRevoke(i,c,h)` | `C4` 中的 `{愿, 闻}` 立向/来源 + 规范责任参数 |
| **耦合桥 · `Φ` (`Interpretation`)** | `理` 中的形式模型凭什么对应这片现实 `事/验`？ | **单一显式接口：** 递归展开 `Δ_formal` 载体字段并强制五项保持（前提代入、步进模拟、观察保持、结论搬运、历史与后续范围），绑定不可变 `UseDecl` 并派生时刻计算的 `UseState` | 统合原 `C4 设定`（`Posit` + `BridgePosit`）与 `C5` 应用绑定 |

**三条横贯全系统的结构纪律（不单列为第 5 范畴）：**
1. **身份与可变态分离：** `FaceId`（公开陈述与契约） / `RootId`（具体证明体与选用上游根） / 不可变 `UseDecl (UseId)`（声明时刻的 `Φ` 实例与证据快照） vs 时刻重算的 `UseState`（[`15 §3.6 #3`](15-deep-review-astra.zh.md#L280-L289)）。
2. **`S2 / S1` 信任墙：** 自由文言、`mirror/` 敞镜、草稿解析属非信任 `S2`；双核 `KERNEL-0⁻`、独立逆投影保真核验、与强校验 `ReceiptAdapter`（封死 `P0-4`）属 `S1`。
3. **只增纪年与四维判断分离：** 永远分清 **形式四值（`定/缺/悖/未`）**、**证据状态（`Valid/Stale/Refuted/Straddles/Conflicted/Unrun`）**、**应用状态（条件成立/待补义务/暂停/撤回/退场）** 与 **行动状态（`Prepared/Authorized/Submitted/Confirmed|Failed|Indeterminate`）**（[`15 §9`](15-deep-review-astra.zh.md#L1254-L1280)）；每次 `退` 只增记账不删历史。

### 3.2 「必须永远分开」vs「原来被切碎、现在重新合一」总账

| 类别 | 具体边界 | 依据 / 机制 |
|---|---|---|
| **必须永远分开（不可合并）** | 1. **`理` ≠ `验` (`验 ⊭`)**：0 公理闭门推演 ≠ 开放现实成立<br>2. **`理/验` ≠ `愿/契/责` (`独 ⊭`)**：事实/动力学 ≠ 价值选择与授权<br>3. **可逆 `ScopedCharts` ≠ 不可逆 `Cut`**：`irrevCutEscapesRollback`<br>4. **`语境 Γ` ≠ `世界状态 W` ≠ `观察窗 obs`**：三空间与三判断 `Check / Bind / Commit`<br>5. **形式四值 vs 证据态 vs 应用态 vs 行动态**（`Refuted` 不直接造 `C→Empty`；`Submitted` 不等于 `Confirmed`）<br>6. **全函数 `StepMachine` / 相对层级 `v < n` ≠ 无界宿主递归（`运`）**<br>7. **`S2` 自由文本/启发式护栏 ≠ `S1` 键控准入**（`DE-23`/`DE-24`） | [`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean)、[`FiniteLog.lean`](../../../formal/Dao/Core/Kernel/FiniteLog.lean)、[`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean)、[`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean)、[`15 §3.5, §9`](15-deep-review-astra.zh.md#L222-L249) |
| **原来切碎、现重新合一** | 1. **核内 `Posit` + 核外 `BridgePosit` → 合一进 `Δ_formal + Φ`**：所有前提与载体约束皆为 `Δ_formal` 类型参数经 `Φ` 映射，不再有两套设定账本。<br>2. **`CoverSite` + `ScopedCharts` → 合一为受 `ProperlyNested` 路由的 `ChartAtlas`**：非交叉嵌套走可逆 LIFO `ScopedCharts`，交叉跨度走 `CoverSite` 层粘合；`lossyFaceSeal` 归 `M3` 观察商（受 `Continuation.Same` 检验），`Cut` 归 `M2`。<br>3. **`WIR-1` 动力学 + Layer 3 状态机 → 合一为 `M2/M3` 统一过程–观察引擎**：消灭双轨动力学与 `WIR-1 → Prelude-0` 活会话降落裂缝。<br>4. **可证 `StepMachine` + 可执行 `立运曰` → 合一为单一源码 + `Φ` 步进模拟**：消灭 `daoli-wen4-exec` 第二套解析器与 `DE-28`。<br>5. **`证 / 懂 / 说 / 行 / 演化` → 合一为同一套底物上的五种操作模态**（见 [`13 §3.3`](13-fundamental-categories.zh.md#L151-L160) 与 [`15 §5.2`](15-deep-review-astra.zh.md#L566-L573)）。 | [`11 §3.2`](11-root-cause-fragmentation.zh.md#L96-L125)、[`13 §3`](13-fundamental-categories.zh.md#L116-L160)、[`14 §2.3`](14-foundation-tension-audit.zh.md#L111-L122)、[`15 §5, §8`](15-deep-review-astra.zh.md#L1043-L1243) |

---

## 四、底座终极裁决（Foundation I vs II vs III）与对 `NATIVE-WEN-BLUEPRINT.zh.md` 的精确修订清单

### 4.1 三种底座的终极裁决：选择 **Foundation III**

| 方案 | 实质结构 | 决定性评估 | 终局裁决 |
|---|---|---|---|
| **Foundation I**<br>（Wave 4：`KERNEL-0` + 外挂层） | 静态 3 条目 CIC 核 + 核外 `WIR-1`/`Prelude-0`/`BridgePosit` | 保留小核与 Lean 对齐优势；但 `WIR-1` 仿射/模态不在 TCB，`Posit` 与 `BridgePosit` 双轨重复，`ApplicationRecord` 无模型对应守卫，易重演「各自正确却对应错」的历史事故。 | **降格为工程视图**（若按 Foundation III 补齐全部保持条件，才在语义上等价于 III） |
| **Foundation II**<br>（过程 / 位点原生核） | 核内原生 `(Site, Process, Split, Cut)` 分阶模态–线性依值演算 | 表面直接表达动力学；但要表达 [`Dao.Core`](../../../formal/Dao/Core/Kernel/Observation.lean) 仍须在 0-效应片段保留全套 μCIC，强加线性分裂与位点判定进 Key 1/2 必致 `kernel-v2` 式膨胀（`DE-29`）、破坏 Lean 4 1:1 导出、且仍抓不住 `BayTraj` 载体外推与主机 `Indeterminate`。 | **淘汰**（除非满足 [`14 F-II-1`](14-foundation-tension-audit.zh.md#L169-L170) 与 [`15 §7`](15-deep-review-astra.zh.md#L1030-L1038) 苛刻翻案条件） |
| **Foundation III**<br>（双原语 `理` + `事/验` + 单一 `Φ`） | **`KERNEL-0⁻`**（纯 `2` 类条目 `Def \| IndDesc`）+ **非 CIC 确定性 `事/验` 引擎** + **唯一有类型 `Interpretation (Φ)`**（外加独立 `契/责`） | 核更小且 Lean 导出天然 `1:1`；`CoverSite`/`ScopedCharts`/仿射 `WorldToken`/4 态 `Cut` 在同一 `事/验` 引擎内原生执行与守卫；`Φ` 展开 `Δ_formal` 载体并强制五项保持，源头消灭 `P0-1`（同面多根墙污染）与 `P0-3`（无模型对应偷渡）。 | **正式采纳**（注：Foundation III 不是护身符，其全部防分裂效力来自强制执行 `Φ` 的五项保持条件） |

### 4.2 对 `NATIVE-WEN-BLUEPRINT.zh.md`（v1 → v2）的精确修订清单

本次修订**严守 `DE-32` / `DE-33`**：不废除 v1 重来，而是精确标明**改了什么、保住了什么、砍掉了什么**：

| 处置 | 涉及 v1 位置与内容 | v2 精确修订规格 |
|---|---|---|
| **改** | v1 L5 基线与 §1.1 `3+1` 架构定位（L21–50, L84） | 更新基线锚点为 `980210efc5...`；**撤回 `3+1` 作为本体架构**，降格为工程包分工视图，确立 Foundation III（`理` + `事/验` + `Φ` + `契/责`）。 |
| **改** | v1 §1.2（L54–55）与 §3.1（L120–123）三把钥匙承诺范围 | 明晰**分项保证**：Key 1/2 同字节判型；Key 3 仅单向 Lean 导出，不自动证明与手写 `Dao.Core` 等价；源陈述保真、模型对应、宿主执行对应各自独立持证。 |
| **改** | v1 §3.2（L129–152, L403, L414）`WIR-1`、`LossySeal`、`Glued` 与 `FaceId` 变异门 | ① 在 `WIR-1` 前确立唯一 `Process/Trace/Observation` 语义并要求执行保持；② `Glued/Ambiguous/Incompatible/Unknown` 区分「指定截面相容 / 全局存在 / 任务同答 / 共同可行动作 `Response.Shared`」；③ `lossyFaceSeal` 与 `开维` 重检增加 **`Continuation.Same` 与摘要更新封闭性**；④ `FaceId` 变异仅作反例搜索法之一，区分改动归属 `FaceId / RootId / UseDecl / 快照 / 授权`。 |
| **改** | v1 §3.2.4（L166–167）决前探针与期限 | `验路` 与 `deadline` 必须附定义域、可计算性、探针耗时与等待后剩余共同可行动作证据，不发空头一般承诺。 |
| **改** | v1 §3.3（L175–227）`ApplicationRecord`、`ReceiptLedger`、`Cut` 与演化闭环 | ① `ApplicationRecord` 改由有类型 **`Interpretation (Φ)`** 投影生成，强制五项保持（含前提代入与结论搬运）；② 分离不可变 **`UseDecl (UseId)`** 与时刻重算的 **`UseState`**；③ 严格拆开**形式四值 / 证据状态 / 应用状态 / 行动状态**四维度；④ `契/责` 扩充 `Authorized / Committed / Affected / CanRevoke`（含期限与可见性证据）；⑤ `开维`（语义破盲）与 `coalesce.rs`（语法 DAG 压缩 + `c_drift`）拆开度量。 |
| **改（致命修正）** | v1 §4（L243–323）端到端走查案例一与案例二 | **正式撤回「零断层」宣称，将两案转为首批修正锚点：** ① 案例一修复 `North`/`South` 截面自相矛盾（指定截面出 `悖` 而非开放洞）及 `ScopedState (Prod Bool Bool) Bool` 类型不匹配；② 案例二显式区分一般模型 `BayTraj` 与繁殖门槛模型 `FisheryParams`（补回 `broodMin + harvest ≤ initStock`），修正 `11.304×`（总降幅/捕捞）vs `10.304×`（未建模净损失/捕捞），并在 `bp2 = Stale` 时避免无条件判 `bp1 = 悖`（须给出条件于指定年份映射或证明全映射皆违）。 |
| **改** | v1 §5.3（L402–425）`M1/M2` 验收门 | 补入宿主实际执行与形式 `Process` 对应验收（覆及 `C09` 类反例）。 |
| **保** | v1 经过红队实证的核心防线 | 保留：**双钥匙净室同字节核验 + `daoli-wen-lean` 共享图导出（`opaque` 藏非命题定义）**；`IndDesc` 格式即正性 + `NominalTag`；`FaceId / RootId / UseId`（拆 `UseDecl/UseState`）；`decompile()` 防 `DE-27`；非二值 `ReceiptLedger` + `P0-4` 极性口径校验 + Post-Cut Impact Notice；`mirror/` SHA-256 锁（`MIR-RRI-2`）+ 旁路 `native_wen_proposer.py`；Strangler-Fig 零旧包依赖、5 把仓内硬锁绕行、与 **`v0.1` 现实止血先行**。 |
| **砍** | v1 中造成分裂与过度仪式的多余结构 | ① **从 `KERNEL-0` 砍掉第 3 类条目 `Posit`、`Wall` 与 `posit_cone`（`3 → 2` 条目 `KERNEL-0⁻`）**；② **砍掉「日常排练/动作必须走 `.wen1 → WIR-1 → Prelude-0 CanonicalBytes`」**（`Prelude-0` 仅留作证明性质用）；③ **砍掉 `BridgePosit` 作为第二套平行设定本体**；④ **砍掉 `UseId` 内嵌可变 `status`**。 |

---

## 五、基于统一全景的洁净前进路径

### 5.1 第一步怎么迈出去（`v0.1` 现实止血 + `Φ` 原型，零核重写）

遵循「不重演第 7 个绿地《文》烂尾」与 [`AGENTS.md#verification`](../../../AGENTS.md#verification)：
1. **立即修补 `P0-4`（当前工作区真实漏洞）：** 升级 [`mirror/receipt_adapters.py`](../../../mirror/verifiers/receipt_adapters/__init__.py) 与 [`mirror/thermometer.py`](../../../mirror/thermometer/operational.py) 的 `has_verified_receipt`，强制核验命题归属、`Supports` vs `Refutes` 极性、数据口径/年份单位与未过期。
2. **在不自研新核的情况下，围绕现有 Lean 定理建立最小 `事/验 + Φ` 原型：** 直接对接 [`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean)、[`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean) 与 [`Continuation.lean`](../../../formal/Dao/Core/Kernel/Continuation.lean)，验证 `Φ` 对 `Δ_formal` 结构字段展开与五项保持义务在真实对象上的运作。
3. **仅在 `v0.1` 验证 `Φ` 确有增量后，再按接口需求启动 `M0`（`KERNEL-0⁻` 2 条目双核 + `1:1` Lean 导出）→ `M1`（`事/验` 引擎 + 执行保持）→ `M2–M3`（27 桥切换与有账退场）。**

### 5.2 如何验证「统一概念确实消灭了割裂」（7 项有界判别基准）

**不用 crate 数量、文档字数或普通测试全绿充数**；统一全景是否真正消灭割裂，必须让 `v0.1` 与后续 `M0–M3` 共同通过以下 **7 项有界判别**（综合 [`11 §4`](11-root-cause-fragmentation.zh.md#L129-L137) 与 [`15 §11`](15-deep-review-astra.zh.md#L1309-L1337)）：

| 编号 | 有界判别场景 | 必须直接交出的统一结果 | 验证哪一段不再断裂 |
|---|---|---|---|
| **D1** | **原句改写（`器守不竭`）** | 删改步进前提后，在对应依赖位置失败或输出带洞 `未` 余律 | 原句 → `理` 陈述保真（`DE-27`） |
| **D2** | **执行一致性（`C09` + `DE-28`）** | 源语义、核内步进函数、经历迹与宿主运行输出全同，`dropped == 0` | `理` 步进机 → 宿主执行保持（`M2`） |
| **D3** | **案例一传感器冲突** | 指定 `North/South` 重叠相等判 `悖`，独立纯 `闭蕴破证` 继续为 `定` | `CoverSite` 局部冲突不污染无依赖纯理 |
| **D4** | **`swap` 后续保持反例** | 当前 `kept_preds` 可对当前作答，但因违背 `Continuation.Same` 被拒用于后续状态更新 | `ScopedCharts` 有损封口与后续安全 |
| **D5** | **两海湾前缀分裂（`MultiSeasonRegen`）** | 首季同记录、后续异命运的容许类明确给出 `PrefixSplit`（`缺`），绝不放行 `GROUNDED` | 观察边界（`验 ⊭`） |
| **D6** | **雪蟹模型对应（`BayTraj` vs `FisheryParams`）** | 缺 `broodMin + harvest ≤ initStock` 或口径 `bp2 = Stale` 时，即使部分回执绿灯也拒绝推出长期可持续性 | `Φ` 解释完整性（防 `P0-3` + 错模型跳步） |
| **D7** | **已提交 `Cut` 事后撤回（含 `DE-18`）** | 冻结未来依据、保留过去事件记录、区分可撤回权限与不可逆 Post-Cut Impact Notice | `M2 事` 不可逆与 `M4 契/责` 归属 |

### 5.3 不可越过的硬停机线（守住不重演旧坑）

- **`F-III-1`（双原语可分性底线，[`14 §4`](14-foundation-tension-audit.zh.md#L163-L165)）：** 若多步安全协议（如 `ONE-WEN §6`）被迫把 `事/验` 的物理 `Cut` 状态机重新塞进 `理` 的依值证明体、或出现跨步漏放非法 `Cut` → 停下重审边界。
- **`F-III-2` / `v0.1-STOP`（[`DE-24`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L131) 实证增量底线，[`14 §4`](14-foundation-tension-audit.zh.md#L166-L168), [`15 §11`](15-deep-review-astra.zh.md#L1335)）：** 若 `v0.1` 中 `事/验 + Φ` 未能显著击败 `ProvenanceOnly`（`p < 0.05`）、或 `Δ_formal` 展开抓不到比手工备忘录更多的真缺陷、或每个案例仍需手工写私有解释器/回执规则 → **立即停止 `KERNEL-0⁻` 与原生语言全套扩张**，仅保留轻量回执账本与事后通告。
- **`S1-STOP-1` & `M0-STOP`：** 若受控表层礼仪税超等价 Lean/旧写法的 `3×` 而无新增分裂捕获，砍薄为薄信封；`KERNEL-0⁻` 双核 0 分歧、严禁任何传递依赖回旧栈 crate（[`DE-29`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L143)）；无括号自由古文与无留出击败盲基线的静态护栏永不升格为受信门（[`DE-23`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L130) / [`DE-24`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L131)）。
