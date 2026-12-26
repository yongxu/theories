# Blueprint v2 四处结构接缝深度压力审计（`Φ` 悖论、`KERNEL-0⁻`、测量反作用与活一维串行流）

> **日期：** 2026-12-17  
> **角色与范围：** Wave 6 对 [`16-unified-picture-and-blueprint-v2.zh.md`](16-unified-picture-and-blueprint-v2.zh.md)（下称 **v2**）的定向压力审计（严格隔离：未读取 `17b-*` 与 `18-*`；仅撰写本文件，未建 `.lean`、未改代码或他文、未跑构建/测试、未执行 `git add/commit`）。  
> **工作区基线：** `HEAD = 980210efc5a2c1e5b4e70a393bd85db56e00ddbb`  
> **证据地位标注：** `[Dao 已证]`（`formal/Dao/` 零公理 `#[]` 定理，直接核对源码）、`[读码·已核]`（直接读仓内源码/文档核实）、`[构造/裁决]`（基于已核定义与反例的架构推演）、`[可证伪/开放]`（可推翻本审计裁决的具体观察门槛）。

---

## 零、总评：v2 切除了假分裂，却在四条接缝处留下了“谁来担保”的悬空

[`16`](16-unified-picture-and-blueprint-v2.zh.md#L106-L159) 将底座收束为 Foundation III（`M1 理 [KERNEL-0⁻]` + `M2 事／流` + `M3 验` + `M4 契／责` + 耦合桥 `Φ` + 三条横贯纪律），方向准确地解决了 v1 中 `WIR-1` TCB 绕过、`Posit`/`BridgePosit` 双轨和 `ApplicationRecord` 缺模型对应的问题。

然而，若按 **v2 原文**直接施工，四个核心接缝处仍会立即发生语义塌陷或循环依赖：

| 接缝 | v2 原文暴露出的结构裂缝 | 本审计给出的精确裁决与补丁 |
|---|---|---|
| **1. `Φ` 验证悖论** | `Φ` 承担五项保持义务，却未说清**谁核验 `Φ`**：交给 `M1` 则把 `M2/M3` 逼回 CIC（退化为 Foundation I）；交给非受信脚本则重开 `DE-27`/`P0-2`/`P0-3` | 将 `Φ` 严格分解为 **`Φ = Φ_ref ∘ Φ_ground`**：`Φ_ref`（形式模型间精化与载体展开）由 `M1` 核验；`S1` 确定性槽位提取器从 `Φ_ref` AST 强制对齐 `100%` 义务槽；`Φ_ground`（现实口径/代码回放/回执）由 `S1 ReceiptAdapter` 与显式 `Bridge` 承诺审计 |
| **2. `KERNEL-0⁻` 切除 `Posit/Wall`** | 从 `KERNEL-0` 砍掉 `Posit` 后，单一闭合律内部靠 de Bruijn 变量不塌缩，但**跨定理隔离陈述在 α-等价下会坍缩**，且 `Φ` 实际上秘密重建了 `C4 设定` | 明确裁决：**保留 `KERNEL-0⁻` 纯 `2` 条目**；`说` 的扣除法不破，但必须将 **`AssumptionId + Tag ∈ {验, 愿, 闻}` 显式立为 `Φ` 的开放槽位代数（即 `C4` 的核外显式化）**，禁止只删不记 |
| **3. `M2` vs `M3` 与测量反作用** | v2 把 `obs : S → Q` 设为纯被动读出、把 `ScopedCharts` 设为不触碰 `World`；遇到主动探针改写世界（[`ProbeCycle.lean`](../../../formal/Dao/Core/Communication/ProbeCycle.lean) `trace` / `write`）时，拆分当场断裂 | 保留 `M2/M3` 正交，但立三条耦合铁律：① 零变更 `obs` 归 `M3`，**一切变更世界的主动探针均是 `M2` 动作 `a_probe`**（走 `WorldToken` 与可逆性登记）；② **`M2 × M3` 前推滤波律** $B'(B,a,z)$；③ 探针前必须通过**探后区分 + 探后 `Response.Shared` + 期限 + `AirGapCut`/`WriteClosure`** 耦合门 |
| **4. 活的一维串行流与人机交互聚焦** | v2 §3.1 压缩了 [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean) 符号转换、[`resolveFocus`](16-unified-picture-and-blueprint-v2.zh.md#L54)、`Synced ↔ ResetsOn` 与 [`mirror/`](../../../mirror/README.md) 交互聚焦闭环，使其在 `M2/M3/Φ/S2` 间无家可归 | 不增设第 5 范畴：在 `M2` 中明分**可逆认识流模式（`Process Σ_lang Sym`）**与**不可逆落刀模式**；将跨主体通信落于 `M2 × M3` 乘积商重置；把 `mirror/ → S1 M3 验路 → Φ 填槽 / M2 探针 → M4 授权` 确立为标准**人机交互聚焦闭环** |

---

## 一、`Φ` 验证悖论（Killer Question）：非循环分解 `Φ = Φ_ref ∘ Φ_ground`

### 1.1 悖论的精确表述

[`16`](16-unified-picture-and-blueprint-v2.zh.md#L85-L88) 与 [`15 §8`](15-deep-review-astra.zh.md#L1091-L1199) 规定单一型化接口 `Φ` 强制履行五项保持义务（① 前提代入、② 步进模拟 `(I, J)`、③ 观察保持、④ 结论搬运、⑤ 历史与后续范围 `FiniteLog + Continuation.Same`）。若追问**「由谁检查这五项保持确实成立？」**，v2 原文陷入两难死角：

1. **角 A（若由 `M1 = KERNEL-0⁻` 核验全部 `Φ`）：**  
   为了在 `KERNEL-0⁻` 内判型 `I(x,s) ∧ T(x,u,x') ∧ J(u,a) ⇒ ∃ s', R(s,a,s') ∧ I(x',s')`（[`15 §8.2`](15-deep-review-astra.zh.md#L1152-L1154)），目标侧模型 $W = (X, U, T, o, D)$ 及其 `CoverSite`、仿射 `WorldToken`、4 态 `Cut`、宿主执行步和外部回执**必须先全部编码成 `M1` 内部的 CIC 归纳族与项**。这会立即迫使 `事/验` 通过非受信降落器回流 `Prelude-0` 项，**将 Foundation III 完整坍缩回 Foundation I**（重演 `WIR-1` TCB 绕过与 `S1-STOP-1` 礼仪税）；更糟的是，物理海湾（如白令海雪蟹 2018–2021）在 CIC 中根本没有先验数学项，若把测量结果写成核内公理即直接违背 `验 ⊭`（[`FiniteLog.exactRange`](../../../formal/Dao/Core/Kernel/FiniteLog.lean#L143-L147)）。
2. **角 B（若由核外非受信脚本检查 `Φ`）：**  
   若五项保持只是一段 Python/Rust 校验器或 JSON 填写表，它就退化为换壳的 `ApplicationRecord` / [`daoli-wen4-elab`](../../../wen/history/wen4-archive/crates/daoli-wen4-elab/src/elab.rs#L3552) / [`daoli-wen4-exec`](../../../wen/history/wen4-archive/daoli-wen4-exec/src/parser.rs#L967)：非受信代码既可能漏掉 `broodMin + harvest ≤ initStock`（如 v1 案例二把一般 `BayTraj` 错接到 `FisheryParams`，[`15 §4.2`](15-deep-review-astra.zh.md#L404-L470)），也可能像 [`daoli-wen-core/src/elab.rs`](14-foundation-tension-audit.zh.md#L43) 那样自产 `expected_ty`（`P0-2`）或静默丢句（[`DE-27`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L141) / [`DE-28`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L142)），或像 [`mirror/thermometer.py#L113-L119`](../../../mirror/thermometer/operational.py#L113-L119) 那样仅凭 `verified=true` 跨命题放行（`P0-4`）。

**病灶根因：** [`15 §8.1`](15-deep-review-astra.zh.md#L1103-L1114) 与 v2 把两种完全不同性质的目标混装进了同一个字母 $W$：
- **形式/可执行规格模型 $W_{\text{spec}}$**（例如 `FisheryParams`、[`ScopedState`](../../../formal/Dao/Core/Communication/SerialStream.lean#L272)、全函数 `StepMachine`）；
- **外部物理世界或宿主黑盒 $W_{\text{world}}$**（例如 NOAA 2018–2021 拖网调查生物量、真实 WASM/网络宿主调用）。

### 1.2 非循环精确分解：`Φ = Φ_ref ∘ Φ_ground` `[构造/裁决]`

把任意现实或运行应用拆成**串联且权责绝对正交的两半**，使 `M1` 只审数学精化、`S1` 确定性适配器只审结构完备与实证回执：

```text
  [M1 纯理定理 L] ──(Φ_ref: M1 双核检查的闭合数学精化定理)──► [M1 形式目标规格 W_spec (显式开放槽 Δ_spec)]
                                                                         │
                                      S1 确定性槽位提取器 Obligs(Φ_ref) ──┤ (读 M1 AST, 禁手工漏槽)
                                                                         ▼
  [M4 授权与阈值 愿] + [M3 回执账本 RealityReceipt] ──(Φ_ground: S1 强校验)──► [M2 运行/落刀 UseDecl → UseState]
```

#### 第一半：`Φ_ref`（形式模型间精化与载体展开）—— **由 `M1`（`KERNEL-0⁻` 双核 + Key 3 Lean）核验**

设库中纯 `理` 定理为 $L : \Pi (\Delta_{\text{formal}}), P_M(\Delta_{\text{formal}})$，待应用的目标规格为 $W_{\text{spec}} = (X_{\text{spec}}, U_{\text{spec}}, R_{\text{spec}}, q_{\text{spec}}, D_{\text{spec}}, \text{ask}_{\text{spec}})$，其未闭合现实假设全部显式挂在开放望远镜 $\Delta_{\text{spec}} = [h_1 : T_1, \dots, h_m : T_m]$ 中。`Φ_ref` **不是核外规则**，而是交由 `M1` 双核（Key 1 NbE + Key 2 Subst）验证的一条**纯数学精化定理**：

$$\vdash_{M1} \Phi_{\text{ref}} : \Pi (\Delta_{\text{spec}}),\; \mathrm{ModelHyps}(\Delta_{\text{spec}}) \to \Big(\sigma_{\text{prem}} \;\land\; \mathrm{Sim}_{I,J} \;\land\; \mathrm{ObsPres} \;\land\; \mathrm{ClaimTrans} \;\land\; \mathrm{ContBounds}\Big) \to Q_{\text{spec}}(\Delta_{\text{spec}})$$

* **它为什么不让 Foundation III 退化回 Foundation I？**  
  因为 `M1` 内**完全没有** `Cut` 4 态协议、仿射 `WorldToken`、运行时 `ReceiptLedger` 或调度器！`M1` 仅在纯 `Def | IndDesc` 中核验**两个静态数学模型**（例如 `BayTraj` 与 `FisheryParams`，[`MultiSeasonRegen.lean#L429-L447`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L429-L447) 的 `toBayTraj` 就是现成的 `M1` 级函数）之间的蕴含与模拟关系。一切与物理世界或宿主执行相关的前提（如 `stock, harvest, broodMin + harvest ≤ initStock`、`D_spec` 容许类）全留在 `Φ_ref` 的**最外层 `Π`-望远镜 $\Delta_{\text{spec}}$** 上，绝不伪造关闭。
* **源陈述保真门（封 `DE-27`/`P0-2`）：** 提交 `M1` 的 `Φ_ref` 字节必须过独立 `decompile()` 逆投影 + 语义变异测试，确保 `Q_spec` 与 $\Delta_{\text{spec}}$ 忠实对应作者所写目标主张，杜绝证明器自产 `expected_ty`。

#### 第二半：`Φ_ground`（现实测量对齐、代码回放与 `Bridge` 承诺）—— **由 `S1` 确定性核验器 + 可重放回执审计**

`Φ_ground` 不再碰逻辑推导，只负责把 `Φ_ref` 暴露出的每一个开放槽位落到现实世界或宿主可执行体上，包含三项硬机制：

1. **`S1` 槽位完备提取器 `Obligs(Φ_ref)`（零手工漏填）：**  
   一个小的确定性 `S1` 组件直接读取**已过 `M1` 双核的 `Φ_ref` 规范字节（`FaceId`）**的外层 `Π`-望远镜，机械解析出全部透明 `structure` 字段与未闭合前提列表 $\mathrm{Obligs}(\Phi_{\text{ref}}) = [(s_1, T_1), \dots, (s_m, T_m)]$。`UseDecl` 必须提供与 $\mathrm{Obligs}(\Phi_{\text{ref}})$ **一一对应的 `Bridge` 绑定表**——人或 `S2` AI 根本无法像 v1 那样手填一个残缺的 `Vec<BridgePosit>` 偷渡过关。
2. **`S1 ReceiptAdapter` 四重口径/极性绑定（封 `P0-4`）：**  
   每个槽位 $s_k$ 标明标签 `Tag ∈ {验, 愿, 闻}`、测量映射 `Decoder : RawData → Value/Interval`、单位/年份口径 `EpochUnit` 与有效窗。`S1 ReceiptAdapter`（如 [`mirror/receipt_adapters.py#L397-L434`](../../../mirror/verifiers/receipt_adapters/__init__.py#L397-L434)）重算并强制核验：**① 目标 `FaceId + SlotId` 匹配、② 极性 `Supports`（严禁 `Refutes` 冒充）、③ 口径/单位/年份对齐、④ 独立来源与有效窗未过期**。
3. **代码可执行精化通道（封 `C09` / `DE-28`）：**  
   当 $W_{\text{spec}}$ 是可执行 `StepMachine`（对应宿主 WASM/Rust 二进制 `W_code`）时，仅凭 `M1` 跑通理论步进机是不够的（`C09` 实测运行得 `4`、核里得 `10`，[`ONE-WEN §3 L86`](../wen-unification/ONE-WEN.zh.md#L86)）。此处的 `Φ_ground` 专门包含一条**可执行对应回执**：**①** `S1` 双编译/无丢句检查器（`dropped_clauses == 0`, 消 `DE-28`）；**②** 在目标输入域或监控轨迹上，对比 `M1` `StepMachine` 归约输出（Key 1/Key 2）与宿主 WASM 实际执行输出（`C09` 门禁：`source == trace == kernel_eval == host_wasm`）；而宿主硬件/WASI 本身是否按规范执行，显式记为一条不可消除的 `Bridge` 承诺（`验`）。

### 1.3 五项保持义务在 `Φ_ref` 与 `Φ_ground` 之间的零缺口切分表

| `Φ` 义务（来自 `16` & `15 §8.2`） | `Φ_ref` 承担部分（**`M1` 双核证明，零世界公理**） | `Φ_ground` 承担部分（**`S1` 槽提取 + 回执/执行回放审计**） |
|---|---|---|
| **① 前提代入** | 验证 $\sigma_{\text{prem}} : \Delta_{\text{spec}} \to \Delta_{\text{formal}}$ 良型，并展开 `Δ_formal` 透明 `structure` 字段（如 `BayTraj` 五字段） | `Obligs(Φ_ref)` 机械提取 $\Delta_{\text{spec}}$ 全槽位，强制 `100%` 绑定 `UseDecl` 槽与 `{验,愿,闻}` 来源，缺一槽即退 `未` |
| **② 步进模拟 `(I, J)`** | 证明 $I(x,s)\land R_{\text{spec}}(x,u,x')\land J(u,a)\Rightarrow \exists s', R_M(s,a,s')\land I(x',s')$（确定性情形用 [`SerialStream.Bridge`](../../../formal/Dao/Core/Communication/SerialStream.lean#L110-L113)） | 对可执行代码：核验 `dropped == 0` 且宿主运行迹与 $R_{\text{spec}}$ 步步一致（`C09`）；对物理世界：外部过程是否满足 $R_{\text{spec}}$ 记为受回执检视的 `验` 槽 |
| **③ 观察保持** | 证明 $I(x,s)\Rightarrow q_M(s) = d(q_{\text{spec}}(x))$（或声明兼容区间关系），禁止使用模型外隐蔽信息 | 核验传感器/ETL 解码器 $o_{\text{world}} \mapsto q_{\text{spec}}(x)$ 的单位、历年 vs 渔季口径、缺失值与独立标定回执 |
| **④ 结论搬运** | 证明 $I(x,s)\land P_M(s)\Rightarrow Q_{\text{spec}}(x)$（**直接阻止**缺 `broodMin+harvest≤initStock` 时从 `BayTraj` 跳到 `FisheryParams` 可持续性） | 将 $Q_{\text{spec}}(x)$ 锚定到具体 `WorldTarget` 与 `M4` 预注册容差/目标阈值（`愿`） |
| **⑤ 历史/后续边界** | 证明在 $(R_{\text{spec}}, q_{\text{spec}}, D_{\text{spec}}, \text{ask}_{\text{spec}})$ 上满足 `FiniteLog.exactRange` 与 [`Continuation.exactSummaryIffSame`](../../../formal/Dao/Core/Kernel/Continuation.lean#L77-L79) + 摘要自更新封闭性 | 审计现实轨迹是否越出 $D_{\text{spec}}$、`ValidityWindow` 是否过期；一旦 `开维` 新增问题/操作，触发 [`Continuation.extensionIff`](../../../formal/Dao/Core/Kernel/Continuation.lean#L101-L105) 重验旧 `UseDecl` |

### 1.4 为什么此分解做到「零缺口、零循环」？

* **零缺口验证：**
  - **错模型跳步（雪蟹 `P0-3` / `15 §4.2`）：** `Φ_ref` 无法在 `M1` 中通过判型（除非把缺失的 `broodMin + harvest ≤ initStock` 放进 $\Delta_{\text{spec}}$）。
  - **载体字段偷渡（`BayTraj.regen`）：** `M1` 迫使 `Φ_ref` 构造或消费 `BayTraj`，任何未在 `M1` 闭合的字段必然留在 $\Delta_{\text{spec}}$，被 `S1 Obligs(Φ_ref)` 强制拉入 `Φ_ground` 接收回执检视。
  - **口径/极性伪造（`P0-4` / 骨架兜底 `DE-27`）：** 分别被 `S1 ReceiptAdapter`（四重校验）与 `decompile()` + 变异测试拦截。
  - **执行与证明分裂（`C09` / `DE-28`）：** `Φ_ref` 管住数学模型、`Φ_ground` 实测回放管住代码执行。
* **零循环验证：**
  依赖方向构成严格有向无环图：`M1`（纯 CIC，依赖 `∅`）→ `Φ_ref`（在 `M1` 内）→ `S1 Obligs(Φ_ref)`（只读 `M1` AST）→ `Φ_ground`（读 `Obligs` + `M3` 回执 + `M4` 阈值）→ `M2` 执行许可 `UseState`。**任何外部回执、脚本结果或运行事件绝不回写为 `M1` 的无条件公理。**

---

## 二、`KERNEL-0⁻` 切除 `Posit/Wall` 的精确数学裁决

[`16 §4.2`](16-unified-picture-and-blueprint-v2.zh.md#L158) 宣布从 `KERNEL-0` 砍掉第 3 类条目 `Posit`（`PositId` + `{验,愿,闻}`）、`Wall` 与 `posit_cone`，退纯为仅 `Def | IndDesc` 两类条目的 `KERNEL-0⁻`。我们逐项审计三个尖锐质疑。

### 2.1 开放假设身份（同型不同观测会不会因 `refl` 或 α-等价坍缩？）

**裁决：在「单条联合望远镜内部」不坍缩；但在「跨独立开放陈述比较 `FaceId`」时会因 α-等价坍缩，必须由 `Φ` 的显式 `AssumptionId` 接管。**

1. **单条推导/闭合律内部：`refl` 绝不坍缩（反例验证）**  
   在 [`KERNEL-0 §2.4`](../wen-unification/KERNEL-0.zh.md#L100) 中，之所以担心「`x : Nat` 与 `y : Nat` 被 `refl` 合成一个」，是因为旧设计把它们写成**无body的全球内容寻址常量条目**——若没有 `posit_id`，`H(Posit, Nat)` 会给出同一个全局 `FaceId`，使 `x` 和 `y` 变成同一个引用 `Ref(F)`！  
   而在 `KERNEL-0⁻` 中，任何未证明前提全部进入 `Π`-望远镜：
   $$\Pi\,(x : \mathrm{Nat})\,(y : \mathrm{Nat}),\; C(x, y)$$
   在 de Bruijn 索引表示下，$x$ 是 `Var 1`、$y$ 是 `Var 0`。**`Var 1` 与 `Var 0` 在 CIC 转换规则（$\beta\zeta\delta\iota\eta$）下绝不定义相等**，因此：
   $$\mathrm{fun}\,(x\,y : \mathrm{Nat}) \Rightarrow (\mathrm{refl} : x = y)$$
   会被 `KERNEL-0⁻` **直接拒绝（`Rejected`）**。
2. **跨独立陈述与库条目层面：α-等价坍缩是真实存在的盲区**  
   - **具体例子 A（独立陈述的 α-等价撞车）：** 设现场有两个不同传感器读数 $x_{\text{north}} : \mathrm{Nat}$ 与 $y_{\text{south}} : \mathrm{Nat}$。若分别抽象两条单独的开放命题：
     - 命题 1：「北传感器读数大于 5」$\leadsto F_1 := \Pi (x : \mathrm{Nat}),\; x > 5 \to \dots$
     - 命题 2：「南传感器读数大于 5」$\leadsto F_2 := \Pi (y : \mathrm{Nat}),\; y > 5 \to \dots$
     在 `KERNEL-0⁻` 的规范字节中，$F_1$ 与 $F_2$ 均是 `Pi Nat (Pi (Gt (Var 0) 5) ...)`，**拥有完全相同的 `FaceId`**！若 `M1` 外没有显式开放假设标识表，系统将无法分辨「北和南各自大于 5」与「北被重复算了两次」。
   - **具体例子 B（`KERNEL-0⁻` 库内无法存放无证明的经验常量）：** 因为 `KERNEL-0⁻` 只有 `Def`（必须给出合法 `body : ty`）和 `IndDesc`，对于尚未证明的非空命题 $P : \mathrm{Prop}$ 或未知现实量 $s_{\text{obs}} : \mathrm{Nat}$，你**既不能**写无体常量（已无 `Posit`），**也不能**写 `opaque def s_obs : Nat := 0`（那会悄悄把现实观测值假造为 `0` 并在需要时欺骗世界绑定）。这反过来迫使一切未证明事实必须留在库外开放语境，库内只存闭合条件律 $\Pi (s:\mathrm{Nat}), \dots$。

### 2.2 开放前提下的部分推演（`说`）会断裂吗？

**裁决：纯演绎层面的 `说` 不断裂；但跨定理的共享前提对齐与标签保存会断裂，除非由 `Φ` 提供语境构建器。**

* **纯演绎同构（不断裂）：** 如 [`KERNEL-0 §4`](../wen-unification/KERNEL-0.zh.md#L161) 与 [`15 §5.2`](15-deep-review-astra.zh.md#L558-L563) 所示，在开放语境 $\Gamma_{\text{open}} = [x:\mathrm{Nat}, h_1: x > 0, h_2: \mathrm{ClosedBay}]$ 下把两步库定理 $L_1 : \Pi (n:\mathrm{Nat}), n>0 \to Q\,n$ 与 $L_2 : \Pi (n:\mathrm{Nat}), Q\,n \to \mathrm{ClosedBay} \to R\,n$ 串联起来，等价于在 `KERNEL-0⁻` 中核验完全闭合的余律定义：
  $$\vdash_{M1} \big(\lambda (x:\mathrm{Nat})(h_1:x>0)(h_2:\mathrm{ClosedBay}),\; L_2\,x\,(L_1\,x\,h_1)\,h_2\big) : \Pi (x:\mathrm{Nat})(h_1:x>0)(h_2:\mathrm{ClosedBay}),\; R\,x$$
  并且正如 [`KERNEL-0 §2.5`](../wen-unification/KERNEL-0.zh.md#L107) 所指出，判型器原本就不看墙标签，只看类型望远镜。因此 `KERNEL-0⁻` 完全能够核验部分实例化产生的「带洞余律 `未`」。
* **哪里会断（必须外补）：** 设另一处境里 $L_1$ 的前提是观察 `验`（$h_{\text{obs}} : T$），$L_2$ 的前提是规范 `愿`（$h_{\text{wish}} : T$）。若没有 `Φ` 侧维护一张结构化的开放语境表 $\Gamma_{\text{open}}$（记明每个变量槽的来源标签与真实目标），`说` 在打包 $\Pi (a:T)(b:T)\dots$ 时可能错误地将同一个变量同时代入 $h_{\text{obs}}$ 与 $h_{\text{wish}}$，或丢失「哪几个洞来自 `验`、哪几个洞来自 `愿`」的帕累托三层隔离（[`ONE-WEN §6 L156-L160`](../wen-unification/ONE-WEN.zh.md#L156-L160)）。

### 2.3 是否只是把 `Posit` 秘密重建进了 `Φ`？

**裁决：是——而且这恰恰说明 `C4 · 设定`（`AssumptionId + Tag ∈ {验, 愿, 闻} + TypedPred`）在开放世界推理中是不可约的，应当明说而非暗藏。**

对比 [`13 §2.1`](13-fundamental-categories.zh.md#L82) 与 [`16 §3.1`](16-unified-picture-and-blueprint-v2.zh.md#L118)：
- `16` 将 `C4` 从「元范畴主表」的 4 行中抹去名号，宣称砍掉 `Posit` 与 `BridgePosit`；
- 但同时 `16` 又把 `{验, 愿, 闻}` 与 `UseDecl` 槽位全部装进了 `Φ` 和 `M4`（[`14 §3`](14-foundation-tension-audit.zh.md#L148)：「所有 `验 / 愿 / 闻` 标签全部归位到 `Φ`（`ApplicationRecord`）的绑定槽」）。

**若不把这部分接口规格写死，`Φ` 就会变成“没有内容寻址与唯一 ID 保护的隐形 `Posit`”！** 正确做法不是把 `Posit` 塞回 `KERNEL-0⁻`（否则重开 `P0-1` 同面多根污染与 Lean 导出抽象膨胀），而是：
1. **`M1 (KERNEL-0⁻)` 保持纯 `2` 条目（`Def | IndDesc`）：** 库内 `100%` 定理 `posit_cone = ∅`，Lean 导出严格 `1:1`（`def`/`inductive`/`theorem`/`opaque`）。
2. **在 `Φ` 中显式确立 `OpenAssumption` 代数（取代暗藏 `Posit`）：**
   $$\mathrm{OpenSlot} := (\mathrm{SlotId} : \mathrm{Hash},\; \mathrm{Tag} \in \{\text{验}, \text{愿}, \text{闻}\},\; \mathrm{Ty} : \mathrm{FaceId\_Expr},\; \mathrm{TargetRef})$$
   - 任何一次 `说` 的联合推理与 `UseDecl`，都显式持有一张有序开放槽位上下文 $\Gamma_{\text{open}} : \mathrm{List}\langle\mathrm{OpenSlot}\rangle$（不同观测各自持独立 `SlotId`，绝不凭同类型合并）；
   - 送入 `M1` 核验时，确定性编译为闭合望远镜 $\Pi\,\Gamma_{\text{open}}, C$（在 `M1` 内自动以不同 de Bruijn 变量隔离）；
   - 失效传播沿 `Receipt → SlotId → UseDecl` 精确走，彻底保留 [`KERNEL-0 §2.4`](../wen-unification/KERNEL-0.zh.md#L100) 的防坍缩保证，同时不污染 `M1`。

---

## 三、`M2 (事/流)` vs `M3 (验)` 在测量反作用下的断裂诊断与耦合律

### 3.1 问题现场：[`ProbeCycle.lean`](../../../formal/Dao/Core/Communication/ProbeCycle.lean) 如何击穿“纯被动观测”假设

在 [`16 §2.1`](16-unified-picture-and-blueprint-v2.zh.md#L44-L48) 与 [`§3.1`](16-unified-picture-and-blueprint-v2.zh.md#L115-L116) 中：
- `M2` 负责 `(S, A, R)`、`Trace`、可逆栈 `ScopedCharts` 与不可逆 `Cut`；
- `M3` 负责 `obs : S → Q`、`CoverSite`、`FiniteLog`、`Continuation.Same` 与 `RealityReceipt`；
- 其隐含模型是 [`SerialStream.lean#L307-L310`](../../../formal/Dao/Core/Communication/SerialStream.lean#L307-L310) 的 **`modalChartStep`**（只改 `ScopedState Epi F`，原封不动保留 `World`）与 [`Observation.lean#L31-L119`](../../../formal/Dao/Core/Kernel/Observation.lean#L31-L119) 的**无副作用纯读出 `q : S → Q`**。同时，[`16 §2.2/§2.4`](16-unified-picture-and-blueprint-v2.zh.md#L69-L71) 又把决前探针 `验路` 算作 `M3` 在 `CutAt t < t_dead` 前的查验动作。

现在将 [`formal/Dao/Core/ProbeCycle.lean`](../../../formal/Dao/Core/Communication/ProbeCycle.lean) 放上测试台（`[Dao 已证]` `#[]` 公理）：
1. **初始隐状态与被动全盲（L18–36）：** `chain false = sites [0,1,6,9]` 与 `chain true = sites [-1,2,7,8]` 在规则 `step` 下形成周期 2 轨道；定理 `passive` 证明在允许读出点 `-3` 与 `4` 上，对任意时刻 $t$ 恒有 `evolve (chain b) t (-3) = false ∧ evolve (chain b) t 4 = false`。**纯 `M3` 被动观测永不分叉，必然停在 `FiberSplit`（`缺`）。**
2. **主动探针写入造成不可消除的物理反作用（L39–88）：** 必须在时刻 `0` 向世界写入一次激发态 `-5`：`trace b := evolve (fun i => (i == -5) || chain b i)`。于是：
   - **获得可分辨性（`readOdd`, L78–80）：** 在奇数拍 `2*k+1`，`trace b (2*k+1) (-3) = b`（`M3` 读出成功区分 `b`）；
   - **世界状态已被永久改写（`odd`, L41–43）：** `odd true = sites [-3, 0, 1, 6, 9]`，**它不再是原轨道 `chain false` 或 `chain true`**！
3. **后续可行动域与不可逆灾变（L90–172）：** 基于探后读出 `b` 做出终写 `write d (trace b (2*k+1))`：
   - 写对（`d = b`）由 `completedOrbit`（L130–140）进入目标周期 2 轨道 `target b`；
   - 写错（`d ≠ b`）由 `wrongTriple` 与 `wrongSpreads`（L143–172）在两拍内造出三连亮 `(-2, -1, 0)` 并向左侧无限传播（`evolve (finish b k d) (2+n) (-n) = true`）。

同理，现实中**读一次即销毁样本的生物/化学检测**、**触发状态跃迁的 API/传感器探针**，都具有相同结构。若直接套用 v2 未加限定的 `M2/M3` 划分，会出现**三处立即断裂**：

1. **裂缝 A（探针逃逸 `WorldToken` 与 `Rehearsal` 禁 `Cut`）：** 若系统把“探针读取”划归 `M3`，那么在 `ScopedCharts` 排练块里触发 `ProbeCycle.trace` 或消耗性传感器，就会绕过 `M2` 的仿射 `WorldToken` 与不可逆准入门禁，把物理写操作伪装成“只是看了一眼”。
2. **裂缝 B（在过期状态上做信念滤波）：** 探针执行后，世界已从 $s_0 = \text{chain } b$ 转移至 $s_1 = \text{odd } b$。若 `M3` 直接把读出 $z = b$ 交回给探前信念集合 $\{ \text{chain } \mathrm{false}, \text{chain } \mathrm{true} \}$ 而不是探后像集合 $\{ \text{odd } \mathrm{false}, \text{odd } \mathrm{true} \}$，后续规划 `write d` 的前置状态就完全错了（在 `ProbeCycle` 里，`write` 作用对象是 `trace b (2*k+1)`，不是 `chain b`）。
3. **裂缝 C（期限与恢复空间被探针自身消耗）：** 探针自身耗时 $\Delta t$ 且改变可达锥 $\mathrm{Cone}^+(s_1)$。被动观测不缩减可达集合，而主动探针完全可能把系统推进再也来不及补救或无法回到原初态的分支（违反 [`irrevCutEscapesRollback`](../../../formal/Dao/Core/Communication/SerialStream.lean#L391-L403) 的 `Reach` 对称性）。

### 3.2 保持 `M2` 与 `M3` 一致而不合并的精确耦合律 `[构造/裁决]`

我们**不应**因此把 `M2` 与 `M3` 合并（合并会混淆「世界被改变」与「观测到什么」，直接破坏 `surfaceSyncAllowsDecisionConflict` 与 `irrevCutEscapesRollback`）。只需在 v2 中明确立下以下**三条耦合铁律**：

1. **定律 I · 测量算子归属分离律（Passive `obs` vs Active `a_probe`）：**
   - **`M3` 原生 `obs : S → Q` 严格限定为零写副作用的纯读出投影**（满足 `modalChartStep` 不改 `World`）。
   - **凡会改写世界状态或消耗资源/不可逆读取的主动探针，本体上是一个 `M2` 动作 $a_{\text{probe}} \in A$**（可接随后的 `M3` 被动读出 `obs` 组成复合协议步 `(a_probe ; obs)`）。它必须像其他 `M2` 动作一样声明 `Reversible | Irreversible`、消耗/转移 `WorldToken`、受 `M4` 授权、并计入 `WriteGraph` 写足迹。
2. **定律 II · `M2 × M3` 顺序前推滤波律（Pushforward Belief Update）：**
   当信念集合为 $B \subseteq S$（或相容轨迹前缀开集 $B_T(h)$），执行一次（主动或空）`M2` 步进 $a$ 并紧接 `M3` 读出 `obs(s') = z` 后，新信念**必须**同时经由 `M2` 转移像与 `M3` 观测纤维更新：
   $$B'(B, a, z) \;:=\; \big\{\, s' \in S \;\big|\; (\exists s \in B,\; R(s, a, s')) \;\land\; \mathrm{obs}(s') = z \,\big\}$$
   （对应 [`ONE-WEN §6 L188`](../wen-unification/ONE-WEN.zh.md#L188) 的 `beliefNext = 走一步能到的 ∩ 新读数的纤维`）。  
   *在 [`ProbeCycle`](../../../formal/Dao/Core/Communication/ProbeCycle.lean#L39-L95) 上的精确核对：* $B_0 = \{\text{chain } \mathrm{false}, \text{chain } \mathrm{true}\}$ 经 $a_{\text{probe}} = (\text{light }(-5) \text{ 演化 } 2k+1 \text{ 拍})$ 映成 $\{\text{odd } \mathrm{false}, \text{odd } \mathrm{true}\}$，再与 $\mathrm{obs}(s') = s'(-3) = z$ 求交，得到单点信念 $\{\text{odd } z\}$——既精确识出 $b=z$，又把后续 `write d` 的真实基态锁定在 $\text{odd } z$ 而非 $\text{chain } z$。
3. **定律 III · 探前联合可行性与隔离门（Pre-Probe Viability & `AirGapCut`）：**
   `说` 在 `Cut` 前提议任何主动探针 $a_{\text{probe}}$ 时，`M2 × M3` 必须联合校验三条：
   - **探后可分性：** 在 $R(B, a_{\text{probe}})$ 的像上，`obs` 确能分离目标分裂谓词（即存在不同结果 $z_1 \neq z_2$ 分开原分裂对，如 `readOdd false k ≠ readOdd true k`）；
   - **探后可行动作存在性与期限余量：** 执行 $a_{\text{probe}}$ 消耗时长 $\Delta t$ 后，剩余时间 $t_{\text{now}} + \Delta t < t_{\text{dead}}$ 内，对每条可能读出结果 $z$，探后信念 $B'(B, a_{\text{probe}}, z)$ 上**仍存在统一可行动作**（即 [`Observation.Response.Shared`](../../../formal/Dao/Core/Kernel/Observation.lean#L807-L808) 成立，且仍存在成功延续，如 `ProbeCycle` 中 `write b (odd b)` 仍能满足 `Success b k b` 达成 `completedOrbit`）；
   - **因果隔离或显式声明反作用：** 若该探针自称「只读观察不改变判定靶标」（如基准评测或审计探针），必须在 `Φ_ref` 中证出 [`Observation.AirGapCut`](../../../formal/Dao/Core/Kernel/Observation.lean#L751-L775)（从探针写节点 `policyWrite` 到目标锚点 `anchor` 无 `WriteReach` 路径）；若存在写路径（如 `ProbeCycle` 的 `-5 → -3`），则严禁声称「无扰动被动观察」，必须在 `Φ` 显式按定律 II 走前推滤波。

---

## 四、活的一维串行语言与人机交互聚焦动力学在 v2 中的精确归属

### 4.1 v2 确实把「活一维流与交互聚焦」切碎并边缘化了 `[读码·已核]`

对照仓库已有核心结构与 v2 [`16 §3.1`](16-unified-picture-and-blueprint-v2.zh.md#L112-L124) 的元范畴表，可以清晰看到一处严重的**表达重心偏移与碎片化**：

1. [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean) 研究的是**受上下文键控的一维串行符号步进流**（`runUnder step k s ws`、`Synced ↔ ResetsOn`、`surjectiveStreamNeverSyncs`、`surfaceSyncAllowsDecisionConflict`、`CrossingVsStack`、`ScopedCharts`）；
2. [`ONE-WEN §1, §2, §5, §6`](../wen-unification/ONE-WEN.zh.md#L40-L215) 与 [`16 L54`](16-unified-picture-and-blueprint-v2.zh.md#L54) 中的**在线聚焦动力学**（沿话语步进更新境 `Γ`/信念、三份焦点栈 `临`、[`resolveFocus`](16-unified-picture-and-blueprint-v2.zh.md#L54) 平局报 `.openLocus`、`说` 输出帕累托前沿与最粗 `验路` 探针）；
3. [`mirror/`](../../../mirror/README.md) 的实时人机协同接口（[`mirror_core.py`](../../../mirror/legacy/mirror_core.py) 的 `mirror_reflect` / `mirror_verify_sketch`、[`thermometer.py`](../../../mirror/thermometer/operational.py) 的分裂/期限/选择器 `K(z)` 探针、[`wen4_bridge.py`](../../../mirror/wen/wen4_bridge/__init__.py) 的双 WASM 无回声降落）。

**在 v2 中，这三者被劈散在四个角落，失去了统一的运行视图：**
- v2 §3.1 把 **`M2`** 压缩成了「物理过程与世界落刀（`Process & World-Cut`）」，看上去只管执行和 `Cut`；
- v2 §3.1 把 **`M3`** 压缩成了「静态观测商、覆盖与回执（`Observation, Cover & Receipt`）」，看上去只管静态数据和回执表；
- v2 §4.2 砍掉了日常走 `.wen1 → WIR-1 → Prelude-0`，却没有交代**未写入受控 `.wen1` 之前的活对话/符号变换流**在哪里按步运行；
- `mirror/` 仅被记为横贯纪律 2 中的「非信任 `S2` 前端」，没有接入它作为**人机交互聚焦闭环（Interactive Focusing Loop）**的动态角色。

### 4.2 零范畴膨胀（Zero Category Inflation）的统一安置方案 `[构造/裁决]`

**不需要增设第 5 个元范畴（守 [`DE-30`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L144) 与 [`13 §5`](13-fundamental-categories.zh.md#L228) 极简原则）**。活的一维串行语言变换与人机交互聚焦动力学，本就是 **`M2` 双模态 + `M3` 焦点商读出 + `Φ` 槽绑定 + `M4` 选择 + `S2/S1` 边界** 上的一个标准闭环。建议对 v2 §3.1 作如下精确补全：

#### 1. 一维串行符号变换流 = `M2`「可逆认识流模式」 × `M3`「覆盖/焦点商」
将 **`M2` 的 `Process (S, A, R)` 明确划分为两个严格隔离的模态**（正合 [`SerialStream.lean#L307-L310`](../../../formal/Dao/Core/Communication/SerialStream.lean#L307-L310) `World × ScopedState Epi F` 的双层本体）：
- **模态 2A · 可逆认识与一维符号流（`Process Σ_lang Sym`，无 `WorldToken`）：**  
  状态为 $\Sigma_{\text{lang}} = (\text{Epi},\; \text{ScopedState}(\text{Epi}, F),\; \mathcal{C}_{\text{active}},\; \text{Prior}_0,\; \text{FocusStack}\text{（临）})$，输入动作即一维离散词元/子句流 `ws : List Sym`（或交互对话轮次）。每步读入一个词元 `w_t` 并结合键 `(Cover, Prior₀, Alt)` 转移认识态（`ablationNotBareRepresentable` 证不可去键）；跨度满足 `ProperlyNested` 时走 LIFO `ScopedCharts`，交叉（如 `互文`）时路由至 `M3` `CoverSite` 粘合；出现多解平局时 `resolveFocus` 在 `M3` 中直接输出 `.openLocus`（`缺`），严禁静默选边（`DE-28`）。
- **模态 2B · 不可逆世界落刀（`Process World CutAct`，消耗 `WorldToken`）：**  
  即 v2 原文描述的宿主 `4` 态 `Cut` 与物理变更，严禁在模态 2A 的 `scope` 内部触发。

#### 2. 跨主体语言同步（人–AI 沟通）= 乘积状态 `Σ_human × Σ_AI` 上的 `M2 × M3` 商重置
[`SerialStream.lean#L87-L205`](../../../formal/Dao/Core/Communication/SerialStream.lean#L87-L205) 揭示的跨主体通信动力学，正落在这对直积上，不引入任何新范畴：
- **真正有效沟通（`Synced ↔ ResetsOn`）：** 串行消息流 `ws` 将人（$\Sigma_H$）与 AI（$\Sigma_A$）在任务相关读出商 $q_{\text{task}}$ 上重置到同一纤维（`syncedIffJointReset`）。[`surjectiveStreamNeverSyncs`](../../../formal/Dao/Core/Communication/SerialStream.lean#L171-L180) 证明：纯双射/无损复读（`toggleStep`）永远不能把异构双方拉入共识；**语言之所以能同步，正因为有损商投影丢弃了与任务无关的私有差异**，但同时必须受 [`Continuation.exactSummaryIffSame`](../../../formal/Dao/Core/Kernel/Continuation.lean#L77-L79) 约束，确保不丢掉未来任务关键区别。
- **口号假同步陷阱（`surfaceSyncAllowsDecisionConflict`）：** 若双方只在粗糙表层标签（`Prod.fst`，如口头都说「安全/已验证」）达成 `Synced`，而隐藏维（`Prod.snd`，如 `P0-4` 极性、雪蟹繁殖门槛、`DE-28` 丢弃子句）仍分裂，表层同步恰恰掩盖行动冲突。

#### 3. 人机交互聚焦动力学 = `mirror/` (`S2`) ↔ `说/thermometer` (`S1 M3`) ↔ `Φ` ↔ `M4/M2` 闭环
把 [`mirror/`](../../../mirror/README.md) 正式定位为**「非信任 `S2` 聚焦前端，驱动 `S1` `M3` 分裂探测与 `Φ` 槽补全」**：

```text
  [1. 活一维自由表达/对话流 (S2)]
     Human prompt + AI draft ──► mirror_core / sketch_bridge / native_wen_proposer
                                 · 标出未声明 (Cover, Prior₀, Alt) 与写图/不可逆风险 (can_certify_grounded: false)
                                        │
                                        ▼
  [2. 无回声 S1 拆分与聚焦诊断 (M3 + 说)]
     Dual-WASM (wen4_bridge) + thermometer (K(z)/Split/Deadline) + 说
     · 排除 Python 预判推荐 (L4); 输出带见证四值:
       - 缺 (FiberSplit / .openLocus) → 给出期限内最粗区分探问「验路」
       - 未 (缺 Φ_ground 槽 / 缺前提) → 列出具体 Obligs(Φ_ref) 欠账
                                        │
                                        ▼
  [3. 人机聚焦交互轮 (M4 愿/闻 + M2 模态2A/2B)]
     人或 AI 选择:
       (a) 精化 1D 表达 → 写入受控 .wen1 (消解 Cover 歧义 / 细化 obs_fine)
       (b) 补齐 Φ_ground 槽 → 挂载有效 Receipt 或登记 闻/愿 假设
       (c) 触发 M2 主动探针 a_probe → 按 §3.2 前推滤波律更新信念
                                        │
                                        ▼ (当且仅当 UseState 窗内有效 ∧ Response.Shared ∧ M4 Authorized)
  [4. 模态 2B 落刀 (M2 Cut)] ──────────► 不可变 UseDecl + 只增纪年记录
```

此闭环解释了 [`AGENTS.md#what-we-are-doing`](../../../AGENTS.md#what-we-are-doing) 追问的「人和 AI 怎样在还来得及的时候共同改变方向」：**方向调整不是靠 LLM 内部神秘表征（已受 [`DE-22`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L129)/[`DE-26`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L133) 证伪），而是人机通过 1D 串行聚焦流（`mirror/ ↔ 说`）不断收缩 `M3` 观察纤维 $B_T(h)$、补齐 `Φ` 开放槽位、在 `t < t_dead` 前用最粗 `验路` 消除假共识，最后才由 `M4` 授权交 `M2` 落刀。**

---

## 五、对 Blueprint v2 (`16`) 的最小修订补丁与可证伪停机线

### 5.1 建议合入 `v3` 的五处最小规格修订（无重写、仅补缝）

1. **修订 `16 §3.1`（`Φ` 行）与示意图：** 明写 `Φ = Φ_ref ∘ Φ_ground`，注明 `Φ_ref` 在 `M1` 内核验形式模型间精化与结构体展开，`S1 Obligs(Φ_ref)` 从 `M1` AST 机械提取开放槽并强制 `100%` 绑定 `Φ_ground`（受 `S1 ReceiptAdapter` 与 `C09` 执行回放双校验）。
2. **修订 `16 §3.1` & `§4.2`（`KERNEL-0⁻` 去 `Posit` 后果）：** 保留 `KERNEL-0⁻` 纯 `2` 条目，但在 `Φ` 契约中显式立名 **`OpenSlot = (SlotId, Tag ∈ {验,愿,闻}, Ty, TargetRef)`** 作为跨陈述/跨步骤开放假设的唯一身份承载体，防止 α-等价合并与标签丢失。
3. **修订 `16 §2.1 / §3.1`（`M2/M3` 测量反作用）：** 明文禁止把写世界/耗资源的探针算作 `M3` 被动 `obs`；写入 §3.2 的**测量算子归属分离律 + `M2 × M3` 前推滤波律 $B'(B,a,z)$ + 探前 `Response.Shared` & `AirGapCut` 联合门**（以 [`ProbeCycle.lean`](../../../formal/Dao/Core/Communication/ProbeCycle.lean) 为标准基准用例）。
4. **修订 `16 §3.1`（`M2` 表述与 `mirror/` 角色）：** 在 `M2` 中明分**模态 2A（可逆认识与 1D 符号流 `Process Σ_lang Sym`）**与**模态 2B（不可逆世界 `Cut`）**；把 `mirror/ + 说` 明确纳入 §2/§3 为「人机交互聚焦闭环」，补足 [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean) `Synced ↔ ResetsOn` 与 `resolveFocus` 的工程落点。
5. **补充有界判别基准（接续 `16 §5.2` `D1–D7`）：** 建议在 `D1–D7` 之后增加两项接缝判别：**D8（`ProbeCycle` 反作用基准）**——必须拒绝把 `trace (-5)` 当无副作用读出，正确将后续 `write d` 的前提状态更新为 `odd b` 并识别错写导致的 `wrongSpreads`；**D9（开放假设身份基准）**——两条同型不同来源观测 `obs_north : Nat` 与 `obs_south : Nat` 在跨定理 `说` 组合时不得因 α-等价撞成同一 `SlotId`。

### 5.2 可证伪与停机条件（`[可证伪/开放]`，遵守 [`AGENTS.md`](../../../AGENTS.md#when-to-continue) & [`DE-14`/`DE-24`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L105)）

1. **推翻 `Φ = Φ_ref ∘ Φ_ground`：** 若实际工程中发现存在核心跨层案例（如 `ONE-WEN §6` 多步安全或带高阶回执触发的重规划），使得 `Φ_ref` 无法把动态协议性质隔离在 `W_spec` 参数望远镜 $\Delta_{\text{spec}}$ 外侧、被迫把 `Cut` 状态机或 `Receipt` 验证器塞回 `M1` 内部（即命中 [`14 F-III-1`](14-foundation-tension-audit.zh.md#L163-L165)），则本分解失败，需重审 Foundation III 与 Foundation I 的边界。
2. **推翻 `M2/M3` 耦合律的充分性：** 若在非确定性或并发多主体探针中，存在「同时满足前推滤波律 $B'(B,a,z)$ 与单步探后 `Response.Shared`，却因未跟踪观测事件自身的历史纠缠/并发竞态而仍导致误判」的真实反例，则必须把状态空间扩写为历史轨迹层而非单状态信念 $B \subseteq S$。
3. **装置级停机线（守 [`DE-24`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L131) 与 `MIR-RRI-2` 诚实基线）：** [`docs/LOOP.md`](../../LOOP.md#L13,L30) 已记录现役校准后的 Mirror 在 `MIR-RRI-2 v3` 上对 `Arm2_ProvenanceOnly` 仍呈 `DEFEATED`（BenFPR `0.3600`、`p = 0.122078`）。若上述 `Φ_ref ∘ Φ_ground` 与交互聚焦闭环在 `v0.1` 盲锁留出集上仍无法在真缺陷捕获与良性误报控制上正面击败 `ProvenanceOnly` 基线，**立即停止扩建新语言/新核层**，只保留轻量化回执口径校验与只增账本。

---

## 附：本轮直接核对依据清单

- **设计蓝图与综述：** [`16-unified-picture-and-blueprint-v2.zh.md`](16-unified-picture-and-blueprint-v2.zh.md)、[`13-fundamental-categories.zh.md`](13-fundamental-categories.zh.md)、[`14-foundation-tension-audit.zh.md`](14-foundation-tension-audit.zh.md)、[`15-deep-review-astra.zh.md`](15-deep-review-astra.zh.md)、[`NATIVE-WEN-BLUEPRINT.zh.md`](NATIVE-WEN-BLUEPRINT.zh.md)、[`KERNEL-0.zh.md`](../wen-unification/KERNEL-0.zh.md)、[`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md)。
- **治理与历史账本：** [`AGENTS.md`](../../../AGENTS.md)、[`docs/LOOP.md`](../../LOOP.md)、[`dead-ends-and-retractions.zh.md`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)（`DE-01..DE-33`）。
- **零公理 Lean 源码（直读符号与行号）：** [`ProbeCycle.lean`](../../../formal/Dao/Core/Communication/ProbeCycle.lean)、[`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean)、[`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean)、[`FiniteLog.lean`](../../../formal/Dao/Core/Kernel/FiniteLog.lean)、[`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean)、[`Unfolding.lean`](../../../formal/Dao/Core/Kernel/Unfolding.lean)、[`Continuation.lean`](../../../formal/Dao/Core/Kernel/Continuation.lean)、[`Openness.lean`](../../../formal/Dao/Core/Kernel/Openness.lean)、[`LocalRegeneration.lean`](../../../formal/Dao/Core/Communication/LocalRegeneration.lean)、[`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L99-L110,L379-L448)。
- **Mirror 与适配器源码：** [`mirror/README.md`](../../../mirror/README.md)、[`mirror/mirror_core.py`](../../../mirror/legacy/mirror_core.py#L1-L120)、[`mirror/thermometer.py`](../../../mirror/thermometer/operational.py#L1-L150)、[`mirror/receipt_adapters.py`](../../../mirror/verifiers/receipt_adapters/__init__.py#L390-L435)。
- **隔离与只读声明：** 全程严格未读取 `17b-v2-dynamics-completeness.zh.md` 与 `18-v2-review-astra.zh.md`；未新建 `.lean` 或修改他文/代码；未运行构建/测试；未执行 `git add` / `git commit`。
