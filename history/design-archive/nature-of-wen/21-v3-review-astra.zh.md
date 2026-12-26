# Blueprint V3 独立跨模型审阅报告（Codex Astra High）

> **审阅对象：** [`19-blueprint-v3.zh.md`](19-blueprint-v3.zh.md)（共 411 行，下称 **V3**）  
> **严格隔离声明（Cycle-B）：** 本次调用与后续仓库核验全程严格排除 `20-v3-redteam-audit.zh.md` 与本报告自身，仅基于 V3 原文与仓库源码独立审阅。  
> **CLI 调用记录：**  
> - **工作目录：** `/Users/ren/theories`  
> - **执行命令：** `cx -m astra -e high --fresh`（通过 `stdin` 传入自包含只读审计任务，异步参数 `WaitMsBeforeAsync=10000`, `NotificationTimeoutSeconds=300`）  
> - **模型与推理强度：** `gpt-6.3-astra/high`（`read-only` 沙箱）  
> - **Session ID：** `01a28333-7ba4-71e2-abc9-32336de27478`（`cx -r 01a28333-7ba4-71e2-abc9-32336de27478 "..."`）  
> - **运行统计与本地日志：** `515s`（`8m36s`）· `2693.1k tokens` · `23 cmds` · `/Users/ren/.cache/cx/runs/20261217-155158-87214`  
> **核验范围声明：** 本报告由 Astra 与本会话按只读要求逐行核对 Lean / Python / JSON / Markdown 源码与 SHA-256 摘要，未修改源码、未运行 Lean 编译或全量测试套件（全量检验留待阶段末）。

---

## 总括裁决（Executive Verdict）

**结论：尚未收敛（NOT CONVERGED）。**  
Foundation III（四元语义切分 + `Φ` 受检解释桥）作为工作架构假说值得保留；但 V3 仍存在 **7 项 P0 级阻断缺陷** 与多项 **P1 级规格/引用断口**。V3 已经具备开展有界 `v0.1` 实证实验的基础，但作为完整系统实现合同仍为时过早。

最严重的数学发现是：**V3 可以在其声明的 `TimedSim`（`Lift` + `Realize`）条件全部满足的情况下，丢掉它承诺保留的存在性恢复能力（`Reach` / `OpenFuture`）。** 此外，案例三要求单个世界节点同时处于 `Uncertain(Cut₃)` 与 `Tainted(UseId₁, r_refute)`，而其自身声明的互斥求和类型无法表达该状态。

| 审查域 | 裁决 |
|---|---|
| 四元语义职责切分（`M1–M4`） | **保留（Retain）** |
| `KERNEL-0⁻` 作为纯核候选 | **暂行保留（Retain provisionally）** |
| `Φ` 非空、身份标识与 TCB 边界 | **P0 阻断** |
| 非确定性模拟与恢复保持（`TimedSim`） | **P0 阻断** |
| 测量反作用（`M2 × M3`） | **方向正确，准入契约不完备（P0）** |
| 异步并发落刀与对账解污 | **P0 阻断** |
| 运行中演化迁移与义务守恒 | **P0 阻断** |
| 可修订治理（`M4` / `NormRecord`） | **P0 阻断** |
| 活一维串行交流 | **P1**（附安全关键型重置死枝反例） |
| 案例一（`闭蕴破证` / `CoverSite` / `ScopedCharts`） | **主体正确，存在不完整实例化与 P1 修正** |
| 案例二（`EBS-SNOW-CRAB-V1`） | **算术正确，Mirror/检查器落地声明与源码矛盾** |
| 案例三（异步并发 / 迁移 / 治理） | **内部类型与时序不一致，未能端到端闭环** |
| `v0.1 → M0–M3` 路线图 | **立即收缩 `v0.1` 范围** |

---

## 一、审阅完整性与基线对照（HEAD vs 工作区实态）

V3 声明基线为 `HEAD = 980210efc5a2c1e5b4e70a393bd85db56e00ddbb`（与 `git rev-parse HEAD` 一致）。但工作区存在先验未提交修改，导致 V3 混用了两个快照的事实：

| 证据项 | 已提交 `HEAD` | 当前工作区（Working Tree） |
|---|---|---|
| 雪蟹校验脚本键名（[`verify_balance_rejection.py`](../../../empirical/ecological/ebs-snow-crab-v1/verify_balance_rejection.py)） | 渔季 `"2017/18".."2020/21"` | 日历年 `"2018".."2021"` |
| 存储报告键名（[`balance_rejection_report.json`](../../../empirical/ecological/ebs-snow-crab-v1/results/balance_rejection_report.json#L17-L22)） | 渔季 `"2017/18".."2020/21"` | 渔季 `"2017/18".."2020/21"` |
| 雪蟹四份源码/文档 SHA-256 | 与冻结一致 | 全部四份已变动（见 §四核验表） |
| [`mirror/receipt_adapters.py`](../../../mirror/verifiers/receipt_adapters/__init__.py) | 337 行 | 480 行 |
| [`mirror/thermometer.py`](../../../mirror/thermometer/operational.py) 精确性门 | 信任调用方传入的 `independently_verified` 布尔标志（467 行） | 校验已验证回执存在性（654 行） |

下文以 `V3:Lx` 指代 [`19-blueprint-v3.zh.md`](19-blueprint-v3.zh.md) 的对应行号；源码默认指当前工作区，必要时显式标明 `HEAD`。

---

## 二、七项 P0 级阻断缺陷（Codex Astra Findings）

### P0-1. `Φ` 仍容许局部子集覆盖与循环落地

> **定位：** `V3:L49–86, L136–148`, `D11` (`V3:L398`)

1. **非空门不等价于覆盖目标人群（反例）：**
   V3 `L59` 的 `nonVacuity : ∃ x, TargetInit x ∧ (∃ s, ModelInit s ∧ I(x, s))` 仅排除空关系 `I = ∅`。设存在两个观测完全相同的容许初始世界 `good`（有模型代表 `m` 且安全）与 `bad`（无模型代表且不安全），令 `I = {(good, m)}` 且两者皆有自环：非空见证存在，限制在关联对上的所有模拟与结论搬运义务全绿，但危险世界 `bad` 被完全漏在证明之外。
   - **最小外科手术修正：** 将 `nonVacuity` 拆分为「目标域非空 + 全称初始覆盖」：
     $$\exists x,\; D(x) \land TargetInit(x), \qquad \forall x,\; D(x) \land TargetInit(x) \implies \exists s,\; ModelInit(s) \land I(x, s)$$
     并要求后续可达状态沿轨迹保持该对应，且实际应用必须绑定至同一 $D$。

2. **循环判据 `AdmissibleJustification(admittedDomain) ⊥ targetClaim` 缺乏语义与可检定义：**
   `V3:L60` 未定义 `⊥`。即使遵守 `L143` 的 `PreReg < Receipt` 时序锁，构造者仍可预注册 `targetClaim := AllSeasonsViable` 与 `D(x) := ∀ k, floor ≤ stock(x, k)`——名异实同；或把目标暗藏在 `I`、观测映射、准入引理或适配器成功条件中。
   - **最小外科手术修正：** 建立涵盖域选择、目标、观测、模型对应、阈值、回执与检查器输入的显式依赖 DAG，拒绝结构自依赖；要求独立论证域覆盖理由，并将尚未机械证明的语义独立性显式标为外部假设（不对 `v0.1` 提出一般 Lean 命题语义独立性的不切实际机械证明要求）。

---

### P0-2. `OpenSlot` 身份与 `Obligs` 尚不足以闭合 TCB

> **定位：** `V3:L38, L53–55, L61, L76–86, L147–148`

1. **`BindingId` 单靠 `(targetRef, epoch)` 仍撞车：**
   同一 `(targetRef = NorthBay, epoch = 7)` 下，`slot A`（实测存量 `6` 百万尾）与 `slot B`（许可捕捞 `6` 百万尾）同属 `Nat`、同域、同纪元，但命题内容、来源与规范角色截然不同；甚至同一物理量的两次独立测量也需独立撤回身份。
   - **最小修正：** 严格分离三层身份——`SlotId`（具体实例化绑定器/字段出现位）、`BindingId`（语义应用 + 角色/作用域/单位/来源/纪元）、`ReceiptId`（单次证据事件）；仅允许经检查的显式别名共享。
2. **外层 `Π` 扫描做不到承诺的「100% 槽位与字段提取」：**
   以 [`MultiSeasonRegen.lean#L105-L116`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L105-L116) 的 `bayStockConservation (b : BayTraj) (k : Nat)` 为直接反例：外层 `Π`-望远镜只有 `b` 与 `k`，并不直接出现五个 `BayTraj` 字段，而证明体实际仅消耗 `b.harvestLe k`；嵌套结构体、不透明定义、依值投影下问题更棘手。
   - **最小修正：** `v0.1` 明确限定可提取的受限语法片段，规定结构体字段与依赖路径的受检递归展开规则；超出片段一律拒收为 `Unresolved`；削减载体义务必须另行核验单独的弱化定理。
3. **`WallTaint` 不可信任提案字段，且纯粹性不止 `hasEff`：**
   [`CoproductAndCovering.lean#L671-L712`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 与 [`#L783-L800`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 定义了四个污名位（`hasS2, hasS3, hasU, hasEff`）。纯 `理 [S1]`（`WallTaint.pureS1`）要求**四位全为 `false`**，而非仅卡 `hasEff`；且 `WallTaint.dischargeEff`（`L711-L712`）本身只是数据变换，函数签名不携带停机证明。若不从已核验依赖重算闭包，提案方可直接伪报 `taint = pureS1`。
   - **最小修正：** 由受检依赖集合自底向上计算 `WallTaint`，`dischargeEff` 必须以经核验的停机证书为前置条件且保留其余三位。
4. **`Φ_check` 端到端可靠性链条尚未建立：**
   `V3:L82` 把多项有限检查器写成已就绪，与仓库实态不完全相符：[`Refinement.lean#L1060-L1100`](../../../formal/Dao/Alignment/Runtime/AuditGuard.lean#L1060-L1100) 确有布尔检查与 `cutMaskAndTaintPathMutex`，[`CoproductAndCovering.lean#L557-L621`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 为命题结构与粘合定理，**但 `formal/Dao/` 内并不存在 `ControlReach` 声明**，且 [`docs/LOOP.md#L24`](../../LOOP.md#L24) 明确标明运行时到 Lean 的形式对应仍敞开（`runtime-to-Lean open`）。若提交给 `AirGapCut` 检查器的图漏掉通往裁决器的真实写边，检查器即使全绿也防不住绕过。
   - **最小修正：** 对每项受信可执行检查器逐一指明输入编码、校验器、可靠性定理、执行对应关系与残留外部假设；承认 TCB 实际大于两座纯核。

---

### P0-3. `TimedSim.Realize` 无法保持存在性恢复（最深数学缺陷）

> **定位：** `V3:L185–199, L239`, `D12` (`V3:L399`)

[`Guarantee.lean#L32-L43`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L32-L43) 与 [`#L58-L62`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L58-L62) 定义的交替模拟（`Simulation` / `Transfers`）要求目标方响应动作覆盖其自身全部可能后继，但允许略过源方部分分支——正因如此，**它不能一般性地保持任意存在性恢复。**

- **反例：**
  - 模型 `M`：`m --a--> m`、`m --a--> recovered`、`recovered --a--> recovered`；
  - 世界 `W`：`w --a--> w`；
  - 关系 `R = {(m, w)}`；全态安全，唯独 `recovered` 满足 `Recover`。
  - 结果：`Lift` 通过（世界唯一转移匹配 `m → m`）；`Realize` 通过（模型唯一 `Enabled` 动作 `a` 在世界 `Enabled`，且世界后继 `w` 落回 `(m, w) ∈ R`）；时间与预算不等式可取平凡。模型满足更强的 [`Persistence.OpenFuture`](../../../formal/Dao/Core/Dissipation/Deadlines.lean)（任意 [`Unfolding.Reach`](../../../formal/Dao/Core/Kernel/Unfolding.lean#L378-L386) 可达态皆可达 `recovered`），而世界根本没有恢复路径！
- **最小外科手术修正：** 废除 `Lift` / `Realize` 二分法，按主张类型建立**逐类对应表**：

| 主张类型 | 所需保持对应关系 |
|---|---|
| 全称安全不变式 | 世界每个后继均有相关联的模型后继（反向模拟 `Lift`） |
| 存在性恢复（`Reach`） | 显式保持特定模型见证路径或对应后继存在性 |
| 受控恢复（`Guarantee.Can`） | 存在可由观测实现的单一动作，其所有世界后继皆达目标 |
| 必然最终恢复 | 进度/秩函数与显式调度公平性假设 |
| 随机恢复 | 定量保持策略的转移核误差界 |

---

### P0-4. 测量、带守卫重置与期限门会静默丢弃失败分支

> **定位：** `V3:L190–214, L245, L410`

1. **不可用探针可空真通过（`A`）：**
   设 $B = \{s_0, s_1\}$，$a_{\text{probe}}$ 仅在 $s_0$ 可用（`Enabled`），在 $s_1$ 不可用，却把 `probeSafe` 在两态都设为真。所有非空报告均有共同可行回应，但 $s_1$ 根本执行不了该探针！[`Handoff.lean#L20-L57`](../../../formal/Dao/Core/Kernel/Handoff.lean#L20-L57) 已借 `Common` 与 `observed.enabledIff` 防止此洞，但 `V3:L210` 漏写了请求参数 `d : D` 且未把 `Common` 设为探前必要门。
   - **修正：** 在 `Channel.move` / `report` 中显式保留请求索引 `d : D`（或特化 `D = PUnit`），并将 `Handoff.Common` 设为强制探前条件。
2. **带守卫重置可掩盖死枝（`B`）：**
   `V3:L245` 承接 [`17b-v2-dynamics-completeness.zh.md#L41-L44`](17b-v2-dynamics-completeness.zh.md#L41-L44) 的 `NonVacResetsOn / RelSynced` 仅要求「存在一条带守卫完整迹，且所有完整带守卫迹一致」。对词 `[a, b]`，若 `s --a--> live --b--> answer` 同时 `s --a--> dead`，仍可通过检查却在 `a` 后死锁（与 [`GatedRuntime.gatedRuntimeDeadEnd`](../../../formal/Dao/Alignment/Runtime/GatedRuntime.lean#L59-L64) 同构）。耗尽预算的分支同理被静默筛掉。
   - **修正：** 要求**每个可达前缀**均容许下一步，且**每个实际后继**均满足守卫；显式要求初态集合非空，时限协议需包含完成进度。
3. **期限检查使用了下界 `min_exec` 而非上界（`C`）：**
   `V3:L222` 写 `clock + min_exec < deadline`。若 `clock = 8, deadline = 10`、实际耗时区间 `[1, 5]`，`8 + 1 < 10` 通过，合法执行却可在 `13` 完成而严重逾期。同时 `L191` 用 `≤`、`L222` 用 `<`，端点约定自相矛盾。
   - **修正：** 明确期限约束提交、完成还是履行，保证按期完成必须预留所有剩余必经步骤的**上界**，并统一端点不等号。
4. **现役 `thermometer.py` 尚未实现测后反作用选择（`D`）：**
   [`TimelyObservation.lean#L89-L111`](../../../formal/Dao/Alignment/Theory/TimelyObservation.lean#L89-L111) 对原态求输出；而工作区 [`mirror/thermometer.py#L381-L445`](../../../mirror/thermometer/operational.py#L381-L445) 按报告分组后仍用**探前原状态标识符**去查 `ok_actions_by_state`，导致「从 `stock=5` 采样消耗至 `4`」仍按 `stock=5` 放行超额捕捞。
   - **修正：** 必须先用 `Handoff.after` 构造测后可达范围，再在该测后范围上评估可接受性与资源（只扣一次探针代价），并依 [`Observation.sharedIffCommon`](../../../formal/Dao/Core/Kernel/Observation.lean#L803-L814) / [`TimelyObservation.timelyObservationPointwiseFiniteIff`](../../../formal/Dao/Alignment/Theory/TimelyObservation.lean#L241-L251) 要求跨占格的选择器函数。

---

### P0-5. 并发与对账状态机无法表示案例三本身

> **定位：** `V3:L159–172, L219–229, L344–363`

1. **`WorldNode.taint` 互斥求和类型与案例三直接矛盾（`A`）：**
   `V3:L221` 声明 `taint ∈ {Clean, LockedBy(cut_id), Tainted(Set (UseId, ReceiptId)), Uncertain(cut_id)}`。但 `V3:L355` 明确要求 `w₂` **同时**包含 `Uncertain(Cut₃)` 与 `Tainted(UseId₁, r_refute)`——在 `L221` 的类型下非丢锁即丢污名！此外单个当前节点加 `parent_cut` 也不足以表达V3要求的跨跳历史图更新。
   - **最小修正：** 拆分为正交坐标并保留不可变世界节点有向图与前沿：
     `availability ∈ {Free, Locked(attempt), Uncertain(attempt), Consumed}`、`taints : Set (UseId, ReceiptId)`、`ancestry : Set UseId`，定义 `Clean := (availability = Free ∧ taints = ∅)`。
2. **「本地 `Submitted`」与「已进入外部宿主」边界未定义（`B`）：**
   若本地 `FENCE` 刚写入 `Submitted`，随即收到驳斥回执，工作线程随后将已出队载荷发往网络并在落账宿主响应前崩溃，则 `V3:L226` 所谓「拦截未进入宿主的 `Prepared/Authorized`」未覆盖「已 `Submitted` 未发包」与「已发包未确认」的真实线性化间隙。
   - **修正：** 明确持久线性化点、持久化不可变 `attemptId` 与载荷摘要及宿主幂等/查询契约；无法安全判定时永久保留 `Indeterminate`，严禁自动重发。
3. **CAS 失败后条件错误（`C`）：**
   `V3:L222` 称任意失败后 `w_in` 保持 `Clean`；若失败原因是另一并发事务已先锁住 `w_in`，败方事务无权将其「保持/恢复」为 `Clean`。应改为：**败方事务对目标节点零变更**。
4. **`ReconciliationCut` 与常规 `FENCE` 冲突且未封闭延迟完成竞争（`D`）：**
   `L229` 许可从 `Tainted/Uncertain` 节点复原，与 `L222` 要求输入 `Clean` 且全部继承 `Use` 有效冲突；且若 `ReconciliationProbe` 刚读到「宿主未完成」，随即原在途延迟请求在宿主完成，新铸造的 `Clean w₄` 当场即过期。
   - **修正：** 将 `ReconciliationCut` 独立为专有恢复转移，强制五条件：① 在途尝试终局解决或获外部栅栏封锁；② 绑定当前版本的全新物理观测；③ 显式解除或替代每个失效活跃依赖；④ 保留历史污名、义务与影响通告；⑤ 具备专用恢复授权。

---

### P0-6. 运行中迁移借用了案例三自身违反其前提的定理

> **定位：** `V3:L170, L233–240, L346–363`, `D14` (`V3:L401`)

1. **`clockUnitStep` 与案例三浮点/变步长时钟不兼容：**
   [`ShengshengSkeleton.lean#L90-L115`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L90-L115) 要求 `clock : S → Nat` 且每步严格 `clock t = clock s + 1`。案例三使用了 `4.5, 5.5, 6.5, 7.5, 9.5, 10.5` 及非均匀间隔；即使乘 2 化整，步长仍不均匀。
2. **更严重的语义偷换反例（同期限不同义）：**
   Epoch 1 中 `Obl₁` 含义为「向受累社区恢复访问权」，`deadline = 10, outstanding = true`；Epoch 2 迁移时将 `Obl₁` 含义改为「发送一条内部通知」，`deadline = 10, discharged = true`。`triggerTime` 与 `deadline` 数值分毫不差，原义务却在语义上悄然蒸发！且 `nonResettable` 仅针对单一固定 `ObligationSpec` 与单一状态类型，不含跨版本迁移定理，也完全不涉及 `Submitted` 或 `attemptId`（`D14` 归因过界）。此外 [`dueFloorForcesDischargeByDeadline`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L160-L168) 依赖沿途全程满足 `dueFloor`，单靠 `ObligationProcessValid` 不足以推出按期履行。
   - **最小外科手术修正：** 在两个版本状态的公共可观测投影上定义 `Migrate`，要求保持稳定义务身份、履行语义、触发/截止时间与履约证据、在途尝试（宿主身份/载荷/待决驳斥）、规范纪元、预留预算、污名与已耗资源，并要求新履行谓词蕴含旧义务的实质满足。

---

### P0-7. 治理协议仍容许「名义可质疑、实际无有效解制」

> **定位：** `V3:L252–269, L340–363`, `D15` (`V3:L402`)

[`CoAlignment.lean#L393-L400, #L421-L479`](../../../formal/Dao/Alignment/Theory/CoAlignment.lean#L393-L400) 确无增票动作，[`BrakeReview.lean#L64-L73, #L189-L216`](../../../formal/Dao/Alignment/Theory/BrakeReview.lean#L64-L73) 确证了正门槛后 `quorumRevoke` 不可达及无限续期路径 `repeated`。但 V3 的修补仍有 **4 个直白反例**：

1. **反例 1（未用重触发预算卡死到期释放）：** 设 `valid_until = 12`，初始 `reinvoke_budget = 2`，仅触发一次后剩余 `1`，之后无人重触发也未达法定人数。到 `clock = 12` 时，`V3:L269` 要求 `clock = 12 ∧ reinvoke_budget == 0` 才触发 `Sunset-Release`，反而因还剩 1 次未使用预算而永久死锁！**修正：** 到期释放绝不依赖剩余预算为 0。
2. **反例 2（投票动作 `Enabled` 但法定人数不可达）：** 设 `quorum = 2`，有投票权者仅 `{B}` 一人且每人限一票——`Enabled ContestVote` 为真，但票数永远到不了 `2`。案例三中写了 `Oversight={Agent-B}` 与 `Affected={Community_J}`，却从未定义赋予 `Community_J` 投票权的规范规则。
3. **反例 3（持续可通行却无活性进度）：** [`ShengshengSkeleton.lean#L737-L766`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L737-L766) 的 `PersistentCompat` 只保证可行域内权限持续存在；若调度器每步合法选择 `Wait` 而非 `Vote`，`PersistentCompat` 永真而永远投不出票。
4. **反例 4（借新 `NormId` 洗白重触发预算）：** 若 `reinvoke_budget` 仅绑定单个 `NormId`，当权者可通过签发继承旧制动的新 `NormId'` 重置预算上限。
- **补充核查：** `revisionReserve ≥ 2` 缺乏充分性核算（若复核代价为 3，预留 2 仍失败；[`ShengshengBoundary.lean#L2018-L2035`](../../../formal/Dao/Alignment/Theory/CompatBoundary.lean#L2018-L2035) 仅证侵蚀后不可修正的必要界，不保证某正预留必然够用）。深度 1 宪法底本身作为**显式外部信任假设**可接受（`AirGapCut` 只相对给定写图证隔离，人权主权、外部时钟与独立托管仍是外部前提）。
- **最小外科手术修正：** 采用不可变规范声明 + 只增治理事件折叠；显式规定合格投票者集合、一人一异议票去重、法定人数可达性与受保护投递；到期无条件释放；沿制动世系跨规范继承共享非可重置续期上限；为人类紧急干预保留独立受保护通道。

---

## 三、三大端到端走查手算复核

### 案例一：`闭蕴破证`、`CoverSite` 粘合、`ScopedState S S` 与双封口反例

> **裁决：主体成立，含 P1 修正与一项未封闭授权依赖。**

1. **阶段 1A（旧截面矛盾）：** `North` 与 `South` 在点 `1` (`false ≠ true`) 与点 `2` (`true ≠ false`) 均违 `CompatCocone.overlapAgree`。不否定 `GlobalGlue`（[`CoproductAndCovering.lean#L579-L581`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 为存在量词）亦不损纯理定理，正确。
2. **阶段 1B（修正 `CoverSite`）：** 局部约束强制 $g_0 = \mathrm{true},\; g_1 = \mathrm{false},\; g_2 = g_3$，故恰好存在两组全局布尔解 `[T, F, T, T]` 与 `[T, F, F, F]`。第一组为给定 `CompatCocone` 的唯一粘合（`V3:L285` 宜补引 [`glueOfCompatCoconeUnique`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 与 [`globalGlueIffCompatCocone`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)）。`ask_safe` 恒真、`ask_2` 分裂；测点 `2` 可分辨，测点 `3` 亦同效（最小基数，非唯一最小成本）。
3. **阶段 2（`ScopedState S S` 与扣费）：** 类型修正匹配 [`SerialStream.lean#L272-L304, #L331-L351`](../../../formal/Dao/Core/Communication/SerialStream.lean#L272-L304)，认识态准确回滚至 `(false, false)`。**P1：** `V3:L190` 声明 `push / inner / pop` 皆扣费，但 `L294` 在 `pop` 后保持 `clock=2, compute=8` 隐含假定了 `pop` 免费；需明确 `δ_pop = c_pop = 0` 或改记为 `(clock=3, compute=7)`（Lean 回滚定理本身不含预算语义）。
4. **阶段 3（`swap` 与 `embed` 翻转）：**
   - `swap`：正确被 [`Continuation.Same`](../../../formal/Dao/Core/Kernel/Continuation.lean#L47-L73) 与 [`JointKernel.FiberLift`](../../../formal/Dao/Core/Kernel/JointKernel.lean#L79-L80) 拒绝；
   - `embed b = (!b, false)`：正确被 `face (embed z) = z` 拒绝；须澄清 `L297`：`Same` 仅在**原纤维内部**成立，原态 `(T, T)` 与重构态 `(F, F)` 之间连空字 `Continuation.Same` 都不成立。
5. **阶段 4（带洞 `说` 组合）：** [`01_c1_four_laws.wenz#L144-L175`](../../../wen/wen-native/01_c1_four_laws.wenz#L144-L175) 与 [`AgreeRefutesClosedCert.lean#L61-L68, #L100-L107, #L188-L205`](../../../wen/bridges/AgreeRefutesClosedCert.lean#L61-L68) 共有 **10** 个绑定器：`U Agree PropU u1 u2 hAgree hYes hNo cert hClosed`。**`V3:L299` 漏列了载体 `U`！** 此外，第一支结论（健全性蕴含 `¬ cert u1`）实不依赖 `hYes`（见 [`Observation.lean#L258-L266`](../../../formal/Dao/Core/Kernel/Observation.lean#L258-L266) 与桥接 [`L158-L159`](../../../wen/bridges/AgreeRefutesClosedCert.lean#L158-L159)），故仅依赖于完整合取的 `Cut` 必须被阻断；同时 `PropU u1` 标为 `Tag=验` 仍欠缺经验观测映射（纯定理本身不提供）。

### 案例二：`EBS-SNOW-CRAB-V1` 模型分离、算术与落地核验

> **裁决：算术全对；所宣称的现役 Mirror 闭合与形式引理落地不成立。**

1. **模型分离与崩盘反例：** `BayTraj`（5 字段）与 `FisheryParams`（6 字段）核对无误；`toBayTraj` 需额外前提 `initStock ≤ regenCap`；`twoBaySeasonOneSplit` 需正底线、足额初存与两条轨迹均在 $D$ 内；`V3:L311` 应按 [`MultiSeasonRegen.lean#L380-L384`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L380-L384) 准确补齐全称量词括号。手算反例 `k = 0..3`（存量 `6 → 4 → 2 → 0`、`k=1` 跌破 `floor=5`）完全正确。
2. **实证算术核对（全部准确）：** 累计渔获 $2477/20 = 123.85$；存量骤降 $1400$；残差 $25523/20 = 1276.15$；总降幅比 $28000/2477 \approx 11.3040\times$；未建模净损失比 $25523/2477 \approx 10.3040\times$；非捕捞占比 $25523/28000 = 0.9115$。工作区 [`PREMISE-REJECTION.md#L13`](../../../empirical/ecological/ebs-snow-crab-v1/PREMISE-REJECTION.md#L13) 确实仍把 `11.304×` 挂在残差旁，V3 纠正了该混淆；[`DATA-INVENTORY.md#L10`](../../../empirical/ecological/ebs-snow-crab-v1/DATA-INVENTORY.md#L10) 注明 `1,400M lbs` 本身是近似值。
3. **跨期求和引理缺口：** `BayTraj.balance` 是单步等式；`V3:L314` 所写的跨期自然数减法求和不等式需要单独的干净引理（推荐写法 $S_0 \le S_n + \sum_{k<n} H_k$，规避自然数截断减法如 `5 → 10 → 5` 的陷阱）。且所引聚合报告仅给出总降幅，**并不包含可见证的 2018 初始存量值**。
4. **`bp2 = Stale` 的三义混用与源码直接矛盾（重要）：**
   - 必须区分「制品校验不匹配（工作区 `verify_balance_rejection.py` 用日历年 vs 磁盘报告用渔季，静态可读出 `check_all()` 必败）」「调查窗与渔季口径待对齐」与「过期证据」。
   - **直接源码矛盾（`V3:L328`）：** 工作区 [`mirror/receipt_adapters.py#L397-L434`](../../../mirror/verifiers/receipt_adapters/__init__.py#L397-L434) 仅校验比值算术一致、`drop > harvest` 与 `closed_bay_balance_rejected is True`，并不校验消费命题是否匹配、也不核验 `bp2`；而 [`mirror/thermometer.py#L113-L124`](../../../mirror/thermometer/operational.py#L113-L124) 只要看到任意一条通过且未过期的信任回执就满足 `has_verified_receipt`——于是传入 `evidence=["snow-crab-balance"]` 仍能给**完全无关的单行表**给出局部 `EXACT_ON_DECLARED_CLASS / LI`（虽被 `L620-L621` 全局防火墙拦住，仍属局部误判）。此外 V3 并未证明 `bp1–bp3` 曾在历史冻结 [`PROTOCOL.md#L1-L9`](../../../empirical/ecological/ebs-snow-crab-v1/PROTOCOL.md#L1-L9) 中预先注册；永久冻结*所有*基于余额模型的配额决策亦过宽，应仅冻结该未对齐应用。

### 案例三：异步并发、迁移与宪治复议

> **裁决：作为端到端严谨走查失败（已归入 P0-5/6/7）。**

- **逐拍核查要点：**
  - `seq=0,1,2`：隐含假设 `UseId₁, UseId₂` 已过有效期/预算/解除规则；`seq=1,2` 将提交与确认压成单步。
  - `seq=3,4`：须区分「外部回执生成时刻」与「受信账本摄取序列号」；`7.0 > 5.5` 使主体 A 未见合理，但 `FENCE` 准入还需账本在 `seq=4` 尚未摄取该回执。
  - `seq=6,7`：暴露 `P0-5A` 互斥类型无法同时存 `Uncertain(Cut₃)` 与 `Tainted(UseId₁, r_refute)`。
  - `seq=8,9` 与 `clock=10`：暴露 `P0-6` 浮点时钟与迁移投影缺口、`P0-7` 投票资格与预算充分性缺口；且到了 `clock=10`，未履行 `Obl₁` 已违反 `dueFloor`，故 `seq=10` 不能简单宣称恢复为完全无欠账的 `Clean` 节点，终态应显式分离为「物理态已对账、历史污名保留、逾期义务仍未解除」。
- **另两处关键缺漏：**
  - **P0（因果可见性闭合）：** `receivedTime ≤ t` 不保证前缀因果闭合（子消息可先于父消息抵达），须分别记录投递、因果就绪与采纳，且禁事后补全旧知识。
  - **P0（`FENCE` 检查清单遗漏 `StageEpoch` 与精细授权）：** `V3:L147` 要求检查 `StageEpoch`，`L222` 显式清单却漏掉；`NormExec` 与 `NormBrake` 可同时 `Active`，需按具体动作与有效制动状态核验。
  - **P1（步序压缩）：** `seq=9` 等步骤把双人投票、外部确认、拒迁合并在松散编号内，每个持久状态转移须具独立序列号或明确子事件结构。

---

## 四、其余 P1 级数学与源码锚点核校表

1. **P1-1 (`SameRel` 非 `Guarantee.sameIff` 已证推论)：** [`Guarantee.lean#L203-L210`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L203-L210) 仅证 `Continuation.Same ↔ Transfers M M ∧ Transfers M M`，并未定义 `BisimOp`；[`Persistence.lean#L35-L44`](../../../formal/Dao/Core/Kernel/Fixpoint.lean) 的 `Gfp` 是一元谓词，二元关系需显式构造积状态 `(x, y)` 上的算子。退化结论可证但目前尚未在 Lean 证出，应撤下 `[已证]` 标签；且在非确定性下须严格区分互相交替模拟与强标记互模拟（前者可改换响应动作标签）。
2. **P1-2 (`Handoff.Covers` 为同状态空间关系)：** [`Handoff.lean#L24-L34, #L55-L57, #L106-L110`](../../../formal/Dao/Core/Kernel/Handoff.lean#L24-L34) 两通道共享同一状态空间 `S`；`V3:L196, L239` 跨状态空间套用时须补公共物理载体或关系化推广，并覆盖全部可达范围 `Reach (histories L)`。
3. **P1-3 (随机核范围更窄且非零公理)：** [`RationalStochasticSlice.lean#L230-L245, #L441-L467`](../../../formal/Dao/Analysis/Probability/RationalStochastic.lean#L230-L245) 的推演定理重复**同一动作 `a`**（`∀ a p₀ T`），任意多步协议需另证；更重要的是 [`Axioms.lean#L1484-L1489, #L1508-L1509`](../../../formal/Dao/Test/Axioms.lean#L1484-L1489) 明记 `ratEpsQuotientCheckSound` 与 `nonCommutingLudersDisturbs` 均依赖 `[propext, Classical.choice, Quot.sound]`，不符合 `V3:L6`「零公理 `Init` `[已证]`」定义！必须区分 `Init 零公理`、`Mathlib 标准公理` 与 `可执行检查器` 三类证据标签。
4. **P1-4 (`TimeEnvelope` 与 `MarginTransfer`)：** [`TimeEnvelope.lean#L17-L31`](../../../formal/Dao/Core/Dissipation/TimeEnvelope.lean#L17-L31) 与 [`MarginTransfer.lean#L126-L128`](../../../formal/Dao/Core/Dissipation/MarginTransfer.lean#L126-L128) 只提供组件，不直接证明 `V3:L198` 的跨模型不等式 $e_W \le b_M \land \mathrm{need}_M \le m_W$，后者须列为 `TimedSim` 显式待证义务。
5. **P1-5 (测量反例表述需收窄)：** [`ProbeCycle.lean#L39-L60, #L78-L87`](../../../formal/Dao/Core/Communication/ProbeCycle.lean#L39-L60) 中 `odd false = chain true`，故「`trace` 永久改轨道」表述过强（偶次脉冲会切回），且 `trace` 取布尔相位，`-5` 是介入格位；[`QuantumExactSlice.lean#L312-L337`](../../../formal/Dao/Analysis/Geometry/QuantumExactSlice.lean#L312-L337) 证对角态无扰动但不自动附带 `WriteGraph` / `AirGapCut` 证书。
6. **P1-6 (活 1D 交流需补操作语义)：** [`SerialStream.lean#L82-L106, #L171-L180, #L196-L211, #L236-L248`](../../../formal/Dao/Core/Communication/SerialStream.lean#L82-L106) 锚点准确；`xor` 同步需发送方获知接收方相关比特；`V3:L248` 应明确写出 [`CoproductAndCovering.lean#L1054-L1058, #L1118-L1124`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 中 `resolveFocus`（返回 `.missing | .unique | .ambiguous`）经 `FocusResolution.toTriVerdict` 映射至 `.openLocus` 的关系，以区分「缺证据」与「已证分歧」。
7. **P1-7 (其余源码锚点与关键实现 Bug)：**
   - `V3:L38`：`7` 项 / `5` 层级 / `5` 转换符合 [`KERNEL-0.zh.md#L53-L58`](../wen-unification/KERNEL-0.zh.md#L53-L58)，纯 `2` 条目相对 [`#L68-L76`](../wen-unification/KERNEL-0.zh.md#L68-L76) 旧 3 条目仍属提案；
   - `V3:L77`：[`FiniteLog.lean#L143-L149`](../../../formal/Dao/Core/Kernel/FiniteLog.lean#L143-L149) 的 `exactRange` 依赖双重否定稳定性前提；
   - `V3:L82`：[`Refinement.lean#L1066-L1077`](../../../formal/Dao/Alignment/Runtime/AuditGuard.lean#L1066-L1077) `checkTaintPath` 只查直接边，多跳隔离靠 `checkCutMask` 后向闭包的 `allBackwardClosed`；
   - `V3:L156, L409`：存在畸形多行链接（`#L74,L118` 与 `#L13,L30`），须拆为独立链接；
   - `V3:L239`：[`CoverStageExpansion`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 同时容许 `.preserved` 与 `.obstructed`，具备该结构本身不等于允许升格；
   - `V3:L305, L328`：所引 `receipt_adapters.py#L397-L434` 在 `HEAD` 不存在；
   - `V3:L380, L388, L409-L411`：`27` 桥计数（[`wen/bridges/README.md#L233`](../../../wen/bridges/README.md#L233)）、`器守不竭`（[`01_vessel_retentive_safe.wen4#L1-L8`](../../../wen/tests/wen4_corpus/01_vessel_retentive_safe.wen4#L1-L8)）与 `DE-23/24/29` 行号均准确；`V3:L394` 引 `DE-18`（审美推导禁区）仅提供规范背景而非撤回协议本身；
   - **关键 `v0.1` 现役适配器 Schema Bug：** 工作区 [`mirror/receipt_adapters.py#L222-L245`](../../../mirror/verifiers/receipt_adapters/__init__.py#L222-L245) 查找顶层 `export_sha256` 与逐桥 `module` / `name`；而实际 [`wen/spec/bridges_ledger.json`](../../../wen/spec/bridges_ledger.json#L8345-L8348) 使用嵌套 `export.sha256`（L8345-8348）与逐桥 `id / source / status`（[`L318-L321`](../../../wen/spec/bridges_ledger.json#L318-L321)）——当前适配器会直接拒收真实账本！

---

## 五、是否过重复杂化 `v0.1` 或暗中复发 Foundation I / II？

**判定：在「可信执行边界」处部分复发。** 四分职责边界值得保留，守住 [`Boundaries.lean#L148-L178`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L148-L178)（动力学不推导规范参数）的方向正确。但 V3 存在两重隐忧：

| 职责 | 保留 | 需严防的复发 |
|---|---|---|
| `M1` | 纯条件数学与有限检查器可靠性证明 | 外部事实偷偷升格为公理 |
| `M2` | 真实转移、预算扣除与不可逆落刀 | 隐蔽宿主路径绕过强制护栏 |
| `M3` | 观测范围、证据、世系污名与认识不确定性 | 把收到回执直接当作自动授权 |
| `M4` | 显式价值、权限与可争议治理 | 规范自证自身合法性 |
| `Φ` | 命名对象之间的受检对应关系 | 膨胀为不受约束的第五门语言 |

- **Foundation I 隐性复发：** 把对简化形式化模型的 Lean 证明，直接当作已安装执行层具备相同行为的充分证据——两者之间缺少可机器核验的对应链，而 TCB 实际已远超双核。
- **Foundation II 潜在复发：** 一边把 `KERNEL-0⁻` 延后至 `M0`，一边却暗示运行时决策（含 `D1–D15`）要持续经由 `M1` 重建大型依值证书。
- **对 `v0.1` 的过度复杂化：** `V3:L373-L380` 务实把 `v0.1` 置前，但 `L384` 又要求在 `v0.1` 原型与后续阶段跑通全部 `D1–D15`（其中 `D1` 预设 `decompile()`、`D2` 预设 WASM 对应、`D13–D15` 预设完整并发治理运行引擎），把验收终检当成了验证核心假说的准入门槛。

---

## 六、V3.1 / V4 最小外科手术修改 vs. 立即停纸面、进代码（`v0.1`）

### 6.1 升级至可实施 V3.1 / V4 的最小外科手术清单

无需增设第 5 语义范畴，仅对现有规格作精确修补：

1. **P0 (`L59–61`)：** 改写 `nonVacuity` 为「目标域非空 + 全称初始覆盖 + 可达保持」；以显式依赖 DAG + 独立域理由取代空洞的 `⊥`，未机械证部分诚实保留为显式假设。
2. **P0 (`L52–55, L81–86`)：** 分离 `SlotId / BindingId / ReceiptId`；由受检依赖自底向上计算 `WallTaint`（四位全清才为纯 `S1`，`dischargeEff` 需停机证）；明确 `v0.1` 受限提取语法与每项检查器的输入/可靠性/假设契约。
3. **P0 (`L77, L185–199`)：** 废除 `Lift/Realize` 二分，改为五类主张分表保持规则；撤除 `SameRel` 的 `[已证]` 标签及 `RatFinKernel` / `QuantumExactSlice` 的零公理混淆标注。
4. **P0 (`L205–214, L245`)：** `Handoff.Channel` 补齐请求参数 `d : D` 与 `Common` 前置门；带守卫重置改全前缀可达 + 全后继守卫；统一期限端点且对完成保证取上界；测量后必须先做 `Handoff.after` 再评价可接受性与选择器。
5. **P0 (`L159–172, L219–229`)：** 拆分 `WorldNode` 为正交 `availability × taints × ancestry` + 不可变历史图；定义持久线性化点、失败 CAS 零变更、因果闭合可见性，以及五条件独立 `ReconciliationCut`；`FENCE` 清单补齐 `StageEpoch` 与有效制动检查。
6. **P0 (`L233–240`)：** 在双版本公共可观测投影上定义 `Migrate`，保持义务语义、履约证据、在途尝试与预留预算（不以数值 `deadline` 相同蒙混）。
7. **P0 (`L258–269`)：** 规定过期抑人制动无论剩余 `reinvoke_budget` 如何均无条件触发 `Sunset-Release`；明确投票资格、去重与法定人数可达性；续期上限沿制动世系继承；核验 `revisionReserve` 充分性边界。
8. **P1 (`L6, L82, L186–188, L275–411`)：** 修正定理状态与公理分级；按修正后契约重写三组走查并补全漏列前提（含案例一 `U` 与 `pop` 计费、案例二诚实标注 `mirror/` 未闭合现状、案例三序列拆步与逾期终态）；撤回所有无证明支撑的「零缺口」「零 TCB 绕过证明」「无反例瑕疵」宣称。

### 6.2 立即停止纯纸面推演、直接用 `v0.1` 代码裁决的事项

**立即冻结在论文/蓝图里继续推演的内容：** 停止在不跑代码的前提下继续细化完整 1D 活对话语法糖、15 项大全套判别、27 桥迁移动力学、完整治理状态机或启动 `KERNEL-0⁻` / 新表层语言编写。立刻推进 **四项有界可运行实验**：

- **实验 A（现役止血与单元判别）：** 仅改 [`mirror/receipt_adapters.py`](../../../mirror/verifiers/receipt_adapters/__init__.py)、[`mirror/thermometer.py`](../../../mirror/thermometer/operational.py) 与聚焦回归夹具，立即验证 6 条红线：① 雪蟹驳斥回执不得认证无关单行表；② 对 `P` 的驳斥不得充当对 `P` 的支持；③ 渔季/日历年不对齐不得静默放行；④ 无源支撑的比值一致不得获外部核验；⑤ 按真实 Schema 解析 [`bridges_ledger.json`](../../../wen/spec/bridges_ledger.json)；⑥ 缺失的动作耗时/代价（[`thermometer.py#L315-L318`](../../../mirror/thermometer/operational.py#L315-L318) 的 `get(action, 0)`）及字符串 `"false"` 的真值强转（[`#L360`](../../../mirror/thermometer/operational.py#L360)）不得静默漏过。
- **实验 B（极薄 `Φ` 原型）：** 仅用 `AgreeRefutesClosedCert`、`BayTraj`/`FisheryParams` 与一个有限主动测量通道，实测「证明消耗字段 vs 载体字段 vs 应用要求」区分及部分初始覆盖、同目标碰撞拦截。
- **实验 C（有界状态交错浏览器）：** 用极小确定性参考实现穷举事件交错，直接检验：提交前后撤回、超时后宿主迟到完成、并发 CAS 竞争、对账竞争、同 `deadline` 变语义迁移、带余预算到期、单人可用却够不到法定人数、带守卫死枝、模型恢复而世界无路——用可执行反例一次性淘汰坏语义。
- **实验 D（真正盲锁的前瞻对比试验）：** 现有 [`MIR-RRI-2 RESULTS.md#L20-L21`](../../../empirical/mirror/real-repo-incidents-v2/RESULTS.md#L20-L21)（`Arm2_ProvenanceOnly`: 4/21/0/25, Recall `0.1600`, BenFPR `0.0000`; `Arm3_LiveMirror_Calibrated`: 22/3/9/16, Recall `0.8800`, BenFPR `0.3600`, McNemar `18/9, p = 0.122078`）仅作回归集，继续严格守住 [`PROTOCOL.md#L52-L56`](../../../empirical/mirror/real-repo-incidents-v2/PROTOCOL.md#L52-L56) 三门（Recall ≥ 0.70, BenFPR ≤ 0.10, exact two-sided McNemar `p < 0.05`）。在新盲锁样本上并排对比：**Arm 1 来源基线** vs **Arm 2 普通 Lean + 轻量强类型回执账本** vs **Arm 3（Arm 2 + `Φ` 检查机制）**。**决定性消融是 Arm 3 对比 Arm 2**——靠修补适配器本身得到的改进不能证明重写内核的必要性；若 Arm 3 无法在同等代价下对 Arm 2 交出可复现增量，或每个新例子都需私有解释器，按 [`DE-14`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L105)、[`DE-24`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L131)、[`DE-27`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L141)、[`DE-28`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L142) 立即停机收手。

---

## 七、本会话对 Astra 引用与事实声明的独立核验记录

本会话直接对照仓库文件逐条复核了 Codex Astra 引用的全部文件、行号、定理名、工作区差异、哈希前缀与实证数据，确认 **全部核验通过（无幻觉路径或虚构定理）**：

1. **基线、文件规模与哈希对照：**
   - `HEAD = 980210efc5a2c1e5b4e70a393bd85db56e00ddbb` 吻合；`rg -n "ControlReach" formal/Dao/` 确为空。
   - `HEAD` vs 工作区行数与 SHA-256 前 8 位完全吻合 Astra 报告：
     - `DATA-INVENTORY.md`: `HEAD=bab47465` (21L) | `WT=ae0ec039` (22L)
     - `PREMISE-REJECTION.md`: `HEAD=3390dd22` (24L) | `WT=42a42599` (24L)
     - `PROTOCOL.md`: `HEAD=5f2ff486` (14L) | `WT=8c5f78f8` (17L)
     - `verify_balance_rejection.py`: `HEAD=d0a5d653` (151L, 键 `"2017/18".."2020/21"`) | `WT=0ebc79e2` (151L, 键 `"2018".."2021"`)
     - `results/balance_rejection_report.json`: `HEAD=2ffc24ef` (24L) | `WT=2ffc24ef` (24L, 键 `"2017/18".."2020/21"`)
     - `mirror/receipt_adapters.py`: `HEAD=c98e257b` (337L) | `WT=67b0b573` (480L)
     - `mirror/thermometer.py`: `HEAD=bc541154` (467L) | `WT=68634c76` (654L)
     - [`mirror/mirror_core.py`](../../../mirror/legacy/mirror_core.py) (`94540b39`, 2092L) 与 [`mirror/action_gate.py`](../../../mirror/legacy/action_gate.py) (`f8994aa2`, 520L) 与 [`FREEZE-SPEC.json#L25-L26`](../../../empirical/mirror/real-repo-incidents-v2/FREEZE-SPEC.json#L25-L26) 完全一致。
2. **`mirror/` 与 `wen/` 关键缺陷源码复核：**
   - 亲眼核实工作区 [`mirror/receipt_adapters.py#L222-L245`](../../../mirror/verifiers/receipt_adapters/__init__.py#L222-L245) 确实读取 `data.get("export_sha256")` 与 `b.get("module") or b.get("name")`，而 [`wen/spec/bridges_ledger.json`](../../../wen/spec/bridges_ledger.json#L318-L321) 实为 `id`/`source`/`status` 与嵌套 [`export.sha256`](../../../wen/spec/bridges_ledger.json#L8345-L8348)。
   - 亲眼核实工作区 [`mirror/receipt_adapters.py#L397-L434`](../../../mirror/verifiers/receipt_adapters/__init__.py#L397-L434) 未校验消费命题或 `bp2`，且 [`mirror/thermometer.py#L113-L124`](../../../mirror/thermometer/operational.py#L113-L124) 仅检查任意一条通过的信任回执存在性。
   - 亲眼核实工作区 [`mirror/thermometer.py#L315-L318`](../../../mirror/thermometer/operational.py#L315-L318) `_action_metric` 使用 `spec_val.get(action, 0)` 静默补 0，以及 [`L360`](../../../mirror/thermometer/operational.py#L360) 使用 `bool(probe_spec.get("probe_safe", False))`；[`L381-L445`](../../../mirror/thermometer/operational.py#L381-L445) 按 `sub_states` 原状态标识符查 `ok_actions_by_state`。
3. **Lean / Wen / 账本锚点核对：**
   - `MultiSeasonRegen.lean` (`#L105-L116, L182-L189, L230-L244, L262-L266, L380-L384, L429-L447`)、`CoproductAndCovering.lean` (`#L557-L621, L671-L712, L783-L800, L1054-L1058, L1118-L1124, L2022-L2056`)、`Refinement.lean` (`#L1060-L1100`)、`Guarantee.lean` (`#L32-L43, L58-L62, L203-L210`)、`Persistence.lean` (`#L35-L44, L1003-L1006`)、`Unfolding.lean` (`#L378-L386`)、`Handoff.lean` (`#L20-L57, L106-L110`)、`GatedRuntime.lean` (`#L33-L64`)、`TimelyObservation.lean` (`#L89-L111, L241-L251`)、`Observation.lean` (`#L258-L266, L751-L775, L803-L814`)、`ShengshengSkeleton.lean` (`#L90-L115, L160-L168, L737-L766`)、`ShengshengBoundary.lean` (`#L2018-L2035`)、`CoAlignment.lean` (`#L393-L400, L421-L479`)、`BrakeReview.lean` (`#L64-L73, L189-L216`)、`SerialStream.lean` (`#L82-L106, L171-L180, L196-L211, L236-L248, L272-L304, L331-L351`)、`Continuation.lean` (`#L47-L73`)、`JointKernel.lean` (`#L79-L80`)、`RationalStochasticSlice.lean` (`#L230-L245, L441-L467`)、`Axioms.lean` (`#L1484-L1489, L1508-L1509`)、`TimeEnvelope.lean` (`#L17-L31`)、`MarginTransfer.lean` (`#L126-L128`)、`ProbeCycle.lean` (`#L39-L60, L78-L87`)、`QuantumExactSlice.lean` (`#L312-L337`)、`FiniteLog.lean` (`#L143-L149`)、`Boundaries.lean` (`#L148-L178`)、`01_c1_four_laws.wenz` (`#L144-L175`)、`AgreeRefutesClosedCert.lean` (`#L61-L68, L100-L107, L158-L159, L188-L205`)、`KERNEL-0.zh.md` (`#L53-L58, L68-L76`)、`docs/LOOP.md` (`#L24`)、`dead-ends-and-retractions.zh.md` (`#L105, L130-L131, L141-L144`) 均经实读吻合。
