# 原生《文》蓝图 V3 独立红队审计报告（Red-Team Audit）

> **日期：** 2026-12-17  
> **审计对象：** [`19-blueprint-v3.zh.md`](19-blueprint-v3.zh.md)（下称 **V3**）  
> **审计基线：** `HEAD = 980210efc5a2c1e5b4e70a393bd85db56e00ddbb`  
> **隔离声明：** 本报告严格遵守 Cycle-B 单向隔离纪律，未读取 `21-v3-review-astra.zh.md`，所有反例、类型核对与行号均直接核对 V3 原文、[`formal/Dao/`](../../../formal/Dao/)、[`wen/`](../../../wen/wen-native/01_c1_four_laws.wenz)、[`mirror/`](../../../mirror/verifiers/receipt_adapters/__init__.py) 与 [`empirical/`](../../../empirical/ecological/ebs-snow-crab-v1/verify_balance_rejection.py) 源码。遵守 [`AGENTS.md`](../../../AGENTS.md) 与 [`DE-01`–`DE-33`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)。

---

## 一、核心判决（Verdict）

**V3 方向正确且比 v2 收敛了最致命的根部断裂，但按 V3 现行规范文本仍未达到零反例闭环（CONDITIONAL HOLD — 存在 6 项 P0 级规格/走查硬伤，必须先经 V4 手术级修补方可冻版进 `v0.1`）。**

- **V3 真正做对并已收敛的部分：**
  1. 诚实撤回 Foundation III「终局绝对不可约」先验宣称，将其降格为待 `v0.1` 对照实验裁决的工作假说（[`19 §1 #0`](19-blueprint-v3.zh.md#L18)）；
  2. 守住 `M1 (KERNEL-0⁻)` 纯 `2` 条目（`Def | IndDesc`，`posit_cone = ∅`），将 `OpenSlot (BindingId)` 与 `WallTaint` 明确置入核外 `Φ`，同时通过 `Φ = (Φ_ref, Φ_check, Φ_ground)` 拆开形式精化与实证回放；
  3. 废弃「被动只读 `obs`」幻想，把主动测量统一进 [`Handoff.Channel`](../../../formal/Dao/Core/Kernel/Handoff.lean#L24-L26) `(move, report)`；
  4. 用 `Guarantee.Simulation`、`ObligationProcessValid` 与有界 `NormRecord` 取代确定性 `foldl` 与死锁 `BrakeReview`。
- **但红队手算直接击穿了 V3 的 3 条走查与 3 处规范接缝：**
  1. **案例三中存在 4 处实质硬伤**（`WorldNode.taint` 枚举覆盖丢失锁与污名、`Obl₁` 逾期后未履行却照常宣称清洁恢复、`NormBrake` 由同一监督者刚拉闸又立即投票在 `w₃` 解污前放行、`seq=3` 与 `seq=6` 账本序号双标 + 违背 `clockUnitStep` 的小数时钟）；
  2. **案例一的 `lossyFaceSeal` 规则与 `SameRel` 存在类型错配与跨层逃逸漏洞**（`SameRel` 把 `P_timed` 状态类型与 `S` 混写、`Handoff.Covers` 被错引用于跨状态空间退栈、且仅测内层 `SameRel` 放过外层 `step_outer` 翻转）；
  3. **案例二存在对现役代码的事实误述与 `BayTraj` 字段/单位鸿沟**（误称 [`receipt_adapters.py#L406-L434`](../../../mirror/verifiers/receipt_adapters/__init__.py#L406-L434) 校验 `standing == "FEILI"` 与命题匹配；[`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean) 并无跨季求和定理）；
  4. **新增「过家家 / 未定义占位符」风险：** `Φ.preconditions` 中的 `nonCircularDom`（`⊥`）无定义且不可判定、`nonVacuity` 把现实存在性混入前置门、`Budget` 塞入无定义的 `attentionRemaining`、`D1–D15` 偏重内部合成判别而未正面说明如何击败 [`docs/LOOP.md#L30`](../../LOOP.md#L30) 记录的 `MIR-RRI-2` `9/9` 良性误报墙。

---

## 二、三条端到端走查的逐行红队拷问与手算反例

### 2.1 案例一（[`19 §4 案例一`](19-blueprint-v3.zh.md#L275-L299)）：算术过关，但 `lossyFaceSeal`、`SameRel` 与组合守卫被反例击穿

**已核对通过的部分：**
- 阶段 1A/1B 的 `CoverSite` 手算精确无误：`North(1)=false ≠ South(1)=true`, `North(2)=true ≠ South(2)=false` 违反 [`CompatCocone.overlapAgree`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)；修正版 `covers`/`chartOf` 处处满足 `chartCovers` 与 `localRespects`，`g = [true, false, true, true]` 与 `g' = [true, false, false, false]` 均合法，`ask_safe` 同真（`定`），`ask_2` 分裂（`缺`）。
- 阶段 2 的 [`ScopedState S S`](../../../formal/Dao/Core/Communication/SerialStream.lean#L272-L274) 与 [`pushPopRollbackExact`](../../../formal/Dao/Core/Communication/SerialStream.lean#L347-L351) 类型正确，退栈恢复 `Epi` 而 `clock: 0→2`、`computeRemaining: 10→8` 不回滚。
- 阶段 3 的拦截 A（`swap`）与拦截 B（`embed b = (!b, false)`）本身手算无误。

**被击穿的 4 个反例与漏洞：**

1. **[P0] 漏洞 1A · `lossyFaceSeal` 规则仍存在「内层过 `SameRel`、外层退栈翻真假」反例：**
   [`19 §3.2(4)`](19-blueprint-v3.zh.md#L194-L196) 仅要求 `∀ z ∈ range(face), face (embed z) = z` 且同空间满足 `∀ s, SameRel s (embed (face s))`。构造如下合法 `ScopedCharts` 反例：
   - 设 `S = Bool × Bool`，`face (x, y) = x`，`embed b = (b, false)`（满足 `face(embed b) = b`）；
   - **内层作用域（`inner`）** 使用无扰动步进 `step_in (x, y) a = (x, y)` 与内层问句 `ask_in (x, y) := (x = true)`；
   - **外层作用域（`outer`）** 使用 `step_out (x, y) swap = (y, x)` 与外层安全问句 `ask_out (x, y) := (x = true)`；
   - 初态从外层进栈至内态 `s = (true, true)`。按 V3 规则检查内层：`face(embed z) = z` 为真，且 `SameRel_in (true, true) (true, false)` 为真（因 `step_in = id` 且 `ask_in` 只读 `x`）！但执行 `pop (lossyFaceSeal face embed)` 退回外层后，外层状态变为 `embed(true) = (true, false)`；下一步外层执行 `swap` 变为 `(false, true)`，**`ask_out` 从真翻假**。
   - 此外，[`SerialStream.lean#L302-L304`](../../../formal/Dao/Core/Communication/SerialStream.lean#L302-L304) 中 `lossyFaceSeal` 的定义 `fun _ inner => embed (face inner)` **直接丢弃了保存的外层帧 `f : F`**。若外层上下文依赖被保存在 `f` 的信息，V3 规则同样放行丢失。
   - **必改要求：** `lossyFaceSeal` 的 `SameRel`（或 `Guarantee.Transfers`）**必须针对返回后的外层Continuation（`step_outer`, `ask_outer`）及与外层帧 `f` 组合后的状态校验**，而不能只在内层子空间校验。

2. **[P0] 漏洞 1B · 跨状态空间退栈错引 `Handoff.Covers`（与 Lean 源码类型不符）：**
   [`19 §3.2(4)`](19-blueprint-v3.zh.md#L196) 称：「跨状态空间退栈则满足 `Handoff.Covers`（[`Handoff.lean#L55-L57`](../../../formal/Dao/Core/Kernel/Handoff.lean#L55-L57)）」。核查 [`Handoff.lean#L17-L28, L55-L57`](../../../formal/Dao/Core/Kernel/Handoff.lean#L17-L28)：`L : Channel S D A O` 与 `R : Channel S D B M` **共享同一个物理状态类型 `S`**（仅动作与报告类型 `A, O` vs `B, M` 不同），`Covers` 根本不支持 `S_inner → S_outer`（`S_inner ≠ S_outer`）！跨状态空间退栈必须使用 [`Guarantee.Simulation / Transfers`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L59-L62) 显式携带关系 `K : S_inner → S_outer → Prop`（且证 `∀ s, K s (embed (face s))`）。

3. **[P0] 漏洞 1C · `SameRel` 未在 V3 内定义且状态类型错配、`BisimOp` vs `Guarantee.Simulation` 关系分裂：**
   [`19 §3.2(1)`](19-blueprint-v3.zh.md#L186) 写 $\mathrm{SameRel}\ P\ \mathrm{ask}\ x\ y := \mathrm{Gfp}\ (\mathrm{BisimOp}\ P_{\text{timed}}\ \mathrm{ask})\ x\ y$。`P_timed` 状态是 `(Clock × Budget × S)`，而 `x, y : S`，直接错型；同时 `BisimOp` 从未在 V3 给出定义，且对非确定过程 `Process S Act`，强互模拟（同动作 `a`）严格强于 [`Guarantee.Simulation`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L59-L60)（允许响应者选不同本地动作 `b` 覆盖请求 `d`），[`Guarantee.sameIff`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L208-L210) 仅对确定性系统成立。V4 必须二选一或明确界定二者分工。

4. **[P1] 漏洞 1D · 阶段 2 未实际核算组合预算守卫，阶段 4 混淆定理真值与 `UseState`：**
   阶段 2（[`19 #L291`](19-blueprint-v3.zh.md#L291)）仅设 `deadline = 8`，却未给出 `δ_verify + δ_review + δ_exec` 并检查 [`19 §3.2(3)`](19-blueprint-v3.zh.md#L191) 自设的联合守卫；阶段 4（[`19 #L299`](19-blueprint-v3.zh.md#L299)）写「送 `M1` 双核，核验通过为带洞余律 `未`」，实际上 [`agree_refutes_closed_cert`](../../../wen/wen-native/01_c1_four_laws.wenz#L144-L175) 在 `M1` 中本身是已闭合全称量词的 `定` 定理，成为 `未`（`Incomplete`）的是缺 `hYes` 的 **`UseDecl / UseState`**。

---

### 2.2 案例二（[`19 §4 案例二`](19-blueprint-v3.zh.md#L303-L330)）：算术与 `FisheryParams` 反例精确，但存在对现役代码的事实误述与定理缺口

**已核对通过的部分：**
- `initStock=6, regenCap=10, broodMin=5, harvest=2, regenGain=2, floor=5` 的 `FisheryParams` 反例完全满足 [`multiSeasonSustainabilityIff`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L380-L384) 全部正性与初值前提，手算 `stockAt p = 6 → 4 → 2 → 0 → 0` 与 `K = 4` 精确吻合。
- [`verify_balance_rejection.py`](../../../empirical/ecological/ebs-snow-crab-v1/verify_balance_rejection.py#L32-L86) 与 [`balance_rejection_report.json`](../../../empirical/ecological/ebs-snow-crab-v1/results/balance_rejection_report.json#L1-L24) 算术经手算逐项核验无误：`18.84 + 27.26 + 33.61 + 44.14 = 123.85 = 2477/20`，`1400 - 123.85 = 1276.15 = 25523/20`，`1400 / 123.85 = 28000/2477 ≈ 11.3040×`，`1276.15 / 123.85 = 25523/2477 ≈ 10.3040×`。

**查出的 3 个真实断裂：**

1. **[P0] 事实错误 2A · 误称现役 `receipt_adapters.py#L406-L434` 已校验 `standing == "FEILI"` 与命题匹配：**
   [`19 §4 案例二(3)`](19-blueprint-v3.zh.md#L328) 断言：「同时 `receipt_adapters.py#L406-L434` 校验 `standing == "FEILI"` 与命题匹配，彻底封死无关单行表冒领 `GROUNDED`（`P0-4`）」。
   直接核查 [`mirror/receipt_adapters.py#L397-L435`](../../../mirror/verifiers/receipt_adapters/__init__.py#L397-L435) 与 [`mirror/thermometer.py#L113-L140`](../../../mirror/thermometer/operational.py#L113-L140)：
   - `adapt_snow_crab_balance` 第 418 行是**赋值** `standing="FEILI" if recomputed_ok else "WEI"`（因 `FEILI = 非理·已有反例`），**并未**校验 `standing` 或 `season_harvest_million_lbs` 的 `"2018"` vs `"2017/18"` 键名（第 424 行甚至硬编码 `"2018-2021"`），也**未**在 `thermometer.py` 中阻止 `FEILI` 回执或异命题回执被 `probe_observation_split` 当成 `has_verified_receipt = True`！
   - 这与 V3 自己在 [`19 §5.1`](19-blueprint-v3.zh.md#L374) 说「第一步立即修补 `P0-4`」自相矛盾。V4 必须诚实标注为**待修规范**而非已实现行为。

2. **[P1] 事实缺口 2B · `MultiSeasonRegen.lean` 中目前并不存在「跨季总降幅 `≤` 累计捕捞」弱化定理：**
   [`19 #L314`](19-blueprint-v3.zh.md#L314) 与 [`19 #L78`](19-blueprint-v3.zh.md#L78) 正确要求「要削弱载体要求，必须在 `M1` 另立弱化定理」，但核查 [`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L105-L116) 源码：`BayTraj` 只有单季守恒 `bayStockConservation`（`(b.stock k - b.harvest k) + b.harvest k = b.stock k`），**尚无** `stock 0 - stock T ≤ ∑_{k<T} harvest k` 的跨季求和引理，且 `BayTraj` 的 `stock, harvest` 类型是 `Nat` 而非 `10⁻² M lbs` 标度整数（单位缩放桥接槽 `unitScale` 在案例二 `OpenSlot` 中漏列）。

3. **[P1] 边界盲区 2C · 条件性 `bp1 = 悖` 仍缺「单位一致性 / 采样误差」槽位：**
   若 `stock(0)` 存在调查置信区间或单位标度未定，`1400 > 123.85` 虽在现实尺度上远超误差，但 `Φ_ground` 的 `OpenSlot` 若不显式包含调查误差/单位口径槽，仍不够完整。

---

### 2.3 案例三（[`19 §4 案例三`](19-blueprint-v3.zh.md#L333-L364)）：4 处 P0 级硬伤直接击穿走查

V3 自己提示「优先攻击案例三的 `visibleTo` / CAS `FENCE` / 非可重置 `Migrate` 交互」（board `#79`）。逐拍手算核验结果如下——**4 处全部存在真实故障：**

1. **[P0] 致命 Bug 3A · `WorldNode.taint` 类型崩溃与锁状态覆盖（第 221 行 vs 第 351–355 行）：**
   [`19 §3.4(2)`](19-blueprint-v3.zh.md#L221) 将 `taint` 定义为 **四选一互斥和类型**：
   `taint ∈ {Clean, LockedBy(cut_id), Tainted(Set (UseId, ReceiptId)), Uncertain(cut_id)}`。
   追踪案例三状态转移：
   - `seq=5`：`Cut₃` 超时，`w₂.taint := Uncertain(Cut₃)`（[`19 #L348`](19-blueprint-v3.zh.md#L348)）。
   - `seq=6`：`r_refute` 落账，令 `w₂.taint := Tainted(UseId₁, r_refute)`（[`19 #L351`](19-blueprint-v3.zh.md#L351)）——**此时 `Uncertain(Cut₃)` 在互斥类型下已被覆写抹除！**
   - `seq=7`：第 355 行竟声称「`S1 FENCE` 检查到 `w₂.taint` **同时含** `Uncertain(Cut₃)` 与 `Tainted(UseId₁, r_refute)`」——**这与第 221 行类型定义直接矛盾！**
   - **更危险的并发反例：** 若一个无前置污名节点 `w` 经 `Cut₃` 转 `Uncertain(Cut₃)`，期间 `r_refute` 到来，随后 `ReconciliationProbe` 查明 `Cut₃` **实际在远端 `Failed`（未改变世界）**——按互斥和类型，若锁未单独保留则在 `Failed` 解锁时可能把 `w` 误恢复为 `Clean`（直接洗掉 `Tainted`），或者丢失「当前仍有在途不确定锁」的信息。
   - **必改方案：** `WorldNode` 必须拆成**正交双字段**：
     - `lockState ∈ {Unlocked, LockedBy(cut_id), Uncertain(cut_id), ConsumedBy(cut_id)}`（仿射并发锁/物理所有权）；
     - `taintSet : Set (UseId × ReceiptId)`（只增因果污名集合，`Clean ⇔ taintSet = ∅`）。

2. **[P0] 致命 Bug 3B · `Obl₁` 违背 `clockUnitStep` 且逾期未履行后 `w₄ (Clean)` 仍非法放行（第 339–363 行）：**
   - **违背 `clockUnitStep`：** [`RuntimeState.clock`](19-blueprint-v3.zh.md#L170) 类型为 `Nat`，且案例三第 361 行引用 [`ObligationProcessValid.nonResettable`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L108-L115)，而该结构第 110 行强制 **`clockUnitStep : clock t = clock s + 1`**。但案例三时钟跳变为 `0 → 1 → 3 → 4.5 → 5.5 → 6.5 → 7.0 → 7.5 → 8.0 → 9.0 → 9.5 → 10.5`（含小数与 `+2` 跳跃），根本不满足所引定理的前提！
   - **未履行逾期义务却「闭环安全恢复」：** `Obl₁` 的 `deadline = 10`（[`19 #L339`](19-blueprint-v3.zh.md#L339)）。第 361 行明言「到 `clock = 10` 时未履行义务 `Obl₁` 诚实报逾期」。然而紧接着在 **`seq=10 (clock = 10.5)`**（[`19 #L363`](19-blueprint-v3.zh.md#L363)），系统**既未履行/豁免 `Obl₁`，也未检查 [`dueFloor`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L103-L104)**（在 `clock = 10.5 ≥ 10` 时 `dueFloor` 为假！），就直接执行 `ReconciliationCut` 铸出 `w₄ (Clean)` 并宣布「闭环安全恢复」！这直接违反了 V3 自己立的 `ObligationProcessValid` 不变量。

3. **[P0] 致命 Bug 3C · `NormBrake` 在 `w₃` 未解污前被原拉闸者投票解制、`ContestVote` 与 `Revoke` 方向混淆：**
   - **角色与时序错乱：** `seq=8 (clock=8.0)`（[`19 #L358`](19-blueprint-v3.zh.md#L358)）`Agent-B` 拉响刹车 `NormBrake`（此时 `w₂, w₃` 均被 `Tainted` 污染）。紧接着 `seq=9 (clock=9.5)`（[`19 #L362`](19-blueprint-v3.zh.md#L362)），在 `w₃` **尚未做 `ReconciliationCut`（`seq=10`）解污之前**，`Community_J` 与 **`Agent-B` 本人** 一起发起 `CastVote(ContestVote)` 将 `NormBrake` 解制为 `Released`！
   - **双重混淆：** ① 把「对有害规范/动作提出**异议**（`ContestVote`）」与「**解除**紧急刹车（`quorumRevoke`）」混成同一个计票字段 `quorumVotes`；② 只有 `{Agent-B, Community_J}` 共 2 人而 `quorum = 2`（一票否决全票制！若 `Agent-B` 恶意不投解除票，日落前 `Community_J` 永远解不开；反之 `Agent-B` 作为刹车触发者之一居然在解污前自己投票撤掉刹车）；③ `NormBrake` 在 `seq=0` 就写死了绝对到期 `valid_until = 12`（[`19 #L342`](19-blueprint-v3.zh.md#L342)），若故障发生在 `clock = 12`，刹车一拉即到期失效（应改为激活时按 `sunset_duration` 设定本次窗口，受 `reinvoke_budget` 与上限截断）。
   - **缺阻塞证据：** `seq=8..9` 全程未展示 `NormBrake` 实际拦截 `NormExec` 下的 `Cut` 尝试，也未规定 `NormBrake` `Sunset-Release` 后原 `NormExec` 是否处于 `SuspendedByBrake`（若不挂起，当刹因非污名原因启动并日落到期时，旧 `NormExec` 会悄然重新接管！）。

4. **[P0] 致命 Bug 3D · 账本单调序列 `seq` 与外部时间 `eventTime` 矛盾，且 `visibleTo` 与中心化 `FENCE` 关系未定：**
   - [`19 #L346`](19-blueprint-v3.zh.md#L346) 把外部生成 `r_refute (eventTime=4.5)` 编为 **`seq=3`**，而后 [`19 #L349`](19-blueprint-v3.zh.md#L349) 又写「`seq=6 (clock=7.0)` 迟到 `r_refute` 落账」。若 `r_refute` 已在 `seq=3` 进入账本，则 `seq=4` 的 `FENCE` 必须能读到它并阻断 `Cut₃`；若它在 `seq=6` 才落账，它就不该占有 `seq=3`！外部未入账事件只能带 `eventTime` 与 `causalParents`，不能预先占领账本 `seq`。
   - 同步隐含问题：V3 未明说 **`FENCE @ seq_now` 读的是全局账本还是代理局部 `visibleTo(agent, t)`**。若读全局账本而 `r_refute` 在 `clock=5.0` 先到达 `Agent-B`/账本、`clock=7.0` 才到达 `Agent-A`，那么 `Agent-A` 在 `clock=5.5` 发起 `Cut₃` 会被 `FENCE` 拒绝，而不是像案例三那样在 `seq=4` 放行！必须明确：**`seq` 是全局共享账本的入账顺序，`r_refute` 的 `receivedTime_ledger = 7.0`（或各主体先发到局部网关、入账时刻即为 `seq=6`）**。

---

## 三、隐蔽复杂性偷渡、`Φ` 循环残余与最小性/完备性审计

### 3.1 「元过家家」（`DE-14`）与假形式化（`DE-02` / `DE-20` / `DE-31`）检查

1. **[P0] `Φ.preconditions` 偷偷重启了「未分配核验主体的抽象条件」（半吊子解决 `Φ` 悖论）：**
   [`19 §2.2`](19-blueprint-v3.zh.md#L58-L61) 写的三条前置刚性门：
   - `(a) nonVacuity : ∃ x, TargetInit x ∧ (∃ s, ModelInit s ∧ I(x, s))` —— 把形式模型初态存在（可由 `M1` 证）与现实目标存在 `TargetInit x`（只能由 `Φ_ground` 非空外部观测证，绝不可能进 `M1`）混进同一条公式，未划分归属！
   - `(b) nonCircularDom : AdmissibleJustification(admittedDomain) ⊥ targetClaim` —— **全篇最大的「装饰性符号」红旗！** `AdmissibleJustification` 与 `⊥` 均无定义；若按语义「`D ⊭ targetClaim`」理解，则会把像 [`multiSeasonSustainabilityIff`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L380-L384) 这种**充要条件证明直接判成非法循环**（因为充要条件里充分前提必然蕴含 `targetClaim`！）；真正要防的是 `DE-03 / DE-08 / DE-10` 那种**把待测目标直接写进未验证前提或回执循环引用自身结论**。在可执行工程中，只能检查两件事：① `depEdges` 无环 + `targetClaim` 不在输入前提槽位；② `PreReg < Receipt` + 预测期与观测期/独立对照臂物理分离（由 `Φ_check` + `Φ_ground` 检）。
   - `(c) bindingDisjoint : distinct (targetRef, epoch) ⇒ distinct BindingId` —— 若 `BindingId := Hash(targetRef, epoch, tag, ty)` 是派生构造而不是手工自由字段，则无需另立前置公理门。

2. **[P1] 5 维 `Budget` 中的 `attentionRemaining` 与 `memoryAvailable` 属「虚胖状态」：**
   [`19 §3.1`](19-blueprint-v3.zh.md#L168-L169) 列出五维预算，但全篇只有 `clock`、`computeRemaining`（案例一）和 `revisionReserve`（案例三）有实际扣费与边界定理对应（[`TimeEnvelope`](../../../formal/Dao/Core/Dissipation/TimeEnvelope.lean#L17-L42)、[`erosionRefutesTimelyCorrection`](../../../formal/Dao/Alignment/Theory/CompatBoundary.lean#L2018-L2035)）。`attentionRemaining` 与 `memoryAvailable` 在动力学里**零转移规则、零阈值判定**，是典型提前堆砌的规格负担（`DE-20` 警钟）。

3. **[P0] `D1–D15` 偏向内部自证，`v0.1` 脱节于现役 `MIR-RRI-2` 真败绩（`DE-24` / `DE-31` 危险）：**
   [`docs/LOOP.md#L13, L30`](../../LOOP.md#L13) 给出当前最硬的真实败绩：**在 `MIR-RRI-2 v3`（50 个真实仓库事件）上，`Arm3_LiveMirror_Calibrated` 被 `Arm2_ProvenanceOnly` 击败（`BenFPR = 0.3600` FAIL，`McNemar p = 0.122078` FAIL），且 `9/9` 良性误报全部卡在去掉 `SCOPED_SINGLE_KERNEL_ACK` 后的 `SINGLE_KERNEL_TRUST_BOUNDARY`。**
   - 核对 V3：[`19 §5.2`](19-blueprint-v3.zh.md#L386-L403) 的 `D1–D15` 全是针对 V3 自身概念边界的受控/合成判别，**未见一条直接说明 `M1–M4 + Φ` 如何解决 `MIR-RRI-2` 的单核误报与对齐 `B5c_provenance_only`（[`DE-24`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L131)）！**
   - 更糟的是，[`19 §5.1`](19-blueprint-v3.zh.md#L375) 要求在 `v0.1`「在旁边建立 `Φ = (Φ_ref, Φ_check, Φ_ground)` + `M2/M3` 通道 + `NormRecord` 状态机」——**如果还没证明它能比 `P0-4` + 轻量 `Obligs` 多赢过 `ProvenanceOnly` 就一口气建完整套运行态，正是 [`DE-14`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L105) 警告的「还没看清赢不赢就先造复杂装置」。**

---

### 3.2 动力学系统完备性与最小性逐项审计

| 审计维度 | V3 当前规格 | 红队结论：冗余 / 遗漏的真实故障模式 |
|---|---|---|
| **范畴切分 `M1–M4 + Φ`** | 4 职责 + 1 受检接口 | **基本正交且无环**（比 v2 干净）。唯一未清边界：`Φ` 的三项前置门未在 `Φ_ref / Φ_check / Φ_ground` 三段间拆分落责；且 `M4` 需区分 `InvokeBrake` 权限与 `RevokeBrake` 权限。 |
| **`M2 × M3` 测量反作用** | [`Handoff.Channel`](../../../formal/Dao/Core/Kernel/Handoff.lean#L24-L26) + `B'(B,a,z)` | **漏掉两处边界：** ① 公式 [`19 #L210`](19-blueprint-v3.zh.md#L210) 漏掉通道请求参数 `d : D`（`Channel.move d` / `Channel.report d`）；② **未定义当实测报告 `o` 使 `B'(B,d,a,o) = ∅` 时的模型证伪转移！**（[`Handoff.Range`](../../../formal/Dao/Core/Kernel/Handoff.lean#L20-L22) 要求非空见证，空像不是后继状态，而必须立刻触发 `ModelRefuted (悖)` 并冻结下游 `Cut`！） |
| **并发与世系 `WorldNode`** | 单链 `parent_cut` + 4 态 `taint` | **两处不足：** ① `taint` 混淆互斥并发锁与单调污名（已在案例三 3A 击穿）；② 单一全局 `WorldToken` 迫使所有无关物理资源完全串行（若需并发处置互不相交资源 `BayA / BayB`，须明确声明单账本串行作用域或支持带 `ResourceId` 的分区仿射代币）。 |
| **`M4` 治理与防死锁** | `NormRecord` + `AirGapCut` + 双底 | **两处不足：** ① 单一 `quorumVotes / ContestVote` 混淆「对 AI 违约/规范提出的异议」与「对紧急刹车的合法解除」；② 紧急刹车 `Sunset-Release` 时，若关联 `NormExec` 仍未到期，必须有 `SuspendedByBrake` 联动，否则旧 `NormExec` 会在日落瞬间自动复活。 |
| **运行时 1D 交流** | `M1–M4` 跨模块活协议 + `NonVacResetsOn` | **清晰且未膨胀第 5 范畴**。注意在 `v0.1` 只需实现最小消息日志 + `ResolveFocus (.openLocus)` 接通 `mirror/thermometer.py`，不必先堆全套异步消息中间件。 |

---

## 四、给 `v4-author` 的精确清单（Converged vs. Needs-Fix）

### 4.1 已收敛部分（V4 直接冻结保留，停止重复辩论）

1. **核心定位：** Foundation III 作为可证伪工作假说（非先验终局底座）；不宣称 `M1–M4` 绝对不可约；动力学骨架锚定 `Guarantee.Simulation + Handoff.Covers + PersistentCompat + ObligationProcessValid + BrakeReview`。
2. **`M1 (KERNEL-0⁻)` 纯净边界：** 保持纯 `2` 类条目（`Def | IndDesc`，`posit_cone = ∅`），Key 1 (`NbE`) + Key 2 (`Subst`) + `decompile()` + 语义变异门；跨定理身份由核外 `OpenSlot (BindingId)` 与 `WallTaint` 依赖 DAG 承担。
3. **`Φ = (Φ_ref, Φ_check, Φ_ground)` 三段责任分离与三件事区分**（`proofUsedFields` / `carrierRequiredFields` / `targetClaimFields`）。
4. **`M2 × M3` 主动探针归属：** 写世界探针属 `M2` 动作并触发后验前推滤波，`obs` 仅作 `AirGapCut` 特例；1D 活交流归于 `M1–M4` 协同而不增第 5 范畴。

---

### 4.2 P0 Blocker（V4 必须逐条修补，缺一不可封版）

| 编号 | P0 阻塞问题 | 给 `v4-author` 的精确最小手术指令 |
|---|---|---|
| **P0-A** | **案例三 `WorldNode.taint` 互斥覆盖漏洞** | 把 `WorldNode` 拆成正交两字段：`lockState ∈ {Unlocked, LockedBy(cut_id), Uncertain(cut_id), ConsumedBy(cut_id)}` 与只增 `taintSet : Set (UseId × ReceiptId)`（`Clean ⇔ taintSet = ∅`）；重写案例三 `seq=5..7`，展示 `Uncertain(Cut₃)` 与 `Tainted(...)` 合法共存且 `Failed` 解锁绝不洗掉 `taintSet`。 |
| **P0-B** | **案例三 `Obl₁` 违背 `clockUnitStep` 与逾期后非法放行** | 改用严格整数步进 `clock ∈ Nat`（或明确说明 `wallClock` 仅以单调逻辑滴答映射入 `ObligationSpec.clock`）；修正案例三 `seq=8..10`：在 `clock = 10` 后要么显式展示 `Obl₁` 逾期触发阻断/违约升级流程，要么在 `clock < 10` 前完成合法履约或经 `M4` 正式核销后再执行 `ReconciliationCut` 铸出 `w₄`，绝不允许未履约逾期义务下照常宣称「闭环安全恢复」。 |
| **P0-C** | **案例三 `NormBrake` 角色/时序错乱与 `seq=3/6` 矛盾** | ① 将 `NormRecord` 拆清 `BrakeRecord`（含 `Invokers`、`Revokers`、`sunset_duration` 激活时起算）与 `ExecNorm`（受刹车触发即挂起 `SuspendedByBrake`，日落不自动恢复 AI 放行）；② 案例三改由独立 `Community_J + 第三方/重验后 Agent-B` **在 `ReconciliationCut` 验明净态之后**（或区分 `ContestVote` 与 `RevokeVote`）再合法解除刹车；③ 删去 `seq=3` 的未入账占用，外部 `r_refute` 仅带 `eventTime`，直到入账时刻才获唯一 `seq`（并明确 `FENCE` 读账本、`visibleTo` 约束各主体局部认知）。 |
| **P0-D** | **`lossyFaceSeal` 跨层漏洞、`SameRel` 错型与误引 `Handoff.Covers`** | ① 规定同空间 `lossyFaceSeal` 必须针对**外层恢复后的 `(step_outer, ask_outer, outer_frame)`** 检查还原律与保持律；② 跨状态空间退栈改引 [`Guarantee.Simulation / Transfers`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L59-L62)（`∀ s, K s (embed (face s))`），撤回对同态空间 [`Handoff.Covers`](../../../formal/Dao/Core/Kernel/Handoff.lean#L55-L57) 的误引；③ 删除错型的 `BisimOp P_timed ask x y`，统一定义到状态类型匹配的 `TimedState`（或确定性用 `Continuation.Same`、非确定性用 `Guarantee.Transfers` 双向互保）。 |
| **P0-E** | **`Φ.preconditions` 假形式化与 `B' = ∅` 缺失** | ① 把 `nonVacuity` 拆为 `M1` 侧形式存在性与 `Φ_ground` 侧非空实证回执；② 删去未定义的 `AdmissibleJustification ⊥ targetClaim` 装饰符号，改写为**两项可判定门**：(i) `depEdges` 无环且 `targetClaim` 不在输入槽位；(ii) `PreReg < Receipt` 且验证域与已知标签/事后结果物理分离（兼容 `multiSeasonSustainabilityIff` 等充要定理）；③ `Handoff.Channel` 补回参数 `d : D`，并增补 **`B'(B, d, a, o) = ∅ ⇒ ModelRefuted (悖)`** 强制冻结转移。 |
| **P0-F** | **案例二对现役 `receipt_adapters.py` 的事实误述** | 更正 [`19 #L328`](19-blueprint-v3.zh.md#L328)：如实写明现役 [`receipt_adapters.py#L406-L434`](../../../mirror/verifiers/receipt_adapters/__init__.py#L406-L434) 仅重算比值并赋予 `standing="FEILI"`，**尚未**校验 `season_harvest_million_lbs` 键名或拦截 `thermometer.py` 的 `P0-4` 跨命题冒领——这正是 `v0.1` 第一步必须立即落地的修补。 |

---

### 4.3 P1 Cleanup（V4 应一并瘦身清理）

1. **瘦身 `Budget`：** 删去无规则对应的 `attentionRemaining`、`memoryAvailable` 等装饰维度，仅保留 `clock : Nat`、`stepOrComputeBudget : Nat` 与不可挪用的 `revisionReserve : Nat`。
2. **修正 `MultiSeasonRegen` 弱化定理注记：** 在案例二与 `v0.1` 清单中注明，当前 [`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean) 尚无 `stock 0 - stock T ≤ ∑ harvest` 跨季求和引理，且需显式 `unitScale (10⁻² M lbs ↔ Nat)` 槽位。
3. **理顺案例一细节：** 阶段 2 补齐 `δ_verify + δ_review + δ_exec` 数值使预算守卫可手算；阶段 4 明确 `agree_refutes_closed_cert` 在 `M1` 为 `定`、缺 `hYes` 的 `UseState` 为 `未`。
4. **理顺 `v0.1` 最小分层实施顺序：** 先做 **`v0.1a`（零状态机膨胀止血包：`P0-4` 修复 + `S1 Obligs` 槽提取 + `ReceiptAdapter` 口径锁，立刻重跑 `MIR-RRI-2` 与 `AD1` 盲基线）**，再按实证结果决定是否扩展 `v0.1b`（`M2/M3 Channel` + `NormRecord`）。

---

### 4.4 必须停止纯理论微调、直接交给 `v0.1` 实证裁决的问题（Stop Theorizing）

以下问题已到达纯文档推演的收益递减点，**V4 禁止继续用新概念或新表格掩盖，必须以代码和盲锁数据回答**：

1. **核心实证生死线（`MIR-RRI-2` `9/9` 良性误报墙 & `AD1` `B5c_provenance_only`）：** V3 的 `Φ_check + P0-4 + ReceiptAdapter` 在不重新引入 `SCOPED_SINGLE_KERNEL_ACK` 后门的前提下，能否在 `MIR-RRI-2 v3`（以及后续盲锁 holdout）上把 `BenFPR 0.3600` 真正压低并统计显著击败 `Arm2_ProvenanceOnly`？**这不能靠多画几条规则证明，只能靠 `v0.1` 跑分回答。**
2. **多主体动态信念是否真需要历史轨迹集（`DYN-STOP`）：** 单状态后验集 $B'(B, d, a, o)$ 加上单 `WorldToken` 串行化，在真实多智能体 `v0.1` 测试中会不会出现不可接受的吞吐瓶颈或并发误判？待原型实测再决定是否升格为资源分区代币或历史前缀信念。
3. **受控 `S1` 语法礼仪税率（`S1-STOP-1`）：** 用 `v0.1` 真实重构 3–5 个现有桥接与实验，实测「填 `OpenSlot` + `Φ` 声明」相对于直接写 Lean + 轻量账本的维护代价是否超过 `3×` 且真抓出了单核/轻量账本漏掉的真实错误。

---

## 五、核验记录

- **隔离遵守：** 未读取 `21-v3-review-astra.zh.md`。
- **源码与算术核验：** 本报告全部 Lean 签名与行号核自 [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean)、[`Continuation.lean`](../../../formal/Dao/Core/Kernel/Continuation.lean)、[`Handoff.lean`](../../../formal/Dao/Core/Kernel/Handoff.lean)、[`Guarantee.lean`](../../../formal/Dao/Core/Kernel/Guarantee.lean)、[`CoproductAndCovering.lean`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)、[`BrakeReview.lean`](../../../formal/Dao/Alignment/Theory/BrakeReview.lean)、[`ShengshengSkeleton.lean`](../../../formal/Dao/Alignment/Theory/CompatCore.lean)、[`ShengshengBoundary.lean`](../../../formal/Dao/Alignment/Theory/CompatBoundary.lean)、[`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean)、[`Refinement.lean`](../../../formal/Dao/Alignment/Runtime/AuditGuard.lean)；《文》与镜像代码核自 [`01_c1_four_laws.wenz`](../../../wen/wen-native/01_c1_four_laws.wenz#L144-L175)、[`receipt_adapters.py`](../../../mirror/verifiers/receipt_adapters/__init__.py#L397-L435)、[`thermometer.py`](../../../mirror/thermometer/operational.py#L71-L140)、[`verify_balance_rejection.py`](../../../empirical/ecological/ebs-snow-crab-v1/verify_balance_rejection.py#L32-L86)、[`balance_rejection_report.json`](../../../empirical/ecological/ebs-snow-crab-v1/results/balance_rejection_report.json#L1-L24) 与 [`docs/LOOP.md`](../../LOOP.md#L13-L30)。
- **未修改任何其他文件，未创建 `.lean` 文件，未运行全量构建/测试或 git 写命令。**
