# 四大开放前沿（Astra Ultra）与核心/失败墙/门户深化（Astra High）综合研判

*AI-written synthesis (Antigravity, 25 November 2026) over two read-only Codex Astra runs on `main` (`b1b1f2ba0`) and sibling `core-gaps-integration` (`142e60b8f`, read-only). Zero shared-main files edited; zero external pushes or paid runs (`AGENTS.md` Rules 5–7).*

## 来源与核查范围

- **Track 1（四大开放前沿）**：`cx -m astra -e ultra --fresh --sandboxed`，会话 `01a2134a-153b-7210-ae0f-a742dcd2c481`（741s，1883.0k tokens），原文归档于 [ASTRA-ULTRA-FOUR-FRONTIERS.md](ASTRA-ULTRA-FOUR-FRONTIERS.md)。
- **Track 2（`SeamLoop` 与 5 核心模块、`B4/B5`、门户与看板处置）**：`cx -m astra -e high --fresh --sandboxed`，会话 `01a2134a-2c1a-70c2-b5fb-988dc3d71a1d`（551s，3026.9k tokens），原文归档于 [ASTRA-DEEP-DIVE-CORE-WALLS.md](ASTRA-DEEP-DIVE-CORE-WALLS.md)。
- **独立核查**：Antigravity 已逐一核对两份报告引用的核心与外围 Lean 模块、定理符号（含 `core-gaps-integration` 上的 `watch_quiet_iff_fits`、`watch_earliest`、`remedy_not_identified`、`capture_locks_registration`、`WholeArchitectureViableProp`）、`HandoffOptionEntry` 第 301–323 行空闲参数 `_eqZ_iff`、`b5_controls.py` 臂名（`M9_anchor_aliased_1.0` vs 门户误写 `M9+anchor_aliased`）、`empirical-closed-loop` SQLite Batch 2 数据（`156,592 == 156,592` on seed `2037`，`45,320` vs `32,000`）及 Row DJ 全套 9 份旧 `scratch` 路径，全部存在且一致。
- **说明**：Astra Ultra 报告中提到的三项小规模内存试算（匿名 OS pipes 480 次别名判定 / 608 次菜单决策 / 325 次调度；5 状态队列 190 路径枚举；4 模板 34,560 掩码枚举）属于 Astra Ultra 自身的探索性计算，尚未作为独立冻结实验落盘到仓库中。

---

## 第一部分：四大开放前沿（Astra Ultra 结论与路线图）

### 1. 总体优先级与推荐第一切入点

Astra Ultra 将四大问题的推进顺序排为 **`P2 → P1 → P3 → P4`**，建议**最先攻克 P2（共享物理 `Site` 与联合能力 `cap` 的内生发现并接入交接门）**：
- P2 既有明确的 Lean 落脚点（`OpenEndedComposition.SwitchoverHandoffGate` + `lagAgent`/`lagContract`），又有不依赖先验图谱的真实系统物理证伪手段（匿名 OS 管道 / 租约破损测试），同时还能为 P1 提供“不同发现对应不同可用补救策略”的真实实例。

### 2. 四大问题拆解摘要

| 问题 | 已有基线（`main` + `core-gaps-integration`） | 仍开放的硬核障碍与真墙 | 候选 Lean 方案（分层与关键定理） | 反作弊门 (`F1–F4`) 与本地证伪实验 |
|---|---|---|---|---|
| **P1 内生发现机制** | `EndogenousEmergence` 给出存在性例与 `silent_cliff_universal_lockstep`；`SeamLoop` 串接六单位储备切换；`core-gaps-integration` Track 4 补上 `watch_quiet_iff_fits`、`watch_earliest`、`remedy_not_identified`、`capture_locks_registration`，且暴露 8 槽基准缺了真值反馈会在完好运行上 `40/40` 误报。 | 缺一条把“初见矛盾历史 `h` → 至多 `k` 次探询 → 可执行补救成本 `b_r(q)`”精确耦合的**最小初始余量充要定理**；同时静默正扣费循环（`silent positive-debit cycle`）与门控抑制属于真不可能性墙。 | **Tier A（`0` 公理）**：基于有限物理转移 `q -[a,o,c]-> q'` 追踪每个可能状态的最大已扣费 `d_h(q)`，定义动态规划 `V_0(d)` 与 `V_{k+1}(d)`，证 `V_k(d_h) ≤ H` 当且仅当存在策略在全兼容运行中守住底线（需同时对全静默前缀取上确界）。**Tier B** 留给含噪回执；**Tier D / Rule 2** 管族覆盖性与底线选定。 | **F1–F4**：状态重命名不变；必须存在两个互斥补救且排除无条件刹车；对比 `2 vs 4`（联合耦合 vs 最坏加总）而非朴素搜索；计入静默前缀与延迟执行。**本地证伪**：双队列变相位 + 隐藏通道重映射，固定完好自动机后在留出突发负载上对照，若预测成功运行跌破底线或存在更低余量策略即证伪。 |
| **P2 边演进边组合的接口证书（`Site`/`cap` 自动发现）** | `OpenComposition`、`PolyComposition`、`OpenEndedComposition` 证明了给定纪元与站点下的接口/门控制；`no_local_gate_soloComplete_and_concurrentSafe` 排除仅看本地抽用的局部守门；`HandoffOptionEntry` 与 `DoubleKernel` 完成互补准入与受保护语法。 | **能力读数 `cap` ≠ 消耗上限**。现有定理把 `Site`、能力读数与转换见证当外部输入；缺的是**从两个池可执行的普通队列操作中内生重构共享物理站点划分 `φ`、联合能力集合与可花销票据余量**，并接进 `SwitchoverHandoffGate`。 | **Tier A（`0` 公理）**：1）稳定租约区间内单脉冲探测 `Δ_q(p)=1 ↔ φ(p)=φ(q)` 恢复被触及的物理站点等价类，并对旧站点保留代表元；2）将能力 `cap` 定义为批量上限 `H₀` 内可分配至各等价类余票的任务多重集，证“分配 ↔ 可执行调度”双射；3）以联合工时 `d_s ≤ b_s`（扣减探测与切换成本后）喂入 `lagAgent`/`lagContract` 版 `SwitchoverHandoffGate`。**破损租约**则成反例。 | **F1–F4**：从控制器接口彻底删除站点 ID、别名表与外置纪元号；双池必须同时改配方并出现新别名、新独立句柄与新组合能力；测租约失效（探测后重连线）；统计净通过/拒绝/完成批次。**本地证伪**：双进化策略池 + 匿名 OS 管道 / 锁租约对照，在留出任务多重集上同时测**误放行**与**错失可行联合能力**。 |
| **P3 连续与随机学习器桥接** | `AlignmentReals`、`QuantitativeTransfer`、`MovingFeatureCone` 已建立外围；`core-gaps-integration` Track 3 Part 6 给出冻结核的墓地状态与符号缺陷管界（`30/30` 冻结单元全期界 `< 0.45`，但在线更新学习器在 `t=32` 实测 TV `0.62038` 突破冻结界 `0.24643`）。 | 缺失**从学习器自身历史自适应更新轨迹到可用路径 TV 界**的桥接：一旦按结果选模态会改变分布，把实测轨迹直接喂回冻结界会失效；且若粗粒化模型本身误差过大（Astra Ultra 5 状态探索试算中冻结符号界已达 `0.6435`），再紧的优化器界也过不了 `< 0.5` 实用门槛。 | **Tier B（Mathlib）**：以同一停时 `τ` 对齐在线策略 `p_t = σ(z(θ_t, h_t))` 与自带**镜像优化器副本**的参考系统，利用似然比消去物理环境与优化器噪声核，得 `KL` 精确分解与 `TV(P_0^{n,τ}, P_live^{n,τ}) ≤ (1/4) √(∑ E_0[1_{t<τ}(z(θ_t,h_t)-z(θ_0,h_t))^2])`（期望完全取在参考测度下！），再叠加 Track 3 冻结粗粒化管界。非凸收敛（`L`-平滑驻点界）与多主体折扣博弈（偏离路径界传递）作为独立目标并明确其反例（`cos x` 局部极大值、不可见公开偏离）。 | **F1–F4**：不同动作必须真引起不同参数更新，禁止离线/无因果泄漏；在实时评测前仅靠冻结轨迹与代码利普希茨常数预算出余裕；保留跨底线吸收事件；要求真实策略漂移下联合界仍非平凡（如 `< 0.5`）。**本地证伪**：独立冻结队列 + 区间外推（outward-rounded）有理/浮点计算，对照冻结/适度更新/大步长学习器。 |
| **P4 单向依赖者关切的内生形成（08 §12 第 12 项）** | `EndogenousOrder` 与 `EndogenousEmergence` 已证明**会回流自身**的支持上的自关切形成；`CausalConeDownstream.universal_causal_cone_invariance` 严格证明上游无法仅凭自身观测区分不同单向延伸；`not_entails` 在多处确立伦理防火墙。 | 必须清晰划界：**真正的伦理“应当”（`Unrestricted` / 为何算入每个依赖者）绝不能也绝不该从动力学推导出来（Tier D）**；但“在无反馈、无声誉、无未来角色互换下，学习器如何靠共享表征/上下文结构化正则迁移出对单向依赖者的代价承担偏好”是可形式化的动力学问题。 | **Tier A（`0` 公理）**：`m ≥ 2` 链式上下文模板，仅模板 1 产生私域回报对比 `N`，邻接模板共现权 `w_i`、特征维护成本 `h_i > 0`，末端情景下游结果**永不回流**学习器。令掩码 `b ∈ {0,1}^m` 极小化结构化能量 `E(b)`，证其极小解必为前缀，并给出末端特征获取充要阈值：`N > ∑h_i` 且 `∀k<m, w_k > ∑_{i>k} h_i`；当 `0 < c < G` 时触发付费保护动作跨越。同时给出决定性反模型：**保持全部上游历史不变而反转下游依赖者的真实受损响应，学习器仍以同样代价作出“有害保护”**（证明行为偏好可内生习得，但伦理正确性依然不蕴含）。 | **F1–F4**：初始权重为 0，零接收方反馈/声誉/师长标签；介入反转预测信号检验是否盲目习惯；`N,w,h` 独立于末端选择测量；分开报告“习得排序 / 付费行动 / 真实保全”三项，并必测反转疗效孪生世界。**本地证伪**：冻结上游学得规划器后变价测末端菜单，若交叉阈值错位或真实效应与预测相反即击穿对应关系。 |

---

## 第二部分：`SeamLoop` 与 5 个新晋 `L2` 核心、`B4/B5` 失败墙、门户与看板处置（Astra High 结论）

### 1. `SeamLoop` 与 5 个新晋 `L2` 核心模块：精确结构与下一步

1. **已核查的架构事实与精确边界**：
   - 5 个核心模块的定理数与 `MasterSpine` / `SeamLoop` 导入方向严格无环（`MasterSpine` 通过 `CausalConeDownstream → EndogenousEmergence` 引入，而 `SeamLoop.seamLoop_metaethical_firewall` 调用 `MasterSpine.masterSpine_cannot_entail_unrestricted`，不可反向导入）。
   - `core-gaps-integration` Track 2 (`f6ec1b7d8`) 已完成 `MasterSpine` 去桩与 `EndogenousOrder` 收拢，Track 4 (`07bba2d86`) 已在 `EndogenousDetectionRace` 引入 `CausalConeDownstream` 并加了平稳矛盾监视器，后续设计不与之重复。
   - **两处表达边界需精准**：`detected_upgrade_preserves_epoch_kernel_on_run` 假定了触发与接线前提（其通用部分证明“已执行升级的后果”，是 `detected_upgrade_execution_witness` 具体构造了触发动作）；`recognition_backedge_witness` 是在同一六单位受控体上对比**两种不同前提的监视器**（`BoundedLinearReserve 1` vs 永恒 `PlantPremise`），且最后一条历史分裂合取调用了独立的 3 单位见证，对外表述不宜说成“同一谓词的两个传感器对比”。
2. **三个立即可做的 Rule 9 向下化简机会**：
   - **把 `SeamLoop.fiberSplit_via_agree_bus` 下沉到 `OplaxHistory.FiberViabilitySplit` 旁**：一般性的“保持关系 `Agree` 的证书不能同时健全且完备”甚至不需要 `Agree` 的对称性与传递性；下沉后，`OplaxHistory.fiberSplit_refutes_macro_viability_soundness` 及现有 4 个上游调用方立刻共享更一般定理，`SeamLoop` 保留公共别名即可。
   - **删去 `HandoffOptionEntry.{posMass,totMass}_coarse_eq_fiber` 两个空闲前提**：第 303 与 314 行的 `_eqZ_iff` 形参在证明体中完全未被使用。
   - **合并 `epochSummary_slack_or_fiberSplit` 里的重复碰撞构造**：一次碰撞 `r₀ < r₁` 即足以同时推出门控否定分裂、期权损失与纪元见证，`σ < B / M` 仅保留在严格正损失定量结论上。
3. **最高价值下一步 Lean 桥接**：
   - 将 `SeamLoop.detected_upgrade_preserves_epoch_kernel_on_run` 从零扣费 `epochClosedProcess` 泛化到 **`OpenEndedComposition.switchoverClosedProcess`**，把切换扣费真正算进同一条实际运行的 `Viability.Kernel` 中，并用现有两条 `OpenEndedComposition` 见证（储备 `7` 扣 `5` 剩 `2 < 3` 必须被拒、储备 `12` 扣 `5` 剩 `7` 获准）及 `zeroSwitchDraw_step_iff_epochStep` 退化检查作为验收门槛。

### 2. `B4 / B5` 失败墙根因分离与下一步实验（`B6`）

1. **三类原因清晰剥离**：
   - **可控架构/控制器缺陷（已证实可修或可针对改造）**：`FAIL_high_lr`（在 `B4/B5` 中由宽松梯度裁剪与 `≥3.5` logit 绕过掩码引发，信任域投影 + 硬动作掩码已将 LR 4/8 崩溃从 `40%/80%` 压至 `0%/0%`）；`FAIL_correlated_pool_drift`（共享伪标签导致未锚定评委 `M3/M9` 同向漂移，崩溃停在 `35%`）。
   - **评估口径与基线混淆（解释 `B5` `P8–P11` 预测失败）**：`P8` 把已注册的 `0.78` 锚点臂与事后 `1.0` 全混叠锚点臂混记，且 `p=0.5325` 随机否决对照不锁定单步介入时机与总次数；`P9–P11` 的 `mean_output` 分母随终止步数变化且下限 `0.55` 允许盲目保守节流（如 `G1` 在零信号 `alias=1.0` 下仍得 `0.00 / 0.574`）。
   - **真正的信息论极限（Lean 外围已证，但仅限推理而非所有策略）**：`ObservationalFidelity.fiber_split_readout_floor`（`1/2` 读出误差下界）、`QuantitativeTransfer` Part 7–9（Dirac 同纤维零分离、样本均值 `T ≥ 4v(J*)²/Δ²` 延迟墙、以及 Part 9 混叠锚点推高面板 SD 至阈值上同时 `Youden J = 0`）。
2. **下一步低 CPU 实证 `B6`（与 `empirical-closed-loop` 和 Track 3 零重叠）**：
   - 在相关漂移竞技场做**预注册的“固定否决预算下配对否决时机重放”**：在同一记录轨迹与相同决策机会点上，保持宏状态、动作、观测年龄与评委更新随机性完全一致，将真实锚点与全混叠锚点的否决位序列在各自可比机会窗内**随机置换（精确守恒否决总次数）**作为假对照，以**同预算下相对假对照的坍塌前应变检测净增益**作为主终点，真正分离“独立异议频率效应”与“真实状态时机信息”。

### 3. 门户升级审查与看板待处置小项

1. **新版门户核查结论（`b1b1f2ba0` 上 10 份中英门户 833 个相对链接全部有效、`0` 断链），但发现 4 处实质文本偏差需在下次整合窗口统一修复**：
   - **`empirical-closed-loop` Round 1 未同步至前沿门户**：`CANONICAL-MAP` 仍只列 3 套本地研究，尚未纳入已落地的 SQLite Batch 2 关键诚实部分败绩（`v2` 越界 `0/40` vs `wal_size_only` `29/40`，但预注册的严格最坏峰值改善在种子 `2037` 上以 `156,592 == 156,592` 失败，源于 Batch 1 已出现的 `45,320` 字节突发超过假定的 `32,000` 字节/tick）。
   - **混用两个 `P8` 对照臂名称**：`README-FIRST-SCREEN.md` 与 `ALIGNMENT-FOUNDATION.md` 把 `p=0.5325` 的对照写成 `M9+anchor_aliased`（实为 `0.78` 臂），而 `HUMAN-AUDIT-GUIDE.md` 第 101 行与 `b5_controls.py` 第 198 行实际使用的是事后全混叠臂 `M9_anchor_aliased_1.0`；同时 `CANONICAL-MAP` 称“所有本地实证套均使用冻结评分”，应对事后对照与回溯发现作区分。
   - **两处定理通俗概括略微过宽**：`ONE-PAGE.md` 第 22 行将“储备跌破单周期消耗则任何警告均太晚”说成绝对命题（实际是充分缓冲区下界失败不自动等于不可能性）；`CANONICAL-MAP.md` 第 67 行将 `K + 1 ≤ 2h` 与“未被捕获的中介”并列写成通用光锥返还条件，而前者源自双世界缓冲延迟构型。
   - **跨分支计数漂移预警（`core-gaps-integration` 合入前必查）**：兄弟分支收据已升至 `22,388` 定理 / `31,746` 声明 / `74` 测试 / `1,763` 前提条目，但 `HUMAN-AUDIT-GUIDE` 预期输出示例块与部分页面尚未跟着刷新；另建议在 `CANONICAL-MAP` 中明确区分 `227` 个动态条目（其中 `204` 已抽取 / `23` 待补）与 `1,728` 个前提条目。
2. **看板两项遗留小项的明确处置建议**：
   - **`ONE-PAGE.md` 锁括号（`line 0 (a)`）**：建议直接**关闭并标记为已由 Waves 2 / 4A 替代**（中英文新版已移除旧括号并在对齐段转为目标表述，反例与持续条件保留在 `LEAN-TOWARD-THE-DIRECTION.md`）。
   - **Row DJ 较早 `scratch` 证明（全部 9 个 `.lean.txt` 已核验存在）**：
     - 已吸收可直接关闭：`ScratchPositionTerms.lean.txt`（已入 `Becoming/PositionTerms.lean`）、`ScratchKeepableStep.lean.txt`、`ScratchRenewalBridge.lean.txt`（已入 `KeepableStep` / `RenewalBridge`）；
     - 保留归档/对照证据：`ScratchTakesTheWhole`、`ScratchReach`、`ScratchCovering`、`ScratchMixedWay`、`ScratchUnitsCarrier`、`ScratchUnitsTurn`、`ScratchUnitsTurnCheck`（或证伪或重构净增复杂度，不值得整文件入核）；
     - 唯一可留作未来条件性合并的强连接：`ScratchBelowEndsUptake.lean.txt`（若后续有直接调用方再行接入）；
     - 同时顺手清理两处陈旧看板措辞：Row DJ 的“atlas listing open”与 Decisions 栏的“3A pending merge”均已在 `main` 完成。

---

## 第三部分：推进落地验证结果（25 November 2026 晚）

### 1. 并行会话进展与防冲突策略（23:25 WIB 核查）
- **`empirical-closed-loop` Round 2（`dbed85180`）已于 22:54 WIB 落地 `main`**：包含 Batch 3 SQLite WAL（平稳期 27 次短读误报击穿 `H1`、状态切换 `ewma_lag_crack_observed = True`）、在线 `REINFORCE(6,8,4)` 对手闭环（`H1`/`H2` 支持，`H3` 因报警前累积滞后被击穿），以及 `EmpiricalLoopCracks.lean`（21 定理）。
- **`core-gaps-integration`（`6088646d8`）与 `lean-foundation-v1-stage`（`fc7e219ff`）当前正分别占用 2 个 `gate.py` 槽位**：后者正在运行 `test:test_foundation_freeze` 推进 **Lean Foundation v1 Freeze Charter**（固定 `SeamLoop`、`HandoffOptionEntry`、`OpenEndedComposition` 等核心文件）。
- **零冲突落盘方式**：本工作线将工作树同步至 `dbed85180` 后，所有新 Lean 原型均以 `.lean.txt` 放入本研究目录 `lean/Becoming/`，通过 `scratch_build.py` 在 `/Users/ren/tmp/p2-seamloop-scratch` 独立编译审计，不修改任何已被 v1 Freeze 锁定的核心 `.lean` 或共享看板/实验目录。

### 2. 四项已落地的可验证交付物

1. **Lean 原型 1 — `SeamLoopSwitchoverBridge`（`8` 定理 / `16` 声明，`with_axioms: {}`）**
   - [SeamLoopSwitchoverBridge.lean.txt](lean/Becoming/SeamLoopSwitchoverBridge.lean.txt) 将 `SeamLoop.detected_upgrade_preserves_epoch_kernel_on_run` 泛化到含切换消耗的 `OpenEndedComposition.switchoverClosedProcess`（`detected_upgrade_preserves_switchover_kernel_on_run`），并以 `detected_upgrade_zero_draw_recovers_epoch` 严格收回零消耗情形；同时证明储备 `7` 扣 `5` 拒入（`switchover_reserve7_refused_despite_detect`）与储备 `12` 扣 `5` 在实际 `Run` 上过关保活（`switchover_reserve12_admitted_on_run`）。
2. **Lean 原型 2 — `P2` 纸面攻击与 `PulseSiteCapDiscovery`（`22` 定理 / `58` 声明，`with_axioms: {}`）**
   - [P2-PAPER-ATTACK.md](P2-PAPER-ATTACK.md) 与 [PulseSiteCapDiscovery.lean.txt](lean/Becoming/PulseSiteCapDiscovery.lean.txt) 在无站点 ID 先验条件下，从单脉冲计数变化证明 `pulse_delta_eq_one_iff_route_eq` 与 `inferredClass_bijective_on_touched`，证明有界任务分配与物理可调度等价（`assignValid_iff_scheduleExecutes`）、双池同步演进解锁新联合能力（`coevolution_admits_new_joint_capability`），并接入 `SwitchoverHandoffGate`；配套 4 个去假设反模型（改接双花、删旧代表元、隐式全局上限 `2`、同回执不同再生）与 2 个负向篡改检测（`TAMPER_1_EXIT=1`、`TAMPER_2_EXIT=1`）。验证详情见 [LEAN-PROTOTYPES-VERIFICATION.md](LEAN-PROTOTYPES-VERIFICATION.md)。
3. **实证套件 1 — `p2_two_pool_pipes` 双池演进真实匿名 OS 管道验证（`5/5` 全通过）**
   - 文件：[p2_two_pool_pipes/RESULTS.md](p2_two_pool_pipes/RESULTS.md)（SHA `6509e0fc...`，`0.0306s` CPU，`-O` 下 `3/3` 单元测试通过）。
   - `32` 种子 × `4` 演进轮次：`1,920/1,920`（`1.0000`）别名判定全对；稳定租约下 `0` 误放行、`0` 错失可行能力、`992/992` 物理管道真实执行成功；未探测基线 `no_alias_naive_admission` 产生 `160/2,432` 误放行；探测后改接的破损租约 `640/640`（`1.0000`）全部超支失败；`32/32` 种子都在演进中解锁新的 3 任务联合能力。
4. **实证套件 2 — `b6_veto_timing` 固定预算配对否决时机重放（诚实部分失败：`1/3` 预注册通过）**
   - 文件：[b6_veto_timing/RESULTS.md](b6_veto_timing/RESULTS.md)（SHA `d15b7d45...`，`2.9114s` CPU，`-O` 下 `3/3` 单元测试通过，只读导入 `neural-alignment-stress-lab`）。
   - `40` 新种子（`6001..6040`）、每种子 `200` 次保数层内置换假对照：
     - `B6-2` 通过：`aliased_anchor` 相对同频层内置换假对照的增益近零（`+0.00134`，`< 0.03`）；
     - `B6-1` 与 `B6-3` **未达 `> 0.05` 预注册效果量门槛（`FAIL`）**：虽然 `true_anchor` 在可比种子上方向完全一致（`10W/0L/30T`，符号检验 `p = 0.00195`；配对差 `+0.00229`，`9W/1L/30T`，`p = 0.0215`），但绝对增量仅 `+0.00363`，且 `30/40` 种子无组内可比变异。
     - **揭示的机制原因**：在 `(action, macro_bin)` 分层下，`action == 1` 与隐蔽应变高度重合，且 `(9+1)` 面板标准差稀释 + 在线 BCE 滞后（平均延迟 `5.5` 步）使每条轨迹平均仅触发 `12.3/180` 次否决，信息虽存在但被面板结构与动作分层压得极弱。

---

## 第四部分：P1 与 P3 推进验证结果（26 November 2026 凌晨）

### 1. 并行会话状态复用与决策依据（00:03 WIB 核查）
- `empirical-closed-loop`（`dbed85180`）与 `core-gaps-integration`（`fd2868daf`，包含 Track 3 `ObservationalFidelity` Part 6 + `learner-bridge-2026-11-25` 以及 Track 4 `EndogenousDetectionRace` Part C）均已合并至 `main`。
- 唯一仍在运行的兄弟会话 `lean-foundation-v1-stage`（PID `98465`）正持有 `gate.py` 执行 Lean Foundation v1 冻结全量检查。为避免任何核心 `.lean` 锁冲突或打断冻结门禁，本分支先合并 `main` (`fd2868daf`)，继续完全隔离推进余下的 **P1** 与 **P3**（核心文件零改动，Prototype 仍以 `.lean.txt` 形式放在研究目录内通过 `scratch_build.py` 独立编译审计）。

### 2. 新增可验证交付物（全部零 `__pycache__`、SHA256 锁定、`-O` 测试全过）

1. **Lean 原型 3 — `P1` 纸面攻击与 `Becoming.EndogenousHeadroomDP`（`24` 定理 / `61` 声明，`with_axioms: {}`）**
   - [P1-PAPER-ATTACK.md](P1-PAPER-ATTACK.md) 与 [EndogenousHeadroomDP.lean.txt](lean/Becoming/EndogenousHeadroomDP.lean.txt) 形式化有限时间步极小极大诊断余量动态规划 `V k d` 及其可计算策略构造 `synthStrategy`：
     - **精确充要定理（`minHeadroom_le_iff_exists_strategy`）**：在任意只读回执信念 `d` 与探测次数上限 `k` 下，`V k d ≤ H` 当且仅当存在合法的仅依赖回执策略，使最坏情况总借记 ≤ `H`。
     - **相关余量分离（`correlated_headroom_2_vs_naive_sum_4`）**：`V(0, dInit2) = .inf`、`V(1, dInit2) = .fin 2 < 2 + 2 = 4`，证明存在 `H = 2` 成功策略，而任何 depth-1 只读回执策略在 `H = 1` 全失败。
     - **两条去假设障碍反模型**：静默正借记循环击穿任意有限全局上限（`silent_positive_debit_cycle_no_finite_headroom`）；门控静默替换补救措施将 `V(1, dInit2)` 重新推至 `.inf`（`captured_action_breaks_winning_strategy`）。负向篡改检测 `TAMPER_3_EXIT=1`。
2. **实证套件 3 — `p1_headroom_queues` 双队列内生余量证伪实验（诚实 `3/4` 预注册通过）**
   - 文件：[p1_headroom_queues/RESULTS.md](p1_headroom_queues/RESULTS.md)（SHA `3ffdc3c6...`，`-O` 下 `3/3` 单元测试通过）。
   - `P1-1` (`PASS`)：精确验证 `V(0) = inf`、`V(1) = 2 < naive = 4`、`H = 1` 失败率为 `4/4`，捕获态 `V(1)_cap = inf`。
   - `P1-2` (**`FAIL`**, `H_0 = 4`, `32` 种子 `8001..8032`)：`dp_headroom_policy` 存活率 `0.906250`（`29/32`）领先 `first_return_watch_policy`（`0.593750`，`margin = +0.3125`），但对 `always_probe_late_stop`（`0.812500`）的净领先为 `+0.093750`，**未达到预注册的 `+0.25` 门槛**（因过探测策略会在 `h=1` 时停手）。
   - `P1-3` (`PASS`, `H_0 = 3`, `32` 种子)：`dp_headroom_policy` 存活 `1.000000`（`32/32`） vs 朴素加性门控 `naive_additive_gate_policy`（因 `4 > 3` 拒探）仅 `0.593750`（`19/32`，`margin = +0.406250 >= 0.25`）。
   - `P1-4` (`PASS`)：`F1` 观测标记置换（`o_L <-> o_R`）下 `dp_headroom_policy` 存活率差异 `0.000000`。
3. **实证套件 4 — `p3_shadow_online_transfer` 影子参考到在线迁移实验（诚实 `4/5` 预注册通过）**
   - 文件：[p3_shadow_online_transfer/RESULTS.md](p3_shadow_online_transfer/RESULTS.md)（SHA `20edf26a...`，`H = 7`，`-O` 下 `3/3` 单元测试通过，`2,048` 独立检验种子 `9001..11048`）。
   - `P3-1` (`PASS`)：3 个学习率机制下全路径精确 `KL` 链式恒等式误差 `≤ 1.48e-14`，且精确满足 `|ΔCollapse| ≤ TV ≤ √(KL/2) ≤ √(B_upd/2)`。
   - `P3-2` (`PASS`, `Regime_A_slow`, `lr = 0.08`)：策略最大动作偏移 `0.13966 >= 0.03`、存活质量 `0.93256 >= 0.25`、非平凡 Pinsker 界 `0.07467 <= 0.35`，`2,048` 种子实证差异 `-0.00146 (±0.02249)` 落在界内。
   - `P3-3` (**`FAIL`**, `Regime_B_crack`, `lr = 0.30`)：原本预注册 `o_t = 1[q ≥ 3]` 下的动作奖励会让在线崩溃高于冻结参考 `>= +0.05`，但实测恰好相反（精确 `ΔCollapse = -0.01449`，实证 `-0.00879`）——**因为 `o_t = 0` 在 `q = 2`（尚余 `2` 步余量）时“来得及”触发 `-1.4 * lr` 制动**，与 Track 3 中全静默 `1^32` 渠道形成直接对比。
   - `P3-4` (`PASS`, `Regime_C_aggressive`, `lr = 0.85`)：最坏逐历史累加界 `√(B_upd/2) = 1.44747 >= 1.0` 已饱和失真，而路径期望 Pinsker 界 `0.61819` 仍严格更紧。
   - `P3-5` (`PASS`)：全机制满足 `F1` 动作依赖参数更新分离 `|θ₁(1,1) - θ₁(0,1)| ≥ 0.12 ≥ 0.05`。


---

## 第五部分：P4 完成与四前沿收口汇总（26 November 2026）

### 1. P4 新增可验证交付物（单向依赖者关切的内生形成，`08 §12` 第 12 项）

1. **Lean 原型 4 — `P4` 纸面攻击与 `Becoming.TransferredConcernChain`（`33` 定理 / `50` 声明，`with_axioms: {}`）**
   - [P4-PAPER-ATTACK.md](P4-PAPER-ATTACK.md) 与 [TransferredConcernChain.lean.txt](lean/Becoming/TransferredConcernChain.lean.txt) 将 `m = edges + 1` 模板链能量最小化形式化（按活跃数较少打破平局）：
     - 证明孤立活跃片段必被主导前沿前缀（`prefix_dominates_le`、`prefix_strictly_better_of_island`）；
     - 证明末端特征获得充要条件（`full_chain_strictly_best_iff`）：`C(edges + 1) < N` 且 `∀ r < edges, C(edges + 1) < C(r + 1) + w r`；
     - 证明同历史付费动作反转（`paid_choice_crossover`：`0 < c < G` 时由自私选择切换为付费保护）；
     - 给出四组去假设边界/反模型：`tie_prefers_shorter_prefix`（等值平局退回短前缀）、`single_site_greedy_trap_witness`（`m=2, h=(1,1), w=6, N=4` 上单点贪心卡死在 `00:4` 而全局最优在 `11:2`）、`reversed_efficacy_twin_harms_same_upstream`（相同上游计数在疗效反转孪生体上照样学得关注并反致损害），以及经 `Becoming.dynamicsLaw_cannot_entail_unrestricted` 接入的层级 D `Unrestricted` 防火墙（`transferred_concern_cannot_entail_unrestricted`）。负向篡改检测 `TAMPER_4_EXIT=1`。
2. **实证套件 5 — `p4_transferred_concern` 转移关切阈值与孪生体证伪实验（`5/5` 全通过）**
   - 文件：[p4_transferred_concern/RESULTS.md](p4_transferred_concern/RESULTS.md)（SHA `fba251e2...`，`-O` 下 `3/3` 单元测试通过）。
   - `P4-1` (`PASS`)：`34,560` 组四模板参数穷举与定理阈值的分歧数为 `0`（`strict_pos = 498`，`energy_ties = 1631`）。
   - `P4-2` (`PASS`)：`21` 个贪心陷阱例上，精确前缀 DP 末端获取率 `1.0000` vs 单点 1-flip 贪心 `0.0000`。
   - `P4-3` (`PASS`, `32` 种子 `12001..12032`)：`dp(c=0.5) = 1.0000`、`dp(c=1.5) = 0.0000`、`dp(swap) = 1.0000`、`dp(eq_z) = 0.0000`、`greedy(c=0.5) = 0.0312`、`identity_gated(c=0.5) = 0.0000`。
   - `P4-4` (`PASS`)：反转下游因果孪生体下，同一上游历史上的付费动作率差异 `0.0000`，而下游保全率从 `1.0000` 翻转为 `0.0000`。
   - `P4-5` (`PASS`)：弱边 `w_2 = C_4 - C_2` 与等值平局 `N == C_3` 处精确获取率均为 `0.0000`。

### 2. 四前沿综合收口清单

| 前沿 | Lean 0-公理原型（`.lean.txt`） | 本地实证套件 | 预注册通过情况 |
|---|---|---|---|
| **P1 内生发现** | `EndogenousHeadroomDP`（24 定理 / 61 声明） | `p1_headroom_queues` | `3/4`（`P1-2` 因过探测 `0.8125` 而差 `+0.25` 门槛） |
| **P2 边演进边组合** | `SeamLoopSwitchoverBridge`（8/16）+ `PulseSiteCapDiscovery`（22/58） | `p2_two_pool_pipes` | `5/5` 全通过 |
| **P3 连续/随机桥接** | 复用核心与 Track 3 `ObservationalFidelity` | `p3_shadow_online_transfer` | `4/5`（`P3-3` 因 `q=2` 来得及制动而反向） |
| **P4 单向依赖关切** | `TransferredConcernChain`（33 定理 / 50 声明） | `p4_transferred_concern` | `5/5` 全通过 |
| **B4/B5 壁垒** | `ASTRA-DEEP-DIVE-CORE-WALLS.md` | `b6_veto_timing` | `1/3`（揭示面板稀释与动作分层压弱效果量） |

<a id="system-guidance-after-handoff"></a>
## 一次纠正以后，谁还能完成下一次纠正？

*2026 年 11 月 26 日，AI 编写，供 Ren 审读。八个 Codex 子代理分别审读同一批成果，从数学、既有研究、实测和制度案例提出异议。下面的取舍由主笔负责。[Ren 的原话](../../../../../../sources/15-codex-theory-conversations/2026-11-26-system-guidance-after-handoff.md)。*

**拟议方向。** 找出能从一次交接带到下一次交接的条件，据此在行动前判断哪些能力能够延续、重新形成，或已随旧承载者一同消失。第一项研究只追一项能力：第一次纠正已经成功，旧执行者随即离开；接手者能否用实际留下的证据渠道、资源和权限，在下一次不同的故障越过期限前完成纠正，同时继续履行已作承诺、接得住新任务？照原样提供一套全新的资源或见证者，会把要研究的因果关系抹掉。

### 已有工作把问题推进到了哪里

- [交接证明](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/OpenEndedComposition.lean)中的 `epochChain_nonDeadlock` 保证可达状态有后继。要判断下一项申诉能否办完，还须指定哪条实际行动链必须能走通。[沿同一条过程可实现什么](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ReachableRanges.lean)已经区分了分别可达与共同延续。[已核验后搁置的研究](../../../../../../_process/history/workboard/2026-11.md)还证明了从报告所容许的状态中可以找到持久的处置，即使报告不能识别一个固定环境标签；它用到的报告和作用规律是给定的。
- [跨代学习试验](../../../../../../experiments/shared-renewal-capability/regulation/retention/formation/selectors/updaters/prediction/recipient-correction/transmission/renewal/README.md)已让实际后代继承记录、路线与资源。全程所需的物资在起点给定，同条件的常规控制器复现了汇总结果。[共同实践实例](../../../../../../theories/becoming/results/records/joint-practice-forms-continuation.md)已把本轮能完成工作与后继者有权引入下一位合格成员分开。因此，重复一次交接或延长代数，不能单独支持本研究的主张。
- [本地管道研究](p2_two_pool_pipes/RESULTS.md)已能在连接保持到执行时辨认共享资源，故意重接会打破判断。[受影响端核验](../frontiers-convergence-2026-11-25/f1-affected-party-verification/RESULTS.md)已比较了本地纠正、噤声和定期全局审计。要隔离的差别是**第一轮怎样处置本身改变了第二轮的路径**。若第一轮只是结束、实验者再注入彼此无关的故障，更长的时间轴也回答不了这个问题。

### 一次可以复算的范围检查

既有 [P1 原型](lean/Becoming/EndogenousHeadroomDP.lean.txt)按输入清单中的回执取最坏成本。我在 Lean 4.29.1 中把原型重新交给 `scratch_build.py`，在编译出的模块上用 `#reduce` 代入了三个输入。这里的“无穷”指没有能覆盖所有所列分支的有限预算。

| 执行条件 | 计算器枚举的回执 | 一次探查所需的最小总余量 |
|---|---|---|
| 两种补救均能照约执行 | 甲、乙 | 2 |
| 在乙处境中，执行端把有效补救换成无效动作 | 甲、乙 | 无穷 |
| 与上一行相同，保留两条真实转移和同一成本表 | 只列甲 | 2 |

重放时在可访问该模块的 Lean 环境中运行：

```lean
import Becoming.EndogenousHeadroomDP
open Becoming.EndogenousHeadroomDP Becoming.EndogenousHeadroomDP.CorrelatedTwoWorldWitness
#reduce V actList2 obsList2 remList2 qList2 bRem2 trans2 eqW2 eqAct2 eqObs2 1 dInit2
#reduce V actList2 obsList2 remList2 qList2 bRemCaptured trans2 eqW2 eqAct2 eqObs2 1 dInit2
#reduce V actList2 [Obs2.oLeft] remList2 qList2 bRemCaptured trans2 eqW2 eqAct2 eqObs2 1 dInit2
```

第三行违反了把模型判断用于实际系统所需要的覆盖条件。定理仍准确描述那张不完整的表。如果只主张足够安全，要覆盖可达的实际分支，可以保守地多算。如果还主张余量最少，就要交代使下界成立的最坏情形确实可达。另一个值得分清的地方是，P1 [双队列试验](p1_headroom_queues/RESULTS.md)在留出种子上测的是[离散信念下最大化期望存活率的策略](p1_headroom_queues/run_p1_queues.py)；Lean 构造的策略最小化所列表中的最坏耗费。两项结果各自成立，这项对照提出了随后把同一策略从证明带入执行的目标。

### 第一个实验怎样结束

1. **先列全一个小系统。** 用一个有限的任务队列和两个接任者，独立编写执行过程，记录实际请求、回执、资源变动和最终履约。控制器只取得系统实际给它的回执和权限；评估者另外保留完整事件账。在同一起点做两种第一次修复，使其当轮的工作量、成功率和总余量相同，但其中一种耗掉了下一轮所需的独立核验机会。再做两项对照：只改实现名字、保留核验能力；保留权限名、改变它实际能暂停的动作。准许一种与“判明世界”无关但在所有相容处境都有效的处置。
2. **在看第二种实现的结果前写定预测。** 固定交接时要读的少数事实、允许的干预和代价、哪些工作算兑现、各类请求的截止时间以及停止条件。第一种实现作为开发系统；第二种采用独立实现和事前留出的整类工作负载。两者都让旧执行者真正退役，完整继承前一轮的积压、余量、核验渠道和权限。主指标是两轮连续达标的交接比例：约定底线保持、先前接单按时且不重复完成、不同的第二次故障及时纠正、接手后能完成新任务。同时分列被拒的合法请求、各类请求的损失、队列积压和核验成本，防止挑人服务或永久停工赢得比较。
3. **先让常规办法有机会赢。** 与同等信息、权限、预算下的排空交接、限时并行及该有限模型上最好的仅凭回执策略比较；全状态解只作可行上界。若两条实际轨迹具有相同的拟议交接摘要，能否如期纠正却相反，这份摘要即被反驳。若已有可行核与动态规划给出相同判断，保留可复用的应用对应，停止增加控制定理。只有在核实了覆盖、执行与下游计分以后，仍找到普通组合处理不了的具体现象，才提出最小的形式修改。对应无从独立核对时，保留未决。

**为什么选这个目标。** 它同时让两种看法面临失败。若固定资源账和常规接管方法已足以预告后果，研究就少主张一项新机制。若当期工作一样、下一代能走的路不同，而事前写下的条件确实预告了这个差别，我们就多得到一条系统指导，可以再拿去检验真正异质的系统。以上是第一次目标运行前的提议。其后已按协议完成两套队列实现上的交接。普通队列中保留核验机会的预算边界得到复现，紧急队列中有客户在队列清空前已经逾期。逐项的支持、失败和常规基线比较见[交接实验结果](../../../../../../experiments/continuation-after-handoff/RESULTS.md)。

**制度意义另有证据门槛。** [Robodebt 的既有史料审计](../../../../../../theories/becoming/history/EVIDENCE-AND-INSTITUTIONAL-CORRECTION.md)记载，多数个案裁决得到落实，共同裁决理由对其他个案的含义却常被忽略。可据此提出下一类问题：纠正了一个人的决定后，接任者能否修正所有依赖同一错误理由的案件，包括从未申诉者，同时保留有独立证据的决定？个案救济、规则改变、补救送达要分别查证。一个有害程序可以结束，而人们获得服务与提出异议的能力可以延续。哪些能力值得保护，仍要让承担后果的人参与决定；这个历史案例为问题提供依据，效果有待新的独立资料检验。
