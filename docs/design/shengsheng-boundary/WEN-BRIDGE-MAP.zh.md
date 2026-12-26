# 《文》↔ `ShengshengBoundary` 逐定理映射、古典《文》草案与合一判据

> **定日映射快照（`2026-12-17`，路径冻结、正文存史）：** 本页保存 `2026-12-17` 时点《文》与 `ShengshengBoundary` 的逐定理映射分析。现役《文》入口、核心规格、Wave 7 引擎与实时桥接台账请见 [`wen/README.md`](../../../wen/README.md)、[`wen/bridges/README.md`](../../../wen/bridges/README.md)、[`WEN-CORE-SPEC-V1.zh.md`](../wen-unification/WEN-CORE-SPEC-V1.zh.md) 与 [`DONG-AND-SHUO-ENGINE.zh.md`](../wen-unification/DONG-AND-SHUO-ENGINE.zh.md)（古典桥实时记录以 [`wen/spec/bridges_ledger.json`](../../../wen/spec/bridges_ledger.json) 为准，后续已增补覆盖 `stable_list.json` 全部稳定律；通用 `.gwen` 桥另见 [`general_bridges_ledger.json`](../../../wen/bridges/general/general_bridges_ledger.json)）。
>
> **原基线与范围**：基于 [`CORE-ARCHITECTURE.zh.md`](CORE-ARCHITECTURE.zh.md)（v2.0，`2026-12-17`）、[`wen/bridges/README.md`](../../../wen/bridges/README.md)、[`wen/bridges/stable_list.json`](../../../wen/bridges/stable_list.json)、[`wen/proofs/RepairFromWen.lean`](../../../wen/proofs/RepairFromWen.lean)、[`wen/spec/statement_fidelity_ledger.json`](../../../wen/spec/statement_fidelity_ledger.json)、[`wen/spec/exec_noop_ledger.json`](../../../wen/spec/exec_noop_ledger.json) 与原生语料 [`wen/wen-native/*.wenz`](../../../wen/wen-native/01_c1_four_laws.wenz) / [`wen/bridges/export/NativeCorpus.lean`](../../../wen/bridges/export/NativeCorpus.lean)。  
> **写作时台账快照（`2026-12-17` 核实口径，非现行总数）**：[`wen/spec/bridges_ledger.json`](../../../wen/spec/bridges_ledger.json) 当时含 **27 条已验证桥记录**（9 条 `(b)` 等价句、18 条 `(c)` 实例/弱化），覆盖 [`stable_list.json`](../../../wen/bridges/stable_list.json) **23 条稳定律中的 20 条**（`Persistence.gfpFixed` 由 `大极展|gfp_unfold` 与 `大极敛|gfp_fold` 两条 `(c)` 弱化覆盖，共 21 条；另有 6 条中心与有限日志边界桥在稳定清单之外）；其余 3 条为 `native_counterpart`（`Boundaries.ParamIndep.notEntails`、`Openness.Unfolds.neverReturns`、`CausalCompression.minimalCausalQuotientUniversal`）。`NativeCorpus.lean` 导出 **488 个命名锥**（`WenCone.<law>`），覆盖 539 条纯律（其中 51 条内嵌于 `WenCone.tier5_emergence_master`）。

---

## 1. 六大 `ShengshengBoundary` 定理族对现有纯《文》律的逐项映射

按任务约定将每项子结论分为三类：
- **`(a)` 直接覆盖**：`wen/wen-native/*.wenz` 已有直接对应纯律且已在 `NativeCorpus.lean` 导出（标明 `.wenz` 路径、行号、`中文|english`、以及现有桥的 `(b)/(c)` 关系）。
- **`(b)` 组合可推**：现有已导出《文》律 + `Dao.Core` 定义（如 [`RepairFromWen.lean`](../../../wen/proofs/RepairFromWen.lean) 模式）可直接组合推出，无需向核新增公理或重造证明内核。
- **`(c)` 原语缺失**：古典《文》当前语料（或表层语法）中确实缺失，逐项指明缺失的精确原语。

### 1.1 总览表

| `ShengshengBoundary` 定理族 | `(a)` 直接覆盖的纯《文》律 | `(b)` 组合可推部分 | `(c)` 缺失原语 |
|---|---|---|---|
| **1. `freeForeverIffAllDepths`**（§2.3 保菜单自由塔） | `大极展`/`大极敛`/`后不动入极`/`存核即极`/`存核即证`/`合核观`/`合活观判`/`局精判`/`投精判` | 给定 `K_Z` 后的 `F_∞^obs ↔ ∀ k, F_k^obs` 共归纳展开 | `Handoff.Range`/`observed`（`Common`/`after`）、冻结菜单 $O_X$、保菜单深度塔 $F_k^{\mathrm{obs}}$ 与物理上界 |
| **2. `persistentCompatibilityIff`**（§2.4 动态持久兼容域 $W_R$） | `大极展`/`大极敛`/`后不动入极`/`闭蕴入极`/`存核即极`/`存核即证`/`双钟`/`池核判` | $W_R \iff \exists$ 无阻塞 $R$-闭许可区域 `Perm`、$W_R \subseteq V^{\mathrm{obs}}$ | `LandedCatch` 渔业模型（`brood`/`catchCount`/`Healthy`）、$V^{\mathrm{obs}} \setminus W_R$ 具体见证、不可重置截止期 $H_b^{\mathrm{due}}$ |
| **3. `rectangularCompatibilityIff`**（§2.4 去中心化矩形兼容） | `读出判`/`精摘判`/`合镜复基`/`框足交换`/`环对耗存`（仅单窗或双体零件） | 固定投影 $q_i$ 下的单向纤维一致性分解 | 多主体依赖动作配置 `Profile A`、矩形包 $\operatorname{Rect}_q(R \cup D)$、无阻塞分散许可族 $D$（`factorIff`） |
| **4. `eventualLossIffWriteClosure`**（§3.1–3.2 因果漩涡与 `AirGapCut` 对偶） | `闭蕴破证`（用于不可自修闭证墙）；旁系：`逾一逃逸`/`小增益存`/`小增益界`/`框足交换`/`写隔属迁` | `noCutImpliesSelfRefitClosureWall`（`闭蕴破证`直接特例）；`AirGapCut → ¬ WriteClosure`（由 `闭守迹` 沿逆边归约） | `WriteGraph`、`WriteReach`、`WriteClosure`、`AirGapCut`；通道负担单调/归因/进展三假设与 `L_0 = ∅` 匹配 `E = ∅` 反事实真漩涡充要刻画 |
| **5. `voluntaryRepairKeepsFloorReachesCut`**（§3.2 自愿有界恢复与持久拓界） | `双钟`（`敞未来` `AG EF`）、`锚耦存而无锚剥`、`人机三难`、`草纸升深`、`解压复分` | 确定性或全后继提升下的有界步可达性（`动幂`/`幂成迹` + `闭蕴入极`） | 承受者独立目标能力集 $\mathcal{R}_b(X, e)$、`Voluntary(X,a)` 与无惩罚拒绝反事实契约、$B_n$ 与 `AirGapCut` 防再捕获联合见证 |
| **6. `uniformStoppingIff`**（§3.3 公平匹配信息—产出—储备分离 & S2） | **S2 完全覆盖**：`全序破交`（`(b)` 桥）、`全安即嵌`（`(b)` 桥）、`标量压平灭声`；另有 `余地至低`/`优缺判` | $\Longrightarrow$ 方向前史一致阻塞（`前缀闭` + `闭蕴破证` + `数判分`/`逾传`） | `LandedCatch` 守恒律 $k + s = B - 3$、`StopsAt`/`PerfectRecall` 一致停机策略 $\pi$ 与 $k^*(w)$、$k^*_{\mathrm{fine}} - k^*_{\mathrm{coarse}} = s^*_{\mathrm{coarse}} - s^*_{\mathrm{fine}}$、冲击代价 $k_0^* - k_d^*$ |

---

### 1.2 六族逐定理细表

#### 族 1：`freeForeverIffAllDepths`（上半部 §2.3）
1. **不动点展开与核等价底座** — **`(a)` 直接覆盖**：
   - [`01_c1_four_laws.wenz`](../../../wen/wen-native/01_c1_four_laws.wenz#L1135-L1156)：`大极展|gfp_unfold`（`WenCone.gfp_unfold`，[`GfpFixed.lean`](../../../wen/bridges/GfpFixed.lean) 等级 `(c)` 弱化）、`大极敛|gfp_fold`（`WenCone.gfp_fold`，[`GfpFixed.lean`](../../../wen/bridges/GfpFixed.lean) 等级 `(c)` 弱化）；`后不动入极|gfp_coind`（L1126，收入 `WenCone.tier5_emergence_master`）。
   - [`01_c1_four_laws.wenz`](../../../wen/wen-native/01_c1_four_laws.wenz#L1578-L1726)：`存核即极|kernel_iff_gfp_rel`（`WenCone.kernel_iff_gfp_rel`，[`KernelIffGfpRel.lean`](../../../wen/bridges/KernelIffGfpRel.lean) 等级 `(c)` 实例）、`存核即证|kernel_iff_cert`（`WenCone.kernel_iff_cert`，[`KernelIffCert.lean`](../../../wen/bridges/KernelIffCert.lean) 等级 `(c)` 实例）。
   - [`01_c1_four_laws.wenz`](../../../wen/wen-native/01_c1_four_laws.wenz#L1005-L1067)：`投精判|projection_exact_iff`（[`ProjectionExactIff.lean`](../../../wen/bridges/ProjectionExactIff.lean) `(c)`）、`局精判|local_exact_iff_trace_exact`（[`LocalExactIffTraceExact.lean`](../../../wen/bridges/LocalExactIffTraceExact.lean) `(c)`）；[`01_c1_four_laws.wenz`](../../../wen/wen-native/01_c1_four_laws.wenz#L1745) 另有 `观动|observed_process`、L2006 `合核观|joint_kernel_iff_observed_kernel`、L2236 `合活观判|joint_live_iff_observed_live`。
2. **`F_∞^obs(X) ↔ ∀ k, F_k^obs(X)`** — **`(b)` 组合可推**：
   - 将 [`GfpFixed.daoFromWenPair`](../../../wen/bridges/GfpFixed.lean)（来自 `大极展`/`大极敛`）与 [`00_c0_bootstrap.wenz`](../../../wen/wen-native/00_c0_bootstrap.wenz#L190) `数归|Nat.rec` 组合到已定义的保菜单单调算子 $Z \mapsto (X \mapsto V^{\mathrm{obs}}(X) \land \forall a,\, O_X(a) \to K_Z(X, a))$ 上即可直接导出；在纯 `.wenz` 语法里亦完全无需新增核公理。
3. **非空信息单元 `Range`、冻结常规菜单 $O_X$、以及 `F_k^obs(X) → ∀ s ∈ X, F_k^phys(s)`** — **`(c)` 原语缺失**：
   - 缺失原语：`Dao.Core.Handoff.Range`（非空占用集合 `mem : S → Prop` + `witness : ∃ s, mem s`）、`Handoff.Channel` / `Handoff.Common` / `Handoff.after` / `Handoff.observed`、以及在求交前冻结的常规使能动作集 $O_X(a) := \exists s \in X,\ \operatorname{OrdinaryEnabled}(s, a)$（纯《文》现有 `切片族|SliceFamily`、`境算|SitOp`、`三元|Triple` 与 `观动|observed_process`，均未建模带非空见证的 `Range S` 转移）。

#### 族 2：`persistentCompatibilityIff`（上半部 §2.4）
1. **最大后不动点证书框架** — **`(a)` 直接覆盖**：
   - `大极展|gfp_unfold`、`大极敛|gfp_fold`、`后不动入极|gfp_coind`、`闭蕴入极|closed_implies_gfp`（[`01_c1_four_laws.wenz`](../../../wen/wen-native/01_c1_four_laws.wenz#L1126-L1204)）、`存核即极|kernel_iff_gfp_rel`、`存核即证|kernel_iff_cert`（L1578–L1726）。
   - 结构比较：[`01_c1_four_laws.wenz`](../../../wen/wen-native/01_c1_four_laws.wenz#L1183) 的 `守框算|guardBoxOp` 仅含 `guard x ∧ Box R K x`，**缺少** $W_R$ 中的无阻塞存在分支 `∃ a, K_Z(X, a)` 与权利覆盖分支 `∀ a, R(X, a) → K_Z(X, a)`（也不同于 $V^{\mathrm{obs}}$ 的算子 $\Phi_\emptyset(Z)(X) := H^\#(X) \land \exists a,\, K_Z(X, a)$）；`W_R` 是带动作与权利约束的实质性推广。
   - 相近分离实例（非 `LandedCatch`）：[`02_c2_emergence_and_genesis.wenz`](../../../wen/wen-native/02_c2_emergence_and_genesis.wenz#L1481-L1585) `池核判|pool_kernel_iff` / `池身判|pool_body_iff` / `池层|pool_levels`（五态池分离 `ViabilityKernel` 与 `JointKernel`）；[`03_c3_compression_and_iso.wenz`](../../../wen/wen-native/03_c3_compression_and_iso.wenz#L3022) `双钟|monitor_plant_early_saves_vs_blind_collapse`。
2. **`persistentCompatibilityIff` 抽象等价（$W_R(X) \iff \exists$ 含 $X$ 且配备无阻塞 `Perm` 的区域）与 $W_R \subseteq V^{\mathrm{obs}}$** — **`(b)` 组合可推**：
   - $W_R$ 即 [`Dao.Core.Persistence.Gfp`](../../../formal/Dao/Core/Kernel/Fixpoint.lean) 作用在单调算子 $\Phi_R(Z)(X) := H^\#(X) \land (\exists a,\, K_Z(X, a)) \land (\forall a,\, R(X, a) \to K_Z(X, a))$ 上；其“无阻塞 `Perm` 区域存在性”由 `大极展`/`大极敛`（`GfpFixed.daoFromWenPair`）与令 `Perm(Y, a) := W_R(Y) ∧ K_{W_R}(Y, a)`（反之 `Q(Y) := ∃ a, Perm(Y, a)`）组合得证，$W_R \subseteq V^{\mathrm{obs}}$ 则由忘却 `∀ a, R → ...` 分支后对 $\Phi_\emptyset(Z)(X) := H^\#(X) \land (\exists a,\, K_Z(X, a))$ 使用 `Persistence.gfpMono` 得到。
3. **`LandedCatch` 中 $V^{\mathrm{obs}} \setminus W_R$ 见证与不可重置截止期 $H_b^{\mathrm{due}}$** — **`(c)` 原语缺失**：
   - 缺失原语：`Dao.Core.LandedCatch` 渔业归纳态与步骤（`State := fishing | moored`、`Act := haul | close | idle`、`brood`/`catchCount`/`ledger`/`Healthy`）及带不可静默重置触发时刻 $d_b$ 的履行义务 $H_b^{\mathrm{due}}(s) := \operatorname{Discharged}_b(s) \lor (\operatorname{Outstanding}_b(s) \land \operatorname{clock}(s) < d_b)$（配 `clock` 严格前进与未履行时 $d_b$ 不增的转移有效律）。

#### 族 3：`rectangularCompatibilityIff`（上半部 §2.4）
1. **单视角纤维分解与双通道写隔离零件** — **`(a)` 直接覆盖（仅局部零件）**：
   - [`01_c1_four_laws.wenz`](../../../wen/wen-native/01_c1_four_laws.wenz#L737-L832)：`读出判|reads_off_iff_fibers`（[`ReadsOffIffFibers.lean`](../../../wen/bridges/ReadsOffIffFibers.lean) `(b)`）、`精摘判|exact_summary_iff_fibers`（[`ExactSummaryIffFibers.lean`](../../../wen/bridges/ExactSummaryIffFibers.lean) `(b)`）。
   - [`02_c2_emergence_and_genesis.wenz`](../../../wen/wen-native/02_c2_emergence_and_genesis.wenz#L720)：`合镜复基|joint_mirror_restores_shared_base`（`WenCone.joint_mirror_restores_shared_base`）；[`04_c4_complete_tree.wenz`](../../../wen/wen-native/04_c4_complete_tree.wenz#L196)：`框足交换|framed_disjoint_footprints_commute`（`WenCone.framed_disjoint_footprints_commute`）；[`01_c1_four_laws.wenz`](../../../wen/wen-native/01_c1_four_laws.wenz#L1505)：`环对耗存|cyclic_pair_dissipative_invariant`（`WenCone.cyclic_pair_dissipative_invariant`）。
2. **乘积许可蕴含矩形闭包 $\operatorname{Rect}_q$ 的单向一致性归约** — **`(b)` 组合可推**：
   - 在固定投影族 $q = (q_i)$ 下，若每主体许可 $P_i(q_i(h), a_i)$ 在联合动作内，则因每维只读 $q_i(h)$ 与 $a_i$，沿纤维相等代换（`同延` + `读出判` 思路）可推出乘积对矩形闭包算子 $\operatorname{Rect}_q$ 封闭。
3. **无阻塞去中心化乘积充要等价 $\exists D,\ (\forall h\,\exists a\, D(h,a)) \land \operatorname{Rect}_q(R \cup D) \subseteq J$（含 `factorIff`）** — **`(c)` 原语缺失**：
   - 缺失原语：多主体依赖函数配置 `(全 ([i : I]) (A i))`、矩形闭包算子 $\operatorname{Rect}_q(R)(h, a) := \forall i,\, \exists h' a',\, R(h', a') \land q_i(h') = q_i(h) \land a'_i = a_i$、以及排除空乘积真空解的非阻塞扩展见证 $D$（$\forall h\,\exists a,\, D(h, a)$）。注：`.wenz` 核心语法原生支持依赖积 `(全 ([i : I]) (A i))`，但无括号古典皮 [`CLASSICAL.md`](../../../history/wen-legacy-archive-20261226/crates/daoli-wen-skin-legacy/CLASSICAL.md#L181-L236) 的箭头缩写 `自…至…之映` 仅覆盖非依赖箭头，依赖配置需用 `凡甲属乙，…`（C2）书写。

#### 族 4：`eventualLossIffWriteClosure`（下半部 §3.1 & §3.2）
1. **闭证被反例击破之核与有限步写隔离 / 增益旁系** — **`(a)` 部分覆盖（含底层墙，不含图闭包充要对偶）**：
   - [`01_c1_four_laws.wenz`](../../../wen/wen-native/01_c1_four_laws.wenz#L144)：`闭蕴破证|agree_refutes_closed_cert`（`WenCone.agree_refutes_closed_cert`，[`AgreeRefutesClosedCert.lean`](../../../wen/bridges/AgreeRefutesClosedCert.lean) `(b)`）——直接支撑 `Observation.noCutImpliesSelfRefitClosureWall`。
   - [`04_c4_complete_tree.wenz`](../../../wen/wen-native/04_c4_complete_tree.wenz#L77-L286)：`小增益存|cyclic_small_gain_bounded`、`逾一逃逸|cyclic_gain_gt_one_escapes`、`小增益界|discrete_small_gain_uniform_bound`、`框足交换|framed_disjoint_footprints_commute`（均为 2-节点特殊动力学或 1-步无跨写交换，非任意有向图 `WriteClosure`）。
   - [`01_c1_four_laws.wenz`](../../../wen/wen-native/01_c1_four_laws.wenz#L1596-L1608) `关闭包|rel_closure` 与 `闭包即迹|closure_step_iff_reach`、[`01_c1_four_laws.wenz`](../../../wen/wen-native/01_c1_four_laws.wenz#L2564) `模步写隔|modular_step_write_isolated`、[`01_c1_four_laws.wenz`](../../../wen/wen-native/01_c1_four_laws.wenz#L4257) `写隔属迁|write_isolated_shu_transfers_closed`。
2. **`noCutImpliesSelfRefitClosureWall` 与 `airgapCutPreservesExternalPassthrough`** — **`(b)` 组合可推**：
   - `Observation.noCutImpliesSelfRefitClosureWall`（[`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean#L778-L788)）本身就是 `agreeRefutesClosedCert`（即已桥接的 `闭蕴破证`）在 `Agree a b := ∀ v, WriteClosure G policyWrite v → readNode a v = readNode b v` 上的直接应用；`AirGapCut → ¬ WriteClosure` 亦直接是沿逆边用 [`01_c1_four_laws.wenz`](../../../wen/wen-native/01_c1_four_laws.wenz#L58) `闭守迹|closed_implies_reach_invariant`（在 `WriteReach` 归约上做归纳）。
3. **`WriteGraph` / `WriteReach` / `WriteClosure` / `AirGapCut` 与通道负担漩涡形成/对偶充要定理** — **`(c)` 原语缺失**：
   - 缺失原语：[`Dao.Core.Observation` §6](../../../formal/Dao/Core/Kernel/Observation.lean#L709-L788) 的整组写传播图构造（`WriteGraph`、`WriteReach`、`WriteClosure`、`AirGapCut`）均未进入 `wen/wen-native/*.wenz`；且 `x_j(t)` 的三条一般操作假设（单调、因果归因、持续压力进展）与 `(∃ t, L_t(j)) ↔ WriteClosure(E, D ∪ L_0, j)`、`L_0 = ∅` 匹配 `E = ∅` 对照组反事实分离（`∃ j, WriteClosure E D j ∧ ¬ D j`）、以及构造性逆方向 `(∀ t, x_j(t) ≤ C_j) ↔ Nonempty (AirGapCut E S j)`（需采用 [`DynamicWriteGraph.lean`](../../../formal/Dao/Core/Structure/DynamicWriteGraph.lean#L64-L80) 的 `shielded i := i = anchor ∨ WriteReach G i anchor` 零公理构造）均未收入纯语料。

#### 族 5：`voluntaryRepairKeepsFloorReachesCut`（下半部 §3.2）
1. **预警救主线、`AG EF` 开放未来与锚定耦合保底线** — **`(a)` 特殊模型先行覆盖**：
   - [`03_c3_compression_and_iso.wenz`](../../../wen/wen-native/03_c3_compression_and_iso.wenz#L3022)：`双钟|monitor_plant_early_saves_vs_blind_collapse`（`WenCone.monitor_plant_early_saves_vs_blind_collapse`）已证早警切换在不可逆耗竭前进入 `ViabilityKernel` 与 `敞未来|OpenFuture`（`AG EF`）；
   - [`03_c3_compression_and_iso.wenz`](../../../wen/wen-native/03_c3_compression_and_iso.wenz#L5965)：`锚耦存而无锚剥|anchored_coupling_survives_vs_unanchored_stripped`（`WenCone.anchored_coupling_survives_vs_unanchored_stripped`）；
   - [`03_c3_compression_and_iso.wenz`](../../../wen/wen-native/03_c3_compression_and_iso.wenz#L2847)：`人机三难|human_ai_ecology_trilemma_and_remediation`（`WenCone.human_ai_ecology_trilemma_and_remediation`）。
   - 以上均为特定装置/双人模型，**不**含任意观测范围 $B_n(X)$、容许过渡代价与一般能力集 $\mathcal{R}_b$。
2. **有界步数确定性路径进入持续安全区** — **`(b)` 组合可推（仅限存在轨迹部分）**：
   - [`01_c1_four_laws.wenz`](../../../wen/wen-native/01_c1_four_laws.wenz#L79-L86) `动幂|rel_pow` 与 `幂成迹|rel_pow_is_trace` 刻画的是**存在性**可达轨迹；而在对抗/非确定观测转移中，$B_n(X)$ 要求的是**全后继一致保持**（$K_{B_n}(X, a)$ 对所有 `ObsNext X a Y` 成立），故只有当观测转移对自愿恢复动作确定（或将 `rel_pow` 提升到全后继树归纳）时，才能与 `闭蕴入极|closed_implies_gfp` 直接衔接。
3. **自愿恢复谓词 $B_n(X)$、承受者能力集 $\mathcal{R}_b(X, e)$ 与“截断再捕获”持久见证** — **`(c)` 原语缺失**：
   - 缺失原语：`AuthorizedLocal` / `GuaranteesWithin` 诱导的承受者独立能力集 $\mathcal{R}_b(X, e)$、非强制动作谓词 `Voluntary(X, a)` 及其无惩罚拒绝匹配反事实、以及把容量恢复与 `AirGapCut`（截断直接压力 $D$ 或影响边 $E$）接成持久防再捕获定理的复合模型。

#### 族 6：`uniformStoppingIff`（下半部 §3.3）
1. **定理 S2（跨维不可通约壁垒）** — **`(a)` 直接覆盖并已全面架桥**：
   - [`01_c1_four_laws.wenz`](../../../wen/wen-native/01_c1_four_laws.wenz#L2745)：`全序破交|total_refutes_crossed_relations`（`WenCone.total_refutes_crossed_relations`，[`TotalRefutesCrossedRelations.lean`](../../../wen/bridges/TotalRefutesCrossedRelations.lean) **`(b)` 等价句**）——与 S2 逐项等价；
   - [`03_c3_compression_and_iso.wenz`](../../../wen/wen-native/03_c3_compression_and_iso.wenz#L4868)：`全安即嵌|total_safe_iff_nested`（`WenCone.total_safe_iff_nested`，[`TotalSafeIffNested.lean`](../../../wen/bridges/TotalSafeIffNested.lean) **`(b)` 等价句**）；
   - [`02_c2_emergence_and_genesis.wenz`](../../../wen/wen-native/02_c2_emergence_and_genesis.wenz#L756)：`标量压平灭声|cross_context_scalar_collapse_refutes_harmony`（`WenCone.cross_context_scalar_collapse_refutes_harmony`，`全序破交` 在 `数` 全序上的推论）；
   - 相关序极值基础：[`03_c3_compression_and_iso.wenz`](../../../wen/wen-native/03_c3_compression_and_iso.wenz#L4733-L4755) `余地至低|least_of_room` 与 `优缺判|optima_lack_iff_bounded`（[`LeastOfRoom.lean`](../../../wen/bridges/LeastOfRoom.lean)、[`OptimaLackIffBounded.lean`](../../../wen/bridges/OptimaLackIffBounded.lean) 均 `(c)`）。
2. **`uniformStoppingIff` 的必要性（$\Longrightarrow$）单向阻塞** — **`(b)` 组合可推**：
   - 当两个世界在 $r(v)$ 轮有相同完美回忆观测前史 $h_w(r(v)) = h_v(r(v))$ 时，由 `PerfectRecall` 得此前每轮前史皆同，任何仅读前史的策略 $\pi$ 在 $v$ 上停在 $k_\pi(v) \le r(v)$ 即迫使在 $w$ 上亦停在 $k_\pi(v)$（[`01_c1_four_laws.wenz`](../../../wen/wen-native/01_c1_four_laws.wenz#L4002) `前缀闭|prefix_factored_closed` 与 L144 `闭蕴破证|agree_refutes_closed_cert`），故 $\ell(w) \le k_\pi(w) \le k_\pi(v) \le r(v)$。
3. **一般 `uniformStoppingIff`（$\Longleftarrow$ 构造性停机策略与 $k^*(w)$）、`LandedCatch` 信息—储备恒等式与稳健代价** — **`(c)` 原语缺失**：
   - 缺失原语：基于可计算布尔观测相等 `eqObs : Obs → Obs → Bool` 构造出的最优停机上界 $k^*(w) = \min_{\{v \in \mathrm{ws} : h_w(r(v)) = h_v(r(v))\}} r(v)$ 与显式阈值策略 `optimalStopPolicy`、`StopsAt` / `PerfectRecall` 接口、`LandedCatch` 守恒律 $k + s = B - 3$、以及 $k^*_{\mathrm{fine}} - k^*_{\mathrm{coarse}} = s^*_{\mathrm{coarse}} - s^*_{\mathrm{fine}}$ 与冲击鲁棒代价 $k_0^* - k_d^*$。

---

## 2. 核心 `ShengshengBoundary` 定律的纯古典《文》（`.wenz`）草案与无静默丢弃核查

> **为何草案直接落于纯 `.wenz`（`wen-native` / `.wenc` 主干）而非未定型的 `.wen4` 散文表层？**  
> 对照 [`statement_fidelity_ledger.json`](../../../wen/spec/statement_fidelity_ledger.json) 与 [`exec_noop_ledger.json`](../../../wen/spec/exec_noop_ledger.json) 可见，当前 `.wen4` 展开器与执行编译器存在五类静默丢弃陷阱（见 §3 核查表）。因此，下述草案采用 `wen-native` 的**全显式 μCIC S-表达式（`.wenz`）**：每条前提、物理通道导出关系、不可重置时钟约束与构造性存在见证均直接写作受核检查的绑定器。
> **诚实定位**：以下 `.wenz` 片段为**类型签名与构造骨架草案**（证明体以 `...` 占位，尚未编入独立 `(子 ...)` 单元并通过 `daoli-wen-referee` 实编）；只有补全 `...` 证明体并经 `daoli-wen-referee` 核验后，才受其 `FaceId` 变更拒绝机制保护。

以下所用基础标识符均已核对存在于 [`00_c0_bootstrap.wenz`](../../../wen/wen-native/00_c0_bootstrap.wenz) 与 [`01_c1_four_laws.wenz`](../../../wen/wen-native/01_c1_four_laws.wenz)（包括 `型`、`理境`、`箭`、`全`、`合`、`分命`、`非`、`有`、`同`、`数`、`数零`、`数继`、`不逾`、`严小`、`数逾然`、`数判同`、`然否`、`真然`、`假然`、`然合`、`列表`、`在表`、`列表归`、`大极`、`后不动`、`闭`、`框`、`单调算子`、`守框算`、`存续核`）。

### 2.1 草案一：耦合通道导出 `ObsNext` + $H_b^{\mathrm{due}}$ + $W_R$ 持久兼容（对应 Half I §2.1 & §2.4）

此处严格仿照 [`Dao.Core.Handoff.observed`](../../../formal/Dao/Core/Kernel/Handoff.lean#L30-L40)，**禁止**将 `CommonEn` 与 `ObsNext` 设为两个彼此无关的黑箱参数（否则取 `CommonEn := True`、`ObsNext := False` 会令 `K_Z` 空真），而是统一由底层物理跃迁 `step : S → A → S → Prop` 与观测报告 `report : S → A → S → Obs` **导出**，同时把不可重置截止期 `H_b^due` 与时钟单调有效律显式写入边界：

```lisp
; --- 1. 非空物理信息单元 Range S（对应 Dao.Core.Handoff.Range）---
(出 体 透 界域|Range 界域归|Range.rec [u] (理) ([S : (型 u)]) : (型 u)
  (构 界域立|Range.mk ([mem : (箭 S 理境)] [wit : ((@ 有 (升 u)) S mem)]) : (界域 S)))

(出 用 透 界属|range_mem [u] (理) ([S : (型 u)] [X : ((@ 界域 u) S)]) : (箭 S 理境) :=
  (析 X : (函 ([_ : ((@ 界域 u) S)]) (箭 S 理境)) [界域立 (m w) => m]))

; --- 2. 不可重置履行义务 H_b^due（对应 CORE-ARCHITECTURE §2.1 P0-1 封口）---
(出 用 透 如期底线|DueFloor [u v] (理)
  ([S : (型 u)] [B : (型 v)] [discharged : (箭 B S 理境)] [outstanding : (箭 B S 理境)]
   [clock : (箭 S 数)] [deadline : (箭 B S 数)] [s : S]) : 理境 :=
  (全 ([b : B])
    (分命 (discharged b s)
          (合 (outstanding b s) (严小 (clock s) (deadline b s))))))

; 转移必须推进时钟且不得静默延长未履行截止期
(出 用 透 钟规有效|ObligationStepValid [u v w] (理)
  ([S : (型 u)] [A : (型 v)] [B : (型 w)]
   [step : (箭 S A S 理境)] [discharged : (箭 B S 理境)] [outstanding : (箭 B S 理境)]
   [clock : (箭 S 数)] [deadline : (箭 B S 数)]) : 理境 :=
  (全 ([s : S] [a : A] [t : S])
    (箭 (step s a t)
        (合 (严小 (clock s) (clock t))
            (全 ([b : B])
              (箭 (outstanding b s) (非 (discharged b s))
                  (合 (不逾 (deadline b t) (deadline b s))
                      (分命 (discharged b t) (outstanding b t)))))))))

; --- 3. 由物理 step 与观测 report 严格导出 CommonEn / ObsAfter / ObsNext（不可解耦）---
(出 用 透 域保底|RangeHolds [u] (理) ([S : (型 u)] [H : (箭 S 理境)] [X : ((@ 界域 u) S)]) : 理境 :=
  (全 ([s : S]) (箭 ((@ 界属 u) S X s) (H s))))

(出 用 透 公共可步|CommonEn [u v] (理)
  ([S : (型 u)] [A : (型 v)] [step : (箭 S A S 理境)] [X : ((@ 界域 u) S)] [a : A]) : 理境 :=
  (全 ([s : S]) (箭 ((@ 界属 u) S X s) ((@ 有 (升 u)) S (函 ([t : S]) (step s a t))))))

(出 用 透 观后集|ObsAfter [u v w] (理)
  ([S : (型 u)] [A : (型 v)] [Obs : (型 w)]
   [step : (箭 S A S 理境)] [report : (箭 S A S Obs)]
   [X : ((@ 界域 u) S)] [a : A] [o : Obs] [t : S]) : 理境 :=
  ((@ 有 (升 u)) S (函 ([s : S]) (合 ((@ 界属 u) S X s) (合 (step s a t) ((@ 同 (升 w)) Obs (report s a t) o))))))

(出 用 透 观迁|ObsNext [u v w] (理)
  ([S : (型 u)] [A : (型 v)] [Obs : (型 w)]
   [step : (箭 S A S 理境)] [report : (箭 S A S Obs)]
   [X : ((@ 界域 u) S)] [a : A] [Y : ((@ 界域 u) S)]) : 理境 :=
  (合 ((@ 公共可步 u v) S A step X a)
      ((@ 有 (升 w)) Obs
        (函 ([o : Obs])
          (全 ([t : S])
            (合 (箭 ((@ 界属 u) S Y t) ((@ 观后集 u v w) S A Obs step report X a o t))
                (箭 ((@ 观后集 u v w) S A Obs step report X a o t) ((@ 界属 u) S Y t))))))))

(出 用 透 透保前驱|KPre [u v w] (理)
  ([S : (型 u)] [A : (型 v)] [Obs : (型 w)]
   [step : (箭 S A S 理境)] [report : (箭 S A S Obs)]
   [Z : (箭 ((@ 界域 u) S) 理境)] [X : ((@ 界域 u) S)] [a : A]) : 理境 :=
  (合 ((@ 公共可步 u v) S A step X a)
      (全 ([Y : ((@ 界域 u) S)]) (箭 ((@ 观迁 u v w) S A Obs step report X a Y) (Z Y)))))

; --- 4. W_R 算子、持久兼容域与无阻塞区域 Perm 充要定理 ---
(出 用 透 持兼算|persistCompatOp [u v w] (理)
  ([S : (型 u)] [A : (型 v)] [Obs : (型 w)]
   [H : (箭 S 理境)] [step : (箭 S A S 理境)] [report : (箭 S A S Obs)]
   [R : (箭 ((@ 界域 u) S) A 理境)]
   [Z : (箭 ((@ 界域 u) S) 理境)] [X : ((@ 界域 u) S)]) : 理境 :=
  (合 ((@ 域保底 u) S H X)
      (合 ((@ 有 (升 v)) A (函 ([a : A]) ((@ 透保前驱 u v w) S A Obs step report Z X a)))
          (全 ([a : A]) (箭 (R X a) ((@ 透保前驱 u v w) S A Obs step report Z X a))))))

(出 用 透 持兼域|PersistentCompat [u v w] (理)
  ([S : (型 u)] [A : (型 v)] [Obs : (型 w)]
   [H : (箭 S 理境)] [step : (箭 S A S 理境)] [report : (箭 S A S Obs)]
   [R : (箭 ((@ 界域 u) S) A 理境)] [X : ((@ 界域 u) S)]) : 理境 :=
  ((@ 大极 u) ((@ 界域 u) S) ((@ 持兼算 u v w) S A Obs H step report R) X))

; 真正构造性无阻塞许可区域 Perm 刻画（与 CompatRegion 类型逐项一致）：
; W_R(X) <-> ∃ Perm : Range S -> A -> Prop,
;   (∃ a, Perm X a) ∧ ∀ Y, (∃ b, Perm Y b) -> H#(Y) ∧ (∀ c, R Y c -> Perm Y c) ∧ ∀ a, Perm Y a -> CommonEn Y a ∧ ∀ Z, ObsNext Y a Z -> ∃ b, Perm Z b
(出 用 透 持兼许可域|CompatRegion [u v w] (理)
  ([S : (型 u)] [A : (型 v)] [Obs : (型 w)]
   [H : (箭 S 理境)] [step : (箭 S A S 理境)] [report : (箭 S A S Obs)]
   [R : (箭 ((@ 界域 u) S) A 理境)] [Perm : (箭 ((@ 界域 u) S) A 理境)]) : 理境 :=
  (全 ([Y : ((@ 界域 u) S)])
    (箭 ((@ 有 (升 v)) A (函 ([b : A]) (Perm Y b)))
        (合 ((@ 域保底 u) S H Y)
            (合 (全 ([c : A]) (箭 (R Y c) (Perm Y c)))
                (全 ([a : A])
                  (箭 (Perm Y a)
                      (合 ((@ 公共可步 u v) S A step Y a)
                          (全 ([Z : ((@ 界域 u) S)])
                            (箭 ((@ 观迁 u v w) S A Obs step report Y a Z)
                                ((@ 有 (升 v)) A (函 ([b : A]) (Perm Z b)))))))))))))

(出 律 藏 持兼充要|persistent_compat_iff [u v w] (理)
  ([S : (型 u)] [A : (型 v)] [Obs : (型 w)]
   [H : (箭 S 理境)] [step : (箭 S A S 理境)] [report : (箭 S A S Obs)]
   [R : (箭 ((@ 界域 u) S) A 理境)] [X : ((@ 界域 u) S)]) :
  (合 (箭 ((@ 持兼域 u v w) S A Obs H step report R X)
          ((@ 有 (升 (大 u v))) (箭 ((@ 界域 u) S) A 理境)
            (函 ([Perm : (箭 ((@ 界域 u) S) A 理境)])
              (合 ((@ 有 (升 v)) A (函 ([a : A]) (Perm X a)))
                  ((@ 持兼许可域 u v w) S A Obs H step report R Perm)))))
      (箭 ((@ 有 (升 (大 u v))) (箭 ((@ 界域 u) S) A 理境)
            (函 ([Perm : (箭 ((@ 界域 u) S) A 理境)])
              (合 ((@ 有 (升 v)) A (函 ([a : A]) (Perm X a)))
                  ((@ 持兼许可域 u v w) S A Obs H step report R Perm))))
          ((@ 持兼域 u v w) S A Obs H step report R X))) := ...)
```
**要点核对**：`ObsNext` 耦合自 `step` 与 `report`，无空真解；`持兼充要` 真正构造出配备无阻塞许可关系 `Perm` 的区域（`→` 取 `Perm Y a := W_R Y ∧ KPre W_R Y a`，`←` 取 `Q Y := ∃ a, Perm Y a` 证其为 `PostFixed`）。说明：`DueFloor` 与 `ObligationStepValid` 是给抽象参数 `H` 与 `step` 提供的可选具体实例化，而非 `持兼充要` 签名本身强制预设；当把 `H` 实例化为含 `DueFloor` 的合取且 `step` 满足 `ObligationStepValid` 时，即同时封死 P0-1 滚动无限 `wait` 漏洞。

### 2.2 草案二：`WriteClosure` / `AirGapCut` 因果漩涡与匹配 `E = ∅` 对照分离（对应 Half II §3.1–3.2）

```lisp
; --- 写影响正步可达 WriteReach (u ⟶+ v) 与闭包 WriteClosure ---
(出 体 透 写达|WriteReach 写达归|WriteReach.rec [u] (理)
  ([V : (型 u)] [E : (箭 V V 理境)]) : (箭 V V 理境)
  (构 写达一|WriteReach.one ([a : V] [b : V] [h : (E a b)]) : (写达 V E a b))
  (构 写达步|WriteReach.more ([a : V] [b : V] [c : V] [h : (E a b)] [r : (写达 V E b c)]) : (写达 V E a c)))

(出 用 透 写闭|WriteClosure [u] (理)
  ([V : (型 u)] [E : (箭 V V 理境)] [S : (箭 V 理境)] [v : V]) : 理境 :=
  (分命 (S v) ((@ 有 (升 u)) V (函 ([p : V]) (合 (S p) ((@ 写达 u) V E p v))))))

; --- 向后封闭气隔切 AirGapCut（与 Dao.Core.Observation.AirGapCut 同构）---
(出 体 透 气隔切|AirGapCut 气隔切归|AirGapCut.rec [u] (理)
  ([V : (型 u)] [E : (箭 V V 理境)] [S : (箭 V 理境)] [anchor : V]) : (型 u)
  (构 气隔切立|AirGapCut.mk
    ([shielded : (箭 V 理境)]
     [anchorIn : (shielded anchor)]
     [policyDisjoint : (全 ([v : V]) (箭 (S v) (非 (shielded v))))]
     [backwardClosed : (全 ([u0 : V]) (箭 (shielded u0) (全 ([v0 : V]) (箭 (E v0 u0) (shielded v0)))))]) :
    (气隔切 V E S anchor)))

(出 用 透 失守|LostAt [u] (理)
  ([J : (型 u)] [x : (箭 J 数 数)] [C : (箭 J 数)] [t : 数] [j : J]) : 理境 :=
  (严小 (C j) (x j t)))

(出 用 透 受压|PressuredAt [u] (理)
  ([J : (型 u)] [E : (箭 J J 理境)] [D : (箭 J 理境)] [x : (箭 J 数 数)] [C : (箭 J 数)] [t : 数] [j : J]) : 理境 :=
  (分命 (D j) ((@ 有 (升 u)) J (函 ([i : J]) (合 ((@ 失守 u) J x C t i) (E i j))))))

(出 用 透 负担三律|BurdenOps [u] (理)
  ([J : (型 u)] [E : (箭 J J 理境)] [D : (箭 J 理境)] [x : (箭 J 数 数)] [C : (箭 J 数)]) : 理境 :=
  (合 (全 ([t : 数] [j : J]) (不逾 (x j t) (x j (数继 t))))
      (合 (全 ([t : 数] [j : J]) (箭 (严小 (x j t) (x j (数继 t))) ((@ 受压 u) J E D x C t j)))
          (全 ([t : 数] [j : J]) (箭 ((@ 受压 u) J E D x C t j) ((@ 有 1) 数 (函 ([u0 : 数]) (合 (严小 t u0) (严小 (x j t) (x j u0))))))))))

; 1) 一般 L_0 = ∅ 下漩涡形成 + AirGapCut 持久对偶；2) 同一 (D, C, x(·,0)) 下切断 E = ∅ 匹配对照组分离的真反馈漩涡刻画
(出 律 藏 失守即写闭与真漩涡对照|loss_iff_write_closure_and_matched_vortex [u] (理)
  ([J : (型 u)] [E : (箭 J J 理境)] [D : (箭 J 理境)]
   [x : (箭 J 数 数)] [xNoEdge : (箭 J 数 数)] [C : (箭 J 数)]
   [hOps : ((@ 负担三律 u) J E D x C)]
   [hOps0 : ((@ 负担三律 u) J (函 ([_ : J] [_ : J]) 空) D xNoEdge C)]
   [hInitEq : (全 ([i : J]) ((@ 同 1) 数 (x i 数零) (xNoEdge i 数零)))]
   [hUnlocked : (全 ([i : J]) (合 (不逾 (x i 数零) (C i)) (不逾 (xNoEdge i 数零) (C i))))]
   [j : J]) :
  (合 (合 (箭 ((@ 有 1) 数 (函 ([t : 数]) ((@ 失守 u) J x C t j))) ((@ 写闭 u) J E D j))
          (箭 ((@ 写闭 u) J E D j) ((@ 有 1) 数 (函 ([t : 数]) ((@ 失守 u) J x C t j)))))
      (合 (合 (箭 (全 ([t : 数]) (不逾 (x j t) (C j)))
                  ((@ 有 (升 u)) ((@ 气隔切 u) J E D j) (函 ([_ : ((@ 气隔切 u) J E D j)]) 真)))
              (箭 ((@ 有 (升 u)) ((@ 气隔切 u) J E D j) (函 ([_ : ((@ 气隔切 u) J E D j)]) 真))
                  (全 ([t : 数]) (不逾 (x j t) (C j)))))
          (合 (箭 (合 ((@ 有 1) 数 (函 ([t : 数]) ((@ 失守 u) J x C t j)))
                      (全 ([t : 数]) (不逾 (xNoEdge j t) (C j))))
                  (合 ((@ 写闭 u) J E D j) (非 (D j))))
              (箭 (合 ((@ 写闭 u) J E D j) (非 (D j)))
                  (合 ((@ 有 1) 数 (函 ([t : 数]) ((@ 失守 u) J x C t j)))
                      (全 ([t : 数]) (不逾 (xNoEdge j t) (C j)))))))) := ...)
```
**要点核对**：
- 明确带入**匹配无边对照组 `xNoEdge`**：两者共用同一直接压力 `D`、同一容量阈值 `C`、同一初始状态 `hInitEq`（`x i 0 = xNoEdge i 0`）且同在完全未锁初态 `L_0 = ∅`（`hUnlocked`），仅将传播边置空 `(函 ([_ _]) 空)`，从而证出通道 $j$ 上“反馈诱导的额外捕获”**当且仅当** `WriteClosure E D j ∧ ¬ D j`；存在真漩涡即见证 `∃ j, WriteClosure E D j ∧ ¬ D j`（免疫 `DE-05`）。一般含初始锁定集合 `L_0 ≠ ∅` 时的 `WriteClosure E (D ∪ L_0)` 刻画仍作为常规情形保留，此处特化 `L_0 = ∅` 专门用于建立与无边对照组的匹配分离。
- 对 `AirGapCut` 正向（`∀ t, x j t ≤ C j → Nonempty (AirGapCut E D j)`），按 [`DynamicWriteGraph.lean`](../../../formal/Dao/Core/Structure/DynamicWriteGraph.lean#L64-L80) 取 `shielded i := ((@ 同 (升 u)) J i j) ∨ WriteReach J E i j`，零经典公理即可构造完成。

### 2.3 草案三：无循环、显式停机与阈值策略构造 `uniformStoppingIff`（对应 Half II §3.3）

彻底消除“以 `hThresholdRule` 预设结论”及“未解释 `kOf` / `t < N` 空界”的循环缺陷，并严格修正多态宇宙层级（`(箭 数 Obs 然否) : (型 v)` 与 `(箭 W 数) : (型 u)`，分别使用 `(@ 有 (升 v))` 与 `(@ 有 (升 u))`）：

```lisp
; 完美回忆：n 轮观测相等蕴含一切更早 m <= n 轮观测相等
(出 用 透 完美回忆|PerfectRecall [u v] (理)
  ([W : (型 u)] [Obs : (型 v)] [h : (箭 W 数 Obs)]) : 理境 :=
  (全 ([w : W] [v0 : W] [m : 数] [n : 数])
    (箭 (不逾 m n)
        ((@ 同 (升 v)) Obs (h w n) (h v0 n))
        ((@ 同 (升 v)) Obs (h w m) (h v0 m)))))

; 策略 pi : Nat -> Obs -> Bool（真然=继续，假然=停止）在世界 w 精确停在第 k 轮
(出 用 透 停于|StopsAt [u v] (理)
  ([W : (型 u)] [Obs : (型 v)] [h : (箭 W 数 Obs)]
   [pi : (箭 数 Obs 然否)] [w : W] [k : 数]) : 理境 :=
  (合 (全 ([j : 数]) (箭 (严小 j k) ((@ 同 1) 然否 (pi j (h w j)) 真然)))
      ((@ 同 1) 然否 (pi k (h w k)) 假然)))

; 布尔观测相等判定与阈值策略构造原语（无任何未解释黑箱）
(出 用 透 数二择|nat_min (理) ([a : 数] [b : 数]) : 数 :=
  (析 (数逾然 a b) : (函 ([_ : 然否]) 数) [真然 () => a] [假然 () => b]))

(出 用 透 同史极小界|min_agree_bound [u v] (理)
  ([W : (型 u)] [Obs : (型 v)] [eqObs : (箭 Obs Obs 然否)]
   [h : (箭 W 数 Obs)] [r : (箭 W 数)] [w : W] [vs : ((@ 列表 u) W)] [acc : 数]) : 数 :=
  ((@ 列表归 1 u) W (函 ([_ : ((@ 列表 u) W)]) 数)
    acc
    (函 ([v0 : W] [_ : ((@ 列表 u) W)] [ih : 数])
      (析 (eqObs (h w (r v0)) (h v0 (r v0))) : (函 ([_ : 然否]) 数)
        [真然 () => (数二择 ih (r v0))]
        [假然 () => ih]))
    vs))

(出 用 透 最优安停|optimal_safe_stop [u v] (理)
  ([W : (型 u)] [Obs : (型 v)] [eqObs : (箭 Obs Obs 然否)]
   [h : (箭 W 数 Obs)] [r : (箭 W 数)] [ws : ((@ 列表 u) W)] [w : W]) : 数 :=
  ((@ 同史极小界 u v) W Obs eqObs h r w ws (r w)))

; 触发函数：是否存在 v ∈ vs 使 r v = n 且 h v n = obs
(出 用 透 停机触发|has_stop_trigger [u v] (理)
  ([W : (型 u)] [Obs : (型 v)] [eqObs : (箭 Obs Obs 然否)]
   [h : (箭 W 数 Obs)] [r : (箭 W 数)] [vs : ((@ 列表 u) W)] [n : 数] [obs : Obs]) : 然否 :=
  ((@ 列表归 1 u) W (函 ([_ : ((@ 列表 u) W)]) 然否)
    假然
    (函 ([v0 : W] [_ : ((@ 列表 u) W)] [ih : 然否])
      (析 (然合 (数判同 (r v0) n) (eqObs (h v0 n) obs)) : (函 ([_ : 然否]) 然否)
        [真然 () => 真然]
        [假然 () => ih]))
    vs))

(出 用 透 最优停策|optimal_stop_policy [u v] (理)
  ([W : (型 u)] [Obs : (型 v)] [eqObs : (箭 Obs Obs 然否)]
   [h : (箭 W 数 Obs)] [r : (箭 W 数)] [ws : ((@ 列表 u) W)] [n : 数] [obs : Obs]) : 然否 :=
  (析 ((@ 停机触发 u v) W Obs eqObs h r ws n obs) : (函 ([_ : 然否]) 然否)
    [真然 () => 假然]
    [假然 () => 真然]))

; 非循环公平匹配统一停机充要定理 uniformStoppingIff（零黑箱前提、正确宇宙层级）
(出 律 藏 统停充要|uniform_stopping_iff [u v] (理)
  ([W : (型 u)] [Obs : (型 v)]
   [eqObs : (箭 Obs Obs 然否)]
   [hEqObs : (全 ([x : Obs] [y : Obs]) (合 (箭 ((@ 同 1) 然否 (eqObs x y) 真然) ((@ 同 (升 v)) Obs x y))
                                          (箭 ((@ 同 (升 v)) Obs x y) ((@ 同 1) 然否 (eqObs x y) 真然))))]
   [h : (箭 W 数 Obs)] [hRecall : ((@ 完美回忆 u v) W Obs h)]
   [ws : ((@ 列表 u) W)] [hAll : (全 ([w : W]) ((@ 在表 u) W w ws))]
   [l : (箭 W 数)] [r : (箭 W 数)]) :
  (合 (箭 ((@ 有 (升 v)) (箭 数 Obs 然否)
            (函 ([pi : (箭 数 Obs 然否)])
              ((@ 有 (升 u)) (箭 W 数)
                (函 ([k : (箭 W 数)])
                  (全 ([w : W]) (合 ((@ 停于 u v) W Obs h pi w (k w)) (合 (不逾 (l w) (k w)) (不逾 (k w) (r w)))))))))
          (全 ([w : W] [v0 : W])
            (箭 ((@ 同 (升 v)) Obs (h w (r v0)) (h v0 (r v0))) (不逾 (l w) (r v0)))))
      (箭 (全 ([w : W] [v0 : W])
            (箭 ((@ 同 (升 v)) Obs (h w (r v0)) (h v0 (r v0))) (不逾 (l w) (r v0))))
          ((@ 有 (升 v)) (箭 数 Obs 然否)
            (函 ([pi : (箭 数 Obs 然否)])
              ((@ 有 (升 u)) (箭 W 数)
                (函 ([k : (箭 W 数)])
                  (全 ([w : W]) (合 ((@ 停于 u v) W Obs h pi w (k w)) (合 (不逾 (l w) (k w)) (不逾 (k w) (r w))))))))))) := ...)
```
**要点核对**：`⟸` 方向直接取见证 `pi := 最优停策 ...` 与 `k := 最优安停 ...`（零循环假设）；`⟹` 方向由 `hRecall` 把 `h w (r v0) = h v0 (r v0)` 与 `k v0 ≤ r v0` 下传至 `h w (k v0) = h v0 (k v0)`，再由 `StopsAt` 的全称停前继续性导出 `k w ≤ k v0 ≤ r v0`。

---

## 3. 对照 `statement_fidelity_ledger.json` 与 `exec_noop_ledger.json` 的无静默丢弃核查

| 台账风险源（真实核对数据） | 若降格写进 `.wen4` 会发生什么 | 纯 `.wenz` 内核路线的防堵机制 |
|---|---|---|
| **[`statement_fidelity_ledger.json`](../../../wen/spec/statement_fidelity_ledger.json)：`RelationalSkeleton`（148/256 条）**（如 `文理四律.wen4` 13/17、`文理归契属.wen4` 10/12、`wen4-meta` 59/60、`01_comb_suo_zhe_adjoint.wen4` `所见者保显度`） | 当句子含未登记短语（如 `Range`、`WriteClosure`、`PerfectRecall`）且触发了骨架兜底时，展开器会将其降格为重言骨架 `P → P`，任意删改子句仍过（而构型失败或无锚句则直接报未通过） | `.wenz` 不经 `daoli-wen4-elab` 骨架兜底；补全证明体并经 `daoli-wen-referee` 编入后，内容哈希 `FaceId` 随绑定器类型逐字绑定 |
| **[`statement_fidelity_ledger.json`](../../../wen/spec/statement_fidelity_ledger.json)：形状模板替换（24/256 条）**（如 `tests/wen4_corpus/01_vessel_retentive_safe.wen4` `RetentiveSafe` 与 `02_vessel_unfed_exhausts.wen4` `UnfedExhaustion`） | 只要命中“含 3+ `自然数` 字段记录 + `至…之映` + 环境存在 `cid.is_some()` 定义”（[`elab.rs`](../../../wen/history/wen4-archive/crates/daoli-wen4-elab/src/elab.rs#L3664-L3683)），展开器就用模板替换原句与证明，漏写 `H_b^due` 截止条件也不报错 | `.wenz` 零形状模板机制；`持兼算` 中 `RangeHolds`、`∃ a, KPre`、`∀ a, R → KPre` 以显式绑定入型，且在实例化 `H`/`step` 为 `DueFloor`/`ObligationStepValid` 时相关时钟约束亦全数入型 |
| **[`statement_fidelity_ledger.json`](../../../wen/spec/statement_fidelity_ledger.json)：旁路前置条件 `true_typed_open_ops`（14 项）与错标墙**（如 `13_open_precond_na_five_states.wen4`；`验不推常`/`独不推义` 曾错标 `验`/`愿`） | 该路径把定理体设为 `True.intro`，虽另附带由 `daoli-kernel-v2` 核验反单调细化的结构化 `precond` 头（[`elab.rs`](../../../wen/history/wen4-archive/crates/daoli-wen4-elab/src/elab.rs#L1445-L1467)），但不会像常规类型签名那样直接把谓词语义并入 `ty`；错标墙则混淆演绎与经验 | 所有前提全数进入内核类型 `ty` 且定为 `(理)` 纯律 |
| **[`exec_noop_ledger.json`](../../../wen/spec/exec_noop_ledger.json)：`noop` / `skipped` 静默吞句（368/4,038 条，9.11%）**（如 `wen4-kernel/` 弃句率 24.71%；[`编一动擦除.wen4`](../../../wen/spec/exec_noop_ledger.json#L119-L150) 中 `集式四壁污点` **17 句丢 13 句**〔11 `noop` + 2 `skipped`〕、`一动分轨擦除全模块` 24 句丢 9 句；而同文件 `判轨道分派` 为 0 `noop` / 0 `skipped`、但有 3 次 `tag` 回退与 1 次 `var` 回退） | 若把守界规则写成 `立运曰` 例程，未落到执行指令的子句（如特定 `遍历` 或未覆盖指令）会被静默记成 `noop`/`skipped` 吞掉（而 `或属`/未识标签在 [`wasm_emit.rs`](../../../wen/history/wen4-archive/daoli-wen4-exec/src/wasm_emit.rs#L2054-L2096) 中走下面单独统计的回退路径与 `0` 比较） | 逻辑律停留在 `(理)` `.wenz` 证明层；运行时体温计（以基线 `mirror/thermometer.py` 及同期并行开发中的 `mirror/shengsheng_thermometer.py` 为载体）独立由纯整数/精确 `Fraction` 与 `python3 -B -O` 单测护航 |
| **[`exec_noop_ledger.json`](../../../wen/spec/exec_noop_ledger.json)：482 次回退（0.1194/句）**（**352 次 `var` + 56 次 `field`** 共 408 次未定义读零，以及 **67 次 `tag` + 4 次 `ctor-arity` + 2 次 `record-pad` + 1 次 `fn-as-value`** 共 74 次其他回退，如 `record-pad:审计账本:1/3`、`ctor-arity:擦除通:4/2`） | 读取未定义变量/字段时**静默读成 `0`**（可令 `clock < d_b` 恒真或将污点清零），未识标签与 `0` 比较，缺字段按 `0` 填充或走构造器缺省回退 | `.wenz` 核无任何缺省零填充；未来若新增任何 `立运曰` 守界代码，必须通过 `noop_ledger` 且硬性要求 `dropped_clauses == 0` 与 `fallback_reads == 0`（如 `08_turing_gcd_subtractive.wen4` 与 `09_ranked_exec_promote_yong.wen4`） |

---

## 4. 下一步最高价值零公理桥具体提案（不膨胀 `NativeCorpus.lean`、不破坏 `wen_bridges_ledger`）

### 4.1 约束分析

对照 [`verify_bridges.py`](../../../wen/bridges/verify_bridges.py#L115-L140) 与 [`cutover_verify.py`](../../../wen/scripts/cutover_verify.py#L2453-L2502)：
1. **`NativeCorpus.lean` 已达 8.09 MB（488 个导出锥）**；向 `wen/wen-native/*.wenz` 塞入整套新模型并重导出会持续推高导出编译耗时（初始单线程 51.2 s）。
2. **`wen_bridges_ledger` 对所有 `wen/bridges/*.lean` 导入的 `Dao.*` 源文件闭包做 `sha256` 锁死**。`formal/Dao/Alignment/ShengshengBoundary.lean` 在 Phase 2 仍在合入与演进；若让 `wen/bridges/*.lean` 直接导入它，每次修改都会触发 `wen_bridges_ledger` 失配。

### 4.2 具体提案（双轨落地）

#### 轨 A（Phase 2 首选、零膨胀、零账本扰动）：`wen/proofs/ShengshengFromWen.lean`
- **位置与模式**：仿照 [`wen/proofs/RepairFromWen.lean`](../../../wen/proofs/RepairFromWen.lean)（不被 `verify_bridges.py` 计入 `bridges_ledger.json`，不触碰 `NativeCorpus.lean`），直接导入现有已验证的 `WenBridges` 模块并结合 `Dao.Core` / `Dao.Alignment.ShengshengBoundary` 证明下游连接定理：
  1. 导入 [`WenBridges.GfpFixed`](../../../wen/bridges/GfpFixed.lean)（`大极展`/`大极敛` → `daoFromWenPair`）为 `PersistentCompat`（$W_R$）提供核心不动点展开/折叠运输；
  2. 导入 [`WenBridges.AgreeRefutesClosedCert`](../../../wen/bridges/AgreeRefutesClosedCert.lean)（`闭蕴破证`）为 `Observation.noCutImpliesSelfRefitClosureWall` 与 `uniformStoppingIff` 单向阻塞提供导出律证明；
  3. 导入 [`WenBridges.TotalRefutesCrossedRelations`](../../../wen/bridges/TotalRefutesCrossedRelations.lean)（`全序破交`）与 [`WenBridges.TotalSafeIffNested`](../../../wen/bridges/TotalSafeIffNested.lean)（`全安即嵌`）接通 S2 跨维不可通约壁垒；
  4. 导入 [`WenBridges.FiniteLogSplitPassesBad`](../../../wen/bridges/FiniteLogSplitPassesBad.lean)（注：其 `splitPassesBadFromWen` 同样从 [`闭蕴破证`](../../../wen/bridges/FiniteLogSplitPassesBad.lean#L343-L361) 导出，`验过坏` 用于其注册的 `(c)` 实例桥）来推导构造出的双轨前缀分裂见证（**诚实限制**：`V^obs \ W_R` 本身是多步持续兼容失败见证，并不能自动变成 `FiniteLog.PrefixSplit`；还需如 `LandedCatch` 那样额外给出共享前缀 `prefixOf T` 且在 `Safe` 上分裂的两条轨迹）。
- **反真空依赖守卫**：沿用 [`RepairFromWen.lean`](../../../wen/proofs/RepairFromWen.lean#L85-L95) 的 `Guard.reach` 编译期元检查，强制核对目标定理确由 `WenCone.*.DaoliKernelV2Export.*` 导出律推出而未绕用对应的 `Dao.Core.*` 定理证明，全常量 `#print axioms` 为 `#[]`。
- **实现与核验状态（Rail A 阶段性落地与未完边界）**：
  - **已落地并核验**：[`wen/proofs/ShengshengFromWen.lean`](../../../wen/proofs/ShengshengFromWen.lean) 已实现并由 [`verify_bridges.py`](../../../wen/bridges/verify_bridges.py) 的 `check_shengsheng_example`（独立于 `bridges_ledger.json`）编译核验通过（含 `shengsheng guard passed` 输出与 `#print axioms` 全 `#[]` 检查）；该模块以 `Dao.Alignment.ShengshengBoundary` 为伞形导入入口，直接实例化 `ShengshengSkeleton`、`ShengshengDynamics` 与 `Dao.Core`（`LandedCatch`、`FiniteLog`、`Observation`）定义，落地 5 条零公理下游定理：`persistentCompatUnfoldFoldFromWen`（对应 `PersistentCompat` / `W_R` 不动点展开折叠）、`guardZeroDissentWallFromWen`（对应 `guardAuditGood`/`guardAuditBad` 零异议闭证墙）、`landedCatchCoarseSplitFromWen`（对应 `LandedCatch` `catchAndMenu 4` 粗前缀分裂不可判）、`crossedFloorNonTotalizableFromWen` 与 `crossedRightsCompatNonTotalizableFromWen`（对应多承受者交叉底线与权利兼容不可全序化），均通过 `Guard.reach` 反绕过检查。
  - **尚未在轨 A 落地 / 留作后续**：`uniformStoppingIff` 必要性单向阻塞（`前缀闭` + `闭蕴破证`）与 [`WenBridges.TotalSafeIffNested`](../../../wen/bridges/TotalSafeIffNested.lean) 的下游接入尚未导入/写入 `ShengshengFromWen.lean`；目前亦尚未直接运输 `Dao.Alignment.ShengshengBoundary` 模块自身定义的新定理。

#### 轨 B（`stable_list.json` `native_counterpart` 诚实界定：为什么 `ParamIndep.notEntails` 不能直接强塞进 `WenBridges.Guard.runC`）
- **不膨胀 `NativeCorpus.lean` 的现有资产**：`WenCone.param_indep_not_entails`（[`01_c1_four_laws.wenz`](../../../wen/wen-native/01_c1_four_laws.wenz#L4078)）与 `WenCone.monitor_plant_early_saves_vs_blind_collapse`（[`03_c3_compression_and_iso.wenz`](../../../wen/wen-native/03_c3_compression_and_iso.wenz#L3022)）**均已在当前 `NativeCorpus.lean` 中**。
- **在现行桥检查器 [`Common.lean`](../../../wen/bridges/Common.lean#L880) 下的诚实结论**：[`Dao.Core.Boundaries.ParamIndep.notEntails`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L164) 签名为 `ParamIndep law → (∀ d v, law d v → Target v) → ¬ Target v₀ → ¬ law d v`，而 `独不推义`（`01_c1_four_laws.wenz:4078`）给的是前提 `hHolds : law d v1`、结论 `(¬ ∀ x y, law x y → Target y) ∧ <两条独立 Bool 见证>`。依据 [`WenBridges.Guard.runC`](../../../wen/bridges/Common.lean#L880) 与 [`结论叶非空检查`](../../../wen/bridges/Common.lean#L989-L999)：
  1. 每一条 Dao 前提都必须由 Wen 望远镜推出胶合定理 `∀ Wen telescope, DaoEntry (σ …)`——但 Wen 望远镜里**没有** `entails : ∀ d v, law d v → Target v`；
  2. 结论胶合的**每一个** Wen 结论叶都必须实际使用 Dao 结论——但 `独不推义` 中的两条独立 `Bool` 见证叶与 `¬ law d v` 无关。
- 因此，`ParamIndep.notEntails` 在 [`stable_list.json`](../../../wen/bridges/stable_list.json#L38-L40) 中**保持 `native_counterpart` 才是诚实的**；若要打通其双向或从 `Dao` 证明到 `Wen` 形式，应放到允许独立构造辅助 Bool 见证且不受 `runC` 逐叶/全前提合约限制的 `wen/proofs/`（与轨 A 并行，零膨胀、不碰 `bridges_ledger.json`），除非未来额外在 `.wenz` 中新增一条严格匹配 `ParamIndep.notEntails` 签名的纯律再行重建 `NativeCorpus.lean`。

---

## 5. 诚实合一判据：古典《文》的 `体/理/动` 视角压缩了什么，又暴露出哪些不可混淆的边界？

**总判据**：古典《文》的 `体/理/动` 视角在**算子抽象层**把 `ShengshengBoundary` 的核心机制压缩进一组清晰的“承载—闭包/不动点—执行”对偶里；但同时暴露出**三组不可混同的结构角色与表示边界**以及**两道语言/工程保真落差**，强行抹平只会重演 `DE-14`。

### 5.1 `体/理/动` 确实压缩了什么
1. **将 Half I 与 Half II 归入统一的 `境 Γ ⊢ 路 p : 结论 C` 结构（[`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md#L28-L39)）**：
   - **体**（承载与区分结构）：`Range S`、`ObligationSpec`、`WriteGraph`、`obs / report`；
   - **理**（闭包与不动点对偶）：在纯 `.wenz` 语料下，Half I 的 $W_R$ 与 Half II 的 `WriteClosure`/`AirGapCut` 都用同一对核原语——**`闭`（闭合性）与 `大极`/`迹`（共归纳与归纳可达）**——写就：$W_R$ 是受限于 `CommonEn` 与权利覆盖 $R$ 的 `Gfp`（推广 `守框算`）；而 `AirGapCut` 是**向后 `Closed`**（`闭 (fun v u => E u v) shielded`）且与种子不交，恰与**向前可达 `WriteClosure` / `迹`**（`闭包即迹`）构成直接对偶。
   - **动**（可行选择与容错策略）：`CommonEn` 可控步、自愿有界恢复 $B_n$、停机策略 `π` 与外接监视器。
2. **四壁标签（`理 / 验 / 愿 / 闻`）的认识论边界**：`验不推常` 与 `独不推义` 本身都是**纯 `(理)` 定理**（[`01_c1_four_laws.wenz`](../../../wen/wen-native/01_c1_four_laws.wenz#L4011-L4098)），用纯演绎证明有限前缀推不出全称、纯动力学推不出规范；而 `(验)` / `(愿)` 壁标签则专用于标记具体观察记录（`验录样`）与具体价值选边（`愿向样`）。把“证明防火墙（`理`）”与“具体经验/立向入口（`验`/`愿`）”分开，恰与 `ShengshengBoundary` 保留 `验 ⊭` 与 `独 ⊭` 两道活口的设计彼此呼应。

### 5.2 暴露出的不可混淆结构边界与保真落差（绝不可强行压扁）
1. **三类闭包的数学结构角色与表示边界不同（与 [`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md#L67) 警告一致）**（并非声称形式上互相不可编码，而是各自的归纳/代数约束与不变式不同，不应强行并作单一闭包原语）：
   - **认知纤维（`核同` / `焦蕴` / `HistAgree`）** 是由观测映射诱导的**对称**等价关系，而多主体去中心化兼容中的 **`Rect_q` 是关系上的矩形闭包算子**（并非对称等价关系）；
   - **因果写拓扑（`WriteGraph` / `WriteClosure` / `AirGapCut`）** 是**有向**因果传写结构，其绝缘切 `AirGapCut` 保护的是下游锚点不被上游政策写触及（向后封闭），若强行压平为无向对称纤维就会丢失上下游因果角色；
   - **规范参数独立性与不可逆时钟**：[`Boundaries.ParamIndep`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L137) 在形式上确可写成关于第一坐标的模态闭包（已由 `参无关即闭|param_indep_iff_closed` 桥接），但**选择哪个 `Target` / `ℓ(w)` / `DueFloor` 作为硬底线**属于规范抉择（`独 ⊭`），且 `H_b^due` 的严格前进时钟 `clock s < clock t` 与未履行不延期的截止期 `deadline b t ≤ deadline b s` 属于**不可逆时序约束**，不能还原为静态纤维闭合。
2. **`.wen4` 古典散文表层与 `.wenz` 内核层之间的表示落差**：
   - [`statement_fidelity_ledger.json`](../../../wen/spec/statement_fidelity_ledger.json) 显示 `.wen4` 当前 **148/256（57.8%）落入 `RelationalSkeleton` 恒真骨架、24/256 走模板替换**；依赖配置（`Profile A`）、高阶 `Gfp`（`W_R`）与归纳簇（`WriteReach`）目前只有 `.wenz` 内核语料能无损承载，`.wen4` 自动展开器尚未打通。
3. **“证理（`理`）”与“立运执行（`动` / `立运曰`）”之间的工程保真落差**：
   - [`exec_noop_ledger.json`](../../../wen/spec/exec_noop_ledger.json) 记录的 **9.11% 丢弃子句（368/4,038）与 482 次回退（含 352 次 `var` 与 56 次 `field` 未定义读零）**证明：即使语句形式上完全对齐，执行层编译器仍可静默吞掉截止期检查或把字段读为 `0`。因此，`Dao`（零公理形式证明）、`Wen`（`.wenz` 核语料与 `Guard` 桥）与 `mirror`（以基线 `thermometer.py` 及并行开发中的 `shengsheng_thermometer.py` 为载体的纯 `int`/`Fraction` 守界单测）三端各自独立的验证门**不可互相替代**。
