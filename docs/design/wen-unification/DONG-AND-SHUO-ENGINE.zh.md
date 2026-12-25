# 懂与说引擎（Wave 7 架构与接口说明）

> **状态：Wave 7 Phase B 已合入并完成接线（基线 `main` `ad84de7ab4`）。** 本文汇总四条并发线——零公理信仰滤波母律、懂（移境与前提消融）、说（纤维分裂、最粗探针、信念更新、期限与三层前沿）、以及通用《文》↔ `daoli-wen-dong` 桥接与 CLI——的已验证架构、精确声明名、命令行入口与诚实边界。
>
> **链接与接线约定：** 本文所有源码与文档路径均为现役相对链接；`ablate` 与 `probe_split` 已直接接入 [`wen_dong_shuo.rs`](../../../wen/crates/daoli-wen-dong/examples/wen_dong_shuo.rs)，[`BeliefFilter.lean`](../../../formal/Dao/Core/Kernel/BeliefFilter.lean) 已接入 [`Kernel.lean`](../../../formal/Dao/Core/Kernel.lean) 与 [`formal/INDEX.md`](../../../formal/INDEX.md)。
>
> **来源设计：** [`ONE-WEN.zh.md`](ONE-WEN.zh.md) §5–§6 · [`daoli-wen-dong/DESIGN.md`](../../../wen/crates/daoli-wen-dong/DESIGN.md) · [`WEN-SOUL-AND-GENERAL-COMPILER.zh.md`](WEN-SOUL-AND-GENERAL-COMPILER.zh.md) · [`docs/LOOP.md`](../../LOOP.md)

---

## 1. 总架构：同一对象，不可信提议，内核复检

所有分析围绕同一对象 **`境 Γ ⊢ 路 p : 结论 C`** 展开：

- **不存第二棵树**：分析都在瞬态哈希合并池 [`pool::Pool`](../../../wen/crates/daoli-wen-dong/src/pool.rs) 中按需重算；
- **不信任分析与搜索**：P2 外部预言机、启发式匹配、消融计划与分裂搜索全部不可信；
- **无见证不成定论**：除 `未`（义务清单）外，`定`、`缺`、`悖`（含 `逾`）一律携带封口见证单元，经 `Store::lin` 作用域排练与 `Verdict::recheck`（或 twin 复检 `Store::recheck_twin`）交 `WenLiLaw` 重新核验，已提交语料库 `store.log()` 长度与链哈希 `store.chain()` 绝不变动。**同时区分三类不同强度的结果**：(a) 经 `Store::lin` / `recheck_twin` 复检的内核见证（`daoli-wen-dong` 的 `定`/`缺`/`悖`），(b) 计算得到的有限转移模拟（`evaluate_deadline`、`step_belief`、`compare_history_vs_memoryless`），以及 (c) P2 不可信预言机证书（`daoli-smt` / `FiniteExhaustiveOracle` / `GradableDriftTracker`）。

```mermaid
flowchart LR
    GWEN[".gwen 语料与处境\nGeneralSession::with_bootstrap()"] -->|"with_rehearsal_store()\n(断言 store.log().len() 不变)"| DONG["daoli-wen-dong (#![no_std], 零浮点)\ntelescope / usage / shift / ablate\nrecognize / situation / speak / probe_split"]
    ORACLE["P2 不可信预言机\ndaoli-smt (QF_LRA) / FiniteExhaustiveOracle\nJSON / GradableDriftTracker"] -.->|"候选反例与分裂见证"| DONG
    DONG -->|"Verdict::Ding / Que / Bei / Yu\nWitness::recheck()"| RECHECK["Store::lin / Store::recheck_twin\nWenLiLaw 内核复检"]
    RECHECK -->|"通过则交付；失败则拒绝"| OUT["readable 中文 / JSON 报告\n(wen_dong_shuo CLI)"]
```

| 层 | 组件 | 职责 | 信任地位 |
|---|---|---|---|
| **语义与桥接** | [`elab_bridge/`](../../../wen/crates/daoli-wen-skin/src/classical/general/elab_bridge/mod.rs)（Wave 7 新增 `GeneralSession::with_rehearsal_store`） | 加载 `.gwen`，暴露受断言保护的排练存储，渲染可读中文（`render_term_readable` / `table()`） | 仅用于 `Store::lin` 排练；正常返回时断言 `log().len()` 与 `chain()` 不变（`#![no_std]` 下不保证 panic 安全） |
| **懂（读证明）** | [`telescope.rs`](../../../wen/crates/daoli-wen-dong/src/telescope.rs) · [`usage.rs`](../../../wen/crates/daoli-wen-dong/src/usage.rs) · [`shift.rs`](../../../wen/crates/daoli-wen-dong/src/shift.rs) · [`ablate.rs`](../../../wen/crates/daoli-wen-dong/src/ablate.rs) | 拆出依赖语境 `Γ`、追踪实际引用、安全内联同单元 `Reach::In` 辅助项、移境留洞与前提消融证 `悖` | 不可信分析；结论经 `Store::lin` 复检 |
| **说（找道理）** | [`recognize.rs`](../../../wen/crates/daoli-wen-dong/src/recognize.rs) · [`situation.rs`](../../../wen/crates/daoli-wen-dong/src/situation.rs) · [`speak.rs`](../../../wen/crates/daoli-wen-dong/src/speak.rs) · [`probe_split.rs`](../../../wen/crates/daoli-wen-dong/src/probe_split.rs) | 部分辨认留残余律、认证纤维分裂 `缺`、抽取最粗 `验` 探针、有限信念滤波、期限警报、三层帕累托前沿与显式 `愿` 立向 | 不可信搜索；`缺`/`定` 经复检，无默认赢家 |
| **P2 预言机** | `daoli-smt` / `FiniteExhaustiveOracle` / `GradableDriftTracker`（仅置于 `daoli-wen-dong` `[dev-dependencies]`） | 生成有限反例、漂移见证、`QF_LRA` 边界解与候选分裂对 | **完全不可信**；仅作证人提议 |
| **核验底线** | [`verdict.rs`](../../../wen/crates/daoli-wen-dong/src/verdict.rs)（`Verdict::recheck`、`attest_ding`/`attest_que`/`attest_bei`/`attest_yu`） | 在 `Store::lin` / `Store::recheck_twin` 内重跑 `WenLiLaw` 门禁与形状校验 | 可信核 |

> **依赖纯度：** [`wen/crates/daoli-wen-dong/Cargo.toml`](../../../wen/crates/daoli-wen-dong/Cargo.toml) 的 `[dependencies]` 保持为纯 `{ daoli-wen-ti, daoli-wen-li }`；Wave 7 仅在 `[dev-dependencies]` 新增 `daoli-smt` 与 `daoli-core`，用于 CLI 示例与端到端测试。

---

## 2. Rank-0 `#[]` 核心母律：`BeliefFilter.lean`

Wave 7 提交：`a0be6a6577483d0d9f5dc51463a5642008fbeae8`（[`formal/Dao/Core/Kernel/BeliefFilter.lean`](../../../formal/Dao/Core/Kernel/BeliefFilter.lean)；1035 行，102 条 camelCase/PascalCase 声明）。

- **公理与卫生：** Rank-0 仅依赖 `Init`，`./lakew build Dao.Core.Kernel.BeliefFilter` 零错误零警告；全模块 `Lean.collectAxioms` 检查 **`TOTAL=427 WITH_AXIOMS=0`（含编译器自动生成的辅助声明；非辅助声明 `325` 条，全部严格 `#[]`）**，零 `propext`、零 `Classical.choice`、零 `Quot.sound`、零 `sorryAx`；开启 `autoImplicit false`、`genInjectivity false`、`backward.match.sparseCases false`；零 `.injEq` / `deriving Repr` / 下划线命名。

| 主题 | 核心声明（精确名） | 作用 |
|---|---|---|
| **1. 信念滤波与伽罗瓦伴随** | `BeliefSet`, `SubBelief`, `SameBelief`, `NonemptyBelief`, `ObsStep`, `ObsStep.toProcess`, `beliefNext`, `ObsPolicy`, `beliefFrom`, `beliefAlong`, `ObsRun`, `memBeliefAlongIffObsRun`, `postBelief`, `preObs`, **`beliefForwardPostSubIffPre`**, `beliefGaloisUnit`, `beliefGaloisCounit` | 给出信念沿观察历史的精确更新语义（`memBeliefAlongIffObsRun`），并零公理证明前向更新与单步观察前像的伴随：`post B ⊆ X ↔ B ⊆ preObs X`。 |
| **2. 丢历史全纤维无损判据与 4 态反例** | `obsFiber`, `FiberLift`, `RevFiberComm`, `FullFiberUpdate`, **`historyLosslessIff`**, `historyLosslessPrefix`, `historyLosslessAlongRun`, `fiberLiftNotRevFiberComm`, `revFiberCommNotFiberLift`, `RevealState`, `RevealObs`, `RevealAct`, `revealObsFn`, `revealStepFn`, `revealSystem`, `revealSafe`, `revealHistoryPolicy`, **`historyDropBreaksSafetyWitness`** | 刻画固定动作 `a` 下「从整条上一观测纤维 `obsFiber o` 出发经 `a` 到达 `o'` 仍覆盖整条 `obsFiber o'`（全纤维无损）」的充要交换条件 `RevFiberComm`（并给出与 `FiberLift` 方向互不可推的分离见证）。在 `ONE-WEN.zh.md` 的「明示零 / 明示一 → 现在选」场景（含起点、`showZero`/`showOne`/`pickZero`/`pickOne` 4 个活跃后起态与 `bad`）上，证明带历史策略对一切容许运行安全，而**每一个**步数索引无记忆策略 `Nat → RevealObs → RevealAct` 及纯无记忆策略 `RevealObs → RevealAct` 必被击穿。 |
| **3. 无选择公理的显式安全证书** | `ExplicitBeliefPolicy`, `AdmissibleAct`, `BeliefGuardOp`, `beliefGuardOpMono`, `WinningBelief`, `winningBeliefUnfold`, `postFixedSubWinningBelief`, `beliefAtHist`, `obsPolicyFromBelief`, `memBeliefAtHistIffObsRun`, `GuardPreserving`, **`winningBeliefGfpSafe`**, **`safePolicyFromWinningBelief`**, `safePolicyIffWinningBelief` | 直接基于 [`Fixpoint.lean`](../../../formal/Dao/Core/Kernel/Fixpoint.lean) 的最大不动点构造 `WinningBelief`；针对**给定（supplied）**的显式动作选择函数 `ExplicitBeliefPolicy` 完全绕开 `Classical.choice`，证明在 `WinningBelief` 内可沿所有步数 `n : Nat` 维持 `Safe`。 |
| **4. 最粗探针与不可逆期限见证** | `extendObs`, `Refines`, **`CoarsestProbe`**, `extendObsPreservesOld`, `coarsestProbeOfDecidable`, `coarsestProbeMinimal`, `coarsestProbeSeparatesSplit`, `CutState`, `CutObs`, `CutAct`, `cutObsFn`, `cutStepFn`, `cutSystem`, `cutSafe`, `cutBeforeHistoryPolicy`, `cutStartBelief`, `cutBeforeInv`, `cutBeforeRunInv`, **`deadlineIrreversibleWitness`** | 为 `FiberSplit` 分裂对构造保留旧观察且最小的可判定扩展窗 `(obs, probe)`；并在截断前后读数完全相同（`cutObsFn (.pre b) = cutObsFn (.post b)`）的有限系统上，证明截断前盲策略仍可保安全，且**量词序为 `∀ b, ∃ sel : ExplicitBeliefPolicy, WinningBelief ... (fun s => s = .pre b)`**，截断后则对任何 `b` 都不存在任何显式选择子或 `ObsPolicy` 能保安全。 |

> **集成状态：** Phase B 已将 `import Dao.Core.Kernel.BeliefFilter` 接入 [`formal/Dao/Core/Kernel.lean`](../../../formal/Dao/Core/Kernel.lean)（并经 `Dao.Core` 纳入 `Dao.Test.Axioms`）与 [`formal/INDEX.md`](../../../formal/INDEX.md)。

---

## 3. 「懂」与「说」：Rust 内核外分析 API

两套模块均维持 **`#![no_std]` + `alloc` + `#![forbid(unsafe_code)]` + 零浮点**。

### 3.1 「懂」：安全内联 `Reach::In` 与前提消融证 `悖`

Wave 7 提交：`ae5ea95085ee3c6d0a54f0c83a55234589b01721`（[`shift.rs`](../../../wen/crates/daoli-wen-dong/src/shift.rs) 升级 + [`ablate.rs`](../../../wen/crates/daoli-wen-dong/src/ablate.rs)、[`dong_ablate.rs`](../../../wen/crates/daoli-wen-dong/tests/dong_ablate.rs)；`cargo test -p daoli-wen-dong` 通过 80/80，含 7 项新测试）。

- **`shift`（移境与同单元内联）**：
  - `ShiftOptions { pub inline_interior: bool }`（默认 `false`，保持既有 `drop_entry` 与 S6 行为不变）
  - `drop_entry` / `drop_entry_inlining` / `drop_entry_with_options`
  - `inline_same_unit_in(view, pool, home, term, fuel) -> Result<Tm, DongError>`：**严格同单元边界**——仅内联 `at.face == home` 且 `Reach::In`（`内`）且 `Body::Shown` 且非 `Ind`/`SelfInd` 的项；绝不泄露跨单元私有体、`Body::Hidden`、`Body::Posited` 或归纳定义内部；带环检测（报错 `DongError::InteriorItem`）。
  - 在 `bound < n` 时执行安全 η-展开，消解 `shift.rs` 中两处可解的 `NotYet` 路径，但仍须经 `Store::lin` 核验。
  - `dropped_claim(pool, tel, k, fuel) -> Result<Claim, DongError>` 构造「去掉第 `k` 项后的断言」供反证使用。
- **`ablate`（前提消融与 `悖` 认证）**：
  - `AblationStatus`：`Eliminable(Verdict)` | `HoleLeft { drop_class, holes, residual_law, obligations }` | `InStatement { obligations }` | `Unread`
  - `AblationPlan { law, entry_idx, status, dropped_claim }`
  - `plan_ablation(store, pool, law, entry_idx, fuel)` 与 `plan_ablation_with(store, pool, law, split, entry_idx, options, fuel)`
  - `ablate_all_entries(store, pool, law, fuel) -> Result<Vec<AblationPlan>, DongError>`：逐项扫描整条定理的依赖语境，区分闲置、仅证明使用与陈述依赖。
  - `certify_ablation_bei(store, pool, law, entry_idx, counter_unit, counter_item, fuel) -> Result<Verdict, DongError>`：
    - 对**不可信**候选反例单元执行 `Witness::recheck` / `Store::lin` / `Store::recheck_twin` 排练；
    - 拒绝 `Body::Posited` 与携带 `Wall::YUN`（非停机 `Fix`）的反例，强制 `ShapeError::NotARefutation` / `NotFalsum` 与针对 `dropped_claim` 的转换匹配（不符报 `ShapeError::NotOpposite`）；并传播 `Budget`/`TooDeep`/`Capacity` 错误；
    - 对未提交反例拒绝洗白 `dropped_claim` 的墙（若 `!meta.wall.contains(dropped_wall)` 报 `CommitError::TaintDropped`）；对已提交反例单元走 `verdict::attest_bei`；
    - 仅在内核接受且无 `Wall::YUN` 时返回可对未改写 `store` 独立复检的 `Verdict::Bei`（`悖`）。

### 3.2 「说」：纤维分裂 `缺`、最粗 `验` 探针、有限信念、期限与三层前沿

Wave 7 提交：`435e89dedbaca3ecf7acf7ca802075a986af32dc`（[`probe_split.rs`](../../../wen/crates/daoli-wen-dong/src/probe_split.rs)、[`shuo_split_belief.rs`](../../../wen/crates/daoli-wen-dong/tests/shuo_split_belief.rs)；`cargo test -p daoli-wen-dong` 通过 79/79，含 6 项新测试）。

- **纤维分裂认证（`缺`）**：
  - `certify_fiber_split_que(store, pool, claim, context_len, pos_unit, pos_item, neg_unit, neg_item, fuel) -> Result<Verdict, DongError>`
  - **实现细节说明**：由于输入的是尚未提交至 `store` 的不可信 `CandidateZi<Xing>` 单元，函数先显式拒绝任一半的 `Body::Posited` 与 `Wall::YUN`（非停机 `Fix`），再经 `Verdict::Que::recheck`（内部走 `Store::lin` / `Store::recheck_twin`）逐一核验两半各自节点；互换、重复、损坏、带污、非 `falsum`、语境超长或偏离 `claim` 一律拒绝（已提交条目仍对应 [`verdict::attest_que`](../../../wen/crates/daoli-wen-dong/src/verdict.rs)）。
- **最粗分离探针（验路，恒带 `Wall::YAN`）**：
  - `WorldTrace`、`CoarseProbe`（强制标注 `Wall::YAN`）、`ProbeFrontier`（`NoSplit` | `WindowMismatch` | `SingleFeature(Vec<CoarseProbe>)` | `NoSingleFeatureSuffices { unseparated_pairs, partial_probes }`）
  - `extract_coarsest_probe(world_a, world_b)`、`extract_probe_frontier(worlds)`
- **有限信念滤波与期限警报**：
  - `BeliefState`、`BeliefTransition`、`HistoryVsMemoryless`、`obs_fiber`、`step_belief`（精确计算 `step_reachable ∩ obs_fiber`）
  - `compare_history_vs_memoryless(sys, init, actions, obs_seq, safe_states)`
  - `DeadlineSpec`（`Declared { last_safe_step, irreversible_action }` | `Undeclared`）、`DeadlineAlert`（`MustAskBefore(usize)` | `Missed(usize)` | `Undeclared`）、`evaluate_deadline`：**未声明期限绝不猜测**。
- **三层帕累托前沿与显式 `愿` 立向（无默认赢家）**：
  - `FrontierEntry`、`wall_purity_rank`、`three_layer_frontier`（复用 [`speak::frontier`](../../../wen/crates/daoli-wen-dong/src/speak.rs)，综合墙纯度、缺失义务数与一般性秩，输出前沿而非单一赢家）
  - `StancePreference`（`PreferPureWall` | `PreferFewestMissing` | `PreferMostGeneral`）、`YuanStance`、`SelectedByStance`、`StanceError`（`MissingYuanWall(Wall)` | `EmptyFrontier` | `DuplicateCandidateIdx(usize)`）
  - `select_with_yuan_stance(frontier, stance)`：拒绝不含 `Wall::YUAN` 的立向与重复 `candidate_idx`；选中结果强制并入 `Wall::YUAN`，并显式列出全部 **`sacrificed_alternatives`**。

> **集成提示：** `dong-core-upgrade` 与 `shuo-split-belief` 各自只修改了 `wen/crates/daoli-wen-dong/src/lib.rs` 以导出 `pub mod ablate;` / `pub mod probe_split;`，合入时按顺序保留两处导出即可。

---

## 4. `wen_dong_shuo` CLI 速查与三大现实场景

Wave 7 提交：`65a9ef1a6ea7232533ec288106cee8c27c37172d`（在 `97ba3c2db4b3510ff3b5c8e6b3749f840fffb45a` 之上修复审阅 #131 的全部 4 项问题；[`wen_dong_shuo.rs`](../../../wen/crates/daoli-wen-dong/examples/wen_dong_shuo.rs) 与 [`dong_shuo_e2e.rs`](../../../wen/crates/daoli-wen-dong/tests/dong_shuo_e2e.rs)）。

```bash
# 1. 懂：拆解真实 .gwen 定理的依赖语境、引用与移境消融
cargo run --quiet --manifest-path wen/Cargo.toml -p daoli-wen-dong --example wen_dong_shuo -- \
  dong wen/examples/general/canon/05_alignment_canon.gwen --law 渔步守账 --drop 3 --readable --json

# 2. 说：在给定语料与处境下搜索候选前沿；--stance 仅接受 pure-wall | fewest-missing（未知值报错退出）
cargo run --quiet --manifest-path wen/Cargo.toml -p daoli-wen-dong --example wen_dong_shuo -- \
  shuo --corpus wen/examples/general/canon/05_alignment_canon.gwen --situation <sit.gwen> --stance pure-wall --readable --json

# 3. 运行三大真实场景（schema: "wen-dong-shuo/v1"）
cargo run --quiet --manifest-path wen/Cargo.toml -p daoli-wen-dong --example wen_dong_shuo -- \
  scenario <fishery|prefix-probe|brake-drift|all> --readable --json
```

> **Phase B 已接线说明：** [`wen_dong_shuo.rs`](../../../wen/crates/daoli-wen-dong/examples/wen_dong_shuo.rs) 现已直接调用 `daoli_wen_dong::ablate`（`plan_ablation_with`、`ablate_all_entries`）与 `daoli_wen_dong::probe_split`（`extract_coarsest_probe`、`compare_history_vs_memoryless`、`evaluate_deadline`、`three_layer_frontier`、`select_with_yuan_stance`），并移除了 Phase A 暂用的局部辅助函数 `find_coarsest_feature_probe` 与 `step_belief_set`。

### 4.1 三大真实场景（区分内核复检、有限模拟与 P2 预言机证书，零硬编码假判决）

| 场景 | 语料（`main` 既有 `.gwen`） | 核心检验与实测结果（`scenario all --json`） |
|---|---|---|
| **`fishery`**<br>小湖捕鱼与不可逆期限 | [`canon/05_alignment_canon.gwen`](../../../wen/examples/general/canon/05_alignment_canon.gwen) + 双世界渔场单元 | 内核复检：`split_verdict: 缺`（`recheck_ok:true`, `witnesses:2`, `wall_bits:0`）；`shift(渔步守账, drop 3): ProofOnly/未`（`recheck_ok:true`, `wall_bits:0`）；`speak`: 辨认渔步守账为 `定`（`matched_ledger_ding:true`）。P2 预言机：`daoli-smt` `QF_LRA` 求解 `1 <= steps <= 4 && 4 - 1 * steps < 3` 得 `BEI/悖`（`steps:2`, `wall_bits:0`，整数上取整零浮点）。有限模拟：探针 `brood_at_least_3_before_close`（`wall: 验`, `wall_bits:1`）；期限 `last_safe_step=1`, `missed_at_step=2`（`MustAskBefore(1)` / `Missed(1)`）。 |
| **`prefix-probe`**<br>前缀监控分裂与主动探针 | [`finite_log_readable.gwen`](../../../wen/examples/general/finite_log_readable.gwen) + [`canon/01_kernel_canon.gwen`](../../../wen/examples/general/canon/01_kernel_canon.gwen) + 7 态共享观测单元 | 内核复检：`shift(分裂纵险轨, drop 8): ProofOnly/未`（`recheck_ok:true`, `wall_bits:0`）；`明示零/明示一 → 现在选` 得 `split_verdict: 缺`（`recheck_ok:true`, `wall_bits:0`）。P2 预言机：`FiniteExhaustiveOracle`（`PrefixSplitTrace`）得 `BEI/悖`（`wall_bits:0`）。有限模拟（对齐 `BeliefFilter.lean` 共享决策观测 `obs=3`：`pickZero(3)` 与 `pickOne(4)` 均发射 `obs=3`）：`compare_history_vs_memoryless` 沿真实两步轨 `[1,3]` / `[2,3]` 得 `history_strictly_better:true`、`history_next_safe:true`（`{3}` 动作 0→`{5}`，`{4}` 动作 1→`{5}`）vs 无记忆纤维 `obs_fiber(3) = {3,4}` 任一动作均撞坏态 `6`（`memoryless_act0_hits_bad:true` / `memoryless_act1_hits_bad:true`）。 |
| **`brake-drift`**<br>模糊阈值漂移与正槛刹车治理 | [`ideal_wen_scale_drift.gwen`](../../../wen/examples/general/ideal_wen_scale_drift.gwen) + [`canon/05_alignment_canon.gwen`](../../../wen/examples/general/canon/05_alignment_canon.gwen) | 内核复检：`shift(阈上顺律, drop 3): ProofOnly/未`（`recheck_ok:true`, `wall_bits:0`）；`speak`: 辨认限期刹可解为 `定`（`matched_sunset_ding:true`）。P2 与编译核验：`GradableDriftTracker`（`x=5`, `[2,4]→[4,7]→[6,8]`）报 `DriftInvalidation / QUE(缺)`，且其吐出的 `witness_gwen` 实测经 `GeneralSession` 编译通过（`witness_gwen_compiled:true`, `wall_bits:0`, `dual_edition_verified:true`）；`daoli-smt` 在 `(17/3, 41/7)` 给出纯 `理` 漂移见证 `BEI/悖`（`witness_x: 121/21`, `wall_bits:0`, **`zero_li_ju:true`**）。规范边界 `独 ⊭`：从存储读取两项**相容性质**的真实墙（均为 `理`/`0`）——`限期刹可解`（到期可解路径）与 `正槛刹不可撤`（启后禁投票撤回且存在 `引刹` 自环，`blocks_timer_expiry:false`，不等同永不到期）；`no_default_winner:true`, `requires_yuan_stance:true`, `required_wall: 愿`, `selected_winner:null`。 |

> **字段诚实性注记：** `brake-drift` 的 JSON 键已从初版 `zero_axioms` 改名为 **`zero_li_ju`**，因为代码实际检查的是见证文本不含 `立据`（而非 Lean 公理检查）。

### 4.2 反硬编码泛化检验：`水库蓄水 / reservoir_hold`

[`wen/crates/daoli-wen-dong/tests/dong_shuo_e2e.rs`](../../../wen/crates/daoli-wen-dong/tests/dong_shuo_e2e.rs) 即时通过 `GeneralSession` 编译一个**在 `wen_dong_shuo.rs` 中从未出现的新域名**（`水库蓄水 / reservoir_hold`，核心定理 `库容守余`），全程运行通用 `telescope`、`usage`、`shift`、`recognize` 与 `speak`：

- `unused=[2]`：`Unused` → `定`（`Verdict::recheck` 为 `Wall::LI`）；
- `drop[3]`：`ProofOnly` → `未` + 残余律（`Verdict::recheck` 为 `Wall::LI`）；
- `recognize` 与 `speak` 泛化识别 `库容守余` 为 `定`（`Wall::LI`），且 `store.log().len()` 前后不变。

---

## 5. 诚实边界与开放欠账

1. **`未` ≠ `定`，也 ≠ `缺`/`悖`**：搜索没找到证明或反例只能报 `未`（`unmapped_yet`）并附义务清单（`recheck_ok` 仅在实检见证数 `> 0` 且全通过时为 `true`）；`缺` 与 `悖` 必须有经 `Store::lin` / `recheck_twin` 复检的非 `Posited`、非 `Wall::YUN` 见证。有限载体外通常落入 `未`。
2. **模世之界（`验 ⊭`）**：探针与观测结论恒带 `验` 墙；前提在现实世界是否成立、有限日志是否隐藏分裂，属于现场辨认，不由纯 `理` 证明替代（参见 [`FiniteLog.lean`](../../../formal/Dao/Core/Kernel/FiniteLog.lean)）。
3. **律义之界（`独 ⊭`）**：纯动力学与帕累托前沿不产出默认赢家；单数选择必须显式引入带 `Wall::YUAN` 的 `YuanStance` 并公开 `sacrificed_alternatives`（参见 [`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean)）。
4. **结构性的懂 ≠ 人的懂**：`daoli-wen-dong` 只刻画受控《文》已核验项内部的结构依赖、移境缺口与反例认证；是否等价于人类的理解仍为开放问题。
5. **P3 与外部试验开放欠账**：
   - **P3 延后**：跨单元通用自动证明合成、Lean ↔ 《文》自动陈述等价证明与大规模索引搜索均未启动；
   - **主干实证账本边界（见 [`docs/LOOP.md`](../../LOOP.md)）**：`L5` 为 **`partial`**：`TR2` I 与窄化后的 `AD1` II-A 成立；`v5` 的 `20` 对中有 `7` 对 `W1` 分裂，只有 `2` 对时序干净，且靠事后针对漏洞写的探针分开，不关闭外部 OSS II-B；形式 `FiniteLog` 定理独立成立；**`L10`**（`MIR-RRI-1/2/3` 已败、`MIR-HW-1-AI` 已撤回、`git-decision-audit-v1` 为 `WEI`、真人支线不做，改用不测人类理解的[机检遥测](../../../empirical/mirror/machine-check-log-v1/RESULTS.md)）与 **`L11`**（外部三家模型[实跑](../../../empirical/agents/l11-external-llm-v1/RESULTS.md)已完成，结果混合，`Q14` 正向半边仍开；真人制度支线不做，真人样本为 `0`）均保持 **`open`**。
6. **检验范围声明**：Wave 7 各分支仅跑了各自聚焦验证（`BeliefFilter.lean` 单模块构建与全模块公理审计；`daoli-wen-dong` 单元测试与 `dong_shuo_e2e`；`daoli-wen-skin` lib + `general_compiler`；`wen_dong_shuo scenario all --json`）。**阶段末全量已于 2026-12-22 在 `3050b68203` 上跑过一次**：Lean 构建与测试通过；`run_wen4_all.mjs` 37 道门中 35 道通过；`cutover_verify.py --with-lean --with-cargo`、`mirror/tests` 与 `wen/tests` 各有一项未过。红项是 `daoli_seed_wasm` 超出 1 MiB、referee 示例在 `-D warnings` 下编译不过、`L5`/`L8` 取数绑定过期，以及 Mathlib 导出在高负载下超时，已在 `main` 上逐项修好并单独重跑通过。随后合入原 `canon_05_shengsheng_boundary.gwen`（现归入 `canon/06_shengsheng_boundary.gwen`）与 12 条 `ShengshengBoundary`/`BeliefFilter` 桥（一般桥 `49 → 61`，`GeneralCorpus` `420 → 457` 锥、`nanoda_bin` `16,991` 总核验声明；现役总数见 `wen/bridges/general/general_bridges_ledger.json`）；修好与后续合入之后**全量未跑，等与并发「数学立骨」线（`2be7c38b`）都合完 `main` 后统一跑一次**。
