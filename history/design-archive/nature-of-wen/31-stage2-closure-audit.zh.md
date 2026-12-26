# Stage 2 收口总审计与验证门禁报告（Closure & Verification Audit）

> **日期：** 2026-12-17  
> **角色：** Stage 2 Convergence & Verification Gatekeeper  
> **总裁决：** **`HOLD` — 暂不签署 Stage 2 完结，继续冻结 Exp D 真实采样与 `FREEZE-SPEC-EXP-D.json` 签发。**  
> **上游依据：** [`32-stage2-astra-review.zh.md`](32-stage2-astra-review.zh.md) · [`30-wen4-vs-v5-disposition.zh.md`](30-wen4-vs-v5-disposition.zh.md) · [`exp_b/SURFACE-SPEC.zh.md`](../../../history/design-archive/nature-of-wen/exp_b/SURFACE-SPEC.zh.md) · [`exp_b/M-AUDIT-KIT.zh.md`](../../../history/design-archive/nature-of-wen/exp_b/M-AUDIT-KIT.zh.md) · `exp_d/README.zh.md` *(2026-12-18 已退役)*

---

## 一、总体裁决与核心结论

尽管 Stage 2 五条并行产出线均已完成交付，且**冻结基线指纹与全部聚焦脚本/单测检查均退出 `0`**，但本闸门依据以下三项硬性事实裁定 **`HOLD`**：

1. **独立红队（Codex Astra High）检出 `5 P0 / 10 P1 / 2 P2`（[`32-stage2-astra-review.zh.md`](32-stage2-astra-review.zh.md)）：** 暴露 `Exp B v3` 提取依赖并集替代、空 `slot_ref` 广播绕过 `actualInD`、`AdmittedDomain` / `eff_termination_proved` 默认放行、事后篡改 Python `Obligs` 对象的独有捕获不可信（`P0-01`..`P0-04`），以及 V5 §2.6 对 `StageMigration` 五项迁移守恒律的 `[已证]` 范围过强（`P0-05`）。
2. **`STOP-2` 人工审计与 `commit_T` 尚未闭环：** `M_AUDIT` / `R_AUDIT` / `R_comp` 仍为 `PENDING_REAL_HUMAN_TIMING`（守 [`DE-31`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L145) 严禁伪造工时），且 `FREEZE-SPEC-EXP-D.json` 按规程未提前写入。
3. **共享工作区存在并发 `formal/` 脏改冲突：** 当前工作树（`HEAD = a1fe51a979a0b5858b86ca2d97e195d5cba14151`）含多会话并发修改的 Lean 模块与配置文件（`git_working_tree_clean = False`），尚待隔离合入与阶段末全量构建验证。

---

## 二、冻结文件 SHA-256 核验与五线交付物抽检

### 1. 冻结基准文件逐字节校验（`shasum -a 256` 实测）

| 文件 | 预期指纹前缀 | 实测完整 SHA-256 | 结论 |
|---|---|---|---|
| [`exp_b/cost_counter.py`](../../../history/design-archive/nature-of-wen/exp_b/cost_counter.py) | `5d82a05e...` | `5d82a05e53edd7fa861d9f921f45847ee6a71f9f9d8d0a762ba1f68a84b53bfd` | **逐字节未改（MATCH）** |
| [`exp_b/d_ledger.py`](../../../history/design-archive/nature-of-wen/exp_b/d_ledger.py) | `fb153200...` | `fb15320020d8a7183c7c9312e04aa53d97088a7367f3581becc87c116ad0def3` | **逐字节未改（MATCH）** |

### 2. Stage 2 五线并行产出抽检

| 并行线 | 关键产出 | 抽检核验结果 | 已知限制 / 附注 |
|---|---|---|---|
| **`wen-surface-grammar`** | [`exp_b/surface_wen.py`](../../../history/design-archive/nature-of-wen/exp_b/surface_wen.py)、[`exp_b/tb1_tb3_examples.wenv5`](../../../history/design-archive/nature-of-wen/exp_b/tb1_tb3_examples.wenv5)、[`exp_b/SURFACE-SPEC.zh.md`](../../../history/design-archive/nature-of-wen/exp_b/SURFACE-SPEC.zh.md) | 覆盖 `UseDecl`(15)+`AdmittedDomain`(6)+`OpenSlot`(11)+`Obligs`(6)+`CheckerRecord`(3) 共 `41` 字段；`0` 裸 `assert`、`0` 浮点、`m_loc=1390`；`14/14` 正向往返与 `26/26` 负向闭锁通过。 | 在线调用 `d_phi.extract_obligs_from_lean`，须待 `P0-01` 修复后方可用于真实 Lean 语义提取。 |
| **`expd-harness-builder`** | `exp_d/schema.py`、`arms.py`、`mcnemar.py`、`runner.py`、`test_exp_d_harness.py`、`README.zh.md` *(已退役)* | 纯 stdlib + `exp_b`，精确 `Fraction` 计算二项 McNemar 与 $G_D$ 四态（`PROTOCOL_INVALID -> DEFEATED -> INCONCLUSIVE -> PASS`）；强校验 `intake_commit > commit_T`、`submitted_at_sha < outcome_reveal_sha` 与四大历史语料零重叠；`13/13` 单测 PASS。 | 严格标为 `SYNTHETIC_HARNESS_SELF_TEST_ONLY`（`DE-31`），非实证 Exp D 数据。 |
| **`wen4-disposition-audit`** | [`30-wen4-vs-v5-disposition.zh.md`](30-wen4-vs-v5-disposition.zh.md) | 对照 `statement_fidelity_ledger.json`（`84/172`）、`exec_noop_ledger.json`（`368/4,038`）、`bridges_ledger.json`（`27` 桥 `3/6/16/2`）、`ShengshengFromWen.lean`（`5` 定理 `#[]`）、`mirror/wen4_bridge.py`（`L4` 双 WASM）、`wen/wen-native/*`（`31` 单元/`1,097` 条目），明确 `(A)/(B)/(C)` 分类与 `STOP-1`/`STOP-5` 双分支。 | 无；严格禁止把 `wen4` 骨架或静默丢句链带入 V5。 |
| **`human-audit-kit`** | [`exp_b/M-AUDIT-KIT.zh.md`](../../../history/design-archive/nature-of-wen/exp_b/M-AUDIT-KIT.zh.md)、[`exp_b/record_m_audit.py`](../../../history/design-archive/nature-of-wen/exp_b/record_m_audit.py)、`exp_d/freeze_cutoff_t.py` *(已退役)* | `M_AUDIT` 严守待填状态（拒绝 `0`/占位符/同人自审）；`record_m_audit.py --self-test` 复核 `R_LOC=71/24`、`R_SPEC=3/1`、`R_AUDIT` 上界 `3/1`；`freeze_cutoff_t.py --dry-run` 校验 `32` 锁文件与历史语料且未提前落盘 `FREEZE-SPEC-EXP-D.json`。 | 实测 `git_working_tree_clean = False`，暂不可签发 `commit_T`。 |
| **`stage2-astra-review`** | [`32-stage2-astra-review.zh.md`](32-stage2-astra-review.zh.md) | `cx -m astra -e high --fresh` 独立红队并逐行对照仓内文件核验：`12` 条 `SerialStream` `#[]` 定理数学子集成立，但对 Stage 2 裁定 **`HOLD`（`5 P0 / 10 P1 / 2 P2`）**。 | 直接阻断签署与 Exp D 解冻（详见第四节）。 |

---

## 三、聚焦机器核验实测记录

> **验证尺度说明（守全局规则）：** 共享机器当前并发工作多（实测 `uptime` load averages `8.52 8.28 8.15`），本次仅运行改动与门禁所需的**聚焦检验**，**未运行**全量 `./lakew test` 与完整 `run_wen4_all.mjs`（留待阶段末最后一次合入后统一执行）。

| # | 检查命令 | 退出码 | 实测关键输出 |
|---|---|---:|---|
| 1 | `python3 -B -O docs/design/nature-of-wen/exp_b/surface_wen.py` | `0` | `Round-trip & live eval_use checks: 14/14`；`Negative fail-closed checks: 26/26`；`asserts=0, floats=0, bad_imports=0, long_lines=0, m_loc=1390`；`VERDICT: PASS` |
| 2 | `python3 -B -m unittest discover -s docs/design/nature-of-wen/exp_d -p "test_*.py"` | `0` | `Ran 13 tests in 0.533s` — `OK`（`SYNTHETIC_HARNESS_SELF_TEST_ONLY`） |
| 3 | `python3 -B -O docs/design/nature-of-wen/exp_b/record_m_audit.py --self-test` | `0` | `AST hygiene: asserts=0, floats=0, long_lines=0`；`R_LOC=71/24 (~2.95x)`、`R_SPEC=3/1 (~3.00x)`、`ceiling=3/1 (~3.00x)`、`unique_captures=13`；`Boundary algebra & validation failures: 0` |
| 4 | `python3 -B -O docs/design/nature-of-wen/exp_d/freeze_cutoff_t.py --dry-run` | `0` | `git_head: a1fe51a979a0b5858b86ca2d97e195d5cba14151 (git_clean=False)`；`locked_file_count: 32`；`manifest_sha256: 17e1bc54247b35ffeb0d095bd211fe708d7071c8ca8169a54eb2bc7566f5336`；`exp_b_v1_frozen_sha256_match=True`、`mir_rri_1_freeze_match=True`、`mir_rri_2_5_of_5_match=True`、`slice3_embedded_hashes_found=True`、`ast_hygiene_clean=True`、`freeze_spec_not_prematurely_written=True` |
| 5 | `python3 -B -O docs/design/nature-of-wen/exp_b/run_exp_b.py` | `0` | `Baseline cases passed: 13/13`；`Semantic mutations passed: 9/9`；`Parity cases caught by BOTH: 3`；脚本输出 `S2-A: CLEARED`（`unique_captures = 7 + 6 = 13`，**已被 Astra `P0-04` 标记为待重测**）；`S2-B: NOT_TRIGGERED_PENDING_R_AUDIT` |
| 6 | `python3 -B -O docs/design/nature-of-wen/exp_c/verify_v5_fsm.py` | `0` | `Exp C V5 FSM Self-Check PASS | LOC=296 (<300) | ast_asserts=0 floats=0 bad_imports=0`；`Total checks passed: 62`（非阻塞自检，存在 Astra `P1-08`..`P1-10` 与 `P2-02` 缺陷） |
| 7 | `python3 -B -m unittest mirror.tests.test_thermometer mirror.tests.test_shengsheng_thermometer mirror.tests.test_wen4_bridge` | `0` | `Ran 43 tests in 25.517s` — `OK` |
| 8 | `python3 -B -O formal/scripts/check_architecture.py` | `0` | 退出码 `0`（静默通过：仓内分层与导入拓扑合法） |
| 9 | `python3 -B -O wen/scripts/cutover_verify.py --static-only` | `0` | `overall_ok: true`, `gates_passed: 14/14`, `canonical_files_checked: 201`, `links_checked: 8393`, `broken_count: 0`, `wen_bridges_ledger: 27` |

---

## 四、开放 `P0`/`P1`/`P2` 阻塞与工作区并发 `formal/` 冲突清单

### 1. Codex Astra 检出的 5 项 `P0`（直接阻断 Stage 2 签署与 Exp D 解冻）

| 编号 | 锚点 | 核心缺口 | 闭环要求 |
|---|---|---|---|
| **`P0-01`** | [`exp_b/d_phi.py#L247-L277`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L247-L277) | `extract_obligs_from_lean` 计算跨声明 `type_tokens \| body_tokens` 并集充当 `proof_used`，可被类型签名、跨声明（如 `AgreeRefutesClosedCert.lean` 与 `Observation.lean` 合并）或字符串误满足。 | 接入 Lean elaborated declaration / 结构化导出判定真实证明项与分枝依赖，无法解析返回 `Unresolved`。 |
| **`P0-02`** | [`exp_b/d_phi.py#L594-L636`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L594-L636) | `fold_slot_receipts` 允许 `slot_ref == ""` 的主回执按 `(target_ref, unit, window)` 广播匹配所有分槽，单张 `r1:prim` 即可跳过 `tb1_actual_in_d` 等全部具名槽位使 `eval_use` 返回 `Valid`。 | 禁止空 `slot_ref` 广播至分槽与 `actualInD`，强制全 7 元 `BindingId` 与目标对齐。 |
| **`P0-03`** | [`exp_b/d_phi.py#L456`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L456), [`#L471`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L471), [`#L715-L733`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L715-L733) | `mk_use` 硬编码 `AdmittedDomain(*dom_spec, True, True)` 放行 `init_cover_ok` 与 `invariant_w_ok`；`eff_termination_proved is None -> eff_ok = True` 静默清零 `TAINT_EFF`；`eval_use` 放行分支未核对未消解 `WallTaint`。 | 三字段全部改为 fail-closed（未证即未决），明确未清 `WallTaint` 阻断规则。 |
| **`P0-04`** | [`exp_b/targets.py#L328-L591`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L328-L591), [`exp_b/RESULTS.zh.md`](../../../history/design-archive/nature-of-wen/exp_b/RESULTS.zh.md) | 关键 `S2-A` 负例直接篡改构造后 `Obligs` 对象或布尔旗标（如 `all_branches_recoverable=False`），且 `D-Phi` 独享 `actual_state`；`run_exp_b.py` 宣称的 `S2-A: CLEARED` 尚未经同源原始 Lean 源码变异重测证实。 | 将 [`exp_b/AUDIT-V3.zh.md`](../../../history/design-archive/nature-of-wen/exp_b/AUDIT-V3.zh.md) 与 `RESULTS.zh.md` 降标为 `S2-A: UNVERIFIED` 并完成同源对称重测。 |
| **`P0-05`** | [`26-blueprint-v5-final.zh.md#L146`](26-blueprint-v5-final.zh.md#L146), [`SerialStream.lean#L710-L753`](../../../formal/Dao/Core/Communication/SerialStream.lean#L710-L753) | V5 §2.6 将「五项运行时迁移守恒律」直锚为 `[已证 · Init 零公理]`，但 `StageMigration` / `migratePreservesSafetyAndNoSilentDischarge` 仅证投影 `ViabilityKernel` 安全搬运与作为输入前提传入的 `noSilentDischarge`。 | 立即拆分为「投影安全与条件性未履约保持 `[已证 · Init 零公理]`」与「五项运行时迁移合同 `[构造/规范]`」。 |

### 2. `P1` / `P2` 摘要（详见 [`32-stage2-astra-review.zh.md`](32-stage2-astra-review.zh.md#L72-L158)）

- **Lean 与 V5 蓝图边界（`P1-01`..`P1-03`, `P2-01`）：** Class 2b「三者缺一不可」超出已证（仅证联合充分性 + 1 反例）；`SameTimed` 的独立参照/时间可观察性与 `Reach_in` 非空属外部义务，且 `lossyFaceSealSwapCounterexample` 无 `.swap` 动作（真正 `.swap` 反例在 `CrossModelTransfer.lean`）；`RegenBayState` 实为静态观测细化消除既有 `FiberSplit` 见证；V5 §2.3 Class 5 `Axioms.lean` 锚点应校正为 `#L1634-L1639`（而非 `#L1485-L1489`），并补注 `dueFloorForcesDischargeByDeadline` 依赖 `ObligationProcessValid`。
- **Exp B 提取器 / 靶标 / `STOP-2`（`P1-04`..`P1-07`）：** 正则切片与词法器（字符串字面量/`namespace` 碰撞/巢套 `∀`/字面量黑名）不完备；`T-B2` `cumRegen_zero` 别名未直绑 `bayMultiSeasonZeroRegenEq`，`T-B3` 空像未保留独立 `Inconsistent` 分支；`D-Ledger` 的 `verify_lean_target`/比值检查/`refute` 显式推翻语义/同 `slot_id` 覆写待收紧；`STOP-2` 现行 `R_LOC=71/24`、`R_SPEC=3/1` 算术成立但未计入增量 Lean 与测试代码全口径，且真实 `M_AUDIT` 尚未计时。
- **Exp C 非阻塞存照缺陷（`P1-08`..`P1-10`, `P2-02`）：** [`exp_c/verify_v5_fsm.py`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py) 存在 `AttemptId`/`WorldId` 复用覆盖、越过 `DispatchedToHost`、忽略 `post_refutation`、`ReconciliationCut`/`Migrate`/`HumanReauthorize` 绕过及 `62/62` 自计分母加权问题。按 V5 §4 定位为非阻塞有限合成回归，不阻断 Exp D，但不得冒充并发/治理不变量已证明。

### 3. 共享工作区并发 `formal/` 冲突与脏工作树风险

`git status --short` 与 `git diff --stat` 实测显示，当前工作区在 `HEAD = a1fe51a979a0b5858b86ca2d97e195d5cba14151` 上叠加了**多条并行会话尚未提交的 `formal/`、`mirror/`、`empirical/` 与 `docs/` 改动**（共 `29` 个已修改跟踪文件及多组未跟踪新文件）：

- **并发 `formal/` 文件面：** 已修改 [`Core.lean`](../../../formal/Dao/Core.lean)、[`Alignment.lean`](../../../formal/Dao/Alignment.lean)（扩展导出至 17 个对齐模块）、[`GatedRuntime.lean`](../../../formal/Dao/Alignment/Runtime/GatedRuntime.lean)、[`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean)、[`Refinement.lean`](../../../formal/Dao/Alignment/Runtime/AuditGuard.lean)、[`ReflectiveAgency.lean`](../../../formal/Dao/Alignment/Quantitative/ReflectiveAgency.lean)、[`TimelyObservation.lean`](../../../formal/Dao/Alignment/Theory/TimelyObservation.lean)、[`Axioms.lean`](../../../formal/Dao/Test/Axioms.lean)（`+296 / -10` 行，跨会话追加大量 `SerialStream` 等 `#print axioms` 登记）、[`formal/layers.toml`](../../../formal/layers.toml) 与 [`formal/core-isolated/lakefile.toml`](../../../formal/core-isolated/lakefile.toml)；另有未跟踪新文件 `SerialStream.lean`、`CrossModelTransfer.lean`、`DecentralizedPersistence.lean` 与 `SovereignGovernance.lean`。
- **实际影响：** 虽然 [`check_architecture.py`](../../../formal/scripts/check_architecture.py) 退出 `0`（分层导入拓扑合法），但 [`26-blueprint-v5-final.zh.md#L124`](26-blueprint-v5-final.zh.md#L124) 已提示 `Axioms.lean` 全文件聚合构建曾受并行会话未完工模块牵连，且 `freeze_cutoff_t.py` *(已退役)* `--dry-run` 明确报告 **`git_working_tree_clean = False`**。在各并行 `formal/` 线独立合入 `main` 并完成阶段末 `./lakew build && ./lakew test` 之前，不得把当前脏工作树快照签发为 `commit_T`。

---

## 五、解除 `HOLD` 与解冻 Exp D 的最低前序门禁

1. **修正 V5 蓝图锚点与守恒范围（闭合 `P0-05`, `P1-01`, `P1-02`, `P2-01`）：** 修订 [`26-blueprint-v5-final.zh.md`](26-blueprint-v5-final.zh.md) §2.3 / §2.6，把五项运行时迁移合同拆回 `[构造/规范]` 并校正 Class 2b/Class 5/`swap` 锚点。
2. **封堵 `Exp B v3` 绕过并同源重测 `S2-A`（闭合 `P0-01`..`P0-04`, `P1-04`..`P1-06`）：** 禁止空 `slot_ref` 广播与默认放行，接入 Lean 结构化 elaboration 导出，从同源 Lean 源码与对称原始输入重测后，再重新签出 `S2-A`。
3. **完成全口径成本核对与真实 `M_AUDIT` 结算（闭合 `P1-07`）：** 由独立人类审阅者按 [`exp_b/M-AUDIT-KIT.zh.md`](../../../history/design-archive/nature-of-wen/exp_b/M-AUDIT-KIT.zh.md) 实地计时并运行 [`exp_b/record_m_audit.py`](../../../history/design-archive/nature-of-wen/exp_b/record_m_audit.py) 验证 $R_{\text{AUDIT}} \le 3 \land R_{\text{comp}} \le 3$。
4. **理顺共享 `formal/` 并发合入与阶段末全量门禁：** 各条并行 `formal/` 线清理合入 `main` 后，于阶段末执行一次全量 `./lakew build && ./lakew test`、`run_wen4_all.mjs` 及 `cutover_verify.py --with-lean --with-cargo`，确认工作树洁净后再运行 `exp_d/freeze_cutoff_t.py` *(2026-12-18 已退役)* 正式锁定 `commit_T`（`FREEZE-SPEC-EXP-D.json`）并开启 Exp D 前瞻样本收集。
