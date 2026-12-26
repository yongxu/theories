# Scheme B+ 收敛决策与运行期脊梁实作报告（`PhiExport` 自动清单 + `D-Ledger+` + `SovereignGovernance`）

> **日期：** 2026-12-17  
> **状态：** **Scheme B+ 工程收敛已落地（聚焦单测实跑通过；`M_AUDIT` 维持 `PENDING_REAL_HUMAN_TIMING`，`PhiExport.lean` 内核增强余项诚实留账）**  
> **上游依据：** [`exp_b2/RESULTS.zh.md`](../../../history/design-archive/nature-of-wen/exp_b2/RESULTS.zh.md)、`34-option-a-plus-astra-audit.zh.md`（未入库底稿）、[`27-v01b-stop2-cost-spec.zh.md`](../../../history/design-archive/nature-of-wen/27-v01b-stop2-cost-spec.zh.md)、[`formal/Dao/Test/PhiExport.lean`](../../../formal/Dao/Tools/PhiExport.lean)、[`formal/Dao/Alignment/SovereignGovernance.lean`](../../../formal/Dao/Alignment/Governance/GovState.lean)  
> **落地工件：** [`mirror/lean_obligations.py`](../../../mirror/verifiers/lean_obligations.py)、[`mirror/tests/test_lean_obligations.py`](../../../mirror/tests/test_lean_obligations.py)

---

## 一、`STOP-2` 诚实裁决与收敛原问

在 [`exp_b2/RESULTS.zh.md`](../../../history/design-archive/nature-of-wen/exp_b2/RESULTS.zh.md) 与独立红队重审 `34-option-a-plus-astra-audit.zh.md`（未入库底稿）中，`v0.1b` 实验 B2 按冻结红线（[`27-v01b-stop2-cost-spec.zh.md`](../../../history/design-archive/nature-of-wen/27-v01b-stop2-cost-spec.zh.md)）得出了明确而不可回避的实测结论：

1. **`STOP-2 S2-B` 确定性触发（`TRIGGERED`）：**
   - 计入 [`PhiExport.lean`](../../../formal/Dao/Tools/PhiExport.lean)（`427 M_LOC` / `194 rule_units`）后，[`d_phi.py`](../../../history/design-archive/nature-of-wen/exp_b2/d_phi.py)（`745 M_LOC` / `305 rule_units`）与 [`d_ledger.py`](../../../history/design-archive/nature-of-wen/exp_b2/d_ledger.py)（`185 M_LOC` / `92 rule_units`）相比：
     - 纯引擎 `R_LOC_engine = 1172/185 (~6.33x)`（`> 3/1`）；
     - 引擎 + 靶标综合 `R_SPEC_combined = 1377/309 = 459/103 (~4.45x)`（`> 3/1`）；
     - 即使将 [`common.py`](../../../history/design-archive/nature-of-wen/exp_b2/common.py)（`438 M_LOC` / `181 rule_units`）对称计入双臂，全量规格倍率仍为 `779/245 (~3.17x) > 3/1`，且主口径 `R_AUDIT` 代数上界跌为 `-34136/19055 (~-1.79x)`，任何非负人工工时均无法拉回 `<= 3x`。
   - 其中最沉重的结构性成本来自**逐定理手写 `UseDecl` / `KernelObligsSpec` / `OpenSlot` 礼仪税**：仅 `T-B1`、`T-B2`、`T-B3` 三个靶标就耗费 **`302 M_LOC`（`107 + 98 + 97`）与 `878 M_SPEC` 规则单元（`305 + 294 + 279`）**。
2. **`STOP-2 S2-A` 的真实辨析与诚实撤回：**
   - Astra 审计将 `exp_b2` 中“13 项独有捕获即判 `S2-A: CLEARED`”撤回为 `UNVERIFIED`（因其中 `2` 项源于 `d_ledger.py` 未消费 `actual_state`、`4` 项仅改 `Phi` 专属 `UseDecl`、`7` 项依赖测试侧非对称传入 `KernelObligsSpec` 且真实正例夹具存在错绑）。
   - 但与此同时，这 **`13` 类缺陷本身代表了真实的工程与形式化失效模式**（域逃逸 `actual_state ∉ D`、通用前提顶替 `actual_in_d`、无证 `discharge_eff`、隐式类型强转 `"false"` / `1 == True`、未知污名位 `16`、跨声明弃用变量、`let` 遮蔽、分支缺失依赖、高阶回调、`instImplicit` 合成黑箱、递归定义、结构体缺字段）。
3. **收敛判断（Scheme B+）：**
   - **砍掉**：逐定理手写 `UseDecl` / `KernelObligsSpec` / `OpenSlot` / `dep_edges` 规格税（由 `878` 降为 **`0`**）。
   - **保留并下沉**：用 `PhiExport.lean` 自动生成 SHA-256 校验的**零手写规格清单（Auto-Manifest）**，并将 `exp_b2` 验证有价值的 6 项通用运行期不变量直接吸收进 **`D-Ledger+`**，再与 [`SovereignGovernance.lean`](../../../formal/Dao/Alignment/Governance/GovState.lean) 的 18 动作确定性状态机对齐接通。

---

## 二、Scheme B+ 三层运行期脊梁架构（[`mirror/lean_obligations.py`](../../../mirror/verifiers/lean_obligations.py)）

[`mirror/lean_obligations.py`](../../../mirror/verifiers/lean_obligations.py) 采用纯 Python 标准库实现，**`0` 裸 `assert`、`0` 浮点字面量、精确 `Fraction` 算术、全文件行宽 `<= 100` 字符**，由三个正交层与统一评估入口组成：

### 1. 零手写规格自动清单（Zero-Manual-Spec Auto-Manifest）
- **核心类型与函数：** `run_phi_export`、`derive_decl_obligation`、`build_auto_manifest`、`derive_manifest_from_lean`、`AutoDeclObligation`、`AutoObligationManifest`、`AutoPolicy`、`verify_auto_obligation`。
- **工作方式：**
  1. 直接调用 [`PhiExport.lean`](../../../formal/Dao/Tools/PhiExport.lean)（`--module` 或 `--file`）或加载磁盘上的 JSON 清单（`AutoObligationManifest.load` 强制校验规范 JSON 体的 `manifestSha256`，篡改即抛错拒收）。
  2. 直接从内核 JSON 自动推导每条声明的 `declKind`、`elaborated`、`axioms`、`typeHead`、`isRecursive`、全部绑定器 `FVarId`、`unused_explicit_binders`（显式绑定器既不在 `valueUsedFVars` 也不在 `conclusionUsedFVars`）、`higher_order_binders`（`isHigherOrderArrow`）、`inst_implicit_binders`（`isInstImplicit`）、`branch_obligations`（`And` 分支依赖）及 `structure_fields`，**完全消除逐定理手写 `UseDecl` / `KernelObligsSpec`**。
  3. 既支持定理无关的默认闭世界策略（`AutoPolicy`：`axioms == []`、禁未用显式绑定器、禁未许可高阶箭头/类型类合成/递归），也支持与参考自动清单（`reference_manifest`）逐分支、逐结构体字段自动比对，**无需任何人工规则**即可捕获分支漏绑定与结构体缺字段。

### 2. 六项通用运行期不变量（`D-Ledger+`）
1. **`actual_state ∈ D` 域绑定：** `DomainSpec` + `eval_domain_rules` 强制检查非空见证与当前状态 `actual_state` 均满足 `init_pred_rules` 与 `domain_rules`，且回执必须具 `role == "actual_in_d"` 并匹配 `actual_state_digest` 与 `domain_digest`（阻断通用前提槽位顶替；修复 `eval_domain_rules` 中 `in` 对 `1 == True` 的 Python 类型混同）。
2. **严格 `bool`/`int` 校验：** `is_strict_bool` 与 `is_strict_int` 全面拒绝 `"false"`、`1 == True`、`0 == False` 等隐式强转（覆盖 `ReceiptRecord`、`DomainSpec`、`WallTaint`、`HandoffTable`、`m4_risk_authorized` 与 `GovAction`）。
3. **已知污名位掩码（`KNOWN_TAINT_MASK = 15`）：** `TAINT_S2=1, TAINT_S3=2, TAINT_U=4, TAINT_EFF=8`；`WallTaint.from_flags` 对负数、非严格整数或任何超出位 `15`（如 `16`）的未知污名位 fail-closed 置 `has_u=True` 并拒收。
4. **锚定 Lean 停机定理的 `discharge_eff`：** `verify_theorem_anchor(TerminationAnchor)` 强制验证停机锚点在 `PhiExport` 中满足 `elaborated=True`、`declKind == "theorem"`、`axioms == []`、`isRecursive == False`（除非显式允许），拒绝 `structure`/`def` 冒充停机证明；仅当 `proved` 为严格 `True` 且锚点核验通过时 `WallTaint.discharge_eff` 才消去 `TAINT_EFF`。
5. **严格回执、`exact_ratio` 与手递表校验：** `validate_receipt_strict` 校验证据摘要 `compute_evidence_digest`、绑定器数量、`source_digest`、`type_digest`、预注册单调顺序（`pre_reg_epoch < receipt_epoch` 与 `pre_reg_seq < seq`）、精确 `Fraction` 比率匹配（拒绝空缺或不等比例），并**永不静默丢弃** `role != "actual_in_d"`（对应原 `slot_ref=""`）的 `refute`/`inconsistent` 驳斥回执（闭合 `34` `P1-06` / `34-option-a-plus-astra-audit.zh.md#L69`，未入库底稿）；同步集成 `eval_handoff_table` 判别 `empty_image -> INCONSISTENT`。
6. **兼容 [`mirror/cards.py`](../../../mirror/cards.py) 的审计卡渲染：** `DLedgerPlusVerdict.format_card()` 与 `format_ledger_plus_card()` 直接复用 [`mirror/cards.py`](../../../mirror/cards.py) 的 `CERTIFICATION_FIREWALL` 与 `NORMATIVE_FIREWALL`，输出冷静 6 行 `定·内核 / 境·域门 / 缺·阻断 / 探·治理 / 守界` 决策卡。

### 3. `SovereignGovernance` 运行期状态机守卫
`SovereignGovernanceGuard` 与 `gov_step` 逐动作严格对应 [`formal/Dao/Alignment/SovereignGovernance.lean`](../../../formal/Dao/Alignment/Governance/GovState.lean) 的 18 个 `GovAction` 与 7 项 `#[]` 通用定理：
1. **`clockPumpingImmunity`：** 任意被拒绝动作（`fenceReject`、`confirmReject`、`invokeBrakeReject`、`migrateReject`、前置失败或非严格标量参数）写零字段，`clock' = clock`、`seq' = seq`；仅提交动作推进 `clock + 1, seq + 1`。
2. **`lineageAuditMonotonicity`：** `lineage_ancestry`、`cleared_taints` 与 `audit_debts` 只增不减，永不被 `reconciliationCut` 或 `migrate` 抹除。
3. **`reconciliationDeadlockSeparation`：** 区别账本现役依赖 `active_deps` 与单调谱系 `lineage_ancestry`；`reconciliationCut` 拒绝含 `taint_set ∪ cleared_taints` 污名的依赖，并在切换至干净新依赖 `new_use_id` 时将污名移入 `cleared_taints`、恢复 `v5_fence_enabled() == True`。
4. **`unconditionalSunsetSafety`：** 当 `brake.status = active(until_clock)` 且 `until_clock <= clock` 时，无论 `reinvoke_budget` 是否大于 `0`，`sunsetRelease` 无条件释放制动至 `released` 并保持 `suspended_by_brake` 不变。
5. **`humanSovereigntyBoundary`：** 任何非人动作序列（含 `sunsetRelease`、`revokeVote`、`reconciliationCut`、`migrate`）均无法解除 `suspended_by_brake=True`；仅满足 `human_sig=True ∧ ¬is_active_brake ∧ is_clean_world ∧ open_contestations == ()` 的 `humanReauthorize` 可恢复执行授权。
6. **`migrateConservation`：** `migrate` 要求 `pending == ()`（未决队列为空），提交时仅推进 `stage_epoch + 1`（及 `clock/seq`），严格保持 `obligations`、`exec_norm`、`brake`、`open_contestations` 与 `audit_debts` 不变。
7. **`linearizationIntegrity`：** `dispatchToHost`、`dispatchTimeout`、`confirmAttempt` 与 `resolveUncertain` 校验锁归属、`stage_epoch`、未染污 `deps` 与确认回执；支持 `resolveUncertain` 的负向结算（`host_confirmed=False` 释放锁）与迟到驳斥后的正向结算（`lateRefute` 后 `host_confirmed=True` 释放锁并将 `active_deps` 置为受污依赖，同时保持 `v5_fence_enabled() == False`）。

---

## 三、精确工程规模与规格税对比（`cost_counter.py` 实测）

所有 Python 与 Lean 指标均由 [`exp_b2/cost_counter.py`](../../../history/design-archive/nature-of-wen/exp_b2/cost_counter.py) 的确定性 AST/分词计数器实测得到（`0` 估算）：

| 配置 / 组件 | `M_LOC`（有效代码行） | 引擎 `M_SPEC`（规则单元） | 逐靶标/逐定理手动 `UseDecl` 规格税 | 说明 |
|---|---:|---:|---:|---|
| **`exp_b2` `D-Ledger` 基线**（[`d_ledger.py`](../../../history/design-archive/nature-of-wen/exp_b2/d_ledger.py)） | `185`（含 `common.py` `623`） | `92`（含 `common.py` `273`） | `217`（三靶标） | 缺域绑定、污名门与治理状态机 |
| **`exp_b2` `D-Phi`**（[`d_phi.py`](../../../history/design-archive/nature-of-wen/exp_b2/d_phi.py) + [`PhiExport.lean`](../../../formal/Dao/Tools/PhiExport.lean)） | `745 + 427 = 1172`（含 `common.py` `1610`） | `305 + 194 = 499` | **`878`**（`305 + 294 + 279`） | **触发 `STOP-2 S2-B`**（`R_LOC_engine = 1172/185 ~ 6.33x`，`R_SPEC_combined = 459/103 ~ 4.45x`） |
| **Scheme B+ 统一脊梁**（[`mirror/lean_obligations.py`](../../../mirror/verifiers/lean_obligations.py)） | `1556`（含全部 3 层） | `584`（含全部 3 层） | **`0`（零手写 `UseDecl` / `OpenSlot`）** | 共享一次投入；不随定理数 $N$ 线性增长 |
| └ 其中：基础原语 + 摘要（L1–120） | `65` | — | `0` | `is_strict_bool/int`、SHA-256 |
| └ 其中：组件 1 自动清单（L121–588） | `409` | — | **`0`** | 替代手写 `KernelObligsSpec` |
| └ 其中：组件 2 `D-Ledger+` 6 不变量（L589–1020） | `377` | — | `0` | 含 `DomainSpec`、`WallTaint`、`TerminationAnchor`、`HandoffTable` |
| └ 其中：组件 3 `SovereignGovernance`（L1021–1556） | `436` | — | `0` | 完整 18 动作状态机（对应 `SovereignGovernance.lean`） |
| └ 其中：统一评估器 + 审计卡（L1557–1861） | `269` | — | `0` | `evaluate_d_ledger_plus` + `format_ledger_plus_card` |
| **Scheme B+ 核心非治理子集**（组件 1 + 2 + 评估器，不含 `SovereignGovernance`） | `1120` | — | **`0`** | 低于原 `common.py + d_phi.py`（`438 + 745 = 1183`）且已包含 `d_ledger` 与 `AutoManifest` |
| **共享 [`PhiExport.lean`](../../../formal/Dao/Tools/PhiExport.lean)** | `427` | `194` | `0` | 跨全仓复用的单一内核导出器 |
| **单测 [`mirror/tests/test_lean_obligations.py`](../../../mirror/tests/test_lean_obligations.py)** | `705` | `25` | `0` | 覆盖 `13` 类缺陷 + `7` 治理不变量 + AST 卫生 |

> **关键对比：** 在 `exp_b2` 中，每增加 1 个如 `T-B1..3` 的靶标平均增加 `~101 M_LOC` 与 **`~293` 手写规则单元**（`878/3`）；而在 Scheme B+ 下，增加任意数量的新 Lean 定理或模块时，**逐定理手写 `UseDecl` 增量税均为 `0`**（由 `PhiExport.lean` 自动导出并由 SHA-256 清单锁定），仅保留标准 `DomainSpec` 与 `ReceiptRecord` 运行期输入。

---

## 四、聚焦验证结果与诚实边界

1. **聚焦单测实测命令：**
   - `./lakew build Dao.Core.Arithmetic`（于 `formal/`）：`Build completed successfully (2 jobs).`
   - `python3 -B -m unittest mirror.tests.test_lean_obligations -v`：实测 **`11/11` 全通过**（`Ran 11 tests`），涵盖：
     - 真实 Lean 4.30.0-rc2 内核实跑：`Dao.Core.Arithmetic.addLeftCancel`（`--module`）与 `PosAlphaRename.lean` / `NegTypedLetShadow.lean`（`--file`）自动清单导出、SHA-256 存档加载与篡改拒收；
     - `exp_b2` 全部 **`13` 类缺陷**（`6` 项 `D-Ledger+` 域/污名/严格布尔/停机锚点缺陷 + `7` 项零手写规则内核结构缺陷）与双臂对等校验（伪造摘要、精确 `Fraction` 失配、非空/空 `slot_ref` 驳斥回执、`HandoffTable` 空像）；
     - [`SovereignGovernance.lean`](../../../formal/Dao/Alignment/Governance/GovState.lean) 全部 **`7` 项不变量**；
     - `mirror/cards.py` 6 行审计卡兼容性；
     - AST 卫生检查：`bare_asserts=0`、`float_literals=0`、`semicolons=0`、`long_lines=()`（`mirror/lean_obligations.py` 与 `mirror/tests/test_lean_obligations.py` 均通过）。
   - *依仓库验证尺度，全量 `./lakew test`、`run_wen4_all.mjs` 及 `cutover_verify.py --with-lean/--with-cargo` 留待阶段末统一运行。*
2. **诚实留账与尚未覆盖边界：**
   - **人工工时（`M_AUDIT`）：** 仍维持 **`PENDING_REAL_HUMAN_TIMING`**，未编造任何人工审计小时数。
   - **[`PhiExport.lean`](../../../formal/Dao/Tools/PhiExport.lean) 上游未修欠账（依未入库底稿 `34-option-a-plus-astra-audit.zh.md#L133`）：** `branchUsedBinders` 目前仍检查结论类型 `body` 而非 `And.intro` 分支证明项，`computeValueUsedFVars` 尚缺投影消减，`exprHasForallE` 尚不展开 `abbrev`，`exprHasRecRef` 对 `.below`/`.brecOn` 后缀与 `let rec` 仍有限制；`mirror/lean_obligations.py` 忠实消费 `PhiExport.lean` 当前输出并在该边界内工作，不宣称超出内核导出能力之外的检查。
   - **下游接入留待汇合期：** 本轮按边界未修改 `mirror/mirror_core.py`、`mirror/receipt_adapters.py`、`mirror/wen4_bridge.py` 与 `formal/Dao/`；后续与 `L4`/`L10` 汇合时可直接挂载 `evaluate_d_ledger_plus` 与 `SovereignGovernanceGuard`。
