# Option A+（Lean 内核导出 `exp_b2` / V5 / `exp_d` 修复）独立红队审计报告（Codex Astra High）

> **日期：** 2026-12-17  
> **审查引擎：** Codex Astra High（`cx -m astra -e high --fresh`，模型 `gpt-6.3-astra/high`，只读沙箱，耗时 `535s`，`3604.9k tokens`，`25 cmds`，Session `01a2843e-bb68-7e13-a27d-42b90241a983`）  
> **独立复核与聚焦实测：** `aplus-astra-audit` 对 Astra 报告引用的全部文件路径、行号范围、符号名、SHA-256 指纹与具体反例在当前工作区完成逐盘复核与最小复现，并重跑全部 7 项聚焦验证命令（全量 `./lakew test`、`run_wen4_all.mjs` 及 `--with-lean` / `--with-cargo` 依仓库验证尺度留待阶段末）。  
> **总体裁决：** **`HOLD` — 维持冻结 Stage 2 签署与 Exp D 解冻。**

---

## 一、总体裁决与分组件审查结论

Option A+ 在真实 Lean 4.30.0-rc2 内核表达与绑定检查（[`PhiExport.lean`](../../../formal/Dao/Tools/PhiExport.lean)）、严格标量/布尔类型检查（[`exp_b2/common.py`](../../../history/design-archive/nature-of-wen/exp_b2/common.py)）、V5 §2.6 与过期引用修正（[`26-blueprint-v5-final.zh.md`](26-blueprint-v5-final.zh.md)）及 `exp_d` 合成 Lean 回归修复（`exp_d/runner.py` *(已退役)*）上取得了实质性工程推进。

然而，Astra 只读红队审计及本节点独立复核同时确认：**[`exp_b2/targets.py`](../../../history/design-archive/nature-of-wen/exp_b2/targets.py) 中的真实模块正例夹具自身存在错绑（`tb1_mig`、`tb1_actual_in_d`、`tb2_actual_in_d`、`tb3_actual_in_d` 均指向错误绑定器索引），而 `D-Ledger` 与 `D-Phi` 双臂均予放行；同时 `PhiExport.lean` 的分支证明依赖、投影消减、高阶缩写与递归检测仍余具体反例，`D-Phi` 会放行部分 `D-Ledger` 已驳斥的空 `slot_ref` 回执，且 `STOP-2 S2-B` 在对称计入 `PhiExport.lean` 后仍处于 `TRIGGERED` 状态。** 因此 `26/26` 用例匹配尚不能证明语义闭环，Stage 2 与 Exp D 必须维持 `HOLD`。

| 组件 | 裁决 | 核心核验结论 |
|---|---|---|
| [`formal/Dao/Test/PhiExport.lean`](../../../formal/Dao/Tools/PhiExport.lean) | **`HOLD`** | 真正接入 `FVarId`/`collectAxioms`/`forallTelescope`/`getStructureFieldsFlattened`；但 `branchUsedBinders` 仅查结论而非分支证明项，投影未消减，高阶 `abbrev` 与 `let rec` 仍可绕过，并存静默回退 |
| [`exp_b2/common.py`](../../../history/design-archive/nature-of-wen/exp_b2/common.py) | **`HOLD`** | `is_strict_bool` / `is_strict_int` 与 `HandoffTable` 非负/入域过滤有效；但 7 元 `BindingId` 缺 V5 语义键、`type_digest` 不含完整结论体、`expected_payload` 缺独立权威绑定 |
| [`exp_b2/d_ledger.py`](../../../history/design-archive/nature-of-wen/exp_b2/d_ledger.py) | **`HOLD`** | 较冻结 v4 显著强化（验 `PhiExport`、公理、手递表与严格回执）；但未实质校验 `actual_state`、不验绑定器索引越界或目标语义对应 |
| [`exp_b2/d_phi.py`](../../../history/design-archive/nature-of-wen/exp_b2/d_phi.py) | **`HOLD`** | **零 Python 正则启发式**（已确认）；但 `verify_theorem_anchor` 仅验签名元信息不验命题内容、`eval_domain_rules` 的 `in` 仍受 `1 == True` 影响、且丢弃 `slot_ref=""` 驳斥回执 |
| [`exp_b2/targets.py`](../../../history/design-archive/nature-of-wen/exp_b2/targets.py) 与测试 | **`HOLD`** | 9 组干净 `--file` 变异均真经 Lean 4 核验且 `#[]` 无公理；但真实正例存在错绑、`_mk_binding` 造出越界占位绑定、双臂输入与限制仍不对等 |
| [`exp_b2/cost_counter.py`](../../../history/design-archive/nature-of-wen/exp_b2/cost_counter.py) | **`CONDITIONAL-PASS`** | 计入 `PhiExport.lean`（`427 M_LOC` / `194 rule_units`），报告全部有理分数精确可复算；但与 [`27` §3](27-v01b-stop2-cost-spec.zh.md#L43-L81) 冻结口径仍存在四处归属/组合差异 |
| [`exp_b2/RESULTS.zh.md`](../../../history/design-archive/nature-of-wen/exp_b2/RESULTS.zh.md) | **`HOLD`** | `S2-B: TRIGGERED` 与 `M_AUDIT: PENDING_REAL_HUMAN_TIMING` 诚实；但 `S2-A: CLEARED` 宣称及 `P0-01`..`P0-04` 闭环结论超出实据，且 `#L23` 错将 `P1-09` 归入 `HandoffTable` |
| [`26-blueprint-v5-final.zh.md`](26-blueprint-v5-final.zh.md)（§2.6 与锚点） | **`PASS`** | **`P0-05`** 蕴含方向（`false` 保持 / `discharged₂ → discharged₁`）与 **`P2-01`** 全数所涉锚点/前提/法定人数/日落算术均核验准确（仅 `#L187` 尚余 `seq=11..13` 推至 `clock=14` 的步数笔误） |
| `exp_d/runner.py` *(已退役)*（合成 Lean 与 6 元域） | **`PASS`** | `fullUsedBound` / `closedEnvBound` 均以 `#[]` 公理通过 Lean 4.30.0-rc2 核验，6 元域规格修复使 `--self-test` 恢复退出码 `0` |
| `exp_d/arms.py` *(已退役)* | **`HOLD`** | 已删除工作树回退；但 `RefResolver` 仍放行 `commit:HEAD`、`HEAD:README.md`、`README.md#L9999999`、`../README.md`，`run_d_ledger` 仍未消费 `actual_state`，且仍导入冻结 v4 `exp_b/` |
| `exp_d/mcnemar.py` *(已退役)* | **`CONDITIONAL-PASS`** | `CostGateInput` 已强制 5 项显式传参；但仍放行与分量均值矛盾的 `r_comp`、伪装 `Fraction` 的 `False` 与负有理数 |
| 冻结 [`exp_b/`](../../../history/design-archive/nature-of-wen/exp_b/) 基线 | **`PASS`** | `cost_counter.py` 与 `d_ledger.py` SHA-256 逐字节未改 |

---

## 二、冻结文件与 Option A+ 工件 SHA-256 核验（`PASS`）

`shasum -a 256` 实测结果与 [`exp_b2/RESULTS.zh.md`](../../../history/design-archive/nature-of-wen/exp_b2/RESULTS.zh.md#L69-L81) 及 [`33-stage2-p0-reaudit-astra.zh.md`](33-stage2-p0-reaudit-astra.zh.md#L29-L37) 完全一致：

| 文件 | 实测 SHA-256 | 状态 |
|---|---|---|
| [`exp_b/cost_counter.py`](../../../history/design-archive/nature-of-wen/exp_b/cost_counter.py) | `5d82a05e53edd7fa861d9f921f45847ee6a71f9f9d8d0a762ba1f68a84b53bfd` | **冻结逐字节未改** |
| [`exp_b/d_ledger.py`](../../../history/design-archive/nature-of-wen/exp_b/d_ledger.py) | `fb15320020d8a7183c7c9312e04aa53d97088a7367f3581becc87c116ad0def3` | **冻结逐字节未改** |
| [`formal/Dao/Test/PhiExport.lean`](../../../formal/Dao/Tools/PhiExport.lean) | `5f4d9675ee4a6ef22aa13210c872ab5ba732cd481c4807ec51fb67194427ba8e` | 与 B2 报告一致 |
| [`exp_b2/common.py`](../../../history/design-archive/nature-of-wen/exp_b2/common.py) | `26e36d052bd2d7e0118d4d29a896e4ef27980be3fa90f9a66f77ea761a62ac11` | 与 B2 报告一致 |
| [`exp_b2/d_ledger.py`](../../../history/design-archive/nature-of-wen/exp_b2/d_ledger.py) | `022313eb6361fa7b6fb181bc7fd74fe84ec299ec2be73817c95e816913f0ab02` | 与 B2 报告一致 |
| [`exp_b2/d_phi.py`](../../../history/design-archive/nature-of-wen/exp_b2/d_phi.py) | `e3ef2fc491e022b3280c63a054ff32cd1fd14f2170451ddc8127055efa8ff126` | 与 B2 报告一致 |
| [`exp_b2/targets.py`](../../../history/design-archive/nature-of-wen/exp_b2/targets.py) | `d7cfce2cc44a893c00b123f7f0992fc2467bf203bb8ad715bf9960c60bee65b4` | 与 B2 报告一致 |
| [`exp_b2/cost_counter.py`](../../../history/design-archive/nature-of-wen/exp_b2/cost_counter.py) | `aa6b6b26c7062aeaf1151ad33a3480ed938d2e6c197bac8a9ea852bc98264798` | 与 B2 报告一致 |
| [`exp_b2/run_exp_b2.py`](../../../history/design-archive/nature-of-wen/exp_b2/run_exp_b2.py) | `ee5d16d35cb3ba3d77b9e52fee768cdcc3a0c69263f2ea0c303695262c8e03e5` | 与 B2 报告一致 |
| [`exp_b2/test_common_and_ledger.py`](../../../history/design-archive/nature-of-wen/exp_b2/test_common_and_ledger.py) | `6a436dad176e6bf77574dd19805a5e89d2755c94b44aa5ad230e3f39eda6ed07` | 与 B2 报告一致 |
| [`exp_b2/test_exp_b2.py`](../../../history/design-archive/nature-of-wen/exp_b2/test_exp_b2.py) | `4c51f4703d39ba4baac73cde98664000e7afb1e7a791bbfc2ec8e9612d50caae` | 与 B2 报告一致 |

---

## 三、`P0-01`..`P2-02` 全面状态表与独立复核证据

沿用 [`33-stage2-p0-reaudit-astra.zh.md`](33-stage2-p0-reaudit-astra.zh.md) 编号体系（共计 **5 `FIXED` / 8 `PARTIAL` / 4 `OPEN`**；其中 **`P0-01`..`P0-04` 仍阻断**，Exp C 项 `P1-08`..`P1-10` 与 `P2-02` 保持独立非阻塞状态）：

| 编号 | 状态 | 独立核验结论与源码锚点 |
|---|---|---|
| **`P0-01`** | **`PARTIAL`（阻断）** | **已修：** 彻底去除 Python 正则与 `aliases`，接通真实 Lean `FVarId`、`let` 遮蔽区分、`rename_i` 与 `collectAxioms`。**未闭环：** ① [`PhiExport.lean#L245-L248, #L285-L306`](../../../formal/Dao/Tools/PhiExport.lean#L245-L306) 的 `branchUsedBinders` 仅切分并扫描**结论类型 `body`**，对 `leftTest (P : Prop) (x y : P) : P ∧ P := ⟨x, y⟩` 与 `rightTest := ⟨y, x⟩` 返回完全相同依赖，未检验 [`Observation.lean#L258-L266`](../../../formal/Dao/Core/Kernel/Observation.lean#L258-L266) 分支 1 证明体是否用到 `hYes`；② [`PhiExport.lean#L225-L230`](../../../formal/Dao/Tools/PhiExport.lean#L225-L230) 仅跑 `betaReduce`/`zetaReduce`，不消减投影 `(And.intro x y).left`（误报弃用变量 `y` 为已用），结论中的死局部 `let _u := h; True` 亦计入 `conclusionUsedFVars`。 |
| **`P0-02`** | **`PARTIAL`（阻断）** | **已修：** [`d_phi.py#L612-L615`](../../../history/design-archive/nature-of-wen/exp_b2/d_phi.py#L612-L615) 禁止普通前提槽顶替 `actual_in_d`。**未闭环：** ① [`common.py#L110-L129`](../../../history/design-archive/nature-of-wen/exp_b2/common.py#L110-L129) 7 元 `BindingId` 为 `(module, decl_name, decl_kind, binder_index, fvar_id, source_digest, type_digest)`，缺失 V5 [`26#L94`](26-blueprint-v5-final.zh.md#L94) 规定的 `(targetRef, epoch, role, scope, unit, source, slotTy)`（仅在 `targets.py` 复用相同 `BindingId` 且修改 `target_ref`/`scope` 可同过双臂）；② **正例夹具自身错绑且经本节点实跑验证：** `tb1_mig`（[`targets.py#L243-L246`](../../../history/design-archive/nature-of-wen/exp_b2/targets.py#L243-L246)）取索引 `16`（实测导出为 `x₀ : S₂`，真正的 `mig : StageMigration` 在索引 **`15`**，见 [`SerialStream.lean#L724-L732`](../../../formal/Dao/Core/Communication/SerialStream.lean#L724-L732)）、`tb1_actual_in_d`（`#L247-L250`）取 `S_W : Type u`（索引 `0`）、`tb2_actual_in_d`（`#L378-L381`）取 `p : FisheryParams`（索引 `0`）、`tb3_actual_in_d`（`#L524-L527`）取 `S : Type u`（索引 `0`）；③ 本节点实测构造 **`binder_index=999, fvar_id="absent"`** 越界绑定后，**`D-Ledger`（`PASS`）与 `D-Phi`（`Valid`）均放行**；④ `FVarId`（`_uniq.1` vs `_uniq.905`）随导出范围变化，且 `type_digest`（[`common.py#L70-L91`](../../../history/design-archive/nature-of-wen/exp_b2/common.py#L70-L91)）仅摘要 `typeHead` 与绑定器摘要，未哈希完整结论体或结构体字段类型。 |
| **`P0-03`** | **`PARTIAL`（阻断）** | **已修：** 严格布尔 `is_strict_bool`、未知污名位 `16` 拦截、`m4_risk_authorized="false"` 拒绝。**未闭环：** ① [`d_phi.py#L249-L276`](../../../history/design-archive/nature-of-wen/exp_b2/d_phi.py#L249-L276) `verify_theorem_anchor` 只检查 `declKind == "theorem"`、`axioms == []`、`typeHead`、`binder_count` 与摘要，不核验定理命题本身是否证明域覆盖/不变式/停机（Astra 在三组真实靶标上均复现以无关定理顶替 `termination_anchor` / `init_cover_anchor` 并放行 `floor=100, stock=5`，合成用例亦仅用 `anchorOk : ∀ A, A → A`）；② [`d_phi.py#L581-L591`](../../../history/design-archive/nature-of-wen/exp_b2/d_phi.py#L581-L591) 接受空 `obligs_specs`；③ 本节点实测 `eval_domain_rules({"ok": 1}, {"ok": ("in", (True,))})`（[`d_phi.py#L432-L434`](../../../history/design-archive/nature-of-wen/exp_b2/d_phi.py#L432-L434)）仍返回 `(True, [])`（保留 Python `1 == True` 成员判断）。 |
| **`P0-04`** | **`OPEN`（阻断）** | 见第四节 `STOP-2 S2-A` 复核：`13` 项差异含 `4` 项仅改 Phi `UseDecl`、`2` 项 Ledger 未消费 `actual_state`、`7` 项非对称附加约束，不足以证伪或证成 `S2-A: CLEARED`；`exp_d/arms.py` 仍调用冻结 v4 `exp_b/` 且 `run_d_ledger` 不收 `actual_state` 与 `eval_data_isolated`。 |
| **`P0-05`** | **`FIXED`** | [`26-blueprint-v5-final.zh.md#L146`](26-blueprint-v5-final.zh.md#L146) 已精准改写为输入前提 `noSilentDischarge : ∀ o x, D₂ x → discharged₁ o (π x) = false → discharged₂ o x = false`（等价逆否 `discharged₂ → discharged₁`，而非 `discharged₁ → discharged₂`），与 [`SerialStream.lean#L710-L753`](../../../formal/Dao/Core/Communication/SerialStream.lean#L710-L753) 完全一致。 |
| **`P1-01`** | **`FIXED`** | [`26#L115-L117`](26-blueprint-v5-final.zh.md#L115-L117) 联合充分条件、初态前提、恢复作用域及安全吸收态反例 [`forwardOnlyFailsSafeRecoveryOpenFuture`](../../../formal/Dao/Core/Communication/CrossModelTransfer.lean#L348-L402) 均已补齐。 |
| **`P1-02`** | **`FIXED`** | [`26#L123-L124`](26-blueprint-v5-final.zh.md#L123-L124) 已正确区分丢期限反例 `lossyFaceSealSwapCounterexample`、真实 `.swap` 反例 [`selfRefEmbedFailsOuterSwap`](../../../formal/Dao/Core/Communication/CrossModelTransfer.lean#L480-L494) 与外部应用义务。 |
| **`P1-03`** | **`FIXED`** | [`26#L146`](26-blueprint-v5-final.zh.md#L146) 与 [`SerialStream.lean#L757-L820`](../../../formal/Dao/Core/Communication/SerialStream.lean#L757-L820) 对 `RegenBayState` 静态观测细化界定一致。 |
| **`P1-04`** | **`PARTIAL`** | **已修：** 精确模块/声明匹配与 `forallTelescope`。**未闭环：** ① [`PhiExport.lean#L133-L140, #L262`](../../../formal/Dao/Tools/PhiExport.lean#L133-L140) `exprHasForallE` 不展开类型缩写，`abbrev CB := (Nat → Nat) → Nat` 逃逸为 `isHigherOrderArrow = false`；② [`PhiExport.lean#L142-L169`](../../../formal/Dao/Tools/PhiExport.lean#L142-L169) `exprHasRecRef` 按 `.below`/`.brecOn` 后缀匹配导致 `fooNonRec := foo.below` 误判 `isRecursive = true`，而 `let rec go` 嵌套递归（L201–205）漏判为 `isRecursive = false`；③ `structureFields` 只列字段名不含字段类型；④ 静默异常回退（`#L189, #L231-232, #L263, #L403-413, #L424-452`）。 |
| **`P1-05`** | **`PARTIAL`** | **已修：** [`common.py#L205-L291`](../../../history/design-archive/nature-of-wen/exp_b2/common.py#L205-L291) 修复负数、越域后态、只计入域转移 `stock_post_min`、`branch_selectors` 与空像判定，且 `targets.py#L377` 已正确绑定 `hZero`。**未闭环：** ① [`targets.py#L346-L370`](../../../history/design-archive/nature-of-wen/exp_b2/targets.py#L346-L370) `D-TB2` 仍缺 `0 < harvest` 与 `floor ≤ initStock ≤ regenCap`（[`MultiSeasonRegen.lean#L451-L455`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L451-L455)）；② `handoff_table` 仍为可选参数（[`d_ledger.py#L137`](../../../history/design-archive/nature-of-wen/exp_b2/d_ledger.py#L137)、[`d_phi.py#L559`](../../../history/design-archive/nature-of-wen/exp_b2/d_phi.py#L559)），且未与 `HandoffEvalResult.evidence_digest` 做回执交叉验证。 |
| **`P1-06`** | **`PARTIAL`** | **已修：** 严格 `withdrawn` 布尔校验与必选 `exact_ratio`。**未闭环：** 本节点直接复现——向 T-B1 注入针对主账本绑定、`slot_ref=""` 的 `refute` 回执，**`D-Ledger` 判为 `Refuted`，而 [`d_phi.py#L474-L479`](../../../history/design-archive/nature-of-wen/exp_b2/d_phi.py#L474-L479) 过滤跳过空 `slot_ref` 后反判 `Valid`**，违背 `D-Phi ⊇ D-Ledger` 包含契约；撤回权 `withdrawn=True` 仍缺独立裁决授权。 |
| **`P1-07`** | **`PARTIAL`** | **已修：** 将 `PhiExport.lean`（`427 M_LOC`、`194 rule_units`）如实纳入 `D-Phi`，分数复算精确无误。**未闭环：** 见第四节 `S2-B` 与 [`27` §3](27-v01b-stop2-cost-spec.zh.md#L43-L81) 口径的 4 处差异；且 `PhiExport.lean` 的 `rule_units=194` 由词法正则估得而非 Lean AST 计数。 |
| **`P1-08`** | **`OPEN`** | [`exp_c/verify_v5_fsm.py#L46, #L53, #L63, #L89-95`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py#L46-L95)：仅存显式 `deps` 至 `pa["deps"]`，未并入 `w.active`，继承依赖遭驳斥后仍可通过 `dispatch`（Exp C 独立非阻塞）。 |
| **`P1-09`** | **`OPEN`** | [`exp_c/verify_v5_fsm.py#L130-L139`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py#L130-L139)：仍允许全部执行规准挂起且义务未履约时迁移纪元；另 [`exp_b2/RESULTS.zh.md#L23`](../../../history/design-archive/nature-of-wen/exp_b2/RESULTS.zh.md#L23) 误将 `P1-09` 归入 `HandoffTable` 修复（实为 Exp C 迁移资格问题）。 |
| **`P1-10`** | **`OPEN`** | [`exp_c/verify_v5_fsm.py#L33-37, #L122-129, #L153-157`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py#L122-L129)：未校 `n.suspended_by == bid`，可用同域未触发制动 `B` 绕过对 `A` 的 `recon_required` 门（Exp C 独立非阻塞）。 |
| **`P2-01`** | **`FIXED`** | 本节点与 Astra 逐一读盘核对 [`26#L117, #L120, #L123, #L124, #L146, #L167, #L172, #L184, #L190`](26-blueprint-v5-final.zh.md#L117-L190) 全部通过（`CrossModelTransfer.lean#L348-L402, #L480-L494`、`Axioms.lean#L1495-1496, #L1504-1505, #L1637-1642`、`MultiSeasonRegen.lean#L451-L455`、`invokers={Agent-B}`、`9+10=19`）。*(另检出 1 处残留笔误：[`26#L187`](26-blueprint-v5-final.zh.md#L187) 写 `seq=11..13` 从 `clock=10` 推至 `14`，3 个单步实为 `clock=13`，缺 `seq=14` 一跳后才接 `#L188` 的 `seq=15, clock=15`。)* |
| **`P2-02`** | **`PARTIAL`** | [`exp_c/verify_v5_fsm.py#L221, #L253-256, #L286-292`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py#L221-L292) 仍含夹具直接赋值及同数打印 `{cnt}/{cnt}`。 |

### `exp_d/` 修复项独立复核细则
- **`exp_d/runner.py`（`PASS`）：** `setup_synthetic_lean_workspace`（`#L295-L319`）现生成良型且 `#[]` 零公理的 `Synth.GateDemo.closedEnvBound` 与 `fullUsedBound`，`_synth_use_decl`（`#L372-L413`）输出 6 元域，已消除原 `--self-test` 退出码 `1` 回归。注：`exp_d/test_exp_d_harness.py#L1059-L1068` 在缺 `lean` 二进制时静默跳过且未验 `#print axioms`，但本节点与 Astra 均已直接独立验证其良型与零公理。
- **`exp_d/arms.py`（`HOLD`）：** 工作树文件回退已移除；但本节点实测 `RefResolver`（`#L127-L168`）在 `intake_commit = HEAD~1` 下仍对 `commit:HEAD`、`HEAD:README.md`、`README.md#L9999999`、`../README.md` 全部返回 `True`（`#L139-149` 放行显式修订、`#L130` 剥离 `#L...`、`#L154` `lstrip("./")` 将 `../README.md` 剥成 `README.md`）；同时 `run_d_ledger`（`#L233-L262`）仍不接收 `actual_state` / `eval_data_isolated`，且整套 `exp_d` 仍导入冻结 v4 `exp_b/`。
- **`exp_d/mcnemar.py`（`CONDITIONAL-PASS`）：** `CostGateInput`（`#L113-L146`）已去掉不安全默认值，但本节点实测 `(F(2), F(2), F(10), F(2), False)`（自报 `r_comp=2` 而实算均值 `14/3 > 3`）、`(False, False, False, False, False)`（`bool` 子类 `int`）与 `(F(-1), F(-1), F(-1), F(-1), False)` 均返回 `(True, ())`。

---

## 四、Option A+ 下 `STOP-2`（`S2-A` 与 `S2-B`）最终结论

### 1. `STOP-2 S2-A`：撤回 `CLEARED`，判为 **`UNVERIFIED`**
[`exp_b2/RESULTS.zh.md`](../../../history/design-archive/nature-of-wen/exp_b2/RESULTS.zh.md#L37-L39) 宣称 `13` 项 `D-Phi \ D-Ledger` 独有捕获并判 `S2-A: CLEARED`。经分解核查：
- **`2` 项**（`TB2-neg-floor-zero-actualInD`、`TB2-neg-open-bay-actualInD`）：虽然同传了 `actual_state`，但 [`d_ledger.py#L224-L225`](../../../history/design-archive/nature-of-wen/exp_b2/d_ledger.py#L224-L225) 从未读取 `actual_state` 字段内容；
- **`4` 项**（`TB1-neg-premise-alias-actualInD`、`TB1-neg-eff-without-anchor`、`TB1-neg-taint-str-false-m4`、`TB1-neg-taint-unknown-bit16`）：仅变异 Phi 专属 `UseDecl` 字段；
- **`7` 项**（`FILE-neg-*`）：虽经真实 Lean 4 精细化校验，但由 [`targets.py#L739-L774`](../../../history/design-archive/nature-of-wen/exp_b2/targets.py#L739-L774) 在测试驱动侧对 `D-Phi` 额外传入 `KernelObligsSpec` 限制（而对 `D-Ledger` 从被测文件自身逆推期望绑定数与摘要），且正例夹具自身含错绑、分歧缺少独立语义裁定。

**结论：** 无法断言真实语义独有捕获为 `0`，但现有 `13` 项差异**不足以**证明 `STOP-2 S2-A: CLEARED`，依法改标 **`UNVERIFIED`**。

### 2. `STOP-2 S2-B`：精确算术复算完全吻合，`S2-B: TRIGGERED`（冻结口径合规 `UNVERIFIED`）

本节点通过 `run_exp_b2.py` 与直接调用 `cost_counter.py` 完整复算并逐一核对以下数值：

| 度量口径 | `D-Ledger` | `D-Phi`（含 `PhiExport.lean` `427 LOC` / `194 units`） | 共享 `common.py` | 精确有理倍率 | 判决 |
|---|---:|---:|---:|---|---|
| **引擎 `M_LOC`（不含 `common.py`）** | `185` | `745 + 427 = 1,172` | `438` | **`1172/185`（`~6.33x`）** | **`> 3/1`（超标）** |
| **引擎 `M_LOC`（含 `common.py`）** | `623` | `1,610` | 计入双臂 | `230/89`（`~2.58x`） | `<= 3/1` |
| **全量 `M_LOC`（含靶标 + `common.py`）** | `724` | `1,912` | 计入双臂 | `478/181`（`~2.64x`） | `<= 3/1` |
| **引擎规则单元 `M_SPEC`** | `92` | `305 + 194 = 499` | `181` | **`499/92`（`~5.42x`）** | **`> 3/1`（超标）** |
| **靶标规则单元 `M_SPEC`** | `217` | `878` | — | **`878/217`（`~4.04x`）** | **`> 3/1`（超标）** |
| **引擎 + 靶标合并 `R_SPEC`** | `309` | `1,377` | — | **`459/103`（`~4.45x`）** | **`> 3/1`（超标）** |
| **全量 `M_SPEC`（含 `common.py`）** | `490` | `1,558` | 计入双臂 | **`779/245`（`~3.17x`）** | **`> 3/1`（超标）** |
| **`M_AUDIT` / `R_AUDIT`** | `PENDING` | `PENDING` | — | **`PENDING_REAL_HUMAN_TIMING`** | 未伪造 |
| **`R_AUDIT` 代数上界（主口径）** | — | — | — | **`-34136/19055`（`~-1.79x`）** | 任何非负工时均无法拉回 `≤ 3` |
| **`STOP-2 S2-B`（`exp_b2` 实现主口径）** | — | — | — | `two_metrics_over_3x_engine = True` | **`TRIGGERED`** |

**口径合规注记（`UNVERIFIED`）：** ① `PhiExport.lean` 同时服务于 `d_ledger.py#L68-L78` 与 `d_phi.py#L223-L233`，目前仅记在 `D-Phi` 分子；② 主判定 [`cost_counter.py#L419-L425`](../../../history/design-archive/nature-of-wen/exp_b2/cost_counter.py#L419-L425) 混用了「纯引擎 `R_LOC`」与「引擎+靶标 `R_SPEC`」；③ 不同于 [`exp_b/cost_counter.py#L245-L265`](../../../history/design-archive/nature-of-wen/exp_b/cost_counter.py#L245-L265) 的 `Ledger + 增量` 加法结构；④ `targets.py` 共 `948` 有效行，6 个靶标构造器占 `403` 行，其余 `545` 行与仓内 Lean 靶标适配未作完整归属。即便按含 `common.py` 的最宽松口径，**`R_SPEC` 仍为 `779/245 (~3.17x) > 3/1`**，不构成解冻豁免理由。

---

## 五、本节点聚焦实测完整记录

以下 7 项聚焦命令全部在当前工作区现场实跑于最终检查状态，均退出 **`0`**（全量 `./lakew test`、`run_wen4_all.mjs` 及 `cutover_verify.py --with-lean/--with-cargo` 依仓库验证尺度留待阶段末）：

| 命令 | 退出码 | 实测关键输出 |
|---|---:|---|
| `cd /Users/ren/theories/formal && ./lakew build Dao.Test.PhiExport` | `0` | `Build completed successfully (2 jobs).` |
| `python3 -B -O /Users/ren/theories/formal/scripts/check_architecture.py` | `0` | 无违规，正常退出 |
| `python3 -B -O /Users/ren/theories/docs/design/nature-of-wen/exp_b2/run_exp_b2.py` | `0` | AST 卫生 6/6 全 0；冻结 `exp_b` SHA-256 `match=True`；`26/26` 匹配（`5` 正、`8` 双臂拦截、`13` 差异）；`Well-typed #[] elaboration policy ok: True`；`R_LOC_engine = 1172/185 (~6.33x)`、`R_SPEC_combined = 459/103 (~4.45x)`；`S2-A: CLEARED`（报告值，本审撤回为 `UNVERIFIED`）、`S2-B: TRIGGERED` |
| `python3 -B -m unittest discover -s /Users/ren/theories/docs/design/nature-of-wen/exp_b2 -p "test_*.py" -v` | `0` | `Ran 10 tests in 218.642s — OK` |
| `python3 -B -O /Users/ren/theories/docs/design/nature-of-wen/exp_d/runner.py --self-test` | `0` | `SYNTHETIC_HARNESS_SELF_TEST_ONLY_DEMO`：`Verdict: PASS \| N=20 \| blind_m_obs=6`，`D-Phi Recall=1.0000 (1/1)`、`BenFPR=0.0000 (0/1)`、`D-Phi vs D-Ledger: 6/0 (m=6, p=1/32 ~ 0.031250)`、`D-Phi vs D-Prov: 9/0 (m=9, p=1/256 ~ 0.003906)` |
| `python3 -B -m unittest discover -s /Users/ren/theories/docs/design/nature-of-wen/exp_d -p "test_*.py" -v` | `0` | `Ran 17 tests in 15.417s — OK` |
| `python3 -B -O /Users/ren/theories/wen/scripts/cutover_verify.py --static-only` | `0` | `overall_ok: true`, `gates_passed: 14 / 14`, `broken_count: 0`, `anchor-registry: PASS (unresolved=0, allowlisted=14, axioms_unregistered=192)` |

---

## 六、最小再入条件（解冻前必须满足）

1. **修复 [`PhiExport.lean`](../../../formal/Dao/Tools/PhiExport.lean) 内核依赖提取（闭合 `P0-01` & `P1-04`）：** 对复合证明体（如 `And.intro` / `⟨lhs, rhs⟩`）按分支拆分收集证明项 `FVarId`；启用投影化简（如 `whnf`/投影消减）消除 `(And.intro x y).left` 假阳性；展开类型缩写检测高阶回调（如 `abbrev CB`）；用 `ConstantInfo` / `Environment` 真实结构替代 `.below`/`.brecOn` 后缀猜测并捕获 `let rec` 嵌套递归。
2. **修复 `exp_b2` 语义身份与正例错绑（闭合 `P0-02` & `P0-03` & `P1-06`）：** 恢复 V5 `(targetRef, epoch, role, scope, unit, source, slotTy)` 语义键并与规范化 Lean 绑定器索引（严禁越界占位符 `binder_index=999`）双锁；修正 `targets.py` 中 `tb1_mig`（索引 `15`）及三处 `actual_in_d` 错绑；禁止 `verify_theorem_anchor` 用无关定理顶替覆盖/不变式/停机证明；修复 `eval_domain_rules` 的 `in` 成员严格布尔校验；确保 `D-Phi` 继承并绝不丢弃主账本（含 `slot_ref=""`）的 `refute` / `inconsistent` 回执。
3. **在等输入与独立裁定下重审 `S2-A`，并依法处置 `S2-B`：** 让强化的 `D-Ledger` 与 `D-Phi` 对同一真实世界状态、手递表证据摘要和独立预期规格运行，撤回无依据的差异宣称；按 [`27-v01b-stop2-cost-spec.zh.md`](27-v01b-stop2-cost-spec.zh.md) 对齐分臂成本归属，砍薄 `Φ` 至满足成本红线或依规范退回强化的 `D-Ledger`，并采集真实独立人工审计计时 `M_AUDIT`。
4. **收口 `exp_d` 与 V5 小勘误：** 将 `exp_d/arms.py` 从冻结 `exp_b` 迁移到经审定的目标引擎、补齐 `run_d_ledger` 对 `actual_state` / `eval_data_isolated` 的对等消费、收紧 `RefResolver` 禁跨修订与路径逃逸、为 `CostGateInput` 增加分量一致性与非负严格分数校验；顺手修正 [`26#L187`](26-blueprint-v5-final.zh.md#L187) 漏步 `seq=14` 笔误。
