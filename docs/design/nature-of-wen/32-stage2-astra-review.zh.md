# Stage 2 收口独立红队审查报告（Codex Astra High）

> **日期：** 2026-12-17  
> **审查引擎：** Codex Astra High（`cx -m astra -e high --fresh`，`gpt-6.3-astra/high`，只读沙箱，耗时 `317s`，Session `01a283df-2fe0-7fa2-8cb1-8c9cd7ead767`）  
> **独立核验方式：** 审阅者对 Astra 报告中引用的**全部文件路径、行号范围、符号名、SHA-256 指纹与反例逻辑**逐项对照仓库现行源码与规格文档完成直接读盘核验；遵守审阅者只读准则，未修改受审文件，未运行 Lean 构建或 Python 测试（全量验证留待阶段末）。  
> **总体裁决：** **`HOLD` — 暂不签署 Stage 2 完成，继续冻结 Exp D。**

---

## 一、总体裁决与核心阻塞摘要

**`HOLD`（`5 P0 / 10 P1 / 2 P2`）。**

`formal/Dao/Core/SerialStream.lean` 新增的 12 条零公理 Lean 定理本身无逻辑矛盾且数学子集成立，但 Stage 2 当前存在三处直接阻断签署与 Exp D 解冻的核心缺口：

1. **Lean 定理与 V5 §2.6 守恒声明之间存在证明落差（`P0-05`）：** `StageMigration` / `migratePreservesSafetyAndNoSilentDischarge` 仅形式化了投影 `ViabilityKernel` 安全搬运与条件性 `noSilentDischarge`（作为结构假设输入），尚未形式化 [`26-blueprint-v5-final.zh.md`](26-blueprint-v5-final.zh.md) §2.6 所列「五项运行时迁移守恒律」。
2. **Exp B v3 存在多项证据绕过与提取失真，尚不足以成立 `S2-A: CLEARED`（`P0-01`..`P0-04`）：**
   - `extract_obligs_from_lean` 实际以跨声明 `type_tokens | body_tokens` 词符并集判定 `proof_used`（可被签名词符或同文件/跨文件另一声明词符误满足）；
   - `fold_slot_receipts` 允许 `slot_ref == ""` 的主回执向所有槽位广播，导致缺少独立 `actualInD` 与分槽证据仍可返 `Valid`；
   - `AdmittedDomain(*dom_spec, True, True)` 与 `eff_termination_proved is None -> eff_ok = True` 对初始覆盖、域不变性与停机证明默认放行；
   - `targets.py` 中关键 `D-Phi` 独有捕获负例通过直接篡改提取后的 Python `Obligs` 对象或输入布尔旗标构造，且 `D-Phi` 独享 `actual_state` 参数，尚未证明从同源原始 Lean 源码与对等输入出发能成立真实独有捕获。
3. **`STOP-2` 现行脚本算术成立，但完整冻结成本口径与真实人工工时未闭合（`P1-07`）：** 6 个 Exp B 文件 SHA-256 与 [`exp_b/RESULTS.zh.md`](../../../history/design-archive/nature-of-wen/exp_b/RESULTS.zh.md) 精确一致，当前计数器算术（`R_LOC = 71/24`, `R_SPEC = 3/1`）成立，但未计入新增 Lean 引理及测试/变异绑定代码，且 `M_AUDIT / R_AUDIT` 仍为 `PENDING_REAL_HUMAN_TIMING`。

**关于 Exp C（[`exp_c/verify_v5_fsm.py`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py)）：** 源码静态推演检出若干状态机绕过与治理核验过宽问题（`P1-08`..`P1-10`, `P2-02`）；依据 [`26-blueprint-v5-final.zh.md`](26-blueprint-v5-final.zh.md#L218) 与 [`exp_c/README.zh.md`](../../../history/design-archive/nature-of-wen/exp_c/README.zh.md#L3)，Exp C 定位为非阻塞有限合成自检（守 [`DE-09`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L93) / [`DE-31`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L145)），不单独作为 Exp D 准入阻塞，但不得将其宣称为 V5 并发与治理不变量已完整验证。

---

## 二、分级红队发现（`P0` / `P1` / `P2`）

### P0 — 阻断 Stage 2 签署与 Exp D 解冻

#### `P0-01` · Exp B `proof_used` 实为跨声明词符并集，未真正解析证明项依赖
- **锚点：** [`exp_b/d_phi.py#L247-L277`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L247-L277)（`extract_obligs_from_lean`）、[`27-v01b-stop2-cost-spec.zh.md#L28-L39`](27-v01b-stop2-cost-spec.zh.md#L28-L39)、[`exp_b/RESULTS.zh.md#L36-L44`](../../../history/design-archive/nature-of-wen/exp_b/RESULTS.zh.md#L36-L44)
- **问题与反例：** `extract_obligs_from_lean` 计算 `all_used = set().union(*(info.type_tokens | info.body_tokens for info in infos))`，再以 `aliases.get(b, b) in all_used` 判定 `proof_used`：
  1. **类型签名即可满足证明使用：** 绑定器只要在自身类型签名（`type_tokens`）出现即算入 `proof_used`，即使证明体完全未引用；
  2. **跨声明词符污染：** 将多个声明的词符取并集——[`exp_b/targets.py#L135-L143`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L135-L143) 将 [`Observation.lean#L258-L266`](../../../formal/Dao/Core/Kernel/Observation.lean#L258-L266)（`agreeRefutesClosedCert` 第一分支不用 `hYes`，仅第二/三分支使用）与 [`AgreeRefutesClosedCert.lean#L100-L107`](../../../wen/bridges/AgreeRefutesClosedCert.lean#L100-L107)（`DaoStatement` 本身含 `DaoEntry.hYes`）合并提取，即使分支 1 完全漏用 `hYes` 也无法识别分支真实依赖；
  3. **局部遮蔽与字符串盲区：** 无法区分局部 `let` 遮蔽或字符串字面量中的同名文本；
  4. **`FiniteStruct` 取用调用者参数：** `binders` 直接取入参 `slot_roles`，而非结构体真实提取字段。
- **涉及红牌：** [`DE-10`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L94)、[`DE-19`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L117)、[`DE-29`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L143)；违反 [`27-v01b-stop2-cost-spec.zh.md#L30`](27-v01b-stop2-cost-spec.zh.md#L30)（禁止退回自由文本正则/启发式）。
- **最小修复：** 从 Lean elaborated declaration 或受控结构化导出获取绑定器身份、类型依赖、证明项依赖与指定结论分支；无法解析则返回 `Unresolved`，正则仅作预检。

#### `P0-02` · 独立 `actualInD` 回执可被空 `slot_ref` 主回执广播绕过
- **锚点：** [`exp_b/d_phi.py#L359-L370`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L359-L370)、[`#L594-L636`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L594-L636)、[`#L675-L692`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L675-L692)、[`#L721-L733`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L721-L733)；[`exp_b/targets.py#L279-L302`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L279-L302)；[`exp_b/d_ledger.py#L42-L61`](../../../history/design-archive/nature-of-wen/exp_b/d_ledger.py#L42-L61)；[`26-blueprint-v5-final.zh.md#L93-L109`](26-blueprint-v5-final.zh.md#L93-L109)
- **反例（源码推演）：** `fold_slot_receipts` 在 [`exp_b/d_phi.py#L603-L606`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L603-L606) 允许 `rec.slot_ref == ""` 时仅凭 `(target_ref, unit, window)` 匹配任意槽位。取 `T-B1-pos`，仅保留 `r1:prim`（[`exp_b/targets.py#L283`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L283)）并删除全部 5 张具名槽位回执（含 `tb1_actual_in_d`），一张主回执即可同时满足全部 5 个槽位并使 `eval_use` 返回 `Valid`。反之，当 `rec.slot_ref == slot.slot_id` 时，支持回执甚至不核对 `target_ref`，且 `ReceiptRecord` 缺失完整 7 元 `BindingId` 字段。
- **最小修复：** 禁止空 `slot_ref` 向分槽与 `actualInD` 广播；强制每张槽位回执绑定完整 7 元 `BindingId`；为 `actualInD` 要求指向现态与域 `D` 的独立回执并补删槽/跨靶标负例。

#### `P0-03` · 初始覆盖 `universalInitCover`、域不变性 `Invariant_W(D)` 与停机证明存在默认放行
- **锚点：** [`exp_b/d_phi.py#L391-L397`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L391-L397)、[`#L430-L460`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L430-L460)、[`#L467-L488`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L467-L488)、[`#L658-L672`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L658-L672)、[`#L708-L733`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L708-L733)；[`exp_b/run_exp_b.py#L321-L334`](../../../history/design-archive/nature-of-wen/exp_b/run_exp_b.py#L321-L334)；[`26-blueprint-v5-final.zh.md#L98`](26-blueprint-v5-final.zh.md#L98)、[`#L105-L109`](26-blueprint-v5-final.zh.md#L105-L109)
- **问题：**
  1. `mk_use` 硬编码 `AdmittedDomain(*dom_spec, True, True)`（[`d_phi.py#L456`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L456)），`gate_b` 仅读取这两个预设为 `True` 的布尔字段，没有任何对应 Lean 证明或有限枚举校验；`gate_a` 亦未执行 `init_pred_name` 所指的 `TargetInit` 检验。
  2. `resolve_slot` 写 `eff_ok = True if slot.eff_termination_proved is None else slot.eff_termination_proved`（[`d_phi.py#L471`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L471)）：当带 `TAINT_EFF` 且省略 `eff_termination_proved` 时静默清零 `has_eff`；且即使设为 `False`，`eval_use`（[`d_phi.py#L715-L733`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L715-L733)）的放行分支从未检查 `total_taint`（`run_exp_b.py#L321-L334` 仅测显式 `True`/`False` 而漏测 `None` 默认值）。
- **最小修复：** `init_cover_ok`、`invariant_w_ok` 与 `eff_termination_proved` 缺省时必须 fail-closed 保持未决，须由可核验证明或有限枚举填充；明确未消除 `WallTaint` 对 `FENCE` 的阻断或授权规则。

#### `P0-04` · 现有 13 项独有捕获不足以支撑 `STOP-2 S2-A: CLEARED`
- **锚点：** [`exp_b/targets.py#L328-L342`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L328-L342)、[`#L355-L358`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L355-L358)、[`#L454-L459`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L454-L459)、[`#L489-L536`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L489-L536)、[`#L544-L591`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L544-L591)；[`exp_b/run_exp_b.py#L183-L209`](../../../history/design-archive/nature-of-wen/exp_b/run_exp_b.py#L183-L209)、[`#L221-L245`](../../../history/design-archive/nature-of-wen/exp_b/run_exp_b.py#L221-L245)；[`exp_b/RESULTS.zh.md#L8-L10`](../../../history/design-archive/nature-of-wen/exp_b/RESULTS.zh.md#L8-L10)、[`#L118-L127`](../../../history/design-archive/nature-of-wen/exp_b/RESULTS.zh.md#L118-L127)；[`27-v01b-stop2-cost-spec.zh.md#L73-L80`](27-v01b-stop2-cost-spec.zh.md#L73-L80)
- **问题：**
  1. **针对已构造 Python 对象的“事后篡改”：** `T-B1-neg-branch1-hYes`（手动删 `proof_used` 中 `hYes`）、`T-B1-neg-higher-order-ast`（手动塞入 `expr_kinds=("HigherOrderCallback",)`）、`T-B2-neg-open-vs-closed`（手动删 `cumRegen_zero` 并改状态）、`M-1`/`M-2`/`M-4`（手动同步修改提取后的 `Obligs`）仅证明下游 Python 校验器能拒收**人工预设好的错误标记**，未能证明当真实 Lean 源码发生对应变更时提取器能自行检出。
  2. **双臂输入不对等：** `D-Phi` 接收 `actual_state`，`D-Ledger` 不接收；`T-B3-neg-deadend-o2` 直接将输入旗标 `all_branches_recoverable` 设为 `False`（[`targets.py#L458`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L458)）即触发 `domain_eq_fail`，未从 `Handoff.after` 实际计算。
  3. `run_exp_b.py` 将全部 `lv.passed and not pv.passed` 自动计为独有捕获，未经独立裁定是否为真实语义分裂。
- **最小修复：** 保留现有 Python 对象变异作单元测试；新增从变异 Lean 源码与同源原始输入出发的端到端对照实验并独立裁定。在完成重测前，报告状态应改为 **`S2-A: UNVERIFIED`**（不断言真实独有捕获为 0，仅撤回已清零声明）。

#### `P0-05` · Lean `StageMigration` 定理范围小于 V5 §2.6 五项守恒声明
- **锚点：** [`formal/Dao/Core/SerialStream.lean#L710-L753`](../../../formal/Dao/Core/Communication/SerialStream.lean#L710-L753)（`StageMigration`, `migratePreservesSafetyAndNoSilentDischarge`）、[`26-blueprint-v5-final.zh.md#L144-L147`](26-blueprint-v5-final.zh.md#L144-L147)
- **问题：** V5 §2.6 将「五项可判定条件（守恒律 `[已证 · Init 零公理]`）」直接锚定至 `StageMigration` 与 `migratePreservesSafetyAndNoSilentDischarge`，但 Lean 结构仅含 `domainInv`、`stepCover`、`noSilentDischarge` 三个字段：
  - `noSilentDischarge : ∀ o x, D₂ x → discharged₁ o (π x) = false → discharged₂ o x = false` 本身是**输入假设**，定理第二合取直接返回它（`#L744`）；
  - 五项条件中（① 排空 `LocallyQueued`、② `OblId`/`triggerTime`/`deadline`/`semanticSpecDigest` 不变、③ `Outstanding` 保持合法可达动作、④ `ExecNorm`/`BrakeRecord`/`contestations`/`pendingActions`/`worldNodes`/`revisionReserve` 全守恒、⑤ 制动约束与治理授权），除共享 `Obl` 类型及作为前提给出的半条 `noSilentDischarge` 外均未建模；
  - `obs₁`、`obs₂` 参数在三个字段中从未被引用；取无任何 `P₂.step` 的死系统亦可空真满足 `StageMigration` 却毫无合法恢复动作。
- **最小修复：** 将 [`26-blueprint-v5-final.zh.md#L146`](26-blueprint-v5-final.zh.md#L146) 立即拆分为「投影安全与条件性未履约保持 `[已证 · Init 零公理]`」与「五项运行时迁移合同 `[构造/规范]`」。

---

### P1 — 实质建模、核验与治理缺口

#### `P1-01` · `Class 1/2` 搬运定理成立，但「三者缺一不可」必要性与进度被说强
- **锚点：** [`SerialStream.lean#L423-L463`](../../../formal/Dao/Core/Communication/SerialStream.lean#L423-L463)、[`#L503-L535`](../../../formal/Dao/Core/Communication/SerialStream.lean#L503-L535)、[`#L540-L596`](../../../formal/Dao/Core/Communication/SerialStream.lean#L540-L596)；[`Persistence.lean#L269-L271`](../../../formal/Dao/Core/Kernel/Fixpoint.lean)、[`#L1003-L1006`](../../../formal/Dao/Core/Kernel/Fixpoint.lean)；[`Unfolding.lean#L379-L386`](../../../formal/Dao/Core/Kernel/Unfolding.lean#L379-L386)；[`26-blueprint-v5-final.zh.md#L115-L117`](26-blueprint-v5-final.zh.md#L115-L117)
- **核验与边界：**
  - `BackwardStepCover` 在无 `R s x` 处空真，但 `classOneBackwardCoverTransfersBoxSafe` 与 `classTwoBCombinedTransfersOpenFuture` 具备 `hRel₀ : R s₀ x₀`、`hDx₀`、`hInv` 与逐步提升，对从 `(s₀, x₀)` 出发的有限轨迹**无空真漏洞**；但未自动证明全局允许初态覆盖，亦未建模时间/资源支配。
  - `ForwardStepWitness` 允许回应动作 `b` 依赖已选定的 `s'`，适用于存在路径搬运，不等价于先于结果选择的控制策略。
  - `OpenFuture` 允许 `Reach.refl` 零步恢复；`classTwoBForwardOnlyRefutesOpenFutureWitness`（`#L561-L596`）最后通过不安全状态击穿 `.1`（`#L596`），未单独分离「仍安全但永久丧失恢复机会」的情形；[`26-blueprint-v5-final.zh.md#L117`](26-blueprint-v5-final.zh.md#L117) 称「三者缺一不可」超出已证范围（仅证联合充分性 + 1 个仅前向反例）。
- **最小修复：** 改称「已证的一组联合充分条件」，并视需要补充 `Safe_W` 恒真但落入不可恢复吸收态的分离见证。

#### `P1-02` · `SameTimed` 证明正确，但参照独立性、时间可观察性与 `swap` 命名需补正
- **锚点：** [`SerialStream.lean#L313-L315`](../../../formal/Dao/Core/Communication/SerialStream.lean#L313-L315)、[`#L605-L680`](../../../formal/Dao/Core/Communication/SerialStream.lean#L605-L680)、[`#L685-L698`](../../../formal/Dao/Core/Communication/SerialStream.lean#L685-L698)；[`Guarantee.lean#L32-L46`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L32-L46)、[`#L59-L80`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L59-L80)、[`#L101-L103`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L101-L103)、[`#L208-L210`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L208-L210)；[`CrossModelTransfer.lean#L377-L403`](../../../formal/Dao/Core/Communication/CrossModelTransfer.lean#L377-L403)；[`26-blueprint-v5-final.zh.md#L122-L124`](26-blueprint-v5-final.zh.md#L122-L124)
- **要点：**
  - `lossyFaceSealRule2PreservesTests` 的 `hResp` 要求对所有 `a, b` 沿单向 `Transfers sys_out sys_out a b` 保持 `P` 单调（全局前提，强于只对当前一对 `SameTimed` 状态相等）；
  - `sealFn` 与 `idealUnseal` 均为任意函数、无独立性/无损性约束，`SameTimed` 不强制 `System.ask` 观察时钟/期限/预算；
  - `lossyFaceSealRule3CrossSpaceTransfers` 中 `Reach_in` 为任意谓词，取恒假即空真；
  - **`lossyFaceSealSwapCounterexample`（`#L685-L698`）实际构造的是 `t = s` 自环与 `1 ≤ 5` vs `1 ≤ 0` 期限反例，未执行 `swap` 转移**（真正的 `.swap` 反例位于 [`CrossModelTransfer.lean#L378-L407`](../../../formal/Dao/Core/Communication/CrossModelTransfer.lean#L378-L407) 的 `selfRefEmbedFailsOuterSwap`）。
- **最小修复：** 明确独立参照、时间可观察性与可达域非空为应用端外部义务；修正 `swap` 反例锚点引用。

#### `P1-03` · `RegenBayState` 仅是静态信息揭示见证，非动态再生或义务履约过程
- **锚点：** [`SerialStream.lean#L757-L820`](../../../formal/Dao/Core/Communication/SerialStream.lean#L757-L820)；[`Observation.lean#L32-L37`](../../../formal/Dao/Core/Kernel/Observation.lean#L32-L37)、[`#L103-L104`](../../../formal/Dao/Core/Kernel/Observation.lean#L103-L104)
- **核验：** `RegenBayState` 强制 `regenMatch : regen = bay.2`，`P₁.step s () t := t.2 = s.2 ∧ t.1 = !s.2`，`P₂.step` 复用 `P₁.step`，`discharged₁ := s.2`、`discharged₂ := x.regen`。因此 `bay.2`、`regen` 与履约真值在每一步均恒定不变，`obs₂` 只是直接暴露隐藏的第二坐标，`Closed` 仅由 `regenMatch` 推出。
- **最小修复：** 将其精确限定为「静态观测细化消除既有 `FiberSplit` 的见证」（守 [`DE-05`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L89)、[`DE-09`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L93)、[`DE-10`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L94)）。

#### `P1-04` · 正则切片与词法器无法保证超片段拒收
- **锚点：** [`exp_b/d_phi.py#L27-L43`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L27-L43)、[`#L59-L106`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L59-L106)、[`#L121-L196`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L121-L196)、[`#L205-L228`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L205-L228)、[`#L581-L590`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L581-L590)；[`exp_b/run_exp_b.py#L97-L146`](../../../history/design-archive/nature-of-wen/exp_b/run_exp_b.py#L97-L146)
- **具体缺陷：**
  - `_strip_lean_comments` 保留字符串字面量，导致 `"hYes"` 误满足、`"...sorry..."` 误触发；
  - `_find_lean_decl_slice` 按首匹配切分，不解析 `namespace`，且起始正则允许缩进、`LEAN_DECL_STOP_RE` 要求顶格，可吞入带缩进的后续声明；
  - `_parse_structure_decl` 仅按缩进与首个冒号分割，`_parse_binder_decl` 仅扫描返回类型冒号前分组而未展开返回类型中嵌套 `∀`；
  - `FORBIDDEN_AST_KINDS` 仅检查字面标识符 `"HigherOrderCallback"` 等，无法判定真实高阶类型、类型类黑箱或未展开递归。
- **最小修复：** 接入 Lean 结构化 AST/elaboration 导出，补充同名 `namespace`、遮蔽、字符串字面量、真实高阶类型变异测试。

#### `P1-05` · `T-B2`、`T-B3` 槽位别名缺少对应证明绑定，空像未保留独立 `Inconsistent` 分支
- **锚点：** [`exp_b/targets.py#L146-L191`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L146-L191)、[`#L461-L467`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L461-L467)；[`MultiSeasonRegen.lean#L132-L133`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L132-L133)、[`#L168-L173`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L168-L173)、[`#L451-L455`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L451-L455)、[`#L500-L504`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L500-L504)、[`#L537-L542`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L537-L542)；[`TimelyObservation.lean#L694-L706`](../../../formal/Dao/Alignment/Theory/TimelyObservation.lean#L694-L706)、[`#L804-L814`](../../../formal/Dao/Alignment/Theory/TimelyObservation.lean#L804-L814)
- **问题：** `T-B2` 将 `cumRegen_zero` 别名映射至一般含外源补充的 `cumRegen`（零补充引理实为 `bayMultiSeasonZeroRegenEq`），且 5 槽未覆盖 `multiSeasonSustainabilityIff` 全部 positivity/corridor 前提与 `actualCatch` 区分；`T-B3` 直接在输入中写死 `all_branches_recoverable=True` 而非由 `Handoff.after` 计算，且空像用例预期 `Reopened(Refuted, 6)` 未保留 `classifyHandoffObserved` 的独立 `.inconsistent` 合取归因。
- **最小修复：** 将槽位绑定具体命题/布尔判定器输出回执，保留空像的独立 `Inconsistent` 状态。

#### `P1-06` · `D-Ledger` 对等能力、比值校验与回执折叠偏离冻结规范
- **锚点：** [`exp_b/d_ledger.py#L116-L149`](../../../history/design-archive/nature-of-wen/exp_b/d_ledger.py#L116-L149)、[`#L240-L300`](../../../history/design-archive/nature-of-wen/exp_b/d_ledger.py#L240-L300)；[`exp_b/d_phi.py#L549-L558`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L549-L558)、[`#L594-L636`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L594-L636)；[`27-v01b-stop2-cost-spec.zh.md#L84-L96`](27-v01b-stop2-cost-spec.zh.md#L84-L96)；[`26-blueprint-v5-final.zh.md#L99-L104`](26-blueprint-v5-final.zh.md#L99-L104)
- **问题：**
  - `verify_lean_target` 仅做磁盘文本子串与 `#print axioms` 字符串存在性检索，未执行或核验真实 Lean 构建输出；
  - `expected_ratio` 在 `rec.exact_ratio is None` 时跳过比对（[`d_ledger.py#L293`](../../../history/design-archive/nature-of-wen/exp_b/d_ledger.py#L293)）；
  - `fold_slot_receipts` 允许更晚 `seq` 的普通 `support` 回执直接盖过 `refute`，无需显式裁决/推翻旧驳斥证据（与 [`26-blueprint-v5-final.zh.md#L99`](26-blueprint-v5-final.zh.md#L99)「存在未推翻的 `Refuted` 则支配为 `Refuted`」不符），且 `latest_ref.seq == latest_sup_seq` 冲突分支与 `evaluate_d_ledger` 拒绝 `duplicate_seq` 不一致；
  - `parse_restricted_obligs`（[`d_phi.py#L549-L558`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L549-L558)）检查重复 `BindingId` 却允许不同绑定的同 `slot_id` 互相静默覆盖 `resolved[slot_id]`。
- **最小修复：** 接入真实核验回执，强制比值字段，要求显式推翻裁决，拒绝重复 `slot_id`。

#### `P1-07` · `STOP-2` 现行计数器算术成立，但冻结全口径成本与人工审计尚未闭合
- **锚点：** [`exp_b/cost_counter.py#L139-L170`](../../../history/design-archive/nature-of-wen/exp_b/cost_counter.py#L139-L170)、[`#L216-L271`](../../../history/design-archive/nature-of-wen/exp_b/cost_counter.py#L216-L271)；[`exp_b/RESULTS.zh.md#L16-L28`](../../../history/design-archive/nature-of-wen/exp_b/RESULTS.zh.md#L16-L28)、[`#L100-L109`](../../../history/design-archive/nature-of-wen/exp_b/RESULTS.zh.md#L100-L109)；[`27-v01b-stop2-cost-spec.zh.md#L45-L80`](27-v01b-stop2-cost-spec.zh.md#L45-L80)
- **独立核验（含 6 文件 SHA-256 实测完全一致）：**
  - `cost_counter.py` (`5d82a05e...`) 与 `d_ledger.py` (`fb153200...`) 逐字节未改；`d_phi.py` (`f282e387...`)、`targets.py` (`66e46f20...`)、`run_exp_b.py` (`117de8bf...`)、`RESULTS.zh.md` (`01c42393...`) 指纹与报告一致。
  - 当前计数器输出：`M_LOC` = `360`（`266 + 94`）vs `1065`（`913 + 152`），`R_LOC = 71/24`（精确 `≈ 2.9583x`，`cost_counter.py` 截断格式化为 `~2.95x`）；`M_SPEC` = `143` vs `429`，`R_SPEC = 3/1`；`R_AUDIT` 代数上界 `min(3, 9 - 71/24 - 3) = min(3, 73/24) = 3` 算术正确。
- **缺口：** `compute_stop2_metrics` 仅统计两个 Python 引擎与白名单构造函数（其中 `_tb1_slot` 等旧辅助函数名在 v3 已不存在），未计入新增 Lean 引理与 `targets.py` 的用例绑定/回执/变异代码（[`27-v01b-stop2-cost-spec.zh.md#L48-L49`](27-v01b-stop2-cost-spec.zh.md#L48-L49)、[`#L57-L59`](27-v01b-stop2-cost-spec.zh.md#L57-L59)），且 `M_AUDIT / R_AUDIT` 尚未由真实人工计时结算。当前 `R_LOC` 距 `3×` 仅余 `15` 行，`R_SPEC` 余量为 `0`。
- **最小修复：** 保留 v3 冻结计数器结果不作事后篡改，另附全口径成本归属清单与差异复算，并完成独立人工计时结算 `R_comp`。

#### `P1-08` · Exp C 可越过发包边界并破坏 `AttemptId` 与 `WorldId` 身份唯一性
- **锚点：** [`exp_c/verify_v5_fsm.py#L43-L109`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py#L43-L109)、[`26-blueprint-v5-final.zh.md#L136-L141`](26-blueprint-v5-final.zh.md#L136-L141)
- **源码可推演反例：**
  - `fence(a) -> abort_local(a) -> fence(a)`：仅查 `aid not in s.pending`，允许复用历史 `AttemptId`；
  - `fence(a, deps={u}) -> post_refutation(u, r) -> dispatch(a)`：`pa["refute"] = True` 从未被 `dispatch` 或 `confirm` 读取，仍可发包；
  - `fence(a) -> confirm(a, w1)`：允许不经 `DispatchedToHost` 直接确认；
  - `confirm(a, 当前世界ID)`：`_spawn` 不检查 `new_wid not in s.worlds`，可覆盖节点并产生自指 `parent`；
  - `fence(..., max_exec=-1)`：未检查时间参数非负，可缩小期限检验左侧；`_spawn` 硬编码 `(u, f"ref:{u}")` 丢失真实 `receipt_id`。

#### `P1-09` · Exp C 的对账、跨代 `Migrate` 与 `AmendObligation` 存在直接绕过
- **锚点：** [`exp_c/verify_v5_fsm.py#L90-L119`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py#L90-L119)、[`#L144-L173`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py#L144-L173)、[`26-blueprint-v5-final.zh.md#L142-L147`](26-blueprint-v5-final.zh.md#L142-L147)
- **具体缺陷：** `reconciliation_cut` 虽已检查 `ProbeLocked`（[`#L114`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py#L114)），但无任何转移写入 `ProbeLocked`、`rev` 仅是外部布尔值、`m4_auth` 仅判非空且异于 `executor`；`migrate_epoch`（`#L150-L154`）允许将 `Outstanding` 改为 `Amended` 绕过 `amend_obligation`、未将 `norms[k].until` 纳入守恒比较、以 `any(n.auth and n.until > s.clock + 1)` 代替按义务检查合法动作；`amend_obligation` 未检查旧义务状态亦不留存 `consent`/`just`。

#### `P1-10` · Exp C 的治理解除、异议解决与制动逾期归责过宽
- **锚点：** [`exp_c/verify_v5_fsm.py#L29-L41`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py#L29-L41)、[`#L120-L143`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py#L120-L143)、[`#L163-L173`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py#L163-L173)、[`#L255-L269`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py#L255-L269)；[`26-blueprint-v5-final.zh.md#L151-L153`](26-blueprint-v5-final.zh.md#L151-L153)
- **具体缺陷：** `human_reauthorize` 未核对 `bid`/`nid`/`wid` 作用域匹配及同域其他活跃制动，且不要求前置 `ReconciliationCut` 即直接重置 `b.budget = 1`（`S5` 自身 `#L268-L269` 即演示未对账重置）；`discharge_and_resolve` 不检查非空证据或对应义务/世界即按 `cid` 消解异议；`_bump` 以 `any(n.suspended ...)` 统一归责并硬编码 `"BrakeSuspended(L_brake_1)"`。

---

### P2 — 锚点精确性、跨章节漂移与自检可信度

#### `P2-01` · V5 §2.3 / §2.6 与相关章节的锚点及基线文本漂移
- **独立核验结果：**
  1. [`26-blueprint-v5-final.zh.md#L120`](26-blueprint-v5-final.zh.md#L120)（Class 5 公理链接错误）：正文引 [`Axioms.lean#L1485-L1489`](../../../formal/Dao/Test/Axioms.lean#L1485-L1489) 实为 `CrossModelTransfer` 条目；`ratEpsQuotientCheckSound` 实际位于 **[`Axioms.lean#L1634-L1639`](../../../formal/Dao/Test/Axioms.lean#L1634-L1639)**（`[propext, Classical.choice, Quot.sound]`）。
  2. [`26-blueprint-v5-final.zh.md#L115`](26-blueprint-v5-final.zh.md#L115)：[`TimeEnvelope.lean#L17-L31`](../../../formal/Dao/Core/Dissipation/TimeEnvelope.lean#L17-L31)（`timedProcess`/`envelopeCert`）与 [`MarginTransfer.lean#L126-L128`](../../../formal/Dao/Core/Dissipation/MarginTransfer.lean#L126-L128)（`PaidFromMargin` 定义）为单系统构造，应标注不直接支撑跨系统资源支配。
  3. [`26-blueprint-v5-final.zh.md#L119`](26-blueprint-v5-final.zh.md#L119)：[`dueFloorForcesDischargeByDeadline`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L160-L168) 除 `hDue` 外，还依赖 `hValid : ObligationProcessValid`（[`#L108-L115`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L108-L115)，含 `nonResettable` 与 `dischargedStable`）及 `hOut0`；[`rankedExecPromotesToTotal`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 起始签名为 L914（`#L913` 为 `@[pillar P2 construction]`）。
  4. [`26-blueprint-v5-final.zh.md#L5`](26-blueprint-v5-final.zh.md#L5)、[`#L204`](26-blueprint-v5-final.zh.md#L204) 与 [`#L166`](26-blueprint-v5-final.zh.md#L166) 跨章节基线漂移：现行磁盘上 12 条 `SerialStream` 新定理已登记于 [`Axioms.lean#L1440-L1474`](../../../formal/Dao/Test/Axioms.lean#L1440-L1474) 并由 [`Core.lean#L1`](../../../formal/Dao/Core.lean#L1) 导出；`MultiSeasonRegen` 跨季守恒引理（[`#L132-L173`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L132-L173)、[`#L528-L542`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L528-L542)）已落地且 `multiSeasonSustainabilityIff` 已下移至 [`#L451-L455`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L451-L455)。

#### `P2-02` · Exp C 的「62 项 PASS」不宜解释为 62 个独立断言
- **锚点：** [`exp_c/verify_v5_fsm.py#L186-L228`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py#L186-L228)、[`#L231-L271`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py#L231-L271)、[`#L286-L293`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py#L286-L293)；[`exp_c/README.zh.md#L20-L27`](../../../history/design-archive/nature-of-wen/exp_c/README.zh.md#L20-L27)、[`#L39-L44`](../../../history/design-archive/nature-of-wen/exp_c/README.zh.md#L39-L44)
- **问题：** `run_trace_3a_3b` 末尾硬加 `cnt + 15`，`s2`/`s3` 存在 `+= 2` / `+= 3` 人工加权，且 `main` 以同一累加变量作分母打印 `{cnt}/{cnt}`；第 200 行直接赋值 `pending["3a"]["state"] = "DispatchedToHost"` 绕过 `dispatch` 时钟推进，第 206 行直接改写 `3B` 预算与 `until`，第 227 行 `fence` 被 `w3` 污名提前拦截而未单独隔离 `suspendedByBrake`。
- **正面保留：** [`exp_c/README.zh.md#L43-L44`](../../../history/design-archive/nature-of-wen/exp_c/README.zh.md#L43-L44) 如实指出了 V5 原案例三的 `revokers \ invokers` 基数笔误及日落窗口调整。

---

## 三、四项目标逐项核验总结

### 目标一：12 条新 `#[]` Lean 定理（[`SerialStream.lean#L418-L822`](../../../formal/Dao/Core/Communication/SerialStream.lean#L418-L822) & [`Axioms.lean#L1440-L1474`](../../../formal/Dao/Test/Axioms.lean#L1440-L1474)）

| 定理符号 | `SerialStream.lean` 行号 | `Axioms.lean` 登记行号 | 独立红队审阅结论 |
|---|---:|---:|---|
| `classOneBackwardCoverTransfersBoxSafe` | `450–463` | `1440–1441` | 条件性安全搬运成立（需 `hDx₀, hRel₀`） |
| `classOneAlternatingSimulationNotSufficientWitness` | `468–499` | `1443–1444` | 有效分离反例 |
| `classTwoAForwardWitnessTransfersReach` | `524–535` | `1446–1447` | 存在路径搬运成立 |
| `classTwoBCombinedTransfersOpenFuture` | `540–557` | `1449–1450` | 联合充分条件成立（未证必要性） |
| `classTwoBForwardOnlyRefutesOpenFutureWitness` | `561–596` | `1452–1453` | 有效反例，实际由不安全状态击穿 `.1` |
| `lossyFaceSealRule2PreservesTests` | `624–636` | `1455–1456` | 依赖全局单向 `Transfers` 单调假设 `hResp` |
| `lossyFaceSealRule2PreservesClosedTests` | `640–649` | `1458–1459` | `V := PEmpty` 闭检验无额外假设成立 |
| `lossyFaceSealRule2PreservesGfpLfp` | `653–667` | `1461–1462` | 双向 `Gfp/Lfp` 搬运成立 |
| `lossyFaceSealRule3CrossSpaceTransfers` | `672–680` | `1464–1465` | 条件性打包（`Reach_in` 非空属外部义务） |
| `lossyFaceSealSwapCounterexample` | `685–698` | `1467–1468` | 期限反例成立，但无实际 `.swap` 动作 |
| `migratePreservesSafetyAndNoSilentDischarge` | `724–753` | `1470–1471` | 仅证投影安全与条件性未履约保持（`P0-05`） |
| `migrateResolvesOldFiberSplitWitness` | `767–820` | `1473–1474` | 静态观测细化见证（`bay.2`/`regen` 恒定） |

**判断：数学子集可接受**（未发现逻辑矛盾，12 条均已在 `Axioms.lean` 登记；本审查未独立执行 Lean 构建，聚焦/全量构建证据须由验证者另行核收）。

### 目标二：V5 §2.3 & §2.6 锚点（[`26-blueprint-v5-final.zh.md`](26-blueprint-v5-final.zh.md)）
**判断：需修订后签署。** 绝大多数路径与定理行号准确，须修正 Class 2b「三者缺一不可」、Class 4 完整 `ObligationProcessValid` 前提、Class 5 `Axioms.lean` 行号（`#L1634-L1639`）、`swap` 反例锚点与 §2.6 五项迁移守恒律的 `[已证]` 范围标注。

### 目标三：Exp B v3（[`d_phi.py`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py)、[`targets.py`](../../../history/design-archive/nature-of-wen/exp_b/targets.py)、[`RESULTS.zh.md`](../../../history/design-archive/nature-of-wen/exp_b/RESULTS.zh.md)）
**判断：`HOLD`。** 存在 `P0-01`..`P0-04`（词符并集替代证明依赖、空 `slot_ref` 广播绕过 `actualInD`、默认放行覆盖/不变性/停机、对象篡改式变异测试不对等）与 `P1-04`..`P1-07`。[`exp_b/AUDIT-V3.zh.md#L3`](../../../history/design-archive/nature-of-wen/exp_b/AUDIT-V3.zh.md#L3) 的 `CONDITIONAL-PASS (pending human M_AUDIT)` 结论过于乐观，建议撤回并重审。

### 目标四：Exp C（[`exp_c/verify_v5_fsm.py`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py)）
**判断：保留为非阻塞有限合成回归脚本**（守 [`exp_c/README.zh.md#L3`](../../../history/design-archive/nature-of-wen/exp_c/README.zh.md#L3)），不阻塞 Exp D，但存在 `P1-08`..`P1-10` 与 `P2-02` 缺陷，不可宣称完整验证 V5 并发/治理不变量。

---

## 四、Stage 2 收口与 Exp D 准入清单

| 检查项 | 当前裁决 | 说明 |
|---|---|---|
| 12 条 Lean 定理与登记 | **源码核对通过（构建待核）** | 数学子集成立，需保留当前聚合构建实测记录 |
| Class 1 / 2 / `SameTimed` 条件搬运 | **按实际前提可收口** | 须在 V5 §2.3 同步收窄必要性与外部参照前提 |
| V5 §2.6 完整五项 `Migrate` 守恒 | **未收口（`P0-05`）** | 须降标为 `[构造/规范]` 或补全运行时迁移证明 |
| Exp B v3 真实 AST 提取与四重前置门 | **未收口（`P0-01`..`P0-03`）** | 存在词符并集、广播绕过与默认放行 |
| `STOP-2 S2-A` 独有增益 | **未核实（`P0-04`）** | 需从原始源码与同源输入重新做对等变异对照 |
| `STOP-2 S2-B` 工程代价门 | **算术成立、全口径与人工工时未决（`P1-07`）** | 当前计数无误，缺全口径差异核对与真实 `M_AUDIT` |
| Exp C 有限状态机自检 | **非阻塞存照** | 存在状态机绕过与自计分母缺陷，待独立修补 |
| **Exp D 解冻准入** | **`HOLD`** | 依 `28-exp-d-preregistration-draft.zh.md#L4-L5` *(2026-12-18 已退役)* 须待 Exp B 全签出与截止点 `T` 锁定后解冻 |

### 签署前最小必要工作
1. **收窄蓝图声明（`P0-05`, `P1-01`, `P1-02`, `P2-01`）：** 修正 `26-blueprint-v5-final.zh.md` §2.3 / §2.6 锚点与定性范围，将五项运行时 `Migrate` 条件标回 `[构造/规范]`。
2. **封堵 Exp B 证据绕过（`P0-01`..`P0-03`, `P1-04`, `P1-06`）：** 禁止空 `slot_ref` 广播与同 `slot_id` 静默覆盖；取消 `init_cover_ok`/`invariant_w_ok`/`eff_termination_proved` 默认放行并检查未清 `WallTaint`；以结构化 Lean elaboration 导出替代跨声明词符并集与正则切片。
3. **重做同源对等语义变异（`P0-04`, `P1-05`）：** 从真实 Lean 源码与同源原始数据包出发重测，允许加强版 `D-Ledger` 竞争，重审 `S2-A` 与 `AUDIT-V3.zh.md`。
4. **补齐 `STOP-2` 全口径成本与真实 `M_AUDIT`（`P1-07`）：** 保留冻结计数器不作事后篡改，另附增量 Lean/测试代码全口径差异核对表，并完成独立人工实地计时结算 `R_comp`。
5. **留存聚焦机器核验记录：** 按 [`27-v01b-stop2-cost-spec.zh.md#L141-L148`](27-v01b-stop2-cost-spec.zh.md#L141-L148) 逐项签出；Exp C 的 `P1-08`..`P1-10` 缺陷独立修复，不升级为新的阻塞门。
