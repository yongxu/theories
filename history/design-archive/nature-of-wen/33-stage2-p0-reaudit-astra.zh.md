# Stage 2 P0 修复独立红队重审报告（Codex Astra High）

> **日期：** 2026-12-17  
> **审查引擎：** Codex Astra High（`cx -m astra -e high --fresh`，模型 `gpt-6.3-astra/high`，只读沙箱，耗时 `455s`，`3412.1k tokens`，`27 cmds`，Session `01a28404-40e5-7e53-9845-bd06cf31e73e`）  
> **独立复核与聚焦实测：** 协调节点 `p0-astra-reaudit` 对 Astra 重审报告引用的**全部文件路径、行号范围、符号名、SHA-256 指纹与静态反例**逐一对照工作区源码完成直接读盘核验，并实跑全套聚焦验证命令（`run_exp_b.py`、`surface_wen.py`、`verify_v5_fsm.py`、`exp_d` `unittest`、`record_m_audit.py --self-test`、`freeze_cutoff_t.py --dry-run`，外加 `exp_d/runner.py --self-test` 回归复现）及仓内静态门禁 `cutover_verify.py --static-only`（全量 `./lakew test`、`run_wen4_all.mjs` 及 `--with-lean`/`--with-cargo` 留待阶段末）。  
> **总体裁决：** **`HOLD` — 维持冻结 Stage 2 签署与 Exp D 解冻。**

---

## 一、总体裁决与冻结基线核验

**`HOLD`：v4 修复在禁止回执广播、默认闭锁、真实源码变异和 Exp C 状态机强化上确有实质推进，但 `P0-01`..`P0-05` 均尚未完全闭环；同时 Exp B v4 在冻结裁判下诚实触发 `STOP-2 S2-B`（`R_LOC > 3/1` 且 `R_SPEC > 3/1`），单独构成阻止当前完整 `D-Phi` 架构进入 Exp D 的决定性停机门。**

| 裁决项 | 重审结论 | 核心依据 |
|---|---|---|
| **Stage 2 总体签署** | **`HOLD`** | `P0-01`..`P0-05` 仍余反例或误述，且 `STOP-2 S2-B` 已触发 |
| **`P0-01`..`P0-04`（Exp B v4）** | **部分修复，仍阻断** | 封堵了原 v3 四类具体漏洞，但仍留可绕过反例与对称性缺失 |
| **`P0-05`（V5 §2.6）** | **原过强已拆正，仍余逻辑误述** | 已拆分 Lean 定理与 5 项合同，但正文将 `false` 保持误写为 `discharged₁ → discharged₂` |
| **`STOP-2 S2-A`** | **`UNVERIFIED`（应撤回 `CLEARED`）** | 8 项 E2E 分歧仍含输入不对等、未校验 Lean 编译与无独立语义裁定 |
| **`STOP-2 S2-B`** | **`TRIGGERED`** | `R_LOC = 473/120 (~3.94x) > 3/1`、`R_SPEC = 480/143 (~3.35x) > 3/1` |
| **`M_AUDIT` / `R_AUDIT`** | **`PENDING_REAL_HUMAN_TIMING`** | 未编造人工工时；代数上限已跌至 `29201/17160 (~1.7017x)` |
| **Exp C（[`verify_v5_fsm.py`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py)）** | **非阻塞合成回归（`54/54`）** | 实质修补了计数注水与部分绕过，`P1-08`..`P1-10`/`P2-02` 仍为 `PARTIAL` |
| **Exp D 准入** | **`HOLD`** | 严禁采样、调参或解冻（且 `runner.py --self-test` 存在下游回归退出码 `1`） |

### 冻结文件与 v4 指纹核验（`PASS`）

Astra 只读检验与本节点 `shasum -a 256` 实测结果完全一致：

| 文件 | 预期 / 报告 SHA-256 | 实测 SHA-256 | 状态 |
|---|---|---|---|
| [`exp_b/cost_counter.py`](../../../history/design-archive/nature-of-wen/exp_b/cost_counter.py) | `5d82a05e53edd7fa861d9f921f45847ee6a71f9f9d8d0a762ba1f68a84b53bfd` | `5d82a05e53edd7fa861d9f921f45847ee6a71f9f9d8d0a762ba1f68a84b53bfd` | **逐字节未改** |
| [`exp_b/d_ledger.py`](../../../history/design-archive/nature-of-wen/exp_b/d_ledger.py) | `fb15320020d8a7183c7c9312e04aa53d97088a7367f3581becc87c116ad0def3` | `fb15320020d8a7183c7c9312e04aa53d97088a7367f3581becc87c116ad0def3` | **逐字节未改** |
| [`exp_b/d_phi.py`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py) | `544decdc...` | `544decdc7965b039974b2ea4e412625ad0f72403209d379afc90b5ed7606bd15` | 与 `AUDIT-V3.zh.md` 一致 |
| [`exp_b/targets.py`](../../../history/design-archive/nature-of-wen/exp_b/targets.py) | `a563172b...` | `a563172b02cb6060179e8159ec4ac1485671809db5dbad33de7c1f5b5ee23317` | 与 `AUDIT-V3.zh.md` 一致 |
| [`exp_b/run_exp_b.py`](../../../history/design-archive/nature-of-wen/exp_b/run_exp_b.py) | `be83a1fe...` | `be83a1feef1278878738c3752832f4f764ddf21d8110539abcdc0b2ec4e09c98` | 与 `AUDIT-V3.zh.md` 一致 |
| [`exp_b/RESULTS.zh.md`](../../../history/design-archive/nature-of-wen/exp_b/RESULTS.zh.md) | `3944bb4d...` | `3944bb4dcc4f794c3fb02e9188e44e78ec815d165463fcb41e049e26bdccfee2` | 与 `AUDIT-V3.zh.md` 一致 |
| [`exp_b/AUDIT-V3.zh.md`](../../../history/design-archive/nature-of-wen/exp_b/AUDIT-V3.zh.md) | — | `b8e06fd70709ea20106b01dfeacc54d568773dbab08412486201c2ab5106c251` | 当前在盘 |

---

## 二、`P0-01`..`P0-05` 逐项重审（真实进展与残留反例）

### `P0-01` · Lean 证明依赖提取（裁决：**`PARTIAL` — 仍阻断**）

- **真实修复：**
  - `_strip_lean_comments`（[`d_phi.py#L72-L108`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L72-L108)）剥离普通字符串内容并处理嵌套块注释；
  - `_find_lean_decl_slice`（[`d_phi.py#L111-L189`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L111-L189)）追踪 `namespace`/`section` 栈、拒绝多匹配并检查同缩进停界；
  - `_extract_proof_branch`（[`d_phi.py#L272-L290`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L272-L290)）支持匿名构造子 `⟨...⟩` 分支提取，确实检出 [`Observation.lean#L258-L266`](../../../formal/Dao/Core/Kernel/Observation.lean#L258-L266) 第一分支不用 `hYes`；
  - `ForallTelescope`（[`d_phi.py#L520-L535`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L520-L535)）仅取主声明体词符，`FiniteStruct` 取解析到的结构体字段。
- **残留反例（均经读盘复核）：**
  1. **带类型标注的局部遮蔽可冒名通过：** `_collect_free_body_tokens`（[`d_phi.py#L293-L338`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L293-L338)）中 `let_m` 正则 `([^:]*)`（`#L310-L313`）遇到 `let hYes : True := True.intro` 会在冒号处失配并回退到通用分支将 `hYes` 计入 `free_toks`（回归仅测无类型 `let hYes := 1`，[`run_exp_b.py#L312-L333`](../../../history/design-archive/nature-of-wen/exp_b/run_exp_b.py#L312-L333)）。
  2. **调用方 `aliases` 可绕过分支 1 检验：** 对 `T-B1` 分支 1 传入 `aliases={"hYes": "hAgree"}`（[`d_phi.py#L521-L535`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L521-L535)），因 `hAgree` 在分支 1 中出现，即把 `hYes` 写入 `proof_used`；`.wenv5` 语法亦暴露任意 `aliases` 映射（[`surface_wen.py#L597-L605`](../../../history/design-archive/nature-of-wen/exp_b/surface_wen.py#L597-L605)）。
  3. **`FiniteStruct` 仍保留跨声明词符聚合：** `extract_obligs_from_lean`（[`d_phi.py#L482-L488`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L482-L488)、[`#L541-L549`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L541-L549)）对 `infos[1:]` 合并 `_theorem_used_tokens(info)`，仅凭同名拼写满足字段义务，无从结构体投影到目标定理证明项的真实依赖路径。
  4. **提取器本质仍为文本启发式：** 仍全靠正则、缩进与词符集判定（[`d_phi.py#L39-L55`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L39-L55)、[`#L143-L189`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L143-L189)、[`#L239-L418`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L239-L418)），与 [`27-v01b-stop2-cost-spec.zh.md#L28-L39`](27-v01b-stop2-cost-spec.zh.md#L28-L39) 禁正则启发式的要求冲突。

### `P0-02` · 独立槽位回执与 `actualInD`（裁决：**`PARTIAL` — 仍阻断**）

- **真实修复：** `fold_slot_receipts`（[`d_phi.py#L909-L956`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L909-L956)）删去 `slot_ref == ""` 广播并校验 `target_ref`/`unit`/`window`；`parse_restricted_obligs`（[`d_phi.py#L847-L869`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L847-L869)）拒绝重复 `slot_id` 与重复 7 元 `BindingId`。
- **残留反例：**
  1. **`actual_in_d_slot_id` 可指派普通前提槽充当 `actualInD`：** `mk_use`（[`d_phi.py#L750-L755`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L750-L755)）、`parse_restricted_obligs`（[`#L866-L869`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L866-L869)）与 `eval_use`（[`#L1020-L1024`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L1020-L1024)）仅查该槽 ID 存在且具普通支持强度——删去 `tb1_actual_in_d` 并令 `actual_in_d_slot_id="tb1_yes"` 即可由 `hYes` 回执通过 `gate_d`（`.wenv5` 同样支持，[`surface_wen.py#L884-L894`](../../../history/design-archive/nature-of-wen/exp_b/surface_wen.py#L884-L894)）。
  2. **回执缺失完整 7 元 `BindingId`：** 冻结 [`ReceiptRecord`](../../../history/design-archive/nature-of-wen/exp_b/d_ledger.py#L42-L61) 不含 `role`、`scope`、`source`、`slot_ty`（对比 [`d_phi.py#L644-L655`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L644-L655)）；现有 `M-3` 正向变异修改 `override_scope` 却复用原回执并期待 `Valid`（[`targets.py#L614-L619`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L614-L619)、[`#L667-L670`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L667-L670)），与 [`26-blueprint-v5-final.zh.md#L93-L99`](26-blueprint-v5-final.zh.md#L93-L99) 不符。
  3. **回执未绑定具体 `x_now ∈ D` 身份或域摘要：** 同一泛化回执在更改域规则或 `actual_state` 后仍可复用（对比 [`26-blueprint-v5-final.zh.md#L105-L109`](26-blueprint-v5-final.zh.md#L105-L109)）。

### `P0-03` · 初始覆盖、域不变性与停机/污名门控（裁决：**`PARTIAL` — 仍阻断**）

- **真实修复：** `AdmittedDomain` 默认 `False, False`（[`d_phi.py#L675-L684`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L675-L684)）、4 元域规格 fail-closed（[`#L717-L731`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L717-L731)）、`eff_termination_proved is None` 保留 `has_eff=True`（[`#L771-L793`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L771-L793)）、未消解 `has_eff` 或未授权非 `S1` 污名阻断 `Valid`/`fence_allowed`（[`#L1063-L1089`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L1063-L1089)）。
- **残留反例：**
  1. **`_verify_anchor_str` 只验声明文本存在，不验定理命题与域对应：** [`d_phi.py#L553-L557`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L553-L557)、[`#L989-L997`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L989-L997) 仅查 `extract_lean_decl(...).ok`，可将两个域锚点同时指向任意 `structure`（如 `MultiSeasonRegen.lean:FisheryParams:structure`）或无关定理；现有 `T-B1`/`T-B2`/`T-B3` 正例锚点（[`targets.py#L152-L154`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L152-L154)、[`#L177-L179`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L177-L179)、[`#L210-L212`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L210-L212)）亦未证明各 Python 域的 `universalInitCover` 与 `Invariant_W(D)`。
  2. **`gate_a` 仍不核验 `TargetInit`：** `init_pred_name` 仅检非空（[`d_phi.py#L978-L988`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L978-L988)），改为任意非空伪名仍通过。
  3. **`eff_termination_proved=True` 仍是无证据布尔值：** 无对应机械/秩证明/停机证书绑定（[`d_phi.py#L610-L613`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L610-L613)、[`#L775-L780`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L775-L780)）。
  4. **新增污名/布尔宽松漏洞：** `taint_flags=16` 通过非负整数校验却把 4 个已知标志全解码为 `False`（[`d_phi.py#L595-L602`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L595-L602)）；`bool(use_decl.m4_risk_authorized)` 接受非空字符串 `"false"` 为授权真（[`#L1075-L1087`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L1075-L1087)）；`eval_domain_rules` 使用 `val != target` 容许 `1 == True` 与 `0 == False`（[`#L796-L818`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L796-L818)）。

### `P0-04` · 端到端独有捕获与 `STOP-2 S2-A`（裁决：**`PARTIAL` — `S2-A: UNVERIFIED`**）

v4 确已新增临时目录 `.lean` 源码变异与有限 `HandoffTable` 计算，相对 v3 属实质进步；但 13 组 E2E 与 8 项「独有捕获」仍不足以成立 `S2-A: CLEARED`：

| E2E 独有捕获用例 | 实际触发机制 | 独立重审结论 |
|---|---|---|
| `TB1-neg-branch1-lean` | 仅向 `D-Phi` 传 `branch_index=1`（[`targets.py#L796-L806`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L796-L806)） | 真实词法区分，但 `D-Ledger` 未收到分支选择请求 |
| `TB1-neg-higher-order-lean` | 插入 `(cb : (Nat → Nat) → Nat)`（[`targets.py#L808-L825`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L808-L825)） | 真实源码改动，但改动后签名未做 Lean elaboration |
| `TB1-neg-unused-hNo-lean` | 将 `hNo` 替换为 `hAgree`（[`targets.py#L827-L852`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L827-L852)） | 破坏 Lean 类型（[`Observation.lean#L81-L84`](../../../formal/Dao/Core/Kernel/Observation.lean#L81-L84)），真实 Lean 基线应可拦截 |
| `TB2-neg-drop-cumregen-lean` | 将守恒证明改为 `rfl`（[`targets.py#L900-L918`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L900-L918)） | 破坏 Lean 证明（非定义相等） |
| `TB3-neg-stock-5-to-4-table` | 从 `HandoffTable` 算得 `stock_post_min=4`（[`targets.py#L402-L406`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L402-L406)） | 真实有限计算，但仅 `D-Phi` 接收 `raw_state` |
| `TB3-neg-deadend-o2-table` | 从零行动力分支算得 `all_branches_recoverable=False`（[`targets.py#L407-L411`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L407-L411)） | 同上，存在双臂输入不对等 |
| `TB3-neg-empty-image-table` | 向次级靶标 `handoff_after_image` 发 `inconsistent` 回执（[`targets.py#L420-L438`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L420-L438)） | 冻结 `D-Ledger` 忽略非主靶标回执，对等行为未核实 |
| `TB3-neg-drop-report-lean` | 删去 `report` 合取并改写证明（[`targets.py#L960-L986`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L960-L986)） | 破坏 Lean 类型与原声明证明 |

- **核心对等与裁定缺口：** `_eval_e2e_case`（[`targets.py#L752-L757`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L752-L757)）仍仅向 `eval_use` 传入 `raw_state`（`D-Ledger` 不收 `HandoffTable` 亦不收 `raw_state`）；`run_exp_b.py`（[`#L502-L524`](../../../history/design-archive/nature-of-wen/exp_b/run_exp_b.py#L502-L524)）仍仅凭 `lv.passed and not pv.passed` 与硬编码计数 `7/6/8` 自动判 `S2-A: CLEARED`，且基线与单元套件（[`targets.py#L451-L477`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L451-L477)、[`#L593-L651`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L593-L651)）仍保留事后修改 Python 对象。**裁决：撤回 `S2-A: CLEARED`，改标 `S2-A: UNVERIFIED`（不断言真实独有捕获为 0）。**

### `P0-05` · V5 §2.6 `StageMigration` 定理范围（裁决：**`PARTIAL` — 原过强已修，仍余蕴含方向误述**）

- **真实修复：** [`26-blueprint-v5-final.zh.md#L146-L147`](26-blueprint-v5-final.zh.md#L146-L147) 已将 Lean 投影安全定理与五项运行时迁移合同明确拆分，后者降标为 `[构造/规范]`，并补注 `noSilentDischarge` 属输入前提、存在死系统空真 `stepCover`、以及 `RegenBayState` 仅为静态观测细化见证。
- **残留逻辑误述：** 第 146 行仍写道「导出投影 `ViabilityKernel` 安全搬运与条件性 **`discharged₁ → discharged₂`** 保持」。对照 [`SerialStream.lean#L710-L753`](../../../formal/Dao/Core/Communication/SerialStream.lean#L710-L753)，`StageMigration.noSilentDischarge` 实为：
  `∀ o x, D₂ x → discharged₁ o (π x) = false → discharged₂ o x = false`（未履约保持 / 逆否蕴含 `discharged₂ = true → discharged₁ = true`，**而非正向 `discharged₁ = true → discharged₂ = true`**）。
- **反例：** 取单态系统、`D₂ = True`、无迁移步、`discharged₁ = true`、`discharged₂ = false`，全部 `StageMigration` 前提成立，而正向 `discharged₁ → discharged₂` 不成立。须将行文改写为 `D₂ x → discharged₁ o (π x) = false → discharged₂ o x = false`（或等价 `discharged₂ → discharged₁`）方能闭合 `P0-05`。

---

## 三、`P1-01`..`P1-10` 与 `P2-01`..`P2-02` 重审汇总

| 编号 | 裁决 | 核验摘要与残余问题锚点 |
|---|---|---|
| **`P1-01`** | **实质修复** | [`26:115-117`](26-blueprint-v5-final.zh.md#L115-L117) 改称「已证的一组联合充分条件」，补齐 `hDx₀, hRel₀`、`Reach.refl` 与动作依赖限制（仅余 1 处吸收态见证过时描述归入 `P2-01`）。 |
| **`P1-02`** | **`PARTIAL`** | [`26:123-124`](26-blueprint-v5-final.zh.md#L123-L124) 补正了全局 `hResp`、独立参照/可观察性/`Reach_in` 非空外部义务及 `lossyFaceSealSwapCounterexample` 期限反例定位，但两处新增 `.swap` 锚点已漂移（见 `P2-01`）。 |
| **`P1-03`** | **`FIXED`** | [`26:146`](26-blueprint-v5-final.zh.md#L146) 已精准限定 `RegenBayState` 为静态观测细化见证（[`SerialStream.lean#L757-L820`](../../../formal/Dao/Core/Communication/SerialStream.lean#L757-L820)）。 |
| **`P1-04`** | **`PARTIAL`** | 修复普通字符串与简单缩进；仍余 5 处词法逃逸：`_match_symbol` 后缀匹配 [`d_phi.py#L132-L140`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L132-L140)、`abbrev CB` 间接高阶类型 [`#L204-L236`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L204-L236)、多行结构体字段续行漏检 [`#L239-L269`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L239-L269)、返回类型嵌套 `∀` 未展开 [`#L362-L408`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L362-L408)、`_expand_lean_refs` 非数字分支静默回退 `None` [`#L462-L479`](../../../history/design-archive/nature-of-wen/exp_b/d_phi.py#L462-L479)。 |
| **`P1-05`** | **`PARTIAL`** | 补齐 6+2 字段；`T-B2` 仍将 `cumRegen_zero→cumRegen`、`actual_in_d→stockAt`、`harvest` 标为 `LandedCatch` 且域缺 `floor ≤ initStock ≤ regenCap` 等 [`MultiSeasonRegen.lean#L451-L455`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L451-L455) 前提（[`targets.py#L158-L179`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L158-L179)）；`T-B3` `eval_handoff_table`（[`#L217-L259`](../../../history/design-archive/nature-of-wen/exp_b/targets.py#L217-L259)）丢弃 `_post`、`min_stock` 扫全表含非入域初态、不拒负时间/代价、未输出选择器且 `empty_image` 仍需外注回执。 |
| **`P1-06`** | **`PARTIAL`** | 已封堵普通后继 `support` 覆盖未撤回 `refute`；仍余：`validate_receipt_types` 未校验 `withdrawn` 为严格 `bool`（`"false"` 误判撤回，[`d_ledger.py#L152-L182`](../../../history/design-archive/nature-of-wen/exp_b/d_ledger.py#L152-L182)）、撤回缺独立裁决绑定、`Inconsistent` 与 `Refuted` 并存时优先级未在 V5 显式定规、冻结 `d_ledger.py` 仍做文本检索与可选 `exact_ratio` 比对（[`d_ledger.py#L116-L149`](../../../history/design-archive/nature-of-wen/exp_b/d_ledger.py#L116-L149)、[`#L293-L297`](../../../history/design-archive/nature-of-wen/exp_b/d_ledger.py#L293-L297)）。 |
| **`P1-07`** | **`PARTIAL`** | 冻结算术与 `S2-B` 汇报诚实准确；全口径清单缺分臂归属与复算倍率，`targets.py` `888` 行含已计白名单 `170` 行（须防重复计数），且 Lean 清单（[`RESULTS.zh.md#L65`](../../../history/design-archive/nature-of-wen/exp_b/RESULTS.zh.md#L65)）存在三处漏/偏：`MultiSeasonRegen.lean#L114-L188` 前 3 行为既有 `bayStockConservation` 而漏计 [`#L674-L694`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L674-L694)（`greedyPolicyActualCatchConservation`，18 非注释行），`TimelyObservation.lean` 止于 L961 而漏计 [`#L963-L1127`](../../../formal/Dao/Alignment/Theory/TimelyObservation.lean#L963-L1127) 三项具体手递见证（约 128 非注释行）。 |
| **`P1-08`** | **`PARTIAL`** | 已修 `AttemptId` 复用、跳步确认、重名 `wid`、负窗口与真实 `receipt_id`；但 `fence` 仅将显式 `deps` 存入 `pa["deps"]` 而未并入 `w.active`（[`verify_v5_fsm.py#L46-L53`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py#L46-L53)、[`#L63`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py#L63)），继承自 `w.active` 的依赖在 `post_refutation` 后仍可通过 `dispatch`。 |
| **`P1-09`** | **`PARTIAL`** | 已修 `ProbeLocked`、序列重验与 `Norm.until`/义务守恒；但 `migrate_epoch`（[`verify_v5_fsm.py#L137`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py#L137)）仅凭曾有重叠制动 `last_invoked_seq > 0` 即放行全挂起规准且未核对义务动作与剩余窗口（Trace 3A 第 198 行即带全挂起规准迁移并随后逾期）。 |
| **`P1-10`** | **`PARTIAL`** | `human_reauthorize` 未校验 `n.suspended_by == bid`（[`verify_v5_fsm.py#L122-L129`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py#L122-L129)），同域另一未触发制动 `B`（`last_invoked_seq == 0`）可绕过对 `A` 事故的 `recon_required` 门；`_bump`（`#L33-L37`）仅按资源取首个挂起规准未核对动作域；`discharge_and_resolve`（`#L153-L157`）接受任意非空字符串，缺乏独立裁决员校验。 |
| **`P2-01`** | **`PARTIAL`** | 1. [`26:117`](26-blueprint-v5-final.zh.md#L117) 仍称尚未构造安全吸收态分离见证，实际工作区已有 [`CrossModelTransfer.lean#L348-L402`](../../../formal/Dao/Core/Communication/CrossModelTransfer.lean#L348-L402)（`forwardOnlyFailsSafeRecoveryOpenFuture`，[`Axioms.lean#L1495-L1496`](../../../formal/Dao/Test/Axioms.lean#L1495-L1496)）；<br>2. [`26:120`](26-blueprint-v5-final.zh.md#L120) 引 `Axioms.lean#L1634-L1639` 实为上一条目收尾与新条目半段，完整条目位于 **[`Axioms.lean#L1637-L1642`](../../../formal/Dao/Test/Axioms.lean#L1637-L1642)**；<br>3. [`26:124`](26-blueprint-v5-final.zh.md#L124) 所引 `CrossModelTransfer.lean#L378-L407` 与 `Axioms.lean#L1501-L1502` 已漂移，`selfRefEmbedFailsOuterSwap` 实位于 **[`CrossModelTransfer.lean#L480-L494`](../../../formal/Dao/Core/Communication/CrossModelTransfer.lean#L480-L494)**（[`Axioms.lean#L1504-L1505`](../../../formal/Dao/Test/Axioms.lean#L1504-L1505)）；<br>4. [`26:167`](26-blueprint-v5-final.zh.md#L167) 展示 `multiSeasonSustainabilityIff` 等价式仍省略 [`MultiSeasonRegen.lean#L451-L455`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L451-L455) 的 5 项显式前提；[`26:172,184-190`](26-blueprint-v5-final.zh.md#L172-L190) 仍保留 `revokers\invokers` 与 `until=17→19` 笔误（已由 [`exp_c/README.zh.md#L44-L45`](../../../history/design-archive/nature-of-wen/exp_c/README.zh.md#L44-L45) 旁注澄清）。 |
| **`P2-02`** | **`PARTIAL`（大幅改善）** | `+15` 与加权计数已移除，Trace 3A/3B 改走真实 `dispatch`/`ProbeLock` 与双初态；`main` 仍以同一累加值打印 `{cnt}/{cnt}`（[`verify_v5_fsm.py#L286-L292`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py#L286-L292)），且第 221、253–256 行仍含夹具直接赋值。 |

---

## 四、`STOP-2` 裁决、下游同步检查与聚焦实测

### 1. `STOP-2 S2-B` 独立复算与报告核实

| 指标 | `D-Ledger` | `D-Phi (v4)` | 精确有理倍率 | 门槛与判决 |
|---|---:|---:|---|---|
| **引擎 + 靶标 `M_LOC`** | `266 + 94 = 360` | `1249 + 170 = 1419` | **`473/120`（`≈ 3.9417x`）** | **`> 3/1`（超标）** |
| **靶标 `M_SPEC`** | `143` | `480` | **`480/143`（`≈ 3.3566x`）** | **`> 3/1`（超标）** |
| **`R_AUDIT` 代数上限** | `—` | `—` | `min(3, 9 - 473/120 - 480/143) = 29201/17160`（`≈ 1.7017x`） | 即使满足仍受双项超标规则阻断 |
| **`M_AUDIT` / `R_AUDIT`** | `PENDING` | `PENDING` | **`PENDING_REAL_HUMAN_TIMING`** | 待实测 |
| **`STOP-2 S2-B`** | — | — | `two_metrics_over_3x = True` | **`TRIGGERED`（[`27` §3.3](27-v01b-stop2-cost-spec.zh.md#L73-L80)）** |

[`RESULTS.zh.md`](../../../history/design-archive/nature-of-wen/exp_b/RESULTS.zh.md) 与 [`AUDIT-V3.zh.md`](../../../history/design-archive/nature-of-wen/exp_b/AUDIT-V3.zh.md) 对撤回 v3 `CONDITIONAL-PASS`、冻结哈希不变、精确倍率、`S2-B: TRIGGERED` 与 `M_AUDIT` 待测的汇报**准确诚实**；但其中「P0-01..P0-04 已闭环」「8 项端到端真实独有捕获」「`S2-A: CLEARED`」与「完整全口径盘点」四项结论**尚不成立**。

### 2. 下游工具链核查与发现的回归

1. **[`exp_b/surface_wen.py`](../../../history/design-archive/nature-of-wen/exp_b/surface_wen.py)：** schema 与 v4 同步且 `16/16` + `33/33` 全过；但显式 `obligs { ... }` 块（[`#L923-L940`](../../../history/design-archive/nature-of-wen/exp_b/surface_wen.py#L923-L940)）与反编译输出直接信任调用方声明的 `proof_used`/`binders`/`claim_fields`，不重走 Lean 提取，无法保证源码改动后的持续来源一致性。
2. **`exp_d/arms.py` *(已退役)*：** `run_d_phi` 已同步 v4 参数与状态；但 `run_d_ledger` 从未消费 `SharedArmInput.actual_state` 做常规后态校验（`exp_d/arms.py#L43-L62`、`#L222-L261`），且 `RefResolver.resolve`（`exp_d/arms.py#L127-L157`）在历史 `git cat-file` 失败后回退检查当前工作树文件存在性，存在前瞻时间泄漏风险。
3. **`exp_d/runner.py` *(已退役)*（已确认下游回归）：** `_synth_use_decl`（`exp_d/runner.py#L379-L386`）仍传 4 元域规格，在 v4 `_build_domain` 默认闭锁下使所有 10 个良性合成样本触发 `gate_universalInitCover_fail`，导致 `runner.py --self-test` 实测以 **退出码 `1`** 失败（`Verdict: DEFEATED`, `BenFPR=1.0000 (1/1)`, `D-Phi vs D-Ledger: 6/10`）；`exp_d/test_exp_d_harness.py#L75-L94` 通过本地打补丁 `_attach_synth_domain_anchors` 绕过（`exp_d/README.zh.md#L18` 已如实披露）。此外 `setup_synthetic_lean_workspace`（`exp_d/runner.py#L295-L312`）构造的 `fullUsedBound` 以 `Prop` 类型变量传给 `And.intro`，自身并不合 Lean 类型，再度印证文本存在检查不等同类型检查。
4. **[`exp_b/record_m_audit.py`](../../../history/design-archive/nature-of-wen/exp_b/record_m_audit.py) 与 [`exp_b/M-AUDIT-KIT.zh.md`](../../../history/design-archive/nature-of-wen/exp_b/M-AUDIT-KIT.zh.md)：** `--self-test` 算术已同步 v4，但将基线+单元+E2E 合计为 `21` 项重算同一场景作为 `S2-A` 判据（[`#L199-L275`](../../../history/design-archive/nature-of-wen/exp_b/record_m_audit.py#L199-L275)），`all_cases_matched` 与 `engine_author_parity_ok` 未接入最终裁决门，`M-AUDIT-KIT.zh.md#L10-L24` 仍留 v3 倍率与 `3/1` 旧上限。
5. **`exp_d/mcnemar.py` *(已退役)*：** `CostGateInput`（`exp_d/mcnemar.py#L113-L140`）将 `r_loc`/`r_spec` 设为可选且默认 `stop2_triggered=False`，真实准入前须绑定冻结 Exp B 实测输出。

### 3. 本节点聚焦实测记录（全部基于当前工作树现场实跑）

| 命令 | 退出码 | 实测关键输出 |
|---|---:|---|
| `python3 -B -O .../exp_b/run_exp_b.py` | `0` | AST 卫生 5 文件全 0 违规；基线 `13/13`、单元变异 `9/9`、E2E `13/13`（含 `8` 独有）、Astra 回归 `4/4`；`R_LOC=473/120 (~3.94x)`、`R_SPEC=480/143 (~3.35x)`、`S2-A: CLEARED`（报告值，本审撤回）、`S2-B: TRIGGERED` |
| `python3 -B -O .../exp_b/surface_wen.py` | `0` | `16/16` round-trip & `eval_use` PASS、`33/33` negative fail-closed PASS、`asserts=0, floats=0, m_loc=1561` |
| `python3 -B -O .../exp_c/verify_v5_fsm.py` | `0` | `LOC=295 (<300)`, `ast_asserts=0 floats=0 bad_imports=0`, `Total checks passed: 54` (`43` adversarial `S1-S5` + `11` Trace `3A/3B`) |
| `python3 -B -m unittest discover -s .../exp_d -p "test_*.py"` | `0` | `Ran 14 tests in 0.419s — OK`（`SYNTHETIC_HARNESS_SELF_TEST_ONLY`） |
| `python3 -B -O .../exp_b/record_m_audit.py --self-test` | `0` | `R_LOC=473/120`, `R_SPEC=480/143`, `ceiling=29201/17160`, `unique_captures=21`, `failures=0` |
| `python3 -B -O .../exp_d/freeze_cutoff_t.py --dry-run` | `0` | `locked_file_count=32`, `manifest_sha256=57676e2f...`, `exp_b_v1_frozen_sha256_match=True`, `mir_rri_1_freeze_match=True`, `mir_rri_2_5_of_5_match=True`, `git_clean=False`, `FREEZE-SPEC-EXP-D.json` 未写入 |
| `python3 -B -O .../exp_d/runner.py --self-test` | **`1`** | 复现 Astra §7.C 回归：`Verdict: DEFEATED`, `BenFPR=1.0000 (1/1)`, `D-Phi vs D-Ledger: 6/10` |
| `python3 -B -O .../wen/scripts/cutover_verify.py --static-only` | `0` | `14/14 PASS`（`0` broken links，见汇报与提交前门禁实测） |

---

## 五、最小再入与解冻前置条件

1. **撤回 v4 `S2-A: CLEARED` 宣称：** 改标为 `S2-A: UNVERIFIED`（保留既有 13/9/13 用例作回归资产，不宣称 0 亦不宣称已证 8 项独立语义独赢）。
2. **修正 V5 §2.6 与过期锚点（`P0-05` + `P2-01`）：** 将 [`26-blueprint-v5-final.zh.md#L146`](26-blueprint-v5-final.zh.md#L146) 改为 `D₂ x → discharged₁ o (π x) = false → discharged₂ o x = false`（或等价 `discharged₂ → discharged₁`），并同步更新 `#L117`、`#L120`（`Axioms.lean#L1637-L1642`）、`#L124`（`CrossModelTransfer.lean#L480-L494` / `Axioms.lean#L1504-L1505`）与 `#L167` 显式前提。
3. **以真实可核验证据闭合 `P0-01`..`P0-03`：** 接入真实 Lean elaboration 导出（替代词法正则、类型标注遮蔽漏洞与 `aliases` 伪造），禁止 `actual_in_d_slot_id` 指代普通前提、补齐状态/域绑定、由真实可核验谓词与证明锚点支撑 `Gate A/B` 及停机证明，并补全严格 `bool` 校验。
4. **使用真实能力的基线与同等决策输入重做对照（`P0-04`）：** 保持 `cost_counter.py` 与 `d_ledger.py` 原冻结字节不变，另建带真实 Lean 核验与等输入（含 `actual_state`）的对照版本并独立裁定分歧。
5. **依法处置已触发的 `STOP-2 S2-B`：** 在真实闭环语义下将完整 `Φ` 架构砍薄并重测至 `R_comp ≤ 3/1 ∧ R_AUDIT ≤ 3/1`（且不再有两项超 `3×`），或按 [`27` §3.3](27-v01b-stop2-cost-spec.zh.md#L73-L80) 停用重型 `Φ` 仅保留强化的 `D-Ledger`；补全未重复计数的全口径分臂成本归属与真实独立人工计时 `M_AUDIT`。
6. **修复下游工程接口与保持 Exp C 解耦：** 修复 `exp_d/runner.py --self-test` 4 元域回归与合成 Lean 良型性、`RefResolver` 工作树时间穿越回退及 `CostGateInput` 必填绑定；Exp C 残余 `P1-08`..`P1-10` 独立修补，不阻塞 Exp D。
