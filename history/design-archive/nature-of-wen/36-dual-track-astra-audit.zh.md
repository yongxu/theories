# 双轨收敛与加固独立红队终审报告（`ASTRA_SKIPPED_QUOTA_PAUSE` · `fresh-ro-auditor` + 实盘复核）

> **日期：** 2026-12-17  
> **审计引擎与诚实出处声明（`ASTRA_SKIPPED_QUOTA_PAUSE` / `CLAUDE_CLI_BLOCKED_BILLING`）：**  
> 1. **`ASTRA_SKIPPED_QUOTA_PAUSE`：** 严格遵守 `<RULE[user_global]>` 与 [`AGENTS.md`](../../../AGENTS.md#collaboration) 现行「Codex / Astra 额度暂停」铁律，本轮**未调用** `cx -m astra` 或 `codex exec`。  
> 2. **`CLAUDE_CLI_BLOCKED_BILLING`：** 依协调者决策尝试调用 `claude -p --model opus --effort high --permission-mode plan --no-session-persistence` 执行跨模型只读审阅，CLI 返回退出码 `1`（`Claude Code can't use your Claude subscription, usually because a payment is past due`）；依 [`AGENTS.md`](../../../AGENTS.md#collaboration)「模型报错时不擅自换模型」规则，未擅自切换外部模型。  
> 3. **实际独立审阅引擎：** 由协调者核准派生全新只读上下文节点 `fresh-ro-auditor`（默认型号 `gemini-4-hydrogen-high`，无 `fork`、零文件改动、零命令/测试执行）开展只读红队审计，再由 `dual-astra-audit` 对全部结论、反例、SHA-256 指纹与 **8 项聚焦检查**在当前工作区逐盘实测复核。**本报告绝不将 `fresh-ro-auditor` 或 `dual-astra-audit` 的任何裁决冒名为 Codex Astra 或 Claude Code 输出。**  
> **总体裁决：**  
> - **`exp_c`（`verify_v5_fsm.py` + `26#L172,#L186-L187`）：`PASS`**（独立非实证状态机回归全闭合）  
> - **Option B 主干（`PhiExport.lean` + `common.py` + 硬化 `d_ledger.py`）：`CONDITIONAL-PASS`**（确立为收敛主干；待收口未入表额外回执绑定校验与 `PhiExport` 结论归约小洞）  
> - **瘦身 `ΔΦ` 可选插件（`d_phi.py` + `exp_b2`）：`HOLD`**（`S2-A: CLEARED` 成立、`S2-B: NOT_TRIGGERED_YET (PENDING_R_AUDIT)`，但存在未入 `obligs_specs` 槽位 `binder_index=999` 绕过、`DomainAnchor` 语义错配及真实人工工时 `M_AUDIT` 未采）  
> - **`exp_d` 工具链与前瞻解冻：`CONDITIONAL-PASS`（合成工具链）/ `HOLD`（真实采样解冻）**（`arms.py`/`mcnemar.py`/`runner.py` 闭合；`freeze_cutoff_t.py` 仍锁旧 `exp_b/*.py` 且 `schema.py` 裸路径可绕过 `HEAD` 历史锚点排除）

---

## 一、原始独立只读审计结论（`fresh-ro-auditor`）与逐盘实测复核

全新只读上下文节点 `fresh-ro-auditor`（Board `#194`）给出 4 项分组件裁决与 5 组新发现边界漏洞，本节点在当前磁盘逐一编写只读最小复现脚本与检查，全部核验结果如下：

1. **未入表额外槽位 / 额外回执的 `binder_index=999` 绕过（`CONFIRMED`）：**  
   - `fresh-ro-auditor` 指出 [`d_phi.py#L355-L373`](../../../history/design-archive/nature-of-wen/exp_b2/d_phi.py#L355-L373) 与 [`d_ledger.py#L274-L301`](../../../history/design-archive/nature-of-wen/exp_b2/d_ledger.py#L274-L301) 在 `decl_name` 既不在 `obligs_specs` / `spec.lean_targets`、又不在 `export_bundles` 时，会跳过 Lean 绑定器越界与摘要检查（且 `d_phi.py#L363` 当仅有 `export_bundles` 时自比 `bid.source_digest`）。  
   - **本节点实测复现：** 对受控靶标 `T-B1..T-B3` 的 `expected_binding_ids` 均已由 [`d_ledger.py#L174-L192`](../../../history/design-archive/nature-of-wen/exp_b2/d_ledger.py#L174-L192) 强锁；但若在 `UseDecl.open_slots` 与 `receipts` 中额外附加一个指向未入 `lean_targets`/`export_bundles` 声明 `M.unbundled` 且 `binder_index=999, binder_count=1000` 的槽位 `s1`，实跑输出 **`UNBUNDLED_EXTRA_SLOT_999: D-Ledger= True PASS | D-Phi= True Valid`**。
2. **`PhiExport.lean#L402` 结论体仅做 `Meta.zetaReduce` 未做 `reduceExprDeep`（`CONFIRMED`，并修正 `letPair` 判定）：**  
   - **本节点 Lean 4.30.0-rc2 `--file` 实测：** `theorem haveConcl (P : Prop) (h : P) : (fun (_u : P) => True) h := True.intro` 导出 `conclusionPretty: "(fun _u => True) h"`、`conclusionUsedFVars: ["_uniq.5", "_uniq.6"]`（保留未消 beta-redex 中的死依赖 `h`）。  
   - 同时实测 `let p := And.intro x y; p.1` **已被** `reduceExprDeep` 正确消去 `y`（`valueUsedFVars` 仅含 `x`）；未覆盖的是 `And.casesOn` / `match` 模式解构（如 `let ⟨a, _⟩ := ⟨x, y⟩; a`）、非 reducible `def` 类型别名（`def CB2 := (Nat → Nat) → Nat` 实测 `isHigherOrderArrow=False`）以及独立顶层 `private def helperRec` 辅助递归函数（`wrapHelper` 实测 `isRecursive=False`）。
3. **`DomainAnchor` 对无 `obligs_specs` 语义的「自洽调包」尚未根治（`CONFIRMED`）：**  
   - [`verify_theorem_anchor`](../../../history/design-archive/nature-of-wen/exp_b2/d_phi.py#L145-L165) 强制要求 `expected_type_digest` 匹配 `compute_type_digest(d_obj)`，能拦截「拿着 A 定理摘要去验 B 定理」的调包（如 `TB1-neg-unrelated-anchor-swap`）；但它无法识别「构造规范时自身就把不相干定理的真实摘要填进去」的语义失配：[`targets.py#L360-L363`](../../../history/design-archive/nature-of-wen/exp_b2/targets.py#L360-L363)（`T-B2` `invariant_w_anchor` 绑 `Eq` 定理）、[`targets.py#L503-L506`](../../../history/design-archive/nature-of-wen/exp_b2/targets.py#L503-L506)（`T-B3` `invariant_w_anchor` 绑 `Iff` 定理）及 `exp_d/runner.py#L454-L470` *(已退役)*（`synthCoverOk : A → A`）均仍自洽通过。
4. **`exp_d/freeze_cutoff_t.py` 冻结目标过时（`CONFIRMED`）：**  
   - `exp_d` 已迁移至 `exp_b2/`，但 `exp_d/freeze_cutoff_t.py#L32-L86, #L198-L250` 仍写死 `EXP_B_DIR = NATURE_DIR / "exp_b"` 及 `exp_b/targets.py`，`--dry-run` 清单尚未锁住 `exp_b2/*.py` 与 [`PhiExport.lean`](../../../formal/Dao/Tools/PhiExport.lean)。
5. **`exp_d/schema.py` 裸路径 `HEAD` 排除绕过（`CONFIRMED`）：**  
   - `exp_d/schema.py#L435-L444` 对无前缀裸路径（如 `"formal/Dao/Core/Observation.lean"`）调用 `parse_commit_file_anchor(cref, default_commit=unit.intake_commit)`，令 `sha_part == unit.intake_commit`；而 `#L443` 仅对 `sha_part in ("", "HEAD", commit_T.strip())` 触发 `historical_overlap_head_anchor`，导致 `intake_commit` 下的裸引用绕过 `("HEAD", fp)` 拦截；此外 `#L280-L286` 亦漏列 `T-B1` 新增依赖 `formal/Dao/Core/SerialStream.lean`。

---

## 二、冻结基线与全部受审工件 SHA-256 实测核验（`PASS`）

冻结基线逐字节未改，本节点现场 `sha256` 实测与 [`exp_b2/RESULTS.zh.md`](../../../history/design-archive/nature-of-wen/exp_b2/RESULTS.zh.md#L76-L88) 及 [`34-option-a-plus-astra-audit.zh.md`](34-option-a-plus-astra-audit.zh.md#L37-L40) 完全一致：

| 文件 | 实测 SHA-256 | 状态 |
|---|---|---|
| [`exp_b/cost_counter.py`](../../../history/design-archive/nature-of-wen/exp_b/cost_counter.py) | `5d82a05e53edd7fa861d9f921f45847ee6a71f9f9d8d0a762ba1f68a84b53bfd` | **冻结逐字节未改** |
| [`exp_b/d_ledger.py`](../../../history/design-archive/nature-of-wen/exp_b/d_ledger.py) | `fb15320020d8a7183c7c9312e04aa53d97088a7367f3581becc87c116ad0def3` | **冻结逐字节未改** |
| [`formal/Dao/Test/PhiExport.lean`](../../../formal/Dao/Tools/PhiExport.lean) | `36e39ff9e818d1e51a8a44d22f31daaa86a6b030c34edbc44bdf3ab7c625509d` | 已硬化并编译 |
| [`exp_b2/common.py`](../../../history/design-archive/nature-of-wen/exp_b2/common.py) | `702c15cea825589a65c7db4207ab4e166a5e9e31363f92c955242dbccd83fec1` | 与报告一致 |
| [`exp_b2/d_ledger.py`](../../../history/design-archive/nature-of-wen/exp_b2/d_ledger.py) | `48724b1c9626e3e6820c01796ed01b289d8765f0bea382aedbce5a4469eaaf72` | 与报告一致 |
| [`exp_b2/d_phi.py`](../../../history/design-archive/nature-of-wen/exp_b2/d_phi.py) | `7b7844b6b18803547fe79ebae7b2cebb16a968f418ffb98e6b879fe4423376ff` | 与报告一致 |
| [`exp_b2/targets.py`](../../../history/design-archive/nature-of-wen/exp_b2/targets.py) | `dbecd0cd9cc53aa0379219570718b6897a1d92fd29e6d2437778806245820401` | 与报告一致 |
| [`exp_b2/cost_counter.py`](../../../history/design-archive/nature-of-wen/exp_b2/cost_counter.py) | `834d509e31118b32d35831d20ea105a6d135a835bc7bc29944f90425e2a98e59` | 与报告一致 |
| [`exp_b2/run_exp_b2.py`](../../../history/design-archive/nature-of-wen/exp_b2/run_exp_b2.py) | `c6b2d87dd594d6227535a79c4215e68e740656005c9a9ea29d607e1177711574` | 与报告一致 |
| [`exp_b2/test_common_and_ledger.py`](../../../history/design-archive/nature-of-wen/exp_b2/test_common_and_ledger.py) | `6b9d9231eea5e555abe8bcebdf845972a0b54c3d5b35f1f03178a2a2cb36f33e` | 与报告一致 |
| [`exp_b2/test_exp_b2.py`](../../../history/design-archive/nature-of-wen/exp_b2/test_exp_b2.py) | `dea5d72e90516604af7a74e57d2ef677fc68145c4a8bbd18e328b12b0a9001bb` | 与报告一致 |
| [`exp_c/verify_v5_fsm.py`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py) | `a8537f0701cb11a6d0a682e106e7602ab1f93b77ae2c1db7212f48d48d928f08` | `296 LOC (<300)` |
| `exp_d/schema.py` *(已退役)* | `6ed12d35ed0f989ddadba892d64e62b4ff533328ea2fb5695d1d49dddaeefce3` | 已迁 `exp_b2` |
| `exp_d/arms.py` *(已退役)* | `b9e9cb8feda105b5c41a651d021bc6f33cc0efd4982d8ff33663ffa6525640f7` | 已硬化并迁 `exp_b2` |
| `exp_d/mcnemar.py` *(已退役)* | `88a20885c6294a04295a568c0d012ff6aa0cb4d46d836e3965a61e2496167385` | 已硬化 `CostGateInput` |
| `exp_d/runner.py` *(已退役)* | `193580be3cfa873327263a692350b8a30304bb9a1760c13dea904b2c1be3046d` | 已迁 `exp_b2` |
| `exp_d/test_exp_d_harness.py` *(已退役)* | `c29d63d40ede900579eb1740a682216dd1603975bb85fe0d6c69e16263d30299` | `17/17 PASS` |
| `exp_d/freeze_cutoff_t.py` *(已退役)* | `f631a7f79eb9d091af068960b6f840e620997c13ff2f9a7cf557da0f51b74f45` | 尚锁旧 `exp_b` |

---

## 三、`34` 项 `P0-01`..`P2-02` 及 `exp_d` 全量复核总表

沿用 [`34-option-a-plus-astra-audit.zh.md`](34-option-a-plus-astra-audit.zh.md) 编号体系：原 `5 FIXED / 8 PARTIAL / 4 OPEN` 收敛为 **`11 FIXED / 6 PARTIAL / 0 OPEN`**（`P0-04`、`P1-05`、`P1-08`、`P1-09`、`P1-10`、`P2-02` 全部闭合为 `FIXED`；`P0-01..P0-03`、`P1-04`、`P1-06`、`P1-07` 核心反例均已修复，降级为可枚举的边界残余 `PARTIAL`）。

| 编号 | 状态 | 独立实测核验结论与精确锚点 |
|---|---|---|
| **`P0-01`** | **`PARTIAL`** | **核心闭合：** [`PhiExport.lean#L308-L323, #L446-L473`](../../../formal/Dao/Tools/PhiExport.lean#L308-L323) `splitTreeWithProof` 精确拆解 `And.intro` 分支证明 FVar（`proofIndices`、`proofBranchesResolved`），[`reduceExprDeep`](../../../formal/Dao/Tools/PhiExport.lean#L267-L294) 消减 beta/zeta/`.proj`/`And.left`（实测 `let p := ⟨x,y⟩; p.1` 正确丢弃 `y`），[`d_phi.py#L221-L237`](../../../history/design-archive/nature-of-wen/exp_b2/d_phi.py#L221-L237) 强制分支索引。**残余边界：** ① [`PhiExport.lean#L402`](../../../formal/Dao/Tools/PhiExport.lean#L402) 对结论体只跑 `Meta.zetaReduce` 未跑 `reduceExprDeep`（实测 `(fun _u => True) h` 仍留 `h`）；② `reduceExprDeep` 不消减 `And.casesOn`/`match` 解构；③ 非 `And.intro` 引理构造致 `proofBranchesResolved=false`。 |
| **`P0-02`** | **`PARTIAL`** | **核心闭合：** [`common.py#L137-L260`](../../../history/design-archive/nature-of-wen/exp_b2/common.py#L137-L260) 实现 7 元 `SemanticKey` 与去易变 `fvar_id` 判等的 `BindingId`，[`compute_type_digest`](../../../history/design-archive/nature-of-wen/exp_b2/common.py#L85-L117) 纳入 `conclusionPretty` 与 `structureFieldTypes`；[`targets.py`](../../../history/design-archive/nature-of-wen/exp_b2/targets.py#L148-L153) 修正全部真实错绑且本节点现场调用 `PhiExport --module` 验明：`tb1_mig=15` (`mig : StageMigration`)、`tb1_actual_in_d=15` (`hDx₀ : D x₀`)、`tb2_actual_in_d=1` (`hInitCap : instLENat.le p.initStock p.regenCap`)、`tb3_actual_in_d=13` (`hCover : ∀ s, ...`)；[`d_ledger.py#L168-L192`](../../../history/design-archive/nature-of-wen/exp_b2/d_ledger.py#L168-L192) 强拒越界 `binder_index=999`。**残余边界：** 对**未**列入 `spec.lean_targets`/`obligs_specs` 且缺席 `export_bundles` 的额外 `open_slots`/回执，[`d_ledger.py#L274-L301`](../../../history/design-archive/nature-of-wen/exp_b2/d_ledger.py#L274-L301) 与 [`d_phi.py#L355-L373`](../../../history/design-archive/nature-of-wen/exp_b2/d_phi.py#L355-L373) 跳过 Lean 绑定校对（本节点 PoC 实测 `UNBUNDLED_EXTRA_SLOT_999` 双臂均过）；另 `d_phi.py#L345-L351` 漏查 `sk.epoch`。 |
| **`P0-03`** | **`PARTIAL`** | **核心闭合：** [`verify_theorem_anchor`](../../../history/design-archive/nature-of-wen/exp_b2/d_phi.py#L145-L165) 强制 64 位 `expected_type_digest`、拒绝非定理/有公理/递归；[`d_phi.py#L323-L325`](../../../history/design-archive/nature-of-wen/exp_b2/d_phi.py#L323-L325) 拒绝空 `obligs_specs`；[`strict_member`](../../../history/design-archive/nature-of-wen/exp_b2/common.py#L47-L59) 闭合 `1 in (True,)`。**残余边界：** `verify_theorem_anchor` 仅校验 `decl_name` 与调用方自带 `expected_type_digest` 自洽（且设 `source_digest=""`），`T-B2` [`targets.py#L360-L363`](../../../history/design-archive/nature-of-wen/exp_b2/targets.py#L360-L363)、`T-B3` [`#L503-L506`](../../../history/design-archive/nature-of-wen/exp_b2/targets.py#L503-L506) 与 `exp_d/runner.py#L454-L470`（`synthCoverOk : A → A`）仍可自洽绑定 `Eq`/`Iff`/`A→A` 作域锚点；`init_pred_name` 仅检非空。 |
| **`P0-04`** | **`FIXED`** | [`targets.py#L627-L636`](../../../history/design-archive/nature-of-wen/exp_b2/targets.py#L627-L636) 向双臂传入完全同源的 `receipts`、`handoff_table`、`actual_state`、`eval_data_isolated` 与 `export_bundles`；硬化 `D-Ledger` 真实消费 `actual_state`（[`d_ledger.py#L258-L269, #L385-L396`](../../../history/design-archive/nature-of-wen/exp_b2/d_ledger.py#L258-L269)）并对称拦截 `11` 项负例；`D-Phi` 另捕获 `4` 项 `D-TB2` 域规则、`10` 项 `--file` 证明锥及 `5` 项 `UseDecl` 契约，[`run_exp_b2.py#L202`](../../../history/design-archive/nature-of-wen/exp_b2/run_exp_b2.py#L202) 已诚实分列来源。 |
| **`P0-05`** | **`FIXED`** | [`26-blueprint-v5-final.zh.md#L146`](26-blueprint-v5-final.zh.md#L146) 与 `SerialStream.lean#L710-L753` 保持完全一致。 |
| **`P1-01`..`P1-03`** | **`FIXED`** | [`26-blueprint-v5-final.zh.md#L115-L124, #L146`](26-blueprint-v5-final.zh.md#L115-L124) 完好未改。 |
| **`P1-04`** | **`PARTIAL`** | **核心闭合：** `exprHasForallEMeta`（[`PhiExport.lean#L134-L169`](../../../formal/Dao/Tools/PhiExport.lean#L134-L169)）展开 `.reducible`/`abbrev`；`isRecursiveWalk`（[`#L184-L217`](../../../formal/Dao/Tools/PhiExport.lean#L184-L217)）捕获 `let rec go` 并消除 `.below` 误报；`computeStructureFieldTypes` 导出字段类型；`inspectionErrors` fail-closed 并以退出码 `1` 返回。**残余边界：** 实测确认非 reducible `def` 类型别名（`CB2`）与独立顶层 `private def helperRec`（`wrapHelper`）仍逃逸；`d_phi.py#L243-L245` 未检查结构体字段级高阶箭头。 |
| **`P1-05`** | **`FIXED`** | [`targets.py#L343-L355`](../../../history/design-archive/nature-of-wen/exp_b2/targets.py#L343-L355) 补齐 `multiSeasonSustainabilityIff` 全 5 项前提；[`#L480`](../../../history/design-archive/nature-of-wen/exp_b2/targets.py#L480) 设 `requires_handoff=True` 并由 [`d_ledger.py#L239-L255, #L397-L416`](../../../history/design-archive/nature-of-wen/exp_b2/d_ledger.py#L239-L255) 强制互校 `evidence_digest`。 |
| **`P1-06`** | **`PARTIAL`** | **核心闭合：** [`evaluate_d_phi`](../../../history/design-archive/nature-of-wen/exp_b2/d_phi.py#L315-L320, #L495-L504) 首位调用 `evaluate_d_ledger` 并无条件继承 `Inconsistent` / `Refuted` / `BLOCK`，`slot_ref=""` 驳斥双臂同步拦截（`D-Phi ⊇ D-Ledger` 成立）。**轻微残余：** `withdrawn=True` 仍缺独立裁决签名字段。 |
| **`P1-07`** | **`PARTIAL`** | **核心闭合：** [`cost_counter.py#L400-L438`](../../../history/design-archive/nature-of-wen/exp_b2/cost_counter.py#L400-L438) 同口径合并引擎与靶标，给出 View A / View B 双视角精确分数与 `R_AUDIT` 上界，[`RESULTS.zh.md#L27`](../../../history/design-archive/nature-of-wen/exp_b2/RESULTS.zh.md#L27) 已修正 `P1-09` 错归勘误，Python 全零正则/零浮点/零裸 `assert`。**残余边界：** ① `M_SPEC` 含 AST `decision_points` 与 Lean 词法正则 `rule_units`；② `targets.py` 全文 `949` 有效行 vs 靶标构建器 `410` 行（且 `_tb*_bindings` 计入 `3` 处 `Phi`-only `cache.decl`）；③ `ceil < 0` 未显式截断；④ `M_AUDIT` 仍为 `PENDING_REAL_HUMAN_TIMING`。 |
| **`P1-08`** | **`FIXED`** | [`exp_c/verify_v5_fsm.py#L46, #L54, #L64, #L229-L230`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py#L46-L64)：`fence` 并入 `w.active` 至 `pa["deps"]` 并由 `dispatch` 拦阻继承依赖驳斥。 |
| **`P1-09`** | **`FIXED`** | [`exp_c/verify_v5_fsm.py#L139, #L186, #L248-L250`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py#L139) 与 [`26#L172, #L186`](26-blueprint-v5-final.zh.md#L172) 同步对齐 `ExecNorm_remed`（`Remediate`）与严格 `migrate_epoch` 校验。 |
| **`P1-10`** | **`FIXED`** | [`exp_c/verify_v5_fsm.py#L35, #L127, #L157, #L267, #L269`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py#L127) 校验 `n.suspended_by == bid`、`_bump` 动作交集及 `adj != c["actor"]`。 |
| **`P2-01`** | **`FIXED`** | [`26-blueprint-v5-final.zh.md#L187`](26-blueprint-v5-final.zh.md#L187) 已修正为 `seq=11..14`（`clock=10..14`），无缝衔接 `#L188` `seq=15, clock=15`。 |
| **`P2-02`** | **`FIXED`** | [`exp_c/verify_v5_fsm.py#L161-L171, #L286-L293`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py#L286-L293) 使用构造函数与显式预期对（`296 LOC < 300`，`59/59 PASS`）。 |
| **`exp_d` 工具链** *(已退役)* | **`PARTIAL`** | **`arms.py`/`mcnemar.py`/`runner.py` 均为 `FIXED`：** `RefResolver` 钉死 `intake_commit` 并拒跨版本/`..`/`\`/`#L0`/`#L9999999`；`CostGateInput` 强制 `type is Fraction`、`>=0` 与 `r_comp == (r_loc+r_spec+r_audit)/3`；`runner.py` 已迁 `exp_b2` 并标 `DE-31`。**残余在 `schema.py`/`freeze_cutoff_t.py`/`test_exp_d_harness.py`：** ① `exp_d/freeze_cutoff_t.py#L32-L86` 仍锁旧 `exp_b/*.py`；② `exp_d/schema.py#L435-L444` 裸路径绕过 `HEAD` 排除且 `#L280-L286` 漏列 `SerialStream.lean`；③ `exp_d/test_exp_d_harness.py#L1282` 无 `lean`/`lakew` 时仍静默跳过。 |

---

## 四、View A / View B 下 `STOP-2`（`S2-A` 与 `S2-B`）核验结果

本节点通过 `run_exp_b2.py` 现场重跑完整复算全部有理分数，数值与 [`exp_b2/RESULTS.zh.md`](../../../history/design-archive/nature-of-wen/exp_b2/RESULTS.zh.md#L56-L64) 及 [`35-option-b-convergence.zh.md`](35-option-b-convergence.zh.md#L71-L78) 逐项吻合：

| 指标 / 视图 | `D-Ledger` (`LOC` / `SPEC`) | `D-Phi` (`LOC` / `SPEC`) | `R_LOC` | `R_SPEC` | 判决 / 备注 |
|---|---:|---:|---|---|---|
| **View A（[`27` §3](27-v01b-stop2-cost-spec.zh.md#L43-L81) 共享基座：`common` + `PhiExport` 入双臂）** | `1785` / `1304` | `2448` / `2576` | **`48/35 (~1.37x)`** | **`322/163 (~1.97x)`** | `two_metrics>3x=False`，`R_AUDIT` 上界 `3/1 (~3.00x)`（因 `9 - 48/35 - 322/163 = 32251/5705 ~ 5.65x > 3/1`，按 `27` §3.3 `R_AUDIT > 3` 先触发） |
| **View B（严格最坏：`100% PhiExport` 单计 `D-Phi`）** | `1161` / `1011` | `2448` / `2576` | **`272/129 (~2.10x)`** | **`2576/1011 (~2.54x)`** | `two_metrics>3x=False`，`R_AUDIT` 上界 `3/1 (~3.00x)`（`9 - 272/129 - 2576/1011 = 188825/43473 ~ 4.34x > 3/1`） |
| **仅引擎最坏** `(d_ledger+d_phi+PhiExport)/d_ledger` | `371` / `163` | `1445` / `700` | `1445/371 (~3.89x)` | `700/163 (~4.29x)` | 不含 `common.py` 与靶标时的纯引擎封装参考 |
| **纯 `ΔΦ` 边际** `d_phi / d_ledger` | `371` / `163` | `450` / `244` | `450/371 (~1.21x)` | `244/163 (~1.49x)` | `d_phi.py` 已由 `745` 瘦身至 `450 M_LOC` |
| **`STOP-2 S2-A`** | — | — | — | `36/36` 用例匹配 | **`CLEARED`**（对称入参下：`11` 项双臂共拦 + `4` 项共享 `D-TB2` 域捕获 + `10` 项 `--file` 证明锥捕获 + `5` 项契约捕获） |
| **`STOP-2 S2-B`** | `PENDING` | `PENDING` | — | **`PENDING_REAL_HUMAN_TIMING`** | **`NOT_TRIGGERED_YET (PENDING_R_AUDIT)`** |

---

## 五、8 项聚焦检查现场实跑全记录

以下 8 项聚焦检查全部在当前工作区现场重跑并均以退出码 **`0`** 通过（全量 `./lakew test`、`run_wen4_all.mjs` 及 `cutover_verify.py --with-lean/--with-cargo` 依 [`AGENTS.md`](../../../AGENTS.md#verification) 留待阶段末统一收口）：

| # | 命令 | 退出码 | 实测关键输出 |
|---:|---|---:|---|
| 1 | `cd /Users/ren/theories/formal && ./lakew build Dao.Test.PhiExport` | `0` | `Build completed successfully (2 jobs).` |
| 2 | `python3 -B -O /Users/ren/theories/formal/scripts/check_architecture.py` | `0` | 无违规，正常退出 |
| 3 | `python3 -B -O /Users/ren/theories/docs/design/nature-of-wen/exp_c/verify_v5_fsm.py` | `0` | `Exp C V5 FSM Self-Check PASS \| LOC=296 (<300) \| ast_asserts=0 floats=0 bad_imports=0 \| S1:6/6 S2:11/11 S3:8/8 S4:11/11 S5:12/12 S6:11/11 \| Total: 59/59` |
| 4 | `python3 -B -O /Users/ren/theories/docs/design/nature-of-wen/exp_b2/run_exp_b2.py` | `0` | AST 卫生 `6/6` 全 `0`；冻结 `exp_b` SHA-256 `match=True`；`36/36` 匹配；View A `48/35`, `322/163`；View B `272/129`, `2576/1011`；`S2-A: CLEARED`、`S2-B: NOT_TRIGGERED_YET (PENDING_R_AUDIT)` |
| 5 | `python3 -B -m unittest discover -s /Users/ren/theories/docs/design/nature-of-wen/exp_b2 -p "test_*.py" -v` | `0` | `Ran 14 tests in 162.481s - OK` |
| 6 | `python3 -B -O /Users/ren/theories/docs/design/nature-of-wen/exp_d/runner.py --self-test` | `0` | `SYNTHETIC_HARNESS_SELF_TEST_ONLY: NOT_EMPIRICAL_EXP_D_DATA (DE-31)`，`Verdict: PASS \| N=20 \| blind_m_obs=6`，`D-Phi vs D-Ledger: 6/0 (m=6, p=1/32 ~ 0.031250)` |
| 7 | `python3 -B -m unittest discover -s /Users/ren/theories/docs/design/nature-of-wen/exp_d -p "test_*.py" -v` | `0` | `Ran 17 tests in 38.503s - OK` |
| 8 | `python3 -B -O /Users/ren/theories/wen/scripts/cutover_verify.py --static-only` | `0` | `overall_ok: true`, `gates_passed: 14 / 14`, `broken_count: 0`, `anchor-registry: PASS (unresolved=0, allowlisted=14, axioms_unregistered=192)` |

---

## 六、Option B vs 瘦身版 Option A+（`ΔΦ`）最终收敛建议

1. **确立 Option B（[`PhiExport.lean`](../../../formal/Dao/Tools/PhiExport.lean) + [`common.py`](../../../history/design-archive/nature-of-wen/exp_b2/common.py) + 硬化 [`d_ledger.py`](../../../history/design-archive/nature-of-wen/exp_b2/d_ledger.py)）为正式工程主干（`CONDITIONAL-PASS`）：**  
   - 相较上一轮 `34` 审计中的 `5 FIXED / 8 PARTIAL / 4 OPEN`，Option B 主干已在共享底座完成 `SemanticKey`、真实绑定器索引防越界、`conclusionPretty`/`structureFieldTypes` 全摘要、`HandoffTable` 强制互校与 `actual_state` 消费；当前仅余 **1 项非主靶标收口**（对未入 `spec.lean_targets` 的额外回执也在 `d_ledger.py#L274-L301` 拒绝未知声明）与 `PhiExport.lean#L402` 改用 `reduceExprDeep body`。
2. **维持瘦身 `ΔΦ`（[`d_phi.py`](../../../history/design-archive/nature-of-wen/exp_b2/d_phi.py)，`450 M_LOC`）为「待审可选插件」（`HOLD`，不直接晋升 `M0`）：**  
   - 本轮砍薄 `40%` 且在 `evaluate_d_phi` 首位强继 `evaluate_d_ledger` 后，已解除上一轮 `P0-04` 与 `P1-06` 阻塞；在晋升或启动 `Exp D` 真实采样前，须完成三项收口：  
     1. 闭合 [`d_phi.py#L355-L373`](../../../history/design-archive/nature-of-wen/exp_b2/d_phi.py#L355-L373) 未入表额外 `open_slots` 跳过核验漏洞与 `sk.epoch` 检查；  
     2. 为 `DomainAnchor` 增加领域谓词/不变量结论校验（不再仅凭 `expected_type_digest` 自洽放行 `Eq`/`Iff`/`A→A`），并在 [`PhiExport.lean#L402`](../../../formal/Dao/Tools/PhiExport.lean#L402) 对结论体启用 `reduceExprDeep`；  
     3. 实测独立人工工时 [`M_AUDIT`](../../../history/design-archive/nature-of-wen/exp_b/M-AUDIT-KIT.zh.md) 以终判 `STOP-2 S2-B`（若在 View A 或 View B 下 `R_AUDIT > 3` 或 `R_comp > 3`，立即按 [`35-option-b-convergence.zh.md`](35-option-b-convergence.zh.md#L88) 整层卸载 `ΔΦ` 并全面退回纯 Option B `D-Ledger`）。
3. **解冻 `Exp D` 前瞻采样的最小前置清单：**  
   - 将 `exp_d/freeze_cutoff_t.py` 锁定目标从 `exp_b/` 切换至 `exp_b2/` + [`PhiExport.lean`](../../../formal/Dao/Tools/PhiExport.lean)；修复 `exp_d/schema.py#L435-L444` 裸路径 `HEAD` 排除绕过并补入 `SerialStream.lean`；随后再锁定 `commit_T`。

---

## 七、审后收口增补（2026-12-17 最终加固并合入 `main` 前实证）

保留上述 §一–§六审计原貌不变；在正式合入本地 `main` 前，依据 §六第 1–3 条完成全部 4 项可编码残余收口：

1. **[`PhiExport.lean#L402`](../../../formal/Dao/Tools/PhiExport.lean#L402)：** 结论体从 `Meta.zetaReduce body` 切换为 `reduceExprDeep body`（实测 `haveConcl` 正确消去死 beta-redex 中的 `h`，`conclusionPretty="True"`、`conclusionUsedFVars=[]`）。
2. **`exp_b2` 未入表声明与 `sk.epoch` / `DomainAnchor` 校验：**
   - [`d_ledger.py`](../../../history/design-archive/nature-of-wen/exp_b2/d_ledger.py) 对未列入 `spec.lean_targets` 的额外回执直接返回 `receipt_unregistered_lean_decl` 失败；
   - [`d_phi.py`](../../../history/design-archive/nature-of-wen/exp_b2/d_phi.py) 移除 `export_bundles` 自比回退，对未列入 `obligs_specs` 的槽位返回 `slot_unregistered_lean_decl`，补充 `sk.epoch != ledger_spec.expected_epoch` 校验，并在 [`verify_theorem_anchor`](../../../history/design-archive/nature-of-wen/exp_b2/d_phi.py#L145-L176) 强制非空 `required_conclusion_terms` 逐词核验 `conclusionPretty`（[`targets.py`](../../../history/design-archive/nature-of-wen/exp_b2/targets.py) 已为全部真实靶标补齐 `classOneBackwardCoverTransfersBoxSafe`、`fisheryToBayTrajConservation`、`classifyHandoffObservedInconsistentIff` 的 `KernelObligsSpec` 与全数真实结论关键词；`UNBUNDLED_EXTRA_SLOT_999` 现被双臂同步拦截）。
3. **`exp_d` 锁定与历史排除加固（后于 2026-12-18 随 `Exp D` 退役移出活跃路径，快照留存于 `refs/salvage/retired-exp-d-20261218`）：**
   - `exp_d/freeze_cutoff_t.py` 新增锁定 `exp_b2/*.py` + [`PhiExport.lean`](../../../formal/Dao/Tools/PhiExport.lean) + `exp_b2/RESULTS.zh.md` + `SerialStream.lean`（同时保留 `exp_b/{cost_counter.py, d_ledger.py}` 冻结校验，`locked_file_count = 43`）；
   - `exp_d/schema.py` 修复 `_normalize_rel_repo_path`（取代 `.lstrip("./")`）、补入 `SerialStream.lean`、支持短/长 git SHA 前缀匹配，并对匹配历史锚点的裸路径一律触发 `historical_overlap_head_anchor`；`exp_d/runner.py` `GateDemo.synthCoverOk` 改用 `AdmittedInit x → AdmittedInit x` 并绑 `required_conclusion_terms=("AdmittedInit",)`；`exp_d/test_exp_d_harness.py` 移除 `lean`/`lakew` 静默跳过。
4. **最终重跑实测刷新：**
   - View A（`27` §3 共享基座）：`R_LOC = 2483/1786 (~1.39x)`、`R_SPEC = 2713/1304 (~2.08x)`、`two_metrics>3x = False`；View B（最坏单计 `PhiExport`）：`R_LOC = 2483/1162 (~2.13x)`、`R_SPEC = 2713/1011 (~2.68x)`，`S2-A: CLEARED`（`36/36`），`S2-B: NOT_TRIGGERED_YET (PENDING_R_AUDIT)`（`M_AUDIT` 仍待真实人工计时，维持 `HOLD` 不提前解冻）。
