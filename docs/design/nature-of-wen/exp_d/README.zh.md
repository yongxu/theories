# 实验 D 前瞻性执行与裁判工具链（Exp D Execution Harness）

> **上游预注册规范：** [`28-exp-d-preregistration-draft.zh.md`](../28-exp-d-preregistration-draft.zh.md) · [`27-v01b-stop2-cost-spec.zh.md`](../27-v01b-stop2-cost-spec.zh.md)  
> **状态：** **执行框架已就绪；真实实验 D 样本收集仍处于 `HOLD`**（须待 `Exp B` 真实人工工时 `M_AUDIT` 签出及 `commit_T` 正式签发锁定后方可开启前瞻采样）。  
> **诚实声明（`DE-31`）：** 本目录测试套件 [`test_exp_d_harness.py`](test_exp_d_harness.py) 与 `runner.py --self-test` 仅使用带显式 **`SYNTHETIC_HARNESS_SELF_TEST_ONLY`** 标记的合成自检样本，用于验证裁判逻辑与统计边界，**绝不构成任何支持 `Phi` 或 `M0` 的实证实验 D 数据**。

---

## 一、模块架构与域对等隔离

全部代码严格遵守纯 Python 标准库（仅从 [`../exp_b/`](../exp_b/) 复用冻结的 [`d_ledger.py`](../exp_b/d_ledger.py) 与 [`d_phi.py`](../exp_b/d_phi.py)），经 `cost_counter.audit_ast_hygiene` 核验：**`0` 个裸 `assert`、`0` 个浮点字面量、`0` 个 `mirror/` 或 `wen/` 耦合导入、`0` 行超过 100 字符**。

| 文件 | 核心职责 | 关键不变量与实现机制 |
|---|---|---|
| [`schema.py`](schema.py) | `ExpDUnit` 强校验、反泄漏与零重叠索引 | 1. `CommitOrderChecker` 强制校验 **`intake_commit > commit_T`** 与 **`submitted_at_sha < outcome_reveal_sha`**（支持 `git merge-base --is-ancestor` 与确定性 `commit_ranks` 序 Oracle）；<br>2. `build_historical_exclusion_index` 载入 [`MIR-RRI-1`](../../../../empirical/mirror/real-repo-incidents-v1/corpus_real_incidents.json)（68 案）、[`MIR-RRI-2`](../../../../empirical/mirror/real-repo-incidents-v2/corpus_real_incidents_v2.json)（50 案）、[`SLICE3-BLIND-V1`](../09-slice3-blind-guardrail-test.zh.md)（30 案）与 `Exp B`（`T-B1..T-B3` + 9 变异），程序化拦截任何共享 `case_id`、`(commit, file)` 锚点、规范化文本 SHA-256、衍生 ID 或红牌账本路径；<br>3. `frozen_mechanical_extractor` 强制校验 64 位 `extractor_sha256`；`validate_corpus_units` 校验 `FREEZE-1/2`、盲审隔离与 `D-Ledger` 对等标志。 |
| [`arms.py`](arms.py) | 三臂域对等封装（`D-Prov` / `D-Ledger` / `D-Phi`） | 1. `extract_shared_input` 构造 `SharedArmInput`，在类型层剥离 `prospective_use_decl`、`prospective_decl_meta` 与真值标签；`D-Prov` 与 `D-Ledger` 仅可见 `SharedArmInput`；<br>2. `run_d_prov` 实现 `28` §5 冻结来源基线（含 `valid_until_seq` 过期过滤），`RefResolver` 严格按 `intake_commit` 执行 `git cat-file -e`，**无工作树回退**（缺失引用或空 `intake_commit` 直接判未解析）；<br>3. `run_d_ledger` 复跑 `D-Prov` 并调用 `d_ledger.evaluate_d_ledger`（Lean 目标 + `#print axioms` + `ReceiptRecord` + `ExecNorm`/`BrakeRecord`）；<br>4. `run_d_phi` 逐字复用 `run_d_ledger`，并仅对 `PhiArmInput` 运行 `d_phi.eval_use`（`ArmVerdict` 显式透传 `fence_allowed` 与 `wall_taint`；严禁 `slot_ref == ""` 广播、`init_cover_ok`/`invariant_w_ok` 与域证明锚点默认闭锁、`TAINT_EFF` 须显式停机证明、独立输出 `Inconsistent` 状态）。 |
| [`mcnemar.py`](mcnemar.py) | 精确二项 McNemar、合取门 $G_D$ 与四态终裁 | 1. 全程使用 `int` / `Fraction` / `Decimal`（0 浮点）；`exact_mcnemar_two_sided` 精确计算 $p = \min(1, 2 \sum_{j=0}^{\min(n_{10}, n_{01})} \binom{m}{j} 2^{-m})$；<br>2. 合取门 $G_D$：`Recall >= 7/10`、`BenFPR <= 1/10`、$G_{3>1}$（`n_10 > n_01` 且 `p < 1/20`）、$G_{3>2}$（`n_10 > n_01` 且 `p < 1/20`）、$G_{\text{cost}}$（`CostGateInput` 强制显式传入 `r_comp`/`r_audit`/`r_loc`/`r_spec`/`stop2_triggered`，缺项或超阈值即 fail-closed）、$G_{\text{integrity}}$；<br>3. 四态互斥终裁按严格优先级判定 **`PROTOCOL_INVALID` → `DEFEATED` → `INCONCLUSIVE` → `PASS`**（`0/6` 方向失败必判 `DEFEATED`；`6/0 -> 1/32 < 1/20` 过显著线而 `5/0 -> 1/16 >= 1/20` 判 `INCONCLUSIVE`）；提供盲态分歧计数 `compute_blind_disagreement_count`（不偷窥真值标签）。 |
| [`runner.py`](runner.py) | 确定性三臂执行器与 JSON/文本报告生成 | 执行「前置完整性校验 → 盲态三臂串行运行 → 开盲计分与精确 McNemar 终裁 → 无浮点 JSON 导出」，提供 `--self-test` 合成自检入口（`SYNTHETIC_HARNESS_SELF_TEST_ONLY`）；`_synth_use_decl` 已同步 v4 6 元域锚点规格，合成 Lean 片段（`GateDemo.lean`）通过良型 Lean 4 `#[]` 公理核验，`runner.py --self-test` 正常返回退出码 `0`。 |
| [`test_exp_d_harness.py`](test_exp_d_harness.py) | 完整 `unittest` 自检套件 | 覆盖 AST/风格卫生、截止点 $T$ 与防泄漏拒绝、四大历史语料零重叠拦截、真实 Git 祖先序验证、三臂域对等与隔离、`RefResolver` 禁工作树回退、v4 强化门（显式分槽回执禁广播、`init_cover_ok`/`invariant_w_ok` 闭锁、`WallTaint`、`Inconsistent`）、`CostGateInput` 必填 fail-closed、精确 McNemar 分数（`6/0` vs `5/0` vs `0/6` vs `8/1` vs `7/1` vs 充分功效 `10/6` 败北）、以及完整三臂四态运行与合成 Lean 核验。 |

---

## 二、实测验证命令与精确输出

1. 单元测试套件（`17` 项全绿，`SYNTHETIC_HARNESS_SELF_TEST_ONLY`）：

```bash
python3 -B -m unittest discover -s /Users/ren/theories/docs/design/nature-of-wen/exp_d -p "test_*.py" -v
```

```text
test_parity_isolation_and_arm_separation (test_exp_d_harness.TestExpDArmsParity.test_parity_isolation_and_arm_separation) ... ok
test_ref_resolver_forbids_worktree_time_travel_fallback (test_exp_d_harness.TestExpDArmsParity.test_ref_resolver_forbids_worktree_time_travel_fallback) ... ok
test_v4_hardened_gates_slot_receipts_taint_and_inconsistent (test_exp_d_harness.TestExpDArmsParity.test_v4_hardened_gates_slot_receipts_taint_and_inconsistent) ... ok
test_full_three_arm_pass_inconclusive_defeated_and_invalid (test_exp_d_harness.TestExpDFullRunner.test_full_three_arm_pass_inconclusive_defeated_and_invalid) ... ok
test_runner_self_test_and_synthetic_lean_elaboration (test_exp_d_harness.TestExpDFullRunner.test_runner_self_test_and_synthetic_lean_elaboration) ... ok
test_ast_and_style_hygiene (test_exp_d_harness.TestExpDHygiene.test_ast_and_style_hygiene) ... ok
test_cost_gate_input_requires_explicit_fields_and_fails_closed (test_exp_d_harness.TestExpDMcNemarAndVerdict.test_cost_gate_input_requires_explicit_fields_and_fails_closed) ... ok
test_exact_mcnemar_fractions (test_exp_d_harness.TestExpDMcNemarAndVerdict.test_exact_mcnemar_fractions) ... ok
test_gate_failures_and_protocol_invalid_priority (test_exp_d_harness.TestExpDMcNemarAndVerdict.test_gate_failures_and_protocol_invalid_priority) ... ok
test_inverse_0_6_directional_rejection_is_defeated (test_exp_d_harness.TestExpDMcNemarAndVerdict.test_inverse_0_6_directional_rejection_is_defeated) ... ok
test_zero_loss_m6_vs_m5_boundary (test_exp_d_harness.TestExpDMcNemarAndVerdict.test_zero_loss_m6_vs_m5_boundary) ... ok
test_corpus_level_integrity_checks (test_exp_d_harness.TestExpDSchemaAndOverlap.test_corpus_level_integrity_checks) ... ok
test_real_git_commit_ancestry_oracle (test_exp_d_harness.TestExpDSchemaAndOverlap.test_real_git_commit_ancestry_oracle) ... ok
test_rejects_anti_leakage_submitted_after_or_at_reveal (test_exp_d_harness.TestExpDSchemaAndOverlap.test_rejects_anti_leakage_submitted_after_or_at_reveal) ... ok
test_rejects_cutoff_t_violations (test_exp_d_harness.TestExpDSchemaAndOverlap.test_rejects_cutoff_t_violations) ... ok
test_rejects_historical_overlap_across_all_corpora (test_exp_d_harness.TestExpDSchemaAndOverlap.test_rejects_historical_overlap_across_all_corpora) ... ok
test_valid_unit_passes (test_exp_d_harness.TestExpDSchemaAndOverlap.test_valid_unit_passes) ... ok

----------------------------------------------------------------------
Ran 17 tests in ...

OK
```

2. `commit_T` 锁与哈希预演（退出码 `0`，未写入 `FREEZE-SPEC-EXP-D.json`）：

```bash
python3 -B -O /Users/ren/theories/docs/design/nature-of-wen/exp_d/freeze_cutoff_t.py --dry-run
```
