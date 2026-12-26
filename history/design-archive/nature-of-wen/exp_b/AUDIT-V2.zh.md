# Thin `Exp B` v2 独立反作弊审计报告

> **裁决（Verdict）：`CONDITIONAL-PASS (pending human M_AUDIT)`**  
> **审计范围：** [`docs/design/nature-of-wen/exp_b/`](.) 全部文件（只读审计所有 `.py` 与 `.lean` 文件，未修改任何源码）  
> **依据规范：** [`27-v01b-stop2-cost-spec.zh.md`](../27-v01b-stop2-cost-spec.zh.md) §2–§5.3

---

## 一、冻结裁判与基线 SHA-256 核验

| 文件 | 预期 SHA-256（v1 冻结） | 实测 SHA-256（`shasum -a 256`） | 核验 |
|---|---|---|---|
| [`cost_counter.py`](cost_counter.py) | `5d82a05e53edd7fa861d9f921f45847ee6a71f9f9d8d0a762ba1f68a84b53bfd` | `5d82a05e53edd7fa861d9f921f45847ee6a71f9f9d8d0a762ba1f68a84b53bfd` | **精确一致（未改动）** |
| [`d_ledger.py`](d_ledger.py) | `fb15320020d8a7183c7c9312e04aa53d97088a7367f3581becc87c116ad0def3` | `fb15320020d8a7183c7c9312e04aa53d97088a7367f3581becc87c116ad0def3` | **精确一致（未改动）** |

其它 v2 变更文件实测指纹：
- [`d_phi.py`](d_phi.py): `f86c99622ac6c167ed2f0aff19fb6ac00f0900a35a1025f6cfb1091a3525fa78`
- [`targets.py`](targets.py): `a105ceb9db33b6879b351146aed0fb7b985f83ba289d211ca8ef87dc27b45adc`
- [`run_exp_b.py`](run_exp_b.py): `c9ffc83484b4bbaf81bbaf6d1b728f0811404ad63f61e20705bdd8fa41e6095d`
- [`RESULTS.zh.md`](RESULTS.zh.md): `a21d88e31cea35ee6c9d75c7a30ed1ee0976382bdf7d9bf45424ccca9743dc27`

---

## 二、反作弊与结构完整性检查

1. **无隐藏外部生成器或外部配置文件：** 目录内仅存在 5 个自包含 Python 文件与报告 Markdown，无隐式文件读取（`d_phi.py` 中 `0` 次 `open(`、`exec(`、`eval(`、`importlib` 调用），`mk_use` 位于 `d_phi.py` 内部并完整计入引擎 `M_LOC = 403`，`count_spec_leaf_units` 对展开后的完整 `UseDecl` 递归计点。
2. **无压行作弊与风格违规：** 独立 AST / `tokenize` 扫描全目录 5 个 `.py` 文件，最大物理行长分别为 `cost_counter.py: 87`、`d_ledger.py: 84`、`d_phi.py: 98`、`run_exp_b.py: 100`、`targets.py: 98`（全部 `<= 100` 字符）；分号 `;` 数量全部为 `0`；`asserts=0`、`floats=0`、`bad_imports=0`（无 `mirror/` 或 `wen/` 导入）。
3. **无硬编码用例 ID 捷径：** `d_phi.py` 引擎中不存在任何 `DE-19`、`DE-27`、`DE-29`、`T-B1..3` 或 `M-1..9` 字符串分支或特判逻辑。
4. **稀疏 `OpenSlot` 继承与 fail-closed 验证：**
   - `resolve_slot` 确定性继承 `UseDecl` 默认键并应用全部稀疏覆写（`override_target_ref`、`override_epoch`、`override_scope`、`override_unit`、`override_source`、`override_tag`、`taint_flags`、`eff_termination_proved`），解析为完整 7 元组 `BindingId` `(target_ref, epoch, role, scope, unit, source, slot_ty)`、校验 `tag in {"验", "愿", "闻"}` 与 `WallTaint`，且 `parse_restricted_obligs` 强制校验 7 元组唯一性（重复 `BindingId` 阻断）。
   - 四类禁用 AST 节点（`HigherOrderCallback`、`UnknownPred`、`TypeclassBlackbox`、`RecursiveUnexpanded`）在 `Obligs.kind` 顶层与 `Obligs.expr_kinds` 中均实测 fail-closed 判为 `Incomplete`。
5. **Wave 9 Lean 锚点核实：** `T-B2` 新增 [`MultiSeasonRegen.lean#L132`](../../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L132) `bayMultiSeasonConservation`（登记于 [`Axioms.lean#L2027-L2028`](../../../../formal/Dao/Test/Axioms.lean#L2027-L2028)），`T-B3` 新增 [`TimelyObservation.lean#L694`](../../../../formal/Dao/Alignment/Theory/TimelyObservation.lean#L694) `handoffPostCheckbIff`（登记于 [`Axioms.lean#L2097-L2098`](../../../../formal/Dao/Test/Axioms.lean#L2097-L2098)），均经 `D-Ledger` 与 `D-Phi` 双臂实际校验。

---

## 三、独立复跑实测结果

执行 `python3 -B -O /Users/ren/theories/docs/design/nature-of-wen/exp_b/run_exp_b.py`（退出码 `0`）：

- **基线用例：** `13/13` 通过（`7` 项 `D-Phi \ D-Ledger` 独有捕获 + `3` 项对等捕获）。
- **语义变异门（`27` §5.3）：** `9/9` 通过（`3` 项保义正变异 `Valid` + `6` 项破义负变异阻断）；合计 **`13` 项独有捕获**（`STOP-2 Rule S2-A: CLEARED`）。
- **确定性代价指标（`Fraction` 精确值）：**
  - 引擎 `M_LOC`：`D-Ledger = 266`，`D-Phi_inc = 403`，`D-Phi_total = 669`
  - 汇总 `M_LOC`：`D-Ledger = 360`，`D-Phi = 821`，**`R_LOC = 821/360 (~2.28x)`**（`<= 3/1`）
  - 汇总 `M_SPEC`：`D-Ledger = 143`，`D-Phi = 429`，**`R_SPEC = 3/1 (~3.00x)`**（恰达 `<= 3/1` 边界；注：单靶标 `T-B1` `R_SPEC = 132/35 (~3.77x)` 高于 `3×` 但低于 `27` §3.3 `4×` 标红线）
  - 人工工时 `M_AUDIT` / `R_AUDIT`：**`PENDING_REAL_HUMAN_TIMING`**（未编造任何人工小时数），`R_comp = PENDING_R_AUDIT`，`R_AUDIT` 正向代数允许上界为 **`3/1 (~3.00x)`**，`STOP-2 Rule S2-B = NOT_TRIGGERED_PENDING_R_AUDIT`。

---

## 四、最终裁决

- **裁决：`CONDITIONAL-PASS (pending human M_AUDIT)`**
- **放行前提：** 全部自动化确定性门禁与反作弊检验已诚实通过；在完成真实人工 `H_author + H_review` 计时并确认 `R_AUDIT <= 3/1` 且 `R_comp <= 3/1` 之前，不得将 `R_comp` 记为最终闭合。
