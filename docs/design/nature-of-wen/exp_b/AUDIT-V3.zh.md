# `Exp B` 反作弊审计记录（撤回 v3 `CONDITIONAL-PASS`，更新至 `v4 P0-Hardened` 待重审）

> **原 v3 裁决状态：** **`RETRACTED`（撤回原 `CONDITIONAL-PASS (pending human M_AUDIT)`）**  
> **现行 v4 状态：** **`v4 P0-Hardened` 自检已通过；`S2-A: CLEARED`，`S2-B: TRIGGERED`（`R_LOC = 473/120 (~3.94x)`、`R_SPEC = 480/143 (~3.35x)`），待独立红队重审（re-audit）与 `STOP-2` 砍薄/退回处置。**  
> **撤回依据：** [`32-stage2-astra-review.zh.md`](../32-stage2-astra-review.zh.md) 检出 Exp B v3 存在 4 项 `P0` 绕过与提取失真（`P0-01`..`P0-04`）及 `P1-04`..`P1-07`。  
> **依据规范：** [`27-v01b-stop2-cost-spec.zh.md`](../27-v01b-stop2-cost-spec.zh.md) §2–§5.3

---

## 一、原 v3 `CONDITIONAL-PASS` 撤回原因摘要

原 v3 审计（[`d_phi.py`](d_phi.py) `f282e387...`）仅验证了 AST 卫生、`13/13 + 9/9` 既有脚本退出码与 `R_LOC <= 3, R_SPEC <= 3` 算术成立，未能检出以下 4 项实质绕过（详见 [`32-stage2-astra-review.zh.md`](../32-stage2-astra-review.zh.md)）：

1. **`P0-01`：** `extract_obligs_from_lean` 取跨声明 `type_tokens | body_tokens` 并集充当 `proof_used`，`FiniteStruct` 直接取入参 `slot_roles`，且 `_strip_lean_comments` 保留字符串字面量、`_find_lean_decl_slice` 不解析 `namespace`/同缩进停止边界。
2. **`P0-02`：** `fold_slot_receipts` 允许 `rec.slot_ref == ""` 主回执向全部槽位（含 `actualInD`）广播，`parse_restricted_obligs` 允许重复 `slot_id`，且普通更晚 `support` 可直接盖过未撤回 `refute`，空像未保留独立 `Inconsistent` 状态。
3. **`P0-03`：** `mk_use` 硬编码 `AdmittedDomain(*dom_spec, True, True)`，`resolve_slot` 对 `eff_termination_proved is None` 默认放行，且 `eval_use` 未对 `total_taint` 实施阻断。
4. **`P0-04`：** 关键负例修改提取后的 Python 对象或直接传布尔旗标 `all_branches_recoverable=False`，缺乏从变异 `.lean` 源码与有限 `Handoff.after` 转移表出发的端到端对照。

---

## 二、冻结裁判与 `v4` 文件 SHA-256 核验

| 文件 | 预期 / 冻结基线 SHA-256 | `v4` 实测 SHA-256（`shasum -a 256`） | 核验 |
|---|---|---|---|
| [`cost_counter.py`](cost_counter.py) | `5d82a05e53edd7fa861d9f921f45847ee6a71f9f9d8d0a762ba1f68a84b53bfd` | `5d82a05e53edd7fa861d9f921f45847ee6a71f9f9d8d0a762ba1f68a84b53bfd` | **精确一致（未改动）** |
| [`d_ledger.py`](d_ledger.py) | `fb15320020d8a7183c7c9312e04aa53d97088a7367f3581becc87c116ad0def3` | `fb15320020d8a7183c7c9312e04aa53d97088a7367f3581becc87c116ad0def3` | **精确一致（未改动）** |

`v4 (P0-Hardened)` 实测指纹（`shasum -a 256`）：
- [`d_phi.py`](d_phi.py): `544decdc7965b039974b2ea4e412625ad0f72403209d379afc90b5ed7606bd15`
- [`targets.py`](targets.py): `a563172b02cb6060179e8159ec4ac1485671809db5dbad33de7c1f5b5ee23317`
- [`run_exp_b.py`](run_exp_b.py): `be83a1feef1278878738c3752832f4f764ddf21d8110539abcdc0b2ec4e09c98`
- [`RESULTS.zh.md`](RESULTS.zh.md): `3944bb4dcc4f794c3fb02e9188e44e78ec815d165463fcb41e049e26bdccfee2`

---

## 三、`v4` 自我核验与待重审事项

1. **AST 与卫生复检：** 5 个 `.py` 文件全部 `asserts=0`、`floats=0`、`semis=0`、`bad_imports=0`、`long_lines=[]`（全部物理行 `<= 100` 字符）。
2. **`P0-01`..`P0-04` 修复实测（`run_exp_b.py` 退出码 `0`）：**
   - 基线对照 `13/13`、单元变异 `9/9`、临时目录真实 `.lean` 源码变异 + 有限 `Handoff.after` 转移表 + 对等原包端到端套件 `13/13`（含 `8` 项 E2E 独有捕获）、4 项 Astra P0 反例回归全部通过；
   - `T-B1` 分支 1（[`Observation.lean#L258-L266`](../../../../formal/Dao/Core/Kernel/Observation.lean#L258-L266)）无需手工删字段即可真实检出缺失 `hYes`；`T-B2` 绑定 `FisheryParams` 全部 6 字段；`T-B3` 绑定 `Handoff.Channel` 2 字段并从 `HandoffTable` 计算可恢复性与空像 `Inconsistent`。
3. **诚实触发 `STOP-2 S2-B`：**
   - `R_LOC = 473/120 (1419/360, ~3.94x > 3/1)`、`R_SPEC = 480/143 (~3.35x > 3/1)`，`two_metrics_over_3x = True`；
   - `M_AUDIT / R_AUDIT` 仍保持 `PENDING_REAL_HUMAN_TIMING`。
4. **后续签出要求（待 `p0-astra-reaudit` 独立核验）：**
   - 独立红队须逐项复核 `v4` 源码是否仍存在新的词法/域门/回执绕过；
   - 因 `v4` 已触发 `S2-B`，不得按完整 `v4` `D-Phi` 原样解冻 Exp D，须待完成砍薄重测（使 `R_comp <= 3 ∧ R_AUDIT <= 3`）或决策退回 `D-Ledger` 后再审准入。
