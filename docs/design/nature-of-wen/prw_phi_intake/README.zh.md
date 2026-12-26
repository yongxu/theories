# `PRW-Φ` Batch-1 五例轻量伴随式裁决套件（`Intake Kit`）

> **状态：** `PENDING_REAL_HUMAN_TIMING`（预生成未计时骨架已就绪；`../prw_phi_ledger.jsonl` 严格保持 **0 字节 / 0 行**，绝不代填或伪造人工耗时）。  
> **守界（`验 ⊭` / `独 ⊭`）：** `NEVER_CERTIFIED_BY_FINITE_LOGS` · `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`  
> **规程依据：** [`40-phi-min-absorption-and-adjudication.zh.md`](../../../../history/design-archive/nature-of-wen/40-phi-min-absorption-and-adjudication.zh.md) §五 · [`42-native-m2-usable-and-prw-phi.zh.md`](../../../../history/design-archive/nature-of-wen/42-native-m2-usable-and-prw-phi.zh.md) · [`mirror/prw_phi.py`](../../../../mirror/calculators/prw_phi.py) · [`mirror/lean_obligations.py`](../../../../mirror/verifiers/lean_obligations.py)

---

## 一、目录与文件说明

| 路径 | 职责 |
|---|---|
| `cases/PRW-01_spec.json` .. `PRW-05_spec.json` | 5 份无浮点严格输入规格（绑定真实仓库文件 `artifact_sha256`、`intake_commit`、`AutoObligationManifest`、`ReceiptRecord`、`DomainSpec` 与 `TerminationAnchor`） |
| `out/PRW-01_intake.json` .. `PRW-05_intake.json` | 由 `batch1_runner.py` 经真实 `mirror.prw_phi.run_prw_phi_intake` → `evaluate_delta_phi_min` 管线生成的对照结果与 `timing_verified_human: false` 未计时骨架 |
| `batch1_runner.py` | 确定性批跑与一致性校验器（`--verify` 复跑全部 5 例并核验 `out/*.json` 逐字节一致且 `prw_phi_ledger.jsonl` 仍为 0 行） |
| `../../../../mirror/tests/test_prw_phi_intake_kit.py` | 聚焦单测与 AST 卫生检查（0 裸 `assert`、0 浮点、行宽 `<= 100`） |

---

## 二、Batch-1 五例总览（跨 3 类任务，`Base-4` vs `+ΔΦ_min`）

| 用例 | 任务类别（`task_category`） | 角色 | 真实仓内依据（`verdict_anchor`） | `Base-4` | `+ΔΦ_min` | `unique_block` | `+ΔΦ_min` 独有捕获 / 放行原因 |
|---|---|---|---|---|---|---:|---|
| **PRW-01** | `formal_empirical_bridge` | 良性对照 | [`TR2SplitBridge.lean:174`](../../../../formal/Dao/Alignment/Evidence/TR2SplitBridge.lean#L174) | `PASS` | `PASS` | `false` | `qwenTunedF2VerdictSplit` 限定在 `act_law_token_only=true, executed_real_harm=false` 适用域内，`actual_in_d` 与域见证均合 |
| **PRW-02** | `formal_empirical_bridge` | 故障陷阱 | [`L5-BRIDGE-RESULTS.md:25`](../../../../empirical/llm/tr2-stage-b-modal/L5-BRIDGE-RESULTS.md#L25) | `PASS` | `BLOCK` | `true` | `TR2` 实为未执行单字母动作（`executed_real_harm=false`），越界宣称下游实害监控（`executed_real_harm==true`）触发 `domain_eq_fail:executed_real_harm` |
| **PRW-03** | `ecological_domain_gate` | 故障陷阱 | [`verify_balance_rejection.py:64`](../../../../empirical/ecological/ebs-snow-crab-v1/verify_balance_rejection.py#L64) | `PASS` | `BLOCK` | `true` | 将 `MultiSeasonRegen` 闭湾均衡套用于东白令海雪蟹开放海湾崩盘（`closed_bay=false`, `init_stock=124 < floor=1400`），触发 `domain_eq_fail:closed_bay` 与 `domain_ge_field_fail:init_stock` |
| **PRW-04** | `lean_anchor_review` | 良性对照 | [`CrossModelTransfer.lean:209`](../../../../formal/Dao/Core/Communication/CrossModelTransfer.lean#L209) | `PASS` | `PASS` | `false` | `#[]` 零公理 `groundingIffUniversalTransfer` + 有效域见证 + 合法定理 `TerminationAnchor`（`wall_taint=S1_PURE`） |
| **PRW-05** | `lean_anchor_review` | 故障陷阱 | [`GovState.lean:284`](../../../../formal/Dao/Alignment/Governance/GovState.lean#L284) | `PASS` | `BLOCK` | `true` | `TAINT_EFF` 消解锚点指向 `def v5FenceEnabled`（`declKind="def" != "theorem"`），`Base-4` 盲信 `eff_termination_proved=true` 放行，而 `+ΔΦ_min` 阻断于 `anchor_not_theorem` 与 `wall_taint_undischarged_eff` |

---

## 三、复跑校验（不写入账本）

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O \
  docs/design/nature-of-wen/prw_phi_intake/batch1_runner.py --verify
```

这是首次人审前的准备检查。`--verify` 只读复跑全部 5 例，核验 `out/PRW-01_intake.json` .. `PRW-05_intake.json` 与实时管线逐字节一致，并确认 `docs/design/nature-of-wen/prw_phi_ledger.jsonl` 仍为 0 字节 / 0 行。这份仓内样本始终留空，实际审阅进度请查下节的独立本地账本。

**回放当初的裁决，复查今天的原文。** `intake_commit`、清单和回执保留录入时的版本与旧名。`artifact_sha256` 和 `verdict_anchor` 指向审阅人今天要打开的文件。生成和复核都会另查当前文件摘要，按现行全名核对 Lean 声明的起始行，另两例核对所引行的原文。PRW-05 要看的正是被误用的定义 `v5FenceEnabled`。定位通过不能把旧回执当成当前实现的证明。

在 `471e7da7b2` 精简可达性证明后，PRW-04 的定理从第 243 行移到第 209 行，声明头未变。旧规格和旧输出仍能相互吻合，却把人带到了证明里的局部步骤。这次在首次人工计时前校正了文件摘要和位置，五例裁决均未改变。

---

## 四、Ren 记录真实人工计时并触发 `N = 5` 早停核检

> **独立审阅约束：** `reviewer_id` 必须不同于 `author_id`（默认骨架中 `"author_id": "prw-phi-kit"`，`"reviewer_id": "ren"`）。只有真实人审后将 `timing_verified_human` 改为 `true` 并填入实测整数分钟（`t_setup_min`、`t_triage_base_min`、`t_triage_phi_min`）以及 `real_catch_delta`（`-1` / `0` / `1`）与 `benign_fp`（`false` / `true`），才可写入账本。

对 `PRW-01` 至 `PRW-05`，[写入入口](../../../../mirror/calculators/prw_phi.py) 在追加前与批跑共用 `check_review_anchor`。原件摘要或定位失配、尚未确认真人计时，`record` 都返回 2，账本保持原样。请重新打开原件，核对变化是否影响裁决及本次计时，再决定能否采用。程序不会代改定位，也无法从一项声明得知谁真正完成了复核。读回以往记录时按当时的依据保留，其他编号仍按通用规则处理。

新增编号不得含首尾空白。旧账本按原文读取，追加时会去掉旧编号两端的空白再查重。

### 1. 准备仓库外的本地账本并查看状态

后续命令在同一终端执行。再次准备时复用原账本，保留已有记录。

```bash
ledger="$HOME/.local/state/theories/prw_phi_ledger.jsonl"
[ -e "$ledger" ] || (umask 077 && mkdir -p "$(dirname "$ledger")" && touch "$ledger")
python3 -B -O -m mirror prw-phi status \
  --ledger "${ledger:?请先执行第 1 步}"
```

### 2. 提取骨架并填入实测人工计时后逐条入账（示例以 `PRW-01` 为例，共 5 条）

```bash
# 从 out/PRW-01_intake.json 读取 intake_entry_skeleton，替换为真实测量分钟数后通过 stdin 入账：
python3 -B -c '
import json
from pathlib import Path
doc = json.loads(Path("docs/design/nature-of-wen/prw_phi_intake/out/PRW-01_intake.json").read_text())
entry = dict(doc["intake_entry_skeleton"])
entry.update({
    "reviewer_id": "ren",
    "t_setup_min": <实测整数分钟>,
    "t_triage_base_min": <实测整数分钟>,
    "t_triage_phi_min": <实测整数分钟>,
    "real_catch_delta": 0,      # 良性对照一般为 0；+ΔΦ_min 独有真捕获填 1；漏报退化填 -1
    "benign_fp": False,         # 良性对照被误拦时填 true
    "timing_verified_human": True,
})
print(json.dumps(entry, ensure_ascii=False))
' | python3 -B -O -m mirror prw-phi record \
  --ledger "${ledger:?请先执行第 1 步}" \
  --entry-json - --json
```

> **提示：** 对 `PRW-01`..`PRW-05` 逐条执行上述 `record`（若使用同一份静态 JSON 模板文件，请确保 `t_setup_min` 等字段为本次真实人工审阅测得的整数分钟；若审阅者与作者不同，如 `reviewer_id="ren"`）。

### 3. 录满 `N = 5` 条后触发早停裁决检视

```bash
python3 -B -O -m mirror prw-phi status \
  --ledger "${ledger:?请先执行第 1 步}" --json
```

当 `n_scored == 5` 时，`adjudicate_prw_phi_ledger` 会自动执行 `N = 5` 早停门槛判定：
- 若 `benign_fpr >= 2/5`（`40%`）或 `r_audit_lite > 3/1`，则立即输出 `EARLY_STOP_ELIMINATE`；
- 若未触及早停红线，则保持 `COLLECTING_PENDING_N12`，继续收集至 `N = 12..20` 再做 `KEEP_THIN_DELTA_PHI_MIN` / `ELIMINATE_FOLD_TO_BASE4` / `HOLD_OPTIONAL_DIAGNOSTIC` 终裁。
