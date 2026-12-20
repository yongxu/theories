# 实验 B 人工审计盲测计时表与核对单（`M-AUDIT-KIT`）

> **日期：** 2026-12-17  
> **上游规范：** [`27-v01b-stop2-cost-spec.zh.md`](../27-v01b-stop2-cost-spec.zh.md) §3–§6、[`RESULTS.zh.md`](RESULTS.zh.md)  
> **下游衔接（历史注：2026-12-18 更新）：** [`record_m_audit.py`](record_m_audit.py)（确定性 `STOP-2` 最终核算）；`M_AUDIT` 维持 `PENDING_REAL_HUMAN_TIMING` 暂缓；原下游百例临床盲测 `28-exp-d-preregistration-draft.zh.md` 已于 2026-12-18 依 `AGENTS.md` 第三把尺子退役（见 `refs/salvage/retired-exp-d-20261218`）。  
> **诚实边界（反「过家家」）：** 本表用于 **Ren 或未参与对应靶标编写的独立人类审阅者** 实地记录真实工时。**严禁**以 AI 吞吐量、事后估算或占位数值填充 `H_author` / `H_review`。当前所有人工工时字段严格保留为待实测状态（`PENDING_REAL_HUMAN_TIMING`）。

---

## 一、当前确定性基线与 `R_AUDIT` 代数余量（`v3` 实测）

依据 [`RESULTS.zh.md`](RESULTS.zh.md) 与冻结裁判 [`cost_counter.py`](cost_counter.py)（`SHA-256: 5d82a05e...`）及基线 [`d_ledger.py`](d_ledger.py)（`SHA-256: fb153200...`）实测：

| 指标 | `D-Ledger` | `D-Phi` | 实测倍率（精确 `Fraction`） | 门限 |
|---|---:|---:|---:|---|
| **`M_LOC`** | `360`（引擎 `266` + 靶标 `94`） | `1065`（引擎 `913` + 靶标 `152`） | `71/24`（`~2.95x`） | `<= 3/1`（已达标） |
| **`M_SPEC`** | `143`（`35+57+51`） | `429`（`131+145+153`） | `3/1`（`~3.00x`） | `<= 3/1`（已达标） |
| **`M_AUDIT`** | `PENDING_REAL_HUMAN_TIMING` | `PENDING_REAL_HUMAN_TIMING` | `PENDING_REAL_HUMAN_TIMING` | 见下方代数约束 |
| **`S2-A` 独有捕获** | `—` | `13` 项（`7` 基线 + `6` 变异） | `13 >= 1` | **`CLEARED`** |

按 [`27-v01b-stop2-cost-spec.zh.md`](../27-v01b-stop2-cost-spec.zh.md) §3.3 `STOP-2` 规则 `S2-B`：
- 综合倍率约束：$R_{\text{comp}} = \frac{1}{3}(R_{\text{LOC}} + R_{\text{SPEC}} + R_{\text{AUDIT}}) \le 3$，即 $R_{\text{AUDIT}} \le 9 - \frac{71}{24} - 3 = \frac{73}{24}$；
- 单项审计红线：$R_{\text{AUDIT}} \le 3$；
- 两者联立给出 **`R_AUDIT` 允许上界 `= min(3/1, 73/24) = 3/1 (~3.00x)`**。

---

## 二、盲测计时规则（`27` §3.2 & §4.3）

1. **计时单位：** 使用**正整数分钟**记录（`3 min = 1/20 h = 0.05 h`），由 [`record_m_audit.py`](record_m_audit.py) 自动换算为精确有理数 `Fraction(minutes, 60)` 小时。
2. **`H_author`（编写与调试工时）：**
   - **计入：** 从冻结基线起，为某臂编写、修改、调试该靶标声明/适配/引理直到正负用例与变异测试全部通过的人工操作时间（含收到审查意见后的修改时间）。
   - **不计入：** 外部 Lean 编译或脚本冷启动等待时间（`lake build` 等纯等待期间暂停计时）。
   - **对等预算（`27` §4.3）：** 分配给 `D-Ledger` 的基础工程调优工时（不含纯 Lean 共享定理证明）不得低于 `D-Phi` 引擎调优工时的 `50%`，且须先将 `D-Ledger` 打磨至按自身强类型范式无明显低级漏判。
3. **`H_review`（独立盲审工时）：**
   - 必须由**未参与该靶标编写的独立审阅者**（`reviewer_id != author_id`）执行；
   - 审阅者从零核对：声明是否覆盖原问语义、是否存在 `actualInD` / `WallTaint` / 循环依赖逃逸、正负变异是否诚实成立；**即使部分提取由程序生成，人类逐项核对 `D` 与原问一致性的时间必须全额入账**。
4. **`D-Phi` 口径：** 工作表记录各臂完整端到端工时（`D-Phi` 含共享基础校验检查 + `Φ` 声明/审阅增量，对应公式 `R_AUDIT = M_AUDIT(D-Phi) / M_AUDIT(D-Ledger)`）。

---

## 三、盲测实地计时工作表（Blank Worksheet）

> **使用说明：** 实地计时前复制本表或直接填写下方第 5 节 JSON；计时完成前保持空白/待填，勿预先填数。

| 靶标 / 模块 | 受试臂 | `author_id` | `H_author` (min) | `reviewer_id` | `H_review` (min) | 合计 `M_AUDIT` (min) | 计时起止 (UTC) |
|---|---|---|---:|---|---:|---:|---|
| **Engine（可选共享框架）** | `D-Ledger` | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` |
| **Engine（可选共享框架）** | `D-Phi`（总） | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` |
| **`T-B1`（`AgreeRefutesClosedCert`）** | `D-Ledger` | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` |
| **`T-B1`（`AgreeRefutesClosedCert`）** | `D-Phi`（总） | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` |
| **`T-B2`（`BayTraj` vs `FisheryParams`）** | `D-Ledger` | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` |
| **`T-B2`（`BayTraj` vs `FisheryParams`）** | `D-Phi`（总） | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` |
| **`T-B3`（有限 `Handoff.Channel`）** | `D-Ledger` | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` |
| **`T-B3`（有限 `Handoff.Channel`）** | `D-Phi`（总） | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` | `TBD` |

---

## 四、独立审阅者盲审核对清单（Checklist）

审阅者在为每靶标计时 `H_review` 时，逐项核对以下实质要点：

### `T-B1`：`AgreeRefutesClosedCert`（10 绑定器跨核桥）
- [ ] 对照 [`Observation.lean`](../../../../formal/Dao/Core/Kernel/Observation.lean)（`agreeRefutesClosedCert`）与 [`AgreeRefutesClosedCert.lean`](../../../../wen/bridges/AgreeRefutesClosedCert.lean)（`DaoStatement`），核实 10 个望远镜参数是否真实存在、且首分支未用 `hYes` 的依赖锥缺口在 [`targets.py`](targets.py) 中未靠硬编码绕过；
- [ ] 核对 `T-B1-neg-higher-order-ast` 与 `M-4-neg-unused-hNo` 是否真由 `parse_restricted_obligs` / `extract_obligs_from_lean` 拦截；
- [ ] 核对 `OpenSlot` 7 元组 `BindingId` 字段（`target_ref`、`window`、`slot_role`、`domain_tag`、`unit`、`source_doc`、`slot_ty`）与 [`d_ledger.py`](d_ledger.py) 回执严格匹配。

### `T-B2`：`BayTraj` vs `FisheryParams`（多季渔业与雪蟹口径边界）
- [ ] 对照 [`MultiSeasonRegen.lean`](../../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean)（`FisheryParams`、`BayTraj`、`multiSeasonSustainabilityIff`、`bayMultiSeasonConservation`），确认开放轨迹外源补充 `cumRegen = 0` 前提被显式绑定，而非隐含假定；
- [ ] 核对 `floor > 0`（封堵 `floor = 0` 空真）、`season_harvest` 时间窗 `2018-2021` 与单位 `million_lbs` 一致性；
- [ ] 核对 `actualInD`（`tb2_actual_in_d`）确实要求独立且 `PreReg < Receipt` 的现态实测回执（对照 `M-6-neg-actualInD-narrow`、`M-7-neg-unit-mismatch`）。

### `T-B3`：有限 `Handoff.Channel`（主动扰动探针与测后恢复）
- [ ] 对照 [`Handoff.lean`](../../../../formal/Dao/Core/Kernel/Handoff.lean)（`after`）与 [`TimelyObservation.lean`](../../../../formal/Dao/Alignment/Theory/TimelyObservation.lean)（`ProbeSpec`、`TimelyOK`、`handoffPostCheckbIff`），确认探针消耗存量（`5 -> 4`）被 `tb3_post_stock` 显式检查而非沿用探前 `s' = s`；
- [ ] 确认分支绝境（`o2` 无恢复动作）在探前即被 `all_branches_recoverable == True` 阻断；
- [ ] 确认空像报告 `B'_o = empty` 触发 `Reopened(Refuted)` 而非放行或误判为单纯物理证伪；
- [ ] 确认 `depEdges` 上的 `WallTaint` 传播（`M-8-neg-walltaint-refute`）与 `antiCircularity`（`M-5-neg-depdag-cycle`）真实生效。

### 通用反捷径检查
- [ ] 确认 [`d_phi.py`](d_phi.py) 与 [`targets.py`](targets.py) 无任何特判分支或硬编码 `case_id`；
- [ ] 确认 `D-Ledger` 未被刻意削弱（完整执行 Lean 存在性、强类型回执、`PreReg < Receipt`、`ExecNorm`、制动检查）。

---

## 五、实地计时 JSON 模板与 CLI 结算命令

完成真实人工计时后，将实际正整数分钟填入如下 JSON（替换 `<...>` 占位符，**勿保留 `0` 或未填字符串**）：

```json
{
  "schema_version": "m_audit_timing_v1",
  "phi_timing_mode": "total",
  "recorded_utc": "<YYYY-MM-DDTHH:MM:SSZ>",
  "engine": {
    "d_ledger": {
      "h_author_minutes": 0,
      "h_review_minutes": 0,
      "author_id": "<ledger_engine_author>",
      "reviewer_id": "<ledger_engine_reviewer>"
    },
    "d_phi": {
      "h_author_minutes": 0,
      "h_review_minutes": 0,
      "author_id": "<phi_engine_author>",
      "reviewer_id": "<phi_engine_reviewer>"
    }
  },
  "targets": {
    "T-B1": {
      "d_ledger": {
        "h_author_minutes": "<positive_int>",
        "h_review_minutes": "<positive_int>",
        "author_id": "<author_id>",
        "reviewer_id": "<independent_reviewer_id>"
      },
      "d_phi": {
        "h_author_minutes": "<positive_int>",
        "h_review_minutes": "<positive_int>",
        "author_id": "<author_id>",
        "reviewer_id": "<independent_reviewer_id>"
      }
    },
    "T-B2": {
      "d_ledger": {
        "h_author_minutes": "<positive_int>",
        "h_review_minutes": "<positive_int>",
        "author_id": "<author_id>",
        "reviewer_id": "<independent_reviewer_id>"
      },
      "d_phi": {
        "h_author_minutes": "<positive_int>",
        "h_review_minutes": "<positive_int>",
        "author_id": "<author_id>",
        "reviewer_id": "<independent_reviewer_id>"
      }
    },
    "T-B3": {
      "d_ledger": {
        "h_author_minutes": "<positive_int>",
        "h_review_minutes": "<positive_int>",
        "author_id": "<author_id>",
        "reviewer_id": "<independent_reviewer_id>"
      },
      "d_phi": {
        "h_author_minutes": "<positive_int>",
        "h_review_minutes": "<positive_int>",
        "author_id": "<author_id>",
        "reviewer_id": "<independent_reviewer_id>"
      }
    }
  }
}
```

> **说明：** `targets.T-B1..T-B3` 中每项 `h_author_minutes` 与 `h_review_minutes` 必须为严格正整数（`> 0`）；`engine` 若未单列计时可整体省略（或填 `0` 仅当已并入各靶标计时时），若填写则 `d_ledger` 与 `d_phi` 的 `h_author_minutes + h_review_minutes` 须如实记录。

运行确定性结算脚本：

```bash
python3 -B -O /Users/ren/theories/docs/design/nature-of-wen/exp_b/record_m_audit.py \
  --timing /path/to/real_human_timing.json
```

执行内置代数边界自检（不写入任何伪造计时）：

```bash
python3 -B -O /Users/ren/theories/docs/design/nature-of-wen/exp_b/record_m_audit.py --self-test
```
