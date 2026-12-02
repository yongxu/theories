# EL1 预注册计算压力实验室结果（`experiments/evolutionary-liangzhi-lab`）

- **冻结规范（`FREEZE-SPEC.json`）已校验**：`True`
- **E3 留出种子**：`30001..30060`（`N = 60`）
- **E4 留出种子**：`40001..40060`（`N = 60`）

## 1. Experiment E3：多尺度演化模拟（`H1` vs. `H2`）

| 生态制度（Regime） | `TribalGated` 末期占比 | `OpenResonant` 末期占比 | `FreeRider` 末期占比 | 末期均值储备 | 全程零跌破比例 | 末期健康比例 (`R > 2.0`) |
|---|---:|---:|---:|---:|---:|---:|
| `R_LOCAL` | `0.9792` | `0.0021` | `0.0187` | `12.00` | `60/60` (`1.000`) | `60/60` (`1.000`) |
| `R_SLOW_COUPLED` | `0.0521` | `0.9118` | `0.0361` | `16.50` | `14/60` (`0.233`) | `55/60` (`0.917`) |
| `R_HIGH_GATE_COST` | `0.0021` | `0.9778` | `0.0201` | `12.00` | `60/60` (`1.000`) | `60/60` (`1.000`) |
| `R_PARASITE_FLOOD` | `0.5667` | `0.0014` | `0.4319` | `0.00` | `0/60` (`0.000`) | `0/60` (`0.000`) |

### E3 预注册假设裁决
- **`H-E3-1` (`PASS`):** `R_LOCAL` 下 `TribalGated` 占比 `0.9792` vs. `OpenResonant` `0.0021`。
- **`H-E3-2` (`PASS`):** `R_SLOW_COUPLED` 下 `OpenResonant` 占比 `0.9118` vs. `R_LOCAL`（配对符号检验 `56W/0L/4T`, `p = 1.388e-17`）；末期健康率 `0.917` vs. `R_PARASITE_FLOOD` `0.000`。
- **`H-E3-3` (`PASS`):** `R_HIGH_GATE_COST` 下 `OpenResonant` 占比 `0.9778`（配对 `59W/0L/1T`, `p = 1.735e-18`）。
- **`H-E3-4` (`PASS`):** `R_PARASITE_FLOOD` 下无底线 `NaiveOpen` 占比跌至 `0.0014`（`< 0.10` 边界墙）。

## 2. Experiment E4：自我致盲 *Maya* 压力实验与同频随机对照

| 试验臂（Arm） | 崩溃数 / 总数 | 崩溃率 (Wilson 95% CI) | 触发率 | TPR | FPR | Youden's $J$ | 末期平均储备 | 末期平均穿透权重 |
|---|---:|---|---:|---:|---:|---:|---:|---:|
| `SelfBlindingNarrative` | `35/60` | `0.5833` (`[0.457, 0.699]`) | `0.1833` | `0.171` | `0.200` | `-0.029` | `6.41` | `0.0280` |
| `PassThroughUnblocked` | `0/60` | `0.0000` (`[0.000, 0.060]`) | `0.6167` | `1.000` | `0.080` | `0.920` | `12.70` | `1.0000` |
| `RandomAlarmMatched` | `20/60` | `0.3333` (`[0.227, 0.459]`) | `0.5333` | `0.514` | `0.560` | `-0.046` | `10.37` | `1.0000` |
| `DelayedBlindWall` | `35/60` | `0.5833` (`[0.457, 0.699]`) | `0.3500` | `0.514` | `0.120` | `0.394` | `6.42` | `1.0000` |

### E4 预注册假设裁决
- **`H-E4-1` (`PASS`):** `PassThroughUnblocked` vs. `SelfBlindingNarrative`（McNemar 不一致对 `35–0`, `p = 2.910e-11`），vs. `RandomAlarmMatched`（每步触发概率 `0.0210`，不一致对 `20–0`, `p = 9.537e-07`）；Youden's $J$ = `0.920` vs. 随机对照 `-0.046`。
- **`H-E4-2` (`PASS`):** 在暗耗轨迹上（`n = 35`），原始体感警报领先宏观代理下跌中位数为 `13.0` 步（`>=3` 步 `35/35`, `p = 2.910e-11`）。
- **`H-E4-3` (`FAIL`):** 延迟竞速墙 `DelayedBlindWall` 崩溃率 `0.5833`（vs. `PassThroughUnblocked` 不一致对 `35–0`, `p = 2.910e-11`）。

> **Rule 2 范围说明：** 本实验室为可控合成动力学压力测试（Stratum 2 计算验证），严格证明上述形式机制在对应动力学下可复现并接受同频随机对照与 Youden's $J$ 审计，不替代人类发展心理学或神经影像实验（Paper 7 §6 `E1`/`E2`）。

---

## Post-Review Audit Errata (2026-12-03)

Following independent two-family adversarial peer review (OpenAI Codex `cx -m astra` and read-only `research` subagent `pro`), all frozen code (`sim_e3.py`, `sim_e4.py`, `run_lab.py`, `PROTOCOL.md`, `FREEZE-SPEC.json`) and raw single-shot held-out outputs (`results.json`, `trajectory_audit_spec.json`, `daoli_audit.json`) remain **strictly unmodified**. The following four scope boundaries and implementation errata are appended verbatim:

1. **Withdrawn One-Sided Ville Anytime Guarantee for Frozen `E4` (`sim_e4.py`):**
   - In frozen `sim_e4.py:25–34`, `_kt_jeffreys_evalue` divides an **unclamped two-sided** Krichevsky–Trofimov beta-mixture likelihood by $p_0 = 0.16$ without enforcing the one-sided lower clamp $\hat{p}_t \ge p_0$ required by Lean's `kt_jeffreys_eprocess_anytime_valid` (`VilleSupermartingale.lean:689–711`).
   - Counterexample: under an allowed composite-null trajectory $p = 0$ (all observations `0`), the frozen statistic crosses threshold `20` with certainty (`22.456 > 20` after `31` zeros within E4's 40-step horizon).
   - **Reclassification:** Frozen `PassThroughUnblocked` (`0/60` collapses, `J = 0.920`, `FPR = 0.080` across the `25` benign cohort seeds) is preserved verbatim as an **empirical two-sided KT-ratio detector**; its one-sided Ville anytime-valid claim is withdrawn. Any $\hat{p}_t \ge p_0$ corrected one-sided Ville detector belongs to a separate future pre-registered run.
2. **Post-Run Schema Adapter Provenance (`trajectory_audit_spec.json` & `daoli_audit.json`):**
   - Frozen `run_lab.py:277–304` emits an incompatible 3-stream draft JSON schema and does not invoke `tools/daoli.py` directly (`run_lab.py:384–390`).
   - Archived `trajectory_audit_spec.json` was adapted post-run by extracting all `4` held-out arm collapse-flag Boolean vectors (`40001..40060`) verbatim from frozen `results.json` plus supplying a literal `indistinguishable_tv: 0.0` blind-spot entry, then evaluated via `tools/daoli.py audit-trajectory`. Consequently, `daoli_audit.json` indices `"collapsed_at": 5` and `"refuted_at": 10` represent **across-seed cohort indices (`40001..40060`)**, not within-episode timesteps.
3. **`E3` Construct Scope & Multi-Parameter Regime Confound (`sim_e3.py`):**
   - `OpenResonant` in `sim_e3.py` models **group-blind conditional reciprocity (Tit-for-Tat)**, not human cognitive resonance or Wang Yangming's `仁`.
   - `R_SLOW_COUPLED` simultaneously varies three parameters relative to `R_LOCAL` (`lambda_slow`: `0 -> 0.90`, `rounds_out`: `1 -> 5`, `c_gate`: `0.02 -> 0.06`), and `R_HIGH_GATE_COST` also changes `rounds_out` (`1 -> 5`); thus `E3` (`4/4 PASS`) establishes a **multi-parameter regime contrast** without isolating `lambda_slow` alone. Note also that `60/60` reserve survival in `lambda_slow = 0` arms is trivial by model definition (no reserve deduction occurs), and in the Table 1 `R_PARASITE_FLOOD` row, the `OpenResonant` column records the `NaiveOpen` unguarded share (`0.0014`).
4. **`E4` Pooled Hazard Matching, Onset-Conditioned Lead Time, and Zero FA Cost (`sim_e4.py`, `run_lab.py`):**
   - `RandomAlarmMatched` fits a single pooled constant hazard (`0.0210`) over `PassThroughUnblocked` triggers divided by at-risk steps (`32/60` realized random triggers vs. `37/60` realized pass-through triggers; `8` random triggers preceded shock onset, while all `18` delayed-arm draining triggers occurred at or after collapse).
   - Reported median lead time (`13.0` steps, `35/35`) measures first raw threshold crossing after known shock onset in `SelfBlindingNarrative` trajectories (diagnostic offset, not an operational deployment stopping time).
   - Entering `safe_mode` incurs zero utility/headroom penalty on benign runs in frozen `sim_e4.py:91–98`; Youden's $J$ (`0.920` vs. `-0.046`) is what separates `PassThroughUnblocked` from blind `t = 0` throttling. Frozen pre-registered failure `H-E4-3 FAIL` (`35/60 = 0.5833 < 0.60`, despite `35/35` draining runs collapsing) remains preserved verbatim.
