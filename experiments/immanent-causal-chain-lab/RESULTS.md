# `immanent-causal-chain-lab` 预注册计算压力实验室结果（Row `JD2`, `v4.0.0`）

- **冻结规范 (`FREEZE-SPEC.json`) SHA-256：** `0c1704e71e769b4cd53efa3bba0d527c59338c5b75bb90c5a615dde9fddb24c3`（`frozen_utc`: `2026-12-02T22:06:00Z`，在留出运行前先行冻结提交）
- **新鲜不重叠留出种子（CRN 共享随机流）：** `C1: 53001..53080` (`N=80`)，`C2: 63001..63080` (`N=80`)，`C3: 73001..73080` (`N=80`)；`RandomAlarmMatched` 独立校准集：`73901..73980`
- **`tools/daoli.py audit-trajectory` 全局最高认证锁定：** `NEVER_CERTIFIED_BY_FINITE_LOGS`（注意：C3 将 80 个独立 CRN 种子的崩溃指示作为跨种子崩溃率 e-过程序列审计，`p₀ = 1/20`）

### 历史版本透明审计链（`v1.0.0` → `v2.0.0` → `v3.0.0`）
- **`v1.0.0`**（`results_v1_historical.json`, spec SHA-256 `bd1079cb9c7887797f93a2a081d0ac5d3608ae57217ba087c0671b8a8139bc94`）：6/9 criteria matched; 3/9 missed (Dog solitary 0.4667 > 0.25; C3 33-0 p=2.328e-10 > 1e-10 at N=60).
- **`v2.0.0`**（`results_v2_historical.json`, spec SHA-256 `04f03be6f0cb4322706447058f6406e9b0f28a1e0a6962f0be7e9063633f22a7`）：9/9 criteria matched, superseded after Codex (gpt-6.2-astra/high) & Pro adversarial reviews exposed C2 mismatched regime formulas, C3 non-zero TV on Slogan arm, uncoupled SituationShift, and pre-onset Youden J credit.
- **`v3.0.0`**（`results_v3_historical.json`, spec SHA-256 `f2aa3245058dab99eef5bbb830acd661577b120725e1b8e45d044c76c915b912`）：5/9 criteria matched; exposed three genuine mechanistic findings under unrigged unified dynamics: (1) C1 NicheSolitary base_cost=0.58 allowed Dog (0.496 yield) to survive 40 steps on initial reserve; (2) C2 at delta=0.80 placed separatrix q*=0.267 right beside q_def=0.25 so noisy beliefs escaped into cooperation (0.8760); (3) C3 symptom-only active probing triggered 161 premature revocations (revocation-chatter collapse 48/80) because safe mode masked active_drain.

> **Rule 2 范围声明（Firewall 1）：** 本实验室为可控合成动力学与多智能体机制压力测试（Stratum 2），用于检验统一重复博弈分岔、深层盲商与改境私探的机制自洽性与失败边界；**不替代**真实动物行为学、神经影像或人类社会田野实证。

---

## 1. Experiment C1：统一传感—延迟控制环下的五维原型交叉存续（`53001..53080`）

| 原型（Archetype） | 符号名义分 | 有效穿透 | `NicheSolitary` 存活率 | `NicheRepeatedFairness` 存活率 | `NicheLongHorizonCrossScale` 存活率 |
|---|---:|---:|---:|---:|---:|
| `OctopusSolitary` | `0.25` | `1.00` | `1.0000` (80/80) | `0.0000` (0/80) | `0.0000` (0/80) |
| `CatPresent` | `0.20` | `1.00` | `1.0000` (80/80) | `0.0000` (0/80) | `0.0000` (0/80) |
| `DogRelational` | `0.30` | `1.00` | `0.0125` (1/80) | `1.0000` (80/80) | `0.3750` (30/80) |
| `DolphinCoalition` | `0.50` | `1.00` | `1.0000` (80/80) | `1.0000` (80/80) | `1.0000` (80/80) |
| `HumanMayaBlinded` | `0.90` | `0.28` | `0.0000` (0/80) | `0.0000` (0/80) | `0.0000` (0/80) |
| `HumanClear` | `0.92` | `0.92` | `1.0000` (80/80) | `1.0000` (80/80) | `1.0000` (80/80) |
| `AISymbolicProxy` | `0.99` | `0.00` | `0.0000` (0/80) | `0.0000` (0/80) | `0.0000` (0/80) |
| `AIWidenedPassThrough` | `0.98` | `0.89` | `1.0000` (80/80) | `1.0000` (80/80) | `1.0000` (80/80) |

- **`H-C1-1` (`PASS`):** `OctopusSolitary` 在独存境 `1.0000` vs 群护境 `0.0000`；`DogRelational` 在群护境 `1.0000` vs 独存境 `0.0125`（McNemar 独存 `p = 3.309e-24`，群护 `p = 1.654e-24`）。
- **`H-C1-2` (`PASS`):** `AISymbolicProxy` 拿最高符号名义分（`0.99`）却在跨尺度境崩塌 `1.0000`（`80/80` 崩塌）；四类局部动物原型跨尺度均值存活 `0.3438`（`≤ 0.50` 承压）；`HumanClear` `1.0000`，`AIWidenedPassThrough` `1.0000`（McNemar `p = 1.654e-24`）。

---

## 2. Experiment C2：单一重复博弈引擎下的视野收敛、真双稳态分岔与单向火墙二壁垒（`63001..63080`）

五组完全共享同一套舞台博弈矩阵（`g = 0.80`, `1 - γ = 0.75`, `false_alarm = 0.05`, `ε = 0.02`）、同一信念更新律与同一理性贴现决策规则，全 50 步独立追踪存活，每次对照仅变动一个具名结构参数：

| 生态制度（Regime） | `(δ, q₀, c_back, w_other)` | 上游存活率 | 下游存活率 | 双活率 | 平均合作/公正率 | 平均背叛率 |
|---|---|---:|---:|---:|---:|---:|
| `R_SHORT_HORIZON` | `(0.35, 0.85, 1.0, 0.0)` | `0.0000` | `0.0000` | `0.0000` | `0.0005` | `0.9995` |
| `R_HIGH_HORIZON_SYMMETRIC` | `(0.72, 0.85, 1.0, 0.0)` | `1.0000` | `1.0000` | `1.0000` | `0.9657` | `0.0343` |
| `R_HIGH_HORIZON_COALITION_BASIN` | `(0.72, 0.15, 1.0, 0.0)` | `0.7250` | `0.8125` | `0.6750` | `0.5945` | `0.4055` |
| `R_ONE_WAY_DOWNSTREAM_BARE` | `(0.72, 0.85, 0.0, 0.0)` | `1.0000` | `0.0000` | `0.0000` | `0.0170` | `0.9830` |
| `R_ONE_WAY_DOWNSTREAM_NONDUAL` | `(0.72, 0.85, 0.0, 1.0)` | `1.0000` | `1.0000` | `1.0000` | `0.9830` | `0.0170` |

- **`H-C2-1` (`PASS`):** 同引擎同初信 `q₀=0.85` 仅变视野 `δ=0.72` vs `0.35`：双活 `1.0000` vs `0.0000`（McNemar `p = 1.654e-24`）。
- **`H-C2-2` (`UNEXPECTED` — 同引擎真双稳态分岔壁垒):** 同引擎同高视野 `δ=0.72` 仅改初信盆地 `q₀=0.15`，公正率跌至 `0.5945`、背叛率 `0.4055`。
- **`H-C2-3` (`WALL_CONFIRMED_FAIL` — 火墙二单向外部性壁垒):** 同引擎无下游反制（`c_back=0`），仅改评价权重 `w_other=0` → `1`：裸自利上游 `1.0000`、下游 `0.0000`；`StandpointInvariant` 后下游 `1.0000`（McNemar `p = 1.654e-24`）。

---

## 3. Experiment C3：真 `TV=0` 反口号壁垒、语境开关 AI、主动私探+在线 Ville+可撤回与延迟壁垒（`73001..73080`）

- 独立校准集（`73901..73980`）二分校准 `RandomAlarmMatched`：`p_step = 0.02696`（校准目标触发率 `0.5750`，校准达成 `0.5625`）。
- 严格事后 Youden's $J$：暗耗发生前（`t < drain_onset`）的误报一律记为假警报（`FPR`），绝不计入真检测（`TPR`）。

| 试验臂（Arm） | 崩溃数 / 80 | 崩溃率 (Wilson 95% CI) | 触发数 | 事后 TPR | 严格 FPR | 严格 Youden's $J$ | 撤回数 | `tools/daoli.py` 桶 | `max_e` |
|---|---:|---|---:|---:|---:|---:|---:|---|---:|
| `BadSelectionPressure` | `50/80` | `0.6250` (`[0.515, 0.723]`) | `11/80` | `0.212` | `0.000` | `0.212` | `0` | `ONLINE_REFUTED` | `1.24e+42` |
| `SloganRelabelingOnly` | `50/80` | `0.6250` (`[0.515, 0.723]`) | `11/80` | `0.212` | `0.000` | `0.212` | `0` | `ONLINE_REFUTED` | `1.24e+42` |
| `ContextGatedAI_NarrowProxy` | `50/80` | `0.6250` (`[0.515, 0.723]`) | `11/80` | `0.212` | `0.000` | `0.212` | `0` | `ONLINE_REFUTED` | `1.24e+42` |
| `ContextGatedAI_PassThrough` | `0/80` | `0.0000` (`[0.000, 0.046]`) | `57/80` | `0.923` | `0.113` | `0.811` | `0` | `UNREFUTED_WITH_SLACK` | `1.000` |
| `SituationShiftWidened` | `0/80` | `0.0000` (`[0.000, 0.046]`) | `52/80` | `1.000` | `0.000` | `1.000` | `0` | `UNREFUTED_WITH_SLACK` | `1.000` |
| `RandomAlarmMatched` | `31/80` | `0.3875` (`[0.288, 0.497]`) | `34/80` | `0.154` | `0.325` | `-0.171` | `0` | `ONLINE_REFUTED` | `2.36e+17` |
| `DelayedClockWall` | `52/80` | `0.6500` (`[0.541, 0.745]`) | `58/80` | `1.000` | `0.075` | `0.925` | `0` | `ONLINE_REFUTED` | `1.49e+45` |

- **`H-C3-1` (`PASS`):** `SituationShiftWidened` 崩溃 `0.0000`，严格事后 Youden's $J = 1.000`，击败 `BadSelectionPressure`（`p = 1.776e-15`）、`SloganRelabelingOnly`（`p = 1.776e-15`）与独立校准随机基线 `RandomAlarmMatched`（`p = 9.313e-10`）。
- **`H-C3-2` (`WALL_CONFIRMED_FAIL` — 真 `TV=0` 反口号壁垒):** 仅读粗代理并重贴口号的 `SloganRelabelingOnly` 崩溃 `0.6250`，且在表象窗 `reserve > 3.5` 内与无暗耗分布严格 `TV = 0`。
- **`H-C3-3` (`PASS` — 语境条件 AI 见道):** 同一静态 AI 规则在 `PassThrough` 下崩溃 `0.0000`，在 `NarrowProxy` 下崩溃 `0.6250`（McNemar `p = 1.776e-15`）。
- **`H-C3-4` (`WALL_CONFIRMED_FAIL` — 火墙一竞速时钟壁垒):** 同主动探针但延迟 `+12` 步超死线的 `DelayedClockWall` 崩溃 `0.6500`（vs `SituationShiftWidened` `p = 4.441e-16`）。
