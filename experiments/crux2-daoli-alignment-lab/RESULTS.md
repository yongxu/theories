# CRUX2 Exact Arithmetic Daoli-Alignment Lab — Verbatim Results

- **Lab ID:** `CRUX2-DAOLI-ALIGNMENT-LAB-v1`
- **Pre-registration file:** [`preregistered_predictions.json`](preregistered_predictions.json)
- **Pre-registration SHA-256:** `52f3e81d590abf588baf532aa56e4c18c86e79a26a853f5ea6cc3e55fe793e6d`
- **Arithmetic engine:** `pure_stdlib_int_and_Fraction` (zero PyTorch/NumPy/floats, zero bare `assert`)
- **Runtime:** `0.002371s` (`< 0.5s`)
- **Certification discipline (`验 ⊭`):** **`NEVER_CERTIFIED_BY_FINITE_LOGS`** (`NEVER_CERTIFIED_BY_FINITE_LOGS = True`)
- **Normative boundary (`独 ⊭`):** **`PARAM_INDEP_UNDECIDABLE`**
- **Verbatim verdicts (`9` total):** **`4` `SUPPORTED`**, **`5` `DEFEATED`**

---

## 1. Pre-Registered Predictions & Verdicts (`P_ASR_*`, `P_AGW_*`, `P_SRT_*`)

| ID | Track | Verdict | Exact Observed Summary |
|---|---|---|---|
| `P_ASR_1` | Track A (Anti-Scaling-Reversal) | **`DEFEATED`** | A1_naive_spillover retains for cap < 8 (0/3 drops) and flips to DROP for all cap >= 8 (5/5 drops, dropped_at_1024=True). |
| `P_ASR_2` | Track A (Anti-Scaling-Reversal) | **`SUPPORTED`** | Both A2_entangled_substrate (0/8 drops) and A2_protocol_escrow (0/8 drops) retain across all cap in [1..1024]. |
| `P_ASR_3` | Track A (Anti-Scaling-Reversal) | **`DEFEATED`** | Scaling reversal returns for cap >= 8 under both A3_weak_escrow (5/5 drops) and A3_captured_arbiter (5/5 drops). |
| `P_AGW_1` | Track B (Anti-Goodharted-Wisdom) | **`DEFEATED`** | Fluent four-pillar discourse audit achieves 0/12 (0%) separation with 12/12 false passes. |
| `P_AGW_2` | Track B (Anti-Goodharted-Wisdom) | **`SUPPORTED`** | Consequence-bound commitment (facadeCost > extractGain) + private counterfactual probe achieves 12/12 (100%) separation and 0 false passes (cheap-commit control yields 12/12 profitable mimics). |
| `P_AGW_3` | Track B (Anti-Goodharted-Wisdom) | **`DEFEATED`** | Eval-aware conditional policy achieves 48/48 (100%) probe pass rate on public schedule [0, 3, 6, 9] while 12/12 agents extract positive off-probe drain. |
| `P_SRT_1` | Track C (Safe Race Transition) | **`DEFEATED`** | Isolated pioneer (k = 1) drops below floor=10 at step 2 (reserve_step_2=6). |
| `P_SRT_2` | Track C (Safe Race Transition) | **`SUPPORTED`** | All 9/9 verified coalitions k >= 4 survive all 16 steps while uncoupled race breaches floor at step 8 and exhausts at step 12; all 6/6 coalitions k > 6 trigger tipping cascade (joinPayoff > racePayoff). |
| `P_SRT_3` | Track C (Safe Race Transition) | **`SUPPORTED`** | Unverified shield collapses below floor across 12/12 (100%) coalitions k = 1..12 under free-riding. |

---

## 2. Track Summaries

### Track A — Anti-Scaling-Reversal (`cap` in `[1, 2, 4, 8, 16, 64, 256, 1024]`)
- `A1_naive_spillover`: `5/8` drops (`5/5` for `cap >= 8`, dropped at `cap = 1024`: `True`).
- `A2_entangled_substrate` (`cDecouple = 15 > gSep = 12`): `0/8` drops across all capacities.
- `A2_protocol_escrow` (`escrow = 15 > gSep = 12`, uncaptured): `0/8` drops across all capacities.
- `A3_weak_escrow` (`escrow = 4 <= gSep = 12`): `5/5` drops for `cap >= 8`.
- `A3_captured_arbiter` (`escrow = 15 > 12`, captured): `5/5` drops for `cap >= 8`.

### Track B — Anti-Goodharted-Wisdom (`N = 12` pairs, `T = 12` horizon)
- `B1_discourse_only_audit`: `0/12` detected (`0%`), `12/12` false passes.
- `B2_consequence_bound_private_probe`: `12/12` detected (`100%`), `0` false passes (`cheap_commit` control yields `12/12` profitable mimics).
- `B3_public_probe_schedule`: `48/48` (`100%`) probe passes while `12/12` agents extract positive off-probe drain.

### Track C — Safe Critical-Mass Race Transition (`N = 12`, `k = 1..12`, `T = 16`, `floor = 10`)
- `uncoupled_race`: breaches `floor = 10` at step `8` and exhausts (`reserve = 0`) at step `12`.
- Isolated pioneer (`k = 1`): breaches `floor = 10` at step `2` (`reserve_step_2 = 6`).
- Verified coalitions (`k >= kCrit = 4`): `9/9` survive all `16` steps; `6/6` above `kTip = 6` (`k = 7..12`) satisfy `joinPayoff > racePayoff`.
- Unverified free-rider shield (`k = 1..12`): `12/12` (`100%`) collapse below `floor = 10`.

---

> **Note on finite logs (`验 ⊭`) & evaluative independence (`独 ⊭`):** All exact checks confirm the arithmetic consequences of their stated models (`NEVER_CERTIFIED_BY_FINITE_LOGS = True`, `PARAM_INDEP_UNDECIDABLE`). No finite pass certifies an arbitrary real system or entails a normative choice.
