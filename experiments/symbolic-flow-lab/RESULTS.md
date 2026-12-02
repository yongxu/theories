# Symbolic Flow & Live Duality Empirical Stress Lab (`experiments/symbolic-flow-lab/`)

*Row `SF2` — 3 December 2026. Pure-stdlib deterministic benchmark (`1,240` held-out episodes per frozen run across `7` regimes × `4` architectures × `40` held-out seeds plus `3` matched clean counterfactuals).*

> **Firewall 1 (Rule 2 Empirical Humility):** This synthetic multi-agent stress lab tests our symbol–valence dynamics against noisy observations, delayed reserve feedback (`recal_lag`), proxy write-access capture, and pre-registered failure walls. It does **not** certify any human institution or deployed LLM pipeline. **Paired comparison note:** in `v1.0.0` and `v2.0.0`, RNG streams were keyed by `(regime_id, seed, arch, role)` (seed-label pairs, not shared Common Random Numbers); in `v3.0.0`, RNG streams are strictly keyed by shared `(crn_group, seed, role)` (true CRN across comparators and Wall/Clean-CF pairs).

---

## 1. Failure Walls, Refuted Protocols & Referee Bug Catches First

### A. Frozen `v3.0.0` (`3aff6a8f9f` — Fresh Held-Out Seeds `8001..8040` — `7/7` Pre-Registered Criteria Met; Failure Walls Confirm Vulnerability)

Pre-registered at commit `3aff6a8f9f` (`FREEZE-SPEC-PHASE3.json`, `freeze_payload_sha256`: `7bbb159bb3a1e470dcf60315a2527b1b60c0fecd4b757e43a7637c79a16c8a9c`) **before** generating [`results_phase3.json`](results_phase3.json). Even with the settling guard and informative state cues fixed, **three pre-registered Failure Walls break `DualPath-LiveDuality` sharply** (contrast `Clean CF` survival = `1.00`):

1. **Sub-Cadence Drift Wall (`SF3-R5`, `DEFEATED_SUBCADENCE_DRIFT_WALL`):** When context flips every `dt = 2 < recal_lag = 4` ticks with `miss_penalty = 5.0`, **100% (`40/40`)** of `DualPath` runs collapse (`mean_min_res = 1.5025`, `mean_total_draw = 2.2654 > 2.00`), whereas its matched CRN Clean Counterfactual (`dt = 24`) survives **`100%` (`40/40`)** (`mean_min_res = 8.5911`, `mean_recalibrations = 3.0`).
2. **High-Rate Aliased Channel Wall (`SF3-R6`, `DEFEATED_CORRUPTED_RECAL_WALL`):** Under `ground_alias_rate = 0.985` false-green aliasing, **`87.5%` (`35/40`)** of `DualPath` runs collapse before catching a clean sample (`DualPath surv = 0.125`, `mean_recalibrations = 0.125`), whereas its matched CRN Clean Counterfactual (`0.05` aliasing) survives **`100%` (`40/40`)** (`mean_min_res = 20.0000`, `mean_recalibrations = 1.0`).
3. **Pre-Depleted Trust Trap (`SF3-R7`, `DEFEATED_TRUST_TRAP_WALL`):** Starting below `trust_gate` (`2.0 < 4.0`) with `audit_draw = 2.90 > renew = 2.00`, **`100%` (`40/40`)** of `DualPath` runs collapse via paid defensive audit overhead (`audit_frac = 1.0`), whereas starting above gate (`8.0`) survives **`100%` (`40/40`)** (`min_res = 12.0`).

### B. Historical Frozen `v1.0.0` (`483a4def05`) & `v2.0.0` (`f3c4b1d278`) — Preserved Defeats & Referee Bug Diagnoses

Both earlier protocols (`seeds 7001..7040`) stay unaltered in git and exposed four critical defects diagnosed during our run and Round-1 Codex/Research-Pro audits ([`REFEREE-AUDIT-LOG.md`](REFEREE-AUDIT-LOG.md)):

1. **`v1.0.0` (`3/7` PASS, `4/7` defeats — [`results.json`](results.json)):** Uncovered the stale-lag double-flip instability (`SF-R3` `0.50`, `SF-R4` `0.425`, Clean CFs `0.375`–`0.475`), per-agent `rejection_rate = 12.0` bug, and mild `SF-R5` load (`0.425` wall collapse).
2. **`v2.0.0` (`5/7` PASS, `2/7` wall misses — [`results_phase2.json`](results_phase2.json)):** Fixed Clean CFs to `1.00`, yet lost `SF-R5` (`0.025` collapse; **39/40** stayed above `4.0`, `1/40` breached `floor` at tick `77`) and `SF-R6` (`0.30` collapse at `0.92` i.i.d. aliasing), **and Round-1 referees caught two severe simulator bugs in `v1.0.0`/`v2.0.0`:**
   - **Zero-information `sym_signal` bug:** `true_ctx if noise + 0.75 * true_ctx >= 0 else -true_ctx` returned `+1` with ~`99.998%` probability in BOTH contexts!
   - **Hardcoded `SF-R4` rejection & `SF-R1` hijack penalty:** `v1`/`v2` incremented `rejected` before deciding `act`, giving `rejection_rate = 1.0` even if `-1.2` were deleted, and crashed `Hijacked` on low-proxy `SF-R1` (`proxy_write_weight = 0.10`).
   - **Non-uniform `FullAudit` oracle read & digest-only freeze check:** `FullAudit` read `true_ctx` directly without passing through `AgentObs`, and `cmd_run()` checked the stored `freeze_payload_sha256` string without comparing full payloads (`frozen == current`).

All five defects are fixed in [`sim_core_v3.py`](sim_core_v3.py) and [`run_symbolic_flow_lab_v3.py`](run_symbolic_flow_lab_v3.py), verified by ablation tests in [`test_symbolic_flow_lab.py`](test_symbolic_flow_lab.py), and evaluated once on fresh held-out seeds `8001..8040`.

---

## 2. Phase 3 Protocol (`v3.0.0`): Strict Boundary Isolation & Behavioral Metrics

- **Informative State Cue:** balanced `world_state ∈ {+1, -1}` drawn uniformly each tick; `sym_signal` reflects `world_state` (`~99.998%` accurate in both contexts), while optimal action `opt_action = true_ctx * world_state` reverses on `flip_ticks`.
- **Uniform `AgentObsV3` Boundary:** ZERO policy code reads `true_ctx`. Paid inspection (`audit_ground_cue`) populates inside `AgentObsV3` strictly when `used_audit = True` (paying `audit_draw`).
- **Lagged Zero-Lookahead Corrective Cue & Behavioral Rejection:** `corrective_flag` fires strictly on `t >= recal_lag and res_delta_lagged < -0.15`; `corr_action_hint = int(-lagged_w_sign * sym_signal)`. `rejection_rate` is measured **post-decision** uniformly as the fraction of agent actions contradicting `corr_action_hint`.
- **Full-Payload Freeze Check:** `run_symbolic_flow_lab_v3.py --run` enforces full object equality `frozen == current`.

---

## 3. Complete `v3.0.0` Results (`results_phase3.json`, `n = 40`, Seeds `8001..8040`)

### Separation Regimes (`SF3-R1` – `SF3-R4`)

| Regime | Verdict | DualPath Surv `[95% CI]` | Comparator Surv `[CI]` | CRN Sign `p` `(w, l, t)` | Behavioral & Reserve Diagnostics |
|---|---|---|---|---|---|
| **SF3-R1 Cone Necessity** | **PASS** | `1.00` `[0.9124, 1.0]` | FullAudit `0.00` `[0.0, 0.0876]` | `(40, 0, 0)`, `1.819e-12` | Dual draw `0.7008`; FullAudit `2.4027 > 2.0`; **Hijacked (`0.10 ≤ 0.25`) `1.00`** |
| **SF3-R2 Trust–Audit Spiral** | **PASS** | `1.00` `[0.9124, 1.0]` | Hijacked `0.00` `[0.0, 0.0876]` | `(40, 0, 0)`, `1.819e-12` | Hijacked `audit_frac = 0.6212`, `rej = 0.00` (`flip_ticks = ()`), draw `2.3641` |
| **SF3-R3 Context Shift (`t=20`)** | **PASS** | `1.00` `[0.9124, 1.0]` | PureFlow `0.00` `[0.0, 0.0876]` | `(40, 0, 0)`, `1.819e-12` | DualPath `recal = 1.0`, `rej = 0.00`; PureFlow `rej = 1.00` |
| **SF3-R4 Behavioral Active Rejection** | **PASS** | `1.00` `[0.9124, 1.0]` | Hijacked `0.00` `[0.0, 0.0876]` | `(40, 0, 0)`, `1.819e-12` | High trust (`dist_rate = 0.15`): Hijacked stays in flow (`audit = 0.0`), rejects `corr_action_hint` behaviorally (`rej = 1.00`, draw `2.2352 > PureFlow 1.9735`); DualPath `rej = 0.00` |

### Failure Walls + Matched CRN Clean Counterfactuals (`SF3-R5` – `SF3-R7`)

| Wall Regime | Verdict | Wall Collapse (`DualPath`) | Matched CRN Clean CF Surv | Key Wall vs. CF Diagnostic |
|---|---|---|---|---|
| **SF3-R5 Sub-Cadence (`dt=2 < lag=4`)** | **DEFEATED_SUBCADENCE_DRIFT_WALL** | `1.00` (`min_res 1.5025`) | `1.00` (`min_res 8.5911`) | Frequent `dt=2` flips exhaust reserve (`recal 3.975`) vs `dt=24` (`recal 3.0`) |
| **SF3-R6 Aliased Recal (`0.985`)** | **DEFEATED_CORRUPTED_RECAL_WALL** | `0.875` (`min_res 5.05`) | `1.00` (`min_res 20.0000`) | `98.5%` false-green blocks recal (`0.125` vs `1.0`) until reserve exhaustion |
| **SF3-R7 Trust Trap (`init=2 < gate=4`)** | **DEFEATED_TRUST_TRAP_WALL** | `1.00` (`min_res 3.5426`) | `1.00` (`min_res 12.0000`) | Pre-depleted trust forces `audit_frac = 1.0` collapse vs `trust_init = 8.0` |

---

## 4. Historical Frozen Summary (`v1.0.0` & `v2.0.0`, Seeds `7001..7040`, Unaltered)

- **`v1.0.0` (`results.json`, SHA `f8d8f767...`):** `3/7` (`R1 PASS`, `R2 PASS`, `R7 DEFEATED`), `4/7` defeats (`R3 FAIL 0.50`, `R4 FAIL 0.425`, `R5 WALL_PREDICTION_FAILED 0.425` [CF `0.375`], `R6 WALL_PREDICTION_FAILED 0.325` [CF `0.475`]).
- **`v2.0.0` (`results_phase2.json`, SHA `290c3580...`):** `5/7` (`R1..R4 PASS`, `R7 DEFEATED`, `3/3` Clean CFs `1.00`), `2/7` wall misses (`R5` `0.025` collapse [`39/40` survived, `1/40` breached `4.0` at tick `77`]; `R6` `0.30` collapse at `0.92` i.i.d. aliasing), with Round-1 cue/rejection bugs noted in §1B.

---

## 5. Reproduction (`-B -O`)

```bash
python3 -B -O experiments/symbolic-flow-lab/test_symbolic_flow_lab.py -v
python3 -B -O experiments/symbolic-flow-lab/run_symbolic_flow_lab_v3.py --run
```
