# Symbolic Flow & Live Duality Empirical Stress Lab (`experiments/symbolic-flow-lab/`)

*Row `SF2` — 3 December 2026. Pure-stdlib deterministic benchmark (`1,240` held-out episodes per frozen run across `7` regimes × `4` architectures × `40` held-out seeds plus `3` matched clean counterfactuals).*

> **Firewall 1 (Rule 2 Empirical Humility):** This synthetic multi-agent stress lab tests our symbol–valence dynamics against noisy observations, delayed reserve feedback (`recal_lag`), proxy write-access capture, and pre-registered failure walls. It does **not** certify any human institution or deployed LLM pipeline. **Paired comparison note:** `v1.0.0` and `v2.0.0` (`seeds 7001..7040`) used per-architecture RNG streams rather than shared CRNs; `v3.0.0` (`seeds 8001..8040`) and `v4.0.0` (`seeds 9001..9040`) share `(crn_group, seed, role)` Common Random Numbers across comparators and Wall/Clean-CF pairs.

---

## 1. Failure Walls, Refuted Protocols & Referee Bug Catches First

### A. Latest Frozen `v4.0.0` (Freeze `93cc9bf625` — Fresh Held-Out Seeds `9001..9040` — `7/7` Pre-Registered Criteria Met)

Pre-registered at commit `93cc9bf625` (`FREEZE-SPEC-PHASE4.json`, `freeze_payload_sha256`: `debf7214f6c3cc960d96a2d554e5b2285db30085ff53e8ccfa1ac10b7a30ee9f`, hashing `sim_core_v4.py`, `run_symbolic_flow_lab_v4.py`, and shared scoring helpers in `run_symbolic_flow_lab.py` — note `v1` also imports `sim_core.py` at module load though `v4` never calls it) **before** executing [`results_phase4.json`](results_phase4.json). Even with uniform cues, mutual exclusion between `audit_ground_cue` and `corr_action_hint` (`min_flow_cue_coverage = 1.0`), causal proxy rejection, and nonzero `止` gain damping fixed, **all three pre-registered Failure Walls break `DualPath-LiveDuality` sharply** (contrast matched CRN `Clean CF` survival = `1.00`):

1. **Sub-Cadence Drift Wall (`SF4-R5`, `DEFEATED_SUBCADENCE_DRIFT_WALL`):** When context flips every `dt = 2 < recal_lag = 4` ticks with `miss_penalty = 5.0` and no external cues, **100% (`40/40`)** of `DualPath` runs collapse (`mean_min_res = 1.5215`, `mean_total_draw = 2.2668 > 2.00`), whereas its matched CRN Clean Counterfactual (`dt = 24`) survives **`100%` (`40/40`)** (`mean_min_res = 8.6334`, `mean_recalibrations = 3.0`).
2. **High-Rate Aliased Channel Wall (`SF4-R6`, `DEFEATED_CORRUPTED_RECAL_WALL`):** Under `ground_alias_rate = 0.985` false-green aliasing, **`87.5%` (`35/40`)** of `DualPath` runs collapse before catching a clean sample (`DualPath surv = 0.125`, `mean_recalibrations = 0.125`, `mean_min_res = 4.3339`), whereas its matched CRN Clean Counterfactual (`0.05` aliasing) survives **`100%` (`40/40`)** (`mean_min_res = 19.9953`, `mean_recalibrations = 1.0`).
3. **Pre-Depleted Trust Trap (`SF4-R7`, `DEFEATED_TRUST_TRAP_WALL`):** Starting below `trust_gate` (`2.0 < 4.0`) with `audit_draw = 2.90 > renew = 2.00`, **`100%` (`40/40`)** of `DualPath` runs collapse via defensive audit overhead (`audit_frac = 1.0`, `mean_min_res = 3.471`), whereas starting above gate (`8.0`) survives **`100%` (`40/40`)** (`mean_min_res = 12.0`).

### B. Historical Frozen Runs (`v1.0.0`, `v2.0.0`, `v3.0.0`) — Preserved Verdicts & Diagnosed Flaws

All three earlier protocols stay byte-for-byte untouched in git, and every flaw caught by us or by independent auditors ([`REFEREE-AUDIT-LOG.md`](REFEREE-AUDIT-LOG.md)) is preserved openly:

1. **`v1.0.0` (Freeze `483a4def05`, `seeds 7001..7040` — `3/7` PASS, `4/7` defeats — [`results.json`](results.json)):** Uncovered the stale-lag double-flip instability (`SF-R3` `0.50`, `SF-R4` `0.425`, Clean CFs `0.375`–`0.475`), mild `SF-R5` load (`0.425` wall collapse), and an unnormalized per-agent sum in `SF-R4` where `mean_rejection_rate = 12.0` (`0`–`12` across `12` agents, normalized to `[0, 1]` in `v2+`).
2. **`v2.0.0` (Freeze `f3c4b1d278`, `seeds 7001..7040` — `5/7` PASS, `2/7` wall misses — [`results_phase2.json`](results_phase2.json)):** Normalized `rejection_rate` to `1.0`, added the post-switch settling guard (lifting Clean CFs to `1.00`), AND removed the cue-triggered action-flip branch affecting **both R3 and R4** (restoring only that cue branch with the `v2` guard in place drops `DualPath` survival from `40/40` to `13/40` in `R3` and `11/40` in `R4`). `v2` also honestly missed `SF-R5` (`0.025` collapse: **39/40** stayed `≥ 4.0`, `1/40` breached floor at tick `77`) and `SF-R6` (`0.30` collapse at `0.92` i.i.d. aliasing), and Round-1 referees uncovered the `sym_signal` double-negation zero-MI bug, pre-decision `SF-R4` `rejection_rate = 1.0` hardcoding, `FullAudit` direct `true_ctx` read, non-CRN RNG keys, and digest-only freeze check.
3. **`v3.0.0` (Freeze `3aff6a8f9f`, `seeds 8001..8040` — `7/7` criteria met — [`results_phase3.json`](results_phase3.json)):** Fixed balanced `world_state ∈ {+1,-1}` cues (exact `326,795/326,808` = `99.9960%` positive and `323,999/324,000` = `99.9997%` negative accuracy, ~`99.998%` pooled), CRNs, paid `AgentObsV3.audit_ground_cue`, and full-object freeze checks, yet Round-2 referees caught remaining causal-attribution / accounting defects that prompted `v4.0.0`:
   - In `v3` `SF3-R4`, neither `PureFlow` nor un-proxied `Hijacked` read `corr_action_hint`, so setting `proxy_write_weight = 0.75 -> 0.0` still left `Hijacked` at `rejection_rate = 1.0` and `40/40` collapses.
   - Across `v3`'s `1,240` episodes (`10,202` tick-level corrective flags), `6,537 / 10,202` occurred on `used_audit` ticks where hints were populated in `AgentObsV3` but excluded from `corrective_offered`: specifically `5,143` ticks on `FullAudit` across all 7 regimes (`61,716` unscored agent-tick hints with `45,697` action disagreements, of which **`SF3-R4` `FullAudit`** accounted for `1,069` ticks = `12,828` agent-tick hints with `7,429` disagreements), plus `1,394` on non-`FullAudit` `used_audit` ticks, while `FREEZE-SPEC-PHASE3.json` omitted `run_symbolic_flow_lab.py` from `source_sha256` and zero initial oscillator state left `damping_mu = 0.60` vs `0.0` identical across `280/280` `DualPath` runs.

---

## 2. Phase 4 Protocol (`v4.0.0`): Observation Gate Scope, Strict Causality & Zero Uncounted Hints

All fixes live in [`sim_core_v4.py`](sim_core_v4.py), [`run_symbolic_flow_lab_v4.py`](run_symbolic_flow_lab_v4.py), and [`test_symbolic_flow_lab.py`](test_symbolic_flow_lab.py):
- **Honest Observation Boundary (`AgentObsV4`):** ZERO policy code reads hidden `true_ctx` or unlagged reserve changes. The defensive-audit gate `used_audit = trust_obs_now < spec.trust_gate` reads noisy observed trust (`trust + trust_noise`) directly immediately before constructing `AgentObsV4` so `audit_ground_cue` (paid audit path) and `corr_action_hint` (flow hint path) stay strictly mutually exclusive (`corr_action_hint = None` whenever `used_audit = True`, yielding exact **`min_flow_cue_coverage = 1.0`** across all `1,240` episodes). Inside agent decisions, `DualPath` recalibration and all policy actions read `AgentObsV4` (`symbol_cue`, `res_delta_lagged`, `corr_action_hint`, `audit_ground_cue`, `peer_mean_valence`); `Hijacked-ProxyOpt` couples `eff_proxy_w` directly with `obs.symbol_cue`, while `obs.trust_obs` and `obs.proxy_bias_signal` are telemetry fields carried on `AgentObsV4`.
- **Causal Proxy Active Rejection (`SF4-R4` vs `SF4-R3`):** When lagged flow hints are injected (`SF4-R4`, `inject_corrective_cues = True`), `PureFlow` (`surv = 1.00, rej = 0.00`) and `DualPath` (`surv = 1.00, rej = 0.00`) accept `obs.corr_action_hint` and adapt; ONLY uncapped proxy capture (`eff_proxy_w > write_cap`) actively overrides/rejects `obs.corr_action_hint` (`rej = 1.00`, `surv = 0.00`), verified inside `run_episode_v4` via `proxy_write_weight = 0.0` ablation (`8/8` tests passing). *(Note on `SF4-R3` without external hints: `PureFlow` freezes at `+0.85` because unanimous peer `w_sym` yields zero peer-update delta regardless of `self_refit_lam = 0` vs `1`.)*
- **Genuine `止` Gain-Damping Separation:** Nonzero initial excitation `(amp_x, amp_y) = (0.45, 0.45)` under `k1 * k2 > 1` (`1.15 * 1.15 = 1.3225 > 1`) contracts to `mean_osc_draw = 0.0` under `DualPath` `damping_mu = 0.60`, while ablating `damping_mu = 0.0` amplifies oscillation draw strictly (`> 0.25/tick`, verified directly in unit test).
- **Pre-Run Freeze & Dependency Check:** `FREEZE-SPEC-PHASE4.json` hashes `sim_core_v4.py`, `run_symbolic_flow_lab_v4.py`, and shared scoring module `run_symbolic_flow_lab.py`, enforcing `frozen == current` before running seeds `9001..9040`.

---

## 3. Complete `v4.0.0` Results (`results_phase4.json`, `n = 40`, Seeds `9001..9040`)

### Separation Regimes (`SF4-R1` – `SF4-R4`)

| Regime | Verdict | DualPath Surv `[95% CI]` | Comparator(s) Surv `[CI]` | CRN Sign `p` `(w, l, t)` | Causal & Oscillation Diagnostics |
|---|---|---|---|---|---|
| **SF4-R1 Cone + `止` Damping** | **PASS** | `1.00` `[0.9124, 1.0]` | FullAudit `0.00` `[0.0, 0.0876]` | `(40, 0, 0)`, `1.819e-12` | Dual `osc_draw = 0.0`, total `0.7011`; PureFlow/Hijacked (`mu=0`) `osc_draw = 0.5525`, total `1.2537`; FullAudit `2.4057 > 2.0` |
| **SF4-R2 Trust–Audit Spiral** | **PASS** | `1.00` `[0.9124, 1.0]` | Hijacked `0.00` `[0.0, 0.0876]` | `(40, 0, 0)`, `1.819e-12` | Hijacked `audit_frac = 0.6195`, draw `2.4313`, `final_trust = 0.0`; DualPath `audit_frac = 0.0` |
| **SF4-R3 Context Shift (No Hints)** | **PASS** | `1.00` `[0.9124, 1.0]` | PureFlow `0.00` `[0.0, 0.0876]` | `(40, 0, 0)`, `1.819e-12` | No external cues: DualPath `recal = 1.0`, `mean_min_res = 20.0`; PureFlow stays locked on initial `+0.85` consensus (`2.8505 < 4.0`) |
| **SF4-R4 Causal Active Rejection** | **PASS** | `1.00` `[0.9124, 1.0]` | PureFlow `1.00` vs Hijacked `0.00` | Dual/Hij & Pure/Hij both `(40, 0, 0)`, `1.819e-12` | **Hijacked `rej = 1.00`**, draw `2.3149`; **PureFlow `rej = 0.00`** (draw `1.3347`); **DualPath `rej = 0.00`** (draw `0.7877`); `coverage = 1.0` |

### Failure Walls + Matched CRN Clean Counterfactuals (`SF4-R5` – `SF4-R7`)

| Wall Regime | Verdict | Wall Collapse (`DualPath`) | Matched CRN Clean CF Surv | Key Wall vs. CF Diagnostic |
|---|---|---|---|---|
| **SF4-R5 Sub-Cadence (`dt=2 < lag=4`)** | **DEFEATED_SUBCADENCE_DRIFT_WALL** | `1.00` (`min_res 1.5215`) | `1.00` (`min_res 8.6334`) | Frequent `dt=2` flips exhaust reserve (`recal 3.95`, draw `2.2668`) vs `dt=24` (`recal 3.0`, draw `1.5132`) |
| **SF4-R6 Aliased Recal (`0.985`)** | **DEFEATED_CORRUPTED_RECAL_WALL** | `0.875` (`min_res 4.3339`) | `1.00` (`min_res 19.9953`) | `98.5%` false-green blocks recal (`0.125` vs `1.0`) until reserve exhaustion |
| **SF4-R7 Trust Trap (`init=2 < gate=4`)** | **DEFEATED_TRUST_TRAP_WALL** | `1.00` (`min_res 3.471`) | `1.00` (`min_res 12.0000`) | Pre-depleted trust forces `audit_frac = 1.0` collapse vs `trust_init = 8.0` |

---

## 4. Historical Frozen Summary (`v1.0.0`, `v2.0.0`, `v3.0.0`, Unaltered)

- **`v1.0.0` (`results.json`, freeze SHA prefix `f8d8f767...`, seeds `7001..7040`):** `3/7` (`R1 PASS`, `R2 PASS`, `R7 DEFEATED`), `4/7` defeats (`R3 FAIL 0.50`, `R4 FAIL 0.425` [`rej = 12.0` raw sum], `R5 WALL_PREDICTION_FAILED 0.425` [CF `0.375`], `R6 WALL_PREDICTION_FAILED 0.325` [CF `0.475`]).
- **`v2.0.0` (`results_phase2.json`, freeze SHA prefix `290c3580...`, seeds `7001..7040`):** `5/7` (`R1..R4 PASS` with normalized `R4 rej = 1.0`, `R7 DEFEATED`, `3/3` Clean CFs `1.00`), `2/7` wall misses (`R5` `0.025` collapse [`39/40` survived, `1/40` breached `4.0` at tick `77`]; `R6` `0.30` collapse at `0.92` i.i.d. aliasing), with Round-1 cue/rejection bugs and dual `R3`/`R4` cue-branch change noted in §1B.
- **`v3.0.0` (`results_phase3.json`, freeze SHA prefix `7bbb159b...`, seeds `8001..8040`):** `7/7` criteria met with balanced `world_state` cues (`99.998%` pooled) and CRNs, superseded by `v4.0.0` for Round-2 causal proxy-ablation separation, zero uncounted audit hints, and nonzero `damping_mu` separation (§1B.3).

---

## 5. Reproduction (`-B -O`)

```bash
python3 -B -O experiments/symbolic-flow-lab/test_symbolic_flow_lab.py -v
python3 -B -O experiments/symbolic-flow-lab/run_symbolic_flow_lab_v4.py --run
```
