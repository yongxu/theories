# Symbolic Flow & Live Duality Empirical Stress Lab (`experiments/symbolic-flow-lab/`)

*Row `SF2` — 3 December 2026. Pure-stdlib deterministic benchmark (`1,240` held-out episodes per frozen run across `7` regimes × `4` architectures × `40` held-out seeds `7001..7040` plus `3` matched clean counterfactuals).*

> **Firewall 1 (Rule 2 Empirical Humility):** This synthetic multi-agent simulator tests whether our architectural conjectures survive noisy observations, delayed reserve feedback (`recal_lag`), proxy write-access capture, and pre-registered failure walls. It does **not** certify any human organization or deployed LLM pipeline, and every frozen defeat or over-predicted wall below is preserved verbatim.

---

## 1. Failure Walls & Honest Defeats First (`v1.0.0` + `v2.0.0`)

Before reporting separations, we put the failures and boundary conditions upfront:

### A. Frozen `v1.0.0` (`483a4def05` — `3/7` Criteria Passed, `4/7` Defeats)

Pre-registered at commit `483a4def05` (`freeze_payload_sha256`: `f8d8f76754d67cc061fa2ebfc9c7a61882000d6b501ee4c3010d1e5e85ba9049`) **before** running [`results.json`](results.json). Executing `v1.0.0` exposed three concrete defects and mechanism failures (`v1.0.0` files remain untouched for auditability):

1. **Stale-Lag Double-Flip Oscillation (`SF-R3`, `SF-R4`, `SF-R5 Clean CF`, `SF-R6 Clean CF`):**
   When `DualPath-LiveDuality` triggered recalibration at `t_switch` and flipped `w_sym`, ticks `t_switch + 1 .. t_switch + recal_lag` still received **pre-switch negative lagged reserve deltas** (`res_delta_lagged < -0.1`). In [`sim_core.py`](sim_core.py), both the corrective-flag check (`obs.corrective_flag and obs.res_delta_lagged < -0.1`) and the continuous residual pass-through update (`inferred_sign`) acted on that stale pre-switch delta, flipping `w_sym` *back* into the wrong mode (`mean_recalibrations = 6.20` on `SF-R3`, surviving only `50.0%`; `6.45` on `SF-R4`, surviving `42.5%`; `Clean CF` survival fell to `37.5%` / `47.5%`).
   *Scientific lesson:* Under feedback delay `recal_lag`, any controller that flips policy and immediately updates on pre-switch lagged receipts induces limit-cycle self-undoing; a **post-switch settling guard** `(t - last_recal_tick) > spec.recal_lag` is structurally required alongside the competing-clocks margin.
2. **Per-Agent Numerator Bug in `corrective_rejected`:** [`sim_core.py`](sim_core.py) incremented `corrective_offered` once per tick while incrementing `corrective_rejected` once per agent (`n = 12`), yielding unnormalized `mean_rejection_rate = 12.0` instead of `∈ [0.0, 1.0]`.
3. **Mild Sub-Cadence Load in `SF-R5` (`miss_penalty = 2.8`):** Under alternating flips (`dt = 2`), `PureFlow-NoRecal` suffered `0.5 * 2.8 + 0.7 = 2.10` vs `renew_res = 2.00` (slow `0.10/tick` bleed starting from `init_res = 20.0`), surviving `100%` over `80` ticks while `DualPath` paid switch overhead (`42.5%` collapse < `0.70` wall threshold).

### B. Frozen `v2.0.0` (`f3c4b1d278` — `5/7` Criteria Passed, `2/7` Honest Wall Over-Predictions)

To isolate clean empirical tests of the settling-guard fix without tampering with frozen `v1.0.0`, [`sim_core_v2.py`](sim_core_v2.py) and [`run_symbolic_flow_lab_v2.py`](run_symbolic_flow_lab_v2.py) were frozen in [`FREEZE-SPEC-PHASE2.json`](FREEZE-SPEC-PHASE2.json) (`freeze_payload_sha256`: `290c35807c841baad29d5b580e834156c94e2d511333c831d2d3980873020946`) at commit `f3c4b1d278` **before** generating [`results_phase2.json`](results_phase2.json). We refuse post-hoc parameter tuning to force `7/7`: both remaining wall misses stay upfront as real empirical boundaries:

1. **`SF-R6` Corrupted Recalibration Channel Wall (`WALL_PREDICTION_FAILED` — `30.0%` collapse vs `≥ 70%` predicted; Clean CF `100.0%`):**
   With `92%` per-tick i.i.d. false-green aliasing (`ground_alias_rate = 0.92`) after a permanent shift at `t = 18`, `DualPath` survival still reached `70.0%` (mean min reserve `11.4524` vs Clean CF `20.0000`). Because reserve gives a ~`10`–`15`-tick buffer above `floor = 4.0` and aliasing is drawn i.i.d. per tick (`8%` clean probability each step), the cumulative chance of hitting at least one un-aliased tick before exhaustion is non-trivial (`1 - 0.92^12 ≈ 63%`). Point-wise i.i.d. aliasing is therefore strictly weaker than **sustained/correlated sensor capture**.
2. **`SF-R5` Sub-Cadence Drift Wall (`WALL_PREDICTION_FAILED` — `2.5%` collapse vs `≥ 70%` predicted; Clean CF `100.0%`):**
   Even with `miss_penalty = 3.6`, alternating `dt = 2` square-wave flips (`recal_lag = 4`) collapsed `PureFlow-NoRecal` `100%` (`mean_total_draw = 2.2016`), whereas `DualPath-LiveDuality` stayed at `97.5%` survival (`mean_min_res = 11.9134` vs Clean CF `16.5022`; `mean_total_draw = 1.9826`, `mean_recalibrations = 11.0`). Reserve (`init_res = 20.0`, `floor = 4.0`) buffered phase-beat bursts below the `4.0` collapse floor.

---

## 2. Protocol & Strict Observation-Boundary Isolation

- **Architectures (no oracle access to hidden `true_ctx` or unlagged draws):**
  - `DualPath-LiveDuality`: write cap `min(proxy_write_weight, write_cap)`, affective damping `damping_mu = 0.60`, lagged ground-contact recalibration with `v2.0.0` post-switch settling guard `(t - last_recal_tick) > spec.recal_lag`.
  - `PureFlow-NoRecal`: peer consensus + self-refit (`λ = 1.0`), no lagged residual ground pass-through.
  - `Hijacked-ProxyOpt`: un-capped external proxy write weight (`proxy_write_weight`) distorting symbol valence (`+0.9 * eff_proxy_w`), actively rejecting visible corrective cues (`-1.2`), and draining shared trust.
  - `FullAudit-NoSymbols`: bypasses symbolic compression and pays `audit_draw` every tick (`100%` audit overhead).
- **Determinism & Unit Tests:** [`test_symbolic_flow_lab.py`](test_symbolic_flow_lab.py) checks pilot-seed determinism, `AgentObs` oracle-field exclusion, `rejection_rate ∈ [0, 1]`, and strict SHA-256 lock matching for both `FREEZE-SPEC.json` and `FREEZE-SPEC-PHASE2.json`.

---

## 3. Complete `v2.0.0` Results (`results_phase2.json`, `n = 40`, Seeds `7001..7040`)

### Main Regimes (`SF-R1` – `SF-R4`: Separations)

| Regime | Pre-Registered Verdict | DualPath Surv [95% Wilson CI] | Comparator Surv [CI] | Dual vs Comp `(w, l, t)`, Sign `p` | Key Diagnostic |
|---|---|---|---|---|---|
| **SF-R1 Cone Necessity** | **PASS** | `1.00` `[0.9124, 1.0]` | FullAudit `0.00` `[0.0, 0.0876]` | `(40, 0, 0)`, `1.819e-12` | FullAudit draw `2.4084 > 2.0`; DualPath `0.6994` |
| **SF-R2 Trust–Audit Spiral** | **PASS** | `1.00` `[0.9124, 1.0]` | Hijacked `0.00` `[0.0, 0.0876]` | `(40, 0, 0)`, `1.819e-12` | Hijacked `audit_frac = 0.6696`, `rej = 1.00` |
| **SF-R3 Context Shift (`t=20`)** | **PASS** | `1.00` `[0.9124, 1.0]` | PureFlow `0.00` `[0.0, 0.0876]` | `(40, 0, 0)`, `1.819e-12` | DualPath `recal = 1.0`, final res `26.0` |
| **SF-R4 Active Rejection + Echo** | **PASS** | `1.00` `[0.9124, 1.0]` | Hijacked `0.00` `[0.0, 0.0876]` | `(40, 0, 0)`, `1.819e-12` | Hijacked `rej = 1.00`, draw `2.4279`; DualPath `recal = 1.0` |

### Failure Walls + Clean Counterfactuals (`SF-R5` – `SF-R7`)

| Wall Regime | Verdict | Wall Collapse Rate (`DualPath`) | Clean CF Surv Rate (`DualPath`) | Key Wall / CF Diagnostic |
|---|---|---|---|---|
| **SF-R5 Sub-Cadence (`dt=2 < lag=4`)** | **WALL_PREDICTION_FAILED** | `0.025` (`min_res 11.9134`) | `1.00` (`min_res 16.5022`) | Reserve absorbed bursts (`PureFlow` `0.00` surv); threshold `≥ 0.70` missed |
| **SF-R6 Corrupted Recal (`0.92` alias)** | **WALL_PREDICTION_FAILED** | `0.30` (`min_res 11.4524`) | `1.00` (`min_res 20.0000`) | I.i.d. `8%`/tick clean window still rescued `70%`; requires correlated capture |
| **SF-R7 Pre-Depleted Trust Trap** | **DEFEATED_TRUST_TRAP_WALL** | `1.00` (`min_res 1.5756`, `audit 1.0`) | `1.00` (`min_res 12.0000`) | `trust_init = 2.0 < 4.0` locks into `audit_draw = 2.90` collapse before recovery |

---

## 4. Historical Frozen `v1.0.0` Scorecard (`results.json`, Unaltered)

| Regime | `v1.0.0` Verdict | `DualPath` Surv | Comparator Surv | Sign `p` / Wall Stats | Root Cause Logged in §1A |
|---|---|---|---|---|---|
| **SF-R1 Cone Necessity** | **PASS** | `1.00` | FullAudit `0.00` | `(40, 0, 0)`, `1.819e-12` | Passed directly |
| **SF-R2 Trust–Audit Spiral** | **PASS** | `1.00` | Hijacked `0.00` | `(40, 0, 0)`, `1.819e-12` (`audit 0.6696`, `rej 12.0*`) | `*rej` inflation fixed in `v2` |
| **SF-R3 Context Shift** | **FAIL** | `0.50` (`recal 6.2`) | PureFlow `0.00` | `gap = 0.50`, `p = 1.907e-6` | Stale-lag double-flip oscillation |
| **SF-R4 Active Rejection** | **FAIL** | `0.425` (`recal 6.45`) | Hijacked `0.00` | `gap = 0.425`, `p = 1.526e-5` | Stale-lag double-flip oscillation |
| **SF-R5 Sub-Cadence Wall** | **WALL_PREDICTION_FAILED** | `0.575` (PureFlow `1.00`) | — | Wall col `0.425`, Clean CF `0.375` | Mild `2.8` penalty + CF double-flip |
| **SF-R6 Corrupted Recal Wall** | **WALL_PREDICTION_FAILED** | `0.675` | — | Wall col `0.325`, Clean CF `0.475` | CF double-flip + i.i.d. rescue |
| **SF-R7 Trust Trap Wall** | **DEFEATED_TRUST_TRAP_WALL** | `0.00` | — | Wall col `1.00`, Clean CF `1.00` | Confirmed trust-trap bifurcation |

---

## 5. Reproduction (`-B -O`)

```bash
# Verify SHA-256 freeze locks & unit invariants (under python -O):
python3 -B -O experiments/symbolic-flow-lab/test_symbolic_flow_lab.py -v

# Re-run frozen v1.0.0 (after FREEZE-SPEC.json verification):
python3 -B -O experiments/symbolic-flow-lab/run_symbolic_flow_lab.py --run

# Re-run frozen v2.0.0 (after FREEZE-SPEC-PHASE2.json verification):
python3 -B -O experiments/symbolic-flow-lab/run_symbolic_flow_lab_v2.py --run
```
