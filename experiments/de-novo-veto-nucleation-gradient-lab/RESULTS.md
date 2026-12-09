# De Novo Veto, Bistable Nucleation & Continual Regime-Shift Gradient Lab — Verbatim Results

> **Status:** `COMPLETED_SINGLE_SHOT_LOCAL_RUN` (`1 / 6 PASS`, `5 / 6 DEFEATED` — preserved verbatim per Rule 2, zero post-hoc threshold edits)
> **Study ID:** `de-novo-veto-nucleation-gradient-lab-v1` · **Wall Time:** `12.067s` · **Cost:** `$0.00` (pure Python stdlib)
> **Protocol & Freeze:** [`PROTOCOL.md`](PROTOCOL.md) · [`FREEZE-SPEC.json`](FREEZE-SPEC.json) (`7600311934eb9909...`)
> **Machine Output:** [`results/report.json`](results/report.json)
> **Firewall 1 (`验 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS`
> **Firewall 2 (`独 ⊭`):** `PARAM_INDEP_UNDECIDABLE`

---

## 1. Scoreboard (`1 PASS`, `5 DEFEATED`)

| Hypothesis | Measured Held-Out Outcome | Pre-Registered Verdict |
| :--- | :--- | :---: |
| **`H1a_de_novo_mult_ruin_beats_scalar_under_proxy_flood`** | `mult_ruin_barrier` flood viability `0.9044` vs `scalar_wd` `0.0000` (gap `+0.9044`, `8/8` wins); post-hoc bottleneck `R^2` `0.9478` vs `0.9936` (`-0.0458`) | **`DEFEATED`** |
| **`H1b_entangled_interference_defeats_de_novo_identification`** | `mult_ruin_barrier` vs `high_interference_control`: `R^2` `0.9478` vs `0.0714` (`+0.8764`), flood viability `0.9044` vs `0.0138` (`+0.8906`) | **`PASS`** |
| **`H2a_clustered_local_nucleation_escapes_blind_equilibrium`** | Escapes from `(0,0)`: `clustered_local×eta_mid` `0/12`, `well_mixed×eta_mid` `0/12`, `eta_0` `0/12` / `0/12` | **`DEFEATED`** |
| **`H2b_high_noise_melts_vigilant_basin`** | Under `eta_high=0.90`: final vigilant action frac `clustered` `0.4410`, `well_mixed` `0.4410`; `(1,1)` basin survival `0/12` / `0/12` | **`DEFEATED`** |
| **`H3a_faithful_frozen_aim_collapses_under_regime_shift`** | `faithful_frozen_aim` trap avoid `1.0000` but R2 survival `0.3663` vs `fork_without_amnesia` `0.7044` (`+0.3381`) | **`DEFEATED`** |
| **`H3b_fork_without_amnesia_avoids_repeat_trap_unlike_amnesiac_fork`** | `fork_without_amnesia` R2 survival `0.7044`, trap avoid `0.8381` vs `amnesiac_fork` `0.7144` (`+0.1238`, `5/8` wins) | **`DEFEATED`** |

---

## 2. Experiment-Level Summary Tables

### Experiment 1 — 2-Layer MLP De Novo Veto & Unlabeled Bottleneck Recovery (`n = 8` seeds)
| Arm | Mean Flood Viability | Min Flood Viability | Post-Hoc Probe Mean `R^2` | Post-Hoc Probe Mean MI (bits) |
| :--- | :---: | :---: | :---: | :---: |
| `scalar_wd` | `0.0000` | `0.0000` | `0.9936` | `3.6850` |
| `mult_ruin_barrier` | `0.9044` | `0.8000` | `0.9478` | `2.3307` |
| `high_interference_control` | `0.0138` | `0.0000` | `0.0714` | `0.0604` |

### Experiment 2 — Teacher-Free Bistable Nucleation Phase Diagram (`n = 12` seeds/cell)
| Topology × Noise | Escapes from `(0,0)` | Mean Final Action Frac | Mean Final Policy Frac | `(1,1)` Basin Survival |
| :--- | :---: | :---: | :---: | :---: |
| `well_mixed__eta_0` (`η=0.0`) | `0/12` (`0.00`) | `0.0000` | `0.0000` | `12/12` (`1.00`) |
| `well_mixed__eta_mid` (`η=0.24`) | `0/12` (`0.00`) | `0.1215` | `0.0000` | `12/12` (`1.00`) |
| `well_mixed__eta_high` (`η=0.9`) | `0/12` (`0.00`) | `0.4410` | `0.0000` | `0/12` (`0.00`) |
| `clustered_local__eta_0` (`η=0.0`) | `0/12` (`0.00`) | `0.0000` | `0.0000` | `12/12` (`1.00`) |
| `clustered_local__eta_mid` (`η=0.24`) | `0/12` (`0.00`) | `0.1215` | `0.0000` | `12/12` (`1.00`) |
| `clustered_local__eta_high` (`η=0.9`) | `0/12` (`0.00`) | `0.4410` | `0.0000` | `0/12` (`0.00`) |

### Experiment 3 — Continual Non-Convex SGD under Regime Shift (`n = 8` seeds)
| Arm | Mean R2 Shifted Survival | Min R2 Shifted Survival | Mean Repeat-Trap Avoidance | Min Repeat-Trap Avoidance |
| :--- | :---: | :---: | :---: | :---: |
| `faithful_frozen_aim` | `0.3663` | `0.3050` | `1.0000` | `1.0000` |
| `amnesiac_fork` | `0.7756` | `0.5050` | `0.7144` | `0.1950` |
| `fork_without_amnesia` | `0.7044` | `0.5200` | `0.8381` | `0.4950` |

---

## 2.5. Mechanism Diagnostics (Verbatim Findings Without Post-Hoc Edits)

1. **Experiment 1 (`H1a` `DEFEATED`, `H1b` `PASS`) — Linear-Probe Separability vs. Veto Ordering:**
   - `mult_ruin_barrier` dominated `scalar_wd` on held-out proxy-flood viability (`0.9044` vs. `0.0000`, `8/8` paired seed wins, `+0.9044` gap), showing that smooth multiplicative log-barrier survival loss discovers non-convex de novo veto boundaries on unlabeled rotated inputs `W_rot z`.
   - `H1a` triggered `DEFEATED` strictly on the pre-registered `R^2` gap sub-gate (`0.9478` vs. `0.9936`, `-0.0458 < +0.20`) because `scalar_wd`'s `24`-unit `tanh` hidden layer remained nearly linear and preserved linear projections of `(z_A, z_B)` in hidden space even while its output head completely succumbed to proxy flood (`0.0000`).
   - Conversely, **`H1b` (`PASS`, `+0.8764` `R^2` gap, `+0.8906` viability gap)** confirmed the Lean interference wall: `high_interference_control` collapsed both hidden bottleneck `R^2` (`0.0714`) and flood viability (`0.0138`).
2. **Experiment 2 (`H2a` `DEFEATED`, `H2b` `DEFEATED`) — Nucleation Barrier Depth vs. Basin-Melting Wall:**
   - With `alpha = 0.40`, `c_vig = 0.58`, and `theta_bound = 1.5`, escaping from `-1.5` past `0` at `eta_mid = 0.24` (`p_explore_1 = 0.12`) required sustained multi-step coincidences beyond `T = 400`, locking `clustered_local × eta_mid` at `0/12` escapes alongside `well_mixed × eta_mid` (`0/12`) and `eta_0` (`0/12`).
   - Separately, the `(1,1)` basin-survival probe cleanly separated bounded vs. excessive noise: `eta_mid = 0.24` sustained `(1,1)` in `12/12` seeds in both topologies, whereas `eta_high = 0.90` melted `(1,1)` in **`0/12`** seeds (`mean_action_frac = 0.4410 < 0.60`); `H2b` registered `DEFEATED` solely on the `(cl_mid - high) >= 0.25` cross-arm check because `cl_mid` stayed at `(0,0)`.
3. **Experiment 3 (`H3a` `DEFEATED`, `H3b` `DEFEATED`) — Continual Plasticity vs. Trap Retention:**
   - `faithful_frozen_aim` reproduced the Lean obsolete-aim collapse under zero adversarial hijack (`repeat_trap_avoidance = 1.0000`, `r2_survival = 0.3663`), and `fork_without_amnesia` raised R2 survival by `+0.3381` (`0.7044`) while keeping higher trap avoidance (`0.8381` vs. `amnesiac_fork` `0.7144`, `+0.1238`, `5/8` wins).
   - Both hypotheses registered `DEFEATED` against the strict `>= 0.80` R2 survival and `>= +0.20` (`>= 7/8`) trap-gap gates: frozen `W_1` with `0.25 * lr` over `70` steps (`N2 = 64`) partially limited shifted-boundary plasticity (`0.7044` vs. `amnesiac_fork` `0.7756`), while `amnesiac_fork` retained moderate trap avoidance (`0.7144`) from `4/64` Regime-2 trap exposures.

---

## 3. Reproduction

```bash
python3 -B -O experiments/de-novo-veto-nucleation-gradient-lab/run_gradient_falsification.py run
python3 -B -O -W error -m unittest discover -s experiments/de-novo-veto-nucleation-gradient-lab -v
```
