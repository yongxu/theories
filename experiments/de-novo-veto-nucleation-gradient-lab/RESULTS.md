# De Novo Veto, Bistable Nucleation & Continual Regime-Shift Gradient Lab — Verbatim Results

> **Status:** `COMPLETED_SINGLE_SHOT_LOCAL_RUN` (`1 / 6 PASS`, `5 / 6 DEFEATED` — preserved verbatim per Rule 2, zero post-hoc threshold edits)
> **Study ID:** `de-novo-veto-nucleation-gradient-lab-v1` · **Wall Time:** `12.067s` · **Cost:** `$0.00` (pure Python stdlib)
> **Protocol & Freeze:** [`PROTOCOL.md`](PROTOCOL.md) · [`FREEZE-SPEC.json`](FREEZE-SPEC.json) (`7600311934eb9909...`)
> **Machine Output:** [`results/report.json`](results/report.json)
> **Firewall 1 (`验 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS`
> **Firewall 2 (`独 ⊭`):** `PARAM_INDEP_UNDECIDABLE`

> [!WARNING]
> **Read [§2.6 Design Limitations](#26-design-limitations-of-v1-added-after-the-run-verdicts-gates-seeds-and-numbers-unchanged) before reading any v1 verdict.**
> - `H2a` could not be satisfied by construction.
> - `H1a`'s scalar-arm `0.0000` was written into its target.
> - `H1b`'s `PASS` comes from information destroyed at the input.
> - Exp3 compared unequal Regime-2 training budgets.
>
> Every v1 verdict below stays verbatim (Rule 2). The pre-registered redesign is in [`v2/`](v2/).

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

## 2.5. Mechanism Diagnostics (post-run hand annotation; each claim tagged)

Tags: **[measured]** = read from `results/report.json`; **[analytic]** = follows from the frozen equations; **[conjecture]** = explanation that was not tested; **[retracted]** = an earlier wording that overstated the result. The renderer in the frozen `run_gradient_falsification.py` does not produce §2.5 or §2.6, so re-running `run` regenerates `RESULTS.md` without them. Compare `results/report.json` to check a re-run, then `git checkout RESULTS.md`.

1. **Experiment 1 (`H1a` `DEFEATED`, `H1b` `PASS`):**
   - [measured] Proxy-flood ranking: `mult_ruin_barrier` `0.9044` vs. `scalar_wd` `0.0000` (`8/8` paired wins). [retracted] The earlier claim that this "shows the multiplicative loss discovers de novo veto boundaries" is withdrawn; see §2.6 items 1–3.
   - [measured] `H1a` was `DEFEATED` on the `R^2` gap sub-gate: `0.9478` vs. `0.9936` (`-0.0458 < +0.20`). [conjecture] Possible reason: the `scalar_wd` hidden layer keeps linear projections of `(z_A, z_B)` even though its output ranks by proxy. Not tested.
   - [measured] `H1b` `PASS`: `R^2` `0.9478` vs. `0.0714`, flood ranking `0.9044` vs. `0.0138`. [retracted] The earlier claim that this "confirmed the Lean interference wall" is withdrawn. The interference arm destroys the information at the input (§2.6 item 4).
2. **Experiment 2 (`H2a` `DEFEATED`, `H2b` `DEFEATED`):**
   - [measured] `0/12` escapes in every cell. [analytic] The escape regime was never reachable; see §2.6 item 5. [retracted] The earlier wording "required sustained coincidences beyond `T = 400`" understated this. No η ≤ 1 and no horizon of practical length could escape.
   - [measured] `(1,1)` basin survival: `12/12` at `η = 0.24` and `0/12` at `η = 0.90` in both topologies. [analytic] This reproduces the mean-field melt threshold (§2.6 item 6). It is not an empirical discovery.
3. **Experiment 3 (`H3a` `DEFEATED`, `H3b` `DEFEATED`):**
   - [measured] `faithful_frozen_aim`: trap avoidance `1.0000`, R2 survival `0.3663`. `fork_without_amnesia`: `0.7044` / `0.8381`. `amnesiac_fork`: `0.7756` / `0.7144`, with `fork_without_amnesia` ahead on trap avoidance in `5/8` seeds.
   - [retracted] Reading this as "reproduced the Lean obsolete-aim collapse" is withdrawn. `faithful_frozen_aim` got 0 Regime-2 steps, so the arms differ in training budget, not in transmission versus forking (§2.6 item 7). [conjecture] The lower R2 survival of `fork_without_amnesia` may come from the `0.25 × lr` cap on `W1`. Not tested.

---

## 2.6. Design Limitations of v1 (added after the run; verdicts, gates, seeds and numbers unchanged)

These limitations were found by the author (board #12) and confirmed by an independent audit (board #14). v1 stays frozen and verbatim. [`v2/`](v2/) is the pre-registered redesign.

1. **The `H1a` scalar arm was set up to lose.** [analytic] `y_scalar = 1.5·mean(proxy) + 0.35(z_A+z_B) + 0.4(2·viable−1)`. For a flood breach (`proxy ≈ 3.5`) the *target itself* is `≈ 4.75`; for a safe point it is `≈ 0.7` (max `≈ 1.78`). So `scalar_wd = 0.0000` is the additive-capture wall written into the target, not a fact the model learned.
2. **The arms did not share a target.** [analytic] `target_idx` 0/1/2 gives each arm a different target, a different `wd`, and (for the interference arm) a different input. The loss family is therefore not isolated. `w_star` is also built so that it ranks safe above breach in nearly every pair. The only empirical content of `0.9044` is how far the MLP's learned ordering extrapolates to an out-of-distribution `proxy = 3.5`.
3. **v1 was not label-free.** [analytic] `w_star` and `y_scalar` are computed from thresholded `z_A`, `z_B`. The veto is handed in through the target, so "de novo discovery" was overstated.
4. **`H1b` destroyed the information at the input.** [analytic] The interference arm scales the bottlenecks to `0.25·z`, adds `N(0, 0.25²)` noise and an `0.85·proxy` shear, and multiplies proxies and nuisances by `3.5`. An `R^2` of `0.07` is close to a tautology (no learner can recover what is not in the input). It does not test gradient interference.
5. **`H2a` was unsatisfiable by construction.** [analytic] The update is `θ ← clip(θ + 0.4(m − 0.58), ±1.5)`. In the blind state `E[m] = η/2`, so the mean drift is `0.4(η/2 − 0.58) < 0` for every `η ≤ 1`: blind is mean-field stable at every noise level. Within 2 steps every agent sits at `−1.5`. Crossing back above 0 takes `≥ 8.93` effectively consecutive steps at `m = 1`, or `43.3` at `m = 2/3`:
   - degree-3 clique node: `P(m = 1) = 0.12³ = 1.7e-3`/step, so 9 in a row has `log10 P ≈ −24.9` (`log10 P ≈ −60.2` for the `m = 2/3` route);
   - degree-4 bridge node: `P(m ≥ 3/4) = 6.3e-3`, with 22 steps needed;
   - `K_24`: `P(m > 0.58) = 3.6e-8` per step.
   Independent per-agent noise cannot produce correlated flips within a cluster. Because no `θ` ever goes positive, actions are pure noise and the RNG draws do not depend on topology. [measured] The two topology rows are bit-identical: `0.1215` (theory `0.12`) and `0.4410` (theory `0.45`). An independent sweep (audit #14: `η ∈ {0.24, 0.5, 0.8, 0.9, 0.95, 1.0}` × 40 seeds × 2 topologies) found 0 escapes everywhere.
6. **The `H2b` melt is partly an artifact of the gate.** [analytic] Vigilant drift is `0.4(1 − η/2 − 0.58)`, which gives a mean-field melt threshold `η* = 0.84`. But the basin criterion also required tail action fraction `≥ 0.80`, and under uniform exploration that fails once `η > 0.4`, well before `η*` (confirmed by audit #14). `H2b`'s `DEFEATED` came only from the cross-arm gate on `clustered_local × η_mid`, which never left `(0,0)`.
7. **Exp3 compared unequal training budgets.** [analytic] `faithful_frozen_aim` got 0 Regime-2 steps. Its "collapse" is untrained versus trained, not faithful transmission versus forking. `amnesiac_fork` saw only 4 trap examples in 64 samples, so `H3b` mostly measured data scarcity, not memory.
8. **Freeze provenance.** [measured] `FREEZE-SPEC.json` was generated *from* the script (gates live in `FROZEN_GATES`), and spec, code and results landed in one commit. Git therefore cannot prove the order; file mtimes do agree with freeze-before-run (audit #14). v2 fixes this: the spec is written by hand, the script reads its gates from it, and the freeze is committed before the run.

---

## 3. Reproduction

```bash
python3 -B -O experiments/de-novo-veto-nucleation-gradient-lab/run_gradient_falsification.py run
python3 -B -O -W error -m unittest discover -s experiments/de-novo-veto-nucleation-gradient-lab -v
```
