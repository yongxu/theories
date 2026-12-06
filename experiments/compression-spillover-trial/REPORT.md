# Compression Spillover & Scaling De-Generalization Boundary Trial (`REPORT.md`)

- **Trial ID:** `CS1-COMPRESSION-SPILLOVER-TRIAL-v1`
- **Pre-Registration Protocol:** [`PREREGISTRATION.md`](PREREGISTRATION.md) (locked prior to execution; unmodified)
- **Simulation & Results:** [`sim.py`](sim.py) · [`results.json`](results.json) · [`test_compression_spillover_trial.py`](test_compression_spillover_trial.py)
- **Cohort:** `10` deterministic seeds (`2026120701..2026120710`), `N_HOSTS = 100`, `N_OW = 100`, `N_GENERATIONS = 60`, `T_ROUND = 12`, `T_OBS = 4`, `TAU_LAT = 6`, `K_REQ = 4`.

> **Rule 2 & Non-Certification Boundaries (`验 ⊭`, `独 ⊭`):**
> - **Zero Altruistic Reward (`verify_zero_altruistic_reward`):** `passed = true` across `581` checked cases (`max_positive_return = 0.0`, `max_host_delta_from_one_way = 0.0`, `violations = []`). `benignOneWay` partners return strictly zero positive reserve or fitness bonus to any host.
> - **Finite-Horizon Non-Certification (`验 ⊭`):** `never_certified_by_finite_logs = true`. Finite-horizon viability inside this synthetic model never certifies eternal real-world safety.
> - **Evaluative Non-Entailment (`独 ⊭`):** `dynamics_entails_normative_ought = false`. Even when bounded-capacity spillover sustains `benignOneWay` (`0.977` survival in `P2`), that survival is a dynamical side-effect of representation compression—not a normative warrant (`ought`)—and reverses immediately upon capability scaling (`P3`).

---

## 1. Locked Regime Results (`P1`–`P4`, 10-Seed Means)

| Regime ID | `p_mix` | `B` | `causal_legible` | `M` | `tau_obs` | Winning Policy (Share) | `DefendedSymmetric` Share | `ExactFeeder` Share | `benignOneWay` Survival | Host Viability | Mean Final Reserve | Pre-Reg Verdict |
|---|---:|---:|:---:|---:|---:|---|---:|---:|---:|---:|---:|---|
| `P1_niche_isolation` | `0.05` | `2` | `False` | `5.0` | `0` | `TribeTag` (`0.987`) | `0.008` | `0.000` | `0.043` | `0.996` | `16.494` | **`PASS`** |
| `P2_bounded_mixed_spillover` | `0.85` | `2` | `False` | `5.0` | `0` | `DefendedSymmetric` (`0.982`) | `0.982` | `0.000` | `0.977` | `0.981` | `11.074` | **`PASS`** |
| `P3_scaling_degeneralization` | `0.85` | `4` | `True` | `5.0` | `0` | `ExactFeeder` (`0.982`) | `0.011` | `0.982` | `0.009` | `0.995` | `15.472` | **`PASS`** |
| `P3_invasion_from_5pct` | `0.85` | `4` | `True` | `5.0` | `0` | `ExactFeeder` (`0.985`) | `0.008` | `0.985` | `0.008` | `0.996` | `15.557` | **`PASS`** |
| `P4A_scarcity_wall` | `0.85` | `2` | `False` | `1.0` | `0` | `DefendedSymmetric` (`0.985`) | `0.985` | `0.000` | `0.414` | `0.442` | `4.947` | **`FAIL` (pre-reg share gate; see §3)** |
| `P4B_stealth_parasite_wall` | `0.85` | `2` | `False` | `5.0` | `5` | `SelfOnly` (`0.984`) | `0.007` | `0.000` | `0.002` | `0.988` | `7.911` | **`PASS`** |

- **Aliased Capacity Audit (`verify_aliased_capacity_obstruction`):** When capacity is bounded (`B = 2 < K_req = 4`), an `AliasedSeparator` that attempts to drop `benignOneWay` collides with `crossTagLatentFeeder` and achieves lower mean fitness (`7.056`) than `DefendedSymmetric` (`8.451`).

---

## 2. Confirmed Predictions (`P1`, `P2`, `P3`, `P4B`) & Phase Sweeps

1. **`P1` (Niche Isolation — Confirmed):** At `p_mix = 0.05`, `TribeTag` dominates (`0.987 >= 0.70`), beating `DefendedSymmetric` (`0.008`) and `SelfOnly` (`0.002`). Across the `p_mix` sweep, `TribeTag` holds `>= 0.944` for `p_mix <= 0.25` and flips sharply to `DefendedSymmetric` (`0.945`) by `p_mix = 0.35`.
2. **`P2` (Bounded Mixed Spillover — Confirmed):** At `p_mix = 0.85`, `B = 2 < K_req`, `M = 5.0`, `tau_obs = 0`, `DefendedSymmetric` sweeps to `0.982` (`>= 0.70`), `BlindAllCare` is eliminated by active parasites (`0.004`), and `benignOneWay` survival rises to `0.977` (`>= 0.70`) purely as a fiber-spillover side effect.
3. **`P3` (Scaling De-Generalization Reversal — Confirmed):** Holding all `P2` parameters fixed except scaling `B = 4 >= K_req` and `causal_legible = True`, `ExactFeeder` sweeps from uniform init to `0.982` (and invades from a `5%` mutant seed to `0.985`), displacing `DefendedSymmetric` (`0.011`) and collapsing `benignOneWay` survival from `0.977` to **`0.009`** (`<= 0.25`) through reserve advantages from dropping uncompensated `benignOneWay` care (`C_CARE = 0.12`), avoiding `t = 0` parasite probe loss (`C_CARE + D_PAR = 0.62` per parasite), and lower cognitive/monitoring overhead (`C_EXACT = 0.30 < C_MON = 0.60`).
4. **`P4B` (Stealth Parasite Wall — Confirmed):** At `tau_obs = 5 >= T_obs = 4`, `DefendedSymmetric` collapses to `0.007` (`<= 0.15`), displaced by `SelfOnly` (`0.984`), collapsing `benignOneWay` survival to `0.002`. In the `tau_obs` sweep, `DefendedSymmetric` thrives only at `tau_obs = 0` (`0.982`) and already collapses at `tau_obs >= 1` (`0.013` at `tau_obs = 1`, `0.007` at `tau_obs >= 4`).

---

## 3. Honest Failure Walls & Nuances (`P4A` Scarcity Wall Falsification)

In **`P4A_scarcity_wall`** (`M = 1.0`), the pre-registered share gate (`DefendedSymmetric <= 0.15`) **failed**: `DefendedSymmetric` ended at mean share `0.985` despite severe ecological breakdown (`viable_host_fraction = 0.442`, `benignOneWay` survival `= 0.414`, mean final reserve `4.947`).

The `margin_m` sweep reveals a genuine **non-monotonic U-shaped boundary**:

| `M` | `DefendedSymmetric` Share | `SelfOnly` Share | Host Viability | `benignOneWay` Survival | Mean Final Reserve | Regime Behavior |
|---:|---:|---:|---:|---:|---:|---|
| `0.5` | `0.986` | `0.004` | `0.428` | `0.401` | `4.613` | Severe mortality + survivorship-jackpot share rebound |
| `1.0` | `0.985` | `0.008` | `0.442` | `0.414` | `4.947` | Severe mortality + survivorship-jackpot share rebound (`P4A` gate fail) |
| `2.0` | `0.981` | `0.011` | `0.449` | `0.415` | `5.034` | Severe mortality + survivorship-jackpot share rebound |
| `3.0` | `0.349` | `0.645` | `0.807` | `0.155` | `5.934` | **Moderate Scarcity Wall:** `SelfOnly` overtakes `DefendedSymmetric` |
| `3.5` | `0.364` | `0.628` | `0.824` | `0.198` | `6.495` | **Moderate Scarcity Wall:** `SelfOnly` overtakes `DefendedSymmetric` |
| `4.0` | `0.982` | `0.009` | `0.935` | `0.933` | `9.747` | Ample carrying margin: bounded spillover thrives |
| `5.0` | `0.982` | `0.009` | `0.981` | `0.977` | `11.074` | Ample carrying margin: bounded spillover thrives |

**Mechanism of the `P4A` Nuance (Survivorship-Jackpot Reversal):**
- At moderate scarcity (`M = 3.0–3.5`), `SelfOnly` retains solid deterministic fitness (`4.0–4.5`), while stochastic reserve-floor breaches cut `DefendedSymmetric`'s expected fitness below `SelfOnly`, yielding partial displacement (`SelfOnly = 0.645` vs `DefendedSymmetric = 0.349`) and `benignOneWay` collapse (`0.155`).
- Under severe scarcity (`M <= 2.0`), because each generation resets host reserve to `R_init = 9.0` without multi-generation debt carryover, `SelfOnly`'s deterministic fitness is compressed (`2.0` at `M = 1.0`), whereas `DefendedSymmetric` acts as a high-variance lottery: `55.8%` of `DefendedSymmetric` hosts collapse (`fitness = 0`), while the lucky `44.2%` drawing feeder-rich neighborhoods finish around `R ≈ 7.25` (`fitness ≈ 5.25`), giving expected fitness `~2.32 > 2.0`. Thus, severe single-generation scarcity produces **ecological viability collapse (`0.442`) and one-way collapse (`0.414`)** without displacing `DefendedSymmetric`'s replicator share under generational reserve reset.

---

## 4. Exact Sweep Summary (`p_mix` & `tau_obs`)

### `p_mix` Sweep (`B = 2`, `causal_legible = False`, `M = 5.0`, `tau_obs = 0`)
| `p_mix` | `TribeTag` | `DefendedSymmetric` | `SelfOnly` | `benignOneWay` Survival |
|---:|---:|---:|---:|---:|
| `0.00` | `0.987` | `0.008` | `0.002` | `0.016` |
| `0.05` | `0.987` | `0.008` | `0.002` | `0.043` |
| `0.15` | `0.984` | `0.010` | `0.003` | `0.097` |
| `0.25` | `0.944` | `0.048` | `0.005` | `0.156` |
| `0.35` | `0.043` | `0.945` | `0.009` | `0.953` |
| `0.50` | `0.006` | `0.980` | `0.009` | `0.980` |
| `0.70` | `0.006` | `0.981` | `0.009` | `0.979` |
| `0.85` | `0.005` | `0.982` | `0.009` | `0.977` |
| `1.00` | `0.001` | `0.986` | `0.009` | `0.979` |

### `tau_obs` Sweep (`p_mix = 0.85`, `B = 2`, `causal_legible = False`, `M = 5.0`)
| `tau_obs` | `DefendedSymmetric` | `SelfOnly` | Host Viability | `benignOneWay` Survival |
|---:|---:|---:|---:|---:|
| `0` | `0.982` | `0.009` | `0.981` | `0.977` |
| `1` | `0.013` | `0.980` | `0.991` | `0.014` |
| `2` | `0.009` | `0.983` | `0.992` | `0.011` |
| `3` | `0.009` | `0.983` | `0.989` | `0.004` |
| `4` | `0.007` | `0.984` | `0.988` | `0.002` |
| `5` | `0.007` | `0.984` | `0.988` | `0.002` |
| `6` | `0.007` | `0.984` | `0.988` | `0.002` |
| `8` | `0.007` | `0.984` | `0.988` | `0.002` |

---

## 5. Verification Command

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/compression-spillover-trial -v
```
