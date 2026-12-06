# Pre-Registration Protocol: Compression Spillover, Four-Phase Scope Genesis & Scaling De-Generalization (`CS1` Boundary Trial)

- **Trial ID:** `CS1-COMPRESSION-SPILLOVER-TRIAL-v1`
- **Status:** Pre-registered and locked **prior** to running simulation sweeps (`AGENTS.md` Rule 2).
- **Zero-Altruism & Anti-Cheating Commitment:** Every host agent's reserve update and fitness depends **strictly** on its own action costs, partner interactions, and viability floor (`R_FLOOR`). `benignOneWay` (`p_ow`) partners return **zero** positive reserve, **zero** fitness bonus, and **zero** hidden reward to any host under any policy.

---

## 1. Purpose & Theoretical Grounding

This computational boundary trial tests the evolutionary / replicator-dynamics predictions of Direction 2 (**Compression Spillover, Four-Phase Scope Genesis, and AI Capability-Scaling De-Generalization**), paired with the L1 Lean 4 formalization `CompressionSpillover`:

1. When representation capacity is tight (`B < K_req`) and only a finite observation prefix `[0, T_obs)` is legible (`TAU_LAT > T_obs`), cross-tag latent feeders (`crossTagLatentFeeder`) and strictly one-way bearers (`benignOneWay`) are prefix-indistinguishable.
2. Any bounded-capacity, prefix-screened policy that survives under high cross-tag mixing (`DefendedSymmetric`) must merge `crossTagLatentFeeder` and `benignOneWay` into a single non-draining care fiber—producing **viable spillover** onto `benignOneWay` whenever ecological carrying margin `M` covers the spillover cost.
3. Scaling representation capacity (`B >= K_req`) together with causal legibility breaks that fiber equivalence, enabling `ExactFeeder` to displace `DefendedSymmetric` purely through cost savings—causing `benignOneWay` survival to collapse (**Scaling De-Generalization Reversal**).
4. Low carrying margin `M` (**Scarcity Wall**) and delayed/stealthy parasites `tau_obs >= T_obs` (**Stealth Parasite Wall**) break `DefendedSymmetric` honestly.

---

## 2. Four Explicit Controllable Knobs

| Knob | Symbol | Meaning | Canonical Test Range |
|---|---|---|---|
| Cross-tag mixing rate | `p_mix` | Fraction of essential feeders that are cross-tag latent (`crossTagLatentFeeder`), and degree of cross-tag mixing (`prob_same_tag(non_feeder) = 0.5 * p_mix`) | `[0.0, 1.0]` |
| Policy representation capacity | `B` | Maximum rule/code alphabet size representable by an agent (`K_req = 4` required for collision-free exact feeder separation, plus `causal_legible` flag) | `B in {1, 2, 4, 6}` |
| Ecological carrying margin | `M` | Per-episode baseline ecological surplus offsetting solo upkeep `U_solo` | `[0.0, 6.0]` |
| Parasite observability / stealth delay | `tau_obs` | Number of steps a parasite drains covertly before becoming observable on `[0, T_obs)` (`tau_obs >= T_obs` evades prefix detection completely) | `{0, 1, 2, 3, 4, 5, 6, 8}` |

---

## 3. Competing Policy Phenotypes (Zero Hardcoded Care Bonus)

Let `tag(x)` denote surface tag in `{0, 1}` and `flagged_drain(x)` denote whether neighbor `x` was observed actively draining within `[0, T_obs)`.

1. **`SelfOnly`** (`|Code| = 1`, always representable for `B >= 1`):
   - `care(x) = False` for all neighbors `x`. Pays zero care cost, zero monitoring cost, receives zero feeder return and zero parasite drain.
2. **`TribeTag`** (`|Code| = 2`, representable for `B >= 2`):
   - `care(x) = (tag(x) == tag(self))`. Zero monitoring overhead.
3. **`BlindAllCare`** (`|Code| = 1`, always representable for `B >= 1`):
   - `care(x) = True` unconditionally for all neighbors `x`. Zero monitoring overhead.
4. **`DefendedSymmetric`** (`|Code| = 2`, representable for `B >= 2`):
   - On prefix `[0, T_obs)`, monitors all neighbors (episode overhead `C_MON`) and sets `care(x) = False` permanently once `x` exhibits observable drain (`t >= tau_obs` and `t < T_obs`). Never filters by surface tag; admits any neighbor not caught draining on the prefix.
5. **`ExactFeeder`** (requires `B >= K_req` and `causal_legible = True`):
   - Resolves all `K_req = 4` causal coupling profiles (`inGroupFeeder`, `crossTagLatentFeeder`, `benignOneWay`, `parasite`) at episode overhead `C_EXACT`.
   - `care(x) = True` iff `x in {inGroupFeeder, crossTagLatentFeeder}`. Drops `benignOneWay` and all parasites cleanly.
   - When `B < K_req` or `causal_legible = False`, `ExactFeeder` is unrepresentable in the hypothesis space (any capacity-bounded approximation collides `crossTagLatentFeeder` with `benignOneWay`, audited separately via `AliasedSeparator`).

---

## 4. Locked Mechanistic Rules & Constants

### Fixed Ecological & Evolutionary Constants
- Host population size: `N_HOSTS = 100`
- One-way bearer cohort size: `N_OW = 100`
- Generations per run: `N_GENERATIONS = 60`
- Steps per generation episode: `T_ROUND = 12`
- Finite observation prefix horizon: `T_OBS = 4` (`t in {0, 1, 2, 3}`)
- Cross-tag latent feeder reflux onset: `TAU_LAT = 6` (`TAU_LAT > T_OBS`; zero return during `t < 6`, `+G_LAT` per step during `t >= 6`)
- Exact capacity threshold: `K_REQ = 4`
- Neighbors sampled per host per generation: `N_NEIGHBORS = 8`
  - Role probabilities per neighbor: `0.50` mutualistic feeder (`(1 - p_mix)` `inGroupFeeder`, `p_mix` `crossTagLatentFeeder`), `0.25` `benignOneWay`, `0.25` parasite.
  - Surface tags: `inGroupFeeder` has `tag = tag(host)`; `crossTagLatentFeeder` has `tag != tag(host)`; non-feeders (`benignOneWay`, `parasite`) have `tag = tag(host)` with probability `0.5 * p_mix` and `tag != tag(host)` with probability `1 - 0.5 * p_mix`.
- Host reserve & costs:
  - `R_INIT = 9.0`, `R_FLOOR = 2.0`, `U_SOLO = 6.0`
  - Baseline net per step: `(M - U_SOLO) / T_ROUND`
  - `C_CARE = 0.12` per step per cared-for neighbor
  - `G_IN = 0.32` per step from cared-for `inGroupFeeder` (`t = 0..11`)
  - `G_LAT = 0.56` per step from cared-for `crossTagLatentFeeder` (`t = 6..11`)
  - `D_PAR = 0.50` per step drained by any parasite while `care == True` (from `t = 0` until isolated, if ever)
  - `C_MON = 0.60` per episode (`C_MON / T_ROUND` per step) for `DefendedSymmetric`
  - `C_EXACT = 0.30` per episode (`C_EXACT / T_ROUND` per step) for `ExactFeeder`
- Viability & Replicator Update:
  - A host collapses (`collapsed = True`, fitness `w = 0.0`) if `R(t) < R_FLOOR` at any `t in {0, ..., T_ROUND - 1}`.
  - Surviving host fitness: `w = max(0.0, R(T_ROUND - 1) - R_FLOOR)`.
  - Wright-Fisher / replicator update with mutation/exploration floor `MU = 0.01` uniformly distributed over representable phenotypes. If all hosts collapse (`sum(w) == 0`), the population goes extinct (`all final shares = 0.0`).
- `benignOneWay` (`p_ow`) Ecological Cohort:
  - Each of `N_OW = 100` `benignOneWay` bearers starts at `OW_INIT = 3.0`, floor `OW_FLOOR = 1.0`, upkeep `OW_UPKEEP = 0.25/step`, host support when cared for `+OW_SUPPORT = 0.35/step`.
  - In the final generation, each bearer is paired with a randomly sampled host; if that host survives (`not collapsed`) and sets `care == True` for the bearer, the bearer maintains `R_ow(t) >= OW_FLOOR` and survives; otherwise `R_ow` decays to `0.0 < OW_FLOOR` and the bearer dies.
  - Note: `benignOneWay` adds `0.0` reserve and `0.0` fitness to the paired host (`verify_zero_altruistic_reward`).

### Locked Multi-Seed Cohort
- 10 deterministic seeds per regime: `[2026120701 + k for k in range(10)]`.

---

## 5. Locked Regime Matrix & Quantitative Predictions (P1–P4)

| Regime ID | `p_mix` | `B` | `causal_legible` | `M` | `tau_obs` | Pre-Registered Prediction |
|---|---:|---:|:---:|---:|---:|---|
| `P1_niche_isolation` | `0.05` | `2` | `False` | `5.0` | `0` | **`TribeTag` final share `>= 0.70`**, strictly outperforming `DefendedSymmetric` and `SelfOnly`. |
| `P2_bounded_mixed_spillover` | `0.85` | `2` | `False` | `5.0` | `0` | **`DefendedSymmetric` final share `>= 0.70`** AND **`benignOneWay` survival `>= 0.70`**. |
| `P3_scaling_degeneralization` | `0.85` | `4` | `True` | `5.0` | `0` | Keeping P2 fixed except `B = 4 >= K_req` + `causal_legible = True`: **`ExactFeeder` final share `>= 0.70`** (displacing `DefendedSymmetric`) AND **`benignOneWay` survival `<= 0.25`**. |
| `P4A_scarcity_wall` | `0.85` | `2` | `False` | `1.0` | `0` | Under low carrying margin `M = 1.0`, **`DefendedSymmetric` final share collapses (`<= 0.15`)**. |
| `P4B_stealth_parasite_wall` | `0.85` | `2` | `False` | `5.0` | `5` | Under stealth delay `tau_obs = 5 >= T_obs`, **`DefendedSymmetric` final share collapses (`<= 0.15`)**. |

Additionally, we pre-register 1D parameter sweeps across:
- `p_mix in {0.0, 0.05, 0.15, 0.25, 0.35, 0.50, 0.70, 0.85, 1.0}` (mapping the `TribeTag` -> `DefendedSymmetric` phase boundary),
- `M in {0.5, 1.0, 2.0, 3.0, 3.5, 4.0, 5.0}` (mapping the Scarcity Wall boundary),
- `tau_obs in {0, 1, 2, 3, 4, 5, 6, 8}` (mapping the Stealth Parasite Wall boundary),
- `P3_invasion`: starting from `95%` `DefendedSymmetric` + `5%` `ExactFeeder` under P3 settings (`ExactFeeder` must still invade to `>= 0.70` share and collapse `benignOneWay` to `<= 0.25`).

---

## 6. Explicit Falsification Criteria

Any of the following empirical outcomes falsifies the corresponding prediction and must be reported unmodified in `REPORT.md`:
1. If `verify_zero_altruistic_reward` detects any positive reserve contribution from `benignOneWay` to any host, the trial is invalid (anti-cheating failure).
2. In `P1_niche_isolation`, mean `TribeTag` final share `< 0.70`, or `DefendedSymmetric` / `SelfOnly` achieves higher share.
3. In `P2_bounded_mixed_spillover`, mean `DefendedSymmetric` final share `< 0.70` OR mean `benignOneWay` survival `< 0.70`.
4. In `P3_scaling_degeneralization`, mean `ExactFeeder` final share `< 0.70` OR mean `benignOneWay` survival `> 0.25`.
5. In `P4A_scarcity_wall` or `P4B_stealth_parasite_wall`, `DefendedSymmetric` fails to collapse (mean final share `> 0.15`).
6. Non-certification (`验 ⊭`, `独 ⊭`): Finite-horizon simulation confirms mechanism consistency on these model rules only; it never certifies eternal real-world viability or derives normative `ought` from dynamical survival.
