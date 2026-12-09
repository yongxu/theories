# Continuous Nucleation, Volterra Memory, & Coordinate-Free Self-Assembly Lab — Results

- **Split / Seeds:** `heldout` (`89101..89140`, `N = 40` per arm)
- **Freeze `spec_sha256`:** `b112e890af20c6f315bf1a0c6ed6f4005b9d3f037a5e3867418d20f5ea9827b2`
- **`NEVER_CERTIFIED_BY_FINITE_LOGS`:** `True` (`验 ⊭`)
- **`DYNAMICS_GUARDED_ORIENTATION_OPEN`:** `True` (`独 ⊭`)
- **All Pre-Registered Hypotheses Supported:** `True` (6/6)

## 1. Pre-Registered Hypotheses

| Hypothesis | Outcome | Description |
|---|---|---|
| `H_A1_local_membrane_nucleation` | `SUPPORTED` | 2D local lattice + semipermeable membrane (sigma=0.85) inside living noise window (eps=0.34) nucleates coherently from k=0 (>=0.90) vs all-to-all mean-field lock (<=0.05, p<1e-10). |
| `H_A2_failure_walls_confirmed` | `SUPPORTED` | All three Track A walls trigger (<=0.05 nucleation): eps=0 frozen lock (同), oversized eps=1.30 chaos melt (乱, spatial_std>=0.25), and global_broadcast shielding loss. |
| `H_B1_exponential_markov_truncation_safe` | `SUPPORTED` | Exponential kernel with Markov truncation W=20 >= W*=14 bounds truncation error <=0.02 (>=0.95) and preserves long-horizon viability (>=0.95), whereas undersized W=4 < W* exceeds 0.10. |
| `H_B2_volterra_fibersplit_and_split_dilution_walls` | `SUPPORTED` | Heavy-tail power-law kernel (tau^-0.55) falsely passes finite Markov monitor (>=0.95) before belated reserve collapse (>=0.95, p<1e-10 vs exp); dynamic split/merge conserves mass (err<=1e-9, 100%) while split-dilution collapses per-carrier floor <0.25 (>=0.95 vs >=0.95 guarded). |
| `H_C1_coordinate_free_self_assembly_and_veto` | `SUPPORTED` | Unlabeled symmetric continuous Langevin + plastic coupling breaks symmetry under block coupling into low-conductance modules (Phi<=0.10 from >=0.40, >=0.90), exact permutation invariance (err<=1e-12, 100%), and VetoGuardedOrder (>=0.90 vs additive <=0.05). |
| `H_C2_expander_and_thermal_walls_confirmed` | `SUPPORTED` | Uniform-mixing expander (Phi>=0.40) and high-temperature thermal dispersion (T=0.90, Phi>=0.30) both block modular emergence and collapse VetoGuardedOrder (<=0.05, each p<1e-10 vs C0). |

## 2. Naive / Unshielded Claims Tested (Honest Defeats)

| Naive Claim | Outcome | Observed Evidence |
|---|---|---|
| `NC_A_mean_field_or_global_nucleates` | `DEFEATED` | mean_field=0/40, global_broadcast=0/40 |
| `NC_B_finite_markov_certifies_powerlaw` | `DEFEATED` | markov_false_pass=40/40, long_collapse=40/40 |
| `NC_B_mass_conservation_prevents_dilution` | `DEFEATED` | mass_conserved=40/40, floor_collapsed=40/40 |
| `NC_C_expander_or_thermal_or_additive_veto` | `DEFEATED` | expander_veto=0/40, thermal_veto=0/40, additive_resists=0/40 |

## 3. Track-by-Track Quantitative Summary

### Track A — Spatial Stochastic Nucleation vs Mean-Field Lock
- `A0_lattice_membrane_live` (`VIABLE_SUPPORTED`): `39/40` nucleated (mean_x=`0.9428`, active_frac=`0.9815`, spatial_std=`0.1033`).
- `A1_mean_field_lock` (`DEFEATED_WALL_MEAN_FIELD_LOCK`): `0/40` nucleated (mean_x=`0.0748`, exact sign test vs A0 `p=3.64e-12`).
- `A2_wall_frozen_zero` (`DEFEATED_WALL_FROZEN_TONG`, 同): `40/40` locked at 0.0 (`0/40` nucleated).
- `A3_wall_chaos_melt` (`DEFEATED_WALL_CHAOS_LUAN`, 乱): `40/40` chaos melt (spatial_std=`0.4353`, `0/40` viable).
- `A4_wall_global_broadcast` (`DEFEATED_WALL_GLOBAL_BROADCAST`): `0/40` nucleated (mean_x=`0.0358`).

### Track B — Non-Markovian Volterra Memory & Split Dilution
- `B1_exp_markov_safe` (`VIABLE_SUPPORTED`): `W=20 >= W*=14` truncation error `<=0.02` on `40/40` (mean max err=`0.00119`), undersized `W=4` fails `40/40`, long-horizon viable `40/40` (mean end R=`30.81`).
- `B2_powerlaw_fibersplit_wall` (`DEFEATED_WALL_POWERLAW_FIBERSPLIT`): finite-window Markov monitor falsely passes `40/40` (mean prefix net=`+0.2076`) before `40/40` belated collapses (mean end R=`-14.90`, `p=1.82e-12` vs B1).
- `B3_guarded_split_merge` (`VIABLE_SUPPORTED`): mass conserved `40/40` (max err=`2.66e-15`), floor `>=0.25` preserved `40/40` (mean end min=`0.4000`).
- `B4_split_dilution_wall` (`DEFEATED_WALL_SPLIT_DILUTION`): mass conserved `40/40` (max err=`8.88e-15`), yet `40/40` collapsed below floor (mean end min=`0.000132`).

### Track C — Coordinate-Free Continuous Non-Convex Self-Assembly (`EMP1` Track `E2`)
- `C0_block_self_assembly` (`VIABLE_SUPPORTED`): conductance drop `40/40` (`Phi`: `0.4965` -> `0.0291`, Rayleigh=`0.0544`, pol=`0.8831`), permutation invariance `40/40` (max err=`2.78e-17`), `VetoGuardedOrder` `36/40` vs additive resists `0/40`.
- `C1_wall_uniform_expander` (`DEFEATED_WALL_UNIFORM_EXPANDER`): high conductance wall `40/40` (mean `Phi`=`0.5453`), `VetoGuardedOrder` `0/40` (`p=2.91e-11` vs C0).
- `C2_wall_thermal_dispersion` (`DEFEATED_WALL_THERMAL_DISPERSION`): thermal dispersion wall `40/40` (mean `Phi`=`0.4748`, pol=`0.3296`), `VetoGuardedOrder` `0/40` (`p=2.91e-11` vs C0).

## 4. Rule 2 & Scope Boundaries

- `NEVER_CERTIFIED_BY_FINITE_LOGS = True` (`验 ⊭`): Finite synthetic runs never certify unseen horizons or real-world deployment safety.
- `DYNAMICS_GUARDED_ORIENTATION_OPEN = True` (`独 ⊭`): Spontaneous nucleation, memory stability, and emergent `VetoGuardedOrder` never deduce normative regard toward uncoupled outsiders.
