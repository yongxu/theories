# Held-Out Results: `t3_frustration_gluing` (`1.0.0`)

*Executed `2026-12-05T19:48:38Z` against `FREEZE-SPEC.json` frozen `2026-12-05T19:48:29Z` (`N = 80`/arm, seeds `75301..75380`). Criteria matched: **4/4**.*

| Criterion | Status | Key Metrics |
|---|---|---|
| `H-T3-1` | **SUPPORTED** | `{"floor_violations": 0, "equal_attains_rate": 1.0, "wolf_ratio_is_length_rate": 1.0, "descent_reaches_floor_rate": 1.0, "median_random_ratio_by_length": [2.470161, 4.319607, 7.096979, 13.338893, 25.64702, 45.86495]}` |
| `H-T3-2` | **SUPPORTED** | `{"holonomy_potential_agreement": 1.0, "planted_potential_rate": 1.0, "antiferro_frustrated_rate": 1.0, "min_le_cycles_rate": 1.0, "antiferro_mean_unsat_fraction": 0.123214}` |
| `H-T3-3` | **SUPPORTED** | `{"formula_agreement_rate": 1.0, "min_spike": 0.0, "eligible_far": 47, "far_dead_zone_rate": 1.0, "cycle_far_law_rate": 1.0, "cycle_far_spike_by_length": [0.0, 0.5, 1.0, 2.5, 4.0, 7.0], "cycle_adjacent_flat_rate": 1.0}` |
| `H-T3-4` | **SUPPORTED** | `{"greedy_ground_rate": 0.0125, "cluster_full_ground_rate": 1.0, "bounded_ground_rate": 0.45, "bounded_failure_structure_rate": 1.0, "energy_floor_rate": 1.0, "n10": 79, "n01": 0, "mcnemar_p": 3.308722450212111e-24, "natural_greedy_trap_rate": 0.4375, "natural_pair_rescues": 0}` |


## Walls and reported-only metrics

- **Bounded-cluster failure arm (`cluster_bounded_J1`, declared):** ground rate `0.45`, `44` failures, residual-wall histogram `{"1": 36, "3": 39, "5": 5}`. A nonlocal move of bounded reach removes only adjacent pairs of unmet bonds.
- **Flat-valley wall (declared):** `6160` pairs of cycle ground states with neighbouring unmet edges, flat rate `1.0`; on the cubic instances `0` evaluated pairs differ on a set with no internal edge (largest spike `0.0`). The dead zone is not universal: compromises that differ on a set with no internal edge interpolate at no cost, and on the triangle every pair is of that kind once the global flip is allowed.
- **Natural-glass wall (declared):** on the 14-vertex cubic all-disagreement graphs, single-flip descent stays above the exact minimum in `0.4375` of seeds (mean excess `0.65`); adding edge-pair cluster moves leaves `0.4375` (mean excess `0.65`, rescues `0`). No block structure is given there, and the block-run move of the ring has no counterpart.
- **Scope:** finite seeds on synthetic instances; nothing here certifies a property of any system beyond the instances run.
