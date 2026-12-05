# HA2-T3 — Frustration, cycle holonomy at every length, and the interpolation dead zone

*Phase 1 memo, 6 December 2026. Branch `antigravity/ha2-t3-frustration-gluing-20261206`.*

**The question.** HA1 found that twelve pure fifths cannot close on seven octaves, and that the
comma must go somewhere: spread evenly, or concentrated in one wolf. Is that a fact about twelve
and about fifths, or the case `L = 12` of something that holds of every closed cycle of local
demands?

**The answer.** It is the general case. A cycle of local demands can all be met exactly when its
holonomy vanishes; when it does not, the least that must be left unmet is fixed by the cycle, where
it is left is free, and averaging two ways of leaving it can be worse than either. Which way to
leave it is not decided by the mechanics.

## Proved (Lean 4 — written, **not compiled**)

`EXACT_LEAN=0` held for this phase: neither file has been through `lean` or `lake`. Every statement
below is what the source states; whether it elaborates is for the Phase 2 build to say. Both files
are free of `sorry`, `admit`, `axiom`, `unsafe`, `opaque`, `partial`, `native_decide` by text scan.

### `AestheticCognitionMirror.FrustrationGluingCore` (L1; imports `Becoming.LinearGluing`, `HarmonyAesthetics.HarmonyCore` only; written to the `Init`-only, zero-axiom discipline)

| Theorem | What it states |
|---|---|
| `zero_holonomy_iff_potential_witness` | For a nonempty list of `Bool` edge defects around a cycle (any length): a spin assignment whose coboundary is exactly those defects exists **iff** the XOR of the defects is `false`. The witness is built by integrating along the cycle (`potential_witness_gauge`: from either starting spin). |
| `odd_holonomy_cycle_frustration_exactly_one_edge` | If the holonomy is `true`: no assignment meets every edge, and some assignment misses exactly one (`hamming_walk_integrate` gives the count for every integration). |
| `frustrated_triangle_no_zero_discrepancy` | Triangle, any three defects with odd XOR: no `a b c` satisfies all three constraints; every assignment has discrepancy `≥ 1`; some assignment has discrepancy exactly `1`. `frustrated_triangle_no_spin_potential` is the `Fin 3 → Bool` form; `antiferromagnetic_triangle_frustrated` the all-disagree case. |
| `general_odd_cycle_gluing_contradiction` | For every `L` and every defect function `δ` with odd holonomy over the `L` edges: `FrustratedCycle L δ`, i.e. the `Becoming.LinearSystem` `oddCycleDefectSystem L δ` has a witness list that `Contradicts` it, no reading meets every edge, and the number of edges any reading meets is at most `L - 1`. |
| `comma_cycle_as_concentrated_defect_case`, `pythagorean_twelve_cycle_frustrated` | HA1's comma cycle is the defect function concentrated on one edge: for `N ≥ 2` and odd `H`, `FrustratedCycle N (concentratedDefect (isOdd H))`, stated beside HA1's own `cycleCommaLinearSystem` contradiction; at `N = 12` it is the twelve-fifth circle. `antiferromagnetic_odd_cycle_frustrated`: every odd cycle of all-disagree edges. |

### `AestheticCognitionMirrorDynamics.FrustrationPhaseBridge` (L2; Mathlib, `Becoming.EvaluativeIndependence`, the L1 file, `HarmonyAesthetics.HarmonyPhaseTransitions`)

| Theorem | What it states |
|---|---|
| `general_cycle_holonomy_minimax_and_wolf_dichotomy` | For `L ≥ 2`, `h : ℝ`, `e : Fin L → ℝ` with `∑ e i = h`: (a) some edge has `|h|/L ≤ |e i|`, so `|h|/L ≤ worstEdgeError e`; (b) the equal spread closes onto `h` and has worst-edge error exactly `|h|/L`; (c) if every edge but `i₀` is `0`, then `|e i₀| = |h| = L · (|h|/L)` and that is the worst-edge error; (d) for `h ≠ 0`, `|h|/L < |h|`. `cycle_minimax_value_isLeast`: `|h|/L` is the least attainable worst-edge error. |
| `pythagorean_twelve_cycle_as_holonomy_case` | The statements of HA1's `temperament_minimax_lower_bound`, `equal_temperament_attains_minimax` and `wolf_fifth_concentration_tradeoff`, obtained from the general theorems at `L = 12`, `h = pythagoreanComma` and the comma's positivity. |
| `frustrated_pareto_interpolation_dead_zone` | On the surface `triangleFrustration p = 1 + (1 - p.1)(1 - p.2)/2` (the frustrated triangle, third voice pinned at `-1`, the other two relaxed to reals): the value is `≥ 1` where both coordinates are `≤ 1`; the compromises `(1, -1)` and `(-1, 1)` are distinct and both attain `1`; every strict convex combination of them is strictly worse than both; the midpoint has value `3/2`. With it: `triangleFrustration_eq_floor_iff` (the floor is exactly the two lines `p.1 = 1`, `p.2 = 1`), `triangleFrustration_hard_spin_eq_discrete` (at `±1` it is the L1 discrepancy count), `interpolation_midpoint_pareto_dominated`, `compromise_endpoints_pareto_optimal`, `triangleFrustration_floor_needs_box`. |
| `frustration_mechanics_never_entails_value_selection` | For `L ≥ 2`, `h ≠ 0`: the mechanics (closure and the minimax bound) is `Independent` of the tuning value; it holds of the equal spread and of the wolf tuning alike; each is what one value selects and not what the other selects; hence, by `Independent.not_entails_dep`, the mechanics does not entail what is selected. |

**Rule 4 reading.** HA1's `L = 12` results are now cases: the minimax triple by derivation
(`pythagorean_twelve_cycle_as_holonomy_case`), the gluing obstruction by citation beside the
general system (no isomorphism between the two linear systems is constructed — see Walls).

## Empirical (`t3_frustration_gluing` lab `v1.0.0`)

Frozen at commit `b75a8b3542` (`FREEZE-SPEC.json`, `2026-12-05T19:48:29Z`) before any held-out seed
was evaluated; held-out seeds `75301..75380`, `N = 80` per arm, run once. **4/4 criteria matched.**
`29` unit tests pass under `python3 -B -O -m unittest discover` (dev seeds `98301..98304` only).

| Hypothesis | Held-out result |
|---|---|
| `H-T3-1` holonomy scaling, `L ∈ {3, 5, 7, 12, 19, 31}` | `0` floor violations in `480` runs and their descent paths; equal spread attains, wolf carries `L×`, descent ends at the floor, all `100%`; median random-compromise ratio `2.47, 4.32, 7.10, 13.34, 25.65, 45.86`, increasing in `L`. |
| `H-T3-2` random 3-regular graphs, `14` vertices | (no frustrated fundamental cycle) ⟺ (exact minimum `0`) in `240/240`; planted `80/80` satisfiable; all-disagree frustrated `80/80`; minimum `≤` frustrated cycles `100%`; mean exact unmet fraction `0.123` (band `[0.09, 0.16]`). |
| `H-T3-3` interpolation | spike `= (e_in − 2u_in)/2` on every evaluated pair; never below ground; `47` eligible cubic instances, far-pair dead zone in `47/47`; cycle far-pair spike `0, 0.5, 1, 2.5, 4, 7` `= (⌊L/2⌋ − 1)/2`; neighbouring cycle ground states flat in `6160/6160`. |
| `H-T3-4` / `WALL-T3`, block ring (`65` spins) | greedy single-flip reaches the minimum in `1/80`; full block-run cluster moves `80/80` (McNemar `p = 3.3e-24`); no arm below energy `1`. |

Of these, only some are statistical findings: how frustrated random cubic graphs are, how often a
far pair has a dead zone, how often greedy is trapped, how far a bounded move gets. The floor,
agreement, formula and law checks are numerical confirmations of statements with proofs or short
derivations, and are worth what a second, independent computation is worth.

## Open / Walls

* **Not compiled.** The single largest open item. The L2 file was written blind against the pinned
  Mathlib sources; several steps carry `first | … | …` fallbacks for that reason. It imports
  `Mathlib.Analysis.SpecialFunctions.Log.Basic` and `Mathlib.Tactic` (the set HA1's L2 builds with)
  rather than bare `Mathlib`, to add no new import surface against `Becoming.*`. Phase 2 also has to
  register the `AestheticCognitionMirror` library; no lakefile or manifest was touched here.
* **Declared failure arm — bounded cluster move.** `cluster_bounded_J1` (single-block flips only)
  reaches the minimum in `36/80`; all `44` failures end with `≥ 3` unmet ring bonds, no two
  adjacent. A nonlocal move of bounded reach removes only neighbouring pairs.
* **Declared wall — natural glass.** On the cubic all-disagree graphs greedy descent stays above the
  exact minimum in `35/80` seeds, and edge-pair cluster moves rescue `0`: at a single-flip local
  minimum of a 3-regular graph each vertex has at most one unmet edge, so no pair move can gain.
  The block-run move that solves the ring has no counterpart where no blocks are given.
* **Declared wall — the dead zone is not universal, and on the triangle it needs the pin.** Pairs
  of ground states whose difference set holds no met edge interpolate at no cost. On the triangle
  every pair is of that kind once the global flip is allowed, so the Lean dead zone is a statement
  about a fixed reference voice. The general spike formula is lab-tested, not proved in Lean.
* **One pre-freeze design change**, from the dev calibration seeds and recorded in `PROTOCOL.md`:
  the flat-valley wall was first planned on cubic ground states one flip apart; none exist (a flip
  changes the energy by an odd number at odd degree), so the wall was moved to the cycles.
* **Not proved:** an isomorphism between `oddCycleDefectSystem` and HA1's `cycleCommaLinearSystem`;
  the frustration index of a general graph (single cycles only); holonomy beyond `ℤ/2` in L1 and
  beyond the worst-edge cost in L2; that any instrument, style or mind is such a cycle
  (Non-Entailment 1); any preference between equal spread and wolf (Non-Entailment 2, proved as
  such).

## How to check

    python3 -B -O -m unittest discover -s experiments/aesthetic-cognition-mirror-lab/t3_frustration_gluing -v
    python3 -B -O experiments/aesthetic-cognition-mirror-lab/t3_frustration_gluing/run_lab.py   # re-verifies the freeze, re-runs held-out

Checks run in this phase: the lab's `29` unit tests and its one held-out run; text scans of both
Lean files for the hygiene gates. Deliberately not run: `lean`/`lake`, the anti-drift gate suite,
any other test suite.
