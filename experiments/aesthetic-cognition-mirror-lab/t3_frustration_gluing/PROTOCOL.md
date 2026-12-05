# Protocol: `t3_frustration_gluing` (`HA2-T3`, `v1.0.0`)

**Question.** HA1 proved, for the circle of twelve fifths, that a cycle whose steps cannot all be
pure must carry its defect somewhere, and that spreading it evenly or concentrating it in one wolf
are the two ends of the choice. Track 3 states this for every cycle length and for parity
constraints on any finite cycle (`AestheticCognitionMirror.FrustrationGluingCore`,
`AestheticCognitionMirrorDynamics.FrustrationPhaseBridge`). This lab puts four consequences to
tests that could fail, on instances the Lean does not cover: random graphs, exact ground states,
mean-field midpoints, and descent dynamics.

**What a parity constraint is.** An edge `(u, v)` with defect `d` asks `x[u] XOR x[v] == d`. The
energy of an assignment is its number of unmet edges. The holonomy of a cycle is the XOR of its
defects. The mean-field relaxation replaces spins `±1` by reals in `[-1, 1]` and an edge by
`(1 ± m_u m_v) / 2`, which at hard spins is the unmet count.

## Seeds

| Use | Seeds | Rule |
|---|---|---|
| Held-out, evaluated once after the freeze | `75301..75380` (`N = 80` per arm) | never run before `FREEZE-SPEC.json` exists |
| Unit tests | `98301..98304` | the only seeds `test_lab.py` uses |
| Dev calibration | `98305..98344` | `run_lab.py --calibrate`; thresholds were set from these and from theory |

The three ranges are disjoint; `test_lab.py` and `run_lab.py` both check it.

## Hypotheses and frozen criteria

Each hypothesis is **SUPPORTED** only if every one of its checks holds on the held-out seeds;
otherwise it is **UNEXPECTED** and its failed checks are reported verbatim. Thresholds are the
`PRE_REGISTERED` table of `run_lab.py`, copied into `FREEZE-SPEC.json`.

### `H-T3-1` — arbitrary-length holonomy scaling

For each `L ∈ {3, 5, 7, 12, 19, 31}` and each seed: one holonomy `h` per seed (`0.5 ≤ |h| ≤ 3`,
shared by all lengths), a Gaussian step-error vector shifted to close onto `h`, the equal spread,
the wolf vector, and a closure-preserving descent (average the largest and the smallest step,
`40 L` times).

| Check | Threshold |
|---|---|
| worst-edge error below `|h| / L`, for a closing vector or on a descent path | `0` occurrences |
| the equal spread closes and attains `|h| / L` (`1e-9`) | `100%` |
| the wolf edge carries `L` times `|h| / L` (`1e-9`) | `100%` |
| the descent ends within `1 + 1e-6` of the floor | `100%` |
| median ratio of a random closing vector's worst edge to the floor | strictly increasing in `L` |

The first four are numerical checks of `general_cycle_holonomy_minimax_and_wolf_dichotomy`; a
failure would mean the simulation or the theorem's reading is wrong. The fifth is not a theorem.

### `H-T3-2` — zero holonomy against frustration on random 3-regular graphs

Connected simple 3-regular graphs on `14` vertices (pairing model with rejection), `21` edges, one
graph per seed shared by three arms: `gauge_planted` (defects are the coboundary of a random
potential), `antiferro` (every edge asks for disagreement), `random_sign` (independent fair
defects). Frustrated fundamental cycles are counted along a breadth-first spanning tree; the exact
minimum is found by Gray-code enumeration of all `2^13` assignments with vertex `0` pinned.

| Check | Threshold |
|---|---|
| (no frustrated fundamental cycle) ⟺ (exact minimum is `0`), all `240` instances | `100%` |
| `gauge_planted` has minimum `0` | `100%` |
| `antiferro` has minimum at least `1` | at least `95%` |
| exact minimum is at most the number of frustrated fundamental cycles | `100%` |
| mean exact unmet fraction of `antiferro` | in `[0.09, 0.16]` |

### `H-T3-3` — the interpolation dead zone, and where it is absent

Two exact ground states `A`, `B` are averaged spin by spin, `B` first replaced by its global flip
when that copy is nearer to `A` (the global flip leaves every constraint as it was, so this is the
conservative choice: it never makes a pair look farther apart). With `S` the set where they
differ, `e_in` the edges inside `S` and `u_in` the unmet ones among them, the derived spike is

    energy(midpoint) - ground energy = (e_in - 2 u_in) / 2.

Cubic part: on the `antiferro` instances, the farthest pair of ground states (largest distance up
to the global flip; eligible when that distance is at least `2`) and up to `30` sampled pairs.
Cycle part: on cycles of every `L ∈ {3, 5, 7, 12, 19, 31}` with random defects forced to odd
holonomy, the `L` ground states (one unmet edge each), all pairs with neighbouring unmet edges,
the farthest pair, and one sampled pair.

| Check | Threshold |
|---|---|
| the spike equals the formula (`1e-9`) on every evaluated pair, both parts | `100%` |
| no midpoint is below the ground energy | spike at least `-1e-9` |
| eligible cubic instances | at least `40` of `80` |
| the farthest cubic pair's midpoint is strictly worse than both endpoints | at least `80%` of eligible |
| the farthest cycle pair has spike `(⌊L/2⌋ - 1) / 2`, and the sampled pair `(d - 1) / 2` | `100%` |
| **flat-valley wall:** cycle ground states with neighbouring unmet edges are one flip apart and their midpoint costs nothing | `100%` |

The wall is part of the hypothesis, not an exception to it: the dead zone is a property of pairs
whose difference set holds met edges. At `L = 3` every pair of ground states is one flip apart up
to the global flip, so the triangle has no dead zone unless a reference spin is held fixed, which
is the setting of `frustrated_pareto_interpolation_dead_zone` (third voice pinned; spike `1/2`,
checked in `test_lab.py`).

### `H-T3-4` — `WALL-T3`: greedy descent, cluster moves, and two failure walls

Block ring: `13` fully connected agreement blocks of `5` spins (`65` spins, `143` edges), joined
in a ring by one bond between random spins of consecutive blocks, the ring defects forced to odd
sum. No assignment meets every edge and the exact minimum is `1` (the odd-cycle obstruction, at
block level). One random initial assignment per seed, shared by three arms:

* `greedy_single_flip` — steepest strict descent by single spin flips;
* `cluster_full` — the same, then strict descent by flipping runs of `1..6` whole blocks;
* `cluster_bounded_J1` — the same with runs of one block only (**declared failure arm**).

Natural glass: the `antiferro` cubic graph of the seed, where no block structure is given;
single-flip descent from a random assignment, then descent that may also flip both ends of an
edge (**declared failure wall**: at a single-flip local minimum of a 3-regular graph every vertex
has at most one unmet edge, so no pair move can improve).

| Check | Threshold |
|---|---|
| `greedy_single_flip` reaches energy `1` | at most `10%` |
| `cluster_full` reaches energy `1` | at least `95%` |
| `cluster_bounded_J1` reaches energy `1` | at most `60%` |
| each `cluster_bounded_J1` failure ends with at least `3` unmet ring bonds, no two adjacent | `100%` of failures |
| final energy at least `1`, every arm and seed | `100%` |
| exact two-sided McNemar test, `cluster_full` against `greedy_single_flip` | `p < 0.001` |
| natural glass: single-flip descent stays above the exact minimum | at least `20%` of seeds |
| natural glass: seeds where edge-pair moves lower the energy further | `0` |

## Procedure

1. Write `sim.py`, `run_lab.py`, `test_lab.py`; run the unit tests on `98301..98304`.
2. Run `run_lab.py --calibrate` on `98305..98344`; set the thresholds from it and from theory.
3. Write this file; run `run_lab.py --freeze`, which records the SHA-256 of `PROTOCOL.md`,
   `sim.py`, `run_lab.py`, `test_lab.py` and the criteria in `FREEZE-SPEC.json`, and commit the
   freeze.
4. Run `run_lab.py` once. It refuses to start if a frozen file or the criteria changed, evaluates
   `75301..75380`, and writes `results.json` and `RESULTS.md`.
5. Nothing frozen is edited afterwards. A result that does not match is reported as
   **UNEXPECTED** with its failed checks; a later change is a new version with a new freeze.

## Calibration record (dev seeds `98305..98344`, before the freeze)

| Quantity | Dev value | Threshold chosen |
|---|---|---|
| `antiferro` mean unmet fraction | `0.126` (minima `2`: 19, `3`: 16, `4`: 5) | band `[0.09, 0.16]` |
| `antiferro` frustrated | `40/40` | at least `95%` |
| eligible cubic instances | `26/40` | at least `40` of `80` |
| farthest-pair dead zone among eligible | `26/26` | at least `80%` |
| `greedy_single_flip` ground rate | `0/40` | at most `10%` |
| `cluster_full` ground rate | `40/40` | at least `95%` |
| `cluster_bounded_J1` ground rate | `16/40` | at most `60%` |
| natural-glass greedy trap rate | `18/40` | at least `20%` |

**One design change was made before the freeze, from the calibration run.** The first draft tested
the flat-valley wall on cubic ground states one flip apart. The calibration showed none exist, and
the reason is exact: on a 3-regular graph a single flip changes the energy by an odd number, so two
ground states are never one flip apart. The wall was moved to the odd-holonomy cycles, where
ground states one flip apart exist at every length and the spike has a closed form, and the
natural-glass comparison, first planned as reported-only, became a declared wall once the reason
edge-pair moves cannot help was seen. No held-out seed had been evaluated.

## What this lab does not show

Finite seeds on synthetic instances certify nothing beyond the instances run. The first four
checks of `H-T3-1`, the agreement and bound checks of `H-T3-2`, the formula and law checks of
`H-T3-3` and the floor check of `H-T3-4` are numerical confirmations of statements that have
proofs or short derivations; a pass adds no evidence that an instrument, a style or a mind is such
a system. The statistical content is the rest: how often random cubic graphs are frustrated and
by how much, how often a far pair of compromises has a dead zone, how often greedy descent is
trapped, and how far a bounded nonlocal move gets. Which compromise is preferable is not a
question this lab asks; `frustration_mechanics_never_entails_value_selection` proves the
mechanics leaves it open.
