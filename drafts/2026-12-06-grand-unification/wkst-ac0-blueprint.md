# WKST1 / GU0 Track A — Blueprint: Quantitative Leakage BGK and `QNC^0 ⊄ AC^0`

*Draft of 6 December 2026. Track A of GU0 (Direction A: `BGK1 × KRW1 → WKST1`). Phase 1: Lean text
and Lean-free checks only; no Lean or Lake process has run on these files.*

## The question

`BGK1` (`QuantumShallowAdvantage`, #112 on local main) proves that a shallow quantum circuit wins a
relation that a classical circuit whose light cones are isolated cannot win with certainty. It says
nothing when the classical light cones are *not* isolated, and nothing about `AC^0`, where gates have
unbounded fan-in and the light cone is the whole input. Track A asks two things:

* **A1:** can the binary dichotomy *isolated / not isolated* become a curve, so that a classical
  strategy whose hidden variable carries a little information about the input still provably loses?
* **A2:** can the separation be pushed from `NC^0` up to `AC^0`, as Watts–Kothari–Schaeffer–Tal
  (WKST, STOC 2019, arXiv:1906.08890) did on paper, with the classical lower-bound machinery
  (Håstad's switching lemma, `Parity ∉ AC^0`) factored as a reusable classical module?

## What the Lean text states, module by module

Package: `experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ac0-advantage/`.
Imports go downward only: `QuantitativeLeakageBGK` imports `QuantumShallowAdvantage.ClassicalLightCone`
(`BGK1`) and `KRWComposition.FrontierBridge` (`KRW1`); `AC0SwitchingWall` imports Mathlib only;
`WKSTSeparation` imports Mathlib only; the root imports the three.

### Pillar A1 — `QuantitativeLeakageBGK` (`BGK1 × KRW1.SC5`)

A *leaky* strategy is a hidden variable `l` with weights, a posterior `post l` on the game inputs
whose mixture is uniform, and a deterministic response per `l`. Its leakage `B` is the mutual
information `∑ weight l · KL(post l ‖ uniform)`.

| Theorem | Statement |
|---|---|
| `leaky_dv_win_bound` | every response wins on at most a fraction `ω` of inputs ⇒ `c · win ≤ B + log(ω e^c + 1 − ω)` for every `c > 0` (via `ProbabilityCore.DonskerVaradhan.dv_legendre_le`) |
| `leaky_perfect_win_requires_leakage` | `win = 1` ⇒ `B ≥ log(1/ω)`; each posterior lives on its won set and `KRWComposition.kl_support_density_lower_bound` (`SC5`) gives `e^{−KL} ≤ ω` |
| `leaky_win_lt_one_of_leakage_lt` | `B < log(1/ω)` ⇒ `win < 1` |
| `leaky_zero_leakage_win_le` | `B = 0` ⇒ `win ≤ ω` (the isolated limit) |
| `ghz_local_won_density` | `BGK1`'s `ghz_local_strategy_win_count_le_three` read as density `3/4` |
| `leaky_ghz_win_lt_one`, `leaky_pauli_framed_win_lt_one` | Mermin–GHZ and `BGK1`'s Pauli-framed relation: `B < log(4/3)` ⇒ `win < 1` |
| `leaky_ghz_explicit_curve` | `win ≤ (B + log(5/2)) / log 3` |
| `leaky_ghz_isolated_three_quarters` | `B = 0` recovers `BGK1`'s `3/4` |
| `leaky_ghz_threshold_tight` | an explicit strategy with `B = log(4/3)` wins with probability exactly `1` |

So the threshold `log(4/3)` nats is the exact leakage at which a leaky (`LeakyStrategy`) Mermin–GHZ
strategy can reach certainty. The DV line at a single `c` is not the optimal curve; the lab tabulates
the optimal curve `ψ(B)` beside it (`A1_leaky_bounds.curve_table`) and the Lean does not claim it.

**What A1 answers, and what it does not yet.** Pillar A1 proves a *measurement-dependence ceiling*:
for every `LeakyStrategy` with bounded leakage `B` on the `4`-input Mermin–GHZ relation (and on
`BGK1`'s Pauli-framed relation), winning is bounded by the curve above, and `B = 0` is exactly
`BGK1`'s isolated local ceiling `≤ 3/4`. It does **not** yet turn `BGK1`'s light-cone dichotomy into a
curve on grids. The missing link is a **bridging premise**: that a classical circuit whose light
cones overlap on a general grid induces a `LeakyStrategy` on the relation with leakage at most some
`B` computed from the overlap. That premise is stated, not proved; it is the next step of A1.

### Pillar A2, classical half — `AC0SwitchingWall` (no quantum import)

Håstad's route to `Parity ∉ AC^0` has a probabilistic half (the switching lemma) and a deterministic
half (parity does not simplify under any restriction). This module is the deterministic half and the
interface between them:

| Theorem / definition | Statement |
|---|---|
| `xorParity_flipAt` | flipping any coordinate flips parity |
| `subcube A z` | the restriction keeping `A` alive and fixing the rest to `z` |
| `DTree`, `DTree.eval_congr` | a decision tree's value depends only on the variables it queries |
| `DTree.card_vars_lt` | a depth-`t` tree queries fewer than `2^t` variables (`|vars| + 1 ≤ 2^t`) |
| `DTree.depth_ge_of_sensitive` | a tree agreeing on `subcube A z` with a function that flips under every alive flip has depth `≥ |A|` |
| `parity_dtree_depth_ge` | parity needs depth `|A|` on every subcube |
| `CollapsesTo f A z t` | *the interface*: `f` agrees on `subcube A z` with a tree of depth `≤ t` |
| `parity_not_collapses` | `t < |A|` ⇒ `¬ CollapsesTo xorParity A z t` |
| `DTree.toDNF_eval`, `DTree.toDNF_width` | a depth-`t` tree is a width-`t` DNF |
| `DTree.toDNF_neg_eval` | its negation is a width-`t` DNF of the complement (the CNF side by De Morgan) |
| `parity_dnf_term_covers`, `parity_dnf_width_ge`, `parity_dnf_wide_term` | every firing term of a DNF computing parity on a subcube mentions every alive variable; some term has width `≥ |A|` |

`CollapsesTo` is exactly what the switching lemma outputs. With it, `Parity ∉ AC^0` is the composition
*(switching lemma ⇒ every output collapses on some restriction with many alive variables)* ∘
`parity_not_collapses`. Only the second factor is proved.

### Pillar A2, quantum and local half — `WKSTSeparation`

| Theorem | Statement |
|---|---|
| `stateAmp_ne_zero_wins` | for a complement-closed superposition, `S^{x}` then `H^{⊗V}`, a nonzero amplitude at `y` forces the relaxed relation |
| `php_cat_exact`, `php_cat_amp_eq`, `php_cat_born_total` | cat state: amplitude `1 + i^{|x|}(−1)^{|y|}`, Born probability of winning `PHP` is `1` |
| `rphp_quantum_exact` | poor man's cat state on any graph wins `RPHP` with certainty |
| `slice_php_bias_bound`, `slice_php_success_le` | on a slice, a separated set `S` gives `|W − L| (√2)^{|S|} ≤ 2^{|A|}`, success `≤ 1/2 + 1/(√2)^{|S|}` |
| `exists_separated_large` | locality `ℓ`, `m` outputs ⇒ a separated `S` with `|A| ≤ 2|S|(ℓ ⌊2mℓ/|A|⌋ + 1)` |
| `php_local_success_le` | the `NC^0` ceiling on a slice |
| `rphp_reduction_correct`, `reduction_readsOnly`, `reduction_locality`, `rphp_local_success_le` | `RPHP → PHP` with extra outputs `x_v ∧ d_e` along routing walks; locality `+1` |
| `php_pair_gates_solve` | `C(n,2)` pair gates solve `PHP` exactly, so the output count must enter any ceiling |

### The root join — `QuantumAC0Advantage`

| Theorem | Statement |
|---|---|
| `subcube_eq_slice` | the two modules' restrictions are one set |
| `dtree_family_readsOnly` | an output family that agrees with trees on a slice reads only the trees' variables there |
| `DTree.card_vars_le_pow`, `ceiling_lt_one_of_large` | depth `≤ t` ⇒ at most `2^t` queried variables; `4K < |A| ≤ 2|S|K` ⇒ `1/2 + 1/(√2)^{|S|} < 1` (the numeric step shared by both `loses_somewhere` theorems) |
| `collapsed_rphp_success_le` | if every vertex output `Y_v` and edge output `Dd_e` of an `RPHP` solver agrees on `slice A z` with a tree of depth `≤ t`, its parity-lifted family `reductionOutput R (Y x) x (Dd x)` (`m' = |V| + ∑_v |walk v|` outputs, each reading `≤ 2^t + 1` coordinates) gives `RPHP` success on the slice `≤ 1/2 + 1/(√2)^{|S|}` for a separated `S` with `|A| ≤ 2|S|((2^t+1) ⌊2m'(2^t+1)/|A|⌋ + 1)` |
| `collapsed_rphp_loses_somewhere` | if moreover `4((2^t+1) ⌊2m'(2^t+1)/|A|⌋ + 1) < |A|`, the collapsed `RPHP` solver loses some even-weight input of the slice, while the poor man's cat circuit wins `RPHP` on every outcome with nonzero amplitude (`rphp_quantum_exact`) |
| `collapsed_php_success_le`, `collapsed_php_loses_somewhere` | the same wall for a `PHP` solver (`m` outputs, locality `2^t`); its contrast `php_cat_exact` uses the cat state, which is not prepared in constant depth, so this pair is the plain case of the wall, not the separation |

This is the WKST argument after the switching step: collapse ⇒ locality `2^t` ⇒ separated set ⇒
ceiling strictly below `1`. The separation's two sides are the `RPHP` pair: `collapsed_rphp_*` for
the collapsed (`AC^0`-after-restriction) solver and `rphp_quantum_exact` for the poor man's cat
state, whose preparation (one round of edge-parity measurements, one layer of `S^{x_v}`, one of `H`)
has a number of layers independent of `|V|` on bounded-degree graphs such as the grid. Low-diameter
routing keeps `m'` small enough for `hlarge`; the grid routing instance is a Phase-2 premise (below).

## What is not proved (Rule 2)

* **The switching lemma itself.** No statement that a random restriction makes every output of a
  size-`s`, depth-`d` circuit satisfy `CollapsesTo` with positive probability while keeping
  `n / O(log s)^{d−1}` variables alive. Without it there is no unconditional `QNC^0 ⊄ AC^0` and no
  `Parity ∉ AC^0` size bound in the Lean. The lab measures the switching tail on random width-2 DNFs
  (empirical `0` at `p = 0.08`, against bound `(5pw)^t = 0.8, 0.64, 0.51`); this bound is loose at
  these parameters and is evidence of nothing beyond them.
* **The 2D-grid gate layout** of the poor man's cat circuit and the comb-grid routing instance:
  `stateAmp` is the sum-over-paths formula for the stated gate sequence, checked by statevector
  simulation in `experiments/quantum-ac0-lab/`, not derived from a gate model in Lean.
* **Born normalization for general graphs** (proved only for the cat state).
* **The A1 bridging premise:** that overlapping classical light cones on a general grid induce a
  `LeakyStrategy` with bounded leakage `B`. Without it, A1 is a ceiling for leaky strategies on the
  game, not a grid-level curve.
* **Physical recognition:** that any device realizes a given leakage `B`, or that a given classical
  pipeline is `AC^0` of a given size. These are recognitions, to be tested with a stated defeat
  condition, not consequences of the theorems.
* **Any compile, axiom or kernel receipt.** Phase 1 is text. The Lean-free scan below checks hygiene,
  names, imports and premises by reading the text; it does not check that any proof goes through.

## Interfaces

**Into `BGK1` (`QuantumShallowAdvantage`, local main):** `ghzPromiseTriples`, `ghzWins`, `ghzTarget`,
`listFilter`, `listFilter_true`, `listFilter_false`, `pauliGHZWin`,
`ghz_local_strategy_win_count_le_three`, `ghz_pauli_framed_local_bound` (all in
`QuantumShallowAdvantage.ClassicalLightCone`; names checked against main by reading the source).

**Into `KRW1` (`KRWComposition`, local main):** `KRWComposition.kl_support_density_lower_bound`
(`FrontierBridge`, the `SC5` lemma), with signature
`(Z E : Finset U) (q) {B} (hEZ : E ⊆ Z) (hZ : Z.Nonempty) (hq : IsSimplexDist Z q)
(hsupp : …) (hkl : klDiv Z q uniform ≤ B) : exp (−B) ≤ |E| / |Z|`.

**Out of this package:** `CollapsesTo` and `parity_not_collapses` are the classical hooks a later
switching-lemma module must meet; `collapsed_rphp_success_le` (and its `PHP` case
`collapsed_php_success_le`) is the hook from that module to the quantum separation. A Phase-2 switching module should conclude `∀ j, CollapsesTo (fun x => F x j) A z t`
on some restriction, from which both `Parity ∉ AC^0` and `QNC^0 ⊄ AC^0` follow by the theorems above.

**`RP3`:** the closed row `_process/board/closed/RP3.md` (local main) placed `AC0SwitchingWall` in
the unified complexity and obstructions map, `theories/becoming/topics/COMPLEXITY-AND-OBSTRUCTIONS-MAP.md`
(local main, not on this branch). The synergy it asked for is kept: `AC0SwitchingWall` has no quantum
import (enforced by the checker's `classical_wall_quantum_import` control), so `KRW2`, `OGP1` or any
circuit-complexity row can import it without pulling in `ℂ` or `BGK1`.

**`CrossScaleUnification`:** named by the GU0 brief as the node joining the grand-unification
tracks. No module or page of that name exists on this branch or on local main at the time of
writing. When it lands, the A1 curve (`leakage` as the information that crosses a scale boundary)
and A2's `CollapsesTo` (a summary that keeps only `2^t` of the input) are the two items this track
offers it; neither is stated against it yet.

## Phase-2 plan (owed, not done)

1. Register `QuantumAC0Advantage` in the root `lakefile.toml` (owner of the manifests only).
2. Run `check_quantum_ac0_advantage.py` (full mode, `-j1`, `LEAN_NUM_THREADS=1`) to compile, audit
   axioms (`Classical.choice`, `Quot.sound`, `propext` only), run the Lean-backed tampers
   (`leaky_threshold_strict_bypass`, `parity_shallow_tree_bypass`, `parity_narrow_dnf_bypass`,
   `pair_gates_sharpness_bypass`, environment flags, unused-premise kernel audit), and write the
   receipt. Expect proof repairs: the text was written without a Lean run. Repairs already made by
   reading against the pinned Mathlib source (no Lean run): `ZMod.natCast_eq_zero_iff` in
   `rphp_reduction_correct` (the earlier name does not exist), the rewrite order there (`hinner`
   rewrites the hypothesis, not the goal), and `simp; norm_num` sequences in
   `QuantitativeLeakageBGK` that fail once `simp` closes the goal.
3. The scan lists eight signature premises consumed only by context tactics (`omega`, `linarith`,
   `interval_cases`); the kernel audit settles them.
4. Fold: once compiled, `WKSTSeparation.slice` can be replaced by `AC0SwitchingWall.subcube`
   (`subcube_eq_slice` already proves them equal), saying the restriction once.

## How to check (Lean-free)

```
python3 -B -O experiments/quantum-ac0-lab/run_wkst_lab.py
python3 -B -O -m unittest discover -s experiments/quantum-ac0-lab -v
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ac0-advantage/check_quantum_ac0_advantage.py --scan-only --with-tampers
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/quantum-ac0-advantage/test_quantum_ac0_tampers.py --static-only
```
