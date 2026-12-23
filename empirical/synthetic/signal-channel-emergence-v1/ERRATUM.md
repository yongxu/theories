# Erratum (`signal-channel-emergence-v1`, 2026-12-23)

The frozen files, `RESULTS.json`, `status.json` and the text of `RESULTS.md` are unchanged. This file corrects what may be said from them. It was written after the results were seen, following a read-only review (nine agents, no runs) and a full replay: all three stages reproduce every stored value exactly.

## 1. The score needs three counts

| Reading | Score | Defeated |
|---|---|---|
| What the frozen runner reports | 12/13 | `NC-H2` |
| What the frozen `PROTOCOL.md` says, applied to the same numbers | 12/13 | `SA-H4` |
| Counting both as defeats | 11/13 | `SA-H4`, `NC-H2` |

- **`SA-H4`.** The protocol calls `c0 = 0.08` unprofitable and predicts emergence `0.0` there at every `N_e`. In the run that setting is profitable, and emergence is `0.40` at `N_e = 180`. Both halves of the sentence fail. The runner reports PASS because it checks only rows flagged unprofitable, and there are none.
- **`NC-H2`.** The protocol asks that the parts sum to `e_total`, and asks for the budget cap only in the single-message probe. Both hold. The runner also applies the cap to regimes with a finite budget. There is one, `sparse_starvation`, and in it the static leakage alone exceeds the budget for `fdm`, `noc_mesh` and `noc_ctrl`; `bus` and `tdm` stay within it. The parts summing to the total is true by definition in the code, so it is not evidence of conservation.

Quote the three counts together.

## 2. Eight of the thirteen outcomes were fixed before the freeze

- **Fixed (8):** `SA-H1`, `SA-H2`, `SB-H1`, `SB-H2`, `NC-H1`, `NC-H2`, `NC-H3`, `NC-H4`. No new seed can change them. `NC-H1` replays workload seeds 1–7, whose seven comparisons the unit test already asserted before the freeze.
- **New randomness enters (5):** `SA-H3`, `SA-H4`, `SB-H3`, `NC-H5`, and in `SB-H4` only the fixed-decoder, shuffled-fitness and randomized-timing runs. The evolved uniform-demand and slow-actuator runs also use new seeds but cannot change the verdict: the first is not checked, and the second must miss by configuration.

"Held-out", in the title of `RESULTS.md` and in the protocol, applies only to the second group. Regime and hardware constants were chosen during development so that each reversal occurs. The suite shows such settings exist, not how common they are.

## 3. What was built in

Six cells, ligands and receptors are given. Populations start with no wires and no broadcasts, but one mutation adds a complete wire or broadcast; a working modulator needs two, emission and a receiving gain. In Stage A the reader always knows without error which channel fired. In `large_motile_animal` diffusion needs `10.4` to reach the target against a deadline of `0.55`. In `unicellular_micro` a wire needs at least `0.06` against `0.04`. In `starvation_crash` the cheapest genome with a useful wire costs `1.775` against a budget of `1.2`.

The runs therefore show that selection can pick a workable option from a written list. It does not do so reliably: in `nonstationary_motile` two of three replicates ended with no wire or broadcast, at chance score `0.5`. The runs do not show how a signal, a reader, a wire, a nerve or a multicellular body forms.

<a id="supply"></a>
## 4. Stage A: population size and number of tries are not separated

The two contrasts cited in the original telling were `5/5` against `3/5` and `2/5` against `0/5`, each with two-sided Fisher p about `0.44`. In six of the nine cells the mean net loss stayed above the pooled single-channel loss of `0.4000`, including the `(180, 0.08)` cell.

A post-hoc, exploratory probe ([`posthoc_supply_probe.py`](posthoc_supply_probe.py), [`POSTHOC-SUPPLY-PROBE.json`](POSTHOC-SUPPLY-PROBE.json)) ran 40 fresh seeds per cell. Entries are runs that met the frozen criterion on the last generation, with runs that met it at any generation in brackets.

| `c0` | `N_e = 16` | `N_e = 180` | `N_e = 180`, all mutation rates × 16/180 |
|---|---|---|---|
| `0.005` | 14/40 (17) | 40/40 (40) | 0/40 (1) |
| `0.03` | 8/40 (13) | 22/40 (22) | 0/40 (0) |
| `0.08` | 1/40 (1) | 5/40 (5) | 0/40 (0) |

In this model the larger population does better at the two lower costs on the frozen criterion (at `0.03` the any-generation counts, 13 against 22, are less clear). With every mutation rate cut so that the whole population tries as many mutations as the small one, it does not come level with the small population but falls below it: `0/40` against `14/40` and `8/40`. That arm also makes each lineage mutate about 11 times more rarely, and 140 generations may be too short for it, so the fall cannot be assigned to total tries, to the slower lineages or to drift. What follows is only that the original contrast mixes population size with the number of tries and cannot be read as an effect of size alone.

## 5. Stage B: what the scores mean

- **`SB-H3`.** All three animal replicates evolved one wire and served one of three pairs. The score `0.667` is `(1 + 0.5 + 0.5)/3`, just above the `0.65` bar. A hand-built genome with three wires has fitness `0.964`; the evolved mean is about `0.653`. The label `wired_distinct_ligands` on these rows means one wire and one ligand.
- **Uniform demand.** One run, and it also stopped at one wire. Since neither arm finished searching, it cannot tell the deadline from the complexity of demand. Its broadcast probe ran in `large_sessile_plant`, not in the regime the protocol names. Its zero crosstalk is written into the code for uniform demand.
- **`starvation_crash`.** The populations started without wires, and the best final genome in each of the three replicates has none. No wired design is recorded as established and then given up, so this does not show loss or simplification.
- **Controls.** Seven of the eleven run only hand-built genomes. A constant broadcast scores `0.5` whether or not it arrives, because the cues are balanced. The equal-energy broadcast never arrives (hit rate `0`), so it says nothing about broadcast at equal energy where diffusion is in time. The slow actuator misses by configuration. The modulator-capture genome uses a gain of `-6`, outside the range mutation can reach. The fixed-decoder control is one run against a mean of three.
- **Crosstalk.** The charge on a broadcast includes the sending cell hearing itself, which tilts private-demand regimes against broadcast.
- **Runaway excitation.** Wire weights are multiplied by 8 once. Energy goes to `13.3` against `12` available, which accounts for the fitness drop. The task score does not fall. The model has no feedback loop and does not measure capacity.

## 6. Chip routing: what the comparisons rest on

- **`NC-H4`.** The calibration and evaluation seeds give FDM the same input. `K = 1` and `K = 2` each deliver 2 of 32 messages on time, and `K = 2` wins on energy alone.
- **`NC-H5`.** Deadline alone scores `0.833`, entropy alone `0.667`. Entropy here only marks broadcast. The 18 points are 6 conditions at 3 sizes, so leave-one-out trains on near copies. The `0.000` for node count is an artefact of leaving one out of a balanced design.
- **`high_rent_congestion`.** The mean latencies are `2.53` and `2.73` ns with the deadline at `2.63` ns, so a difference of about 8% shows as `0.9375` against `0.125`. The bus is billed energy for a serpentine wire (`0.1575` m) but charged delay only for the diagonal (`0.0173` m), and it wins because of the short delay. By hand calculation, charging delay for the serpentine wire as well gives about `5.2` ns, which misses the deadline. Using the diagonal for both would keep it on time.
- **`sparse_starvation`.** TDM beats the bus because its wire is billed at `1.41 L` and the bus's at `3.75 L`. By hand calculation, equal billing reverses this.
- **`nonstationary_reconfig`.** The separate control rail saves reconfiguration energy but costs more in leakage: `2.51e-8` J in total against `2.41e-8` J for the plain mesh.
- **`global_broadcast`.** The mesh has no multicast and sends 15 separate messages.

## 7. Smaller points

- `base_commit` in `RESULTS.json` and `status.json` is the tip of `main` when the run started. The branch began at `8178c35bf4`.
- The protocol calls the Stage A null "matched-elitism". Neither arm has elitism; the null differs only in shuffled fitness.
- The energy checks in Stage B cover one hand-computed wire. An independent check of the routing ledger is still missing.
