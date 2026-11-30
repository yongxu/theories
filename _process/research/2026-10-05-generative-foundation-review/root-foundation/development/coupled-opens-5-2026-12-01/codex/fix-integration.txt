Applied 14 of the 15 CL5 findings across the seven authorized files. English and Chinese §2.3 now state the same premises and conclusions. Finding 14 remains pending until the paired edition is stamped.

### Checks

| Check | Result |
|---|---|
| `research.py check` | Exited 1 with only the expected issues. Five receipt-binding errors cover four modules with declarations absent from the receipt and the missing `StrideTube` binding. Six Lean sources report drift. |
| `research.py links` | **0 broken** across 164,760 links in 4,713 files. |
| `test_front_consistency` | **4 tests passed.** |
| File constraints | All three JSON files passed the requested formatting check. The two `next_delta` entries are 281 and 232 characters. The only Lean edits were two listing lines in `Becoming.lean`. |

### Findings

| # | Outcome | Correction and reason |
|---|---|---|
| 1 | Applied | Zero drift requires both directed path-to-start distances to vanish for each certificate state and each `i < Mstride`. `SlackDist` permits distinct states at distance zero. |
| 2 | Applied | At stride two and radius seven, the coarsened closed system absorbs. At drift 120, `uniform_drift_absorb_fails` gives failure for the separately coarsened parts, and `three_part_routes_absorb_iff` transfers it to `tripleCoarse`. |
| 3 | Applied | Scoped the obstruction to `PhaseWitness`. `root_unit_never_closes` covers every unit step whose square sends 40 to 41. `stride_needed_for_macro` supplies the stride-two closing and the unit closing onto the constant floor 39. |
| 4 | Applied | Distinguished the existential boundary radius `Δ` from the tube and guard radius `D`. The proof obtains `D = β Δ + η` from a given closing. |
| 5 | Applied | Stated the epoch and fine-step premises for the restart defect bound `α 0 + ε`, and the bound `Δ` along the reach of a unit closing. Corrected the proof calls to `restart_tube` and `restart_margin`. |
| 6 | Applied | For member `true`, cited `stride_needed_for_swap_step` for stride-two certification onto the square of `swapQ`, and `swap_unit_never_closes` for unit-stride impossibility. |
| 7 | Applied | Made the common block schedule explicit. `CoarseLe` gives unit-to-coarse at stride bound `n + 1`. `CoarseGe` gives coarse-to-unit at any stride bound under the stated slack gaps. |
| 8 | Applied | Added the excursion bound, initial epoch, and admissible-environment premises. The conclusion measures the drawn step’s reading against the start’s reading. |
| 9 | Applied | Assigned `mid` and the excursion bound to `PathLaxSim`, and `δ` to the coupled closing. Restored both initial epochs, certificate membership, and the guard margin to the kernel-transfer account. |
| 10 | Applied | Distinguished `hideWith` from `hideEnv`. The hidden-draw witness uses `E = 12` in its gain. The per-seal excursion iterate is trivial at unit stride. |
| 11 | Applied | Named both constant-path specializations and their respective path theorems. These specializations allow general stride. |
| 12 | Applied | Bounded the heavy-phase claim exactly. Raising the weight from 2 to 30 gives depth-two absorption failure for every `ρ` when `Δ ≤ 17`. |
| 13 | Applied | Stated what `coarsened_closing_of_unit` transfers: the absorption inequality and in-block radius `Δ`. Reach and certificate data require separate premises. |
| 14 | Deferred | Revised Chinese §2.3 and retained the banner. Its prescribed removal is conditional on stamping the revision, which updates `_process/navigation/zh-editions.json` outside the authorized files. |
| 15 | Applied | Both validation entries now identify the retained 29 November `verification.json`. I verified its 483-module count and the current worktree receipt’s separate 560-module count. |

── cx · ok · session 01a22e32-fea5-71c3-a1b9-425a07437d30 · gpt-6.2-astra/high · bypass (mirrors Claude) · 219s · 878.2k tokens · 18 cmds
continue: cx -r 01a22e32-fea5-71c3-a1b9-425a07437d30 "…"
log: /Users/ren/.cache/cx/runs/20261201-034343-60108
