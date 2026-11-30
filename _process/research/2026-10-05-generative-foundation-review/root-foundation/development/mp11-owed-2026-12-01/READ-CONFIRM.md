**All eight findings are fixed.** I checked the current working tree against `HEAD` at `4275043a29`.

| # | Finding | Verdict and evidence |
|---|---|---|
| 1 | Equilibria receipt and chronology | **Fixed.** The record attributes the proof-use data to the passed core run and identifies the five later docstring edits. The retained Equilibria hash matches `HEAD` (`dd71784b16`), and the scratch-build source matches the working file (`9648c801e0`). [Record, line 206](</Users/ren/theories/.claude/worktrees/mp11-owed-20261201/theories/becoming/results/records/where-unilateral-improvement-comes-to-rest.json:206>) |
| 2 | Build scope for rising events and thresholds | **Fixed.** The records identify which revisions each receipt covers and use “unclean build step.” The final scratch sources match the working Hysteresis, Correlation, and WebEnsembles files. The receipt reports `unclean: []` and empty axiom reports for all three. Both Hysteresis artifacts have the same SHA-256, and the cited cache log accounts for all 88 registered declarations. [Final scratch receipt](</Users/ren/theories/.claude/worktrees/mp11-owed-20261201/tmp/mp11/read-c-build.json:20>) |
| 3 | Hysteresis loop conclusion | **Fixed.** The generic claim now gives the retained side, `history … (T + k) ≤ a` or `b ≤ history … (T + k)`. The three witness courses match `Hump.loop`, including the distinction between *at least* `8` under constant draw `2` and the exact later levels `1` and `8` after the specified eight-step prefixes. [Hysteresis.lean, line 60](</Users/ren/theories/.claude/worktrees/mp11-owed-20261201/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Hysteresis.lean:60>) |
| 4 | Share-comparison induction | **Fixed.** The prose gives `rearrange` the cross inequality and `mono_step` all three inputs. The proof supplies that inequality followed by the recursive calls on `hA.slice true` and `hA.slice false`. [Correlation.lean, line 606](</Users/ren/theories/.claude/worktrees/mp11-owed-20261201/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Correlation.lean:606>) |
| 5 | Acyclicity hypotheses | **Fixed.** All four named results take `¬ ImprovementCycle dev better`. The record assigns weak decidedness of individual improvements to `exists_equilibrium_of_acyclic` and gives the universal existence assertion its nonempty exhaustive list and acyclicity premises. [Record, line 148](</Users/ren/theories/.claude/worktrees/mp11-owed-20261201/theories/becoming/results/records/where-unilateral-improvement-comes-to-rest.json:148>) |
| 6 | Perron existence premise | **Fixed.** The headline now says “on a nonempty finite index type.” That matches `[Fintype ι]` and `[Nonempty ι]`. The primitivity sentence matches Mathlib’s `nonneg` and `exists_pos_pow : ∃ k > 0, ∀ i j, 0 < (A ^ k) i j`. [Perron.lean, line 814](</Users/ren/theories/.claude/worktrees/mp11-owed-20261201/experiments/integrated-correction/general-framework/generative-basis/lean/representation/Representation/Perron.lean:814>) |
| 7 | Strict correlation on the star | **Fixed.** The headline specifies the two leaf-reach events on the fair three-link star. The theorem fixes `Star.atSource`, threshold `1`, step `2`, and `weight 1 1` on three-bit courses. The stated comparison is `2 · 2 < 1 · 8`. [WebEnsembles.lean, line 692](</Users/ren/theories/.claude/worktrees/mp11-owed-20261201/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/WebEnsembles.lean:692>) |
| 8 | Pooling weight type | **Fixed.** The entry now says “natural-number arm weightings that are positive on every listed stratum.” This matches `∀ wc wt : K → Nat` and the two positivity premises restricted to `k ∈ σ`. [Crosswalk, line 78018](</Users/ren/theories/.claude/worktrees/mp11-owed-20261201/theories/becoming/results/atlas/entries/correspondences.json:78018>) |

**Lean byte comparison.** All **394 declaration headers** and **every proof body** are byte-identical to `HEAD`. I compared the headers independently and checked every byte outside comments. The only changes are in **15 docstrings** across Correlation (53 headers), Equilibria (143), Hysteresis (88), WebEnsembles (52), and Perron (58).

**Record histories.** Each record has exactly one appended MP11 entry. All 19 earlier entries are byte-identical to `HEAD`. I checked each appended entry against its record’s full diff.

| Record | What its MP11 entry accurately covers |
|---|---|
| Rising events | The completed second read, removal of that task, corrected iteration dependency, revised induction and star wording, and build scope. |
| Pooling | The added reversal and collapsibility crosswalk entry and its removal from `next_delta`. |
| Two thresholds | The direct-step check, separate low and high bounds, three witness courses, revised build scope, and completed loop-summary task. |
| Equilibria | The completed read and removal of that task, corrected acyclicity and weak-decision hypotheses, and the sources covered by the core and scratch receipts. |

The confirmation was read-only. I inspected existing receipts and ran no Lake command, build, test, or gate.

**ready**

── cx · ok · session 01a22e3d-4bd1-7e22-84da-408f0055f4ff · gpt-6.2-astra/high · read-only · 108s · 1181.2k tokens · 10 cmds
continue: cx -r 01a22e3d-4bd1-7e22-84da-408f0055f4ff "…"
log: /Users/ren/.cache/cx/runs/20261201-040550-27356
