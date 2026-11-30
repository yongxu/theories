# Row WDL train handoff

The local payload is on `claude/wdl-20261201`. It proves the seven gaps claimed on row WDL with 25 new theorems in five core modules. The extra file `Becoming/TurnsBothWays.lean` imports only `Becoming.RunTurns`. Its import closure contains 83 modules including itself, all in the checker's core or foundation lists. The package root, package README, core list and region map register the leaf.

## Commitments in the six records

Each record contains its English and Chinese law and the full declaration names. The chapter locations below use the existing `r-<record id>` anchors.

| Record | Chapter | What to carry into the home and the WD map |
|---|---|---|
| `where-a-run-turns` | 02-MAP | Strict reversal on the closed natural band forces g(x) + x = hi. Away from a fixed level the run alternates immediately. The fall-then-rise witness identifies the higher level first and, under a standing draw, the greater remainder receiving less. Keep the weak reversal case and its eventual bound. |
| `a-race-for-position-draws-everything` | 05-COLLECTIVES | In the two-drawer, two-step Stopping world the given profile is perfect. The second drawer first leaves min(1,a) from an offer of a. Offers are quantified at each decision, including ones the first drawer's prescribed play does not reach. |
| `odd-jury-error` | 05-COLLECTIVES | Strict error growth requires 0 < p < q. Convergence to one requires only p < q. At every odd size the correct and wrong majorities have support exactly when p and q, respectively, are positive. |
| `mean-and-typical-growth-on-a-course` | 03-KNOWING | At a positive horizon with d ≤ u and q > 0, every supported course reaches the holding numerator cⁿ iff c ≤ d. Repeated down moves give the exact losing course when d < c. Comparing fractional wealth to its start requires c > 0. |
| `mutual-giving-after-a-breach` | 05-COLLECTIVES | The restoring weight U and, for positive B, the floor U·Bⁿ are positive iff q and g are positive. The four former boundary entries now cite their proved support and course laws, including both declarations for coupled draws. |
| `when-success-spends-its-reserve` | 02-MAP | The threshold decides the endpoint at every n ≥ H under TwoRests, continuing the step-H cost law. |

## At the train

1. Take the branch through the Lean queue. After integrating other rows, check the one new module's registration and reconcile any architecture counts with the combined tree. Run the train's core verification and preserve the passing package receipt.
2. In the first two records above, set the reviewed hash on the new `TurnsBothWays.lean` proof reference and add a proof binding to the combined receipt with source pointer `/source_sha256/Becoming.TurnsBothWays`, success pointer `/status` and value `passed`. Their existing proof sources continue to support their earlier laws.
3. In the other four records, reread the source diff and rebind the existing module reference to the new reviewed source hash and passing receipt. Refresh the receipt references and validation scopes from that run. Use `tools/research/repoint.py` for reviewed repoints, including the existing `JudgingTogether.lean` references in `arrow-aggregation` and `best-skill-under-independent-copying`. Check for additional references on the combined tree.
4. Bring the six home paragraphs above to the combined signatures. Give WD and the maps' reader the corresponding record declarations for the maps and placements on `claude/wd-maps-20261201`. Promote the specific proved clauses. For 0 < p < q, the jury's error share tends to one while its all-correct course has positive weight at each finite size, and the stock's loss witness says nothing about its typical share. These distinctions affect the sayings' scope.
5. Run the train's proof-uses printer after the core run. Regenerate the catalogue and record views, then run the scoped record check and selected landing checks against the resulting tree. Record the train receipt, review and landing on the board.

## Branch checks

The pinned scratch builder compiled each target normally and from the prelude, printed its signatures and audited all its declarations. Each target exited 0 with `unclean: []` and `with_axioms: {}`. A second `#print axioms` pass against the prelude-only products reported `does not depend on any axioms` for all 25 new theorems.

| Module | New theorems | All theorems audited | All declarations audited |
|---|---:|---:|---:|
| TurnsBothWays | 10 | 10 | 11 |
| JudgingTogether | 8 | 28 | 38 |
| RuinAndTime | 4 | 38 | 41 |
| PairForgiveness | 2 | 23 | 46 |
| Reversal | 1 | 14 | 29 |

To reproduce the focused build from the worktree root, use the empty overlay to read the package sources directly.

```sh
wdl_build="$PWD/tmp/wisdom-domains-2026-11-29/wdl/.build"
mkdir -p "$wdl_build/overlay"
export BECOMING_LEAN_CACHE="$wdl_build/cache" BECOMING_JOBS=1 BECOMING_LEAN_SLOTS=1
cd experiments/integrated-correction/general-framework/generative-basis/lean/becoming
export LEAN="$(elan which lean)"
"$LEAN" --version
for module in TurnsBothWays JudgingTogether RuinAndTime PairForgiveness Reversal
do
  python3 -B scratch_build.py --build-dir "$wdl_build/products" "$wdl_build/overlay" "Becoming.$module" || exit 1
done
```

All six records passed `registry.validate_v2_fields` and had zero schema-2 style errors. The records' own `python3 -B -m tools.research.registry --check --ids …` returned 1 before the train. It reported six errors, the two missing new-source hashes and the four old receipts lacking the new declarations. It also reported four selected source drifts and the two neighboring jury references listed above. Steps 1–3 supply the missing evidence. The aggregate root build and core gate belong to the train.

For the documentary recheck, set both cache variables in the worktree before starting Python.

```sh
wdl_build="$PWD/tmp/wisdom-domains-2026-11-29/wdl/.build"
export RESEARCH_SOURCE_CACHE="$wdl_build/research-source-versions.json"
export RESEARCH_DRIFT_CACHE="$wdl_build/research-drift"
python3 -B -m tools.research.registry --check --ids \
  where-a-run-turns a-race-for-position-draws-everything odd-jury-error \
  mean-and-typical-growth-on-a-course mutual-giving-after-a-breach when-success-spends-its-reserve
```

The first completed documentary check used the registry's default cache paths under `~/.cache`. Whether it wrote new entries there is unverified. The worktree-local rerun produced the same report. Every Lean build used the local scratch cache.
