# Row WDL train handoff

The local payload is on `claude/wdl-20261201`. It proves the seven gaps claimed on row WDL with 26 new theorems in six core modules. The two new leaves are `Becoming.TurnsBothWays` (through `Becoming.RunTurns`, 83 modules in its closure) and `Becoming.PerfectStopping` (through `Becoming.Optimum`, 49 modules). Both closures contain only the checker's core and foundation modules. The package root, README, core list and region map register both leaves.

## Commitments in the six records

Each record contains its English and Chinese law and the full declaration names. The chapter locations below use the existing `r-<record id>` anchors.

| Record | Chapter | What to carry into the home and the WD map |
|---|---|---|
| `where-a-run-turns` | 02-MAP | Strict reversal on the closed natural band forces g(x) + x = hi. From any start x in the band, the even-time level is x and the odd-time level is g(x). The values differ when x is nonfixed. The fall-then-rise witness identifies the higher level first and, under a standing draw, the greater remainder receiving less. Keep the weak reversal case and its eventual bound. |
| `a-race-for-position-draws-everything` | 05-COLLECTIVES | In the two-drawer, two-step Stopping world every perfect profile keeps the unit offered to the second drawer at the first step. The explicit perfect profile in `PerfectStopping` first leaves min(1,a) from an offer of a. Offers are quantified at each decision, including ones the first drawer's prescribed play does not reach. |
| `odd-jury-error` | 05-COLLECTIVES | Strict error growth requires 0 < p < q. Convergence to one requires only p < q. At every odd size the correct and wrong majorities have support exactly when p and q, respectively, are positive. |
| `mean-and-typical-growth-on-a-course` | 03-KNOWING | At a positive horizon with d ≤ u and q > 0, every supported course reaches the holding numerator cⁿ iff c ≤ d. Repeated down moves give the exact losing course when d < c. Comparing fractional wealth to its start requires c > 0. |
| `mutual-giving-after-a-breach` | 05-COLLECTIVES | For all weights, U and the mass floor U·Bⁿ are positive iff q and g are positive. When B > 0 this is also the exact criterion for a positive share floor U/B. The four former boundary entries now cite their proved support and course laws, including both declarations for coupled draws. |
| `when-success-spends-its-reserve` | 02-MAP | The threshold decides the endpoint at every n ≥ H under TwoRests, continuing the step-H cost law. |

## At the train

1. Take the branch through the Lean queue. After integrating other rows, check both new leaves’ registrations and reconcile any architecture counts with the combined tree. Run the train's core verification and preserve the passing package receipt.
2. Set the reviewed hash and add a proof binding for each new leaf in its own record. In `where-a-run-turns`, bind `TurnsBothWays.lean` to `/source_sha256/Becoming.TurnsBothWays`. In `a-race-for-position-draws-everything`, bind `PerfectStopping.lean` to `/source_sha256/Becoming.PerfectStopping`. Both bindings use the combined receipt, success pointer `/status` and success value `passed`.
3. In the other four records, reread the source diff and rebind the existing module reference to the new reviewed source hash and passing receipt. Refresh the receipt references and validation scopes from that run. Use `tools/research/repoint.py` for reviewed repoints, including the existing `JudgingTogether.lean` references in `arrow-aggregation` and `best-skill-under-independent-copying`. When repointing the RuinAndTime records, account for `RuinAndTime.no_uniform_floor`. Its statement is unchanged and its revised proof uses `all_down_weight`. Check for additional references on the combined tree.
4. Bring the six home paragraphs above to the combined signatures. Give WD and the maps' reader the corresponding record declarations for the maps and placements on `claude/wd-maps-20261201`. Promote the specific proved clauses. For 0 < p < q, the jury's error share tends to one while its all-correct course has positive weight at each finite size, and the stock's loss witness says nothing about its typical share. These distinctions affect the sayings' scope.
5. Run the train's proof-uses printer after the core run. Once the revised record laws are installed, run `python3 -B tools/research/shared_laws.py` to regenerate `theories/becoming/results/data/shared-laws.json` against that receipt. Regenerate the catalogue and record views, then run the scoped record check and selected landing checks against the resulting tree. Record the train receipt, review and landing on the board. Row WD’s session updates the board row on main.
6. The train decides whether main carries this handoff at `tmp/wisdom-domains-2026-11-29/wdl/INSTALL.md`.

## Branch checks

All six individual Lake builds exited 0 on Lean 4.30.0-rc2. The `#print axioms` pass against those build products exited 0. All 166 declarations reported `does not depend on any axioms`, including the 26 new theorems and `RuinAndTime.no_uniform_floor`.

| Lake target | Final Lake output | Empty axiom reports |
|---|---|---:|
| `Becoming.TurnsBothWays` | `Build completed successfully (84 jobs).` | 9 |
| `Becoming.PerfectStopping` | `Build completed successfully (50 jobs).` | 3 |
| `Becoming.PairForgiveness` | `Build completed successfully (67 jobs).` | 46 |
| `Becoming.JudgingTogether` | `Build completed successfully (121 jobs).` | 38 |
| `Becoming.RuinAndTime` | `Build completed successfully (121 jobs).` | 41 |
| `Becoming.Reversal` | `Build completed successfully (90 jobs).` | 29 |

Build the six targets individually from the Lake workspace. These commands start at the worktree root and put caches inside it.

```sh
wdl_build="$PWD/tmp/wisdom-domains-2026-11-29/wdl/.build/review"
mkdir -p "$wdl_build"
export XDG_CACHE_HOME="$wdl_build/xdg" LAKE_CACHE_DIR="$wdl_build/lake-cache"
export MATHLIB_CACHE_DIR="$wdl_build/mathlib-cache" LEAN_NUM_THREADS=1
export LAKE_NO_CACHE=1 LAKE_ARTIFACT_CACHE=0
cd experiments/integrated-correction/general-framework/generative-basis/lean
for module in TurnsBothWays PerfectStopping PairForgiveness JudgingTogether RuinAndTime Reversal
do
  lake +leanprover/lean4:v4.30.0-rc2 build "Becoming.$module" || exit 1
done
```

All six records passed `registry.validate_v2_fields` and had zero schema-2 style errors. The records' own `python3 -B -m tools.research.registry --check --ids …` returned 1 before the train. It reported six errors, the two missing new-source hashes and the four old receipts lacking the new declarations. It also reported four selected source drifts and the two neighboring jury references listed above. Steps 1–3 supply the missing evidence. The aggregate root build and core gate belong to the train.

For the documentary recheck, start at the worktree root and set the cache paths before starting Python.

```sh
wdl_build="$PWD/tmp/wisdom-domains-2026-11-29/wdl/.build/review"
export XDG_CACHE_HOME="$wdl_build/xdg"
export RESEARCH_SOURCE_CACHE="$wdl_build/research-source-versions.json"
export RESEARCH_DRIFT_CACHE="$wdl_build/research-drift"
python3 -B -m tools.research.registry --check --ids \
  where-a-run-turns a-race-for-position-draws-everything odd-jury-error \
  mean-and-typical-growth-on-a-course mutual-giving-after-a-breach when-success-spends-its-reserve
```

The first documentary check on the earlier payload used the registry's default cache paths under `~/.cache`. Whether it wrote new entries there is unverified. The worktree-local rerun produced the same report. The reader revision uses the worktree’s own Lake build directory and local caches.
