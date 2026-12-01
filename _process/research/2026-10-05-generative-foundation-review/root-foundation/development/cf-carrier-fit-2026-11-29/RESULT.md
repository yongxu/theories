# Row CF Verdict: One Carrier or Two — Carrier-Fit Check (`2026-11-29`, Closed `2026-12-01`)

*Diagnostic test claimed on 29 November 2026 (`main` at `41281293f` and `c8d289368`, session "Theorem management strategy"); scratch files kept in git-ignored `tmp/carrier-fit-1129/` (`Becoming/CarrierFit.lean`, `Becoming/CarrierFitCoupling.lean`). Verdict recorded and row closed 1 December 2026.*

## Question Tested

The Lean ledger states laws on two distinct carriers that rarely meet directly:
1. **Process carrier:** `Generative.Process` with `Run` and `Trace`.
2. **Web/flow carrier:** `Web` and `Flow` with levels indexed by natural-number time `t : Nat`.

Does a law proved on processes reach the web/flow side through the existing bridge (`World.balancedRun`, `Run.window_trace`), or does crossing require a second bridge and/or new process laws? And what is the line cost against the direct web/flow proof?

## Measured 2-Carrier / 2-Bridge Table

All scratch checks compiled via `scratch_build.py` against `main` with empty axiom reports (`Becoming.CarrierFit`: 61 modules, 60 reused, 8 theorems, 10 declarations, `with_axioms: {}`, `build2.log`; `Becoming.CarrierFitCoupling`: 62 modules, 62 reused, 2 theorems, 5 declarations, `with_axioms: {}`, `build5.log`). No modules of `main` were edited. Line counts measure declarations without docstrings.

| Check | Process law tried | Web/flow law reached | Bridge used | Lines (bridge / direct) | Measured outcome |
|---|---|---|---|---|---|
| **1a** | `Stock.trace_balance` | `Flow.Balances.accumulates` (one condition `[c]`) | Balanced world as a run of `exchangeAt` (`World.balancedRun`, `Run.window_trace`) + `total_window` | 17 / 1-line call | **Reaches at a cost, and weaker**: covers one condition `[c]` and requires world-wide step balance rather than stretch-local balance |
| **1b** | `Stock.trace_balance` | `Prelude.balance_over_stretch_on` | Time as state (`stretchProcess` on active stretch steps) | 28 / 16 | **Reaches at a cost**; `Becoming.Prelude` sits below `Becoming.Stock`, so `balance_over_stretch_on` cannot derive from `Stock.trace_balance` without moving layers |
| **2** | `Viability.Certificate.kernel` | `Flow.held_below` | Time as state from `T` (`fromProcess T`) | 22 / 12 | **Reaches at a cost (recognition only)**: step arithmetic is identical; the kernel theorem supplies only "kept along reach" |
| **2 (world run)** | `Viability.Certificate.kernel` | `Flow.held_below` | `World.balancedRun` | — | **Does not reach** (argued, not built): `exchangeAt` admits every balanced exchange, so the sub-threshold set is not closed under `exchangeAt` steps |
| **3 (hard case)** | Two-run law `runs_related` (16 lines) | `Flow.alike_within_closed` | Flow levels on coupled conditions as runs (`levelProcess`, `levelRun`, 7 lines) + `Flow.exchange_agrees_within` in step premise | 45 / 51 (68 total incl. law + adapter for 1 case) | **Reaches by proof with small per-caller induction saving**: replaces the 32-line course-of-values time induction (`runs_related` is not in the `v1` kernel; `GoAlike.runs_agree` and `Unfolding.exchange_runs_agree` require identical moves) |

## What the Measurement Establishes

1. **Two bridges, matching two premise shapes:**
   - **World-run bridge** (`World.balancedRun`, `Run.window_trace`): carries laws whose premises hold globally at every step of a balanced world.
   - **Time-as-state bridge** (`stretchProcess`, `fromProcess`, `levelProcess`): required for the majority of web/flow laws, whose premises hold from step `T`, over a stretch, or along coupled flow exchanges.
2. **Single-law crossings add overhead rather than compression:** For Checks 1a, 1b, and 2, the bridge is longer than the direct proof and duplicates the step arithmetic, establishing correspondence by recognition rather than code reduction.
3. **Where a process law genuinely compresses (`runs_related`):** In Check 3, web coupling structure (`ClosedUnder (L.CoupledFrom W obs) region`) does not block process-level abstraction; coupling enters purely inside the step premise via `Flow.exchange_agrees_within`, while the time-horizon induction factors out into a 16-line two-run process law (`runs_related`). Four sibling `v1` proofs (`Testing.Flow.alike_within_closed`, `TimedResponse.levels_alike_before`, `Observation.apart_only_downstream`, `Thresholds.held_while`) each write a similar course-of-values time induction (estimated ~8–10 lines saved per proof when shared, noting that `held_while` requires a step-indexed / non-equality relation, later explored separately in `tmp/` / row AU).

## Verdict & Disposition (`2026-12-01`)

- **Close row CF as a completed diagnostic fit check.** Its empirical measurement (2 carriers, 2 bridges, exact line comparison, empty-axiom scratch prototypes) is recorded here; no `main` Lean modules are modified by CF.
- **Classify the 16-line two-run process law (`runs_related`) as a candidate addition for the clean `v2` core.** Do **not** land it into the `v1` core now: refactoring the 4 legacy `v1` time inductions (`Flow.alike_within_closed`, `TimedResponse.levels_alike_before`, `Observation.apart_only_downstream`, `Thresholds.held_while`) immediately before freezing `v1` would create avoidable cross-module churn without advancing `v1` soundness or freeze closure. Saving `runs_related` (together with the horizon/step-dependent generalization noted in row AU's study) for the clean `v2` core preserves `v1` stability while keeping the compression design ready for `v2`.
- **Scratch artifacts:** `tmp/carrier-fit-1129/` (`Becoming/CarrierFit.lean`, `Becoming/CarrierFitCoupling.lean`, `build1.log`–`build5.log`, `RESULT.md`) remains preserved in scratch history as git-ignored provenance.
