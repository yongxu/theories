# Row CF: one carrier or two, the fit check

*29 November 2026, the session "Theorem management strategy". Claimed on main at `41281293f` before any build. One scratch file, `Becoming/CarrierFit.lean` beside this page; built with `scratch_build.py` against main (61 modules, 60 reused, 3 seconds): 8 theorems, 10 declarations, every axiom report empty (`build2.log`). The first build failed on two pattern matches and was fixed in the file (`build1.log`). No module of main was edited.*

## What was tested

The ledger states its laws on two carriers that rarely meet: a process with its runs and traces, and levels over time on a web with a flow. Does a law stated on a process reach the web side, and at what cost against the web's own proof? Each check proves an existing web law from a process law, and an `example` proved by the web law checks that the two statements are the same.

| Check | Process law | Web law reached | Bridge | Lines: bridge / web law's own proof | Told as |
|---|---|---|---|---|---|
| 1a | `Stock.trace_balance` | `Flow.Balances.accumulates`, one condition | a balanced world as a run of the law of exchange (`World.balancedRun`, `Run.window_trace`) and one lemma that a total over a run's window is a total over its steps | 17 / a one-line call | reaches at a cost, and weaker: one condition, and balance at every step where the web law asks it only on the stretch |
| 1b | `Stock.trace_balance` | `Prelude.balance_over_stretch_on` itself | time as the state: a process whose steps are the steps of time on which the balance holds | 28 / 16 | reaches at a cost; and `Prelude` sits below `Stock`, so the stretch law cannot be made a case of the process law without moving one of them |
| 2 | `Viability.Certificate.kernel` | `Flow.held_below` | time as the state, from step T | 22 / 12 | reaches at a cost, by recognition: the step's arithmetic is the same in both proofs, and the kernel law adds only "kept along reach" |
| 2 through the world | the same | the same | `World.balancedRun` | — | does not reach (argued, not built): the law of exchange admits every balanced exchange, so the set kept below the need is not closed under its steps; the premise is about the world's own steps from T |

## What it shows

1. **The seam is not a wall.** Each law tried crosses with 17 to 28 lines of bridge and no axiom. Its statement on the web side came out exactly the existing one.
2. **There are two bridges, one per kind of premise.** A law that holds at every step of a balanced world crosses through the world read as a run. A law whose premises hold from a step T, or on a stretch, crosses only with time as the state. Most web laws are of the second kind (they say "from T", "on a stretch", "while below m").
3. **Crossing saves nothing.** In every case the content of the proof is the same arithmetic on both sides, and the bridge is longer than the web's own proof. The process laws are the reason for the web laws only by recognition, which agrees with the map and with RA's fixed-point count.
4. **For the frontier:** a composition law proved once on a process (kept regions composing through interfaces, a lax simulation transferring a kernel) can be carried to the web side for about twenty lines per law. The web side need not prove its composition laws again; nor does carrying them shorten anything that exists.

## What it does not show

- Three laws, chosen as simple ones. A web law that turns on the coupling structure of the web (alike off the closure of a difference) was not tried; it is the one where the bridge may not hold.
- The direction from web to process was not tried.
- Line counts are of declarations without their docstrings.

## The hard case: a web law that turns on the web's couplings

*Claimed on the row at `c8d289368` before it was built. File `Becoming/CarrierFitCoupling.lean` beside this page; built with `scratch_build.py` against main together with the first file (62 modules, all reused but the new one): 2 theorems, 5 declarations, axiom report empty, no warning (`build5.log`). Two builds before it failed or warned (`build3.log`: the runs were opaque `have`s; `build4.log`: two unused names), fixed in the file.*

**The process law** (`runs_related`, 16 lines with its statement): two runs of two processes stay related where each pair of steps keeps the relation and the moves at each step are related wherever the runs have been related up to it. The premise on the moves looks at the whole history so far, which is what the web law needs: there, members respond alike only where the flows have been alike so far.

**The web law as its case** (`alike_within_closed_via_runs`, 45 lines with its statement, against `Flow.alike_within_closed`, 51): each flow's levels on the conditions coupled into the region are read as a run of a process whose moves are the steps (`levelProcess`, `levelRun`, 7 lines); the region's closure under coupling enters only in the premise on the moves, through the existing `Flow.exchange_agrees_within`; the step that keeps the relation is the same cancellation as in the direct proof. An `example` proved by `Flow.alike_within_closed` checks that the statement is the same.

**Told as: reaches, by proof, with a small saving.** The case is 45 lines against 51 for the direct proof; with the general law and the reading it is 68 against 51 for this one law. What goes is the course-of-values induction on time, which each of the four sibling inductions writes out for itself; if `TimedResponse.levels_alike_before`, `Observation`'s `apart_only_downstream` and `Thresholds`' `held_while` used the same law, I estimate (not built) about 8 to 10 lines saved in each, so the law pays for itself across the four and makes "alike off the closure" one law with the coupling structure as its step lemma.

**What it shows beyond the first three checks.**

1. The coupling structure does not block the crossing: the closure under coupling is a premise of the step, on the web side, and the law along time is a process law.
2. The law needed is not one the kernel has. `GoAlike.runs_agree` and `Unfolding.exchange_runs_agree` ask for the same moves in both runs; `VSimulation.trace_sim` is about one run and some run of another process. A relation on the moves, required only where the runs have been related so far, is new as a stated law in what I searched (`runs_agree`, `runs_related`, `trace_sim` across the core); that the two existing laws are its cases is inferred, not built.
3. So the "alike" row of the kernel has a process form, and it is the one row so far whose crossing saves proofs rather than only recognising them.
