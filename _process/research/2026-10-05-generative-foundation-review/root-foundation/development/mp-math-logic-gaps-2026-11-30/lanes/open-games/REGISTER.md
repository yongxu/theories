# Row MP, lane open-games: register (30 November 2026)

## What the lane proves

Deterministic open games with sequential, perfect-sequential and parallel wiring. Decisions choose from finite nonempty menus that may depend on the history, by natural-number utilities. Every finite chain of decisions in perfect sequence has a profile at equilibrium at every history (`PITerm.perfect_exists`, through `HeldForReading.bestOf_best`). Given a selection of the earlier part, a perfect composite has an equilibrium exactly where the later part has one strategy at equilibrium at every history (`seqPerfect_exists_iff`). Two witnesses mark where this stops. In the entry game a threat at an unreached history passes the played-history check but is not perfect, and by the kernel's `agree_refutes_closed_cert` and `exactSummary_iff_fibers` no certificate closed under same play decides equilibrium. Matching pennies has no equilibrium in parallel, or in sequence with a blind later mover. On finitely listed menus, two decisions in parallel are at equilibrium exactly at `EndogenousOrder.PureNash` (`par_decisions_equil_iff_pureNash`). In the stock's drawers-in-turn model:
- a perfect profile exists exactly where every floor is at most what is given (`perfect_exists_iff`);
- from round `N·k` on, revision from any start is one perfect profile (`revised_one_profile`, `revised_perfect`);
- perfect is exactly that no drawer gains at any node by changing its whole rule within its bounds (`perfect_iff_no_rule_change`).

## Modules and build

All three are in `overlay/Becoming/`, core and `Init`-only:
- `Becoming.PerfectInTurn`: 28 theorems (sha256 `dfdf0148…`).
- `Becoming.OpenGames`: 27 theorems, 64 declarations (`b51a8398…`).
- `Becoming.OpenGamesOneShot`: 4 theorems (`aa5b64b5…`).

That is 59 theorems. The final combined scratch build gives `unclean: []` and `with_axioms: {}` for all three (`build-all.json`). The proof-term lister was rerun (`lister/lister-out.txt`); apart from the removed name, its output is unchanged. This session used 2 queue runs, 16 for the lane. The full suite, the core run and the gate were deliberately deferred.

## This session (finishing fixer)

- **Removed `floors_from_every_start`.** It re-derived the first conjunct of the stock's `revised_at_floors` and was no better. For the least `p` it admits, the stock's `p·N` is never larger than `N·k`. Applied to `revise start` with `revised_shift`, the stock also covers any start from round `p·N + 1`. The module doc and `revised_reaches_perfect_floor` now say this and point to the stock.
- **Fixed the wording of the "Existence, exactly" bullet and of `revised_perfect`.** Round `0` needs the start's bounds only where `N·k = 0`.
- **Narrowed the PureNash bridge sentences in both module docs** to menus listed by a finite nonempty list.
- **Fixed three docstrings:**
  - `seq_needs_uniform`: a selection can pick a different strategy at each input.
  - The module bullet of `perfect_iff_no_rule_change`: the deviating rule stays within its bounds.
  - `later_changed_differs`: names the identity law, level `1` at step `0`, and `changedAt … d 1 1 0`.
- **Recorded the duplicate across lanes.** `pennies_no_pureNash` and the module doc now name lane equilibria's `Equilibria.MatchingPennies.no_equilibrium` (second conjunct) as the same fact.
- Previous files are kept in `prev2/`.

## Owed

**Payload status (30 November, after the folds):** item 1 was done in the joint, and item 2 on the payload branch: `Optimum`'s drawers-in-turn paragraph cites `PerfectInTurn`'s existence law.

1. **The matching-pennies duplicate.** Owner: the row MP joiner or integrator.
   - The facts: `OpenGames.pennies_no_pureNash` (`OpenGamesOneShot.lean:70`) and the second conjunct of `Equilibria.MatchingPennies.no_equilibrium` (lane equilibria, `Equilibria.lean`).
   - The edit: whichever module lands second imports the other. It adds a `Bool`-cases lemma: `matcher a b = (Pennies.pay a b).1` and `mismatcher a b = (Pennies.pay a b).2`. With it, it derives its `¬ PureNash` from the other's by unfolding `PureNash` pointwise. A transport through `funext` would bring in `Quot.sound`, so it is not used. Both docstrings then say which statement is the case.
2. **The stock's module doc on drawers in turn.** Owner: the integrator, at landing. This is an edit to a stock module.
   - Where: `L/becoming/Becoming/Optimum.lean`, the drawers-in-turn paragraph near line 351, after "(`Optimum.InTurn.floors_perfect`)".
   - Add: "for every law and every floor at most what is given, a perfect profile exists, and from round `N * k` revision from any start is one (`Optimum.InTurn.perfect_exists_iff`, `Optimum.InTurn.revised_perfect` in `Becoming.PerfectInTurn`)".
   - Also: the drawers-in-turn record and Optimum's home gain the same line through the result workflow, not by hand.
3. **The join with lane equilibria's "existence without Brouwer".** Owner: lane equilibria, or the joiner.
   - The edit: `Becoming.Equilibria`'s module doc cites `Optimum.InTurn.perfect_exists_iff` as existence by backward induction, with no fixed point, for drawers in turn.
4. **Existence for coupled drawers** (the critic's option d). Owner: open, with Optimum and CoupledDrawers as its home. Not done.
   - The work: a new module with a coupled `revise`, and existence of `Optimum.Coupled.Perfect`.
   - What it gives: `perfect_exists_iff` becomes its case through `Optimum.Coupled.perfect_uncoupled` at `c = 0`.
5. **The value-of-information join.** Owner: open. Not done.
   - The work: an imperfect-information decision whose `Equil` is stated through `Model.after`.
   - What it gives: `Pennies.blind_not_uniform` stands as a case beside `HeldForReading.reading_gains_iff` and `cell_policy_iff`.
6. **The one-shot deviation join, made by proof term.** Owner: the constructive-synthesis package. Optional.
   - Now: `perfect_iff_no_rule_change` is joined to `ConstructiveSynthesis.APS.one_shot_deviation_principle` by telling only. That theorem is discounted and on ℝ.
   - The work: a Mathlib-side bridge from the finite-horizon `Nat` model.
7. **The kernel instances.** Owner: the integrator.
   - `Entry.no_closed_cert` and `Entry.no_play_certificate` are kernel theorems instantiated. They were kept because the critic's amended P4 lists them; LANES.md said docstring only.
   - The edit, if the integrator folds them: delete both, and keep the module-doc sentence that names `Kernel.Modal.agree_refutes_closed_cert` and `exactSummary_iff_fibers`.
8. **Landing.** Owner: the integrator, through `_process/RESULT-WORKFLOW.md`.
   - The work: add the three modules to the root imports; then the core run, `tools/research/proof_uses.py` and the render.
