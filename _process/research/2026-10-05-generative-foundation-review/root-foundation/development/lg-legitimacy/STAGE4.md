# LG stage 4: silenced, a standard cannot be restored

30 November 2026, at Ren's word "please" to building the handoff obstruction. AI-written. The Lean is in `Becoming.Soundness` on payload branch `claude/lg-stage3-20261129` at `21cabf439`, ready for the integrator's batch with stage 3. No other module was edited. `RuleHandoff.lean` is held by KJ/RA, KJ round 3 and NP; their changes there are proof bodies only, so every name used here survives.

## What is proved

- **The obstruction that uses `only`.** Take a region that holds at a state, is kept along every step, and in which no move is by one the standard then in force acts on (`Silent`). A recoverable state of that region where the standard fails refutes re-revisability (`ReRevisable.not_of_silenced`). In the region, only moves that keep the standard are made, which is exactly `ReRevisable.only`, so the failure persists along every course (`not_of_locked`).
- **`only` carries the weight.** A one-move flip in which the standard acts on no one is silent everywhere and meets every other premise. Yet a move by one it does not act on repairs it at once (`silenced_needs_only`); what fails is `only`.
- **A stronger lock in `RuleHandoff`, which needs no `only`.**
  - With no yes-voter no ballot passes governance (`governance_of_no_yes_voters`), so with nobody present none does (`governance_of_nobody_present`).
  - "Nobody present, and the rule as it is" is kept along every step of the protocol (`nobody_present_keeps_rule`). Review, entry and proposal need someone present; adoption needs governance; integration needs voters; a handoff only narrows who is present. No event adds anyone back.
  - So from a recoverable state with nobody present, whatever failure the rule meets, whoever its moves are by and whomever it acts on, no course repairs it (`handoff_to_none_not_reRevisable`).
  - At the revised rule, one handoff to no one leaves `timedTwo` beyond repair (`revised_handed_to_none`).
- Two list facts (`reverseAux_length`, `eraseDupsBy_loop_length`) are proved without `propext`. `List.length_reverse` would have brought it in.

## Checks

`scratch_build.py` built `Becoming.Soundness`: 33 theorems, clean, empty axiom report. `test_theory_graph` passed: 16 OK. Not run: the core run and the full gate.

## The reader

One Opus reader read the change without building. Findings taken:
- **The first commit message overstated.** It called the `RuleHandoff` result an instance of the silenced obstruction. It is a stronger lock that never uses `only`, and the header and docstring now say so.
- **`not_of_silenced` was stronger than needed.** It asked for silence over the whole space; it now takes a silent region kept along every step.
- **Nothing showed `only` carried the weight.** `silenced_needs_only` now shows it.
- **The governance lemma is generalized** to no yes-voters.
- **The length lemma is now an equality.**
- **The "no event adds anyone back" reason is stated**, as a Rule 2 reading.

Left:
- **A silenced instance in `RuleHandoff` itself.** It would need the standard to carry the roster (`q s := (s.rule, s.roster)`) and a mover for ballots, which have many voters.
- **Moving the list facts.** Their home is `Prelude`, once that module is next edited.
