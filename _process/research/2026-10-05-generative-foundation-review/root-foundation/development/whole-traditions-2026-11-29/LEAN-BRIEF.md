# Row WT, stage 2: the shared brief for the Lean lanes

*29 November 2026, late. Claude session holding row WT. AI-written.*

## What we are doing

Read `tmp/whole-traditions-2026-11-29/BRIEF.md` first, for the project and the method; `AGENTS.md` holds the rules.

Eight reading teams mapped whole traditions onto the theorem stock; their reports are in `tmp/whole-traditions-2026-11-29/reads/`. Most of what they read is already proved. A few laws that several traditions hold, or that close a gap the account itself names, were not found by meaning. Your lane builds one of them.

The rule above all is Rule 1, the Lean first. The aim is a statement that says what we mean, joins an existing law by proof term, and is sharp, not more Lean. The test of a join: **your module must call the existing theorem named on your card.** Alternatively, derive that theorem's statement, or its instance, as a corollary of your law; then say which of the two you did. A law that stands beside the stock without calling it is a re-packing and fails the lane.

## Where and how

- **Workspace.** Your overlay is `tmp/whole-traditions-2026-11-29/lean/<lane>/`. The module goes at its package path inside it, `Becoming/<Name>.lean`. Write nothing anywhere else: no edit to any existing module, no commit, no generated page, no record.
- **Build.** Compile only your own module, from the package folder, through the shared queue (at most three Lean runs at a time on this machine):

  ```
  cd /Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/becoming
  BECOMING_JOBS=1 /Users/ren/theories/tmp/round-a-1129/leanq.sh python3 -B scratch_build.py /Users/ren/theories/tmp/whole-traditions-2026-11-29/lean/<lane> Becoming.<Name>
  ```

  A run takes seconds when nothing below has changed. It must report the module clean, with an empty `with_axioms`. Use at most 30 runs. If the queue prints ON HOLD, run the same command again; a held attempt does not count.
- **Load.** This Mac is shared by many sessions and is heavily loaded, so build only your module. Run no full check, no `lake build` and no gate.
- **Core rules.** Your module may import only `Init` and existing `Becoming.*` modules (no Mathlib). It must have no `sorry`, no `axiom`, no `Classical`, no `noncomputable` and no `native_decide`; `decide` on small finite cases is fine. Use decidable relations and finite lists, as the stock does (see `Becoming/Exclusion.lean`, `Becoming/Context.lean`, `Becoming/Continuity.lean`).
- **Names.** Name each theorem at what it proves, the way the stock does: `glues_iff_agree`, `level_kept_of_plans`. Do not name it after a tradition or a person. The module docstring opens with what the module proves and on which premises, then gives each case and where it comes from in the reading, with its citation.

## What your lane delivers

1. The module, compiled clean with no axioms, holding:
   - **the law** (an iff where the card asks for one);
   - **the join**, a theorem whose proof term uses the named existing theorem, or the corollary that derives it;
   - **the cases**: the tradition's worked examples from the reading, as theorems checked by `decide` or by the law, each with a docstring citing the passage;
   - **the walls**: for each premise the card names, a counterexample showing the law fails without it, as a theorem.
2. A note at `tmp/whole-traditions-2026-11-29/lean/<lane>/NOTE.md`, at most 600 words, giving:
   - each theorem's statement in plain English, with its premises;
   - which existing theorem the module calls, and the line of the call;
   - the scratch-build result (clean, `with_axioms`);
   - what you tried that failed;
   - anything in the card that turned out wrong.

   Say what is proved, and nothing beyond it.
3. A final answer of at most 200 words: the main theorem's name and statement, the join, the build result, and anything left open.

If you find the law already in the stock by meaning, under another name, stop and report it with its file:line: that is a finding, not a failure. If the card's statement is false, or not provable without an axiom, say so. Give the counterexample or the obstruction, and offer the strongest true form you can prove.
