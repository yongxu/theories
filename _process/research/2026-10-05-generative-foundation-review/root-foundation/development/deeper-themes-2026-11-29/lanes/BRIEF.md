# Row DT brief: three deeper wisdoms into the Lean (shared by every lane)

## What we are doing

The repository at `/Users/ren/theories` maps 道理 / wisdom: it proves the minimal invariants of how things persist or drain what sustains them, where bounded selections go blind, why self-reinforcing races lock and when turning comes too late. The proofs are in Lean 4, so that humans and AI, across languages and traditions, share one checkable ground. Read `AGENTS.md` (the seven rules) first. Rule 1 counts most here: get the Lean right first, constructive and sharp. Its statements must say what we mean, join across layers, and show either a design principle or a sharp obstruction. More Lean is not better Lean.

Ren asked which core wisdoms the map had not explored. Three were named as deeper: **ending and letting go**, **flourishing beyond continuing**, and **practical wisdom (phronesis, 经与权, 时中)**. His word to this row was "please go deeper". The records were read first, and all three themes are already in the ledger under the account's own names. Read `_process/research/2026-10-05-generative-foundation-review/root-foundation/development/deeper-themes-2026-11-29/COVERAGE.md` before anything else. Your lane is one of the three narrow pieces it lists as not found. The board row is DT in `_process/BECOMING-WORKBOARD.md`.

## How the stock is read

- Records: `theories/becoming/results/records/<id>.json`. Each has `laws` (with the Lean `declarations`), `does_not_show` and `next_delta`.
- Lean, core package: `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/*.lean`. The core is `Init`-only and has zero axioms: no Mathlib, no `Classical`, no `propext`, no `funext` unless the module already lives with it. The kernel anchors are `Becoming/Kernel/{Modal,DissipativeOpen,Enriched,Diagonal,FiniteCounting}.lean`.
- What a proof calls, by proof term: `theories/becoming/results/atlas/proof-uses/<Module>.jsonl`.
- Search for a law by meaning (record titles and summaries) before saying it is absent. Earlier sessions called laws absent three times in one day and were wrong each time.

## Rules for this round

1. **Write only under your lane folder** `tmp/deeper-themes-2026-11-29/<lane>/`, with a new module at its package path inside `overlay/` (for example `overlay/Becoming/Foo.lean`). Edit no tracked file. Make no commits. Leave `git status` of the checkout unchanged apart from your folder.
2. **Build with the scratch builder, through the shared queue, compile only:**
   `cd /Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/becoming && /Users/ren/theories/tmp/round-a-1129/leanq.sh env BECOMING_JOBS=1 python3 -B scratch_build.py /Users/ren/theories/tmp/deeper-themes-2026-11-29/<lane>/overlay Becoming.Foo`
   It prints `unclean` and `with_axioms`; both must be empty (`{}`) for a core module. If the queue says ON HOLD, wait and run it again; never bypass the queue. This Mac is shared by many sessions (load averages of 30–80), so run no full suite, gate or core run: the landing run comes later, through the integrator.
3. **Generalize below, not beside.** A union is **by proof** when an existing proof body of several lines can go because it becomes a case. It is **by recognition** when the old statement is an `rfl` or a single iff away and nothing is saved. Say which, with line counts. Compile a fit check before you claim a union; if it saves nothing, withdraw it and say so. That is a good result, not a failure.
4. **A witness that a premise is needed** must meet every other premise, checked by Lean.
5. **Names say what is proved,** in the core's vocabulary: formation, course, reading, census, arising, ceasing, widening, reach, need, draw, renewal, margin. Use no names from markets or the military. Each theorem gets a docstring that says, in plain English, what it proves and under which premises.
6. **Each theorem stands on its premises.** Keep a statement that is true only on a witness apart from the general law. Put no hypothesis in that the proof does not use.
7. **Push a statement to its end.** When a target turns out false as phrased, find the sharpest true statement nearby and the witness that refutes the rest, rather than only narrowing the wording.

## Report

Write `tmp/deeper-themes-2026-11-29/<lane>/REPORT.md` (at most 700 words), then end your answer with the same text. It must say:
- each theorem proved: its Lean name, its statement in plain words, and its exact premises;
- what it calls by proof term from the existing stock (theorem names);
- the scratch build's verdict and its axiom report;
- fit-check numbers (lines removed against lines added), where a union was tried;
- what failed, what was withdrawn, and what is still open.

Do not describe a result more broadly than the statement.
