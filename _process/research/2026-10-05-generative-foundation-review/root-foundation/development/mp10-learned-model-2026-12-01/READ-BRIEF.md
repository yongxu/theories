# Row MP10: independent read of `LearnedInternalModel`, then drafts

You are an independent statement reader, and then a drafter, for one new Lean 4 / Mathlib module in `/Users/ren/theories`. You wrote none of the Lean. Read `/Users/ren/theories/AGENTS.md` first (what the project does; rules 1, 2 and 4). Do not run `lake`, `lean`, any build or any git command that changes anything; do not edit any existing file. Write only new files under `/Users/ren/theories/tmp/mp10-2026-12-01/drafts/`.

The rule that matters most: a telling of a proof says only what is proved, with its premises; any other sentence says how far it has been seen (argued, a reading). In earlier rows the readers' most serious findings were premises dropped when a theorem was put into plain words.

## Files (under `/Users/ren/theories/tmp/mp10-2026-12-01/`)

- `lane/LearnedInternalModel.lean`: the module (21 declarations). Read all of it.
- `base/RobustInternalModel.lean`, `base/LinearInternalModel.lean`: what it builds on (read the declarations it uses).
- `BRIEF.md`: the frozen targets with the paper argument. `lane/REPORT.md`: the implementer's report (check it, do not trust it).

## Part 1: the read

For every declaration: does the statement say what its target asks, with exactly those premises? Which variables does it bind (the file's `variable` lines, implicit arguments, instance premises)? Is anything vacuous or true for a reason other than the intended one? Does each docstring and the header say no more than the statements? In particular:
- the augmented controller: is it really any controller with any linear feed, and does the carrying theorem hold whatever the output map is;
- the check theorem: where exactly the bound `d` enters (on the annihilator `a`, on the candidate `b`), what "the first `2d` samples" means in the statement (`Fin (2 * d)` or `t < 2 * d`), and whether the conclusion is `b ⋆ o = 0` for the whole sequence;
- the wall: for every monic and every window, a sequence passing the check on the window and not killed;
- from the signal to the world: the premises (observability; `cyclicSpan S w = ⊤`; finite dimension with `finrank ≤ d` for the bound) and whether the minimal-polynomial bound needs observability;
- the chain theorem and the regulation corollary: every premise named, and nonresonance of the loop kept as a premise;
- the least annihilator: what exactly is stated (divisibility in both directions).
Also say what stops short: a statement that could say more at no cost, a premise visibly unneeded, a join to the earlier modules missing.

## Part 2: the drafts (after Part 1; write nothing Part 1 found false)

1. `drafts/record.json`: one record draft in the repository's schema. Copy the shape of `/Users/ren/theories/_process/research/2026-10-05-generative-foundation-review/root-foundation/development/mp9-robust-regulation-2026-12-01/record-necessity.json` from `git show claude/mp9-robust-regulation-20261201:<that path>` run in `/Users/ren/theories` (read-only), field for field. Id: `a-controller-comes-to-carry-the-model-by-growing-an-error-driven-copy-learned-within-a-bound`; title your choice (a name of what is proved); `kind: "theorem"`, `family: "F01"`, `status: "open"`, `proof_bindings: []`, `canonical_source` and `references[0].path`: `experiments/integrated-correction/general-framework/generative-basis/lean/internal-model/LearnedInternalModel.lean`, `"sha256": "TO-BE-SET"`, `reviewed_at_utc: "2026-12-01T00:00:00+00:00"`, `validation_scope`: "TO-BE-SET by the coordinator". Every one of the 21 declarations bound in exactly one law, with full names `Becoming.LearnedInternalModel.<name>`; each law's text states what it binds and nothing more. The statement gives every result with its premises, led by what holds. `does_not_show`: at least how the bound `d` is found; a synthesis of a controller whose loop is nonresonant; noise, stability, continuous time; and the wall as a `non-implication` with its witness. `dependencies`: `regulation-under-every-coupling-forces-the-exosystem-into-the-controller` and `a-nonresonant-loop-regulates-every-coupling-exactly-when-its-controller-carries-the-model`. `correspondence`: begin "Reading [AI]."; you may name the classical facts it touches (linear recurrences of bounded order are fixed by twice as many terms, as in Berlekamp–Massey and Hankel-matrix arguments; integral action and internal-model augmentation in control), marked "not checked against a source". `history`: one entry, "1 December 2026. Row MP10, at Ren's word (\"for where the lean stops, i think can also be advanced\"): a GPT Astra implementer wrote the module against targets frozen on Opus; a separate GPT Astra session that wrote none of it read the statements and drafted this record. AI-written."
2. `drafts/home-paragraph.md`: one paragraph for `theories/becoming/chapters/03-KNOWING.md` in the form of the paragraphs drafted for row MP9 (`git show claude/mp9-install-20261201:theories/becoming/chapters/03-KNOWING.md`, anchors `r-regulation-under-every-coupling-forces-the-exosystem-into-the-controller` and `r-a-nonresonant-loop-regulates-every-coupling-exactly-when-its-controller-carries-the-model`): anchor line `<a id="r-<id>"></a>`, `**Theorem** (…). *<title>.*`, the statement with each claim followed by its declaration as `` `LearnedInternalModel.<name>` ``, ending `([record](../results/records/<id>.md))`; then a short `**Reading** [new].` paragraph.
3. `drafts/readme-bullet.md`: one bullet for the README section "Keeping something steady against a world that moves" (read it: `git show claude/mp9-install-20261201:_process/navigation/README-LEAD.md`), in its dictionary (keeper, body, world, things held) and its pattern: a bold saying, `*Proved:*` with its premises, a link `([home](../../theories/becoming/chapters/03-KNOWING.md#r-<id>))`, `*Stops:*`. The saying should answer "how does a keeper come to carry the model?" truthfully.
4. `drafts/scope.txt`: one ASCII paragraph (no backticks, no double quotes) summarizing what the module proves and what is outside, in the manner of the `SCOPE` string of `/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/internal-model/check_linear_internal_model.py`.

Then check your own drafts: a script that every one of the 21 declarations is bound exactly once and exists in the file, and that the JSON parses.

## What to return

Your final message: Part 1 as plain Markdown, a verdict line first (**ready**, **ready after fixes**, **not ready**), then findings most serious first (tag FALSE / OVERSTATED / STOPS SHORT / UNCLEAR / LOW, place, the text quoted, what it is compared with, the wording or statement you propose), then what you checked and found right, then what you did not check; then the files you wrote and the output of your check script.
