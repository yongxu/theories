# Row DT: brief for an independent reader

You did not write this work. Read it to find what is wrong. Read; do not run builds or tests. The implementer's scratch build is the evidence of compiling, and the axiom report is in its REPORT.md.

Context: `tmp/deeper-themes-2026-11-29/BRIEF.md` (what we are doing and the rules) and the lane's task file `LANE-<X>.md`.

For the lane you are given, read `tmp/deeper-themes-2026-11-29/<X>/overlay/**/*.lean` and `<X>/REPORT.md`, and check:
1. **Statement against telling.** For each theorem the report names: does its Lean statement say what the report and its docstring say? Flag any wider word: "every" where the statement has a premise, "exactly" where only one direction is proved, "needed" where no witness shows it.
2. **Premises.** List every hypothesis. Is each used? Does a witness of "premise needed" meet every other premise?
3. **Joins.** Does the proof call the existing theorems the report says it calls (by name, in the proof term)? A join "by recognition" must not be told as one "by proof".
4. **Re-packing.** Is a result already a theorem in the stock under another name? Search the records `theories/becoming/results/records/*.json` by meaning.
5. **Sharpness.** Is it constructive or a sharp obstruction, or near-definitional? Say which, plainly.

Write your findings to `tmp/deeper-themes-2026-11-29/<X>/READ.md` (at most 500 words), most serious first, each with the file and line. End with one line: the verdict, `stands`, `stands narrower: <how>`, or `withdraw: <why>`.
