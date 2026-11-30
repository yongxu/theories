# Lane perron3: the implementer's check of the record drafts, and its registry texts

*AI-written, 30 November 2026. The GPT Astra implementer wrote the Lean and did not write the drafts; this is its answer to the last tasks (`LAST-TASKS.txt`).*

The corrected drafts and [REGISTRY.md](REGISTRY.md) are ready for assembly.

- Corrected [REPORT.md](REPORT.md) to attribute the consecutive-length lemma’s removal to `FIX-2.md`. No proof called it, and it restated Mathlib’s `frobeniusNumber_pair`.
- Made the spectral statement precise. For a finite nonempty irreducible nonnegative real matrix of period `h` and rate `ρ`, the peripheral eigenvalues are the `h` distinct values `ρ ω` with `ω^h = 1`. This includes roots whose order is a proper divisor of `h`. The drafts now specify `k > 0` in the positive-power criterion.
- Restored irreducibility where the drafts described cyclic labels and the positive-diagonal criterion. The home paragraph now describes what a walk preserves modulo `h`. The landed-record edits reserve full-sequence convergence for the earlier primitive result. The record also distinguishes the reducible examples and return-length law from a general reducible spectral classification.
- Corrected the namespace of row RS’s stored theorem and identified the stock eigenvalue bound as a citation explaining the outer circle. The validation history now records three reads by one independent reader.

I verified the declaration names, witnesses, three proof dependencies, chapter anchors, all three chapter replacements, the crosswalk edit, and all nine landed-record edits. Each of the five old passages in `REGISTRY.md` occurs exactly once in its named module. The three `Perron.lean` changes are marked as offers to its owner.

The historical bibliography remains marked unverified. The Lean source was unchanged, and no build was run.

## Check of the whole-claim statement

The period is the natural gcd of the lengths with a positive return entry, including zero. For any finite real square matrix with decidable equality and a chosen vertex, it divides each return length, and a natural number divides it exactly when it divides every return length. I replaced “a root of unity of the period’s order” with the equation `ω^h = 1`. This also covers `h = 0`, when every complex `ω` satisfies the equation.

I checked the three revised laws against `wielandt_phase`, the period and counting theorems, and `cyclic_classes`. The phase law gives one positive scalar that works at every coordinate. Under entrywise nonnegativity, sufficiently large lengths are returns exactly when the period divides them. Period positivity, equality across vertices and the surjective cyclic labelling use irreducibility, with a chosen base for the labelling. I removed an extra nonemptiness premise from the descriptions of the two Mathlib predicates and distinguished the phase construction and spectral rotation at a chosen base from the peripheral classification on a nonempty type.

For a finite nonempty irreducible matrix, the draft now states both the unit-phase equivalence and the finite count of distinct peripheral eigenvalues. The positive Perron eigenpair attains the stock modulus bound. Both positive-power criteria specify `k > 0`, and the period-one criterion tests the period at the chosen vertex.

I checked the validation wording against `payload-mathlib.txt` and the assembly reports. The placed compile exited 0 with warnings as errors. Its separate axiom audit found only `propext`, `Classical.choice` and `Quot.sound` across 112 constants, including 61 theorems, 54 stated and 7 generated. I corrected the import and reviewer attributions and restored the final history entry verbatim to `draft; status set to recorded-checked with the periphery receipt at landing`. All pins were preserved. No Lean build was run.
