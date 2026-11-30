# Lane halt: the implementer's last changes, its check of the record drafts, and its registry texts

*AI-written, 30 November 2026. The GPT Astra implementer wrote the Lean and did not write the drafts; this is its answer to the last tasks (`LAST-TASKS.txt`).*

All four reader findings are closed. `scheme_diagonal_boundary` and `codeRun_diagonal_boundary` state both halves of the halting-set boundary. The Mathlib file now proves `diagonal_not_computablePred` and `exists_universal_halting_gap`. Its header identifies the chosen code used to name the divergence word, and `tagStep_local` marks the observation about the former tag 9 as an argument.

**Draft corrections.** I restored the `t < 16` premise for decoding `mk`, corrected the high-block operation to return all bits above the low four, and specified that search minimizes the trial number encoding width and fuel. I corrected index names, narrowed the gate counterexample to the conclusions it witnesses, and retained soundness as a premise of certifier silence. The records and home paragraphs now include the new theorems. I also removed superseded open items and moved `Becoming.Diagonal` to related work because `HaltingGap` calls the kernel declarations directly.

The chapter anchors exist, all three chapter replacement strings occur exactly once, and every replacement’s old value in the crosswalk and landed-record drafts matches the worktree. All three records meet the text limits. The only assembly dependency is that the two instance records refer to the new `HaltingGap` record. No mathematical uncertainty remains about the requested changes.

[REGISTRY.md](REGISTRY.md) contains the three package rows, four region notes, checker text and seven exact stock-header replacements. Three replacements are marked as offers to their owners.

| Module | Theorems | Declarations / constants | SHA-256 |
|---|---:|---:|---|
| `Becoming.HaltingGap` | 13 | 17 | `7702554aa5c76226616c947f8b1f8ca5450b0bba59ffecce1d0183ce420dba6d` |
| `Becoming.SchemeFamily` | 34 | 64 | `8cc38ac2f5c14ad71e243ff7ab2513458af20b2ad2ee1eab94ee8883155b4cdf` |
| `Becoming.SchemeUniversal` | 41 | 83 | `b9877730182cac845f33a578234b4e6106bcf07e6b87564bca9d1d53b2e0dff0` |
| `KolmogorovHalting` | 15 | 21 | `3618c7d4915be2f3e8cc9f973e5fb350d6a8c9c2755fa63b916c56e5a532ebfd` |

**Final verdict.** The joint core build passed with 88 theorems, `unclean = []`, and empty `with_axioms` for all three modules. The guarded Mathlib `chain`, `file` and `axioms` runs all exited zero. They used a lane-local link to the installed Mathlib objects for `Mathlib.Computability.RE`. The axiom scan reported exactly `Quot.sound`, `Classical.choice` and `propext`.

## Check of the whole-claim statements

- **HaltingGap.** I distinguished the agreement needed for a specified diagonal witness from the closure premise that supplies one. I made the scopes of the two counterexamples explicit. The index-returning family witnesses failure of the zero-set and diagonal-decision obstructions without a gate. The constant-zero family witnesses failure of the divergence and table obstructions without a successor-after member.
- **SchemeFamily and SchemeUniversal.** I matched the operations to their tag numbers and made the selector’s two decoding steps explicit. On `word'' x k`, search requires a defined nonzero output at each earlier candidate, and primitive recursion requires a defined base and all k steps ending at the claimed value. I identified persistence and the gate as the premises used for diagonal undecidability, distinguished the interpreter from its diagonal precomposition, stated the successor-after implication in its proved direction, and included the input threshold alongside soundness in the certifier hypothesis.
- **KolmogorovHalting.** The binary decision statement agrees with membership in `Code.eval`, and the noncomputable predicate is definedness of `c.eval (encode c)`. I made the partial-value equality for `onDiagonal` explicit and identified the chosen code used to name the divergence word. The successor-after implication holds for every code number. The joint existence theorem takes no universality premise and gives one universal code with all three obstructions.
- **Validation.** The two core receipts agree on 13/17, 34/64 and 41/83 theorems/declarations, with empty declaration axiom reports. I corrected the attribution of the five generated `SchemeUniversal` lemmas using `propext`: four belong to `Term` constructors and the fifth is `Program.mk.injEq`. The lane and placed builds agree on the figures, with a header change in the placed interpreter. The study folder’s `payload-mathlib.txt` confirms the warnings-as-errors compile and 15 theorems over 21 constants, using only `Quot.sound`, `Classical.choice` and `propext`.

I preserved the JSON layout and every SHA-256 pin. No Lean file changed and no build ran.
