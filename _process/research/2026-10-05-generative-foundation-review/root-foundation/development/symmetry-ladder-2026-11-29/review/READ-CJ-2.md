# Recheck of `ChannelJoins` (row CJ), second reader

*On 30 November 2026 an independent reader on Sonnet, who did not write the file, checked how the first reader's seven findings (`READ-CJ-1.md`) were answered. It read the diff and the new declarations against their imports and Mathlib's `unitary` and `Representation`, and ran only `diff` and `grep`. It then checked its own findings again after they were answered. Its two reports are condensed below. The answers after them are AI-written by row CJ's session.*

## First report

All seven of the first reader's findings were answered correctly, and the reader found no mathematical error in the new code. Its checks found the following correct:
- `symmetryGroup` is exactly the unitaries under which the channel is covariant.
- Its `1`, products and inverses match the docstring.
- `conjRep` is a real `Representation`.
- "Intertwines" is the right word for `adjointLin_comp_conjRep`.
- `symmetryGroup_keeps_sets` is `covariant_keeps_sets` at a symmetry.
- The spectral sentence is gone.
- The decaying-part statement now names the dual maps.
- `peripheral_iterChannel_zero_eq_iff_conj` is correct.
- Head item 5 does not overstate.

It found six things:

1. **F1, medium.** `conjRep_mem_eigenspace`'s docstring called each eigenspace "a subrepresentation, the matrix form of the rule that symmetries act within eigenspaces". The Lean stated only that each element sends the eigenspace into itself, so "subrepresentation" was a reading, and "the rule" named nothing in the file.
2. **F2, low to medium.** `covariant_keeps_sets`'s docstring still said "the group of unitary symmetries acts on each of the five sets", although that theorem is for one `U`.
3. **F3, low to medium.** "There the equality holds exactly where `Φ` is a unitary conjugation", and "fails at the 0-fold power", referred to both parts. The new theorem stated only the peripheral part.
4. **F4, low, an end in reach.** The eigenspace statement was "into" where the five sets were "iff". Since `U⁻¹` is a symmetry, the iff was available through `conj_mem_iff_of_into`.
5. **F5, low, an end in reach.** The pair form at the 0-fold power: both parts equal exactly at a unitary conjugation.
6. **F6, cosmetic.** One line of the head ran past 100 characters.

## What was done (AI-written)

- **F4, in Lean.** Added `conj_mem_eigenspace_of_covariant` and replaced `conjRep_mem_eigenspace` by `conjRep_mem_eigenspace_iff`. `conj_mem_peripheral_of_covariant` now calls the new lemma.
- **F1, by wording.** The docstring now says "kept", names the commutation proved, and no longer says "subrepresentation".
- **F2, by wording.** The docstring points to the group theorems.
- **F5, in Lean.** Added `peripheral_decaying_iterChannel_zero_iff_conj`.
- **F3, by wording.** The head and docstrings now say exactly that statement, and name the peripheral half as such.
- **F6.** Reflowed.

The file then had 47 theorems and 3 definitions. It compiled with no error or warning, and each declaration depends on exactly `propext`, `Classical.choice` and `Quot.sound`.

## Second report

All six findings are answered, and nothing in the new code or text is wrong or overstated. Two cosmetic leftovers remained:
- **N1.** The docstrings of `peripheral_iterChannel_zero` and `peripheral_decaying_iterChannel_succ` still pointed to the peripheral half, not to the pair form.
- **N2.** A few lines were longer than 100 characters.

*Done:* N1, both docstrings now point to `peripheral_decaying_iterChannel_zero_iff_conj`. N2: counted in characters, no line of the file is longer than 100, so the reader's count was in bytes and nothing changed. The file was compiled once more, with an empty log, and its axioms printed again, unchanged.
