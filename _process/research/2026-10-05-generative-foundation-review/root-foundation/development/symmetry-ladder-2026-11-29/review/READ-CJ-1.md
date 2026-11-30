# Read of `ChannelJoins` (row CJ), first reader

*An independent reader on Sonnet, 30 November 2026, who did not write the file, read the first compiled version of `ChannelJoins.lean` (36 theorems and 1 definition), its imports and the register's end forms. It read the code only and ran nothing. Its report follows in substance, condensed; the answers after it are AI-written by row CJ's session.*

## The reader's findings

No theorem is false and no premise is hidden. The defects are in the module head and in two docstrings.

1. **Medium.** Head item 4 and the docstrings of `covariant_mul` and `covariant_keeps_sets` said the symmetries "form a group, and that group acts on each of the five sets". The file stated no such group. `covariant_mul` states covariance under `U * V` but not that `U * V` is unitary; that `1` is a symmetry was not stated; and there was no `Subgroup` and no action law. The reader proposed a `Subgroup` of the unitary group, with the conjugation's composition law and the five sets kept for each element.
2. **Medium.** "The spectral form is recalled as known for channels (not checked here against a source)." The sentence was unclear, since `spectrum_norm_eq_one_iff_conj` is proved in the file: a reader could take it that the result is only recalled.
3. **Medium.** "A matrix decays exactly where its images under the iterated channels tend to `0`" reads as `(iterChannel Φ k).apply`, while the Lean states the dual maps, `(iterChannel Φ k).adjoint A`. It is also a rewrite of the definition.
4. **Low to medium.** "At `k + 1 = 0` it fails" holds only for a channel with a nonzero decaying part; for a unitary conjugation the equality holds at the 0-fold power. The reader proposed proving the failure from `decaying Φ ≠ ⊥`.
5. **Low.** "Every theorem is for every Kraus channel `Φ` on `n × n` complex matrices" is not literally true of the lemmas on matrices and submodules (`eq_of_le_of_isCompl`, `energy_conj`, `conj_gram`, `conj_back`, `conj_conjTranspose`, `conj_mem_iff_of_into`), or of K1, which takes two channels on different index types.
6. **Low.** "Each by one line" is wrong: the two inclusions take about eight and five lines.
7. **Low.** J5 gives iff forms for five sets (the multiplicative domain added), stronger than the register's "into" for four. One sentence saying so would help.

Checks that came out right:
- `peripheral_eq_top_iff_conj` holds for every Kraus channel on `n × n` with any finite index type, and has no hidden premise.
- J2 (a), (b), (c), J3 (a) to (d) and K1 match the register's end forms exactly, up to namespaces.
- Every name in the head is in the file or a checked import.
- The other docstrings read are exact.

The reader also offered one option: bundle the five equivalent conditions of J3 into one theorem.

## What was done (AI-written)

1. **Pushed to the end in Lean.** Added `symmetryGroup`, the subgroup of Mathlib's `unitary (Matrix n n ℂ)` of the unitaries under which `Φ` is covariant. It holds `1`, and its products come by `covariant_mul` and its inverses by `covariant_conjTranspose_self`. Added `conjRep`, conjugation as a Mathlib `Representation` of that group on the matrices, whose `map_mul'` is the composition law, and `adjointLin_comp_conjRep`, where the dual map intertwines it. Added `conjRep_mem_eigenspace` (every eigenspace of the dual map is kept; later replaced by `conjRep_mem_eigenspace_iff`, see `READ-CJ-2.md`, F4), `symmetryGroup_keeps_sets` (the five sets, for each element), and the helpers `unitary_conjTranspose_mul`, `mem_symmetryGroup`, `conjRep_apply` and `conjLin_apply`. The head has a new item 5, and `covariant_mul`'s docstring now says only what it states.
2. **Deleted.**
3. **Reworded.** The head and the docstring now say "its images under the dual maps of the iterated channels, `(iterChannel Φ k).adjoint A`", and call it a rewrite of the definition.
4. **Pushed to the end in Lean.** `peripheral_iterChannel_zero_eq_iff_conj` states that the 0-fold channel has `Φ`'s peripheral part exactly where `Φ` is a unitary conjugation. This is the exact boundary, so the reader's one-way form is its case. The head and the docstring of `peripheral_iterChannel_zero` are reworded to it.
5. **Reworded** to "each theorem about channels … on any finite index type …; the lemmas on matrices and submodules carry their own".
6. **Reworded** to "each by a short argument".
7. **Added** one sentence to head item 4.

The option of bundling J3's five conditions was not taken. The four equivalences are each one line from the others, and a bundle would restate them.

After these changes the file has 45 theorems and 3 definitions. It compiled with no error or warning, and every declaration depends on exactly `propext`, `Classical.choice` and `Quot.sound`. The read version is kept in the lane as `ChannelJoins-v2-read1.lean.bak`, and a second reader rechecked the changes (`READ-CJ-2.md`).
