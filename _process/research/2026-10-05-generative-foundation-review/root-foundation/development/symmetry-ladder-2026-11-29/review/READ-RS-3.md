# Row RS2: independent read of the last section of `ResidueSpectrum.lean`, and its recheck

*The reports of a reader on Sonnet who did not write the file, 30 November 2026, on the section row RS2 added (the classical channel's peripheral part and stable set), against the version before it (kept as `lanes/rs-residue-spectrum/ResidueSpectrum-rs-landed.lean.bak` in git-ignored `tmp/`), and its recheck of the version that answered it. Read only; no Lean run. Copied verbatim by row RS2's session.*

## The read

1. Reading paragraph, "Row SY's `stableMultDomain_rahaman_of_faithful_state` identifies the stable set with the peripheral part". This misdescribes that theorem and joins two different sets.
   - The theorem gives bijectivity of `stableMultAdjoint`, the inverse formula, `IsCompl` of `stableMultDomain` with `decaying`, and the unit-circle spectrum. It does not state stable = peripheral. That equality needs `peripheral_le_stable_of_faithful_state` plus the complement, and no theorem states it.
   - `stableMultDomain` (both gaps) is not shown equal to `stableZeroGap` (right gap only) for a classical channel.
   - Fix: "Under a faithful invariant state, row SY's theorem makes `stableMultDomain` complementary to the decaying part, and `peripheral_le_stable_of_faithful_state` puts the peripheral part inside it. This module's `classical_stable_eq_peripheral_iff` concerns `stableZeroGap`, which is a different set." Then reword "for a classical channel the identification holds exactly where the law is onto" so it names `stableZeroGap`.

2. Reading paragraph, "Where the law merges, a configuration that no step reaches...". "Merges" gives an unreached configuration only on a finite space, because the implication non-injective ⇒ not onto needs finiteness. The paragraph does not say finite. Fix: add "on a finite space".

3. Reading paragraph, "neither does the spectrum". This has no named theorem and is vague. The tested facts are that the peripheral part consists of diagonal matrices (`classical_peripheral_iff_diagonal`) and that the nonzero spectrum comes only from returning cycles (`classical_spectrum_iff`). Fix: say that, or mark it explicitly as a reading.

4. `classical_stable_eq_peripheral_iff` docstring, "which on a finite space is where it is one-to-one and every configuration returns".
   - Only the forward half is proved: the (←) proof derives injective and `ret` from surjective. The converse (injective with every configuration returning gives onto) is argued, not proved.
   - Fix: "(on a finite space, onto gives one-to-one with every configuration returning, which the proof uses)", or drop the clause.
   - The `finite_residue_period` scale is existential inside the proof. It is not a premise, which is accurate and fine.

Checks found right:
- `classical_peripheral_iff_fixed`: the docstring matches the statement and its premises (idempotent scale, least period). The decaying-part argument is accurate.
- `classical_peripheral_iff_diagonal`: matches.
- `classical_gap_eq_zero_iff`: "column at each configuration in the range of `T`" is correct, since the entry is `A u (T s)` with `u ≠ T s`.
- `classical_stable_iff`: "the stable set" is exactly `stableZeroGap`, the gap of the dual map vanishing at every iterate (`mem_stableZeroGap` is `Iff.rfl`). "After one step the dual map is diagonal" is correct.
- Empty type: both sides are true (trivial matrix space, T vacuously onto).
- One-point type: both sides are true (all 1×1 matrices are diagonal and stable, T is onto).
- The `Surjective` direction is not vacuous. The witness `single (T x) x` has `T x ≠ x` because `x` is not in the range.
- New bullet: each theorem it names exists, and its statements match. "At the scale" and "exactly where `T` is onto" are right on a finite space.
- Header line: fine.
- Last Reading sentence, "Whether the classical channel has a faithful invariant state exactly there is not stated here": honest, and it holds on paper. `apply ρ` is diagonal and supported on the range of `T`, so a positive definite invariant state needs `T` onto.
- Vacuity: none found.

*Between the read and the recheck (row RS2's session):* the stable set (`stableZeroGap`) is equal to the peripheral part under a faithful invariant state by row SY's `peripheral_splitting_of_faithful_state` and `stable_eq_peripheral_of_faithful_state`, which the reader had not opened. So the reading now cites that theorem. Two new theorems answer findings 1 and 4 by statements: `classical_stable_eq_peripheral_iff_returns` and `classical_faithful_state_iff`.

## The recheck

(a) All four findings are answered correctly, and the correction to finding 1 holds. `stable_eq_peripheral_of_faithful_state` (:1613) is stated for `stableZeroGap`, and the Reading now cites row SY's identification rather than StableJoin's theorem.
- Finding 1: the faithful-state identification now cites `peripheral_splitting_of_faithful_state` and `classical_faithful_state_iff`. The mix-up with `stableMultDomain` is gone.
- Finding 2: "On a finite space" is added.
- Finding 3: "neither does the spectrum" is replaced by `classical_gap_eq_zero_iff` and `classical_peripheral_iff_diagonal`.
- Finding 4: the "one-to-one and every configuration returns" clause is now backed by `classical_stable_eq_peripheral_iff_returns`.

(b) Both new docstrings match their statements and premises.
- `classical_stable_eq_peripheral_iff_returns` is stated for a finite space with decided equality. The Mathlib equivalences it names are the ones the proof rewrites with.
- `classical_faithful_state_iff` is an existential over ρ with `apply ρ = ρ` and `IsPosDef ρ`, which is the RAH hypothesis. The identity matrix is the witness where T is onto.
- The backward direction really uses bijectivity, through `Equiv.ofBijective` and `sum_comp`. The forward direction is RAH's theorem plus `classical_stable_eq_peripheral_iff`.
- The empty type is fine, since both sides hold.

(c) Every sentence in the Reading is either marked as a reading or backed by a named theorem, with two minor points.
1. "Where the law merges ... misses some configuration" rests on Mathlib's `Finite.injective_iff_surjective`, which the paragraph does not name. It is marked as a reading and is true.
2. It cites `peripheral_splitting_of_faithful_state` for "makes the stable set the peripheral part". The file's own text calls it "(i) to (iv) in one statement", and `stable_eq_peripheral_of_faithful_state` is the direct match. Citing the latter, as the new docstring does, is safer.

One small gap: the module bullet says "exactly where every configuration returns" and "exactly where the classical channel has a faithful invariant state" without "on a finite space". It is covered by context but could be explicit.

Nothing is vacuous.

*After the recheck (row RS2's session):* all three points were applied: the reading names `Finite.injective_iff_surjective` and cites `stable_eq_peripheral_of_faithful_state`, and the bullet says "on a finite space".
