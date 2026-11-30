# READ-2: recheck of ChainLength.lean (lane oe2-steps)

Read only (file reads, grep, diff). No Lean run. The file is now 1177 lines (READ-1 saw 906). I diffed it against `ChainLength-before-fix1.lean.bak` (906 lines): the only changes are additions of Lean declarations (23 new ones, in sections 5, 6 and a new section 7). The module head (lines 1-110) is byte-for-byte unchanged. No `sorry`, `admit`, or `axiom` in the file. `ChainLength.log` is empty and the last `ChainLength` run in `runs.log` is exit 0.

## Verdict
The new Lean is sound and its docstrings match their statements, with small exceptions below. READ-1's Lean-side requests were met (stabilization step defined; the `leftKill = ⊥` iff and injectivity; the card-form corollaries; `N = 3` from step 3 under `leftKill ≠ ⊥`; the `(N-1)²` bound). Its head-side findings (1, 2, 3, 7, 8) were not touched, the head does not mention the new Lean, and the Axioms log does not cover the new declarations.

## Findings, by severity

### 1. (medium) The Axioms log does not cover 23 of the 77 declarations
- Files: `AxiomsChainLength.lean` (54 `#print axioms` lines), `AxiomsChainLength.log` (written 02:16); `ChainLength.lean` last changed 02:36.
- I extracted every `theorem/def/noncomputable def` name from `ChainLength.lean` (77) and every name in `AxiomsChainLength.lean` (54). Missing: `fin_three_of_step_five_needed`, `fin_three_of_step_four_needed`, `fin_three_stable_from_three_of_leftKill_ne_bot`, `iterZeroGap_congr_adjoint`, `iterZeroGap_stable_from_card_of_leftKill_ne_bot`, `iterZeroGap_stable_from_card_of_left_ideal`, `iterZeroGap_stable_from_pred_sq_of_leftKill_ne_bot`, `iterZeroGap_stable_from_pred_sq_sub_one_of_leftKill_ne_bot`, `iterZeroGap_stable_from_stabilizationStep`, `leftKill_eq_bot_iff`, `leftKill_eq_bot_iff_injOn`, `reindex`, `reindex_adjoint`, `sq_sub_mem_stableSteps`, `stabilizationStep`, `stabilizationStep_between`, `stabilizationStep_four_between`, `stabilizationStep_le`, `stabilizationStep_le_iff`, `stabilizationStep_mem`, `stabilizationStep_two`, `stableSteps`, `succ_le_stabilizationStep`.
- The head makes no axiom claim, but the brief says each declaration's axioms are printed. For the 54 old ones the log shows exactly `[propext, Classical.choice, Quot.sound]`, no `sorryAx`.
- Fix: add the 23 lines to `AxiomsChainLength.lean` and rerun it. Until then say "axioms of the first 54 declarations checked; the 23 added in section 7 and the `N = 3` kernel results are not".

### 2. (medium) The module head does not describe the Lean added since READ-1, and its "Not reached" now understates what is in Lean
- File and line: head 10-11, 36-50, 52-79, 106-109.
- Lean has, and the head omits: `stableSteps`, `stabilizationStep` (so `L(N)` is now a Lean number), `stabilizationStep_between` (`2(m+2)-2 ≤ L(m+2) ≤ (m+2)²-(m+2)`), `stabilizationStep_two` (`L(2) = 2`), `stabilizationStep_four_between`, `iterZeroGap_stable_from_stabilizationStep` (all Kraus index universes); `leftKill_eq_bot_iff`, `leftKill_eq_bot_iff_injOn`; the corollaries `iterZeroGap_stable_from_card_of_leftKill_ne_bot`, `..._pred_sq_of_leftKill_ne_bot` (constant from step `(N-1)²`, premise `leftKill Φ ≠ ⊥`), `..._pred_sq_sub_one_of_leftKill_ne_bot` (from `(N-1)²-1`, premises `leftKill Φ ≠ ⊥`, `3 ≤ N`); and at `N = 3`: `fin_three_stable_from_three_of_leftKill_ne_bot` (premise `leftKill Φ ≠ ⊥` only), `fin_three_of_step_four_needed`, `fin_three_of_step_five_needed`.
- Consequence for honesty of "Not reached": the head says what is missing at `N = 3` is the subalgebra premise `hR` (item 6). What the Lean now says exactly is: a channel on `Fin 3` not constant from step 4 has `leftKill Φ = ⊥` and a first step of dimension 5 or 6 (`fin_three_of_step_five_needed`). So `L(3) ≤ 4` is equivalent to excluding those, and `hR` is only a route to excluding the dimension-6 half. Head item 5 last sentence cites only the inequality `step_add_card_lt_of_leftKill_ne_bot`; the statements of "injective" and "constant from step `dim - N`" are now theorems and should be cited.
- Also note: `FlagSix.lean` in the same lane (compiled exit 0 at 02:48, head `PLACEHOLDER HEAD`, not in this brief's file list, not read by me beyond its theorem names) appears to prove `exists_left_ideal_of_finrank_six` and `fin_three_stable_from_five` unconditionally. If it lands, head item 6 and "Not reached" item 1 become stale and must be rewritten at once.
- Fix: add to the head, item 5 end: "`leftKill Φ = ⊥` iff the dual map is injective on the first step (`leftKill_eq_bot_iff_injOn`); if `leftKill Φ ≠ ⊥` the chain is constant from step `dim (iterZeroGap Φ 1) - N` (`iterZeroGap_stable_from_card_of_leftKill_ne_bot`), from step `(N-1)²` (`iterZeroGap_stable_from_pred_sq_of_leftKill_ne_bot`), and for `N ≥ 3` from step `(N-1)²-1` (`..._pred_sq_sub_one_of_leftKill_ne_bot`); at `N = 3` from step 3 (`fin_three_stable_from_three_of_leftKill_ne_bot`)." Add a new item 7: "`stabilizationStep N` is `L(N)` as a Lean number (`stableSteps`, `stabilizationStep_between`, `stabilizationStep_two`, `stabilizationStep_four_between`). At `N = 3` (`fin_three_of_step_five_needed`): a channel not constant from step 4 has `leftKill Φ = ⊥` and a first step of dimension 5 or 6; none is known; excluding them is `L(3) ≤ 4`, not proved." Rewrite "Not reached" item 1 to say the open part at `N = 3` is exactly that statement.

### 3. (medium) READ-1 finding 1 unanswered: the Verdict states "On paper `L(3) = 4`" without its caveat
- File and line: 109 (Verdict); caveat is at 71 only.
- Lean: `4 ≤ L(3) ≤ 6` (`fin_three_step_between_four_six`), plus the conditional `fin_three_stable_from_five_of_left_ideal`, plus `fin_three_of_step_five_needed`. The case `dim R = 5`, `K = 0` of the paper argument (lines 66-71: "a 5-dimensional subalgebra ... is the commutant of a rank-one idempotent or has codimension 1 in a flag stabilizer", "forces `R` to be the commutant of one rank-one matrix") is asserted without argument. The sketch at 54-61 for the 6-dimensional case treats the quotient action as a proper subalgebra of `M₂` only; the other case (image all of `M₂`, hence the kernel an `M₂`-submodule of a simple 2-dimensional module) is not named.
- Fix: replace 109 with: "`L(2) = 2`. In Lean: `4 ≤ L(3) ≤ 6`, `6 ≤ L(4) ≤ 12`, `2N-2 ≤ L(N) ≤ N²-N`. Argued on paper by one reader, not checked and not in Lean: `L(3) = 4` (the case `dim R = 5`, `K = 0` rests on an unwritten classification; the census agrees). Conjectured, numerical evidence only: `L(N) = 2N-2`." Add to 54-61 the second case or say it is not written.
- Statement that would push the Lean: `theorem fin_three_stable_from_four (Φ : KrausChannel ι (Fin 3) (Fin 3)) : ∀ k, 4 ≤ k → iterZeroGap Φ k = iterZeroGap Φ 4`, or `stabilizationStep 3 = 4`.

### 4. (medium-low) READ-1 finding 2 unanswered: "A census of all dimension sequences" is a tally of sampled channels
- File and line: 94-98. Sentences: "A census of all dimension sequences", "the only one with `L = 4` is", "the only sequence starting `9, 5, 4` is `9, 5, 4, 4`", "as the paper argument says".
- Evidence: `s5_N3.out`, `s5_N4.out` list the distinct sequences among sampled sparse small-integer channels (751,896 and 431,563 kept). "Only" means "only found".
- Fix: "A tally of the dimension sequences found among 751,896 sampled channels (sparse small-integer Kraus families): 23 sequences; the only one found with `L = 4` is `9,5,3,2,1` ... The sample agrees with the paper argument; it does not check it." Same for `N = 4`.

### 5. (medium-low) READ-1 finding 3 unanswered: "the kind where `K ≠ 0`" identifies a one-way implication
- File and line: 101-102. `K ≠ 0` implies the chain ends above dimension 1 (`K` and `1` lie in every step, `step_add_finrank_lt`); the converse fails (sequences such as `9,5,5` with `K = 0`).
- Fix: "Seeded from chains whose last step is larger than the scalars (every channel with `K ≠ 0` is of this kind)."

### 6. (low) Docstrings of inequality lemmas still say "So the chain is constant ..." as if proved there
- File and lines: 702-705 (`step_add_finrank_lt`, for an arbitrary `K`: the corollary exists only for `K = leftKill Φ`, `iterZeroGap_stable_from_finrank_sub_leftKill`), 731-735 (`step_add_card_lt_of_left_ideal`; the corollary is now `iterZeroGap_stable_from_card_of_left_ideal`), 826-829 (`step_add_card_lt_of_leftKill_ne_bot`; now `iterZeroGap_stable_from_card_of_leftKill_ne_bot`, and "injective" is `leftKill_eq_bot_iff_injOn`). The statements the Lean proves there are the inequalities.
- Fix: end each with "(the chain is constant from there: `<corollary name>`)" and for 702-705 "for `K = leftKill Φ` this is `iterZeroGap_stable_from_finrank_sub_leftKill`".

### 7. (low) `fin_three_of_step_five_needed` docstring: "that there is none is `L(3) = 4`"
- File and line: 1060-1063. Lean: `iterZeroGap Φ 5 ≠ iterZeroGap Φ 4 → leftKill Φ = ⊥ ∧ (dim = 5 ∨ dim = 6)`. That no such channel exists is `L(3) ≤ 4`; `= 4` needs the lower bound `fin_three_step_between_four_six`.
- Fix: "that there is none is `L(3) ≤ 4`, hence `L(3) = 4` with `fin_three_step_between_four_six`; not proved here." Also "not constant from step 4" is read through `iterZeroGap_eq_of_succ_eq`; the hypothesis stated is `iterZeroGap Φ 5 ≠ iterZeroGap Φ 4`.

### 8. (low) `stabilizationStep_le_iff` and `stabilizationStep_between` docstrings say "every chain" / "every `N`" without the universe note
- File and line: the iff `stabilizationStep N ≤ L ↔ L ∈ stableSteps N` (docstring "exactly where every chain on `Fin N` is constant from step `L`"). `stableSteps` quantifies over Kraus index `ι : Type` only (its own docstring says so). The universe-polymorphic statement is `iterZeroGap_stable_from_stabilizationStep`.
- Fix: "where every chain with Kraus index in `Type` is constant from step `L`".
- Also in reach and absent from this file: `theorem stabilizationStep_three_between : 4 ≤ stabilizationStep 3 ∧ stabilizationStep 3 ≤ 6` (the head states `4 ≤ L(3) ≤ 6` as a Lean result; the new number form exists for `N = 2, 4` only). `FlagSix.lean` has a `≤ 5` version.

### 9. (low) READ-1 findings 7 and 8 unanswered (evidence terms)
- 85-87: "with `L = 2N-2`" for the staircase is a numerical reading; Lean proves strictness through step `2N-2` (`stairChannel_strict`) and `L ≥ 2N-2`, not that the staircase chain is constant from `2N-2` nor its dimension sequence. Fix: "numerically `L = 2N-2` for the staircase; Lean proves `L ≥ 2N-2`".
- 88: "right-normalized" undefined (the scripts rescale Kraus operators so `∑ Kᴴ K = 1` in floating point). Fix: define it.

## Checks that came out right (one line each)
- New `leftKill_eq_bot_iff` and `leftKill_eq_bot_iff_injOn`: statements are exactly the kernel-zero and `Set.InjOn Φ.adjoint (iterZeroGap Φ 1)` forms the docstrings give; both directions proved.
- `iterZeroGap_stable_from_card_of_left_ideal`, `..._card_of_leftKill_ne_bot`: premises (`Q ≠ 0`, `X*Q ∈ zeroGap Φ`; `leftKill Φ ≠ ⊥`) match docstrings; conclusion from the proved inequality by `iterZeroGap_eq_of_succ_eq`; the `N = 0` degenerate case is harmless.
- `iterZeroGap_stable_from_pred_sq_of_leftKill_ne_bot`: arithmetic checked by hand (`M = N-1`: `M²+M+2 ≤ M²+M+1` false); premise only `leftKill Φ ≠ ⊥`; `N = 0` handled.
- `iterZeroGap_stable_from_pred_sq_sub_one_of_leftKill_ne_bot`: premises `leftKill ≠ ⊥`, `3 ≤ N` as stated; with `N = M+3`, a needed step `(N-1)²` forces `dim = N²-N+1`, then `iterZeroGap_two_eq_one_of_finrank` (its hypothesis is exactly `dim + (N-1) = N·N`) contradicts the needed step 2; at `N = 3` gives step 3, as docstring says.
- `fin_three_stable_from_three_of_leftKill_ne_bot`, `fin_three_of_step_four_needed` (`leftKill = ⊥`, `4 ≤ dim ≤ 6`), `fin_three_of_step_five_needed` (`leftKill = ⊥`, `dim ∈ {5,6}`): each docstring equals its statement; the `dim ≠ 7` step uses the right hypothesis; the claim "dual map injective" is `leftKill = ⊥`, justified by `leftKill_eq_bot_iff_injOn`.
- `reindex`, `reindex_adjoint`, `iterZeroGap_congr_adjoint`: the chain depends on Kraus operators only through `Φ.adjoint` (as `gap` unfolds to it); correct; `iterZeroGap_stable_from_stabilizationStep` therefore covers any Kraus index universe, as its docstring says.
- `stableSteps`, `stabilizationStep`, `sq_sub_mem_stableSteps`, `stabilizationStep_mem`, `stabilizationStep_le`, `succ_le_stabilizationStep`, `stabilizationStep_between` (`2(m+2)-2 ≤ L ≤ (m+2)²-(m+2)`), `stabilizationStep_two` (`= 2`), `stabilizationStep_four_between` (`6 ≤ L(4) ≤ 12`): statements match docstrings; nothing vacuous (the stable set is nonempty; the empty Kraus index cannot occur for `N ≥ 1` because `tp` would give `0 = 1`, and `N = 0` is trivial).
- `fin_three_stable_from_five_of_left_ideal`: still a reduction with `hR` in its statement; `hR` is not vacuous (the upper-triangular algebra contains `{X * E₃₃}`); head item 6 and the docstring say the premise is not proved; "constant from step 5" matches the statement.
- `step_add_card_lt_needs_ne_zero` still refutes dropping `Q ≠ 0` (instance `stairChannel 1`, `Q = 0`, `k = 3`).
- Items 1-4 of the head (pinch, orbit, staircase, bounds) and their cited names are unchanged and were checked by READ-1; `step_bound_between` and `exists_step_needed` exist in the Axioms log.
- Axioms (first 54 declarations): all `[propext, Classical.choice, Quot.sound]`; no `sorryAx`; the log's wrapped entries are the same triple.
- Scout evidence unchanged since READ-1 (directory last written 02:11); its counts were matched there.

## What L(3) is known to lie between
Lean: `4 ≤ L(3) ≤ 6` (`fin_three_step_between_four_six`). Lean, sharper structure: a channel needing step 5 has `leftKill = ⊥` and first-step dimension 5 or 6 (`fin_three_of_step_five_needed`). With `hR` (not proved here): `≤ 5`. On paper, one reader: `L(3) = 4`. Conjecture, numerics at `N = 3, 4, 5`: `L(N) = 2N-2`.
