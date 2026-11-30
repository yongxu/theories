# READ-1: independent read of ChainLength.lean (lane oe2-steps)

Read only. I read the whole of `ChainLength.lean` (906 lines), the two logs, the scout outputs, and grepped the imported statements (`iterZeroGap_eq_of_succ_eq`, `iterZeroGap_stable_from_sq_sub_card`, `iterZeroGap_two_eq_one_of_finrank`, `kills_or_top`, `finrank_le_of_ne_top_matrix`, `iterZeroGap_one`). No Lean was run. The file has no `sorry`.

## Verdict in one paragraph

The Lean is sound and every named theorem says what the head says it says. The defects are all in sentences around it. The worst are a Verdict line that states "On paper L(3) = 4" without its caveat, and a "census of all dimension sequences" that is a census of sampled channels. Three "constant from step ..." claims are readings of inequalities the Lean proves, not statements it proves. Two reachable theorems are left unstated.

## Findings, by severity

### 1. (medium) The Verdict says "On paper `L(3) = 4`" without the caveat that sits 40 lines above it
- File and line: `ChainLength.lean` 109 (Verdict). The same claim appears in the "Not reached" list at 62-71.
- Sentence: "On paper `L(3) = 4`."
- What the Lean states: only `4 ≤ L(3) ≤ 6` (`fin_three_step_between_four_six`), plus the conditional `fin_three_stable_from_five_of_left_ideal`. No paper step about the case `dim R = 5`, `K = 0` is in Lean. That case is the whole content of `L(3) ≤ 4`.
- The caveat ("written by one reader and not independently read") is in lines 71 and 62-71, not in the Verdict. The classification step in 67-71 is also asserted without argument: "`π` injective with first step exactly `R` forces `R` to be the commutant of one rank-one matrix and `π` a conjugation".
- The sketch for the 6-dimensional premise at 54-61 treats only the case where the action on the quotient is a proper subalgebra of `M_2`. The other case needs a separate argument: the image in `ℂ × M_2` is all 5 dimensions, so the kernel is 1-dimensional, yet it is an `M_2`-submodule of a simple 2-dimensional module. That case is not named; it is only alluded to as "kernels and images by dimension".
- Fix: replace 109 with "`L(2) = 2`. In Lean `4 ≤ L(3) ≤ 6`, `6 ≤ L(4) ≤ 12`, `2N-2 ≤ L(N) ≤ N²-N`. Argued on paper by one reader, not checked and not in Lean: `L(3) = 4` (the case `dim R = 5`, `K = 0` rests on an unwritten classification; the census at `N = 3` agrees). Conjectured, with numerical evidence only: `L(N) = 2N-2`."
- To push the Lean toward the end: `theorem fin_three_stable_from_four (Φ : KrausChannel ι (Fin 3) (Fin 3)) : ∀ k, 4 ≤ k → iterZeroGap Φ k = iterZeroGap Φ 4`.

### 2. (medium) "A census of all dimension sequences" is a census of sampled channels
- File and line: 94-98 (`s5_census.py`).
- Sentence: "A census of all dimension sequences ...: `N = 3`, 751,896 channels, 23 sequences, the only one with `L = 4` is `9, 5, 3, 2, 1`; the only sequence starting `9, 5, 4` is `9, 5, 4, 4` ... as the paper argument says."
- What the output shows (`s5_N3.out`, `s5_N4.out`): the distinct sequences among the sampled sparse small-integer channels (1,500,000 samples at `N = 3`, 751,896 kept; 800,000 samples at `N = 4`, 431,563 kept). It is not a census of all channels or of all possible sequences. "The only one" means "the only one found". Reading the sample as agreeing with "each case" of the paper argument (see the summary) is evidence from a sample, not a check of the classification.
- Fix: "A tally of the dimension sequences found among 751,896 sampled channels (sparse small-integer Kraus families): 23 sequences; the only one found with `L = 4` is ... The sample agrees with the paper argument; it does not check it." The same change applies to the `N = 4` sentence.

### 3. (medium-low) "the kind where `K ≠ 0`" is a one-way implication stated as an identification
- File and line: 101-102 (`s7_mutate_kernel.py`).
- Sentence: "Seeded from chains that end above dimension 1, the kind where `K ≠ 0`".
- What is true: `K ≠ 0` implies the chain ends at dimension at least `dim K + 1`, because `K` and `1` lie in every step (`mem_iterZeroGap_of_adjoint_eq_zero`, `step_add_finrank_lt`). The converse is false: `(9, 9)`, `(9, 5, 5)` and the like are chains that end above 1 with `K = 0`. The seed list in `s7_N3.out` has `(9,5,5)`, `(9,4,4)` and `(9,6,6)`, which can have `K = 0`.
- So the search is described as a search over `K ≠ 0` chains, and it is a search over non-scalar-limit chains.
- Fix: "Seeded from chains whose last step is larger than the scalars (every channel with `K ≠ 0` is of this kind, since `K ⊕ ℂ·1` lies in every step)."

### 4. (medium-low) "constant from step `dim − N`" and "injective" are readings, not Lean statements
- File and line: 46-47, 735, 828.
- Sentences: "So either the dual map is injective on the first step (`leftKill Φ = ⊥`) or the chain is constant from step `dim (iterZeroGap Φ 1) - N`." The docstring at 735 says "So the chain is constant from step `dim (iterZeroGap Φ 1) - N`". The one at 828 says "(the chain is constant from step ...)".
- What the Lean states: `step_add_card_lt_of_left_ideal` and `step_add_card_lt_of_leftKill_ne_bot` prove only "needed step `k+1` implies `k + N + 1 ≤ dim`". There is no theorem that the chain is constant from `dim − N`. "Dual map injective on the first step" is never stated either; only `leftKill = ⊥` and the iff `mem_leftKill_iff` are.
- The corollary is a short application of `iterZeroGap_eq_of_succ_eq`, in the same shape as `iterZeroGap_stable_from_finrank_sub_leftKill`.
- Fix, either way: (a) reword to "a needed step `k+1` has `k + N + 1 ≤ dim`" and "`leftKill Φ = ⊥` is the kernel of the dual map on the first step being 0"; or (b) add
  - `theorem iterZeroGap_stable_from_card_of_leftKill_ne_bot (Φ) (hK : leftKill Φ ≠ ⊥) : ∀ m, finrank ℂ (iterZeroGap Φ 1) - Fintype.card n ≤ m → iterZeroGap Φ m = iterZeroGap Φ (finrank ℂ (iterZeroGap Φ 1) - Fintype.card n)`;
  - `theorem leftKill_eq_bot_iff (Φ) : leftKill Φ = ⊥ ↔ ∀ X ∈ iterZeroGap Φ 1, Φ.adjoint X = 0 → X = 0`.

### 5. (low, in reach) Two stronger statements the file's own lemmas give and the file does not state
- (a) A uniform improvement over `N² − N` on the `K ≠ 0` side. Since `dim R ≤ N²−N+1` for proper `R` (`finrank_le_of_ne_top_matrix`), `leftKill Φ ≠ ⊥` forces `k + N + 1 ≤ N²−N+1`, i.e. the chain is constant from step `(N−1)²` (and from step 0 if `zeroGap = ⊤`).
  - Statement: `theorem stable_from_sq_sub_two_mul_of_leftKill_ne_bot (Φ : KrausChannel ι n n) (hK : leftKill Φ ≠ ⊥) : ∀ m, (Fintype.card n - 1)^2 ≤ m → iterZeroGap Φ m = iterZeroGap Φ ((Fintype.card n - 1)^2)`.
  - At `N = 3` it gives 4. At `N = 2` it gives 1, which fits `L(2) = 2` only because the witness has `leftKill = ⊥`.
- (b) `N = 3`, no hypothesis `hR`, only `leftKill Φ ≠ ⊥`: constant from step 3. The needed step has `k + 4 ≤ dim R`, and `dim R ≠ 7` for a needed step 2, so `k ≤ 2`.
  - Statement: `theorem fin_three_stable_from_three_of_leftKill_ne_bot (Φ : KrausChannel ι (Fin 3) (Fin 3)) (hK : leftKill Φ ≠ ⊥) : ∀ k, 3 ≤ k → iterZeroGap Φ k = iterZeroGap Φ 3`.
  - This isolates exactly what is left for `N = 3`: the case `leftKill Φ = ⊥` (`K = 0`), where the dual map is injective on the first step. The head's "Not reached" item 1 then reduces to a statement about `K = 0` and not about 6-dimensional subalgebras. Note that `hR` as stated, for all 6-dimensional subalgebras, is stronger than what is used: only `R = zeroGap Φ` is ever needed.

### 6. (low) `L(N)` is never defined in Lean, though the head and Verdict write `2N−2 ≤ L(N) ≤ N²−N` as a Lean result
- File and line: 8-11, 108.
- The Lean states the two halves separately (`step_bound_between`, with the lower half as "not constant from step `2m+1`"). That is correct, and the docstring of `step_bound_between` says so. A one-line definition would match the head.
- Fix: add `noncomputable def stabilizationStep (N : ℕ) : ℕ := sInf {L | ∀ (ι : Type) [Fintype ι] (Φ : KrausChannel ι (Fin N) (Fin N)), ∀ k, L ≤ k → iterZeroGap Φ k = iterZeroGap Φ L}` and `theorem two_mul_sub_two_le_stabilizationStep (m) : 2*(m+2) − 2 ≤ stabilizationStep (m+2) ∧ stabilizationStep (m+2) ≤ (m+2)^2 − (m+2)`. The ι-universe must be fixed at `Type` or `Type u`. Otherwise keep the head as informal and say "`L(N)` is read as `…`; it is not a Lean definition".

### 7. (low) The lower-bound half does not show the staircase chain is eventually constant at `2N−2`
- This is already admitted in the implementer's summary but not in the head. The Lean proves strictness through step `2N−2`, and nothing about the dimension sequence "N², …, 1". Line 85 of the head presents that sequence as numerics only ("in exact rational arithmetic"), which is honest.
- It does not affect the claim `2N−2 ≤ L(N)`. It does affect any sentence that reads "`L = 2N−2`" for the staircase. The head at 85-87 says "with `L = 2N−2`", which is `L` as computed numerically. Say "numerically `L = 2N−2` for the staircase; the Lean proves `L ≥ 2N−2` for it".

### 8. (low) Evidence terms undefined in the head
- "right-normalized" (line 88) is not explained in the head; the script normalizes the Kraus family so that `∑ Kᴴ K = 1` in floating point (`normalize`). Say so. The tolerances (`1e-8` for the null space, `1e-9` for the rank and TP checks) are given only partly (83). The `L` histogram in `s1b_N3.out` counts `L = 0` as a channel with `zeroGap = ⊤`, so the "N=3, 572,234 channels" are those with `L` defined by the same rule, not all 1,000,000 samples. The head's totals match the histograms (I summed all of 572,234; 375,847; 268,522; 325,830; 344,435; and the three s6 and three s7 totals).

## Checks that came out right (one line each)
- All 54 declarations in the file appear, and only those, in `AxiomsChainLength.lean`; `AxiomsChainLength.log` shows exactly `[propext, Classical.choice, Quot.sound]` for each (the five wrapped lines are the same triple); no `sorryAx`. The head makes no axiom claim and none is needed.
- `pinchRot_gap_eq_zero_iff`, `pinchRot_adjoint_of_comm`, `mem_iterZeroGap_pinchRot_iff`: premises `Pᴴ = P`, `P*P = P`, `V*Vᴴ = 1` are exactly those of the head's item 1; the iff direction for zero gap is proved both ways.
- `coordPinch_iterZeroGap_succ_ne`: the head's hypotheses (`a_j i₀ = 0` or supported at `i₀` for `j < k`; `a_k i₀ ≠ 0`, `a_k i₁ ≠ 0`) are exactly the Lean's; the step-`k` membership and the exclusion from step `k+1` are as stated.
- `stair m` rows (`e_1 … e_m`, `3/5 e_0 + 4/5 e_{m+1}`, `4/5 e_0 − 3/5 e_{m+1}`), orthonormality for every `m` including `m = 0`, and the orbit statements `isBasisVec_stairOrbit` (images `e_{m-1} … e_0`) and `isStair_stairOrbit` (positions `m+1 … 2m+1`) match the docstrings; the case split in `stairChannel_iterZeroGap_ne` (left for `j < m`, right at `j = m`, left for `m < j ≤ 2m`) covers all `j < 2m+1`.
- `stairChannel_iterZeroGap_ne`: `iterZeroGap Φ (2m+2) ≠ iterZeroGap Φ (2m+1)` for every `m`, `N = m+2`; at `m = 1` it is `V = [[0,1,0],[3/5,0,4/5],[4/5,0,−3/5]]` as the docstring of `fin_three_step_between_four_six` says. `stairChannel_strict` for `j ≤ 2m+1` (that is, `2N−2` strict steps) is correct.
- `step_bound_between`, `fin_three_step_between_four_six` (`4 ≤ L(3) ≤ 6`), `fin_four_step_between_six_twelve` (`6 ≤ L(4) ≤ 12`): lower and upper halves are the exact statements named in the head; the upper half is row OE's `iterZeroGap_stable_from_sq_sub_card`.
- `mem_leftKill_iff`, `mul_mem_leftKill`: `leftKill` is a left ideal and is exactly the zero-gap matrices that the dual map sends to 0 (an iff, so "exactly" is right). `step_add_finrank_lt`, `step_add_finrank_leftKill_lt`, `iterZeroGap_stable_from_finrank_sub_leftKill`: no premise on the channel; the empty-index degenerate case (`1 ∈ K`) is handled.
- `step_add_card_lt_of_left_ideal` has the premise `Q ≠ 0` and `∀ X, X*Q ∈ zeroGap Φ`; `step_add_card_lt_needs_ne_zero` really refutes dropping `Q ≠ 0` (at `stairChannel 1` with `Q = 0`, `k = 3`), and the docstring's chain of reasoning (`7 ≤ dim`, first step 7-dimensional, step 2 = step 1, contradiction) is the proof's.
- `fin_three_stable_from_five_of_left_ideal`: it is a reduction with the premise written in its statement and docstring; the proof's logic (7 excluded, 6 by the left-ideal bound `5+3+1 ≤ 6` false, ≤ 5 by counting) holds. The premise is plausible: the flag stabilizer, and each 6-dimensional subalgebra of the plane or line stabilizer, contains all matrices supported on one column; I found no counterexample. It is not vacuous in the sense of an impossible hypothesis.
- "Not reached" items 1-3 and 5 are honest about what is missing (the case `K = 0` at `N = 3`; the semisimple height `h(A)` argument, whose endpoints `0` at `M_N` and `2N−2` at the scalars I checked by hand; the non-semisimple control). Item 4 is also honest.
- Scout numbers: every count in the head's Evidence section matches the `.out` files (`t0.out` N = 2..8; `exact.out` N = 2..6; histogram sums; mutation and `K`-kind totals; "no `L > 2N−2` found" at `N = 3, 4, 5`, max `L` 4, 6, 8). Cited names `Bound.rotDephase`, `FRONT.md` "Where the line ends", `SubalgebraBound` item 6 exist.

## What L(3) is known to lie between
In Lean: `4 ≤ L(3) ≤ 6`. With the premise `hR` (not proved): `≤ 5`. On paper, by one reader: `L(3) = 4`. The sampled census agrees with it. Conjectured, with numerical evidence only (`N = 3, 4, 5`): `L(N) = 2N−2`. A proof would need a bound for the injective-dual-map case (`leftKill = ⊥`) on a first step that is not semisimple, and a formal version of the semisimple height argument.
