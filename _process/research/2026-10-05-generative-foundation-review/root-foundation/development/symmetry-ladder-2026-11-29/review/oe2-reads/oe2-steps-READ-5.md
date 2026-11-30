# OE2 final diff review

All nine READ-4 findings were answered correctly. I found two remaining docstring issues. Neither affects the proof of `L(3) = 4`.

I diffed `ChainLength.lean` against the READ-4 snapshot, named `ChainLength-before-before-fix4.lean.bak` on disk. The diff adds ten declarations and changes fifteen existing ones. Eleven of the fifteen change only their docstrings and four also change their proofs. All existing signatures are preserved. I checked all 25 affected declarations without running Lean or the scouts.

## Findings

1. **Low — the two rank-two results need their three-coordinate scope in the docstring.** `ChainLength.lean:2821–2828,2919–2926` begins both descriptions with “If the left annihilator is zero, the first step has dimension five, and the Kraus span contains a rank-two matrix”. Both signatures take a channel on `Fin 3`. That restriction matters even with all three listed premises. For coordinate dephasing on five coordinates, the five diagonal matrix units have zero left annihilator, a five-dimensional diagonal first step, and a rank-two sum in their span. A rank-one matrix on five coordinates has a 17-dimensional commutant: one scalar dimension plus the 16 dimensions of maps from the quotient by its image line into its kernel. **Fix both openings** to “For a Kraus channel on three coordinates, if the left annihilator is zero, …”. The strengthened theorem correctly exports `F * F = F` and the companion correctly omits that conjunct.
2. **Low — the dimension theorem describes the coordinates without stating its numerical conclusion.** `ChainLength.lean:2592–2594` says the first step has “two free diagonal entries in the first two columns and a free third column”. That description is correct and follows from `twoRowChannel_mem_one_iff` at 2562. The declaration at 2594 exports exactly `finrank ℂ (iterZeroGap twoRowChannel 1) = 5`. **Replace the docstring** with “The first step of `twoRowChannel` has complex dimension five. By `twoRowChannel_mem_one_iff`, its free entries are the first two diagonal entries and the entire third column.”

## READ-4 fixes and coverage

| READ-4 | Current lines in `ChainLength.lean` | Result |
|---|---|---|
| 1. Zero annihilator | 2421–2425, 2552–2564, 2592–2594, 2619–2629, 2821–2828, 2919–2926 | Both helpers now state the kernel premise. The new channel uses exactly `E₁₁,E₂₂,E₁₃` in one-based indices. Its wall exhibits nonzero annihilator, first dimension five, a rank-two span member, one proper subspace containing every image, and singularity of every span member. |
| 2. Possible zero image | 2701–2706, 2716–2723 | Scalar action holds even when `Mx = 0`. The invariant-line interpretation and the overlap bound now specify `Mx ≠ 0` where needed. |
| 3. Implementing conjugator | 2333–2338, 2360–2365 | The test requires a unit intertwining every first-step matrix. The new staircase witness commutes with `coordProj 0` and fails step two. Commutation is precisely step-one membership here by `stairChannel_mem_iff_comm` with `k = 1`. |
| 4. Dimension and containment | 2144–2162, 2661–2665 | The general increment requires `U ≠ ⊥` and permits arbitrary `W`. The dimension-five specialization states line and plane. Equality of the five-dimensional subalgebra with the rank-one commutant requires containment. |
| 5. Completion | 2783–2787, 2813–2818 | Both lemmas state `Ex = 0`, invertibility of `E + H`, and `im H ⊆ span {Mx}`. Both permit `H = 0`. Only the strengthened conclusion requires its witness `t ≠ 0`. |
| 6. Geometry and attribution | 78–85, 2164–2173, 2256–2272, 2977–2984 | The cases theorem pairs each dimension bound with its geometric condition. The new iff requires equality of **both** images and kernels. The old disjunction follows. The head and structural docstring now cite the intertwining and conjugation lemmas for the dual-action formula. |
| 7. Rank of the sum | 2930–2935 | The contradiction takes the image of the matrix sum `E + M`. The conclusion is a span element of rank at least two under zero left annihilator. |
| 8. Intermediate intervals | 927–935, 2459–2463, 2522–2524 | The old bounds point to their sharp successors. Both numerical intervals are labelled intermediate. |
| 9. Object stabilizing | 3065–3067 | The docstring identifies the zero-gap chain. The theorem gives `Z_k = Z₄` for every `k ≥ 4`. |

The current source has 145 theorems and 24 definitions. All 169 names match the print driver and saved axiom log in order. Each log entry lists exactly `propext`, `Classical.choice`, and `Quot.sound`.

**Findings by severity — 0 high, 0 medium, 2 low.**
