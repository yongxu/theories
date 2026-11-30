# OE2 independent read of ChainLength and FlagSix

The current Lean statements support the exact staircase stopping time for every `N ≥ 2`, both uniform bounds, all three small-dimension claims, and the reduction at `N = 3`. The terminal staircase step has dimension one. The identity channel is a valid counterexample to the converse of the kernel result. All 121 named source declarations have matching axiom receipts.

The strongest additional result I found is a **paper argument for `L(3) = 4`**. A five-dimensional first step with injective dual action forces an invertible matrix in the span of the Kraus operators. Its second step then has dimension five or at most three. This rules out the required dimension four. The argument below supplies the missing implication in the earlier sketch and gives a precise target for formalization. The Lean bound in this revision is **`4 ≤ L(3) ≤ 5`**.

I read the current sources, the imported definitions and bounds, both earlier reports, their source snapshots, the scout code and saved outputs, and the existing run and axiom logs. This was a source and receipt review. I ran neither Lean nor the scouts. Line numbers refer to this 1,954-line revision of `ChainLength.lean`.

## Findings

### 1. Medium — the dual map acts on the surviving matrix in the projection argument

**ChainLength.lean, lines 650–652.** “Each application of the dual map pulls the preceding coordinate projection back one place.” Line 632 proves `Vᴴ P_j V = P_{j+1}` for `j < m`. Lines 665–678 apply the dual map to a surviving **matrix** `A`, obtaining `V A Vᴴ`, and transport its commutation relation with `P_j` back to `A`. Applying the dual map to `P_j` itself gives `V P_j Vᴴ`, since coordinate projections commute with `P_0`. For `m = 1,j = 0` this is the outer product of `(0,3/5,4/5)` with itself, which has off-diagonal entries. **Suggested wording** “On a surviving matrix the dual map acts by `A ↦ V A Vᴴ`. Pulling its commutation relation with `P_j` back replaces `P_j` by `Vᴴ P_j V = P_{j+1}` for `j < m`.”

### 2. Medium — the final sample summary exceeds the recorded scope of search 7

**ChainLength.lean, line 115.** “None of these samples yielded `ℓ > 2N − 2`.” Lines 108–110 give the correct restricted result. In `scout/s7_mutate_kernel.py`, line 47 increments the total for every scored mutant. Lines 48–54 update the sequence counts and maximum only for mutants whose last computed dimension exceeds one. The three output headers explicitly restrict the maximum to that subset. The omitted scalar-terminal class includes precisely the terminal dimension of a possible fifth-step witness at `N = 3`. The logs support the reported maxima for the stated subset and supply no maximum over the discarded class. **Suggested wording** “No reported maximum exceeded `2N − 2`. Search 7 reports its maximum only among chains ending above dimension one.”

### 3. Low — specify the picture for the order of pinching and conjugation

**ChainLength.lean, lines 31–33, 126, 138–140, 307–308 and 578–580.** “The staircase channel … pinches coordinate zero and conjugates by `stair m`” and “Pinch … then conjugate by `V`.” For the displayed Kraus pair `PVᴴ,(I-P)Vᴴ`, write `E_P(X) = PXP+(I-P)X(I-P)`. Line 157 gives the dual action `V E_P(X)Vᴴ`. The state action from `QuantumOperatorBase.lean:1173` is `E_P(Vᴴ X V)`. The formulas and the proof use the correct order. **Suggested wording** qualify each order description with “in the dual picture”, for example “The dual of the staircase channel pinches coordinate zero, then conjugates by `stair m`.”

### 4. Low — the cited three-coordinate companion theorem has upper bound six

**ChainLength.lean, lines 19–22.** “The channel bounds and witnesses are also stated separately in … `fin_three_step_between_four_six` ….” Read against the bound just given, this points the reader to the wrong upper endpoint. Lines 780–785 pair a fourth-step witness with stabilization from **six**. The channel-level stabilization from **five** is at lines 1885–1887. **Suggested wording** “`step_bound_between` and `fin_four_step_between_six_twelve` give channel bounds and witnesses. At three coordinates, `fin_three_step_between_four_six` provides the fourth-step witness, and `fin_three_stable_from_five` provides the sharper upper bound.”

### 5. Low — an outer product can have rank zero

**ChainLength.lean, line 297.** “The rank-one matrix of the `j`-th image of `w`.” Lines 298–300 assert an outer-product identity for arbitrary `V,w,j`. Taking `w = 0` gives rank zero, and a singular `V` can also kill a nonzero vector. **Suggested wording** “Conjugating `w wᴴ` by `V ^ j` gives the outer product of the `j`-th image of `w` with itself.”

### 6. Low — the orbit-helper prose assumes an in-range coordinate

**ChainLength.lean, lines 494–501 and 547–550.** “`w` is the basis vector `e_q`”, “is `3/5` at position `q`”, and “One more application moves the stair one position down”. Both predicates accept arbitrary natural `q`. For `q ≥ m+2`, `IsBasisVec q` describes the zero vector. In `IsStair q c` the clause at `q` is then vacuous, the lower-coordinate clause forces the zero vector, and `c = 0`. The motion theorem assumes `q < m`. Its orbit callers have the needed ranges. **Suggested wording** document the two predicates as “`w p` is 1 when `p.val = q` and 0 otherwise” and “`w` vanishes for `p.val < q`, equals `3/5` wherever `p.val = q`, and has last entry `c`”. Begin the motion docstring with “For `q < m`, applying the staircase to `IsStair (q+1) c w` …”.

### 7. Low — the transpose argument uses a bilinear annihilator

**ChainLength.lean, lines 1796–1800 and 1814–1816.** “`R` keeps the plane” and “the plane orthogonal to that line is kept.” The first signature proves invariance of `ker (dotL x)` under a simultaneous scalar-action condition that also holds for `x = 0`. That kernel is then all of `ℂ³`. Line 1781 proves dimension two with the additional premise `x ≠ 0`, which the application at line 1839 supplies. Also, `dotL x` at line 1775 uses `xᵀu`, a complex **bilinear** pairing. Hermitian orthogonality to `x` uses `xᴴu` and can give a different plane. **Suggested wording** “If each transpose lies in `R'` and every element of `R'` sends `x` to a scalar multiple of `x`, then `R` preserves `ker (dotL x)`. For nonzero `x` this is a plane.” At line 1816 use “the annihilator of that line under the bilinear dot product is kept.”

## Stronger forms in reach

### A paper proof excluding the fifth step at three coordinates

Here is an independent argument for the case in lines 1936–1938. It uses the channel equations and finite-dimensional complex linear algebra. No declaration or axiom receipt in this revision establishes the additional dimension bound below.

Let `R = Z_1`, `D = Φ.adjoint`, and let `S` be the complex linear span of the Kraus operators, viewed as maps from a three-dimensional input space to a three-dimensional output space. Assume `leftKill Φ = ⊥` and `dim R = 5`.

1. **Realize `R` as a space of pairs.** The pairs `(A,B)` satisfying `A M = M B` for all `M ∈ S` are exactly `(A,D(A))` with `A ∈ R`. For the forward direction, multiply each Kraus equation on the left by its adjoint Kraus operator and sum. Trace preservation gives `D(A) = B`. The zero-gap intertwining equivalence then gives `A ∈ R`. The reverse is the same equivalence extended linearly over `S`. Thus the pair space has dimension five. The Kraus operators have common kernel zero by trace preservation. Their images together span the output because otherwise a nonzero matrix killing their joint image would belong to `leftKill Φ`. The intertwining equivalence is `SchwarzGap.lean:186`.

2. **The span `S` contains an invertible matrix.** Suppose all its matrices are singular. Its maximum rank must be two. Indeed, a space of matrices of rank at most one has a common image line or a common row line. To see this, two rank-one matrices with independent image vectors and independent rows have a rank-two sum. If two image lines differ, their rows must therefore agree up to scale, and the row of any third nonzero matrix must agree with at least one of those two. Both common-line alternatives contradict the preceding paragraph.

   Choose `E ∈ S` of rank two and independent bases of input and output making `E = diag(1,1,0)`. These basis changes are used only on the intertwining equations. In this `2+1` block decomposition every `M ∈ S` has the form `[[G,c],[r,0]]`. Its bottom-right entry is zero because it is the coefficient of `t` in the identically zero polynomial `det(E+tM)`. Some `c` is nonzero because the last input vector cannot belong to the common kernel. Some `r` is nonzero, since the images span the output. Choose one `M` with both nonzero, as two proper linear subspaces cannot cover `S`.

   Intertwining `E` forces `A = [[H,u],[0,α]]` and `B = [[H,0],[v,β]]`. Intertwining this `M` also forces `Hc = βc`, `rH = αr`, and `HG+ur = GH+cv`. There are at most three dimensions of possible `H`, since it preserves the line through `c` in a two-dimensional space. For `H = 0`, the scalars `α,β` vanish and `ur = cv`, so `(u,v) = (s c,s r)` for one scalar `s`. Projection of the pair space onto `H` now bounds its dimension by `3+1 = 4`. This contradicts dimension five.

3. **Identify the two commutants.** Choose invertible `T ∈ S`. The pair equations give `D(A) = T⁻¹AT` on `R` and identify `R` with the common commutant of the matrices `MT⁻¹` for `M ∈ S`. Some such matrix `C` is nonscalar, since a scalar family would give `dim R = 9`. The centralizer of `C` contains `R`. A cyclic `3×3` matrix has centralizer of dimension three, since a commuting operator is determined by the image of a cyclic vector. The noncyclic nonscalar Jordan forms in dimension three are a diagonalizable repeated eigenvalue with a distinct third eigenvalue, or one eigenvalue with blocks of sizes two and one. In both cases subtracting a suitable scalar from `C` gives a rank-one matrix `F`. Its commutant has dimension five. Indeed, writing `F = u f`, commutation says `A u = a u` and `f A = a f` for the same scalar `a`. The maps with `a = 0` factor from a two-dimensional quotient to the two-dimensional `ker f`, and the identity realizes `a = 1`. Equal dimensions give `R = Comm(F)`.

   By `mem_iterZeroGap_succ` (`SchwarzGap.lean:989`), `Z_2` is therefore the joint commutant of `F` and `TFT⁻¹`.

4. **The joint commutant cannot have dimension four.** Write the two rank-one matrices as `u_i f_i`, and let `p = dim span(u_1,u_2)`, `q = dim span(f_1,f_2)`. Each commuting `A` determines scalars `a_i` by `A u_i = a_i u_i`, `f_i A = a_i f_i`. The kernel of `A ↦ (a_1,a_2)` has dimension `(3-p)(3-q)`, by factoring through the quotient by the two image vectors into the common kernel of the rows. If `p = q = 2` the total dimension is at most `1+2 = 3`. If exactly one of `p,q` is one, the common line forces `a_1 = a_2`, giving at most `2+1 = 3`. If both are one, the two matrices are proportional and the dimension is five. This last case includes distinct scalar multiples, a qualification needed by the older paper sketch.

Thus `dim Z₂ = 5 ∨ dim Z₂ ≤ 3`. A fifth strict step would force `dim Z₂ = 4` by lines 1899–1903. This gives a paper derivation of `L(3) = 4` via the existing lower bound and iff. An exact formalization target is `leftKill Φ = ⊥ → finrank ℂ (iterZeroGap Φ 1) = 5 → finrank ℂ (iterZeroGap Φ 2) ≠ 4`. That target already suffices for the numerical equality. This argument does not require a classification of all five-dimensional subalgebras.

### Short consequences of the current proofs

- **Staircase dimensions.** For `0 ≤ r ≤ m+1`, lines 702–733 give `dim Z_{m+1+r} = m+2-r` by counting the remaining strict drops to terminal dimension one. In particular `Z_{m+1}` equals the entire diagonal space. For `0 ≤ k ≤ m+1`, lines 225–227 and 631–633 identify `Z_k` with the commutant of the first `k` distinct coordinate projections. In those coordinates it consists of `k` scalar blocks and one arbitrary `(N-k)×(N-k)` block. This gives `dim Z_k = k+(N-k)^2`, including `k = 0`. Together the formulas give the full dimension sequence, followed by constant dimension one. The block count is a paper extension of lines 80–82.
- **Kernel dimension.** The strict inclusion proved internally at lines 1023–1037 gives `dim K+1 ≤ dim Z_k` for every `k` under `K ≠ ⊥`. Using the injection from a nonzero row at lines 885–913 inside the left ideal gives `dim K ≥ N`, hence `dim Z_k ≥ N+1` in this case.
- **Fourth strict step.** At `N = 3`, lines 1211–1213 and 1890–1895 immediately sharpen its conclusion to `K = ⊥ ∧ 4 ≤ dim Z₁ ∧ dim Z₁ ≤ 5`. The endpoint six in the earlier lemma is an impossible branch.
- **Profile iff.** Line 1899 states necessity. The displayed ranks at steps four and five are different, so the profile also implies `Z_5 ≠ Z_4` simply by applying `finrank` to a proposed equality. The public iff at line 1936 is a different statement about the uniform number.

### Nonvacuity checks

- The restricted family `K = ⊥, dim Z₁ = 5` is inhabited. Pinching by a rank-one coordinate projection with `V = I` has `Z_1 = ℂ⊕M_2(ℂ)`, and the dual is the identity on that subalgebra. Even `stairChannel 1` has this first-step dimension and injective dual action there. Its step four is strict by line 587.
- Six-dimensional first steps and nonzero kernels also occur. For a direct example take `K_0 = diag(1,1,0)`, `K_1 = E_{23}`, with one-based indices. Their adjoint products sum to the identity. The two equations at `SchwarzGap.lean:186` impose precisely `A_{31} = A_{32} = A_{12} = 0`, giving dimension six. The left annihilator consists of all matrices supported in column three. This supplies an exact witness independent of the numerical sample.
- The identity example at lines 1042–1044 has dimension nine at **every** step and `K = ⊥`. It witnesses failure of the converse of the dimension criterion alone. Its stopping step is zero, so it does not pass the additional search-7 length filter at `N = 3`. The module head correctly calls it a witness for the dimension test.
- For `N = 0` the matrix space is zero. For `N = 1` trace preservation gives at least one nonzero scalar Kraus operator. Thus `K ≠ ⊥` is impossible in those two specializations. The general kernel theorem is inhabited in larger dimension, as the six-dimensional first-step example shows. For positive `N` an empty Kraus index cannot satisfy trace preservation. Reindexing preserves the chain for finite index types in every universe.

## Earlier findings

| Earlier finding | Disposition in this revision |
|---|---|
| READ-1 #1 and READ-2 #2–3, paper verdict and missing six-dimensional case | Answered. Lines 56–79 label the paper argument, and lines 1547–1673 actually rule out full action on the plane. Lines 1885–1887 discharge the old universal subalgebra hypothesis. |
| READ-1 #2 and READ-2 #4, census scope | Answered for both censuses at lines 101–106. Finding 2 above concerns the separate mutation summary at line 115. |
| READ-1 #3 and READ-2 #5, seed filter and converse | Answered at lines 109–113, with two explicit theorems at lines 1021 and 1042. |
| READ-1 #4 and READ-2 #6, inequalities, stopping, injectivity | Answered. Lines 834, 873–874, 946–947 and 961–963 point to the appropriate conclusions. Lines 861–868 now give the stopping corollary even for a general killed subspace. |
| READ-1 #5, sharper kernel bounds | Answered at lines 1064, 1098 and 1201, including the extra unit improvement when `N ≥ 3`. |
| READ-1 #6 and READ-2 #8, the number, index universes and small cases | Answered at lines 1276–1344 and 1925–1931. The literal iff at line 1319 refers to `Type`; the transport theorem at line 1300 accepts `Type*`. |
| READ-1 #7 and READ-2 #9, exact staircase time | Answered by the new constancy theorem at line 738 together with the strict last drop at line 587. |
| READ-1 #8 and READ-2 #9, numerical terminology | Answered at lines 86–100. The stopping index is zero-based. The SVD cutoff, right-normalization, rank cutoff, and absolute argument to `allclose` match `scout/chain.py:6–17,39–41`. |
| READ-2 #1, missing axiom receipts | Answered for all 23 then-missing names and all 44 further declarations relative to the 77-declaration snapshot. |
| READ-2 #7, exclusion versus equality | Answered. The intermediate lemma at line 1235 states an implication. Lines 1936–1950 prove both directions of the global equivalence, using the lower bound in the reverse direction. |

## Checks that came out right

- **Step convention.** `SchwarzGap.lean:946,982,989,1014` gives `Z_0 = ⊤`, descent, the one-step membership recursion and permanence after adjacent equality. `IteratedChannel.lean:548` puts the identity in every step.
- **Uniform number.** `ChainLength.lean:1278–1296,1319` quantifies over every `ι : Type` with `[Fintype ι]` and every channel on `Fin N`; `N²-N` belongs to the set, its natural infimum belongs to it, and it is the least member.
- **Universe coverage.** `ChainLength.lean:1255–1274,1300–1306` reindexes an arbitrary finite `ι : Type*` along `Fintype.equivFin ι`, preserves the dual map and both subspaces in the desired equality.
- **Orbit mechanism.** `ChainLength.lean:141–177,218–227,318–333` gives the two Kraus matrices, both directions of the commutant and membership tests, and the stated outer-product witness with distinct coordinates.
- **Every staircase size.** `ChainLength.lean:345,416,523,563,581,587,622` uses unrestricted `m : ℕ` and `N = m+2`. Given `N ≥ 2`, take `m = N-2`. At `m = 0` the final strict transition is from step one to step two.
- **First stabilization.** `ChainLength.lean:587–588,738–740` states `Z_{2m+2} ≠ Z_{2m+1}` and `Z_k = Z_{2m+2}` for **every** `k ≥ 2m+2`. These indices are `2N-2` and `2N-3`. Lines 682, 702 and 748 justify the diagonal bound, terminal dimension one and permanence.
- **Uniform interval.** `ChainLength.lean:1311,1327–1332` converts the staircase witness into the numerical lower bound on `stabilizationStep` and uses `SubalgebraBound.lean:846` for the upper bound.
- **Small sizes.** `ChainLength.lean:1335,1926,1341` states `L(2) = 2`, `4 ≤ L(3) ∧ L(3) ≤ 5`, and `6 ≤ L(4) ∧ L(4) ≤ 12`, respectively, with no assumptions.
- **Left ideal and its wall.** `ChainLength.lean:835,875,918–969,974–1008,1173–1197` has the stated subspace and ideal premises, both kernel characterizations, and an explicit refutation of dropping `Q ≠ 0` using `Q = 0`, `k = 3`, and `stairChannel 1`.
- **Kernel and its converse.** `ChainLength.lean:1021–1044` quantifies over every step, including zero; the identity example refutes even the converse with “at every step”.
- **Six-dimensional case.** `ChainLength.lean:1547,1677,1817,1849,1872,1885,1890` proves existence of an invariant plane, the ideal, a nonzero kernel for such a first step, stabilization from three in that case and from five for every channel. `FlagSix.lean:1–3` imports the finished result and adds no declarations.
- **Counterexample profile.** `ChainLength.lean:1899–1923` gives `K = ⊥` and dimensions `5,4,3,2,1` at steps one through five under `Z_5 ≠ Z_4`. The leading nine follows from `Z_0 = ⊤` in `M_3(ℂ)`. The theorem makes no existence claim.
- **Exact reduction.** `ChainLength.lean:1936–1950` gives `L(3) = 4` iff steps five and four agree for every small-index channel with zero first-step kernel and first dimension five. Injectivity is the iff at line 1007. The profile lemma itself accepts any finite index universe.
- **Census receipts.** Summing the individual sequence counts in `scout/s5_N3.out` and `scout/s5_N4.out` gives 751,896 and 431,563 across 23 and 136 sequences. The unique longest sequences occur 3,890 and 65 times. Both `9,5,4,4` and `9,6,5,4,4` have the stated sample status.
- **Other numerical receipts.** `t0.out` and `exact.out` cover the stated sizes. The sparse and structured histogram sums and the mutation totals/maxima agree with lines 93–110 using their stated denominators. The exact script uses rational elimination; the floating-point runs use the SVD cutoff.
- **Axioms and build receipts.** The 100 theorems and 21 definitions, the 121 fully qualified names in `AxiomsChainLength.lean:5–125`, and the 121 parsed log entries match in order, each exactly once. Every entry lists exactly `propext, Classical.choice, Quot.sound`, including wrapped entries. No unparsed log text or source proof placeholders remained. Both module logs are empty, and `runs.log:21–23` records the latest successful exits for all three files.

**Findings by severity** · 0 high, 2 medium, 5 low.
