# Whole claims for the two landed tree records

## MP2 · tree-reach-keeps-a-floor-exactly-where-kept-outweighs-dropped

**Old statement**

On the binary tree whose links are kept with natural weight p or dropped with weight q, independently, with 0 < p + q, the share of configurations joining the root to depth n by kept links keeps a positive floor at every depth exactly when q < p; at p = q it lies between 3/(n+3) and 4/(n+4).

**New statement**

The joined share on the full binary tree has a positive floor at every depth exactly when q < p, provided D = p+q > 0. Each link is kept with natural weight p or dropped with natural weight q, and each configuration weighs the product of its link weights. At natural depth n, let Tₙ, Sₙ and Uₙ be the whole, joined and unjoined masses. Joined means a kept path from the root to a leaf. For D > 0, Tₙ > 0 at every n, and the floor means that there exist natural a,b with a > 0 such that aTₙ ≤ bSₙ for every n. The same condition is equivalent to D < p+p. If p ≤ q and D > 0, every natural a > 0 and b already give b·S(4b) < a·T(4b) at depth 4b.

For all p,q,n, the configuration list contains each tree whose leaves are all at depth n exactly once and contains only such trees. Sₙ+Uₙ = Tₙ. Write A = DTₙ, B = pSₙ and H = pUₙ+qTₙ. Then Tₙ₊₁ = A², Uₙ₊₁ = H², Sₙ₊₁ = (A+H)B and Sₙ₊₁+B² = 2AB. At depth n+1 the mass of both branches failing times Tₙ₊₁ equals the product of their failure masses. The joined share is nonincreasing in the sense Sₙ₊₁Tₙ ≤ SₙTₙ₊₁. If Mₙ is the sum of configuration weights times their numbers of kept root-to-leaf paths, then MₙD^n = (2p)^n Tₙ and SₙD^n ≤ (2p)^n Tₙ.

For any natural c with c+q=p, cDTₙ ≤ p²Sₙ and p²SₙD^n ≤ (cD·D^n+(2q)^n q²)Tₙ at every depth, with equality in the second at depth zero. For q < p this bounds the excess of the joined share above cD/p² by (q/p)²(2q/D)^n. The identity (X+d)y+d²=X² for natural y,d,X with y+d=X gives Dc+q²=p². If p ≤ q, (n+4)Sₙ ≤ 4Tₙ. If q ≤ p, 3Tₙ ≤ (n+3)Sₙ. Both bounds hold at p=q, including zero. The lower one is an equality at p=q=1, n=1.

For (p,q) equal to (1,1), (2,1) and (1,2), respectively, the pairs (Tₙ,Sₙ) all start at (1,1). At depth 1 they are (4,3), (9,8), (9,5), at depth 2 they are (64,39), (729,608), (729,245), and at depth 3 they are (16384,8463), (4782969,3840128), (4782969,1011605). The corresponding U₂ values are 25, 121, 484. The moment pair (M₁,M₂) is (12,1296) at (2,1) and (6,324) at (1,2).

**Premises and changes.** The old statement gave the positive-floor criterion and the equal-weight bounds. Edits 14–20 distinguish the premises of the other laws as follows.

- `mem_confs` and `full_of_mem` quantify over a tree and a natural depth. Fullness gives membership, membership gives fullness, and `distinct_confs` gives uniqueness. For any common natural p,q, `reached_add_cut`, `whole_succ`, `cut_succ`, `reached_succ_eq` and `reached_succ` give the mass partition and recurrences. `subtree_failures_independent` concerns the two branch failures on the depth-(n+1) list. `moment_closed`, `share_le_first_moment` and `share_nonrising` allow zero weights.
- `share_floor` and `floor_limit` take a natural c with c+q=p, including c=0. `sq_gap` takes arbitrary naturals with y+d=X. `share_le_four_over` takes p ≤ q, `threshold_floor` takes q ≤ p, and `at_threshold` combines them for equal weights. `Witness.three_sharp` gives equality in the lower bound at p=q=1 and n=1.
- `whole_pos`, `floor_iff` and `persists_iff_mean_above_one` take 0 < p+q. `share_falls` additionally takes p ≤ q and arbitrary natural a,b with a > 0. Its explicit failure depth is 4b. The numerical law now includes all three depth-2 cut weights from `Witness.values_even`, `values_above` and `values_below`.

**Scope and next step.** Edit 9 records MP2’s completed binding to core receipt `20261130T092030.410040Z` and the MP6 checks below. Edit 8 asks for a list of the 2^n root-to-leaf paths, each with n distinct positions below `TreeWeb.len n`, and a proof that counting the kept paths on the code of each full configuration gives `TreeThreshold.lines`. That would identify the exact tree moment with `WebSubcritical.kept_chains_moment`. Edit 10 merges the completion into the existing history note.

## MP4 · tree-reach-below-the-threshold-falls-at-the-mean-rate-up-to-constants

**Old statement**

On the binary tree with natural product weights p for kept links and q for dropped links, suppose p < q and c + p = q. With m = 2p/(p+q), the share joined to depth n is at least [(2q+p)c/(2q²)]·m^n and at most m^n at every depth.

**New statement**

The share joined to depth n lies between (K/(2q²))·m^n and m^n at every natural depth n when the full binary tree has common natural kept and dropped link weights p and q, p < q, and c is natural with c+p=q. Here D=p+q, m=2p/D and K=(2q+p)c. Each configuration weighs the product over its links. Tₙ is the whole mass and Sₙ is the mass of configurations with a kept path from root to leaf. Both K and 2q² are positive in this case.

For all natural p,q,n, the upper inequality is SₙD^n ≤ (2p)^n Tₙ. Under c+p=q alone, (2p)^n(KTₙ+pD Sₙ) ≤ 2q²D^n Sₙ, hence K(2p)^n Tₙ ≤ 2q² SₙD^n. At n=0 the stronger inequality is an equality because T₀=S₀=1 and K+pD=2q².

For arbitrary natural t, r, e, d, W, Y and f with 2r+e=t, f+rY=2tW and dW ≤ f, the one-step inequality gives 2·(d·e·(tW)² + r·t·f·(rY)) ≤ (d·e·W + r·t·Y)·(tf). On the configuration lists at each of n=0,1,2, weights (1,2) give 5·2^n Tₙ ≤ 8·Sₙ·3^n and Sₙ·3^n ≤ 2^n Tₙ. Weights (1,3) give 14·2^n Tₙ ≤ 18·Sₙ·4^n and Sₙ·4^n ≤ 2^n Tₙ.

**Premises and changes.** The old statement gave the correct premises for `subcritical_rate`. Edit 21 restores the other claims. Edits 22–23 give `weighted_step` its seven independent natural inputs and all three hypotheses. `coefficients_add`, `lower_with_remainder` and `first_moment_lower` require only c+p=q. Adding p < q gives the two positivity conclusions in `subcritical_rate`. The upper inequality holds for all natural p,q,n. The two numerical witnesses concern exactly the stated weights and depths.

**Scope and next step.** Edit 12 records MP4’s completed binding to core receipt `20261130T122854.873128Z` and the seven unchanged Lean statements after the import change. Edit 24 gives the outstanding comparison for 0 < p < q explicitly: (p+q)·S(n+1)·T(n) ≤ 2p·S(n)·T(n+1). The limit of the normalized share and the best depth-uniform lower prefactor remain open in this record. Edit 13 merges the completion into the existing history note.

## Verification and fold dependence

Both validation scopes cite `payload-scratch-build.json` and `fold-scratch-build.json`. Each covers nine core modules with an empty `unclean` list and empty declaration axiom reports. At the fold, `env-audit.log` found `propext` only in six generated constructor `injEq` constants, one in `TreeThreshold`. The MP6 landing train runs core verification and binds the installed proofs to its receipt.

With the fold, apply all 24 numbered edits. Without the fold, apply 7, 8 and 14–24, together with the four unnumbered alternatives under `without_the_fold`. Edits 1–6 and 11 depend on the fold. The wording of 9, 10, 12 and 13 also depends on it. At the payload the floor record retains the direct inequality Sₙ ≤ Mₙ and its declaration `reached_le_moment`. The assembly re-pins edit 4’s reference to the placed TreeWeb source when installing the fold.

Edit 7 now ends with “No weight for each link and no floor for other webs containing the tree is stated.” Edit 21 uses r, e and Y for the one-step lemma’s own inputs, independently of the tree weights and masses.

### Alternatives without the fold

**MP2 validation scope in place of edit 9.** Row MP2’s independent reader reviewed the original and revised statements. The values through depth 2 were checked by decide on the configuration list, and the depth-3 witnesses by the recurrences. TR-30E bound the landed TreeThreshold proof to core receipt 20261130T092030.410040Z. The MP6 payload-scratch-build.json covers nine core modules with an empty unclean list and empty declaration axiom reports for all nine. At the payload TreeThreshold has 78 theorems and 96 declarations. Its first-moment upper inequality is proved in TreeThreshold. The MP6 tree reader checked the placed payload. The train that lands MP6 runs core verification and binds the installed proofs to its receipt.

**MP2 history entry in place of edit 10.** 30 November 2026, row MP6, lane tree. Completed the English statement, laws and hypotheses from the Lean declarations, including the floor-exclusion witness, the two one-sided bounds and the zero-weight cases. Recorded the payload’s mass-preserving tree coding and the remaining step of identifying kept-line counts with kept-chain counts. Updated the validation scope to distinguish the MP2 core binding from the MP6 payload checks. AI-written.

**MP4 validation scope in place of edit 12.** Row MP4’s independent reader checked the algebra by hand and exact arithmetic. The two pairs of weights at depths 0 through 2 were checked by decide on the listing. TR-30H bound the landed TreeSubcritical proof to core receipt 20261130T122854.873128Z. The MP6 payload-scratch-build.json covers nine core modules with an empty unclean list and empty declaration axiom reports for all nine. At the payload TreeSubcritical imports Becoming.TreeThreshold and has 7 theorems and 7 declarations. The train that lands MP6 runs core verification and binds the installed proofs to its receipt.

**MP4 history entry in place of edit 13.** 30 November 2026, row MP6, lane tree. Completed the English statement and the induction law from the Lean declarations, with independent natural inputs for the one-step inequality. Distinguished the gap-only lower estimates from the strictly subcritical two-sided rate. Updated the validation scope and specified the consecutive-depth comparison for the normalized share as the next step. AI-written.

Verified both selections against the landed records. Each applies one validation scope and one history entry per record. Every replacement matches its exact old value.
