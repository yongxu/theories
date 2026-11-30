# OE2 independent read after the proof of L(3) = 4

**Lean now proves `stabilizationStep 3 = 4` without a hypothesis.** For every finite Kraus index type in any universe, every channel on `Fin 3` has the same zero-gap subspace at every step from four onward. The staircase has different subspaces at steps three and four. The structural result that closes the proof is also present in its full strength. If the dual is injective on a five-dimensional first step, the second step has dimension five or at most three.

All seven READ-3 findings were addressed. All 159 named declarations have an axiom receipt. The remaining findings concern the wording of the proof and its helper lemmas.

I compared the 2,885-line source with the 1,954-line READ-3 snapshot. The filename on disk is `ChainLength-before-before-fix3.lean.bak`. I checked the current module head, declaration docstrings, `FlagSix.lean`, the print driver and the saved logs. I ran neither Lean nor the scouts.

## Findings

Line numbers in this section refer to `ChainLength.lean`.

### 1. Medium — two Kraus-span docstrings omit the zero-annihilator hypothesis

Lines 2368–2372 say one span element “reaches outside a specified proper image subspace”. Lines 2648–2654 say a five-dimensional first step and a rank-two span element give “an invertible element of the same span”. Both signatures require `leftKill Φ = ⊥`.

A single channel shows why both omissions matter. In one-based indices take Kraus matrices `E₁₁, E₂₂, E₁₃`. Their adjoint products sum to the identity. The dual sends `A` to `diag(A₁₁,A₂₂,A₁₁)`. The intertwining equations at line 2246 require exactly that columns one and two of `A` be multiples of `e₁` and `e₂`, respectively. Column three is free, so the first step has dimension five. The span contains the rank-two matrix `E₁₁ + E₂₂`, yet its entire image lies in `span(e₁,e₂)`. No span element reaches outside that plane or is invertible. Here `E₃₃` belongs to the left annihilator.

**Exact fixes.** At 2368 use “If the left annihilator is zero, then for each nonzero `x` and proper subspace `P` there is one Kraus-span element `M` with `Mx ≠ 0` and some `Mv ∉ P`.” At 2648 use “If the left annihilator is zero, the first step has dimension five, and the Kraus span contains a rank-two matrix, then the span contains a unit and the first step is a rank-one commutant.” The proof constructs an algebraic projection at 2680. The signature returns a rank-one matrix and equality of commutants. The module head supplies the required kernel premise at line 78.

### 2. Medium — an intertwiner can send the kernel line to zero

Lines 2537–2542 say the image under “every other intertwiner is a simultaneous scalar-action line”. The conclusion is `∃ c, A *ᵥ (M *ᵥ x) = c • (M *ᵥ x)`. It holds with `M = 0`, when that image has dimension zero. The helper even accepts `ker E = span {x}` with `x = 0`. The following docstring at 2552–2553 omits the explicit premise `M *ᵥ x ≠ 0` at 2557. The proof uses that premise to get an invariant **line** and to bound the restriction kernel at 2567–2579 and 2609–2613.

**Exact fixes.** At 2537 use “If `ker E = span {x}` and `E,M` intertwine the first-step action, each `A ∈ zeroGap Φ` sends `Mx` to a scalar multiple of itself. When `Mx ≠ 0`, it spans an invariant line.” At 2552 use “If `E,M` are first-step intertwiners, `rank E = 2`, `ker E = span {x}`, `0 ≠ Mx ∈ im E`, and some `Mv ∉ im E`, then the first step has dimension at most four.”

### 3. Medium — testing the conjugate requires an intertwiner implementing the dual

Lines 2295–2299 say “If step one is a single commutant, step two tests the generator and its conjugate.” The signature also takes a unit `T` satisfying `AT = T Φ.adjoint(A)` for **every** first-step `A`. The choice matters. For `stairChannel 1`, step one is the commutant of the coordinate projection and has dimension five. Choosing the identity as conjugator would give the same test twice, whereas the second step has dimension three by line 751. The caller at 2530–2532 supplies the intertwining premise correctly.

**Exact fix.** “If step one is the commutant of `F` and a unit `T` intertwines its action with the dual, step two consists of matrices commuting with both `F` and `T F T⁻¹`.”

### 4. Low — two commutant helpers leave out a dimension or containment premise

Line 2139 says adding the scalars “adds one dimension if U is a line”. That increment holds more generally, but the stated result at 2140–2142 assumes `dim W = 2` as well and concludes that the resulting dimension **equals five**. Line 2498 says “Five dimensions fill the whole commutant of a rank-one matrix.” Lines 2499–2500 require every element of the five-dimensional subalgebra to commute with the specified matrix. Equal dimension alone does not give that containment.

**Exact fixes.** At 2139 use “For a line `U` and a plane `W` in `ℂ³`, adjoining the scalars to the maps from `V/U` into `W` gives dimension five.” At 2498 use “A five-dimensional subalgebra contained in the commutant of a rank-one matrix equals that commutant.”

### 5. Low — the completion lemma also covers a zero correction

Lines 2618–2619 describe “a rank-one correction”. Lines 2620–2622 assume `Ex = 0`, invertibility of `E + H`, and `im H ⊆ span {Mx}`. They impose no exact rank on `H` and permit `H = 0` with `E` invertible. The conclusion exports existence of a scalar `t`. The proof actually chooses `t ≠ 0` at 2629–2630.

**Exact fix.** “If `Ex = 0`, `E + H` is invertible and `im H ⊆ span {Mx}`, then `E + tM` is invertible for some complex `t`.”

### 6. Low — two proof details in the head need more precise references

Lines 78–84 and 2783–2788 attribute conjugation on step one to `fin_three_first_step_rank_one_description`. This theorem returns a unit **in the Kraus span** and a rank-one commutant description. The conjugation identity follows from lines 2261–2275. Also, the head gives the correct geometric criterion for the joint commutant. The signature at 2154–2156 exports the disjunction alone. The equal-image/equal-kernel criterion is established by the branches at 2194–2235. Neither issue changes the argument.

**Exact fixes.** After line 79 use “The Kraus-span unit from `fin_three_first_step_rank_one_description` intertwines by `intertwines_kraus_span`, so `adjoint_eq_conj_of_intertwiner` gives `Φ.adjoint A = T⁻¹ A T` on step one.” Use the same attribution in the docstring at 2783. Introduce the criterion at line 81 with “The proof of `finrank_inf_rank_one_centralizers` splits on the image lines and kernel planes”. Its branches justify the stronger criterion if a separately callable iff is wanted.

### 7. Low — the rank argument takes the rank of a matrix sum

Lines 2737–2739 say “two distinct image lines would have a sum still of rank at most one, even though their kernels are distinct.” The sum of two distinct lines has dimension two. The proof considers the rank of **the matrix sum** `E + M`. It selects matrices with distinct images and a vector `x` for which `Ex = 0` and `Mx ≠ 0` at 2756–2759. Under the temporary rank bound, both `im M` and `im(E+M)` would be the line through `Mx`, forcing `im E` into it at 2766–2781.

**Exact fix.** “If every span element had rank at most one, the chosen matrices `M` and `E + M` would both have image `span {Mx}`. Subtracting their actions puts `im E` in that same line, contradicting the choice of `M`.”

### 8. Low — the old numerical intervals still read like standalone summaries

Line 923 headlines “the least such step lies between 4 and 6”. Line 2468 headlines “`4 ≤ L(3) ≤ 5`”. Line 2406 likewise gives the intermediate unconditional bound five. Each accurately describes the attached theorem. The module head gives the exact answer and the sole open question at lines 101–107 concerns general `N`. The standalone docstrings still give a reader who lands there no pointer to the settled value.

**Exact fix.** Keep the intermediate statements. Begin the first two docstrings with “An intermediate bound” and append “The exact value is `stabilizationStep_three`.” At line 2406 append “The sharp uniform channel bound is `fin_three_stable_from_four`.” The conditional proof at 1297–1307 and the fifth-step profile at 2428–2465 remain correctly labelled proof steps.

### 9. Low — the object that becomes constant is the zero-gap chain

Line 2869 says “Every Kraus channel on three coordinates is constant from the fourth step.” Lines 2870–2871 assert equality of `iterZeroGap` subspaces. Channel powers can keep changing, as happens for conjugation by a unitary that swaps two coordinates.

**Exact fix.** “For every Kraus channel on three coordinates, its zero-gap chain is constant from step four.”

## Disposition of all seven READ-3 findings

| READ-3 finding | Result in the current source |
|---|---|
| 1. Pullback direction | Fixed at 685–710. The dual acts on the surviving matrix by `V A Vᴴ`. Pulling back the commutation condition gives `Vᴴ P_j V = P_{j+1}` for `j < m`. |
| 2. Search 7 scope | Fixed at 132–142. The maximum is restricted to terminal dimension above one. The scored-mutant totals use the broader denominator, as in `scout/s7_mutate_kernel.py:47–55`. |
| 3. Order of pinching and conjugation | Fixed at 36–38, 152, 164–166, 182–195, 342–344 and 613–616. The new `pinchRot_apply` explicitly gives the state action `E_P(Vᴴ X V)`, alongside the dual action `V E_P(X) Vᴴ`. |
| 4. Three-coordinate companion citation | Fixed at 24–27. The old four-to-six theorem supplies the strict fourth-step witness. The new `fin_three_stable_from_four` supplies the matching upper bound. |
| 5. Outer product could have rank zero | Fixed at 332–335. The identity is stated for arbitrary `V,w,j` and the wording allows a zero image. |
| 6. Coordinate bounds | Fixed at 529–536 and 582–585. The predicates describe the entries at existing coordinates, and the motion lemma states `q < m`. |
| 7. Bilinear annihilator | Fixed at 1932–1940, 1955–1959 and 1973–1976. Kernel invariance also covers `x = 0`. The dimension-two claim uses `x ≠ 0`, and the transpose argument explicitly uses the bilinear dot product. |

## Checks that came out right

- **Kraus-span theorem.** Lines 2785–2788 require precisely zero first-step kernel and dimension five. The unit belongs to the complex span of the actual Kraus family. The first step equals the whole commutant of the rank-one witness.
- **Rank-two branch.** Lines 2661–2685 select `M` with `Mx ≠ 0` and some `Mv` outside the image plane. If `Mx` were in the plane, restriction would give at most three image dimensions and one kernel dimension. Otherwise the projection along the plane yields the invertible completion `E + FM`.
- **Pencil argument.** Continuity at zero is applied to the determinant of `B(t) = E + tM + (1−t)H`, with `H = FM` in the application. For a suitable nonzero `t`, `Mx` is in the range of `E + tM`, which therefore contains the range of the invertible `B(t)`. Lines 2623–2646 and 2722–2735 return a unit in the original span.
- **Branch without a rank-two span element.** Lines 2790–2806 obtain rank three. Lines 2807–2859 take a nonscalar normalized Kraus matrix `Cᵢ` and an eigenvalue `μ`. The shift `F = Cᵢ − μI` is nonzero and singular. Rank two is excluded because `FT = Kᵢ − μT` would then have rank two in the Kraus span. This proves rank one without a Jordan-form classification.
- **Dimension theorem.** Lines 2863–2867 state `dim Z₂ = 5 ∨ dim Z₂ ≤ 3` from `leftKill Φ = ⊥` and `dim Z₁ = 5`. The former is equivalent to injectivity of the dual on step one at 1157–1158. In the five-dimensional branch the subspace itself repeats by descent and equal finite dimension.
- **Nonvacuity.** On three coordinates, pinching by one coordinate projection with `V = I` has a five-dimensional first step with injective dual and repeats it. The staircase has the same first dimension and injective dual, and its second dimension is three. Lines 211, 253 and 751 give the commutation, dual-action and staircase dimension tests.
- **Unconditional channel result.** The binder at line 2391 is `{ι : Type*} [Fintype ι]`. Lines 2870–2876 take only `Φ : KrausChannel ι (Fin 3) (Fin 3)`. A strict fifth step would force second dimension four by line 2430, contradicting line 2863. One adjacent equality propagates to every `k ≥ 4`. Thus the fifth-step profile now has an impossible antecedent, as required by this contradiction proof.
- **Exact uniform number.** Lines 1437–1455 define the least uniform step over finite indices in `Type`. Lines 1459–1465 transfer constancy to every finite index universe. Lines 2879–2881 give the closed equality `stabilizationStep 3 = 4`. The lower half comes through 2469–2474 and 1486–1491 from the strict staircase witness at 622–623. It establishes sharpness for the family of channels.
- **Other new results.** Lines 718, 751, 833 and 844 give the staircase prefix, diagonal midpoint and full tail formulas with their stated ranges. Lines 1054, 1171 and 1189 give the kernel dimension bounds. Lines 2420 and 2458 give the sharper fourth-step restriction and the fifth-step profile equivalence.
- **Axiom receipts.** The diff adds 38 declarations and removes none. There are 136 theorems and 23 definitions. Their 159 fully qualified names match, in source order and exactly once each, the 159 print commands at `AxiomsChainLength.lean:5–163` and the 159 records in `AxiomsChainLength.log`. Every record, including wrapped lists, gives precisely `propext, Classical.choice, Quot.sound`. Parsing leaves no other log text. `FlagSix.lean` adds no declarations. The existing module logs are empty and `runs.log:39–41` records successful final exits for both modules and the print driver.

**Findings by severity — 0 high, 3 medium, 6 low.**
