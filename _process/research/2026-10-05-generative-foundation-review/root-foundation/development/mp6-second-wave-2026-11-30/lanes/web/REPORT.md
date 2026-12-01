# MP6 web — connection below the degree bound

For courses of length `N` with natural weights `p, q`, write `D = p + q`, `r = Δp`, and `μ` for event mass. If each position names one link up to reversal and every formation has at most `Δ` in-links, first arrival at a fixed formation at distance `n` satisfies **`μ(first arrival) · D^n ≤ r^n · D^N`**. With out-lists covering every link, out-degree at most `Δ`, the same single-link premise, and every start listed among `S` entries, the bound for first arrival anywhere gains a factor `S`. Under these source premises, for any list of distinct formations and any `c + r = D`, **`c · Σ μ(reached by t) ≤ S · D · D^N`** at every finite time. If the list contains every formation, the same bound holds for connection by a kept chain of any finite length.

## Theorem inventory

Names are relative to `Becoming.WebSubcritical`. The last column gives direct calls to project theorems, including helpers in this module. `LT` abbreviates `ListTests`, `CW` abbreviates `ConditionalWeights`, and `WE` abbreviates `WebEnsembles`. Routine Lean `Init` steps and recursive self-calls are omitted.

| Theorem | Statement | Proof calls |
|---|---|---|
| `mem_shift` | Position `i` occurs in the shifted list iff `i+1` occurs in the original. | `mem_cons_cases`, `LT.mem_cons_iff` |
| `shift_distinct` | Shifting a distinct list of positions preserves distinctness. | `mem_shift` |
| `shift_length` | For distinct positions, shifting removes one entry exactly when zero occurs. | `LT.contains_false_iff` |
| `shift_event` | On `b :: w`, all requested positions are kept iff the shifted requests pass on `w` and a request for zero passes on `b`. | `bool_eq_of_iff`, `bool_and_true`, `bool_of_and_true`, `LT.or_right`, `LT.all_mem`, `LT.all_true_iff`, `LT.contains_true_iff`, `mem_shift` |
| `event_mass_congr` | Pointwise equal Boolean events have equal course mass. | `CW.mass_congr` |
| `cylinder_eq` | For `k` distinct positions all below `N`, the all-kept mass times `D^k` equals `p^k D^N`. | `Correlation.mass_succ`, `CW.mass_none`, `mem_shift`, `shift_distinct`, `shift_length`, `shift_event`, `event_mass_congr`, `add_mul_split`, `mul_assoc_nat`, `Naturals.mul_mul_mul_comm` |
| `entry_lt` | A true entry has index strictly below the course length. | Structural proof |
| `cylinder_le` | For `k` distinct positions, the all-kept mass times `D^k` is at most `p^k D^N`, including out-of-range requests. | `cylinder_eq`, `entry_lt`, `Typicality.mem_courses_iff`, `CW.mass_congr_mem`, `CW.mass_none`, `LT.all_mem`, `LT.all_true_iff`, `LT.false_iff_not` |
| `exact_of_link` | If `a` is reached by `n`, its listed link to `b` is kept, and `b` is unreached at `n`, then `a` first arrives at `n`. | `WE.kept_reach`, `WE.reach_gives`, `bool_and_true`, `LT.not_true_iff`, `LT.false_iff_not` |
| `chain_exists` | First arrival at `b` at distance `n` gives a kept chain to `b` recording each vertex's exact distance. | `WE.exists_of_countTrue`, `WE.kept_reach`, `exact_of_link`, `bool_of_and_true`, `LT.not_true_iff`, `LT.or_cases` |
| `chain_end_mem` | The endpoint of a `Shortest` chain occurs in its vertex list. | Constructor cases |
| `chain_reached` | Each vertex of a `Shortest` chain of length `n` is reached by `n`. | `WE.kept_reach`, `LT.mem_singleton_iff`, `mem_cons_cases`, `bool_of_and_true` |
| `chain_edge` | Every recorded position on a `Shortest` chain labels a listed link between two vertices of the chain. | `chain_end_mem`, `mem_cons_cases` |
| `chain_facts` | A `Shortest` chain of length `n` has `n` kept positions and `n+1` distinct vertices. Under `OneLink` its positions are distinct. | `chain_reached`, `chain_edge`, `WE.reach_gives`, `LT.not_mem_nil`, `LT.not_true_iff`, `bool_of_and_true`, `bool_and_true` |
| `chain_vertex_at` | For a `Shortest` chain of length `n` and `j ≤ n`, vertex offset `j` from the endpoint contains a formation first reached at distance `n−j`. | Structural induction on the chain with `Copying.nth` |
| `chain_link_at` | For a `Shortest` chain of length `n` and `j < n`, the recorded position at offset `j` is kept and labels a listed link from vertex offset `j+1` to vertex offset `j`. | Structural induction on the chain with `Copying.nth` |
| `shortest_chain` | Every first arrival has a witness with all the length, exact-distance, keptness and distinctness properties above, with position distinctness conditional on `OneLink`. | `chain_exists`, `chain_facts` |
| `joined_length_le` | If each listed entry expands to at most `k` entries, joining the expansions gives length at most `xs.length · k`. | `LT.length_append` |
| `backward_length` | In-degree at most `Δ` gives at most `Δ^n` listed backward walks of length `n` ending at a fixed formation. | `joined_length_le`, `length_map` |
| `forward_length` | Out-degree at most `Δ` gives at most `S Δ^n` listed forward walks of length `n` from `S` listed starts. | `joined_length_le`, `length_map`, `mul_assoc_nat` |
| `backward_mem` | The positions of every `Shortest` chain occur in its endpoint's backward listing. | `mem_joinMap`, `LT.mem_map_of` |
| `forward_mem` | With covering out-lists and every start listed, a `Shortest` chain's endpoint and positions occur together in the forward listing. | `mem_joinMap`, `LT.mem_map_of` |
| `different_iff` | The Boolean distinctness test on positions accepts exactly the lists satisfying `Distinct`. | `LT.contains_false_iff`, `LT.not_true_iff`, `bool_of_and_true`, `bool_and_true` |
| `keptAt_of_chain` | Under `OneLink`, the positions of a `Shortest` chain pass the test for the specified length, distinctness and keptness. | `chain_facts`, `different_iff`, `LT.decide_true_iff`, `bool_and_true` |
| `keptAt_mass_le` | For any position list, the mass passing that three-part test times `D^n` is at most `p^n D^N`. | `event_mass_congr`, `CW.mass_none`, `different_iff`, `cylinder_le`, `bool_of_and_true`, `LT.decide_true_iff` |
| `listed_mass_le` | The sum of these scaled masses over a candidate list is at most `cs.length · p^n D^N`. | `keptAt_mass_le`, `Loops.total_mul_const`, `total_const`, `total_le` |
| `covered_mass_le` | An event whose every occurrence has a passing listed candidate satisfies the same scaled upper bound. | `mass_mono`, `LT.any_true_iff`, `SurvivingDraws.mass_any_le`, `listed_mass_le` |
| `target_bound` | Under `OneLink` and in-degree at most `Δ`, the scaled first-arrival mass at a fixed formation is at most `r^n D^N`. | `covered_mass_le`, `chain_exists`, `backward_mem`, `keptAt_of_chain`, `backward_length`, `Naturals.mul_pow_eq`, `mul_assoc_nat` |
| `exists_exactly_of_sourceEvent` | For arbitrary out-lists and candidate starts, a true source event exhibits a formation first reached at distance `n`. | `LT.any_true_iff` |
| `sourceEvent_iff` | With covering out-lists and all starts listed, testing endpoints of forward walks detects exactly whether some formation first arrives at `n`. | `exists_exactly_of_sourceEvent`, `LT.any_true_iff`, `chain_exists`, `forward_mem` |
| `source_bound` | Under the source premises, the scaled mass of a first arrival anywhere is at most `S r^n D^N`. | `covered_mass_le`, `exists_exactly_of_sourceEvent`, `chain_exists`, `forward_mem`, `keptAt_of_chain`, `forward_length`, `Naturals.mul_pow_eq`, `mul_assoc_nat` |
| `Walls.spoke_endpoints` | Each listed spoke at position `i` goes from leaf `i+1` to hub zero. | `LT.mem_map_iff` |
| `Walls.degree_wall` | The three-spoke hub satisfies `OneLink` and exceeds degree one. Starting at the three leaves with three unit-weight positions, first arrival at the hub at distance one has mass 7 and violates the claimed bound, `14 > 8`. | `Walls.spoke_endpoints`, `decide` |
| `Walls.shared_wall` | The two-link path has in-degree at most one and violates `OneLink`. From its first vertex on one unit-weight position, first arrival at its last vertex at distance two has mass 1 and violates the bound, `4 > 2`. | Constructor cases and `decide` |
| `weighted_count` | A constant times the number of listed entries passing a Boolean test equals the sum of that constant over passing entries. | Structural proof |
| `first_moment` | For any finite natural weighting and any listed candidates, the weighted count passing a Boolean test equals the sum of individual passing masses. | `weighted_count`, `total_congr`, `total_swap`, `CW.mass_eq_total` |
| `kept_chains_moment` | If each listed chain has `n` distinct positions below `N`, its ensemble's weighted kept-chain count times `D^n` equals `cs.length · p^n D^N`. | `first_moment`, `cylinder_eq`, `Loops.total_mul_const`, `mul_assoc_nat`, `total_const`, `total_le` |
| `shell_count_le` | On each course, coverage, listed starts and `OneLink` bound first arrivals among distinct listed formations by the number of passing forward walks of that length. | `length_le_of_matched`, `GrammarLaws.distinct_keep`, `GrammarLaws.mem_keep`, `chain_exists`, `forward_mem`, `keptAt_of_chain` |
| `shell_mass_le` | Under the source premises and distinct counted formations, the sum of first-arrival masses at `n`, scaled by `D^n`, is at most `S r^n D^N`. | `first_moment`, `shell_count_le`, `listed_mass_le`, `forward_length`, `total_le`, `Naturals.mul_pow_eq`, `mul_assoc_nat` |
| `reached_mass_step` | At each formation, reach mass at `t+1` equals reach mass at `t` plus first-arrival mass at `t+1`. | `CW.mass_split`, `event_mass_congr`, `WE.kept_reach`, `WE.reach_gives` |
| `geometric_remainder` | If `c+r=D`, `A(0)≤K`, `A(k)=A(k−1)+E(k)` and `E(k)D^k≤Kr^k` for positive `k`, then `cA(t)D^t + Kr^(t+1) ≤ KD·D^t`. | `mul_assoc_nat`, `add_mul_split` |
| `reached_total_bound` | Under the source premises, distinct counted formations and `c+r=D`, their summed reach mass times `c` is at most `S D D^N` for every `t`. | `shell_mass_le`, `reached_mass_step`, `geometric_remainder`, `total_congr`, `total_add`, `Loops.pow_le_pow_exp`, `Naturals.mul_right_comm` |
| `connected_total_bound` | If the distinct list also contains every formation, reach at time `all.length` recognizes connection by a kept chain of any finite length and satisfies the same total bound under the same source and gap premises. | `WE.kept_connected`, `reached_total_bound` |

## Last build

The guarded focused build of `Becoming.WebSubcritical` **passed** with exit 0, empty stderr, `unclean: []`, and `with_axioms: {}`. It checked **43 theorems and 57 declarations**. [Build verdict](build.json)

SHA-256 of [WebSubcritical.lean](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/WebSubcritical.lean): `0df3a5a4414592692dc80b52cdeeb3a211fb332969cacb2297668af583fc7507`.

## Frozen targets

1. **Cylinder law — proved.** Equality holds for distinct in-range positions. The upper bound also covers positions outside the course.
2. **Shortest kept chain — proved.** The inductive witness records exact distance at each vertex. Its vertices are distinct, and `OneLink` makes its positions distinct.
3. **First moment — proved.** The general counting identity specializes to kept chains. Distinct in-range positions give the exact scaled value, counting every listed occurrence.
4. **Distance bounds — proved in the target and source forms.** The source event tests exact arrival at endpoints of forward walks. Its equivalence to existence of a formation at distance `n` needs only coverage and listed starts.
5. **Weighted number reached — proved.** Matching each first arrival to a walk ending there gives the per-distance sum bound. The finite geometric remainder gives the uniform bound at every time, and `kept_connected` gives the any-length corollary.
6. **Walls — proved.** The hub drops only the claimed degree bound. The path drops only the single-link premise. Both numerical failures are checked by `decide`.

## Existing stock

`WebEnsembles` already identifies the orbit with bounded kept reach and recognizes connection on a complete listing. `Correlation.mass_succ` supplies the product-weight recursion, and the instance of `cylinder_eq` at `N = 1`, positions `[0]`, is `Correlation.mass_entry_zero` multiplied on both sides by `p+q`. This is a connection by statement. No proof in this module calls the stock one-step law. The proof uses the existing union bound, finite sum interchange and distinct-list matching theorem. `first_moment` generalizes the indicator-count swap in `VotedElimination.survivors_first_moment` for independent draws. Neither theorem calls the other. The general proof uses `total_swap` from `Flow` and `ConditionalWeights.mass_eq_total`. Separately, `TreeThreshold.share_le_first_moment` treats the binary tree in its own ensemble. The stock and records sweep found no general bounded-degree web estimate.

## What stays open

The size-independent estimate gives a positive coefficient on reached mass when `Δp < p+q`. All six frozen targets are proved. Giant components, a lattice critical share, the sharp reverse-link walk count `Δ(Δ−1)^(n−1)`, tree coupling, and limits in course length or web size remain outside this module. Paths give an argued obstruction to a positive distance-uniform floor above `1/Δ`. This module contains no proof of that obstruction.
