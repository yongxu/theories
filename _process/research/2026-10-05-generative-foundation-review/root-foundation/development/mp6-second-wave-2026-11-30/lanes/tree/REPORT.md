# MP6 tree lane · Consolidated report

At every depth `n`, the codes of the full binary configurations list exactly the courses of length `len n`, each once, and preserve the mass of every Boolean event under common natural weights `p` for kept links and `q` for dropped links. On a full configuration the joined test equals root reach from the leaves at step `n`, and on every course the root is unreached earlier. The bounded-degree web theorem therefore gives `reached p q n * (p + q) ^ n ≤ (2 * p) ^ n * whole p q n` for all natural `p, q, n`, using the tree’s in-degree bound of two and its one-link-per-position proof. At fixed depth the joined share is nondecreasing when `p * q' ≤ p' * q`. On the same ensemble with outward links, reach by any two specified times at any two vertices is positively correlated, as are the two failures to reach, and at each vertex’s own path length these are the configuration’s all-kept path test and its complement.

## Theorem inventory

The names below are in `Becoming.TreeWeb`, except the last, which is in `Becoming.TreeThreshold` and is elaborated in `TreeWeb.lean`. The dependencies include direct stock calls and local lemmas. `CW`, `TT`, and `WE` stand for `ConditionalWeights`, `TreeThreshold`, and `WebEnsembles`. Elementary equality and natural-number steps are implicit. Positive correlation here means that the product of the two event masses is bounded above by their joint mass times the whole mass.

| Theorem | Statement | Proof uses |
|---|---|---|
| `code_length` | If `Full n t`, the code of `t` has length `len n`. | `ListTests.length_append`, induction |
| `code_weight` | For every tree, its code has the same weight as the tree under `p, q`. | `CW.weight_append`, `TT.mul_congr`, induction |
| `total_blocks` | Summing an observation over the mapped blocks of two lists gives the iterated sum over those lists. | `CW.mass_eq_total`, `CW.mass_joinMap`, `CW.mass_map`, `total_congr` |
| `code_total` | Every natural-valued course observation has the same total over courses of length `len n` and coded depth-`n` configurations. | `CW.courses_add`, `Typicality.total_extend`, `total_add`, `total_swap`, `total_congr`, `total_map`, `total_blocks`, induction |
| `code_mass` | For every Boolean course event and natural `p, q, n`, its course mass equals its mass after coding on `confs n`. | `CW.mass_eq_total`, `total_congr`, `code_total`, `code_weight` |
| `treeUps_degree` | Every vertex has at most two incoming links. | `Becoming.length_map`, induction |
| `edgeAt_block` | For either branch and local position `j < len n + 1`, decoding at its offset plus `j` gives the branch decoder’s endpoints. | `Naturals.add_sub_cancel_left`, branch cases |
| `block_lt` | For either branch, `j < len n + 1` gives `offset n d + j < len (n + 1)`. | Natural-number order |
| `treeUps_edge` | If `(a,i) ∈ treeUps n b`, then `i < len n` and position `i` decodes to `(a,b)`. | `mem_cons_cases`, `preimage_of_mem_map`, `edgeAt_block`, `block_lt`, induction |
| `treeUps_oneLink` | Any two listed links at one position have identical or reversed endpoints. The proof gives identical ordered endpoints. | `treeUps_edge` |
| `count_mapped` | If two tests agree on each listed member after mapping, their counts on the mapped and original lists agree. | List induction |
| `reach_inside` | If the global and local courses agree on every shifted subtree position below its local length, their leaf-started orbits agree at every subtree vertex and step. | `count_mapped`, `treeUps_edge`, induction |
| `threshold_pair` | For any Boolean test on a two-entry list, meeting threshold one is the disjunction of the two test values. | Boolean cases |
| `reach_root_step` | At depth `n + 1`, the root is reached at the next step iff it was reached already or a reached child has its root link kept. | `threshold_pair` |
| `entry_drop` | Reading position `k + i` equals reading `i` after dropping the first `k` entries, including past the end. | Induction on the prefix length |
| `reach_inside_drop` | At every vertex and time, subtree reach equals local reach on the course after dropping the branch offset and its leading link. | `reach_inside`, `entry_drop` |
| `root_before` | For every course and `m < n`, the leaf-started root orbit at step `m` is false. | `reach_root_step`, `reach_inside_drop`, induction |
| `exactly_root` | For every course on the depth-`n` web, first arrival at the root at distance `n` equals reach from the leaves by step `n`. | `root_before`, `Nat.lt_succ_self`, `Bool.and_true`, computation at zero |
| `entry_append_left` | If `i < l.length`, reading `i` in `l ++ r` reads `i` in `l`. | List induction |
| `entry_append_right` | Reading `l.length + i` in `l ++ r` reads `i` in `r`. | `CW.drop_append_length`, `entry_drop` |
| `branch_entry` | If the left subtree is full at depth `n` and `j < len n + 1`, reading either branch at its offset plus `j` reads position `j` of that branch’s code. | `code_length`, `entry_append_left`, `entry_append_right` |
| `joined_root` | For `Full n t`, the joined test equals leaf-started reach at the root on `code t` at step `n`. | `branch_entry`, `reach_root_step`, `root_before`, `reach_inside`, induction |
| `reached_web` | For all `p, q, n`, `reached p q n` equals the course mass of leaf-to-root reach at step `n`. | `TT.full_of_mem`, `CW.mass_congr_mem`, `code_mass`, `joined_root` |
| `whole_closed` | For all `p, q, n`, `whole p q n = (p + q) ^ len n`. | `CW.whole_typical`, `code_mass` |
| `reached_share_mono` | If `p * q' ≤ p' * q`, then `reached p q n * whole p' q' n ≤ reached p' q' n * whole p q n`. | `WE.kept_share_mono`, `CW.whole_typical`, `reached_web`, `whole_closed` |
| `mem_vertices` | Every depth-`n` web vertex belongs to `vertices n`. | `ListTests.mem_map_of`, `mem_openSteps`, `ListTests.mem_bools`, induction |
| `forwardUps_iff` | `(b,i) ∈ forwardUps n a ↔ (a,i) ∈ treeUps n b`. | `FinerTraces.of_mem_joinMap`, `preimage_of_mem_map`, `ListTests.mem_filter_iff`, `mem_joinMap`, `ListTests.mem_map_of`, `mem_vertices` |
| `root_path` | In every configuration the root path has length zero and passes. | Computation by cases |
| `root_or_parent` | Every vertex is the root or occurs as a child at a listed position of some parent. | Structural induction, `ListTests.mem_map_of` |
| `path_at_edge` | In a full configuration, a listed child is one link deeper than its parent and passes its path test exactly when the parent passes and the listed bit is kept. | `mem_cons_cases`, `preimage_of_mem_map`, `root_path`, `branch_entry`, `treeUps_edge`, induction |
| `forwardReach_iff` | On `Full n t`, outward reach by step `m` is true iff `pathLength n u ≤ m` and `keptPathTo n t u = true`. | `WebEnsembles.kept_reach`, the `KeptReach` constructors, `bool_and_true`, `bool_of_and_true`, `forwardUps_iff`, `root_path`, `root_or_parent`, `path_at_edge` |
| `keptPathTo_forwardReach` | On `Full n t`, the path test equals outward reach at the vertex’s own path length. | `bool_eq_of_iff`, `forwardReach_iff` |
| `forward_reach_correlate` | Under common natural link weights, outward reach at any two vertices and times is positively correlated on `confs n`, and so are the two failures to reach. | `WebEnsembles.ensemble_correlate`, `WebEnsembles.keptThreshold_mono`, `WebEnsembles.keptThreshold_more`, `Correlation.weight_product`, `code_mass`, `whole_closed` |
| `keptPaths_correlate` | Under common natural link weights on `confs n`, the all-kept path events at any two vertices are positively correlated, and so are their complements. | `ConditionalWeights.mass_congr_mem`, `TreeThreshold.full_of_mem`, `keptPathTo_forwardReach`, `forward_reach_correlate` |
| `code_listing` | At every depth the coded configurations are `Distinct`, and a word belongs to that list iff it belongs to `Typicality.courses (len n)`. | `code_total`, `total_map`, `CW.mass_eq_total`, `CW.mass_eq_sum`, `SituationTraces.distinct_of_occ`, `TypicalRuns.distinct_courses`, `SurvivingDraws.mass_dirac_at`, `mem_of_mass_dirac_pos`, `mass_dirac_pos` |
| `code_count_once` | Every `w ∈ Typicality.courses (len n)` has `List.count` equal to one in `(confs n).map code`. | `code_listing`, `CW.mass_eq_total`, `CW.mass_single`, `bool_eq_of_iff`, structural induction on the word comparison and count accumulator |
| `coding_small` | At depths 0, 1, and 2 every course of the prescribed length occurs exactly once among the codes. | `decide` |
| `TreeThreshold.share_le_first_moment` | For all natural `p, q, n`, `reached p q n * (p + q) ^ n ≤ (2 * p) ^ n * whole p q n`. | `WebSubcritical.target_bound`, `WebSubcritical.event_mass_congr`, `treeUps_degree`, `treeUps_oneLink`, `exactly_root`, `reached_web`, `whole_closed` |

## Changes to the stock modules

- **TreeThreshold.** The first-moment bound retains its qualified name and its two original statement lines byte for byte in `TreeWeb`. Its direct proof and the three helpers used only by that proof were removed. The updated header gives the upper bound for all weights, geometric decay for `p < q`, and the lower bound under both `p < q` and `c + p = q`. The joins paragraph names the coding, membership-count, reach, monotonicity, and correlation theorems and the web laws supplying the last two.
- **TreeSubcritical.** Its only source change is the import of `Becoming.TreeWeb` in place of `Becoming.TreeThreshold`. Its original call in `subcritical_rate` resolves to the moved theorem.
- **Caller check.** A whole-word search of the stock core and Mathlib-side Lean sources found `lines_pos` called by itself and by the tree’s `entry_le`, `entry_le` called by `reached_le_moment`, and `reached_le_moment` called by the old bound. The `entry_le` in `Weighted.lean` is a separate declaration. `moment_closed`, `moment_succ`, and their proofs remain intact. No other proof now calls `moment_closed`.

## Last guarded build

**Clean.** The focused four-module run exited 0 with `unclean: []` and empty stderr. The web hash below identifies the tree overlay copy actually built in this pass. [Build receipt](build.json)

| Module | Theorems | Declarations | `with_axioms` | Overlay SHA-256 |
|---|---:|---:|---|---|
| [WebSubcritical](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/WebSubcritical.lean) | 43 | 57 | `{}` | `0df3a5a4414592692dc80b52cdeeb3a211fb332969cacb2297668af583fc7507` |
| [TreeThreshold](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/TreeThreshold.lean) | 74 | 92 | `{}` | `1a7373355c6d273b98b685f7c298e5b609c6d3660f94932823c3990d0490e3b9` |
| [TreeWeb](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/TreeWeb.lean) | 38 | 60 | `{}` | `b86348aa5c5e1663dff388ddd8952334fce3d0b72ef36a4aa4e55d90917f0358` |
| [TreeSubcritical](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/TreeSubcritical.lean) | 7 | 7 | `{}` | `f16afcd88e9bfee5d66327d211c8003f7203a1406ea0efb3437e0c4a3df91958` |

## Frozen targets

### Stage 1

1. **Mass-preserving coding — proved.** The zero-depth code is empty. Each successor consists of the left and right blocks, each of length `len n + 1`. Every natural-valued observation has the same total in the two listings. The stock `TypicalRuns.Listing` form gives distinctness and membership in both directions without using `List.count`. The numerical count follows from this listing, and depths 0–2 retain their independent computation by `decide`.
2. **The tree web — proved.** Vertices are paths from the root of length at most the tree depth. Every vertex has at most two incoming links. Each listed position is in range and decodes to its ordered child-parent pair, which supplies the frozen one-link condition.
3. **Joined equals root reach — proved.** The equality holds for every full depth-`n` configuration. For any course and `m < n`, the root is unreached at step `m`.
4. **The ensembles agree — proved.** The joined mass equals the course mass of root reach, and `whole p q n = (p + q) ^ len n`.
5. **Kept-share monotonicity — proved.** Under `p * q' ≤ p' * q`, the cross-multiplied joined-share inequality calls `WebEnsembles.kept_share_mono`.
6. **Two-leaf correlation — proved more generally.** Both halves of `WebEnsembles.ensemble_correlate` transfer to arbitrary vertices and times. On a full configuration a vertex is reached by step `m` iff its path length is at most `m` and all its links are kept. Thus both correlation inequalities also hold in tree-native path terms.

### Stage 2

1. **Web dependency — supplied.** The build uses the web lane’s copied module. Its overlay source was untouched in this pass.
2. **First arrival and the moved bound — proved.** At depth zero the root is a leaf. At positive depth `root_before` rules out arrival at the preceding step. The first-arrival bound at degree two therefore applies to the joined mass, with both web premises discharged by the tree’s proofs.
3. **Old proof retired — checked.** The statement lister shows 96 stock declarations and 92 in the overlay. Its only removals are `lines_pos`, `entry_le`, `reached_le_moment`, and the moved `share_le_first_moment`. All surviving statements match in order. [TreeThreshold statement diff](treethreshold-statements.diff)
4. **Downstream import — checked.** All seven `TreeSubcritical` statements match, and its upper-bound call builds unchanged. [TreeSubcritical statement diff](treesubcritical-statements.diff)
5. **Four-module build — passed.** Every module has an empty axiom report.
6. **Statement comparison — passed.** Both diffs were regenerated with `assembly/statements.py`. The `TreeSubcritical` diff is empty. A separate byte comparison verified the moved theorem’s two signature lines against stock.

## Existing stock

`TreeThreshold` already supplied the configuration ensemble, the exact weighted count of kept lines, and the depth regimes. `TreeSubcritical.subcritical_rate` already supplied a matching lower rate for `p < q` and `c + p = q`. `WebEnsembles` supplied threshold-one reach, share monotonicity, and positive association. The web lane supplied the bounded-degree first-arrival estimate. The coding and root timing let that estimate prove the existing tree bound under its original signature.

## Remaining scope

The lane does not prove separate per-link weights on the configuration ensemble, a floor for other webs containing a tree, or a formal `List.Perm` statement. The optional derivation of `moment_closed` from `WebSubcritical.kept_chains_moment` still requires identifying the tree’s kept-line count with the web’s kept-chain count. The optional lower-bound corollary in `TreeWeb` would create an import cycle with `TreeSubcritical`. For a future toolchain change, the numerical `List.count` conversion uses `List.countP.go`; the stock listing theorem is independent of that implementation. Installation, receipt binding to the moved theorem’s elaborating module, and reconciliation of the web lane’s final source belong to the row owner.
