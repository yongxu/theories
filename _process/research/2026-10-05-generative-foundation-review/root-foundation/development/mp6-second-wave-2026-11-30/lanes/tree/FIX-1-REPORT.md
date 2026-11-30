# MP6 tree lane, stage 1 · Fix pass 1

All five findings are addressed. On a full configuration, the outward web reaches a vertex by step `m` exactly when its root path has length at most `m` and every link on that path is kept. The tree’s own path events and their complements now inherit the web’s correlation inequalities.

## Changes by finding

1. **Both halves of correlation.** For any two vertices and step counts, `forward_reach_correlate` carries both conclusions of `WebEnsembles.ensemble_correlate` to `confs n`. For the two reach events `A, B`, it proves `M(A) M(B) ≤ M(A ∧ B) whole` and `M(¬A) M(¬B) ≤ M(¬A ∧ ¬B) whole`, where `M` is configuration mass under common natural weights `p, q`. Both inequalities hold even when the whole mass is zero.
2. **Paths in the configuration.** `keptPathTo` reads the link bits directly from the tree. On `Full n t`, its value at `u` equals outward reach on `code t` at step `pathLength n u`. The all-step characterization also excludes earlier arrival. At the two vertices’ respective path lengths, `keptPaths_correlate` gives both inequalities wholly in terms of tree paths.
3. **Each course once at every depth.** For every `w ∈ Typicality.courses (len n)`, the actual `List.count` of `w` in `(confs n).map code` is one. The proof applies `code_total` to the indicator of `w` and uses the stock distinctness of courses. `coding_small` remains the independent computation at depths 0, 1, and 2.
4. **Module header.** The header now leads with the directed tree web, the timing of root reach, its mass and whole, and the two transferred web laws with their premises. It identifies the coding requested in `TreeThreshold` and records the remaining scope of separate link weights, floors for other webs, and a formal `List.Perm` statement.
5. **Docstrings.** All 57 declarations have docstrings. The central definitions now specify the orientation and course position of a link, the two root positions and subtree offsets, the leaf start, the incoming-degree bound, and the root’s one-step update.

## New or changed statements

Names are in `Becoming.TreeWeb`. The only previously reviewed theorem whose statement changed is `forward_reach_correlate`. The existing proof of `joined_root` now shares the branch-position calculation with the outward path proof.

| Declaration | Statement | Proof dependencies |
|---|---|---|
| `branchAt` | Select the link bit and subtree of a node in the given direction. | Definition by Boolean cases |
| `branch_entry` | If the left subtree is full at depth `n` and `j < len n + 1`, reading either branch at its offset plus `j` reads position `j` of that branch’s code. | `code_length`, `entry_append_left`, `entry_append_right` |
| `pathLength` | Count the links from the root to a vertex. | Structural definition |
| `keptPathTo` | Test every configuration link along a vertex path. The empty path passes, and descending past a configuration leaf fails. | Structural definition using `branchAt` |
| `root_path` | In every configuration the root path has length zero and passes. | Computation by cases |
| `root_or_parent` | Every vertex is the root or occurs as a child at a listed position of some parent. | Structural induction, `ListTests.mem_map_of` |
| `path_at_edge` | In a full configuration, a listed child is one link deeper than its parent and passes its path test exactly when the parent passes and the listed bit is kept. | `mem_cons_cases`, `preimage_of_mem_map`, `root_path`, `branch_entry`, `treeUps_edge`, induction |
| `forwardReach_iff` | On `Full n t`, outward reach by step `m` is true iff `pathLength n u ≤ m` and `keptPathTo n t u = true`. | `WebEnsembles.kept_reach`, the `KeptReach` constructors, `bool_and_true`, `bool_of_and_true`, `forwardUps_iff`, `root_path`, `root_or_parent`, `path_at_edge` |
| `keptPathTo_forwardReach` | On `Full n t`, the path test equals outward reach at the vertex’s own path length. | `bool_eq_of_iff`, `forwardReach_iff` |
| `forward_reach_correlate` | Under common natural link weights, outward reach at any two vertices and times is positively correlated on `confs n`, and so are the two failures to reach. | `WebEnsembles.ensemble_correlate`, `WebEnsembles.keptThreshold_mono`, `WebEnsembles.keptThreshold_more`, `Correlation.weight_product`, `code_mass`, `whole_closed` |
| `keptPaths_correlate` | Under common natural link weights on `confs n`, the all-kept path events at any two vertices are positively correlated, and so are their complements. | `ConditionalWeights.mass_congr_mem`, `TreeThreshold.full_of_mem`, `keptPathTo_forwardReach`, `forward_reach_correlate` |
| `code_count_once` | If `w ∈ Typicality.courses (len n)`, then `((confs n).map code).count w = 1`. | `TypicalRuns.distinct_courses`, `ConditionalWeights.mass_single`, `ConditionalWeights.mass_eq_total`, `total_map`, `bool_eq_of_iff`, `code_total` |

## Last guarded build

**Clean.** The focused build exited 0 with `unclean: []`, `with_axioms: {}`, **35 theorems in 57 declarations**, and empty stderr. [Build receipt](build.json)

SHA-256 of [TreeWeb.lean](../../../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/TreeWeb.lean) is `ba899189d8e906f0ddda8c64880f64ce6cd3651539a4ee36499bb5ce78bf14ec`.
