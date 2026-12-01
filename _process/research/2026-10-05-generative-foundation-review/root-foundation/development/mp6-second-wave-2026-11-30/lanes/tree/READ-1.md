# Lane tree, stage 1: independent read 1
*AI-written, 30 November 2026. The reader is an Opus agent that did not write the Lean (a GPT Astra implementer did). It built nothing and changed no repository file.*

Verdict: **ready.** I found no false statement, no overclaim, no hidden premise and no ring or axiom problem. The findings below are all low severity and none blocks landing. They are worth taking before the record is written.

## Findings

1. **`forward_reach_correlate` (l. 369–386): other (duplicated proof), low.** Lines 376–383 are, argument for argument, the body of the stock `WebEnsembles.kept_correlate` (WebEnsembles.lean l. 365–371). They are taken at `k := fun _ => 1`, `ups := forwardUps n`, `s₀ := atRoot n`, `b := u`, `c := v`, `h := weight_product p q`, `t₁ := j`, `t₂ := k`, `n := len n`. Rule 4 asks for each thing once.
   - **Fix (a):** replace the `have h := (ensemble_correlate …).1` with `kept_correlate (fun _ => 1) (forwardUps n) (atRoot n) u v (weight_product p q) j k (len n)`.
   - **Fix (b):** keep the `ensemble_correlate` call and state its other half as well (finding 2). That call then does work `kept_correlate` cannot.
   - The report's "proof uses `WE.ensemble_correlate`" is true; the call is in the proof text.

2. **`forward_reach_correlate`: stops-short, low.** `ensemble_correlate` returns two halves, and `.1` keeps only the first. The second half is that the two "not reached" events are also positively correlated, `mass(!A) * mass(!B) ≤ mass(!A && !B) * whole p q n`. It costs nothing more.
   - **End form:** state the conjunction (both halves) on `confs n`, carried by `code_mass` with `E := fun w => !forwardReach …` and the joint form.

3. **`forward_reach_correlate`: stops-short, low.** Its events are web events (`forwardReach n u j (code t)`). They are not tied to a tree-native notion the way `joined_root` ties `joined` to root reach. The docstring sentence "This includes each pair of leaves at step n" is accurate as a web statement. Read as "the root has a kept path to leaf `u` in `t`", it is a reading through `kept_reach` and `forwardUps_iff` plus `treeUps_edge`, not a stated theorem.
   - **End form, if wanted:** a lemma `forwardReach n u n (code t) = keptPathTo t u` for `Full n t` and a leaf `u`. This is the forward analogue of `joined_root`. Otherwise, mark that sentence as read through `kept_reach`.

4. **`coding_small` (l. 388–393) and the header's "permutation" sentence: stops-short, low.** `coding_small` is a real test. It evaluates `count` on the actual codes, so a wrong `code` would fail it, and with `code_length` it rules out duplicates and extra entries at depths 0–2. But `code_total` already holds for every `f : List Bool → Nat`. Taking `f` to be the 0/1 indicator of a word `w` should give, at every depth, `w ∈ courses (len n) → ((confs n).map code).count w = 1`. Two lemmas are needed and neither is checked here:
   - Distinctness of `courses`. `mem_courses_iff` and `courses_length` exist; a distinctness lemma was not found in what I read.
   - A count = total bridge.

   The header's line that "a permutation between the two listings" is not proved is literally true. Still, the multiset content is essentially proved by `code_total`, and the "each course once" form looks in reach at all depths.
   - **Fix:** either prove the count-once corollary, or have the header say that `code_total` gives equal totals for every natural observation, so that only the `List.Perm` form is not stated.

5. **Module header (l. 4–14): other (under-tells), low.** The header never mentions:
   - the web `treeUps` (links from child to parent, the leaves as start, one position per link, in-degree ≤ 2, the `OneLink` shape);
   - `root_before`;
   - the two web laws now read on the tree by proof term (`reached_share_mono` via `kept_share_mono`, `forward_reach_correlate` via `ensemble_correlate`);
   - that this replaces `TreeThreshold`'s header recognition sentence.

   Nothing it says is beyond the Lean. Project practice is to lead with the result, so add one or two sentences.

6. **`treeUps`, `leaves`, `reach_root_step`, `treeUps_degree` have no docstring: other, low.** `treeUps` is the central definition. It needs a line saying that `(a, i) ∈ treeUps n b` lists child `a` of `b`, with the link at course position `i`: left child at `0`, right child at `len n + 1`, and subtree positions shifted by `offset n d + 1`. It should also say that `treeUps_degree` is in-degree (it is: `ups b` lists links into `b`).

## Read and found sound as stated

- **`len`, `code`, `code_length`, `code_weight`, `total_blocks`, `code_total`, `code_mass`.** `code_mass` holds for every `p`, `q`, `n` and every `E`, with no hidden premise. The induction in `code_total` runs on `n` for all `f` at once. The step is sound: it splits `courses ((len n+1)+(len n+1))` by `courses_add`, swaps the sums (`total_swap`), and reduces each half by `total_extend` and the induction hypothesis. It then regroups by `branches` and `graft`, which matches `confs (n+1) = (openSteps bs bs).map graft`. `code_mass` then follows pointwise from `code_weight`. Target 1 is met as frozen, and in the stronger total form.
- **`Vertex`, `root`, `inside`, `offset`, `liftEdge`, `treeUps`, `leaves`, `treeUps_degree`.**
  - Vertices are paths from the root of length ≤ n.
  - The leaves are exactly the paths of length n.
  - The links point from child to parent.
  - The positions agree with `code`: left link `0`, left subtree `1..len n`, right link `len n + 1`, right subtree after it.
  - `treeUps_degree` is in-degree ≤ 2.
- **`edgeAt`, `edgeAt_block`, `block_lt`, `treeUps_edge`, `treeUps_oneLink`.** Each position decodes to one ordered pair. `treeUps_oneLink` has exactly the frozen shape (`∀ a b a' b' i, … → (a = a' ∧ b = b') ∨ (a = b' ∧ b = a')`), so it is the `OneLink` of lane `web` by unfolding. It proves the left disjunct.
- **`count_mapped`, `reach_inside`, `threshold_pair`, `reach_root_step`, `entry_drop`, `reach_inside_drop`, `entry_append_left`, `entry_append_right`.** `reach_inside` is sound because subtree vertices only receive links from inside the subtree, and those positions are below `len n` by `treeUps_edge`.
- **`root_before`.** It covers every course, every `m < n`, at `root n`, with no length premise, as frozen.
- **`joined_root`.** It is a Boolean equality, which is stronger than the iff, for `Full n t`, on the course `code t`, at step `n`, at vertex `root n`, from `leaves n`, as frozen. The left subtree is matched to `code l` at offset `0 + (i+1)`, and the right link and subtree to `b :: code r` at `len n + 1`, matching `joined (node a l b r) = (a && joined l) || (b && joined r)`.
- **`reached_web`, `whole_closed`.** Target 4 is met as frozen.
- **`reached_share_mono`.** Its proof calls `WebEnsembles.kept_share_mono (fun _ => 1) (treeUps n) (leaves n) (root n) n order (len n)`, and `Share.le` unfolds to the cross-multiplied form. It is not in the stock: no statement in two weight pairs (`p'`, `q'`) was found in `TreeThreshold` or `TreeSubcritical`, whose share laws vary the depth only. Target 5 is met as frozen.
- **`vertices`, `mem_vertices`, `vertexDecEq`, `forwardUps`, `forwardUps_iff`, `atRoot`, `forwardReach`.** `forwardUps_iff` proves that the forward web is exactly `treeUps` reversed on the same positions.
- **`forward_reach_correlate`.** It holds for all `p`, `q`, `n`, all `u`, `v`, all `j`, `k`. The normalisation `whole p q n` is right (`T (len n) = (p+q)^len n` through `whole_closed`), and the events are moved to `confs n` by three `code_mass` rewrites. Target 6 (optional) is met and pushed to any two vertices and any two step counts.
- **Imports and build.**
  - Imports are only `Becoming.TreeThreshold` and `Becoming.WebEnsembles`. Both are core, and neither is in `INSTANCES` or `APPLICATIONS`.
  - No Mathlib, no `private`, no `sorry`.
  - The receipt shows `unclean: []`, `with_axioms: {}`, 27 theorems and an empty `build.err`.
  - The file's SHA-256 matches the report (`89f6208e…`), and the receipt is newer than the file.
- **The report.** Its account of each target and its theorem table are accurate. Its 27 names match the file.

## Not read

- The proof internals of the stock lemmas the lane calls: `courses_add`, `mass_joinMap`, `mass_map`, `total_map`, `total_swap`, `Typicality.total_extend`, `mass_congr_mem`, `FinerTraces.of_mem_joinMap`, `preimage_of_mem_map`, `Law.orbit`'s definition. I read their statements, or relied on the build for their use.
- The lane `web` overlay (`WebSubcritical`), so I compared `treeUps_oneLink` only against the brief's frozen `OneLink` text.
- `cx-run-1.out` and the lane's `PROMPT.md`.
