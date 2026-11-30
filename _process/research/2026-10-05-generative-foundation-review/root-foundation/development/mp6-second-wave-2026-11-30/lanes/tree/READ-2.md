# Lane tree: independent read 2 (the fixes of read 1, and the fold)
*AI-written, 30 November 2026. The same Opus reader as read 1; it did not write the Lean. It built nothing and changed no repository file.*

Verdict: **ready.** The fixes of read 1 are all in and sound. The fold meets every owner condition that can be checked before install. I found no false statement, no dropped premise, no ring or axiom problem and no orphaned caller. The four findings below are low. Findings 1 and 2 are wording in `TreeThreshold.lean`'s header and are worth taking before install; findings 3 and 4 are optional or for the integrator.

## Findings

1. **`TreeThreshold.lean` header, bullet "Below: a first-moment count" (overlay l. 31): docstring adds a premise, low.** The sentence reads: "Where `p < q`, the joined share is at most `(2p/(p+q))^n`; with `c + p = q`, `Becoming.TreeSubcritical.subcritical_rate` bounds it below by …". The upper bound needs no `p < q`: `share_le_first_moment (p q n : Nat) : reached p q n * (p + q) ^ n ≤ (2 * p) ^ n * whole p q n` holds for all `p`, `q`, `n`. Only the lower bound (`subcritical_rate`, `below : p < q`, `gap : c + p = q`) needs the premise. The sentence is true, but it reads as if the upper bound needed `p < q`.
   - **Fix:** "For all `p`, `q`, `n` the joined share is at most `(2p/(p+q))^n`, which falls geometrically where `p < q`; there, with `c + p = q`, `Becoming.TreeSubcritical.subcritical_rate` bounds it below by `(2q+p)c/(2q²)` times that rate."

2. **`TreeThreshold.lean` header, paragraph "Joins attempted (target 6)" (overlay l. 67–73): other (pointer without names), low.** Each sentence is true of `Becoming.TreeWeb`. They are: the coding; "each course of the prescribed length occurs once"; joined equals root reach at step `n`; mass preserved; share nondecreasing when `p * q' ≤ p' * q`; the all-kept path events positively correlated, complements too. But the paragraph names none of the theorems, so a reader of `TreeThreshold` cannot find them.
   - **Fix:** name them in parentheses: `code_mass`, `code_count_once`, `joined_root`, `reached_share_mono` (through `WebEnsembles.kept_share_mono`), `keptPaths_correlate` (through `WebEnsembles.ensemble_correlate`).

3. **`TreeWeb.code_count_once` (l. 608–647): other (fragile proof), low, optional.** The proof unfolds `List.countP.go`, a private-style helper of the core library's `List.count`. It is sound and builds axiom-free at this toolchain, but a toolchain bump that changes `countP`'s implementation would break it. The statement is right and need not change.
   - **Optional fix:** a local `count` recursion lemma stated on `List.count` itself, if one can be had without `propext`. Otherwise leave it, and note the dependency in the install notes.

4. **Install, not a Lean fault: other, low.** `Becoming.TreeWeb` and `Becoming.WebSubcritical` are not yet in `check_becoming.py`'s core list or in the root `Becoming.lean`. The two landed records' `proof_bindings` must also bind `share_le_first_moment` to `TreeWeb.lean` (owner point 4). This is for the integrator's INSTALL.md.

Two cosmetic points, no fix needed: `TreeWeb` header line 14 is one over-long line, and `keptPaths_correlate` states its events with `let` binders. The statement is correct, but the lister will print the `let`s.

## Read 1's findings: how each was taken

1. **Duplicated `kept_correlate` body: taken otherwise, sound.** This is fix (b). `forward_reach_correlate` now keeps both halves of `ensemble_correlate` (l. 559–583), and `kept_correlate` gives only the first. Both halves are carried to `confs n` by six `code_mass` rewrites and `whole_closed`. The call now does work `kept_correlate` cannot.
2. **Both halves: taken as meant.** The complement inequality is `mass(!A) * mass(!B) ≤ mass(!A && !B) * whole p q n`, with the same normalisation.
3. **Forward events tied to the tree: taken as meant, and pushed further.**
   - `keptPathTo` (l. 442) is a tree-native Boolean: the link bits from the root down to `u`, read by `branchAt` on the configuration. `pathLength` (l. 435) counts the links on that path.
   - `forwardReach_iff` (l. 513) states, for `Full n t`, every vertex `u` and **every** step `m`: `forwardReach n u m (code t) = true ↔ pathLength n u ≤ m ∧ keptPathTo n t u = true`. So it also says reach comes no earlier than the path length. Both directions are sound. One runs by induction on `KeptReach` through `kept_reach`, `forwardUps_iff` and `path_at_edge`. The other runs by induction on `m` through `root_or_parent`.
   - `keptPathTo_forwardReach` (l. 551) is the Boolean equality at `m = pathLength n u`.
   - `keptPaths_correlate` (l. 587) is wholly in the tree's terms. Its events are `keptPathTo n t u` and `keptPathTo n t v` on `confs n` under `TreeThreshold.weight p q`, and their complements. It is normalised by `whole p q n`, and it holds for all `p`, `q`, `n`, `u`, `v`. The only outside type is the path type `Vertex n`.
4. **Each course once: taken as meant.** `code_count_once` states, for every `n` and every `w ∈ Typicality.courses (len n)`, `((confs n).map code).count w = 1`. Its proof calls `code_total` at the indicator of `w`, `total_map`, `mass_eq_total` and `mass_single` with `TypicalRuns.distinct_courses`. With `code_length` and `Typicality.mem_courses_iff` (every code is a course), this is the whole "each course exactly once" content. The header's "not proved" item is now only "a `List.Perm` statement", which is true.
5. **Header under-told: taken as meant.** The new header (l. 5–30) leads with the web, `joined_root`, `root_before`, `reached_web`, `whole_closed`, the fold, `reached_share_mono` and the correlations. I checked each sentence against the Lean, and none says more. "Each vertex has at most two incoming links" is `treeUps_degree`. "Each listed link has its own course position, which determines both endpoints" is `treeUps_edge`. "A vertex is reached by step m exactly when …" is `forwardReach_iff`, on full configurations as stated.
6. **Docstrings: taken as meant.** Every declaration in `TreeWeb` now has one. I checked `treeUps` (child `a` into parent `b` at position `i`; `0` and `len n + 1` at the root; shift `offset n d + 1`), `leaves`, `treeUps_degree` (links into a vertex, so in-degree) and `reach_root_step` against their Lean.

## The owner's conditions (OWNER-YES.md) and the coordinator's checklist

**Owner 1a, `WebSubcritical`'s independent read is ready first: met, by record.** `lanes/web/READ-2.md` gives the verdict "Ready." The overlay copy is byte-identical to `lanes/web/overlay/Becoming/WebSubcritical.lean` (`cmp`). I read only the statements the fold calls:
- `OneLink` (l. 176) is exactly the frozen shape.
- `exactly` (l. 185) is `s₀ b` at `0`, and `reached (n+1) && !reached n` after, where `reached` is `Law.orbit (keptThreshold (fun _ => 1) ups w) s₀`.
- `target_bound` (l. 452): `(deg : ∀ a, (ups a).length ≤ Δ) (one : OneLink ups) (s₀) : μ(p,q,N) (fun w => exactly ups w s₀ n b) * (p + q) ^ n ≤ (Δ * p) ^ n * (p + q) ^ N`.
- `event_mass_congr` (l. 97).

**Owner 1b, the fold is read by someone who did not write it: met.** That is this read.

**Owner 2, statements byte for byte: met in the overlay.** The cross-commit lister run is an install step.
- `share_le_first_moment`: the two statement lines (TreeWeb l. 665–666) equal stock TreeThreshold l. 497–498 by `diff`.
- `TreeThreshold.lean`: my own `diff` of stock against overlay shows three hunks and nothing else. They are the header (l. 27–33 and 67–72) and the removed lines 400–430 (`lines_pos`, `entry_le`, `reached_le_moment` with its docstring). The fourth hunk is the removed lines 494–500 (`share_le_first_moment` with its docstring). Every other statement and proof body is unchanged and in order. `treethreshold-statements.diff` agrees: exactly the four removals.
- `TreeSubcritical.lean`: `diff` shows only line 1, `import Becoming.TreeThreshold` → `import Becoming.TreeWeb`. `treesubcritical-statements.diff` is empty.

**Owner 3, the single-link premise discharged inside `TreeWeb`: met.** `share_le_first_moment (p q n : Nat)` has no premise. Its proof calls `WebSubcritical.target_bound p q (len n) n 2 (root n) (treeUps_degree n) (treeUps_oneLink n) (leaves n)`, after rewriting by `reached_web`, `whole_closed` and `← WebSubcritical.event_mass_congr p q (len n) (exactly_root n)`. The result is exactly the stock statement: `μ(p,q,len n)(exactly … n (root n)) * (p+q)^n ≤ (2*p)^n * (p+q)^(len n)`, with `whole p q n = (p+q)^len n`. `Δ = 2` is passed literally, and `treeUps_degree` gives `≤ 2`.

**`exactly_root` (l. 300): true as stated.**
- At `n = 0` both sides are `leaves 0 () = true` (`rfl`; the root is a leaf at depth 0).
- At `n + 1`, `exactly` unfolds to `reach (n+1) w (n+1) root && !reach (n+1) w n root`, and `root_before n (n+1) w` makes the second conjunct `true`.

`WebSubcritical.reached` and `TreeWeb.reach` are the same orbit.

**Owner 4, keep the fold a separate last commit: an install step, not checkable here.** The receipt finds `share_le_first_moment` elaborated in `Becoming.TreeWeb`: its audit counts 37 theorems, which is the 35 of fix 1 plus `exactly_root` and `share_le_first_moment`.

**Owner (section 2), what stays in `TreeThreshold`: met.**
- Exactly `share_le_first_moment`, `reached_le_moment`, `lines_pos` and `entry_le` are gone.
- `moment_closed`, `moment_succ`, `moment_step`, `twice_form`, `branch_moment`, `spread_lines`, `moment`, `lines` and `branchLines` stay, unchanged.
- I grepped `-w` across all `.lean` under the worktree's `lean/` folder (core, the Mathlib-side packages and `history/`). Nothing outside the removed chain calls `lines_pos`, `entry_le` or `reached_le_moment`. The only other `entry_le` is `Becoming.entry_le` in `Weighted.lean` (l. 547, 563, 581), a different declaration.
- No proof calls `moment_closed` now except its own induction (overlay l. 462). The header clause "no other proof calls this equality" is true.

**Owner (section 3), places in `TreeThreshold.lean`: met, with the wording points of findings 1 and 2.**
- The header bullet (l. 27–33) is rewritten. It states `moment_closed` exactly as proved, carries the clause that nothing else calls it, and has the pointer "The joined-mass bound `share_le_first_moment` now lives in `Becoming.TreeWeb` as the in-degree-two case of `Becoming.WebSubcritical.target_bound`".
- The old line 68 sentence ("by proof term through `ConditionalWeights.mass_le_of_entries` …") and the "recognition, not a proof" sentence are replaced by the paragraph on the proved coding. It does not tell the old route.
- The mention at old line 423 and the docstring at old line 495 went with their declarations.
- I grepped the overlay for `reached_le_moment`, `lines_pos`, `entry_le` and `mass_le_of_entries`: no hits remain.
- The "Tests" line (l. 75, first moment at depths 0 to 2) is still true: `Witness` keeps the moment checks (l. 883).

**Coordinator 4, `TreeSubcritical.lean`: met.** Only the import changed (byte `diff`). `subcritical_rate`'s call `share_le_first_moment p q n` (l. 136) is untouched and resolves, through `open TreeThreshold`, to `Becoming.TreeThreshold.share_le_first_moment` in `TreeWeb`. Its header (l. 3–14) names no removed declaration and stays true.

**Coordinator 5, imports and the ring rule: met.** I computed the transitive import closures with the overlay files in place.
- `TreeThreshold` has 74 core modules in its closure, none of them a tree or web-subcritical module.
- `WebSubcritical` has 76, none a tree module.
- `TreeWeb` has 92, including `TreeThreshold` and `WebSubcritical`.
- `TreeSubcritical` has 93, including `TreeThreshold`, `TreeWeb` and `WebSubcritical`.
- There is no cycle, and no module in any closure is in `INSTANCES` or `APPLICATIONS`.

**Coordinator 6, the receipt: met.**
- `unclean: []` and `build.err` is empty.
- `with_axioms: {}` for all four modules.
- `TreeThreshold` has 74 theorems and 92 declarations. Against the landed 78 and 96, that is four theorems removed, consistent with the diff.
- `TreeWeb` has 37 and 59, `TreeSubcritical` 7 and 7, `WebSubcritical` 43 and 57.
- The overlay `TreeWeb.lean` sha256 is `69985757…d536`, as stated.

**Owner 5, which web: the tree is a case of `WebEnsembles`'s own notion.**
- `treeUps n : Vertex n → List (Vertex n × Nat)` is `WebEnsembles`'s `ups` shape (`WebSubcritical.Web` is only an `abbrev` for it).
- `TreeWeb.reach` is `Law.orbit (WebEnsembles.keptThreshold (fun _ => 1) (treeUps n) w) (leaves n)`.
- `forwardReach_iff` runs through `WebEnsembles.kept_reach` and `KeptReach`.

So the joins to `WebEnsembles` are by proof term:
- `joined_root`, on `keptThreshold`'s orbit;
- `reached_share_mono` through `kept_share_mono`;
- `forward_reach_correlate` and `keptPaths_correlate` through `ensemble_correlate`.

What is new in `WebSubcritical` is the predicate `OneLink` and the event `exactly`. Both are defined on that same web and that same orbit, so the fold onto `target_bound` is a law of the `WebEnsembles` web, not of a separate notion. `kept_connected` is not used: the tree's events are reach at fixed steps, not connection by any length.

## Read and found sound as stated

- **`TreeWeb`, all statements.** First the stage-1 ones (sound in read 1 and unchanged except as listed): `code_length`, `code_weight`, `total_blocks`, `code_total`, `code_mass`, `treeUps_degree`, `edgeAt_block`, `block_lt`, `treeUps_edge`, `treeUps_oneLink`, `count_mapped`, `reach_inside`, `threshold_pair`, `reach_root_step`, `entry_drop`, `reach_inside_drop`, `root_before`, `entry_append_left`, `entry_append_right`, `joined_root` (now through `branch_entry`), `reached_web`, `whole_closed`, `reached_share_mono`, `mem_vertices`, `forwardUps_iff`. Then the new ones: `exactly_root`, `branch_entry`, `root_path`, `root_or_parent`, `path_at_edge`, `forwardReach_iff`, `keptPathTo_forwardReach`, `forward_reach_correlate` (both halves), `keptPaths_correlate`, `code_count_once`, `coding_small`, and `TreeThreshold.share_le_first_moment` in its reopened namespace, together with the definitions `branchAt`, `pathLength` and `keptPathTo`.
- **`TreeThreshold.lean` (overlay).** Every remaining statement and proof is byte-identical to the stock. The new header sentences are true, apart from the wording of findings 1 and 2.
- **`TreeSubcritical.lean` (overlay).** It is identical to the stock except for its import.

## Not read

- `WebSubcritical.lean` beyond the four statements the fold calls (`OneLink`, `exactly`, `target_bound`, `event_mass_congr`), as instructed. I did not read the proof of `target_bound`.
- The records, `becoming/README.md`, `05-COLLECTIVES.md` and the generated pages that the owner lists for install. No INSTALL.md exists yet to check against.
- `FIX-1.md`'s builder logs (`cx-run-fix1.out`, `cx-run-2.out`).
- The proof internals of the stock lemmas the new proofs call (`kept_reach`, `mass_single`, `TypicalRuns.distinct_courses`, `total_map`). I read their statements, or relied on the build.

## Final confirm: `code_listing`, the header wordings, and the two placed states

*AI-written, 30 November 2026, by the same Opus reader. It built nothing and changed no file but this one.*

Verdict: **ready.** `code_listing` is true as stated and its proof is sound. `code_count_once` now follows from it. Every header sentence in both placed states is true of its file. The fold state differs from the payload state by exactly the `TreeWeb` header sentence and the final block. The statement lines of `share_le_first_moment` are byte-identical to the stock. There is one optional wording point (item 1) and nothing to fix.

Files read, under `W/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/`, sha256:

| File | State | sha256 |
|---|---|---|
| `TreeWeb.lean` | fold (working tree) | `b2bde838588846f432f433029f22b93a9f26b1f61105f0616ec834ecc5b37841` |
| `TreeThreshold.lean` | fold (working tree) | `ac1e02c4ee855f2f4ca45fb8eb492ef5876a96490474b34ce804bd73a04f42d0` |
| `TreeSubcritical.lean` | fold (working tree) | `f16afcd88e9bfee5d66327d211c8003f7203a1406ea0efb3437e0c4a3df91958` |
| `TreeWeb.lean` | payload, `1ea721a423` | `270a3d293bba140121fe2981a8c3e633aad6ed4ae8a0b21731d4d1279aa57a6e` |
| `TreeThreshold.lean` | payload, `1ea721a423` | `0ba27edc366a38124fef37e1f5e1bf6ec91e420df235debeee19136540e6ded9` |
| `TreeSubcritical.lean` | payload, `1ea721a423` | `61615fb987491e1ce8f5159d142fb1e1c385d969ac8685c8c2e0f4ccb4dfc842` (as at `1f98e8cbd6`) |
| `TreeThreshold.lean` | stock, `1f98e8cbd6` | `b9c99ed60d5e7fb1a9ae51fdcd7642ff1798826a4e4f686b91769ddf9a979acf` |

**1. `TreeWeb.code_listing` (fold l. 611): sound.**
- **What the statement gives.** `TypicalRuns.Listing M l` is defined as `Distinct l ∧ ∀ x, x ∈ l ↔ M x` (TypicalRuns.lean l. 51–52). So the statement gives two things: `(confs n).map code` is `Distinct`, and its members are exactly the courses of `len n` steps.
- **The proof's logic.**
  - `copy w` says that, for the point mass `dirac w`, the codes and the courses have equal total mass. It comes from `code_total n (dirac w)` through `mass_eq_total` and `total_map`.
  - Distinctness: `Situations.occ codes w` equals the courses' `dirac w` mass (`mass_eq_sum` with `copy`). If it were at least 2, then `mem_of_mass_dirac_pos` puts `w` among the courses, and `SurvivingDraws.mass_dirac_at` with `TypicalRuns.distinct_courses` makes that mass exactly 1, a contradiction. So every `occ` is at most 1, and `SituationTraces.distinct_of_occ` gives `Distinct`.
  - Membership, both ways: one side's `dirac w` mass is positive (`mass_dirac_pos`), so by `copy` the other side's is too, and `mem_of_mass_dirac_pos` gives membership.
  - The argument is correct and uses no premise beyond the definitions.
- **`code_count_once` now derives from it.** Its last step is `mass_single (fun _ => 1) w (code_listing n).1 (((code_listing n).2 w).mpr mem)` (l. 674). Only the conversion to `List.count` still unfolds `List.countP.go`, and its docstring now says so.
- **Is "every course of that length is the code of exactly one configuration of depth n" a fair telling?** Yes, as one step from the statement; no separate theorem is needed for it.
  - Existence: membership in `(confs n).map code` means some `t ∈ confs n` has `code t = w`.
  - Uniqueness: two different configurations in `confs n` with one code would put that code twice in the mapped list, against `Distinct`. That the mapped list is `Distinct` already forces `code` to be one to one on the members of `confs n`; it does not need `distinct_confs` as well.
  - No injectivity lemma is stated in the module. **Optional:** where the telling says "exactly one configuration", mark it as following from `code_listing` in one step, or add the two-line lemma. As written, the header ("Each course of length `len n` occurs once among the depth-n codes") and the `TreeThreshold` paragraph ("occurs once") say only what is proved.

**2. `TreeThreshold.lean`, fold state, the two header passages: each sentence true.**
- The bullet "Below: a first-moment count" (l. 27–34):
  - `moment_closed` is stated exactly as proved (l. 460).
  - "no proof outside its own induction calls it now" is true. I ran `grep -rnw` over every `.lean` under the worktree's `lean/`: the only uses are its own induction (l. 465) and the header.
  - The pointer to `Becoming.TreeWeb`, as the in-degree-two case of `WebSubcritical.target_bound`, is true.
  - "For all `p, q, n` … at most `(2p/(p+q))^n` in the cross-multiplied sense" is true and drops no premise.
  - "falls geometrically where `p < q`" is true, since `2p < p + q` exactly when `p < q`.
  - "There, with `c + p = q`, `subcritical_rate` bounds … below by `(2q+p)c/(2q²)` times that rate" matches `subcritical_rate`'s premises `below : p < q` and `gap : c + p = q`.
- The paragraph on the coding (l. 68–76): each sentence matches its named theorem, with that theorem's premises. They are `code_count_once`, `joined_root` ("full depth-`n` configuration"), `code_mass`, `reached_share_mono` with `kept_share_mono`, and `keptPaths_correlate` with `ensemble_correlate`. None of these sentences tells the old route.
- Compared with the stock (`1f98e8cbd6`), the fold state differs in four hunks only: header l. 27–33, header l. 67–72, the removed lines 400–430 (`lines_pos`, `entry_le`, `reached_le_moment`) and the removed lines 493–499 (`share_le_first_moment`).

**3. `TreeWeb.lean`, fold state, the header sentence the assembly added: true.**
- "its first-arrival event at distance n is root reach at step n (`exactly_root`)" is true. `exactly_root` states `WebSubcritical.exactly (treeUps n) w (leaves n) n (root n) = reach n w n (root n)`.
- "`treeUps_degree` and `treeUps_oneLink` give its two premises" is true. They are passed as `deg` and `one` in the final proof.
- "The module ends by declaring that bound as `Becoming.TreeThreshold.share_le_first_moment`, in that namespace, reopened" is true (l. 687–699).
- Against the lane's overlay `TreeWeb.lean` (`b86348aa…`, the bytes of the last build), the only difference is this header sentence. Against the overlay `TreeThreshold.lean`, the only difference is the clause on `moment_closed`. Both are comment-only, so the build receipt carries over in substance; the bytes themselves were not built.

**4. `TreeWeb.lean` at the payload state `1ea721a423`: every header sentence true, and the diff is exactly as described.**
- `diff` of payload against fold shows exactly two hunks: the header sentence (payload l. 16–20 against fold l. 16–21), and the final block that reopens `namespace Becoming.TreeThreshold` with `share_le_first_moment` (fold l. 685–699).
- At the payload there is no reopened namespace. "The first-arrival event … at the root at distance n is root reach at step n (`exactly_root`)" is true, and `exactly_root` is present.
- "the premises of `WebSubcritical.target_bound` hold on the tree (`treeUps_degree`, `treeUps_oneLink`)" is true. `treeUps_oneLink`'s statement is `OneLink (treeUps n)` written out.
- "no theorem here states that instance" is true at that commit.
- "`TreeThreshold`'s own first-moment bound is not derived from it here" is true. At `1ea721a423`, `TreeThreshold.lean` still declares `share_le_first_moment` with its old proof, through `reached_le_moment` and `moment_closed`. Its only change from the stock is the header paragraph on the coding, and the old "Below" bullet, still true there, is unchanged.
- At the payload, `TreeSubcritical.lean` is byte-identical to the stock. In the working tree, only its import line differs.

**5. `share_le_first_moment`'s statement lines: byte-identical.** Fold `TreeWeb.lean` l. 689–690 equal stock `TreeThreshold.lean` at `1f98e8cbd6` l. 497–498 (checked with `diff`):
`theorem share_le_first_moment (p q n : Nat) :`
`    reached p q n * (p + q) ^ n ≤ (2 * p) ^ n * whole p q n :=`

**Cosmetic, no fix needed:** two over-long comment lines, at `TreeWeb` header l. 14 and `TreeThreshold` header l. 29.

## Read of the whole-claim statements of the two landed records

*AI-written, 30 November 2026, by the lane's Opus reader, who did not write these edits. Read against `lanes/tree/landed-record-edits.json` (24 edits), the implementer's `lanes/tree/FULL-CLAIMS.md`, the records in the worktree, and the fold-state Lean there: `TreeThreshold.lean` `ac1e02c4…`, `TreeSubcritical.lean` `f16afcd8…`, `TreeWeb.lean` `b2bde838…`. Nothing built; no file changed but this one.*

Verdict: **ready after two small fixes (findings 1 and 2); findings 3 to 5 are optional.** Every premise of every law in both new statements is present and matches the Lean binders. "Exactly" and "equivalent" are used only for `floor_iff`, `persists_iff_mean_above_one` and the listing (`mem_confs` with `full_of_mem`). I recomputed every witness value. Every `old` equals the record's current value in the worktree (checked by script). Each field is edited once. No edit moves an existing pin. Both next steps are still open.

### Checked and sound

- **Floor record, new statement (edit 14), clause by clause against the Lean:**
  - The positive floor exactly when `q < p`, under `0 < p + q`, with the floor written out as `∃ a b, 0 < a ∧ ∀ n, a·T ≤ b·S`: `floor_iff {p q} (pos : 0 < p + q)`, an iff. ✓
  - `Tₙ > 0` under `D > 0`: `whole_pos (pos : 0 < p + q)`. ✓
  - "equivalent to D < p+p": `persists_iff_mean_above_one`, an iff under the same `pos`, which the sentence carries over from the one before it. ✓
  - `b·S(4b) < a·T(4b)` for every natural `a > 0` and `b`, under `p ≤ q` and `D > 0`: `share_falls (le) (pos) (a b) (ha)`. ✓
  - The listing holds every full tree of depth n exactly once and nothing else: `mem_confs`, `full_of_mem`, `distinct_confs`, for all `n` and no weight. ✓
  - The recursions, for all `p, q, n`:
    - `Sₙ+Uₙ = Tₙ` is `reached_add_cut`;
    - `Tₙ₊₁ = A²` is `whole_succ`;
    - `Uₙ₊₁ = H²` is `cut_succ`;
    - `Sₙ₊₁ = (A+H)B` is `reached_succ_eq`;
    - `Sₙ₊₁+B² = 2AB` is `reached_succ`: `S' + pS·pS = pS·(2·(DT))`. ✓
  - Branch failures at depth `n+1`: `subtree_failures_independent`. ✓
  - `Sₙ₊₁Tₙ ≤ SₙTₙ₊₁` for all `p, q, n`: `share_nonrising`. ✓
  - `MₙDⁿ = (2p)ⁿTₙ`, `moment_closed`, and `SₙDⁿ ≤ (2p)ⁿTₙ`, `share_le_first_moment`, for all `p, q, n`. The latter holds at either stage. ✓
  - Under `c + q = p` with natural `c`, including `c = 0`: `share_floor (gap : c + q = p)` and `floor_limit (gap)`. ✓
  - `sq_gap {X Y D} (h : Y + D = X) : (X + D)·Y + D·D = X·X` is read as "(X+d)y+d²=X² for y+d=X", and at `X = p, Y = c, D = q` it gives `Dc + q² = p²`. ✓
  - The bounds `(n+4)Sₙ ≤ 4Tₙ` under `p ≤ q` (`share_le_four_over`) and `3Tₙ ≤ (n+3)Sₙ` under `q ≤ p` (`threshold_floor`); both at `p = q` for every `p`, zero included (`at_threshold (p n)`); equality at `p = q = 1, n = 1` (`Witness.three_sharp: 3·T₁ = (1+3)·S₁`). ✓
- **Witness values, recomputed through the recursions:**
  - `(T,S)` at depth 1: (4,3), (9,8), (9,5).
  - At depth 2: (64,39), (729,608), (729,245).
  - At depth 3: (16384,8463), (4782969,3840128), (4782969,1011605).
  - `U₂` = 25, 121, 484.
  - Moments (12,1296) and (6,324).

  All of these match `Witness.values_even`, `values_above`, `values_below`, `moments` and `depth_three_*`. Depths 0 to 2 are `decide` on the list, and depth 3 goes through `whole_succ` and `reached_succ_eq`. ✓
- **Floor record, laws and hypotheses:**
  - Edits 15–18 (laws 0, 1, 3, 6) and 19–20 (hypotheses 0, 2) state each theorem's binders as the Lean has them.
  - Hypothesis 0 gives `0 < p + q` only to `whole_pos`, `floor_iff`, `persists_iff_mean_above_one` and `share_falls`, and gives `p ≤ q` plus `a > 0` to `share_falls`. That is exact.
  - The unedited laws 4 and 5 already carry their premises.
- **Subcritical record, new statement (edit 21):**
  - The two-sided bound for every natural n under `p < q` and natural `c` with `c + p = q`, with both prefactor parts positive: `subcritical_rate {p q c} (below : p < q) (gap : c + p = q) (n)`. ✓
  - The upper inequality for all `p, q, n`. ✓
  - `(2p)ⁿ(KTₙ + pD·Sₙ) ≤ 2q²DⁿSₙ` and `K(2p)ⁿTₙ ≤ 2q²SₙDⁿ` under `c + p = q` alone: `lower_with_remainder (gap) (n)` and `first_moment_lower (gap) (n)`. ✓
  - The equality at depth 0 is `coefficients_add (gap) : (2q+p)c + p(p+q) = 2q²`, with `T₀ = S₀ = 1`. This is the law's own depth-zero step, not a separate theorem, as in the landed law. ✓
  - `weighted_step {t p c d W S f} (split : 2p + c = t) (balance : f + pS = 2(tW)) (floor : dW ≤ f)`, with its conclusion as stated. ✓
  - The witnesses: `K = 5, 2q² = 8` at (1,2) and `K = 14, 2q² = 18` at (1,3). ✓
  - Edit 22 (law 0): the specialisation `f = DTₙ + pUₙ + qTₙ` meets both premises. `f + pS = DT + p(U+S) + qT = 2DT`, and `(2q+p)T ≤ f` because `f = (2q+p)T + pU`. ✓
  - Edit 23 (hypothesis 1). ✓
- **Next steps, both still open after this row.**
  - Edit 8 (floor record): nothing in `TreeWeb.lean` or elsewhere in the worktree's Lean identifies `TreeThreshold.lines t` with kept chains on `code t`. `WebSubcritical.kept_chains_moment (p q N n) (cs) (pos) (valid …)` exists in the form the step needs: lists of `n` distinct positions below `N`.
  - Edit 24 (subcritical record): `D·S(n+1)·T(n) ≤ 2p·S(n)·T(n+1)` is exactly `S(n+1)Dⁿ⁺¹ / ((2p)ⁿ⁺¹T(n+1)) ≤ SₙDⁿ / ((2p)ⁿTₙ)`, cross-multiplied. No such theorem is in `TreeThreshold` or `TreeSubcritical`, whose `share_nonrising` is the weaker `S(n+1)T(n) ≤ S(n)T(n+1)`.
- **Validation scopes (edits 9 and 12).**
  - Each names its record's completed core binding: TR-30E, `20261130T092030.410040Z`; TR-30H, `20261130T122854.873128Z`. Both match the records' histories, and neither says a binding of the landed bytes is still owed.
  - Each says only that the train binds this row's change.
  - The figures match INSTALL.md "Checked":
    - nine core modules in each of `payload-scratch-build.json` and `fold-scratch-build.json`;
    - `unclean` empty and every axiom report empty;
    - `TreeThreshold` 78/96 at the payload and 74/92 with the fold;
    - `TreeWeb` 38/60 with the fold;
    - `TreeSubcritical` 7/7 at both stages;
    - `env-audit.log`: six `injEq` constants on `propext`, five in `SchemeUniversal` and one in `TreeThreshold`.

### Findings

1. **Edit 4 (new `TreeWeb.lean` reference on the floor record): pin at the wrong bytes. Medium.** Its `sha256` is `b86348aa…`, the lane overlay's bytes from before the assembly reworded the header. The placed fold file is `b2bde838588846f432f433029f22b93a9f26b1f61105f0616ec834ecc5b37841`. Edit 4 adds a new reference and moves no existing pin, so it breaks no rule. But as written the record would be installed with a pin that matches no placed bytes. **Fix:** set it to `b2bde838…`. The same applies to my tree record draft's `references[0].sha256`, which I flagged in `FULL-CLAIMS-NEW.md`.
2. **Selection without the fold: FULL-CLAIMS.md contradicts itself. Low, but it matters for the install.** It says new edits 14–24 "hold at either stage". It also says that without the fold `INSTALL.md`'s selection (edits 7 and 8 only) is unchanged. Both cannot be meant.
   - Read against the Lean, edits 14–24 are true at the payload as well. At the payload `share_le_first_moment` still stands in `TreeThreshold`, so the statements stay true.
   - The answer to your question: **the two fold-free edits on the floor record are now numbered 7 and 8**, as before. **The whole-claim edits that stand without the fold are 14–20 (floor record) and 21–24 (subcritical record).**
   - What depends on the fold: edits 1–6 and 11. Edits 9, 10, 12 and 13 depend on it as worded, since they name `TreeWeb` as elaborating the bound, the counts with the fold, and the import change.
   - **Fix:** in FULL-CLAIMS.md and in the file's `what`, say that without the fold one applies 7, 8 and 14–24. Each record then needs a fold-free history note in place of 10 and 13, telling the whole-claim completion and not the move.
3. **Edits 9 and 12: a sentence about other files. Low.** "The row's Mathlib-side compilation (payload-mathlib.txt) used warnings as errors. The two new Mathlib-side files depend only on propext, Classical.choice and Quot.sound." The sentence is true, but neither record has a Mathlib-side source, so it says nothing of these records. **Fix:** drop both sentences from both scopes.
4. **Edit 21 (subcritical statement): letters rebound. Low.** "The one-step inequality holds for any natural t,p,c,d,W,S,f satisfying …" reuses `p` and `c`, which the statement has already fixed. The Lean's `weighted_step` takes its own implicit `{t p c d W S f}`, so the sentence is right. Read in place, though, it seems to constrain the record's `p` and `c`. **Fix:** write "For any naturals t, p, c, d, W, S, f (letters independent of the above) satisfying …", or use other letters (e.g. t, r, e, d, W, Y, f).
5. **Edit 7 (floor record `does_not_show[4]`): wording. Low.** "Per-link weights and a floor for other webs containing the tree remain open here." The workflow's lint warns on the status in other words ("remains open"). **Fix:** "No weight for each link and no floor for other webs containing the tree is stated."

Minor, no fix needed: edit 14's "with equality in the second at depth zero" and edit 21's "At n=0 the stronger inequality is an equality" are each the law's depth-zero arithmetic (`sq_gap`, resp. `coefficients_add`), not a stated theorem. The landed laws already said so in the same way.

## Confirm of the fixes to the whole-claim edits

*AI-written, 30 November 2026, by the lane's Opus reader. Read against `lanes/tree/landed-record-edits.json` (24 numbered edits and `without_the_fold`), `lanes/tree/FULL-CLAIMS.md`, the study-folder copy under the worktree (`_process/research/…/mp6-second-wave-2026-11-30/lanes/tree/landed-record-edits.json`), the records in the worktree, and the payload state at commit `874588ab7e`. Nothing built; no file changed but this one.*

Verdict: **ready.** All five findings are taken, and nothing else in the edits changed. One thing to know: edit 4's pin is `b2bde838…` only in the study-folder copy, while the lane folder's copy still has `b86348aa…`. Install from the study-folder copy, or from the lane copy after the assembly's re-pin.

1. **Finding 2 (selection without the fold): taken, and consistent.**
   - The file's `what`, `without_the_fold.numbered_edits` and FULL-CLAIMS.md line 49 all say the same thing. With the fold, apply edits 1–24. Without it, apply 7, 8 and 14–24, plus the four alternatives. Edits 1–6 and 11 depend on the fold, and the wording of 9, 10, 12 and 13 does too.
   - The payload at `874588ab7e` has the same bytes I read in the final confirm (`TreeWeb.lean` `270a3d29…`, `TreeThreshold.lean` `0ba27edc…`, `TreeSubcritical.lean` `61615fb9…`):
     - `TreeThreshold` has 78 theorems, `reached_le_moment` (l. 431) and `share_le_first_moment` (l. 502);
     - `TreeSubcritical` imports `Becoming.TreeThreshold`;
     - `TreeWeb` has no `share_le_first_moment`.
   - All four alternatives are true at that state, and none tells the move:
     - instead of 9: `payload-scratch-build.json`, nine modules, `unclean` and axiom reports empty, `TreeThreshold` 78/96, the first-moment inequality proved in `TreeThreshold`, my read of the placed payload, the train still to bind. True.
     - instead of 10: the whole-claim completion and the payload's coding, with no word of a move. True.
     - instead of 12: `TreeSubcritical` importing `Becoming.TreeThreshold`, 7/7. True.
     - instead of 13: true, with no move.
   - Each alternative replacing a field carries an `old` equal to the worktree record's current value.
   - At the payload the unapplied edit 1 leaves laws[2] with `S n ≤ M n` (`reached_le_moment`), which is true there.
2. **Finding 3: taken.** Edits 9 and 12 no longer have the two Mathlib-side sentences. The rest of each scope is as I read it.
3. **Finding 4: taken, exact.** Edit 21 now says "For arbitrary natural t, r, e, d, W, Y and f with 2r+e=t, f+rY=2tW and dW ≤ f, … 2·(d·e·(tW)² + r·t·f·(rY)) ≤ (d·e·W + r·t·Y)·(tf)". That is `weighted_step {t p c d W S f} (split : 2 * p + c = t) (balance : f + p * S = 2 * (t * W)) (floor : d * W ≤ f)` with `p ↦ r`, `c ↦ e`, `S ↦ Y`, conclusion term for term.
4. **Finding 5: taken.** Edit 7 now ends "No weight for each link and no floor for other webs containing the tree is stated."
5. **Nothing else changed.**
   - The statement of edit 14 is word for word the one I read. The statement of edit 21 differs only in the one-step sentence.
   - Edits 1–3, 5, 6, 8, 10, 11, 13, 15–20 and 22–24 begin as I read them. I compared each against the text I read, not by a stored copy.
   - The lane-folder file and the study-folder copy agree in every edit except edit 4's `new.sha256`, and in `what`, `apply_after` and `without_the_fold`.
   - Every `old`, in the numbered edits and the alternatives, equals the record's current value in the worktree in both copies, checked by script.
   - No edit replaces an existing `sha256`. Edit 4 appends a new reference, pinned in the study-folder copy to the placed fold `TreeWeb.lean`, `b2bde838588846f432f433029f22b93a9f26b1f61105f0616ec834ecc5b37841`.
