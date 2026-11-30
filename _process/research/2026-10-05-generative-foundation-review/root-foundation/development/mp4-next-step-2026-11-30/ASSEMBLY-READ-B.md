# Row MP4: the read of the assembly, reader B (the study folder)

*AI-written, 30 November 2026. An Opus reader who wrote none of the payload, briefed to check the row's page, the hand-over, the record drafts and the crosswalk edits against the Lean and the branch. Saved as returned; the confirm read follows the first report. Paths under `tmp/` are the round's working folder, which is not in the repository.*

I found 2 FALSE, 5 OVERSTATED, 13 UNCLEAR and 3 STALE. Neither README.md nor INSTALL.md is ready for the integrator yet; both need sentence-level fixes, not a rework. Each finding below gives the file, the sentence as written, what the Lean or the branch states, and a replacement. I ran no builds, no `lake` and no tests, and edited nothing in the repository. My helper outputs are in `tmp/mp-round3-2026-11-30/assembly/read-B/`: statement lists for every module, `check_drafts.py` → `drafts-check.txt`, `check_homes.py` → `homes-check.txt`, `circle-base.txt`, `circle-mine.diff` and `corr-head.json`.

## Findings

### FALSE

**F1. README, "The result in one paragraph"**
- **As written:** "Two set a general law under stock ones (Green's identity under the potential, the path law, the circle obstruction, the fixed point and the exact-potential law for games; a Kraft-type count under the limit of a certifier)."
- **What the Lean states:** the Green half holds by proof term. The Kraft half does not. `kraft_of_injective_overhead` is called only by `DescriptionPairing.no_constant_index_allowance`. No stock module imports `DescriptionPairing`; the only importers are the root `Becoming` and the new `KolmogorovPairing`. The stock `chaitin_limit` and `silent_where_room` call no Kraft count. `prefix_free_reads` goes the other way: the new law calls the stock `kraft_reads`.
- **Replacement:** "One set a general law under stock ones by proof term: Green's identity under the potential, the path law, the circle obstruction, the nearly fixed point and the exact-potential law for games. The pairing lane proved a Kraft-type count for every pairing that is one to one in both arguments, and from it that no such pairing has overhead `size e + c` for a constant `c`; the stock certifier limit does not call it."

**F2. INSTALL, step 4, homes table, row "pair (3)"**
- **As written:** "one line edit in row MP2's core paragraph"
- **What the branch states:** `lanes/pair/HOME-draft.txt` gives two line edits:
  - one in the core paragraph: old "and the bound under `word'` four times the certifier's size plus three, not its size plus a constant.";
  - one in row MP2's periphery paragraph at `#r-partial-recursive-codes-have-a-universal-member-with-logarithmic-overhead`: old "the core's two words are such pairings".
  
  Both old strings occur exactly once in 03 at HEAD.
- **Replacement:** "two line edits: one in row MP2's core paragraph, one in its periphery paragraph"

### OVERSTATED

**O1. README §5, first bullet**
- **As written:** "With `d x x = 0`, a configuration returns by strict chains at every positive resolution exactly when it returns under the law (`chain_recurrent_iff_returns`)."
- **What the Lean states:** `chain_recurrent_iff_returns (diag) {ε} (iso : Isolates M d ε) (x)`. It needs an isolating resolution, so the scale must have a positive value. Without one, `ChainRecurrent` (∀ positive ε, …) holds vacuously at every point.
- **Replacement:** "Given also a positive value of the scale and `d x x = 0`, a configuration returns by strict chains at every positive resolution exactly when it returns under the law (`chain_recurrent_iff_returns`, at the isolating resolution `isolating_iff_positive` supplies)."

**O2. README §5, "The calibration"** (the same wording is in the new pointer paragraph of `ConleyResolution.lean`)
- **As written:** "Row MP2 left open whether a decision of mutual reach as a proposition suffices for a separating reading. Over all listed types, it does exactly where two-valued unique choice holds on them (`separation_iff_bool_choice`)."
- **What the Lean states:** `separation_iff_bool_choice : ListedSeparation.{u} ↔ ListedBoolChoice.{u}`. `ListedSeparation` quantifies over every equivalence `R` with `∀ x y, R x y ∨ ¬ R x y`, on every listed type in universe `u`. It says nothing about mutual reach alone. Choice gives separation for mutual reach as a case, but nothing shows that separation for mutual-reach relations alone gives choice. Both sides are single global principles, not something that holds type by type ("on them").
- **Replacement:** "Over all listed types in a universe, separating every equivalence decided as a proposition (mutual reach among them) is equivalent to two-valued unique choice on those types (`separation_iff_bool_choice`). Both are principles over the whole universe; the converse for mutual reach alone is not shown."

**O3. README, result paragraph ("Brouwer's fixed point in the plane") and §7 ("This is Brouwer's theorem in the plane")**
- **What the Lean states:** `brouwer_square` covers the unit square and `brouwer_rectangle` covers nonempty closed rectangles. Nothing transfers this to the disk or to a general compact convex set. (Not found in the pinned Mathlib: any Brouwer fixed-point theorem; only Brouwer algebras.)
- **Replacement:** "Brouwer's fixed point for the unit square and every nonempty closed rectangle, classical, on the three standard axioms; the passage to the disk or any compact convex set in the plane is not taken."

**O4. INSTALL, "Checked", Mathlib side**
- **As written:** "the four new files, and `Representation/PerronGap.lean` and `KolmogorovCodes.lean` again … compile with warnings as errors … and depend on the three standard axioms only."
- **What the receipt states:** `payload-mathlib.txt` prints axioms only for `PerronPrimitive`, `LinearInternalModel`, `KolmogorovPairing` and `PlaneFixedPoint`. `PerronGap`, `KolmogorovCodes` and `Perron` appear only with `exit 0`.
- **Replacement:** "… compile with warnings as errors; the four new files depend on the three standard axioms only (PerronGap and KolmogorovCodes were compiled again, not re-audited)."

**O5. INSTALL, "Later pieces", first bullet**
- **As written:** "`GridSperner` proves both stock statements from it again (`flat_boundary_walk`, `flat_forward_sides`)."
- **What the Lean states:** only `flat_boundary_walk` goes through `boundary_cell_sum`, which needs `3 ≤ n`. `flat_forward_sides` is `CircleAggregation.flat_square_sides` with rewrites, at any cycle size. So `boundary_cell_sum` is not a law under `sides_same_of_flat` for `n < 3`.
- **Replacement:** "`boundary_cell_sum` is the general law under the stock's `boundary_turns_zero_of_flat`, which `GridSperner` proves again from it (`flat_boundary_walk`). `sides_same_of_flat` is proved again from `CircleAggregation.flat_square_sides` (`flat_forward_sides`)."

**Also, about the INSTALL sentence on pointers:** "now say what the new modules prove … with the premises" is not true of the `ConleyResolution` pointer. It cites `listed_complete` with "a decided total order on the scale and `d x y ≤ 0 → x = y`" and drops the zero diagonal and the positive value that `listed_complete` takes as `diag` and `positive`. That pointer is module text, so it is reader A's to fix, but the INSTALL sentence should not vouch for it until then.

### UNCLEAR

- **U1. README §1, "Why the list":** "every single-valued reading of an orbit extend to a function on all states". `OrbitExtension` ranges only over state types with decidable equality (`∀ {T E} [DecidableEq T]`). Add "on any state type with decided equality".
- **U2. README §1, "One regulator, two worlds":** "held at one value from a common regulator start". `both_worlds_return_from_common_start` also takes `sensed : x.sensory = y.sensory`. Replace with "from common regulator parts and a common sensed value at the start".
- **U3. README §2:** "That witness is the shift on output sequences, which is infinite-dimensional unless the output space is zero." This is unmarked and not in the Lean; the module marks it as argued in a docstring. Write "… (infinite-dimensional unless the output space is zero; argued, not proved)".
- **U4. README §2, last bullet:** "cannot be generated by any one-dimensional controller from a nonzero start". In `rotation_not_generated_in_dimension_one` the nonzero start is the exosystem's (`hw : w ≠ 0`); the controller start `z` is arbitrary. Write "A quarter turn of the plane, started at a nonzero point and observed through one coordinate, cannot be generated by any one-dimensional controller from any start."
- **U5. README §5, first bullet:** "a decided total order on the scale". The Lean needs only a total preorder with decidable `≤` (`total`, `compareLe`). The `TotalOrder` structure with antisymmetry is used only by `listed_resolution`. Write "total preorder".
- **U6. README §6:** "For any edge labels on any rectangle of the grid". `green_identity` is stated for the `w × k` rectangle with its corner at the origin, with difference-pair labels; other rectangles follow only by shifting the labels. Write "on any `w × k` rectangle of the grid (corner at the origin)".
- **U7. README "How to check":** "with the stock modules this payload edits and their importers, thirteen in all". The edited root `Becoming` and the periphery importers (`KolmogorovCodes`, `PlaneFixedPoint`) are not in it. Also, the receipt's `ran` list shows nine of the thirteen were restored from the shared cache, not recompiled. Say "the core modules this payload edits and their core importers other than the root, built or restored from cache".
- **U8. README "What stays unproved", internal model:** "a finite-dimensional witness for the linear converse". `observation_wall` is a finite-dimensional witness for one instance. Write "in general (`observation_wall` is one instance)".
- **U9. README "How it was made" and INSTALL "Checked":** "a fix pass … and a confirm read … Each lane's `READ-*.md` files hold the reads". Lanes brouwer2 and tree2 have only `READ-1.md`. brouwer2's confirm read is in `lanes/brouwer2/RECORDS-RETURN.md`. For tree2 I found no separate confirm read: `READ-1` was "ready", and the docstring fix was taken in the records pass. Say so.
- **U10. INSTALL step 4, last paragraph:** "Two home drafts also give edits to landed records … lane green's to … `sperner-on-a-line` … and lane brouwer2's two optional ones." Lane green drafts three record edits:
  - `sperner-on-a-line` `does_not_show[0]`;
  - `a-grid-map-nearly-fixes-some-point` `next_delta` (old "The cube by induction on its faces, and Sperner on a triangulated triangle by the same winding.");
  - an optional related link on `near-aggregation-on-a-cycle`.
  
  Lane pair names one more, not drafted. Separately, green's edit and brouwer2's optional edit 2 both rewrite `sperner-on-a-line` `does_not_show[0]`. Once green's lands, brouwer2's old string no longer exists. INSTALL should list all of these and say which wins.
- **U11. INSTALL step 3, "Order":** `lanes/green/HOME-draft.txt` says to insert the dependency on `a-grid-rectangle-rim-…` into `record-draft-2.json` before installing. It is already there as the first dependency, word for word. Following the home draft literally would duplicate it; INSTALL should say it is already in.
- **U12. Record drafts, `validation_scope`:**
  - **`lanes/green/record-draft-2.json`:** "It reports no unclean modules and empty axiom reports for all five modules". "It" reads as the joint build, which covers thirteen; the five are the lane's `build.json`. Write: "Both report no unclean module and empty axiom reports; the joint build covers thirteen modules, among them GridSperner (38 declarations, 23 theorems)."
  - **`lanes/pair/record-draft-3.json`:** "Exit 0, no warnings; mathlib.log lists …". `mathlib.log` holds only the four axiom lines. The exit code, the warnings and the compile against the payload's core are in `payload-mathlib.txt`, which this draft does not cite (lin and perron2 do). Add: "The row's payload compile of the bytes hashed here (payload-mathlib.txt) exited 0, warnings as errors, with the same three axioms."
  - **`lanes/pair/record-draft.json` and `record-draft-2.json`:** "the lane's scratch build of these bytes over the core". The lane build was over the core before `DescriptionComplexity`, which these drafts reference and pin, gained its pointer. Cite `payload-scratch-build.json`, as the conley2, green and tree2 drafts do.
- **U13. `lanes/brouwer2/record-draft.json`, `validation_scope`:** "These bytes compiled … over the core's scratch build of GridFixedPoint, whose source is the referenced bytes … the module audit counts 20 theorem declarations". The count of 20 (13 stated, 4 projections, 3 equations) is right against `lanes/brouwer2/build.log`. But that log has no hash and predates the `GridFixedPoint` pointer; the compile over the referenced (payload) `GridFixedPoint` bytes is the one in `payload-mathlib.txt`, which reports `constants 40`. Name both receipts. (The lane's `PlaneFixedPoint.lean` is byte-identical to the payload's: sha256 `8b09f863…`.)

### STALE

- **S1. `lanes/brouwer2/record-draft.json`, `validation_scope`:** "no periphery checker covers the file yet". `fixed-point/check_plane_fixed_point.py` and its manifest entry are now on the branch. Write "its periphery checker is on the branch and has not yet run; no receipt yet".
- **S2. `lanes/tree2/crosswalk-edits.json`, edit 1 `new`:** "A chance of surviving is stated in one case only, the binary tree …". The landed record `mean-and-typical-growth-on-a-course` states survival shares (for example "all-in survival share 2/3 over two steps", and all-in survival on courses of weight pⁿ). The tree2 record's own `related` entry reads that record's `(p/(p+q))^n` as a survival share. Replace with "A chance of surviving is stated for the binary tree whose links are kept independently, as a share of weighted configurations: …" and drop "in one case only". The rest of the new text matches `subcritical_rate` and the MP2 tree record, though that record's `0 < p + q` premise is dropped.
- **S3. `lanes/brouwer2/HOME-draft.txt` and `lanes/conley2/crosswalk-edits.json` (`apply_after`):** brouwer2's draft gives line numbers at tip `dbfd5174a9`; HEAD is `68013e5032`. conley2 says to apply after row MP2's crosswalk edits, which are already at HEAD (`cx-dpc-attractor` has 4 targets, including `mutual-reach-told-apart-at-a-resolution`). Neither breaks anything: every old string still occurs exactly once. Both need a one-line refresh.

### Where README and a record tell the same theorem differently
- **Strict-chain recurrence (README §5):** the record `strict-chain-recurrence-is-return-on-listed-configurations` matches the Lean (it keeps the positive value); the README drops it (O1).
- **Separation and two-valued choice:** the record `separating-a-propositionally-decided-equivalence-is-two-valued-unique-choice` matches the Lean ("every propositionally decided equivalence"); the README says "mutual reach" (O2).
- **Brouwer:** the record `a-continuous-map-of-the-square-to-itself-fixes-some-point` matches the Lean (square and rectangles); the README says "in the plane" (O3).

The other ten tell the same content as the README; they differ only in which theorem they lead with.

## What I checked and found right

**README (B1).** Every theorem named in sections 1 to 8 exists with the premises the page gives, apart from the findings above. Specifically:
- the three imp2 walls;
- the held-iff with its reverse direction needing no standing premise;
- the LPO and LLPO variants;
- lin's transfer, divisibility, mode, closed-loop and wall statements;
- Perron's bound, existence and generalized line, and its three walls;
- `subcritical_rate` two-sided, with the first-moment upper side;
- Conley's `isolating_iff_positive`, `strict_code_eq_law`, `listed_complete` and `closed_line_wall`;
- `green_identity`, and `strip_same` as a call of `flat_rectangle_sides` with its statement unchanged. The chain `strip_same → potential_first → flat_iff_potential`, `path_potential → stair → obstruction`, `path_potential → boundary_same_of_flat` (GridFixedPoint), and `Equilibria.exact_of_flat` through `flat_iff_potential.mp` is all verified;
- `boundary_cell_sum`, `square_winding`, `triangle_sperner` and both triangle walls;
- Poincaré–Miranda, `left_side_needed`, the two Brouwer theorems, and the call to `zero_or_sign_change_cell`;
- `word''_overhead`, the decoders, `chaitin_limit_word''` (threshold `H(s)+size(H(s))+1`), the Kraft count, `no_constant_index_allowance`, `kraft_of_prefix_free`, `prefix_free_reads` and `exists_universal_word''`.

Every count matches the files and the receipts: 27, 7, 18, 23 and 20 (total 95); 15 theorems and 22 declarations for CircleAggregation; 27, 9, 4 and 13 stated on the Mathlib side (total 53). "What stays unproved" agrees with the module headers; I found no listed item that is actually proved, only U8. "How it was made" matches the lane reads: imp2 dropped `alone`, lin's walls and its iff, pair's obstruction, and conley's stock code at zero.

**INSTALL (B2).**
- **Imports:** all five new modules import only core modules, and none of them imports an `INSTANCES` or `APPLICATIONS` module. No stock module but the root imports them. One gap: the INSTALL line on `PerronPrimitive` omits its `Mathlib.Algebra.Ring.GeomSum` import (low).
- **Registration:** the lakefile (two roots, two libs), `Becoming.lean`, the five `CORE` names, the five README rows and the Green clause, the four manifest entries with existing checker scripts, the 5 + 4 + 13 `regions.json` entries, and `lean-architecture.json` (two libs, four modules, description, counts untouched) all match.
- **The fold:** on HEAD the lister gives 163 declarations and on the payload 185. All 22 are added before `strip_same`, none removed, and the order is kept. This matches `circle-statements.diff`.
- **Receipts:** `payload-scratch-build.json` gives the 13 audits, with 121/163 becoming 136/185. `env-audit.log` shows only `injEq` constants on `propext`.
- **Records table:** every id, draft file, source and region matches the drafts and `regions.json`. Only the two dependencies INSTALL names are within the batch.
- **Homes:** every named anchor exists once in its chapter at HEAD. All 12 old strings occur exactly once: imp2, lin, green ×2, brouwer2, pair ×2, conley2 ×2, perron2 C1–C3.
- **Re-pointing:** complete. The landed records that pin changed files are `near-aggregation-on-a-cycle` and `a-grid-map-nearly-fixes-some-point` (CircleAggregation), plus row MP2's seven. No other landed record pins any changed path.
- **Repin constant:** `EXPECTED_FROZEN_CORE_BECOMING_TREE_AUDITED` exists, in `check_concern_emergence.py`.

**Record drafts (B3), all 13.**
- `canonical_source` and every reference path exist, and every sha256 equals the file's current bytes.
- Every cited declaration resolves to a declaration with that namespace in its reference file.
- Statements run 227–299 characters (limit 300) and validation scopes 382–578 (limit 600).
- Every dependency and related id exists, either landed or among the 13.
- Validation-scope counts match the receipts: brouwer2's 20 (13 + 4 + 3), lin's 27 + 2, perron2's nine, conley2's 18/27, imp2's 27/41, pair's 20/26, green's 136/185 and 23/38, tree2's 7/7.

**Crosswalk (B4).** Every `old` equals the value at HEAD:
- `cx-dpc-attractor` `reading.en`, with `targets` length 4;
- `cx-dpc-transcritical` `source_adds.en`.

conley2's `new` text and its new target match `listed_complete`, `closed_line_wall` and the landed record `falling-exactly-off-what-returns`, including its zero clause. The quoted phrase "the chain-recurrent set is the returning set" occurs in the conley2 home paragraph.

**Links (B5).** Every relative link in README.md and INSTALL.md resolves, including `README.md#what-stays-unproved`. The folder's contents match INSTALL's "This folder"; it also holds `RECORDS-RETURN.md` files it does not name.

## Verdicts
- **README.md:** not as it stands. Fix F1, O1, O2 and O3; U1–U9 are one-line wording changes.
- **INSTALL.md:** not as it stands. Fix F2, O4 and O5, list all record edits and the `sperner-on-a-line` collision (U10), and note that the green dependency is already in the draft (U11). The structural claims (registration, fold, counts, regions, re-pointing) are right.

---

## Confirm read (after the corrections)

*The reader was sent the list of corrections and asked to check each against the Lean and the branch.*

The corrections are nearly all right. Four sentences still need wording, and two of them are new errors the corrections introduced. Once those four are fixed, README.md and INSTALL.md can go to the integrator. As asked, I checked no sha256 pins and no `ran` lists, and edited nothing; I compared each corrected file against the copy I read before, then checked the changed sentences against the Lean.

## Still wrong

**R1. The tree2 sentence ("asked for no fix") contradicts itself.** It is in README "How it was made" and in INSTALL "Checked", first bullet.
- **As written (README):** "lane tree2's first read asked for no fix, and its one docstring fix was taken in the records pass". INSTALL says "lane tree2 has one read, which asked for no fix (its one docstring fix was taken in the records pass)".
- **What the branch states:** `lanes/tree2/READ-1.md` finding 1 is a docstring fix ("Fix: reword … or drop the sentence"), and its verdict reads "ready. Finding 1 is a one-line docstring fix that can go in at landing." `RECORDS-RETURN.md` says the reader compared the signatures and the changed area after the rewording.
- **Replacement (both files):** "lane tree2 has one read, which found it ready with one low docstring finding; that sentence was reworded and the changed area checked again in the records pass".

**R2. README §6 (new): "two proofs" of the flat square's rim law.**
- **As written:** "The flat square's rim law now has two proofs, neither a call of the other: the new `flat_square_sides`, from Green's identity, and the stock `GridFixedPoint.boundary_same_of_flat`, from the path law."
- **What the Lean states:** the stock proof now also rests on Green's identity. The chain is `boundary_same_of_flat` → `path_potential` → `potential_first` → `strip_same` → `flat_rectangle_sides` → `green_identity`. The bullet just before says the same thing. "Neither a call of the other" is literally true, but "from Green's identity" against "from the path law" reads as two independent proofs.
- **Replacement:** "The flat square's rim law now has two proofs, neither a call of the other: the new `flat_square_sides`, directly from Green's flat case, and the stock `GridFixedPoint.boundary_same_of_flat`, through the path law, which itself now rests on Green's identity through `strip_same`."

**R3. INSTALL "Later pieces", first bullet (new): the same point.**
- **As written:** "Three stock statements of `GridFixedPoint` now have a second proof from the new general laws, and neither proof is a call of the other … the stock proof goes through the path law, the new one through Green's identity."
- **What the Lean states:** all three stock proofs reach `green_identity` through the path law. `boundary_turns_zero_of_flat` calls `sides_same_of_flat`, which calls `boundary_same_of_flat`, which calls `path_potential`, which calls `strip_same`, which calls `flat_rectangle_sides`. The rest of the bullet is right: `flat_boundary_walk` goes through `boundary_cell_sum` with `3 ≤ n`, `flat_forward_sides` goes through `flat_square_sides` at any cycle size, and the note on the fold and the nearly fixed point holds.
- **Replacement:** add after the first sentence: "(The stock proofs also rest on Green's identity, through `strip_same` under the path law; the new ones reach it without the path law.)" Then end the `boundary_same_of_flat` sentence with: "the stock proof goes through the path law, the new one directly through Green's flat case."

**R4. README "How it was made" (last sentence) and INSTALL "Checked": the rebuild is told as done.**
- **As written:** "the build was run again on the corrected bytes" and "the builds below were run again after the corrections".
- **What the branch states:** the rebuild is still running, so these are true only once it ends and `payload-scratch-build.json` and `payload-mathlib.txt` are re-copied. I took that as given, as you asked. Hold both pages until then, and copy `ASSEMBLY-READ-A.md` and `ASSEMBLY-READ-B.md` into SF, or the two new links break. Both files exist in the assembly folder.

## Right as it stands

**README.md**
- **F1:** right. The Green half is told by proof term, and the Kraft count is told separately, with the stock limit noted as not calling it.
- **O3:** right in the result paragraph, §7 and "What stays unproved". The square and nonempty closed rectangles are named, and the disk and compact convex sets are left out.
- **O1, U5:** right. §5 now says total preorder, "Given such a resolution and `d x x = 0`", and states the vacuous case. "Under the same premises" holds for `strict_code_eq_law` and `listed_complete`.
- **O2:** right. The calibration is now an equivalence of two principles over the whole universe; "choice suffices for mutual reach" is correct as a case of `separation_of_choice`, and the converse for mutual reach alone is said to be not shown.
- **U1, U2:** right. The decided-equality state types and `sensed : x.sensory = y.sensory` are now in the text.
- **U3:** right. The sentence is marked as argued, and `observation_wall` is correctly a scalar witness for one exosystem.
- **U4, U6, U7, U8:** right.
- **§8 "one to one on pairs":** right; it matches `inj` in `kraft_of_injective_overhead`.
- **U9 (brouwer2 part):** right.
- **Assembly-read counts:** right. "three false and eight overstated" equals my 2 FALSE + 5 OVERSTATED plus reader A's 1 + 3.

**INSTALL.md**
- **F2:** right. The pair row now says two line edits, core and periphery; both old strings occur once at HEAD.
- **O4:** right. Compiled and audited are now separated.
- **O5:** right in substance; see R3 for the one remaining sentence.
- **U10:** right. The record-edit table matches the home drafts: green's edits 2, 4 and 5, brouwer2's 1 and 2 with 2 marked superseded, and pair's edit named but not drafted.
- **U11:** right. Both dependencies are already in the drafts.
- **PerronPrimitive's second import:** right.
- **"This folder" and the new assembly bullet:** right. The bullet's description of reader A's fold check agrees with what I verified.

**Record drafts (lane copies under `tmp/mp-round3-2026-11-30/lanes/`)**
- **U12, U13, S1:** all six rewritten validation scopes are right against the receipts:
  - brouwer2: payload compile, the build.log count of 20 over the earlier core, and the checker on the branch but not run;
  - green record-draft and record-draft-2: "Both report …", with GridSperner at 38/23;
  - pair record-draft and record-draft-2: the joint build, with the lane build at 20/26 over the earlier core;
  - pair record-draft-3: the payload compile, with mathlib.log listing the same three axioms.
- **Lengths:** every validation scope is at most 600 characters (the longest is 565) and every statement at most 300.
- **green record-draft-2 title and first alias:** right. "On the standard triangulation of a right triangle" matches `triangle_sperner`.
- **Other draft changes:** only sha256 values changed. One reminder for the re-pin: the green drafts' new CircleAggregation and GridSperner pins (`3558109699…`, `a1102bcf99…`) are the lane overlay's bytes, and the worktree now holds `b8e27913…` and `354ab004…`. I take it the re-pin follows the rebuild.

**Crosswalk and home drafts**
- **S2:** right. The tree2 crosswalk edit drops "in one case only" and carries `0 < p + q`, matching the MP2 tree record and `subcritical_rate`.
- **S3:** right. conley2's `apply_after` now names `68013e5032`, where I had checked the old values. The assembler's notes in the brouwer2 and green home drafts are accurate, and perron2's path fix is harmless.
- **The ConleyResolution pointer:** it now carries the total preorder, the positive value, `d x x = 0` and `d x y ≤ 0 → x = y`, and the calibration over all listed types of a universe. That matches `listed_complete` and `separation_iff_bool_choice`; reader A owns the final word on it.

## New errors introduced

Two, both above: R2 in README §6 and R3 in INSTALL "Later pieces". Both read the stock and new proofs as independent when both now rest on Green's identity.

One older wording I did not flag before, which you may also want to fix: the result paragraph's "Three of the lanes turned a one-way law into an equivalence (…, separation by a propositional decision)". §5 now says the equivalence is between two principles, and that the converse for mutual reach alone is not shown. A matching phrase would be "separation by a propositional decision, calibrated as equivalent to two-valued unique choice".

## Verdicts
- **README.md:** ready once R1, R2 and R4 are fixed, R4 meaning the rebuild has ended and its receipts and the two read files are in SF.
- **INSTALL.md:** ready once R1, R3 and R4 are fixed.
