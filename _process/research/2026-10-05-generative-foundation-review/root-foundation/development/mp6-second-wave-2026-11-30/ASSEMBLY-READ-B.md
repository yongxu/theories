# Row MP6: read of the assembly, part B (the study folder: the row's page, the hand-over, the drafts)
*AI-written, 30 November 2026. An Opus reader that wrote none of the Lean and none of the assembly. It built nothing and changed no repository file.*

Read at the worktree `claude/mp6-second-wave-20261130`. `BASE` = 1f98e8cbd6, `PAYLOAD` = 70f079ef1d. The fold (the uncommitted diff on `TreeWeb.lean`, `TreeThreshold.lean`, `TreeSubcritical.lean` and `becoming/README.md`) and the untracked study folder `SF` were read as they stand in the working tree. Statements were taken from `statements.py` and from the files themselves: binders, section `variable`s and local notations. Helper scripts and their outputs are in `tmp/mp-wave2-2026-11-30/assembly/read-B/`: `check_drafts.py`, `check_homes.py`, `check_edits.py`, `check_decl_edits.py`, `check_cx.py`, the `*.out` files, and one statement list per module. Each script only reads.

**In short.** The mathematics on the row's page matches the Lean in sections 1, 3, 4 and 5, with one exception: one summary sentence on webs carries the wrong premise set and drops a factor. The figures match the files and the receipts. Every record draft checks mechanically: paths, `sha256` values, declaration names and dependency ids. Every exact `old` value of every landed-record edit and crosswalk edit equals the current value. Every home draft's old string occurs exactly once. The findings are mostly in the hand-over and in the account of how the work was made:
- one false sentence in `INSTALL.md`: the stale `Perron.lean` passages are said not to be false;
- a re-pointing list that misses two changed files;
- forward-looking sentences about commits and SHAs that are not yet true;
- a placeholder token, and two links to files not yet in the folder;
- a fold-conditional instruction that is incomplete;
- for three lanes, the account does not say that the placed bytes postdate the lane reader's last read.

---

## Findings

### F1. OVERSTATED: the web summary carries the in-degree premise to the total bound and drops the factor of the starts
- **File:** `README.md`, "The result in one paragraph", item (2).
- **As written:** "On a web of kept links in which a step keeps one link and every formation has at most `Δ` links in, the share … is at most `(Δp/(p+q))^n`, and below `Δp < p + q` the weighted number of formations reached is bounded whatever the size of the web."
- **The Lean:** `WebSubcritical.reached_total_bound (p q N t Δ c) (gap : c + Δ * p = p + q) (covers : Covers ups downs) (deg : ∀ a, (downs a).length ≤ Δ) (one : OneLink ups) (starts : ∀ a, s₀ a = true → a ∈ srcs) (once : Distinct all) : c * total all (…) ≤ srcs.length * (p + q) * (p + q) ^ N`.
  - The degree premise of the total bound is on the **out-lists** `downs`, which must cover the in-links. It is not on in-degree.
  - The bound is proportional to `srcs.length`, the number of listed starts. When every formation is a start, that number is the size of the web, so "whatever the size of the web" misleads.
  - Section 2's bullet on the total bound states it correctly ("Under those source premises … the number of listed starts times …"). The web record draft's statement matches the Lean too ("S entries listing all starts … ≤ S D^(N+1)").
- **Section 2's Reading has the same gap:** "Below a kept share of `1/Δ` a web of degree `Δ` reaches a bounded weighted number of formations, however large it is."
- **Replacement for (2):** "On a web of kept links in which each step names one link (up to reversal) and every formation has at most `Δ` links in, the share of courses under which a given formation is first reached at distance `n` is at most `(Δp/(p+q))^n`. With out-lists of at most `Δ` links that cover the links, and `Δp < p + q`, the weighted number of formations reached, at any step and over any list of distinct formations, is at most `(p+q)/(p+q−Δp)` times the number of starts, whatever the size of the web otherwise."
- **Replacement for the Reading:** "Below a kept share of `1/Δ`, a web of out-degree `Δ` reaches, for each start, a bounded weighted number of formations, however large the web is."

### F2. UNCLEAR: "The bounds below need that a step keeps one link"
- **File:** `README.md` §2, first bullet.
- **As written:** "The bounds below need that a step keeps one link, or one link and its reverse (`OneLink`)."
- **The Lean:** several laws listed below that bullet take no `OneLink` premise:
  - `cylinder_eq` and `cylinder_le`;
  - `first_moment` and `kept_chains_moment`;
  - the chain itself (`chain_exists`, `chain_vertex_at`, `chain_link_at`; `shortest_chain` gives distinct positions only under `OneLink`).
- `OneLink` is a property of the web's listing: `∀ a b a' b' i, (a, i) ∈ ups b → (a', i) ∈ ups b' → (a = a' ∧ b = b') ∨ (a = b' ∧ b = a')`. It says what a position names, not what a course keeps. The same telling recurs in the summary and in §4 ("a step keeps one link (`treeUps_oneLink`)").
- **Replacement:** "The reach bounds below (`target_bound`, `source_bound`, `reached_total_bound`, `connected_total_bound`) need that each step names one link, up to reversal (`OneLink`)." In §4: "and each step names one link (`treeUps_degree`, `treeUps_oneLink`)."

### F3. OVERSTATED: "a confirm read" for every lane, while three lanes' placed bytes postdate their reader's last read
- **Files:** `README.md`, "How it was made"; `INSTALL.md`, "Checked" (first and second bullets).
- **As written:**
  - README: "Each lane had an implementer on GPT Astra, an independent statement reader on Opus …, fix passes on the reader's findings and a confirm read."
  - INSTALL: "The fold, by the tree lane's reader … met, for every condition that can be checked before install."
- **What the reads and the placed files show:**
  - **halt:**
    - The confirm part of `lanes/halt/READ-2.md` read `HaltingGap` `7702554a…`, which is the placed file.
    - It read different versions of the other three:
      - `SchemeFamily` `38c065f8…` (in part); placed: `8cc38ac2…`;
      - `SchemeUniversal` `050fb2bc…` (in part; counted 40/82); placed: `b9877730…`, 41/83;
      - `KolmogorovHalting` `42b4a7ca…`, 118 lines; placed: `3618c7d4…`, 151 lines, 15 theorems.
    - Its confirm findings C1 to C4 were then taken without a further read. That added `scheme_diagonal_boundary`, `codeRun_diagonal_boundary`, `diagonal_not_computablePred` and `exists_universal_halting_gap`.
    - The drafts say so honestly: record-draft-3 says "The independent AI confirm read preceded the final boundary, computability and existence instances", and record-draft-2 says the same.
  - **web:** `lanes/web/READ-2.md` read `0df3a5a4…`. The placed file is `45ec6100…`: a docstring change and a rebuild came after the read (`RECORDS-RETURN.md`; record validation_scope).
  - **tree:**
    - `lanes/tree/READ-2.md` read `TreeWeb` `69985757…`. The placed file is `b86348aa…`, which adds `code_listing` and changes wording.
    - The tree lane's `TreeThreshold` went from `d6067db0…` (REPORT-2) to `1a737335…` (placed).
    - The draft's history says the read came before these changes.
  - **perron3:** its last read is of the placed bytes (`551284d2…`).
  - **overhead:** its read is of `41802deb36`. The assembler's header pointers came later; those are part A's read.
- **Replacement (README):** "… fix passes and a confirm read. In lanes halt, web and tree the last fixes came after the confirm read: the halt lane's boundary, computability and existence instances, a docstring in `WebSubcritical`, and `TreeWeb.code_listing` with header wording. These bytes were read only in the assembly read."
- INSTALL's "Checked" bullets should say the same.

### F4. UNCLEAR: "left out as costly"; the scout judged these out of reach
- **File:** `README.md`, "How it was made", second paragraph.
- **As written:** "Two of the scouts' judgments of reach were then overturned by trying. … The period, the count and primitivity at period one were left out as costly and were then asked for and proved."
- **The scout:** `scouts/piece3-peripheral-spectrum.md` §4 is headed "Out of reach (to be said plainly by the row)". It lists "The gcd/period form and the count" (the obstacle: "defining the gcd of an infinite set and proving it is attained") and "the converse of P5 (aperiodic irreducible ⇒ primitive)". "Costly" is the word of the stage brief `lanes/perron3/STAGE-2.md`, not the scout's. The sentence's own frame ("judgments of reach … overturned") needs "out of reach".
- **Replacement:** "The scout judged the period, the count and primitivity at period one out of reach (the gcd of an infinite set and its attainment); they were then asked for and proved."
- The other half checks: scout piece 1 judges Design B, "a real self-interpreter", "out of reach in one session", and `lanes/halt/STAGE-1B.md` gives the ten minutes.

### F5. UNCLEAR: a Reading says "exactly" where only one direction is proved
- **File:** `README.md` §3, "*Reading, and a recognition.*"
- **As written:** "A web all of whose kinds breed into all kinds settles exactly when its period is one; otherwise it keeps a clock of `period` classes."
- **The Lean:** `primitive_iff_irreducible_period_one` gives period one ⇒ primitive, and row MP4's settling applies to a primitive web. No theorem here or in the stock states that an irreducible web of period above one fails to settle for some start. `cyclic_classes` gives the labelling, not non-settling. The sentence is marked as a reading, but its "exactly" tells a one-way law as two-way.
- **Replacement:** "A web all of whose kinds breed into all kinds settles when its period is one (it is then primitive, and row MP4's settling applies); otherwise its kinds fall into `period` classes that each step advances by one. That it then fails to settle for some start is not stated."

### F6. UNCLEAR: "simplicity of the rate" listed as unproved without saying its linear-algebra form is proved
- **File:** `README.md`, "What stays unproved", Outer eigenvalues.
- **As written:** "Simplicity of the rate as a root of the characteristic polynomial; …"
- **The Lean:** `irreducible_generalized` states, under irreducibility, that every complex vector killed by a power of `M − ρ` is a multiple of the Perron vector. So the generalized eigenspace at `ρ` is one line, which is the content of algebraic multiplicity one. Only the characteristic-polynomial form is not stated. Per the project's "wrong can mean not at the end", say where the proof stops.
- **Replacement:** "The generalized eigenspace at the rate is one line (`irreducible_generalized`); that this is a simple root of Mathlib's `charpoly` is not stated."
- The same holds for `08-METHOD.md` C1's new text ("characteristic-polynomial multiplicity remain open"). That text is true, but could point to the same theorem. This is optional.

### F7. FALSE: "none is false as it stands" for the `Perron.lean` passages
- **File:** `INSTALL.md`, "Offered to other owners, not applied".
- **As written:** "Sentences in other rows' modules that a pointer would complete; none is false as it stands, and none is edited on the branch." The next bullet then says: "`Representation/Perron.lean`: three passages say Mathlib's `Matrix.IsPrimitive`, `LinearAlgebra.Matrix.Irreducible.Defs` and `Analysis.Matrix.Normed` are not compiled at the pin. Since the shared-Mathlib repair of 30 November they have objects in the main checkout; this row's `PerronIrreducible` imports the first two."
- **What the files show:**
  - `Perron.lean` l. 19 reads "Mathlib's own `Matrix.linftyOpNormedRing` and `Matrix.IsPrimitive` are not compiled at this pin"; ll. 83–84 and 820–821 say the same of the other two.
  - The objects exist: `Irreducible/Defs.olean`, `Analysis/Matrix/Normed.olean` and `NumberTheory/FrobeniusNumber.olean`, all dated 30 Nov 18:58, under the main checkout's Mathlib build.
  - The three passages are stale (true before, false now). The WebEnsembles, Correlation and VotedElimination sentences are incomplete but true.
  - That none is edited on the branch is right: `git diff BASE` touches none of the four files.
- **Replacement:** "Sentences in other rows' modules that a pointer would complete, none edited on the branch. The `WebEnsembles`, `Correlation` and `VotedElimination` sentences are true as they stand. The three `Perron.lean` passages are stale: they say modules are not compiled that now have objects at the pin."

### F8. UNCLEAR (incomplete): the re-pointing list misses `KolmogorovCodes.lean` and `KolmogorovPairing.lean`
- **File:** `INSTALL.md`, step 3, "Re-pointing"; also step 2, Periphery.
- **As written:** "Landed records that pin a file this payload changed: the five that pin `DescriptionComplexity.lean` or `DescriptionPairing.lean` …, every record that pins `TreeThreshold.lean` or, with the fold, `TreeSubcritical.lean` …, and those that pin `PerronGap.lean` or `PerronPrimitive.lean`."
- **The branch:**
  - The payload changes `KolmogorovCodes.lean` (6 lines) and `KolmogorovPairing.lean` (5 lines). INSTALL's own "Pointers" bullet says so.
  - Their pins are stale:
    - `partial-recursive-codes-have-a-universal-member-under-the-length-first-pairing` pins `KolmogorovCodes.lean` (`9b6c23e4…`) and `KolmogorovPairing.lean` (`6397172e…`), both the BASE bytes;
    - `partial-recursive-codes-have-a-universal-member-with-logarithmic-overhead` pins `KolmogorovCodes.lean` (`9b6c23e4…`).
  - The set of records is complete: both records are among the five, and a search of every record's references against every file changed in BASE..PAYLOAD and in the fold found nine records in all, the ones INSTALL names. But a train that re-points only the files named would leave these three pins stale.
  - Step 2 says the two Kolmogorov receipts are stale because "their core imports' bytes changed". Their own bytes changed too. `payload-mathlib.txt` labels them the same way ("its core imports changed").
- **Replacement (step 3):** "… the five that pin `DescriptionComplexity.lean` or `DescriptionPairing.lean` (two of them also pin `KolmogorovCodes.lean`, one also `KolmogorovPairing.lean`, which gained header pointers; re-point those references too) …"
- **Replacement (step 2):** "`KolmogorovCodes` and `KolmogorovPairing` (each gained a header pointer, and their core imports' bytes changed)."

### F9. UNCLEAR (incomplete): `KolmogorovHalting`'s imports and Mathlib needs
- **File:** `INSTALL.md`, "On the branch already", and step 2.
- **As written:**
  - "`L/description-complexity/KolmogorovHalting.lean`, a third root of the `KolmogorovCodes` lib; it imports `KolmogorovPairing` and `Becoming.HaltingGap`."
  - "`KolmogorovHalting` needs what `KolmogorovCodes` needs: Mathlib's six Computability modules built in the main checkout."
- **The Lean:** the file's first import is `import Mathlib.Computability.RE`. `KolmogorovCodes` imports only `Mathlib.Computability.PartrecCode`, and `RE` is not imported by `PartrecCode`; it imports it. `RE.olean` exists in the main checkout (18:58), so the build need is met.
- **Replacement:** "it imports `Mathlib.Computability.RE`, `KolmogorovPairing` and `Becoming.HaltingGap`" and "`KolmogorovHalting` needs what `KolmogorovCodes` needs and `Mathlib.Computability.RE`, which has objects in the main checkout."

### F10. UNCLEAR (not yet true): the two tips, the board line, the folder in the payload commit
- **Files:** `INSTALL.md` "Two tips"; `README.md` §4, last sentence of the fold bullet; `README.md` "How to check" ("the same for the last commit").
- **As written:**
  - "So the last commit of the branch is the fold, and the commit before it is the payload without the fold (with this folder, which already tells the fold and holds its build receipt). The row's board line names both by SHA."
  - README: "This is the last commit of the payload."
- **The branch at read time:**
  - The fold is uncommitted.
  - `70f079ef1d` does not contain the folder (`git show --stat` lists no path under `mp6-second-wave-2026-11-30/`; the folder is untracked).
  - `_process/board/rows/MP6.md` in the worktree still carries the 21:16 status. It names no payload or fold SHA.
- These sentences become true only once the assembler commits the folder with the payload, commits the fold last, and files the board line. If the folder is committed after the fold, "the commit before it … with this folder" stays false.
- **Replacement, or make them true before hand-over:** "The fold is the branch's last commit (`<sha>`); the commit before it (`<sha>`) is the payload without the fold, with this folder."

### F11. UNCLEAR: a placeholder token, and links to files not yet in the folder
- **Files:** `INSTALL.md` "Checked", third bullet; `README.md`, last sentence; `INSTALL.md` "This folder".
- **As written:** "… ([ASSEMBLY-READ-A.md](ASSEMBLY-READ-A.md), [ASSEMBLY-READ-B.md](ASSEMBLY-READ-B.md)). ASSEMBLY_READS"
- **The folder:** the token `ASSEMBLY_READS` is a leftover. `ASSEMBLY-READ-A.md` and `ASSEMBLY-READ-B.md` do not exist in `SF`; this read is written to `tmp/mp-wave2-2026-11-30/assembly/`. The README's last sentence and INSTALL's "This folder: … and the two reads of the assembly" describe them as present.
- **Fix:** remove the token, and copy both reads into `SF` before hand-over, or reword: "the two reads of the assembly are added here before the hand-over."

### F12. UNCLEAR (incomplete): what to do if the fold is not taken
- **File:** `INSTALL.md` step 3, "The tree record assumes the fold."
- **As written:** "If the fold is not taken, drop that law's clause and declaration from the draft and skip the landed-record edits of step 5 that tell the move (edits 1 to 10 on the tree-floor record apart from its "recognition" item, and 11 to 13)."
- **The drafts:**
  - Edit 8 (`next_delta`) does not tell the move. It replaces "Code each configuration as a course of 2^(n+1) − 2 independent steps …", which the payload's `TreeWeb` already proves without the fold, by a next step that also stands without the fold. Skipping it would leave a stale next step. Edit 10 (history) mixes both.
  - The instruction also omits three fold-dependent texts:
    1. Tree crosswalk edit 2: the `says` it appends ends with "For all p, q, n, joined mass times (p+q)^n is at most (2p)^n times whole mass, by the degree-two web bound."
    2. The tree draft's reference: `sha256` `b86348aa…` of `TreeWeb.lean` is the fold-state hash; the payload's `TreeWeb.lean` is `91007529…`. INSTALL's general rule, "check each reference's `sha256` against the installed bytes", would catch it.
    3. The web draft's `related` entry: "The sibling tree lane derives this from the fixed-target bound."
  - The tree HOME draft handles its own payload variant (its last paragraph).
- **Replacement:** "If the fold is not taken:
  - drop that law's clause and declaration from the tree draft, and use the payload's `sha256` of `TreeWeb.lean`;
  - apply only edits 7 and 8 on the tree-floor record, with a history entry that does not tell the move;
  - skip the rest of the tree's landed-record edits;
  - drop the last sentence of tree crosswalk edit 2's `says`, and the derivation clause of the web draft's `related` entry on the tree."

### F13. UNCLEAR (low): "none touches a `sha256` pin"
- **File:** `INSTALL.md` step 5.
- **As written:** "every edit with its exact old value and a history entry per record; none touches a `sha256` pin."
- **The drafts:** no edit's path names a `sha256`, and every `replace` has an `old` equal to the current value. But tree edit 4 appends a new `references` entry to `tree-reach-keeps-a-floor…` with `"sha256": "b86348aa…"` (`TreeWeb.lean`, fold state). It moves no existing pin; it adds one.
- **Replacement:** "none moves an existing `sha256` pin; tree edit 4 adds a reference to `TreeWeb.lean` pinned at the fold's bytes."

### F14. UNCLEAR (low): "no proof calls `moment_closed` now"
- **File:** `INSTALL.md`, the fold bullet, and "Later pieces".
- **The Lean:** `moment_closed`'s own proof is by recursion and calls `moment_closed p q n` (`TreeThreshold.lean` l. 465). No other declaration calls it; a grep over every `.lean` outside `.lake` found that one line. `TreeThreshold`'s header says "no other proof calls this equality", which is exact.
- **Replacement:** "no other proof calls `moment_closed` now".

### F15. UNCLEAR (low): the `becoming/README.md` rows are said to be "brought to it"
- **File:** `INSTALL.md`, the fold bullet.
- **As written:** "In `becoming/README.md`, the rows of `TreeThreshold` and `TreeSubcritical` are brought to it and the row of `TreeWeb` gains one sentence."
- **The diff:** the `TreeThreshold` row is rewritten beyond the fold:
  - `share_floor` and `floor_limit` now read "exceeds it by at most `(q/p)²·(2q/(p+q))^n`";
  - `at_threshold` is given in its cross-multiplied form;
  - `persists_iff_mean_above_one` is given as `p+q<p+p`;
  - "the share falls geometrically where `p < q`" is dropped.
- Each new sentence checks against the statements of `share_floor`, `floor_limit`, `at_threshold`, `share_nonrising`, `floor_iff` and `persists_iff_mean_above_one`. Only the description of the change is short.
- **Replacement:** "the row of `TreeThreshold` is rewritten (the moved bound, `moment_closed`, and the floor and threshold laws in their cross-multiplied forms), …"

### F16. UNCLEAR (low): "`WebSubcritical` adds only `OneLink` and `exactly`"
- **File:** `README.md` §4, opening paragraph.
- **As written:** "`WebSubcritical` adds only `OneLink` and `exactly` on that same web."
- **The Lean:** it also adds `Covers ups downs`, out-lists as a second listing used by the source and total bounds, and `reached` (an abbreviation of `WebEnsembles`' orbit). The point, no new notion of web, holds: `Web α := α → List (α × Nat)` is `WebEnsembles`' shape, and `reached` is `Law.orbit (keptThreshold (fun _ => 1) ups w) s₀`.
- **Replacement:** "`WebSubcritical` adds no notion of web: on that same web and orbit it adds `OneLink`, first arrival `exactly`, and, for the source bounds, out-lists that cover the links."

---

## B3: the six record drafts

All of the following were checked by `check_drafts.py`, `check_decl_edits.py` and reading.

- **`canonical_source`:** exists for all six.
- **References:**
  - Every reference path exists. In all, 21 references were checked, provenance files included.
  - Every pinned `sha256` equals `shasum -a 256` of the working-tree file, that is, the fold state.
  - The tree draft's only reference is `TreeWeb.lean` at `b86348aa…`. This matters if the fold is not taken (F12).
- **Declarations:**
  - Every declaration a draft cites, in laws and in references, exists with its full namespace. In all, 177 were checked in draft 2, 39 in draft 3, 27 in draft 1, 60 in perron3, 39 in tree and 39 in web.
  - Every declaration in a reference's list lies in that reference's own file. Every law's declarations lie among the draft's referenced files. `Becoming.TreeThreshold.share_le_first_moment` is found in `TreeWeb.lean`, inside the reopened namespace.
- **Dependency and related ids:** every one exists under `theories/becoming/results/records/` or among the six. This includes `shared-laws-on-the-grammar`, `exit-from-a-margin`, `fulfillment-chance-floor` and `partial-recursive-codes-have-a-universal-member-with-logarithmic-overhead`.
- **`validation_scope`:** checked against the lane receipts, and each sentence holds:
  - halt: `lanes/halt/build.json` reused `HaltingGap` and ran `SchemeFamily` and `SchemeUniversal`; 13/17, 34/64 and 41/83; `unclean` empty.
  - halt-3: 15 theorems and 21 constants with the three axioms, as in `payload-mathlib.txt`.
  - web: 43/57.
  - tree: `lanes/tree/build.json`, `TreeWeb` 38/60 with three others, all audits empty.
  - perron3: 112 constants and 61 theorems.
  - The scopes describe the lane builds, not the joint payload receipt. They are true of those builds, and each says the core or periphery receipt is bound at landing.
- **"At Ren's word":** only the three halt histories use the phrase. They tie it to "go on to what stays unproved (the provenance source)", which is the filed sentence. The tree histories credit "the yes of row MP2 as TreeThreshold's owner", which is `OWNER-YES.md` and not Ren. No other field credits Ren.
- **Where the README and a record tell the same theorem differently:**
  - The web summary (F1) differs from the web record's statement. The record matches the Lean (out-lists, `S`).
  - The halt, perron3 and tree statements agree with the README and the Lean.

## B4: the crosswalk edits

Checked by `check_cx.py`.

- **Old values:** every `replace` edit's `old` equals the current value at that id and path. This covers halt 1–3, web 1, 2, 4 and 5, tree 1, and perron3's one edit. The appends (web 3, tree 2) go onto existing `targets` lists.
- **The new texts, read against the Lean:**
  - **web 1:** `(Δp/D)^n` needs `OneLink` and in-degree `Δ`, both stated. `S D/(D−Δp)` is `reached_total_bound` divided by `c·D^N`, with covering out-lists, `Δp<D` and listed starts, all stated.
  - **web 3:** a faithful telling of `target_bound`, `reached_total_bound` and the two walls, including `S D^(N+1)`.
  - **web 4 and 5:** first arrival with in-degree `Δ` and `OneLink`; geometric when `Δp<p+q`. Correct.
  - **tree 1:** checked against `share_nonrising`, `floor_iff` (`0 < p+q`), `share_floor`, `floor_limit`, `at_threshold` and `joined_root`. Correct.
  - **tree 2:** correct, but its last sentence needs the fold (F12).
  - **halt 2:** "a member universal under word'' whose halting no member decides" is `scheme_universal` with `scheme_universal_halting_undecided`.
  - **halt 1 and 3:** they paraphrase the narrowing in halt's landed edit 1 and are correct.
  - **perron3:** "Irreducibility guarantees such a vector" is `irreducible_perron`.
- **The order constraints are right:**
  - "Web's before tree's on `cx-dpc-percolation`": the two lanes edit different paths. Web replaces `reading` and `source_adds` and appends a target; tree replaces `targets[1]` and appends a target. So the order fixes only the order of the two appended targets, and no `old` value depends on it.
  - "Two of halt's three edits … only together with its owner's narrowing": these are halt edits 1 and 3, as halt's `apply_after` says.

## B2: what else in `INSTALL.md` was checked and found right

- **Imports and importers:**
  - Each new file's imports are as listed, except F9.
  - At `PAYLOAD`, `git grep` finds the five new modules imported only by `Becoming.lean`, by each other (`SchemeFamily` imports `HaltingGap`, `SchemeUniversal` imports `SchemeFamily`, `TreeWeb` imports `WebSubcritical`) and by the new `KolmogorovHalting`.
  - With the fold, `TreeSubcritical` imports `TreeWeb`.
  - "No stock module but the root" is right.
- **Registration:**
  - `Becoming.lean` has five imports, and `check_becoming.py`'s `CORE` has five names.
  - `lakefile.toml`: `PerronIrreducible` is the fifth root of `Representation`, and `KolmogorovHalting` the third of `KolmogorovCodes`.
  - `lean-architecture.json` has the two modules and the description.
  - `periphery-manifest.json` has two entries, both `bridges-domain`, with checkers present.
  - `regions.json` has five core, two periphery and six record entries, with the regions the records table gives.
  - `becoming/README.md` gains five rows.
- **Merge:** `1f98e8cbd6` has parents `41802deb36` and `615d9cddf4`. Among Lean files the merge touches `LobFrame`, `RegimeMargin`, `UnreadStandings`, `UnreadUnderExchange`, `Wholes`, the root and checkers, none of which this row builds on. `629795de53` is an ancestor.
- **Counts:**
  - Every theorem and declaration count in "Checked" equals the lister's count on the files and the receipts: 13/17, 34/64, 41/83, 43/57, 47/70 (from 46/69), 20/26; payload 78/96, 37/59, 7/7; fold 74/92, 38/60, 7/7.
  - `PerronIrreducible` has 112 constants and 61 theorems, of which the lister finds 54 stated.
  - `KolmogorovHalting` has 21 constants and 15 theorems.
  - In `env-audit.log`, five `injEq` constants in `SchemeUniversal` and one in `TreeThreshold` are on `propext`.
  - The fold receipt's `ran` omits `TreeThreshold`, whose bytes changed. This fits INSTALL's sentence that unchanged-hash modules are restored from the cache: the same bytes were built in the tree lane. The receipts carry no hashes, so the tie to bytes rests on the counts and on that sentence.
- **The fold:**
  - `share_le_first_moment`'s statement is byte for byte the same at `BASE` and in the fold. The lister output of `git show BASE:TreeThreshold.lean` differs from the fold file only by the four removals.
  - `TreeThreshold`'s statements at `BASE` and at `PAYLOAD` are identical.
  - The `TreeSubcritical` diff is the import line only.
  - `treethreshold-statements.diff` and `treesubcritical-statements.diff` (empty) match.
  - The three retired helpers are named nowhere else in the Lean, only in generated data and in the record that the tree edits handle.
  - The proof calls `target_bound … 2 … (treeUps_degree n) (treeUps_oneLink n)` through `exactly_root`, so the single-link premise is discharged.
- **Records table:** ids, draft files, sources and regions agree with the drafts and with `regions.json`. "Install the first halt record before the other two, and the web record before the tree record" agrees with the drafts' dependencies.
- **Homes table:**
  - Every anchor named exists in the named chapter: `03-KNOWING.md`, `05-COLLECTIVES.md`, `08-METHOD.md`, and `02-MAP.md#r-how-loops-form`. The new anchors are, as expected, absent.
  - Each of the nine exact old strings occurs exactly once: 3 for halt, 1 for web, 2 for tree, 3 for perron3.
  - The placements stated in each `HOME-draft.txt` head match INSTALL's table.
- **Landed-record edits:**
  - **halt:** 14 edits. Edits 1–4 are on `readings-within-what-they-read` (offered), 5–9 on `sound-certifiers-of-no-short-description…` and 10–14 on `sound-certifiers-fall-silent…`.
  - **web:** 2 edits, both on `rising-events-hold-together` (offered).
  - **tree:** 13 edits, 10 on the floor record and 3 on the subcritical record.
  - **perron3:** 9 edits, 3 on each of three records; the last 3 are on `rate-of-…` (offered).
  - All of these agree with the table's owners and contents.
  - Every `replace` has an `old` equal to the current value, every declaration-list edit included. The checks:
    - halt 6, 7 and 12 add only `size_pack_le`, which lies in `DescriptionComplexity.lean`;
    - tree 2 removes only `reached_le_moment`;
    - tree 3 removes `reached_le_moment` and `share_le_first_moment` from the `TreeThreshold.lean` list, and every remaining name is in that file.
- **Offered sentences:** each exists in the named module (`WebEnsembles.lean` l. 71 and 75; the `Perron.lean` passages at l. 19, 83–84 and 820–821), and none of the four modules is edited on the branch. See F7 on "none is false".
- **Mathlib objects:** `Irreducible/Defs`, `FrobeniusNumber`, `Analysis/Matrix/Normed` and `Computability/RE` have `.olean` files in the main checkout.

## B1: what else in `README.md` was checked and found right

- **§1, halting:**
  - Each bullet against `HaltingGap`'s binders: `halts_gap` with no premise; `no_zero_set_of_unhalted_at` with its per-member gate; `no_halting_decider` (`mono`, `gate`); `no_universal_halting_decider` (adds `univ` and `diag`); `diagonal_halting_is_halting_set` and `diagonal_halting_boundary` (`univ` and `diag`).
  - `universal_no_total_table` and `universal_diverges_at`: `lift` is one direction, as "gives … whatever `e` gives" says.
  - The two walls; "not shown" for persistence and the lift.
- **§1, the scheme:**
  - "No reflection primitive" is told exactly by `tagStep_local` (agreement at `a`, `b`, `e` fixes the step). Tags 9 and `_ + 15` give `none`. The operations list matches `tagStep`.
  - `scheme_universal` is `Universal scheme universalIndex word''`, and `Universal` is the two-way iff for every `e`, `w`, `y`.
  - `unrecognized_diverges`.
  - `scheme_chaitin_limit`'s threshold is `h + size h + 1` with `h = size s + 2·size (size s) + 1`, under soundness only.
  - Nothing suggests that `scheme` computes exactly the partial recursive functions; the Reading says it is not proved.
- **§1, Mathlib side:**
  - The 15 theorems as stated.
  - "named, not computed": `onDiagonal` and `succAfter` are noncomputable, through `exists_diagonal_code.choose`.
  - `exists_universal_halting_gap` goes through `exists_universal_word''`.
- **§2:** apart from F1 and F2, checked against the statements of `cylinder_eq`, `cylinder_le`, `shortest_chain`, `chain_vertex_at`, `chain_link_at`, `target_bound`, `source_bound`, `reached_total_bound` and `connected_total_bound`.
  - The walls `shared_wall` (in-degree ≤ 1, `¬ OneLink`, bound fails) and `degree_wall`.
  - `first_moment` is general and `kept_chains_moment` has validity premises. "Neither calls the other" was checked against `VotedElimination` by grep.
- **§3:**
  - `M` is finite and nonempty (the section's `[Nonempty ι]`), and `ρ := rate (step M)`.
  - `peripheral_iff_closed` (with `ClosedAt` being every `ℓ` with `(M^ℓ) i₀ i₀ > 0`) needs irreducibility, as does each "exactly".
  - `peripheral_spectrum_period` is a two-way iff, and `peripheral_ncard` states finiteness and `ncard = period M i`; both under `h : M.IsIrreducible`.
  - `period_pos` and `period_eq` need irreducibility; `period_dvd_return` and `dvd_period_iff` do not.
  - The Perron vector's laws are each called at `1 + M` (`exists_pos_eigen_of_primitive`, `pos_eigen_unique_of_primitive`, `primitive_left_eigen`, `primitive_generalized`).
  - `wielandt_phase` is stated as told. `rotation_iff` is two-way under `ClosedAt`. `peripheral_line` needs the positive vector, which `irreducible_perron` supplies.
  - `primitive_iff_irreducible_period_one` holds at any `i`. `positive_power_iff_only_perron` needs irreducibility. `cyclic_classes` is onto, with `+1` on every positive entry.
  - The walls and the cycle instances.
  - The RS recognition is marked.
- **§4:**
  - `code_length` (with `Full`), `code_listing`, `code_count_once`, `code_mass`, `whole_closed`, `treeUps_degree`, `treeUps_oneLink`, `joined_root` (with `Full`), `root_before`, `reached_web`.
  - `reached_share_mono` through `kept_share_mono`; `keptPaths_correlate` (both halves) through `forward_reach_correlate`, which calls `ensemble_correlate`.
  - The fold sentence.
  - The Reading on the lower bound is marked, and is right that no theorem states it for the web event.
- **§5:** `size_pack_le` is as stated. Every earlier statement of `DescriptionComplexity` and `DescriptionPairing` is byte-identical between `41802deb36^` and the working tree (lister diff: one added theorem).
- **Figures:** `WebSubcritical` 43, `PerronIrreducible` 54 stated, `TreeWeb` 38 with the fold, `KolmogorovHalting` 15. Every core axiom report is empty in both receipts. The two Mathlib files use the three standard axioms (`payload-mathlib.txt`).
- **"What stays unproved":** each item is absent from the Lean as read (greps for Rice, the recursion theorem, giant components, coupling, `List.Perm`, `charpoly`), and each module header says the same. F6 is a wording point, not a proved item.
- **"How it was made":**
  - The scouts' three changes before any Lean are in their reports: piece 1 §"In short", piece 2–4 l. 60, piece 3 l. 9.
  - Design B is "out of reach in one session" (piece 1).
  - The changes credited to reads are in the reads and fix lists: halt READ-2 findings 1 and 8 and FIX-1; perron3 READ-1 findings 2 and 3 and READ-2 finding 2; tree READ-1 findings 2 and 3 and READ-2 finding 3.

## B5: links and leftovers

- **Paths:** every relative link in `README.md` and `INSTALL.md` resolves, except `ASSEMBLY-READ-A.md` and `ASSEMBLY-READ-B.md` (F11). `../mp4-next-step-2026-11-30/README.md` and the source file exist; Ren's sentence there is verbatim.
- **Folder contents:**
  - INSTALL's "This folder" sentence holds, apart from the assembly reads (F11) and "each lane's report": lane overhead has no `REPORT.md`, only its read, receipt and statement lists, which INSTALL describes correctly elsewhere.
  - Present and not named, which is harmless: `statements.py`, `env-audit.log`, `lanes/*/STAGE-*.md`, `FIX-*.md`, `perron3/axioms.log` and `build.log`.
- **Absolute paths:** no file in the folder contains a path under `/Users`. The receipts' `build_dir` uses `~/.cache/…`.
- **Lane reports and reads whose `sha256` values disagree with the placed files.** These are the lanes' accounts at their time; the page could say so in one line.
  - **web:**
    - `lanes/web/REPORT.md` (l. 59) and `lanes/web/FIX-1-REPORT.md` (l. 25) give `WebSubcritical` `0df3a5a4…`; the placed file is `45ec6100…`. The counts, 43/57, agree.
    - `lanes/tree/REPORT.md` (l. 62) and `REPORT-2.md` (l. 20) give `WebSubcritical` `0df3a5a4…` as well.
  - **tree, earlier stages:**
    - `lanes/tree/REPORT-2.md` gives `TreeThreshold` `d6067db0…` and `TreeWeb` `69985757…` (37/59); the placed files are `1a737335…` and `b86348aa…` (38/60).
    - `lanes/tree/FIX-1-REPORT.md` gives `TreeWeb` `ba899189…`.
  - **halt, earlier stages:**
    - `lanes/halt/REPORT-1B.md` gives `38b13ca4…`, `908259e9…` and `ee175a5d…`.
    - `lanes/halt/REPORT-2.md` gives `KolmogorovHalting` `4611ce73…` with 11 theorems and 17 constants, against the placed 15 and 21.
    - `lanes/halt/READ-2.md` counts `SchemeUniversal` at 40/82, against the placed 41/83.
  - **perron3, earlier stage:** `lanes/perron3/REPORT-2.md` and `FIX-1-REPORT.md` give `e58731e9…` and `2b627033…`.
  - **overhead:** `lanes/overhead/READ-1.md` gives `66a8b8ac…` and `14e7439e…`, the bytes at `41802deb36`; the placed files are `f9e6061e…` and `bcaa6639…`, after the header pointers.
  - **Match the placed files:** `lanes/halt/REPORT.md` (all four), `lanes/tree/REPORT.md` (`TreeWeb`, `TreeThreshold`, `TreeSubcritical`), and `lanes/perron3/REPORT.md`.

## Noted, outside the two files (not graded)

- **The board claim:** `_process/board/rows/MP6.md` lists the stock modules this row may change as `DescriptionComplexity`, `DescriptionPairing`, `TreeThreshold`, `TreeSubcritical`, `PerronGap` and `PerronPrimitive`. The payload also edits the headers of `KolmogorovCodes.lean` and `KolmogorovPairing.lean`. INSTALL calls these "rows MP2 and MP4's", which I did not check against their records' histories. The board line, when it is updated (F10), could name them.
- **Not checked:**
  - That `payload-scratch-build.json` was built from `PAYLOAD`'s bytes; the receipts carry no hashes.
  - That nothing was written into the main checkout's `.lake`.
  - The Chinese fields of the drafts and edits.
  - The proofs, beyond what a statement's telling needed.

---

## Findings by grade

- **FALSE (1):**
  - F7, INSTALL: "none is false as it stands", while the three `Perron.lean` passages are stale.
- **OVERSTATED (2):**
  - F1, README summary (2) and §2 Reading: in-degree carried to the total bound, the factor of the starts dropped.
  - F3, README and INSTALL: "a confirm read" for lanes whose placed bytes postdate the last read (halt's three later files, web, tree).
- **UNCLEAR (13):**
  - F2: `OneLink` scope and telling.
  - F4: "left out as costly" against the scout's "out of reach".
  - F5: "settles exactly" in a Reading.
  - F6: simplicity, whose generalized-eigenspace form is proved.
  - F8: re-pointing misses the Kolmogorov files' pins.
  - F9: `KolmogorovHalting` imports `Mathlib.Computability.RE`.
  - F10: tips, board SHAs and the folder in the payload commit are not yet true.
  - F11: the placeholder `ASSEMBLY_READS`, and missing assembly-read files.
  - F12: the no-fold instruction is incomplete.
  - F13: tree edit 4 adds a pin.
  - F14: `moment_closed` calls itself.
  - F15: the `TreeThreshold` README row was rewritten.
  - F16: "adds only".
- **STALE (0) in the two files themselves.**
  - Outside them, the `Perron.lean` passages that F7 is about are stale.
  - The lane reports' hashes listed under B5 are stale by design.

## Coverage

- **README.md:** every sentence of "The result in one paragraph" and of §1–§5, against the statements, binders, section variables and local notations of each named theorem; every figure, against the lister, the two receipts and `payload-mathlib.txt`; "What stays unproved", against the headers and greps; "How it was made", against the scouts, the stage briefs and the lanes' reads.
- **INSTALL.md:** every factual sentence of "On the branch already", "Checked", the records, homes and landed-edits tables, "Re-pointing", the crosswalk order and "Offered to other owners", against git at `BASE`, `PAYLOAD` and the working tree, the lister, the drafts, the chapters and the records.
- **Drafts:** all six mechanically (paths, hashes, names, ids), plus `validation_scope` and `history` by reading.
- **Edits:** all 38 landed-record edits and all 11 crosswalk edits: old values mechanically, new values read against the Lean for the crosswalk, and for the landed edits on the declaration lists and the scope items.
- **Homes:** every anchor, and all 9 old strings.

## Can they go to the integrator as they stand?

- **README.md:** not quite. Fix F1 (overstated) and F3 (the confirm-read account), make the F10 and F11 sentences true or reword them, and preferably take F4 and F5. The rest of the page is accurate to the Lean.
- **INSTALL.md:** not as it stands. Fix F7 (false), F8 (missing re-pins), F10 and F11 (not-yet-true sentences, placeholder, missing files) and F12 (the no-fold path). F9 and F13 to F15 are one-line clarifications.

## Confirm of the corrections

*AI-written, 30 November 2026, 22:4x WIB. Same reader as above. I read the corrected sources `tmp/mp-wave2-2026-11-30/assembly/README.md` and `INSTALL.md` (22:44), commit `1ea721a423` against `70f079ef1d`, and the fold in the working tree. The receipts are as they stood in `tmp/mp-wave2-2026-11-30/assembly/` at 22:45–22:47. I built nothing and changed no repository file. The mechanical checks were rerun with the same scripts in `read-B/`.*

**`1ea721a423` itself.** It changes docstrings and headers only. The statement lists of `DescriptionComplexity`, `SchemeUniversal`, `TreeWeb`, `WebSubcritical`, `KolmogorovCodes` and `KolmogorovPairing` are identical before and after it. Each changed sentence I read is true of the Lean:
- `scheme_chaitin_limit`'s threshold `n ≥ h + size h + 1`;
- the premises of `target_bound` holding on the tree through `treeUps_degree` and `treeUps_oneLink`, with no instance stated there;
- `OneLink` as "at most one link up to reversal";
- `exists_universal_of` for `word` and `word'`;
- `exists_universal_word''` supplying `exists_universal_halting_gap`.

### (1) F1 to F16

| # | Disposition | New sentence (short quote) | True? |
|---|---|---|---|
| F1 | Taken as meant (summary and §2 Reading) | "With out-lists of at most `Δ` links that cover the links, and `Δp < p + q`, the weighted number of formations reached … is at most `(p+q)/(p+q−Δp)` times the number of listed starts"; Reading: "a web of out-degree `Δ` reaches, for each start, a bounded weighted number" | True: `reached_total_bound` divided by `c·(p+q)^N`, with `c = p+q−Δp > 0`. |
| F2 | Taken as meant | "The reach bounds below (`target_bound`, `source_bound`, `reached_total_bound`, `connected_total_bound`) need that each step names one link, up to reversal (`OneLink`)"; also "each step names one link" in the summary and in §2 and §4 | True. |
| F3 | Taken, with the placeholder `LATE_READS` | "In lanes halt, web and tree the last fixes came after that confirm read (the halting lane's boundary, computability and existence instances; one docstring of `WebSubcritical`; `TreeWeb.code_listing` and header wording)." | True of the reads and files. It is complete only once `LATE_READS` names where those reads are kept. |
| F4 | Taken as meant | "The scout judged the period, the count and primitivity at period one out of reach (the gcd of an infinite set and its attainment)" | True of scout piece 3 §4. |
| F5 | Taken as meant | "settles when its period is one (it is then primitive, and row MP4's settling applies) … That it then fails to settle for some start is not stated." | True. |
| F6 | Taken as meant | "The generalized eigenspace at the rate is one line (`irreducible_generalized`); that this makes the rate a simple root of Mathlib's `charpoly` is not stated." | True. |
| F7 | Taken, and pushed further | "**These are stale** … its `primitive_iff_positive_power` is that bridge" | True. `Perron.lean` l. 19, 83–84 and 821 are unedited since BASE. `primitive_iff_positive_power` is Mathlib's `isPrimitive_iff`, restated. See (3) for the added offers. |
| F8 | Taken as meant | "two of them also pin `KolmogorovCodes.lean` and one also `KolmogorovPairing.lean`, which gained header pointers: re-point those references too"; step 2: "each gained a header pointer, and their core imports' bytes changed" | True. `1ea721a423` changes both files again, which only strengthens the point. |
| F9 | Taken, and pushed further | "it imports `Mathlib.Computability.RE`, `KolmogorovPairing` and `Becoming.HaltingGap`"; "all of these have objects in the main checkout … (row MP2's private objects of the Computability files are no longer needed)" | True. `RE`, `Halting`, `Partrec`, `PartrecCode`, `PartrecBasis`, `Primrec` and `TMToPartrec` have `.olean` files in the main checkout's Mathlib build. |
| F10 | Not reworded; to be made true at hand-over | The sentences stand | See (2). |
| F11 | The token renamed to `ASSEMBLY_CONFIRM` on purpose; the links kept | — | See (2). |
| F12 | Taken as meant | "drop that law's clause … and pin the payload's bytes of `TreeWeb.lean`; … apply only edits 7 and 8 … with a history entry that does not tell the move …; drop the last sentence of the tree lane's crosswalk edit 2 … and the derivation clause of the web draft's `related` entry" | True of the drafts. Edits 7 and 8 tell only what the payload's `TreeWeb` proves. |
| F13 | Taken as meant | "none moves an existing `sha256` pin (the tree lane's edit 4 adds a reference to `TreeWeb.lean`, pinned at the fold's bytes)" | True, with a caveat: edit 4's pin `b86348aa…` is no longer the fold's bytes (see (3a)). |
| F14 | Taken in INSTALL (two places) | "no other proof calls `moment_closed` now (its own induction does)" | True. Not taken in README §4, which still says "`moment_closed` stays as a stated law that no proof calls now". This is a nit: say "no other proof". |
| F15 | Taken as meant | "the row of `TreeThreshold` is rewritten (the moved bound, `moment_closed`, and the floor and threshold laws in their cross-multiplied forms), the row of `TreeSubcritical` names its new import" | True of the fold diff. |
| F16 | Taken as meant | "`WebSubcritical` adds no notion of web: on that same web and orbit it adds `OneLink`, first arrival `exactly`, and, for the source bounds, out-lists that cover the links." | True. |

### (2) What must hold at hand-over for the F10 and F11 sentences

1. **Commit order:**
   - The study folder is committed in a commit on top of `1ea721a423`; that commit contains the whole of `SF` and no Lean change.
   - The fold is committed as the branch's last commit, containing exactly the four fold paths (`TreeWeb.lean`, `TreeThreshold.lean`, `TreeSubcritical.lean`, `becoming/README.md`) and nothing of `SF`.
   - Then "the last commit of the branch is the fold" (INSTALL, Two tips), "the commit before it is the payload without the fold (with this folder …)" (INSTALL), "This is the last commit of the payload" (README §4) and "the same for the last commit" (README, How to check) all hold.
   - Check with `git log --stat -2`: the tip touches only the four fold paths, and its parent adds only `SF`.
2. **The board line** (`_process/board/rows/MP6.md`, or the store record that replaces it) names both SHAs: the folder commit (payload without the fold) and the fold commit. It is filed after the fold commit exists, in a separate commit or through the store, so the fold stays the branch's last Lean commit. If the board commit lands on this branch after the fold, "the last commit of the branch is the fold" is false as written. Either file the board outside this branch, or say "the last Lean commit".
3. **Both assembly reads are in `SF`:** `ASSEMBLY-READ-A.md` and `ASSEMBLY-READ-B.md`, each with its confirm section. The links in README ("How it was made") and INSTALL ("Checked", the fold bullet and "The assembly") then resolve. INSTALL's "This folder: … and the two reads of the assembly" then holds.
4. **No placeholder is left:** neither `LATE_READS` (README "How it was made"; INSTALL "Checked", first bullet) nor `ASSEMBLY_CONFIRM` (README, last paragraph; INSTALL "Checked", the assembly bullet). The late reads `LATE_READS` will cite must exist as files in `SF`.
5. **The receipts the pages link exist in `SF` under the linked names:** `payload-scratch-build.json`, `fold-scratch-build.json`, `env-audit.log` and `payload-mathlib.txt`. The source in `assembly/` is named `payload-mathlib-run.txt` and lives under `audit/env-audit.log`, so the copy must rename it, or the links must change.
6. **Added in this confirm, required for the drafts and edits to stay true** (from (3a)):
   - every record draft's `sha256` pins the final bytes;
   - tree landed edit 4's pin is the fold's final `TreeWeb.lean` bytes;
   - none of the copied files contains a path under `/Users`.

### (3) Newly wrong, or newly at risk

**(a) The drafts' pins are stale after `1ea721a423`.** This is a hand-over blocker unless the regeneration covers the drafts. The drafts in the worktree's `SF` still pin the pre-correction bytes. The rerun of `check_drafts.py` shows:

| Draft | Reference | Pinned | Now |
|---|---|---|---|
| halt record-draft-2 | `SchemeUniversal.lean` | `b9877730…` | `3263f88c…` |
| halt record-draft, -2 and -3 | `DescriptionComplexity.lean` | `f9e6061e…` | `c6a9183e…` |
| halt record-draft-3 | `KolmogorovCodes.lean` | `09fc03ed…` | `fc55bb01…` |
| halt record-draft-3 | `KolmogorovPairing.lean` | `253bf531…` | `05ffd370…` |
| tree record-draft | `TreeWeb.lean` | `b86348aa…` | `b2bde838…` (fold state) |
| web record-draft | `WebSubcritical.lean` | `45ec6100…` | `98926b36…` |

Tree landed-record edit 4's appended reference pins `b86348aa…` as well. So:
- INSTALL step 3's "check each reference's `sha256` against the installed bytes" would fail on these;
- F12's "pin the payload's bytes of `TreeWeb.lean`" now means the bytes of `TreeWeb.lean` at `1ea721a423`, not `91007529…`.

Everything else in the drafts and edits rechecks clean: all paths, all declaration names, all dependency ids, every landed-record and crosswalk `old` value, and all nine home old strings, each found once. The F12 premise also holds: the drafts' statements are unchanged, and only pins move.

**(b) INSTALL "This folder", new sentence.** "where they differ from the placed files, a later pass changed the file, and each lane's last report (`REPORT.md`, or `RECORDS-RETURN.md` where the last pass was a docstring) and this file's "Checked" section give the final figures." After `1ea721a423`, the placed `SchemeUniversal`, `TreeWeb`, `WebSubcritical`, `DescriptionComplexity`, `KolmogorovCodes` and `KolmogorovPairing` also differ from every lane report. The later pass was the assembly's docstring commit, not a lane's. "Checked" gives counts but no `sha256`. So the sentence is true of the counts and not of the hashes.

Replacement: "… a later pass changed the file (a lane's, or the assembly's docstring commit `1ea721a423`); the final counts are in "Checked" and the final `sha256` values are the pins in the record drafts."

**(c) The receipts carry absolute paths.** The rebuilt `payload-scratch-build.json` and `fold-scratch-build.json` have `"tree": "tmp/mp-wave2-2026-11-30/empty-overlay"`. The earlier receipts said `tmp/mp-wave2-2026-11-30/empty-overlay`. Copied as they are, the folder would contain a path under `/Users`, which is B5's rule. Relativize `tree` when copying.

**(d) The offers added to "Offered to other owners".**
- **Are they there?** Yes. The halt lane's `REGISTRY.md`, under "Stock header replacements", offers all three to their owners. Each old block occurs exactly once in its file (`ShortDescriptions.lean` l. 69–71, `Kernel/Diagonal.lean`, `Diagonal.lean`), and none of the three files is edited on the branch.
- **`Kernel/Diagonal.lean` and `Diagonal.lean`:** "true as they stand" is right. Their old sentences (no `A`-indexed family realizes every predicate; claims never complete) are unchanged laws, and the offers only add the halting instance.
- **`ShortDescriptions.lean`:** "true as they stand" is not right without a qualification. Its sentence reads: "`Becoming.DescriptionComplexity` … proves the limit under it (`chaitin_limit` …). In the core it builds a universal member only for a small toy family under the pairing `word` (`toy_universal`), none for a family that runs every computable function, and no fuelled decoder for the pairing `word'`."
  - Read with "it" as `DescriptionComplexity`, it is still true.
  - Read as "in the core", which is its own phrase, it is now stale: `SchemeUniversal.scheme_universal` is a universal member of a core family built from its own indices, under `word''`.
  - The registry's own new text says exactly this. Grade: UNCLEAR, bordering on STALE.
  - Replacement: "`Becoming/ShortDescriptions.lean`, `Becoming/Kernel/Diagonal.lean` and `Becoming/Diagonal.lean` (lane halt): pointers to the halting forms. The two diagonal sentences are true as they stand. `ShortDescriptions`' "in the core it builds a universal member only for a small toy family" is true of `DescriptionComplexity` but no longer of the core, since `SchemeUniversal` builds one."
- **The `Perron.lean` bullet:** true, as in (1) F7.

**(e) The new no-fold instruction:** sound, apart from the pin noted in (a). Edits 7 and 8 tell only payload facts; the crosswalk and `related` clauses named are the only fold-dependent texts outside the tree draft; the HOME draft carries its own variant.

**(f) Summary item (2):** true, as F1 above. One small point: "whatever the size of the web otherwise" is fine. The bound `S·(p+q)/(p+q−Δp)` is a bound on the sum of shares, that is, of masses over `(p+q)^N`, and the summary's "weighted number of formations reached" reads that way.

**(g) Other new sentences checked and true:**
- The INSTALL "Checked" assembly bullet: "two false and four overstated sentences" is reader A's 1 FALSE and 2 OVERSTATED plus mine, 1 and 2. Its description of what each reader read is accurate.
- README's last paragraph: "The first found every condition of `TreeThreshold`'s owner met on the placed files" matches reader A's summary, with one exception it notes: the separate-last-commit condition is pending until (2).1.

### (4) The figures in INSTALL's "Checked" against the receipts as they now stand

- **`payload-scratch-build.json`** (22:45:01, rebuilt on `1ea721a423`):
  - `unclean` is empty and all nine `with_axioms` are `{}`.
  - The counts are 13/17, 34/64, 41/83, 43/57, 78/96, 37/59, 7/7, 47/70 and 20/26. They match INSTALL's payload figures.
  - `ran` covers `DescriptionComplexity`, `HaltingGap`, `DescriptionPairing`, `SchemeFamily`, `SchemeUniversal`, `WebSubcritical` and `TreeWeb`; `TreeThreshold` and `TreeSubcritical` came from the cache.
  - The receipt carries no hash, so that it was built on `1ea721a423`'s bytes rather than the fold rests on the counts (78/96 and 37/59 are the payload state).
- **`fold-scratch-build.json`** (22:46:29, complete when read):
  - `unclean` is empty and all `with_axioms` are `{}`.
  - The counts are `TreeThreshold` 74/92, `TreeWeb` 38/60 and `TreeSubcritical` 7/7; the other six are as above. They match INSTALL.
  - `ran` covers `TreeThreshold`, `TreeWeb` and `TreeSubcritical`.
- **`audit/env-audit.log`** (22:46:37, complete, `exit 0`): nine modules. The only axiom-dependent constants are five `injEq` in `SchemeUniversal` and one in `TreeThreshold`, all on `propext`. This matches INSTALL's "Generated constants".
- **`payload-mathlib-run.txt`** (22:47:07, 77 bytes): mid-write. It ends after "== Representation.PerronGap (header pointer)". Skipped. INSTALL's Mathlib figures (112 constants, 61 theorems with 54 stated, and 21 constants with 15 theorems, on the three standard axioms) are unconfirmed against it until it completes.

### Can they go to the integrator once the two placeholders are filled?

- **README.md:** yes, once (2).1 to (2).5 hold, and preferably with the README §4 F14 nit ("no other proof") taken.
- **INSTALL.md:** yes, once (2).1 to (2).6 hold, (3b) is reworded, and the `ShortDescriptions` clause of (3d) is qualified. The drafts' and tree edit 4's pins (3a) must be regenerated against the final bytes, or step 3's own check fails. The Mathlib figures are confirmed only when `payload-mathlib-run.txt` is complete.
