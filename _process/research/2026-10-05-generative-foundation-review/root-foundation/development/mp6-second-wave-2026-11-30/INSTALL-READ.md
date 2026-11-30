# Row MP6: the independent read of the install (steps 3 to 6)

*AI-written, 1 December 2026, by an Opus reader who wrote none of the install, the drafts or the script. Read at commit `07bcf453f0` (the install as first committed on `claude/mp6-install-20261201`, on the train's `2460c9a11a`). The report is kept as returned, but for one quoted chapter sentence set as code, so that the link inside it is not read as a link of this page. What was done with it is in [INSTALL.md](INSTALL.md#installed-on-the-train-1-december-2026-steps-3-to-6); the reader's confirm of that one change is the last section here.*

**Verdict: ready to merge.** There are 0 FALSE, 0 DANGLING, 0 MISPLACED and 0 FORMAT findings. Three NOTEs follow for the integrator.

**What I read and did.** I read the commit's file list. I read the three chapters at `2460c9a11a` against the worktree, the four `HOME-draft.txt` files, the four `crosswalk-edits.json` files and `INSTALL.md` from "Left to the batch" on. I read the English fields that changed in the six landed records, and the relations and scope fields of the six new records. Among the untouched neighbours I read the `#r-readings-within-what-they-read` paragraph and record, the `#r-rising-events-hold-together` paragraph, and the `rate-of-a-nonnegative-web-read-off-positive-profiles` paragraph and record. I hashed `TreeWeb.lean` and looked it up in the core receipt.

I did not read `install.py`, the Chinese fields, the full new record files, or any chapter outside 03, 05, 07 and 08, apart from one grep of chapters for "halting" and "universal machine". The only scripts I ran were read-only Python checkers in the scratchpad.

## 1. Chapters

I rebuilt each chapter from three parts: the base file at `2460c9a11a`, the draft paragraphs cut from `HOME-draft.txt`, and the drafts' old/new line edits applied. For 03, 05 and 08 the result is byte-identical to the installed file. That settles exact text, order and blank lines in one check. Draft headers, "Paragraph N" labels, separators and the tree draft's "if placed with the payload" variant are not in the chapters.

- **03:** the three halt paragraphs sit in order after the `#r-partial-recursive-codes-have-a-universal-member-under-the-length-first-pairing` paragraph and before `#r-prefix-free-words-…`, with one blank line on each side.
- **05:** the web paragraph and its **Reading.** sit after the rising-events paragraph and above the tree-floor paragraph. The tree group comes next: a paragraph, two bullets with blank lines around them, and a closing paragraph. It sits after the tree-floor **Reading.** and before `#r-tree-reach-below-the-threshold-…`.
- **08:** the perron3 group (an opening paragraph, six bullets, "Instances", and a closing "The main declarations…" paragraph) sits after the k-steps paragraph and before `<a id="what-a-summary-keeps"></a>`.
- **Markdown:** structure is intact, and the six new anchors collide with nothing in their chapters. No duplicate `<a id>` was found in 03, 05 or 08.
- **The fold is on the train:** `share_le_first_moment` is in `TreeWeb.lean:692` and `TreeSubcritical` imports `Becoming.TreeWeb`. So the draft's fold text, the bullet on the moved bound, is the right one.

## 2. Line edits

- The seven that should be in are in, each exactly as drafted: halt 1 and 2 (03, lines 303 and 297), tree 1 and 2 (05 line 159), and perron3 C1 (08 line 318) plus C2 and C3 (08 line 575).
- Halt 3 is not applied. Its old sentence "Lawvere's fixed point as an unfolding; coding and provability are not stated." occurs once, and its new text occurs nowhere.
- Web's rising-events edit is not applied. "No threshold for a whole web, giant component, critical kept share or limit in `n` is stated (…)" still occurs once, and the new text occurs nowhere.

## 3. What was left out

- None of `readings-within-what-they-read`, `rate-of-a-nonnegative-web-read-off-positive-profiles` or `rising-events-hold-together` is in the commit's file list.
- In the crosswalk, `cx-oi-anekanta` is unchanged, which confirms halt edit 1 was skipped. In `cx-dpc-long-run-undecidable` only `reading/en` changed (halt 2); its `targets[3]` is unchanged, which confirms halt 3 was skipped.
- The other crosswalk changes are exactly web 1–5, tree 1–2 and perron3 1. `cx-dpc-percolation` now lists its targets as rising-events, tree-floor, thresholds-of-waiting, the web record, then the tree record. That means web's target was appended before tree's.

## 4. Does anything now say something false or dangling?

Nothing installed describes what an untouched record "now says". No link or name points at text that exists only in a skipped edit. Each untouched neighbour can stand beside the installed text as it is.

- **NOTE (incomplete, not a clash): the halting tension.** The untouched record `readings-within-what-they-read` (`does_not_show`) says: "Gödel's incompleteness and the halting problem lie outside its laws: arithmetic coding and provability are not stated." The same sentence is quoted in `cx-dpc-long-run-undecidable` `targets[3]`, and `cx-oi-anekanta` `targets[2]` says "Gödel and halting lie outside its laws."
  - Beside these now sit two installed sentences:
    - 03 line 309: ``This is the kernel's `claims_gap` read at "member `e` halts on `x`" … (the [readings' diagonal](#r-readings-within-what-they-read) at halting)``.
    - The applied crosswalk `reading/en` of `cx-dpc-long-run-undecidable`: "A numbered family of the core has a member universal under word'' whose halting no member decides (…)".
  - Both stay true together. The readings record's own statements never mention halting, and `Becoming.Diagonal.claims_gap` is `Kernel.Diagonal.claims_gap` re-exported (`Diagonal.lean:106–107`).
  - Still, a reader who follows the link lands on "halting … lies outside its laws". Within `cx-dpc-long-run-undecidable` the reading and `targets[3]` read in tension.
  - Smallest fix: none on this branch. The owner's yes to halt record edit 1 with crosswalk edits 1 and 3 resolves it.
- **NOTE (incomplete): rising-events vs the web paragraph.** "No threshold for a whole web, giant component, critical kept share or limit in `n` is stated" stays true. The web paragraph and its Reading state only a fixed-target upper bound and a finite expected-count bound, and name no threshold. Web crosswalk edits 2, 4 and 5 keep those things open, and edit 5 keeps "with no threshold for a whole web" verbatim.
- **NOTE (stale, not contradicted): the untouched rate record.** Two of its sentences are now out of date:
  - Its `next_delta` asks to identify "the primitivity premise with Matrix.IsPrimitive, once those modules are compiled at the pin". The new perron record's `laws/0` does this.
  - Its `does_not_show` says "the irreducible but imprimitive case, are not shown there either", where "there" is the gap record. That stays literally true, because the gap record now only points onward.
  - The rest checks out:
    - Its 08 paragraph, "It does not show the Perron root simple or strictly dominant…", stays true.
    - Every phrase quoted from the Loops cell in `cx-asc-compounding-channels` `targets[5]` is still present verbatim in the new cell.
    - The new cell keeps "a primitive one's root is a simple root" under Perron–Frobenius, while the perron3 paragraph says the simple root "remain[s] open here". Those two agree.

## 5. Tree landed-record edits 4 and 5 are present as drafted

In `tree-reach-keeps-a-floor-exactly-where-kept-outweighs-dropped.json`:

- `references[2]` = `{path: …/Becoming/TreeWeb.lean, role: proof, sha256: b2bde838588846f432f433029f22b93a9f26b1f61105f0616ec834ecc5b37841, declarations: [Becoming.TreeThreshold.share_le_first_moment]}`.
- `proof_bindings[1]` = `{source: …/Becoming/TreeWeb.lean, receipt: …/becoming-verification.json, sha256_pointer: /source_sha256/Becoming.TreeWeb, success_pointer: /status, success_value: passed}`.
- This pin already matches. The worktree's `TreeWeb.lean` hashes to `b2bde838…`, and the receipt at this commit has the same value at `/source_sha256/Becoming.TreeWeb`, with status `passed`.
- The record's older pins are stale, as expected:
  - `references[0]` (`TreeThreshold.lean`, `b9c99ed60d5e…`) against the current file and receipt value `ac1e02c4…`.
  - `references[1]` (the receipt, `baf5506060fc…`) against the current receipt's `9d11d394…`.

## 6. Other things the integrator should know

- **NOTE: sentences that go stale on repin.** Several drafted `validation_scope` sentences are about the moment before the train acts. After the repin and binding they become false or out of date, so rewrite them then:
  - `every-kind-breeding-into-every-kind-settles-with-a-gap-below-the-root`: "These bytes differ from the source currently pinned by this record. The MP6 landing train repins the reference…"
  - `every-kind-breeding-into-every-kind-in-k-steps-settles-at-every-step`: "The MP6 landing train repins those references…"
  - Both tree records and all six new records: "The train that lands MP6 runs the core verification and binds the installed proofs to its receipt" and similar. The core run is already `2460c9a11a`.
- **Nothing stray.** The commit touches 17 paths: the three chapters, the two atlas files, six new records and six landed records. Each is one of the five kinds of change in your brief.

## Confirm of the one change made after this read

*The change: from note 6 above, the two sentences that say the placed bytes differ from a record's pins were removed from the `validation_scope` of the two every-kind records, since they turn false the moment the train re-points; nothing else. The same reader, on the uncommitted diff:*

**Confirmed.**

- **(a) The diff is clean.** `git diff` shows only the two records, one line each. The removed text is exactly " These bytes differ from the source currently pinned by this record." and " The placed PerronPrimitive.lean and PerronGap.lean bytes differ from this record's current pins." Both files still parse as JSON. Neither scope has a doubled space, and each sentence join reads cleanly: "…for the placed PerronGap.lean. The MP6 landing train repins…" and "…and both dependencies. The MP6 landing train repins…".
- **(b) Both scopes are true before and after the repin.** Every remaining sentence is either history (MP2/MP4 compiles, TR-30E/TR-30H, the bindings as landed, the MP6 header-only change, `payload-mathlib.txt`) or describes what the train will do. After the repin, "The landed record binds PerronGap to the passed perron-gap-verification.json package receipt" still holds as a statement about how it landed. The k-steps record's "Its proof bindings name the passed perron-primitive-verification.json, perron-gap-verification.json and perron-verification.json" still holds too, because the receipt files keep those names. "Perron.lean is unchanged" agrees with only Primitive and Gap being repinned.
- **(c) The "train that lands MP6 runs…" sentences can stay.** None of them becomes false after the landing. The core run (`2460c9a11a`) is already part of that train, so the sentence describes what the landing did. Two of them depend on the integrator actually doing the binding they name:
  - The irreducible record says "binds this proof to representation/perron-irreducible-verification…".
  - The k-steps record says "repins those references … to the refreshed … receipts, respectively".

  If either step is skipped, that sentence would be false.
