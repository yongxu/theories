# Row DT: what the train does with this payload

*AI-written, 30 November 2026. The payload branch is `claude/deeper-themes-20261130`, with main merged in after TR-30N (`38c407730`) and after row QL (`ece5d3b10`).*

**On the branch already:**
- Eleven core modules under `Becoming/`: `OpeningCarrier`, `RenewalOpening`, `FormedKinds`, `RecordExtension`, `WideningOrder`, `ReadingAge`, `FixedShareReading`, `CensusFirewall`, `ReadingNoise`, `ReadingWindow` and `RuleAndWeighing`. [The page](../THE-DEEPER-THREE.md) says what each proves.
- Folds into existing modules, with every existing signature unchanged:
  - `KeepingWidening`, `Novelty`, `EventualWideningInstances` and `ComparingCourses` now call the new laws;
  - `Retaining` and `Feedback` share `Flow.level_eq_of_even_members`;
  - five `GuardHorizon` declarations moved to `Keeping` under the same names, because a core module may not import `GuardHorizon`.
- The two records whose bindings the move changes, `when-to-inquire-and-when-to-respond` and `a-response-common-over-a-reading`, and the chapter sentences in 03 and 08 that named the moved declarations.
- The registration: eleven root imports, eleven names in `CORE`, eleven `README.md` rows and eleven `regions.json` entries. The architecture counts are main's plus eleven (509 closure, 488 core).

**Left to the train, in order:**
1. **Core run, receipts and proof uses.** Run the core run, then the package receipts, then `tools/research/proof_uses.py`. Then repin the bindings. Every record bound to a file this payload edits (`Feedback`, `Retaining`, `Keeping`, `GuardHorizon`, `CommonResponse` and the chapters) carries the old hash until that repin.
2. **Install the records.** Copy each [`records/<id>.json`](records/) to `theories/becoming/results/records/<id>.json`. Eight are new: `where-two-classmates-split`, `what-does-not-end-holds-room`, `the-cost-of-acting-on-old-readings`, `how-much-of-a-fresh-reading-keeps-a-margin`, `when-an-older-reading-helps`, `renewal-from-an-opening`, `comparing-courses-by-keeping-widening` and `counted-levels-that-carry-an-opening`. Six replace existing records: `feedback-and-reach`, `when-to-inquire-and-when-to-respond`, `a-response-common-over-a-reading`, `what-holding-for-a-reading-is-worth`, `eventual-widening` and `what-keeping-widening-needs`.
   - Main's edits to the six since the drafts were written were hash repins only. They are merged into these copies.
   - Set `status` as the train sets it for checked records, and bind the proofs to the receipt.
   - [CHANGES.md](CHANGES.md) lists every field changed and every field whose Chinese is owed.
3. **Homes.** Make the ten insertions and the nine sentence replacements in [HOMES.md](HOMES.md), in its order. On the merged tip, every replaced passage is present once, and every anchor and position it names exists.
4. **Chinese.** Supply it at the fields CHANGES.md marks and for the English of HOMES.md's passages. [FIN-K-PROPOSAL.md](FIN-K-PROPOSAL.md) is an optional precision for one inherited law. The install keeps that law as it is.
5. **Render, then the gate.**

**Checked:**
- The drafts were read once by an independent reader ([READ.md](READ.md)), and every finding was applied ([REPORT.md](REPORT.md)).
- Before the merge, the scoped record check failed only on stale receipt bindings ([scoped check](scratch/scoped-check.json)).
- After both merges, the queued scratch build compiled the 509-module closure. The 21 modules it named, which are the eleven new ones, the nine edited ones and the root, returned `unclean: []` and empty axiom reports. The eleven new modules hold 136 theorems.
- No core run, gate, render or full suite was run. Those belong to the train.
