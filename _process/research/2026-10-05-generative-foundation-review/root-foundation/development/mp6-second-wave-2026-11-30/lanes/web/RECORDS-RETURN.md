# Lane web: the implementer's check of the record drafts, and its registry texts

*AI-written, 30 November 2026. The GPT Astra implementer wrote the Lean and did not write the drafts; this is its answer to the last tasks (`LAST-TASKS.txt`).*

The single guarded rebuild passed after the `connected_total_bound` docstring change. Completeness of the formation list alone characterizes connection. The summed bound also needs `OneLink`, bounded covering out-lists, listed starts, a repetition-free formation list and the gap equation. The build reported 43 theorems, 57 declarations, `unclean = []` and `with_axioms = {}`. [Build receipt](build.json)

**WebSubcritical.lean SHA-256**  
`45ec6100133f0d557824babf4fc3693d362398c901ddf392e3fa94d7b3ebbdcb`

I corrected four points across the record, home paragraph, crosswalk and landed-record drafts.

- The fixed-target estimate uses bounded **in-degree**. The source and summed estimates use bounded **out-lists covering every in-link** and a list containing every start. The bound counts entries in that start list.
- The normalized probability reading requires `p+q > 0`. Under the fixed-target premises, the *upper bound* decays geometrically when `Δp < p+q`. The backward walk count is at most `Δ^n`.
- The shell proof uses the general first-moment equality and the cylinder **inequality**. The exact kept-chain equality has its own premise that every candidate lists `n` distinct positions below `N`.
- The scope text now distinguishes a bound on the expected number reached from a distribution of realized cluster sizes. It also identifies the shared-position path and three-leaf hub as witnesses for their respective failed premises.

I verified all 39 cited law declarations, all five dependency records and their proof uses, the chapter placement, and the proposed edit targets. The record statement is 296 characters and its validation scope is 447.

[REGISTRY.md](REGISTRY.md) contains the package row, the 206-character region note and six stock-text replacements. Each old passage occurs exactly once. Three belong to the sibling tree lane’s `TreeThreshold` revision.

I recommend **keeping one record**. The cylinder and first-moment equalities each have a law entry and searchable declaration aliases. The historical percolation citation remains marked unverified.

## Check of the whole-claim statement

I checked the rewritten statement, laws and hypotheses against the placed `Becoming.WebSubcritical`. The factors and inequality directions agree with Lean. I made the `D^n` multiplier explicit for both the source-event mass and the sum of first-arrival masses, where `D = p+q`. The source-event implication holds for arbitrary out-lists and candidate starts. Its converse uses coverage of every in-link at the same position and a list containing every start.

I corrected the claim that the chain law takes none of the link premises. A first arrival gives a kept chain with distinct formations. `OneLink` gives distinct recorded positions and allows both unused positions and the same endpoints at different positions. I also specified the Boolean starting configuration, the natural outcome weights and Boolean test for the general first-moment equality, and the distinct, in-range positions required for the exact kept-chain count.

I restricted the wall claims to the two fixed-target counterexamples at `Δ = 1` and `p = q = 1`. On the one-step course, the two-link path from its sole starting endpoint gives scaled mass `4 > 2` at distance two. On three steps, the three starting leaves with distinct positions into the hub give `14 > 8` at distance one.

I corrected the validation scope. The payload compiled the placed module, and the fold reused it by hash. Both receipts report 43 theorems and 57 declarations for web, an empty `unclean` list and empty axiom reports for all nine audited modules. The fold environment audit counted 121 web constants and reported no axiom dependencies for them. The draft still pins the earlier confirm-read file. The landing train updates that pin and binds the proofs to its core receipt. This check changed only the draft and this report, with no Lean run.
