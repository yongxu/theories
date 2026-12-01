# Brief for a cross-match reader: families across the regions

*29 November 2026. Written by the session "Theorem management strategy" for two Opus readers. Read `BRIEF.md` in this folder first: it says what the project is doing, why this map is made, the strict rules, the materials and the card format. Everything there applies to you, with the changes below.*

## Where the work stands

Ten regional readers each sorted one packet of the ledger's 4,679 record laws into law-kinds and wrote cards to `cards/P1.jsonl` … `cards/P10.jsonl`, and their reports to `returns/P1.md` … `returns/P10.md`. Each saw only its own packet. Your work is to match the kinds **across** packets into **families**, and to say of each family what would unite it.

Two of you divide the cards by their `pattern` field:

- **Matcher A** (the patterns the kernel already speaks of): `gfp-kept-region`, `lfp-reach-closure`, `bounded-descent-stops`, `pigeonhole-recurrence`, `factor-through-what-couples`, `no-judge-from-summary`, `diagonal`, `balance-conservation`, `drawdown-ends`, `independence-not-entails`, `simulation-refinement`, `composition-of-parts`.
- **Matcher B** (the regional patterns): `deadline-too-late`, `coarser-step-sampling`, `ordering-ranking`, `counting-enumeration`, `learning-identification`, `selection-among-units`, `transport-to-process`, `arithmetic-library`, `grammar-reading`, and every `other: …`.

Read all ten returns in full (they are short), then every card of your patterns. A reader may have filed a kind under a pattern that is yours by content; skim the other matcher's cards by `name` and `form.conclusion` for those and take what is plainly yours, saying so.

## What the kernel sessions have settled (do not re-propose; read `../KERNEL-REPLIES.md`)

- `Amounts.rests` is the general form of "a bounded falling quantity stops"; the kernel's whole-number rank laws are its finite-step corollaries, not the reverse.
- `Prelude.length_le_of_matched` and `Prelude.revisits_within` are more general than the kernel's counting laws; renaming them into the kernel is a relocation and is rejected.
- Every `*not_entails` already reaches `Kernel.Modal.ParamIndep.not_entails` by proof term. What remains there is three definitions of one predicate.
- Routing `Flow`'s balance through the kernel's pooled law is a relocation.
- The anti-ranking law has no true instance. The modules read and found **not** to be cases of the counting, summary and rank laws are listed in that page and in `/Users/ren/theories/tmp/round-a-1129/round-a-results.json` (`rejected`, `kernel_law_gap`) and `round-b-stage1-results.json` (`case_fit`). Check a proposed case against those lists before you write it.
- A known seam: about 165 core files speak only of levels over time (`Web` / `Flow`) and about 137 only of a `Process`. The kernel's viability, dissipation and control laws are on `Process`. A family whose members sit on both sides of that seam is worth more than one within a side; say which side each member is on.
- Row RA has two widened laws on its branch (not on main): a judge of a summary exists exactly where the answer is the same on each fibre, value-typed and on a sub-domain (`judge_alike_on`, `merged_refutes_judge`, `realized_judge_exact`), and a stabilization law for chains with only witnessed lower bounds (`witnessed_rank_stabilizes`). **Mark every law you find that is a case of either**; RA asked for that list and can fold them cheaply.

## Added after the readers returned

- **Read the digest, not the card files.** The ten readers wrote 778 cards (1.3 MB). `digest/A.md` and `digest/B.md` hold one compact entry per card (name, pattern, member count, carrier, conclusion, modules, key Lean names, the general law the reader named, its proposed union, what it needs from the kernel), grouped by pattern. Read your digest once in full, in chunks of about 150 lines, and open a full card with `grep '"card": "P3-020"' cards/P3.jsonl` only when you need its members or relations. 182 cards carry `other: …` patterns (many are witness bundles) and sit at the end of digest B.
- **Counts of how the cards were seen:** 453 rest on opened statements, about 320 on the records' words only; about 160 laws per packet are outside the core and not in `stmts.jsonl`. A family built on words-only cards must say so.
- **The question the map now has to answer.** Ren has reopened what "the kernel" should be. The working proposal is that the kernel is *found, not declared*: a law belongs in it when it is the uniting statement of a family that spans regions or carriers and is not itself a case of another kernel law; the notions it is stated in (reach and closure, traces, levels and balance, amounts, iteration) are its language; arithmetic and list lemmas are library and not kernel. So besides the families, give a table **"the kernel as found"** with three parts:
  1. families whose uniting statement is an existing anchor law (name it): the kernel confirmed, with the number of packets and modules the family spans;
  2. anchor laws for which the readers found no case, or only wrappers of an older lemma (the readers report `nat_pigeonhole_bounded` and `nat_stretch_balance` used by nothing, and the anchors' counting and stretch laws proved *from* `Prelude` lemmas);
  3. families that span regions or carriers and have **no** anchor: laws the kernel is missing. The readers' candidates include a least fixed point (reach / closure / hull as the least closed set), the fibre law generic in the kind of step and the type of the answer, the strict-excess drawdown corollary and the equality form of stretch balance, the Leibniz form of an equivalence, and a frontier law for orders containing an improvement relation. Test each against the statements; add what they missed.

  For each row say how many packets, modules and laws it rests on, and whether the count comes from statements you opened or from the cards.

## What to do

1. Group the cards of your patterns into families: kinds from different packets (or the same) that are one statement on different carriers, special cases of one statement, or parts that meet. Open Lean statements (through `stmts.jsonl`) before you join two kinds from different packets: two to four statements per family. A family joined from the cards' words alone must be marked so.
2. For each family write the **uniting statement**: carrier, premises, conclusion, in the common form, at the least generality that covers the members. Say whether it exists already (name and file:line), exists in a narrower form, or would be new. Say which members would become calls of it with their statements unchanged, and which would stay direct proofs because they are built cases.
3. Attack your own unions before you report them. For each, answer two questions in a sentence each: *does it gain anything* (would a proof body go, or is it the same statement moved or renamed?), and *is it provable as worded without axioms* (the core allows no `propext`, no `Classical.choice`, no `simp` or `omega`; an argument that builds an infinite run from a post-fixed point, or says "it never ends, so after some step nothing of a kind comes", does not transfer). Drop or mark the ones that fail.
4. Sort the surviving unions into three lists: **needs the kernel** (state what the kernel must carry, at what generality); **needs nothing from the kernel** (a general law of the ledger and its cases; say which modules it touches and whether any is held by row RA or KJ: `Kernel/*`, `Frame`, `Viability`, `Diagonal`, `EvaluativeIndependence`, `MultiScaleViability`, `PolyComposition*`, `OpenComposition`, `CommonResponse`, `Stock`, `Tower`, `RuleCapture`, `ClosedCapture`, and RA's case modules named in `BRIEF.md`); **restatements** (laws another module already proves, re-said: the general law, the restating laws, and whether the restating module's header says so).
5. List separately the kinds that stand alone in the whole map: regional laws with no relative. That list is a finding, not a failure.

## Output

- One file: `families/A.jsonl` or `families/B.jsonl` in this folder, one JSON object per family:

```json
{"family": "A-07", "name": "…", "pattern": "…",
 "uniting": {"carrier": "…", "premises": ["…"], "conclusion": "…", "strength": "…"},
 "exists": {"status": "yes | narrower | no", "name": "…", "where": "file:line"},
 "cards": ["P3-014", "P9-051"],
 "members": [{"law": "record#n", "module": "…", "side": "process | web-flow | both | other", "would": "become-a-call | stay-direct | already-calls", "lean": "…"}],
 "gains": "what proof bodies go, or 'nothing: a relocation'",
 "provable_axiom_free": "yes | no | unsure, and why",
 "list": "needs-kernel | needs-nothing | restatement | already-joined",
 "needs_from_kernel": "…",
 "held_by": "RA | KJ | none",
 "case_of_RA_widened_law": "judge | rank | no",
 "theorems_affected": 0,
 "seen": "statements-opened | cards-only",
 "note": "…"}
```

- Scratch under `scratch/matchA/` or `scratch/matchB/`. Also write your final report to `returns/matchA.md` or `returns/matchB.md`.
- **Size of the run, a stop and not a forecast:** the ten returns, the cards of your patterns, at most about 200 statements opened, about 100 tool calls. If you run out, report the families you reached and name the patterns you did not.
- Your final message, plain text: the families, most valuable first (value = proof bodies that would go, and joins across the Process / Web-Flow seam), each in three or four lines; the three lists with counts of laws and theorems; the cases of RA's two widened laws; the laws that stand alone; what the kernel would have to carry for the "needs the kernel" list, as a short ordered list; and what you could not check. Mark each claim READ, CARDS (from the cards' words) or INFERRED. Do not praise; where a count rests on the readers' sorting and not on statements you opened, say so.
