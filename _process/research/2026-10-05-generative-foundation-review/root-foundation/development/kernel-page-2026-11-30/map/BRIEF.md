# Brief for a regional reader: the map of law families

*29 November 2026. Written by the session "Theorem management strategy" for ten Opus readers, one packet each. Filed beside the packets and the returns.*

## What we are doing, and why this read

The project (read `/Users/ren/theories/AGENTS.md`, the section "What we are doing" and rules 1, 2, 4) maps 道理 / wisdom formally: a small kernel of invariant laws in Lean 4, with everything else a case of it. The core package now holds 22,829 machine-checked theorems in 474 modules. They all compile; that is not in question. A survey today found that the stock is filed but not joined: the same law is often proved several times in different vocabularies, parts of one module restate parts of another, and only 151 theorems reach the kernel's five anchor files by proof term.

Ren's instruction of today: bring the kernel to its best form first, and find where the pieces of the ledger are duplicates of each other or connect in part, so they can be united. This read builds the map for that. Its unit is the **law**, not the module and not the theorem: the 622 result records split the stock into 4,679 laws, each a sentence with the Lean declarations behind it. Ten readers each take one packet of 370 to 570 laws and sort them into **law-kinds**; two further readers then match the kinds across packets.

What the map is for: (a) telling the two kernel sessions what general statements the ledger needs, at what generality; (b) a list of unions (several proofs replaced by one law and its cases) to build after the kernel is frozen. A union counts only if the special proof would go and the general law would be its reason (the board's rule 9: "generalize below, not beside"). Two results that merely look alike in words are not a union; say what the common statement would be.

## Strict rules

- Read-only on the repository. Do not edit, create or delete anything outside the two places named below. No commits. Do not run Lean, `lake`, `make`, the gate or any test: the machine is heavily loaded and nothing here needs a build. `python3`, `grep` and `sed -n` on files are fine.
- Write exactly one output file: `/Users/ren/theories/tmp/theorem-stock-survey-2026-11-29/map/cards/<PACKET>.jsonl`. Scratch, if any, under `/Users/ren/theories/tmp/theorem-stock-survey-2026-11-29/map/scratch/<PACKET>/`.
- Do not spawn further agents.
- **Size of the run. This is a stop, not a forecast.** Read your packet's `.md` once in full (it is 200 to 310 KB; its lines are long, so read it in chunks of about 200 lines). Open Lean statements only through `stmts.jsonl` (grep by name) or `sed -n` on a few lines of a source file; do not read whole Lean files. Open at most about 150 statements. Aim to finish within about 80 tool calls. If you are running out, write cards for what you have read and say plainly which records you did not reach. An earlier read of this kind used fifteen times the tokens it had said it would.

## Your materials

All under `/Users/ren/theories/tmp/theorem-stock-survey-2026-11-29/map/`:

- `packets/<PACKET>.md`: your laws, grouped by record. Each line: the law's id (`record-id#n`), its main module, the law in the record's words, and up to eight of its Lean declarations. `packets/<PACKET>.jsonl` has the same with every declaration.
- `stmts.jsonl`: one line per theorem of the core: `name`, `mod`, `file`, `line`, `stmt` (the statement text from the source), `proof_lines`, `used_by` (how many theorems use it by proof term). Example: `grep -m1 '"name": "Becoming.Flow.family_excess_ends"' stmts.jsonl`. Sources are at `/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/<file>`.
- `skeleton-clusters.jsonl`: 138 groups of theorems in two or more modules whose statements are identical once every name is abstracted. Evidence, not a verdict.
- `unrecorded-by-module.json`: theorems no record law names, by module (7,068 in all). Glance at the entries for your packet's main modules; if a law-kind you found plainly continues there, say so on the card. Do not sort them.
- Prior work, read first (12 KB): `/Users/ren/theories/_process/research/2026-10-05-generative-foundation-review/root-foundation/development/connections-across-the-parts-2026-11-23/NOTE.md`. Seven themes of connections found on 23 November, each marked proved or candidate. Use its findings; do not re-derive them; say on a card where it already has the connection.

## What already exists as a general law (so you can name it)

**The five anchor files** (`Becoming/Kernel/*.lean`, about 116 theorems):

- `Modal`: the relational box and closure (`Box`, `Closed`); a summary is exact exactly where the answer is the same on each fibre (`exactSummary_iff_fibers`, `factorizing_cert_iff_closed`); a law that does not read a parameter cannot entail a target on it (`ParamIndep.not_entails`, `Closed.not_entails`); the greatest fixed point of a monotone operator on predicates (`Gfp`, `gfp_greatest`, `gfp_postfixed`, `gfp_fixed`, `gfp_step_viability_iff_cert`, `postFixed_trace_preserved`). No least fixed point.
- `DissipativeOpen`: a storage that falls by at least the draw less the supply, summed along a trace and over a stretch (`storage_trace_le`, `nat_stretch_balance`); coupling of components around a cycle.
- `Enriched`: quasi-distances valued in an ordered scale, non-expansion under a map (data-processing: `IsScaleDPI`), simulation (`VSimulation`), no single ranking across crossed contexts, a monotone chain of bounded rank stabilizes (`BoundedRankChain.stabilizes`, `monotone_chain_stabilizes_within`), `iterMap`.
- `Diagonal`: Lawvere's diagonal: a family that says of each of its members something about itself misses one (`gap_unsaid`, `stock_unheld`).
- `FiniteCounting`: pigeonhole and separation counting (`nat_pigeonhole_bounded`, `card_lower_bound_of_pairwise_sep`, `no_injective_into_shorter_list`), phase packing.

**General laws in the older modules that many proofs already use:**

- reachability and what is kept: `Frame.Run`, `Reach`, `Invariant`, `WithinClosure`; the grammar's `«及»`, `«所闭»`, `«生生»` (which is a `Gfp`); `Viability.Certificate.kernel`, `kernel_largest`; `PredicateIteration.iter_largest`;
- finite recurrence: `Prelude.revisits_within`, `Prelude.length_le_of_matched`, `Population.length_le_of_sub`; iteration `Recurrence.Law.orbit_add`;
- descent: `Renewal.falls_not_recurring`, `Amounts.rests`;
- balance and drawdown: `Flow.Balances`, `Flow.total_*`, `Stock.Balanced`, `Flow.family_excess_ends` and `Flow.joint_excess_ends` (in `Continuation`);
- reading and summaries: `ProjectedLaws.reduced_law_exists_iff`, `Learning.goAlike_iff_lumped`, `Identification.bounded_agree`;
- moving a law onto a process: `Assurance.trace_ofMap_iff`, `trace_ofPartial_iff`;
- independence: `EvaluativeIndependence.Independent.not_entails` and five siblings.

The two kernel sessions have already claimed, so do not re-propose as new: results re-proved through the anchors in `Refinement`, `Listing`, `UnitMatchings`, `Presentations`, `Granularity`, `Learning`, `IdentificationRuns`, `Undecided`, `LoopReturn`, `Training`, `ReflexivePrediction`, `GuardHorizon`, `Readout`, `Courses`, `PartialReadout`, `Regrouping`, `Laws`, `MoveFormation`; `Viability.kernel_step_iff`; `Iteration.iter_iff_gfp`; the `Viability` and `Diagonal` twins. You may still card these laws; mark them `claimed`.

## What to do

1. Read the 23 November note and your packet.
2. Sort your laws into **law-kinds**. A law-kind is one statement in a common form that several of your laws are versions of: the same statement on another carrier, a special case, the same law restated for a process or a trace, or a witness of the same premise being needed. Expect roughly 60 to 150 kinds for a packet; a kind with one member is fine when the law stands alone. Every law of your packet belongs to exactly one card, except that a record law which plainly states two different things may be listed in two cards with a note.
3. For each kind, open enough Lean statements (two to five) to be sure the members really say the same thing, and say on the card what you opened. Where you sorted from the record's words alone, mark it so. Do not report a match from names.
4. Where part of one module's laws meets part of another's, that is a finding in itself: card it at the level of the laws that meet, and name both modules.
5. Write one JSON object per line to your output file, in this form:

```json
{"card": "P7-012",
 "name": "an excess of draw over renewal ends what depends on the stock",
 "form": {"carrier": "a flow on a web with levels in Nat",
          "premises": ["balance", "activity needs support", "renewal gated at a need m"],
          "conclusion": "n steps of excess from a stock below n + m end what needs it at m or more",
          "strength": "sufficient"},
 "pattern": "drawdown-ends",
 "members": ["record-id#3", "other-record#1"],
 "lean": ["Becoming.Flow.family_excess_ends", "Becoming.Web.Whole.family_excess_ends"],
 "modules": ["Becoming.Continuation", "Becoming.Wholes"],
 "relations": [{"to": "Becoming.Flow.family_excess_ends", "kind": "special-case-of", "evidence": "opened both statements; Wholes instantiates the family as the parts"}],
 "general_law": {"name": "Becoming.Flow.family_excess_ends", "where": "Continuation.lean:412", "members_call_it": "some"},
 "union": "what one statement would cover the members, or null when they already derive from one law or stand alone",
 "needs_from_kernel": "none, or the statement the kernel would have to carry and at what generality",
 "standing": "law | witness | library | restatement | mixed",
 "claimed": false,
 "seen": "statements-opened | record-words-only",
 "note": "anything a matcher must know: a false friend, a premise that differs, the 23 Nov note's entry"}
```

- `strength`: `iff`, `sufficient`, `necessary`, `impossibility`, `witness` (a built case showing a premise is needed or an outcome possible), `definition`.
- `pattern`: choose one of `gfp-kept-region`, `lfp-reach-closure`, `bounded-descent-stops`, `pigeonhole-recurrence`, `factor-through-what-couples`, `no-judge-from-summary`, `diagonal`, `balance-conservation`, `drawdown-ends`, `deadline-too-late`, `independence-not-entails`, `simulation-refinement`, `composition-of-parts`, `coarser-step-sampling`, `ordering-ranking`, `counting-enumeration`, `learning-identification`, `selection-among-units`, `transport-to-process`, `arithmetic-library`, `grammar-reading`, or `other: <three words>`. The matchers group by this field first, so prefer a listed value where one fits and do not stretch one where none does.
- `relations[].kind`: `identical-statement`, `same-law-other-carrier`, `special-case-of`, `generalizes`, `overlaps-in-part`, `witness-for`, `restates-on-process`. `to` is a theorem name, a law id, or one of your own card ids.
- `general_law.members_call_it`: `all`, `some` or `none`, judged from the statements and, where you can, from `used_by` and the proof-use print at `/Users/ren/theories/theories/becoming/results/atlas/proof-uses/<Module>.jsonl` (rows `{"name","uses":[…]}`).
- `standing`: your reading of what the members are. `library` is arithmetic or list algebra forced by the no-axiom rule. `restatement` is a law another module already proves, re-said.

6. Your final message, as plain text: how many laws and records you covered and how many you did not; the number of cards; the ten largest kinds with their member counts; the unions you think are real, most valuable first, each with the common statement in one sentence, the modules it would join, and what stands in the way (carrier types, a definition to re-base, the core's strict no-axiom rule, which rules out a classical argument such as "never ends, so some step after which nothing of a kind comes"); every place where part of one module meets part of another; what you would tell the kernel sessions; and what you are unsure of. Mark each claim READ (you opened the statement), WORDS (from the record's sentence only) or INFERRED. Be exact about premises. Do not praise, and do not report a clean number where the method is weak.
