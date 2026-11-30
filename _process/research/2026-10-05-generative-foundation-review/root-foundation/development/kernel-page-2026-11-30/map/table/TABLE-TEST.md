# The table of laws against ways of putting systems together: the test, frozen before it is run

*29 November 2026, the session "Theorem management strategy", at Ren's word "Yes, run it". Written before either reader has seen the sheet. The session proposed to Ren that most of the ledger's laws are cells of one table: a kernel law, and a way of putting systems together under which that law is kept, is kept on a condition, or fails. This page fixes the table and what would count for and against that claim. It is not edited after the readers start; what is learned afterwards goes in `TABLE-RESULT.md`.*

## The claim under test

Most laws of the ledger say how one of a short list of laws behaves when systems are put together in one of a short list of ways.

## The table

**Rows: whose behaviour the law is about.**

| Row | The law |
|---|---|
| `reach` | what a closed (invariant) predicate keeps along everything reached |
| `kept` | the greatest kept region: where a guard never fails; viability; certificates |
| `balance` | balance or conservation of a level, a stock or a count over steps |
| `descent` | a bounded quantity that falls cannot fall without end; rest, stabilization |
| `drawdown` | draw exceeding renewal runs a stock below a need and ends what depends on it |
| `judge` | what can be read or decided through a summary, a record or an observation; a law carried through a projection exactly where the fibres agree |
| `alike` | what does not couple in makes no difference: courses stay alike off the closure of their difference; blindness beyond a coupling |
| `lock` | a selection whose rule is shaped by what it selects holds itself in place |
| `firewall` | a law that does not read a parameter cannot settle a question about it |
| `diagonal` | a family that speaks of its own members misses one |
| `count` | finite recurrence and counting: pigeonhole, a list bounds what it holds |
| `late` | a deadline: after a point of no return a turn or a reading comes too late |
| `other` | a law, but none of the above (the reader names it in a few words) |
| `nolaw` | not a law: a definition, a reading of the grammar on a model, library arithmetic, a bundle of examples with no law |

**Columns: what is put together.**

| Column | Meaning |
|---|---|
| `one` | nothing is put together: a property of one system at one step, or a static fact |
| `run` | steps end to end on one clock: from a step to a stretch, a run, an iteration |
| `clock` | a change of clock: sampling at coarser steps, blocks, stuttering, re-timing, reordering, delay |
| `parts` | several parts side by side: a product, a joint plan, a pool, a family, a network, a coupling between parts; from the parts to the whole or back |
| `scale` | a fine system and a coarse one: a summary, a projection, a lumping, a quotient, a description, a simulation |
| `open` | a system and what lies beyond it: exchange with an environment, enclosure, an open interface, what enters from outside |
| `rule` | the rule itself changes or passes on: learning, revision, selection among rules, shaping of a rule, handoff to a successor |

**Verdict in the cell.** `holds` (the property of the whole, the stretch or the coarse follows) · `iff` (an exact condition) · `needs` (a built case shows a premise is needed) · `fails` (shown not to carry over) · `base` (the law itself, with nothing put together) · `na`.

## How it is run

Two Opus readers each place all 778 law-kinds of the map, alone, from one line per kind (name, carrier, premises, conclusion, modules). One reads the sheet in order, the other in reverse. Neither is told what result is hoped for; each is told that "does not fit" is a full answer. A kind that is a bundle of witnesses is placed by the law it witnesses, with verdict `needs` or `fails`.

## What counts, fixed now

Counted on the laws of the core (4,183 of the 4,681; the periphery's laws were sorted from words only and are reported apart), each kind weighted by its number of member laws, and separately by kinds.

- **A named row:** any row except `other` and `nolaw`.
- **A putting-together column:** `clock`, `parts`, `scale`, `open`, `rule`. The column `run` is reported on its own, since nearly every law about change joins steps into a run and counting it would make the claim easy.

| Outcome | Condition (all must hold) |
|---|---|
| **The table holds** | at least 60% of core laws in a named row; at least 50% of those in a putting-together column; the two readers give the same row for at least 60% of kinds and the same column for at least 50% |
| **The table fails** | fewer than 35% of core laws in a named row, or the readers agree on the row for fewer than 40% of kinds |
| **Partial** | anything between; then report which rows and columns carry the stock, and which `other` laws recur |

Where the readers disagree, a law counts toward a row or column only if both put it there; the report gives the figure for each reader and for both.

## What would also be learned

- `other` laws that recur across packets are rows the kernel list is missing.
- Rows with almost nothing in the putting-together columns are laws nobody has composed yet; empty cells in a well-filled row are the frontier.
- A row with many `needs` and `fails` and few `holds` is a law known mostly by its limits.
- If the readers cannot agree on rows, the rows are not sharp enough to be a kernel list, whatever the totals say.
