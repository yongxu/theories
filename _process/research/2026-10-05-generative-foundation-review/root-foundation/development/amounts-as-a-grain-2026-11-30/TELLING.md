# Amounts, told coherently with the root: the exact changes (spec, as applied)

30 November 2026. At [Ren's word](../../../../../../sources/15-codex-theory-conversations/2026-11-30-is-there-something-more-whole.md): "i think it is elegancy and coherence problem - address it". This page is the spec of a wording change. It changes no Lean statement, no theorem and no premise.

**What the first version got wrong.** It argued that amounts are "not a second kind beside relations" and that the unit is "supplied as a net's carrier, relation and class are". An independent reviewer (Opus, read-only) found that this swaps one frame for another and hides an asymmetry the theorems prove: the World's relations are represented both ways in the grammar, and its amounts are not. This version argues nothing about what kind of thing an amount is.

**The second read.** A second independent reviewer passed this version with changes, all taken in the text below: the one unit is the model's commitment and not a fact of the Lean; the selected relations do not give the *standings* (takes and gives are not covered); "beside" and "the counter's and not the world's" were narrowed to what the selection does; the still-world bullet was added to the reading; 08 §9's sentence keeps its tie to balance being derived; and the two paragraphs moved to the end of §8.6.

## The problem, narrowly

1. **"The root's second sort" contradicts the root.** The grammar has "one kind of symbol, a relation" ([01 §1](../../../../../../theories/becoming/chapters/01-ROOT.md#one-kind-of-symbol)). The numbers are the World model's, not the root's.
2. **Two true things are said apart and never joined.** The grammar counts (pairings keep count; a region's units are counted by a test). The World's balance "cannot be stated without amounts" (08 §7). Nothing says how these fit: the grammar's counts are of lists, and the World's levels are numbers its model holds.
3. **One sentence is loose.** "The weights are … a second sort the grammar has none of" says less clearly what the theorem says: `«广»` uses no weights, and the theorem ranges over every weighting.

## The changes

### A. The title (01 §8.6, `#r-amounts-by-unit-matchings`; the record of the same id)

- Before: *Amounts, the root's second sort: balance represented by selected unit matchings, not derived.*
- After: *Amounts, counted in a supplied unit: balance represented by selected unit matchings, not derived.*
- Record title zh, before: "数量为根之第二类：平衡由所选之单位配对表示，非推出". After: "数量，以所给之单位计之：平衡由所选之单位配对表示，非推出".
- A new history entry on the record. en: "30 November 2026: retitled at Ren's word. 'The root's second sort' becomes 'counted in a supplied unit'; the root has one kind of symbol and the numbers are the model's. No declaration, law or hypothesis changed." zh: "2026年11月30日：依 Ren 之言改题。「根之第二类」改为「以所给之单位计之」；根唯有一类符号，数乃模型之数。声明、律、假设皆未改。"

### B. The joint, a paragraph of facts (01 §8.6, at its end, after the standings theorem's "What is not shown")

> **How the grammar's counting and the World's amounts meet.** The grammar counts lists: a pairing under any relation keeps count (`«对之长»`), under the one it is exactly equal count (`«一之对»`), and a region's units are counted by a test (`«计»`). The World model takes its amounts as whole numbers in one unit commensurable across conditions, a modelling commitment ([above](#r-amounts-by-unit-matchings)). The matching that represents its balance is supplied, built from those numbers (`Flow.balances_iff_units`), and its selected relations do not give its standings ([above](#r-standings-not-read-off-the-occurrence-model)). So the grammar counts, and what the World's selected relations do not give is which numbers stand: those are the model's levels. The root itself has one kind of symbol, a relation ([§1](#one-kind-of-symbol)). [08 §7](08-METHOD.md#shared-laws-and-connectivity) puts the same seam as balance being represented both ways and not statable without amounts.

### C. A labelled reading (01 §8.6, directly after B)

> **Reading** [new]. *An amount as a count in a unit.* Read with that commitment, a level of `n` is `n` of something taken as one, and it is the model that takes it so, for every condition, before any theorem here is stated. The World's selected relations say the same at every finer unit, and in still worlds keep no more than the sign and the order of the standings ([above](#r-standings-not-read-off-the-occurrence-model)); a relation that reads a value, such as "standing is `n`", is not among them. So on this reading the unit is the counter's: the selection does not carry it. The reading is of the model's own whole-number levels, takes and gives; a World read in other amounts (`World.InAmounts`) and `Becoming.Amounts`, which need not be whole numbers, are outside it. It changes no theorem. A root in which unit occurrences and their residence are fixed by relations independent of the counts would change it.

### D. Three sentences brought to it

| # | Where | Before | After |
|---|---|---|---|
| 1 | `chapters/08-METHOD.md` §9, the bullet *A faithful carrying of a domain's law* | "Until that sort is derived from relations, this is conceded there." | "Until the counts are fixed by relations independent of them, and balance derived, this is conceded there." |
| 2 | `chapters/07-SIGNIFICANCE.md`, the theorem *On its own carrier* | "The weights are amounts assigned to what is admitted, a second sort the grammar has none of (`Becoming.Weighting.grammar_widens_iff_every_positive`)." | "The weights are amounts assigned to what is admitted; `«广»` uses none, and the theorem ranges over every such weighting (`Becoming.Weighting.grammar_widens_iff_every_positive`)." |
| 3 | `review/LOGIC.md`, the paragraph on the same theorem | "the weights being a second sort the grammar has none of" | "`«广»` using no weights and the theorem ranging over every such weighting" |

The record `widening-as-what-every-positive-weighting-ranks` carries row 2's sentence as a law text. en: as row 2, without the declaration name. zh, before: "权重是赋予所接纳者之量，为文法所无的第二种类。" After: "权重是赋予所接纳者之量；「广」不用权重，定理遍及每个这样的加权。"

### E. The atlas and the regions note

| Where | Before | After |
|---|---|---|
| `atlas/entries/correspondences.json`, two `says` quoting the title | "…'Amounts, the root's second sort: balance represented by selected unit matchings, not derived.'" and "…'Amounts, the root's second sort'." | the same with "counted in a supplied unit" for "the root's second sort" |
| the same, two `says` quoting 08 §9 | "Until that sort is derived from relations, this is conceded there." | "Until the counts are fixed by relations independent of them, and balance derived, this is conceded there." |
| the same, one `reading` | "amounts are a second sort its relations do not give, which is conceded" | "amounts are numbers its selected relations do not give, which is conceded" |
| the same, one `reading` | "amounts are named as the root's second sort" | "amounts are named as numbers the model holds beside its relations" |
| `results/data/regions.json`, the note of `UnitMatchings` | "amounts, the root's second sort, by their interface" | "amounts, counted in a supplied unit, by their interface" |

## Left as they are, on purpose

- "Balance, represented and not derived", wherever it is said (01 §7; 08 §7's table and sentence, which `tools/research/spine.py` holds word for word; the theory graph's strip; `THE-THEORY-OF-BECOMING.md`). It is the fact, and it is checked.
- 08 §7's "which the grammar represents both ways and cannot state without amounts": B now says what it means.
- 01's head, which says the World's representation fails on its amounts. It is true and stays.
- The record's earlier history entry, the October design's verdict, the study folders and `sources/`: each in the wording of its date.

## Owed outside this change

- **Lean, comment only, five places:** `UnitMatchings.lean` (head, twice), `Weightings.lean` (the docstring of `grammar_widens_iff_every_positive`), `ModelStatements.lean` ("outside the second sort's interface"), `Becoming.lean` (the line for `Becoming.UnitMatchings`), and the package's `README.md` and `README.zh.md` rows for `UnitMatchings`. A comment edit changes a module's bytes and so its receipt, so it rides a train with a core run. Offered to row NP.
- **Generated pages:** by the train's render.
- **The decision register.** The reading is labelled `[new]`, as chapters 03, 05, 07 and 08 label readings added since the register's last entry. By the letter of 08 ("numbered D1–D69") it would be D70, with its entry in both editions of the register. Left to the register's keeper to say.

## What would count against the change

- A clause of B that says more than the declaration it cites, or a clause of C that contradicts a theorem.
- A page that, after the change, still says "the root's second sort" outside history.
- A check that holds one of the changed sentences word for word.
