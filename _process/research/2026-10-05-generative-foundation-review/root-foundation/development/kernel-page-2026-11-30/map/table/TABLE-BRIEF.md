# Brief for a placement reader

*29 November 2026. Two readers get this same brief and work alone.*

## What this is

A Lean 4 research repository (`/Users/ren/theories`; its aim is in `AGENTS.md`, "What we are doing") holds about 22,800 machine-checked theorems. Earlier today twelve readers sorted the laws of its 622 result records into 778 **law-kinds**: each kind is one statement in a common form (a carrier, premises, a conclusion) with the record laws that are versions of it.

A classification of these kinds is being **tested**. The test and its pass and fail conditions were written down before you started and are in `TABLE-TEST.md` beside this brief. Read that page first: it defines fourteen **rows** (whose behaviour a law is about) and seven **columns** (what is put together), and a **verdict**.

Your work is to place every kind in one row and one column, honestly. The test is only worth running if it can fail. "This kind fits none of the rows" (`other`, with a name) and "nothing is put together here" (`one`) and "this is not a law" (`nolaw`) are full answers and are expected often. Do not stretch a kind into a row because its words echo the row's name; place it by what its conclusion says. You are not told how the other reader places anything, and you will not be scored on the totals.

## Strict rules

- Read-only on the repository. Write only your two output files (below) and scratch under `/Users/ren/theories/tmp/theorem-stock-survey-2026-11-29/map/table/scratch/<YOU>/`. No commits. Do not run Lean, lake, make, the gate or tests. `python3`, `grep`, `sed -n` are fine. Do not spawn agents.
- **Size of the run, a stop and not a forecast:** read your sheet once in full (about 360 KB; long lines; read it in chunks of about 60 lines) and classify as you go, appending to your output every chunk so nothing is lost. Open a full card only where one line is not enough to decide (`grep '"card": "P3-020"' ../cards/P3.jsonl`), at most about 40 times. Do not open Lean sources. About 60 tool calls in all.

## Materials

- `TABLE-TEST.md`: the table and the test. The row and column definitions there are the only ones; do not add rows or columns.
- Your sheet (named in your prompt): one line per kind: `card | n=members | standing | name || on: carrier || if: premises || then: conclusion || mods: modules`. `standing` is the earlier reader's word (`law`, `witness`, `library`, `restatement`, `mixed`); it is a hint, not a ruling.

## How to place a kind

1. **Row.** Ask: which law's behaviour is the conclusion about? If the kind states one of the twelve named laws, or how it carries over, or a case showing where it stops, that is its row. If it is a law about something else (an ordering of outcomes, a covariance identity, an optimum, a normal form, a learning bound …), the row is `other` and you give its law in three to six words in the `law` field; use the same words for kinds that are the same other law, so that recurring ones can be counted. If it is a definition, a reading of the grammar on a model, library arithmetic or list algebra, or a bundle of examples that serves no single law, the row is `nolaw`.
2. **Column.** Ask: what does the statement put together to get from its premises to its conclusion? One step to a run (`run`); one clock to another (`clock`); parts to a whole or back (`parts`); a fine system to a coarse one or back (`scale`); a system and its beyond (`open`); one rule to its successor, or a rule being changed (`rule`); nothing (`one`). If two apply, choose the one the conclusion turns on and name the second in `also`.
3. **Verdict.** `holds`, `iff`, `needs`, `fails`, `base` or `na`, as defined in the test page. A bundle of witnesses is placed by the law it witnesses, with `needs` or `fails`.
4. **Sure.** `2` if the line settles it, `1` if you chose between two close options, `0` if you guessed.

## Output

- `/Users/ren/theories/tmp/theorem-stock-survey-2026-11-29/map/table/<YOU>.tsv`, one line per kind, tab-separated, with this header:

```
card	row	column	verdict	sure	also	law	note
```

`also` is a second column or empty. `law` is filled only for row `other`. `note` is at most fifteen words and may be empty. Every one of the 778 cards must have exactly one line (the sheet has one card id ending in `b`, a duplicate id from a packet; keep it as written).
- Your final message, also written word for word to `table/<YOU>-return.md`: how many kinds you placed and how many you opened in full; the count in each row and each column; the ten most frequent `other` laws with their counts; the rows or columns whose definitions you found unclear or overlapping, with two examples each of kinds that were hard to place and why; anything in the table's design that you think makes the test easier or harder to pass than it should be. Do not say whether you think the claim is true.
