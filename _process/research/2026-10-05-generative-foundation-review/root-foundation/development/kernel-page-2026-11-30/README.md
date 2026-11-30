# The kernel page as one map: the study behind it (row KP)

*AI-written (Claude, the session "Theorem management strategy"), 29–30 November 2026. What the draft of [the kernel page's §1](../../../../../../theories/becoming/KERNEL.md#the-kernel-as-laws-with-their-cases) rests on. Until the night of 30 November these files lived in git-ignored `tmp/`; they are kept here because the page rests on them.*

## The question

Ren asked on 29 November how the repository deals with its more than 20,000 theorems, then that the kernel be brought to its best form and the pieces united where they are the same law or meet in part. On 29 November he accepted a test for what the kernel is: a short list of laws, each with cases across regions, in one shared language ([his word](../../../../../../sources/15-codex-theory-conversations/2026-11-29-the-kernel-is-laws-with-cases.md)). On 30 November: "long horizon, elegant outcome, please, finish" ([his words](../../../../../../sources/15-codex-theory-conversations/2026-11-30-long-horizon-elegant-outcome-finish.md)).

## What is here, in the order it was done

| Folder or file | What it is |
|---|---|
| `survey/REPORT.md` | The survey of the stock (29 Nov): receipts, records, the proof-use print, what the stock stands on; four Opus readers |
| `survey/KERNEL-NEEDS.md`, `survey/KERNEL-REPLIES.md` | What the stock needed from the kernel, and the two kernel sessions' answers (rows KJ, RA), including RA's compiled and withdrawn fixed-point fold |
| `map/` | The map of law families: 4,679 record laws sorted by ten regional readers into 778 kinds (`cards/`, `returns/`), matched by two readers into 73 families (`families/`, `returns/matchA.md`, `matchB.md`); briefs `BRIEF.md`, `MATCH-BRIEF.md`; `survey/MAP.md` is the reading of it |
| `map/table/` | The table test (laws against ways of putting systems together), frozen in `TABLE-TEST.md` before two readers placed every kind; scored by `score.py`: partial (`TABLE-RESULT.md`) |
| `carrier-fit/` | Row CF: does a law on a process reach the web? Two scratch Lean files built against main, empty axiom reports; three laws cross by recognition, one by proof (`RESULT.md`); not landed |
| `survey/KERNEL-AS-FOUND.md` | The proposal of 29 Nov: the test, the language, eleven laws with their cases; checked by an independent reader |
| `inputs/`, `ASK.txt`, `INPUTS-TABLE.md` | Row KP (30 Nov): each row of 29–30 Nov answered, in its own words, where its results sit on the list; sorted in `INPUTS-TABLE.md` |
| `kernel_table.py`, `TABLE-AT-MAIN.md` | The law table, generated from the proof-use print on main after rows EV20–EV24 (`b797e85f10`, row KP3; first generated after train TR-30N, `8f8486989`): for each law the theorems reaching it, their modules, regions and carrier side. Rerun on any main: `python3 -B <this folder>/kernel_table.py` from the repository root |
| `scripts/` | The survey's and the map's scripts. Some read intermediate files the readers wrote under a session's scratch folder; `build_law_table.py` regenerates the law table, the statement table and the reader packets from the records and the sources |

## How far it has been seen

- Counted from the receipt and the proof-use print: the survey's figures, the table's figures, which cases reach a law by proof term.
- Read by single Opus readers: the law-kinds and families; a second reader checked only the table test (two placements) and the proposal (one reader).
- Compiled: the carrier fit check and row AU's union (landed through train TR-30N). Nothing else here is Lean.
- Left out as regenerable: the statement and law tables (`stmts.jsonl`, `laws.jsonl`), the reader packets, the table sheets.
