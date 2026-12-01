#!/usr/bin/env python3
"""Row UR2's landing texts in its worktree. Usage: ur2_land_texts.py <worktree> <queue file name> <gate words>"""
import datetime
import os
import subprocess
import sys

wt, qname, gate = sys.argv[1], sys.argv[2], sys.argv[3]
now = datetime.datetime.now().strftime('%H:%M')
SRC1 = '../sources/15-codex-theory-conversations/2026-11-30-read-the-unlinked-sayings-and-opus-teams.md'
SRC2 = '../sources/15-codex-theory-conversations/2026-12-01-map-where-a-saying-holds.md'
STUDY = 'research/2026-10-05-generative-foundation-review/root-foundation/development/ur-unlinked-sayings-2026-11-30/'

what = ("Row UR's pass `r-ur-unlinked-sayings-2026-11-30`, its 49 scope, contrary and revised links re-read under version 6 by four readers, "
        "each against its record whole; the 28 whose relation a re-reader changed or was unsure of read blind by two checkers (the store's checks, "
        "`r-ur2-v6-check-2026-12-01`); where checker and re-reader gave one relation it was applied, and where they differed and both readings are open "
        "the link takes divergence with each reading kept. Version 7 landed while this was being readied, so the fourteen links with a map of situations "
        "were then brought to its shape and their relations read off their maps, and a reader who wrote none of them read all fourteen against the Lean "
        "(56 corrections taken). The pass now: 237 divergence, 83 no-counterpart, 14 scope, 5 situational, 3 contrary readings; 11 links carry a map. "
        "Five sayings are now mapped as true in some situations and not in others: Deuteronomy 18:21–22, 同則不繼 (Guoyu, Shi Bo), Empedocles' oxen, "
        "Manu 2.94 and the Yayāti verse on desire. For 同則不繼 the row's session had first kept scope, reading 盡乃棄矣 as the saying's own condition; "
        "under version 7's test it is the saying's claim and 以同裨同 its condition, so a list of one kind that restores all it takes is a case against it "
        "(argued, not stated in Lean), while a list of one kind that gives nothing back cannot outlast its starting stock (`Becoming.WhatLasts.list_stock_bound`); "
        "the note keeps the four readings. The other 293 links of the pass are as written under version 5, and the pass's read.json says so. ")
fix = ""

clause = f"""---
item: UR2
state: landed
---
Row UR2 landed (1 December 2026, {now} WIB, in a gap; no `.lean`; an owner's landing by row UR2's session; `claude/ur2-v6-reread-20261201`), what row UR owed at its landing and what the store's owner asked this session to run as its own round, at Ren's word "keep going, finish elegantly" ([his words]({SRC1})) and his word of 1 December that a saying true in some situations has its situations mapped ([his words]({SRC2})). {what}{fix}The store's pages regenerated. Checks: wisdom check errors 0; {gate}. Not run: the full gate (the phase's end). The readers' points where versions 6 and 7 did not decide a case are in the check's read.json and the study's `v7/read.jsonl`, for row WS. AI-written; not pushed.
"""
open(os.path.join(wt, '_process/board/queue', qname), 'w', encoding='utf-8').write(clause)

row = os.path.join(wt, '_process/board/rows/UR2.md')
head = open(row, encoding='utf-8').read().split('| **UR2:')[0]
cells = ("| **UR2: row UR's pass re-read under version 6, its maps brought to version 7** | Claude session (\"Map progress report\"), 1 Dec; "
         "Fable and then Opus decide and read, Opus readers, checkers and writers (AI-written) | "
         f"**Landed** in a gap (1 December 2026; its landed clause is in the queue). Claimed 1 Dec at [Ren's word]({SRC1}), what row UR owed. {what}"
         f"The test it could have failed, the blind check of the disputed links, moved 13 of 28 to another relation, each decided with every reading kept. "
         "Stage 2, the pass's other 293 links under the current version, is not started and is to be sized with Ren. "
         f"| `claude/ur2-v6-reread-20261201`; study `development/ur-unlinked-sayings-2026-11-30/v6/`, `v7/` | row UR's pass → the store's pages; the store's next round (row WS's) |\n")
subprocess.run(['git', '-C', wt, 'mv', '_process/board/rows/UR2.md', '_process/board/closed/UR2.md'], check=True)
open(os.path.join(wt, '_process/board/closed/UR2.md'), 'w', encoding='utf-8').write(head + cells)

hist = os.path.join(wt, '_process/history/workboard/2026-11.md')
t = open(hist, encoding='utf-8').read()
section = ('\n<a id="landed-1-december-2026-row-ur2"></a>\n## Landed 1 December 2026 (row UR2)\n\n'
           "*The row closed by UR2's landing in a gap, moved from the open-claims table with its state brought to the landing; its landed clause is on the Queue line.*\n\n"
           '| Item | Owner | State | Workspace | Needs → feeds |\n|---|---|---|---|---|\n' + cells)
open(hist, 'w', encoding='utf-8').write(t.rstrip('\n') + '\n' + section)
print('clause, closed row and archive section written at', now)
