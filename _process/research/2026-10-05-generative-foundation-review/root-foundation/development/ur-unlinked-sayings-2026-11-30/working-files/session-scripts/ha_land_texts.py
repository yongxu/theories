#!/usr/bin/env python3
"""Write row HA's landing texts in its worktree. Usage: ha_land_texts.py <worktree> <queue file name>"""
import datetime
import os
import subprocess
import sys

wt, qname = sys.argv[1], sys.argv[2]
now = datetime.datetime.now().strftime('%H:%M')
SRC = '../sources/15-codex-theory-conversations/2026-11-30-read-the-unlinked-sayings-and-opus-teams.md'
NOTE = 'research/2026-10-05-generative-foundation-review/root-foundation/development/ha-hearing-all-sides-2026-12-01/SWEEP.md'

found = ("The order the row hoped to state is Kernel I's own, already said once: a set of hearings gives a joint agreement (two cases every heard member takes alike), "
         "and the targets a decision reading them can track are exactly those closed under it (`Kernel.Modal.factorizing_cert_iff_closed`; on the World "
         "`Web.readOffCouplings_iff_closed`, with `Web.not_tracks_of_alike_couplings` for what it cannot); hearing more never loses a target "
         "(`Kernel.Modal.closed_antitone_rel`, `Web.ReadOffCouplings.mono`) and gains one where the wider agreement closes the target and separates a pair the "
         "narrower one merged (`Kernel.Modal.widening_refines_separates`, `Web.pool_adds`, `Web.separates_all_iff_member`); a copy adds none "
         "(`Web.pooled_iff_member`); reading by majority loses what the fewer than half tell apart (`Web.majority_outvoted`). Two clauses of the candidate were "
         "true only as corrected: a new member gains a target only where the target is closed under the enlarged agreement, and a decision fixed by the first report "
         "errs exactly on the pairs a second report tells apart only for the best sound and the least complete decision (`RobustReading.sound_withholds_iff`, "
         "`complete_grants_iff`). Not found in what was read: a Lean witness that a majority reading loses a target the whole pool tracks (a three-hearer sketch is in "
         "the note, for `SelectionPool`'s owner). ")

clause = f"""---
item: HA
state: landed
---
Row HA landed and closed as a recognition (1 December 2026, {now} WIB, in a gap; no `.lean` and no new law; an owner's landing by row HA's session; `claude/ha-recognition-20261201`), at Ren's word "move frontier wisely … not steping on each other" ([his words]({SRC})). The claim said beforehand that the likeliest honest outcome was a recognition, and it was. {found}Landed: one study file, [the sweep and its verdict]({NOTE}), which gives for each clause the declaration that states it or the instantiation that gives it, and for the five sayings (Wei Zheng twice, Arthaśāstra 1.15, Wiredu on Asante consensus, Proverbs 18:17) what each should be read against and what it adds beyond the laws; their links are rows WD's and WT's, and row WD is told. The row's session checked that the cited declarations exist on main and read the key one; no independent reader has read the note, and nothing in it is compiled. Checks: the path-selected gate on the landed tree, its result in the commit that follows this one. AI-written; not pushed.
"""
open(os.path.join(wt, '_process/board/queue', qname), 'w', encoding='utf-8').write(clause)

row_path = os.path.join(wt, '_process/board/rows/HA.md')
head = open(row_path, encoding='utf-8').read().split('| **HA:')[0]
cells = ("| **HA: hearing all sides — what a decision can track by whom it hears** | Claude session (\"Map progress report\"), 1 Dec; Fable decides and reads, "
         "an Opus sweeper (AI-written) | "
         f"**Closed as a recognition, with no Lean** (1 December 2026; its landed clause is in the queue). Claimed 1 Dec at [Ren's word of 30 Nov]({SRC}), "
         "after a scout of the wisdom store found four traditions saying that hearing all sides makes judgment clear and believing one side darkens it, and no row "
         f"holding it; the claim named a recognition as the likeliest honest outcome. {found}"
         f"The table, the instantiations and the sayings' readings are in [the sweep]({NOTE}); the sayings' links are rows WD's and WT's. "
         "| study `development/ha-hearing-all-sides-2026-12-01/` | `Kernel.Modal`, `SelectionPool`, `BeyondCoupling` (read, not edited) → the store's links from the traditions (rows WD's, WT's) |\n")
subprocess.run(['git', '-C', wt, 'mv', '_process/board/rows/HA.md', '_process/board/closed/HA.md'], check=True)
open(os.path.join(wt, '_process/board/closed/HA.md'), 'w', encoding='utf-8').write(head + cells)

hist = os.path.join(wt, '_process/history/workboard/2026-11.md')
t = open(hist, encoding='utf-8').read()
section = ('\n<a id="closed-1-december-2026-row-ha"></a>\n## Closed 1 December 2026 (row HA)\n\n'
           "*The row closed as a recognition by its landing in a gap, moved from the open-claims table with its state brought to the landing; its landed clause is on the Queue line.*\n\n"
           '| Item | Owner | State | Workspace | Needs → feeds |\n|---|---|---|---|---|\n' + cells)
open(hist, 'w', encoding='utf-8').write(t.rstrip('\n') + '\n' + section)
print('clause, closed row and archive section written at', now)
