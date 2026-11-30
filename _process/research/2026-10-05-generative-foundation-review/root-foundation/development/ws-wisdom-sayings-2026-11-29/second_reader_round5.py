#!/usr/bin/env python3
"""Round 5 of the second reader, as PLAN.md's round-5 rule says: round 4's population and draw (second_reader_round4.py),
with round 4's own readings added, over row WD's main pass as it stands after taking round 4's verdicts.

    python3 -B second_reader_round5.py population
    python3 -B second_reader_round5.py draw r-wd-six-wisdoms-2026-11-29 --out <dir>

AI-written, 30 November 2026, row WS.
"""
import hashlib
import sys

import second_reader_round4 as r4

r4.AT = 'd71192c2a8'
r4.READS = r4.READS + tuple(('r-ws-second-reader-round-4-2026-11-30.jsonl', p, 'bd000b9ace')
                            for p in ('r-dt-deeper-themes', 'r-wd-six-wisdoms-2026-11-29',
                                      'r-wd-contrary-sayings-2026-11-30', 'r-way-theway'))
r4.PASSES_R4 = ('r-wd-six-wisdoms-2026-11-29',)
r4.seed_of = lambda pid: int.from_bytes(hashlib.sha256(('r-ws-round-5|' + pid).encode()).digest()[:8], 'big')

if __name__ == '__main__':
    sys.argv[0] = __file__
    r4.main()
