#!/usr/bin/env python3
"""Round 6 of the second reader, as PLAN.md's round-6 rule says. Row WD's main pass, re-read whole under version 4 of
the definitions, is read afresh: every link is in its population. Row DT's pass contributes the links whose present
relation no second reader of rounds 1 to 5 has given against their present law. The packets are round 3's; the keys
carry each link's cases, so every verdict line names the law it judged.

    python3 -B second_reader_round6.py population
    python3 -B second_reader_round6.py draw <pass-id> --out <dir>

AI-written, 30 November 2026, row WS.
"""
import argparse
import hashlib
import json
import os
import random

import second_reader_sample as srs
import second_reader_round3 as r3
import second_reader_round4 as r4
from second_reader_round2 import theme_laws

AT = 'a43da51c0a'
READS = r4.READS + tuple(('r-ws-second-reader-round-4-2026-11-30.jsonl', p, 'bd000b9ace')
                         for p in ('r-dt-deeper-themes', 'r-wd-six-wisdoms-2026-11-29',
                                   'r-wd-contrary-sayings-2026-11-30', 'r-way-theway')) \
    + (('r-ws-second-reader-round-5-2026-11-30.jsonl', 'r-wd-six-wisdoms-2026-11-29', 'd71192c2a8'),)
WHOLE = ('r-wd-six-wisdoms-2026-11-29',)
UNREAD = ('r-dt-deeper-themes',)


def population(pid):
    now = r3.links_at(AT, pid)
    if pid in WHOLE:
        return [(pid, d) for d in now], len(now)
    r4.READS = READS
    seen = r4.readings()
    return [(pid, d) for d in now if (r3.law_of(d), d.get('relation')) not in seen.get((pid, d['saying']), set())], len(now)


def seed_of(pid):
    return int.from_bytes(hashlib.sha256(('r-ws-round-6|' + pid).encode()).digest()[:8], 'big')


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('command', choices=('population', 'draw'))
    ap.add_argument('pass_id', nargs='?')
    ap.add_argument('--out')
    a = ap.parse_args()
    if a.command == 'population':
        for pid in WHOLE + UNREAD:
            pop, total = population(pid)
            print(f'{pid}: {len(pop)} in the population of {total} links')
        return
    pop, total = population(a.pass_id)
    sample = srs.draw(random.Random(seed_of(a.pass_id)), pop) if pop else []
    everywhere, themes = srs.all_sayings(), theme_laws()
    os.makedirs(a.out, exist_ok=True)
    with open(os.path.join(a.out, f'packet-{a.pass_id}.jsonl'), 'w', encoding='utf-8') as fp, \
            open(os.path.join(a.out, f'keys-{a.pass_id}.jsonl'), 'w', encoding='utf-8') as fk:
        for n, (folder, d) in enumerate(sample, 1):
            fp.write(json.dumps(r3.packet_line(n, folder, d, everywhere, themes), ensure_ascii=False) + '\n')
            fk.write(json.dumps({'n': n, 'pass': folder, **d}, ensure_ascii=False) + '\n')
    print(f'{a.pass_id}: population {len(pop)} of {total}, {len(sample)} drawn (seed {seed_of(a.pass_id)})')


if __name__ == '__main__':
    main()
