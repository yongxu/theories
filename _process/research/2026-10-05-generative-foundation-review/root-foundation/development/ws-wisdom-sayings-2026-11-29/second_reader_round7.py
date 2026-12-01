#!/usr/bin/env python3
"""Round 7 of the second reader, as PLAN.md's round-7 rule says: row WD's two passes, re-read under version 5 and read by
no reader under it, are read afresh whole; row DT contributes the one link whose last read was not blind, named by its
saying. The packets are round 3's; the keys carry each link's cases.

    python3 -B second_reader_round7.py population
    python3 -B second_reader_round7.py draw <pass-id> --out <dir>

AI-written, 30 November 2026, row WS.
"""
import argparse
import hashlib
import json
import os
import random

import second_reader_sample as srs
import second_reader_round3 as r3
from second_reader_round2 import theme_laws

AT = 'f8cb1b0c4c'
WHOLE = ('r-wd-six-wisdoms-2026-11-29', 'r-wd-contrary-sayings-2026-11-30')
NAMED = {'r-dt-deeper-themes': ('s-indian-madhava-enjoyment', 'evaluative-independence-universal')}


def population(pid):
    now = r3.links_at(AT, pid)
    if pid in WHOLE:
        return [(pid, d) for d in now], len(now)
    saying, case = NAMED[pid]
    return [(pid, d) for d in now if d['saying'] == saying and case in (d.get('cases') or [d.get('wisdom')])], len(now)


def seed_of(pid):
    return int.from_bytes(hashlib.sha256(('r-ws-round-7|' + pid).encode()).digest()[:8], 'big')


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('command', choices=('population', 'draw'))
    ap.add_argument('pass_id', nargs='?')
    ap.add_argument('--out')
    a = ap.parse_args()
    if a.command == 'population':
        for pid in WHOLE + tuple(NAMED):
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
