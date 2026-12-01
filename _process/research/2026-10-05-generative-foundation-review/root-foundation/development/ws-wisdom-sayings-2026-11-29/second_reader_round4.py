#!/usr/bin/env python3
"""Round 4 of the second reader, as PLAN.md's round-4 rule says: the population of links whose present relation no
second reader has given against their present law, the per-pass draw, and the blind packet (as round 3's).

    python3 -B second_reader_round4.py population
    python3 -B second_reader_round4.py draw <pass-id> --out <dir>

A verdict of rounds 1 to 3 is a reading of (saying, law, relation): the law the link named when read, or the
other_law the reader gave, with the reader's relation; a reader's no-counterpart with no other law is a reading of
(saying, no law, no-counterpart). A link is read when one of these matches its present law and relation.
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

AT = 'bd000b9ace'          # main, with rows WD, DT and WAY's passes landed
READS = r3.READS + (('r-ws-second-reader-round-3-2026-11-30.jsonl', 'r-dt-deeper-themes', '12e6b02e4'),
                    ('r-ws-second-reader-round-3-2026-11-30.jsonl', 'r-wd-six-wisdoms-2026-11-29', '0c9b59b3c'))
PASSES_R4 = ('r-dt-deeper-themes', 'r-wd-six-wisdoms-2026-11-29', 'r-wd-contrary-sayings-2026-11-30', 'r-way-theway')


def readings():
    seen = {}
    for fname, pid, rev in READS:
        then = {(d['saying'], str(d.get('wisdom'))): d for d in r3.links_at(rev, pid)}
        with open(os.path.join(r3.CHECKS, fname), encoding='utf-8') as fh:
            for line in fh:
                v = json.loads(line)
                if v.get('pass') != pid or v.get('targeted') or v.get('relation') is None:
                    continue
                d = then.get((v['saying'], str(v.get('wisdom'))))
                if d is None:
                    continue
                got = seen.setdefault((pid, v['saying']), set())
                if v.get('other_law'):
                    got.add((frozenset([v['other_law']]), v['relation']))
                elif v['relation'] == 'no-counterpart':
                    got.add((r3.NONE, 'no-counterpart'))
                else:
                    got.add((r3.law_of(d), v['relation']))
    return seen


def population(pid):
    seen = readings()
    now = r3.links_at(AT, pid)
    return [(pid, d) for d in now if (r3.law_of(d), d.get('relation')) not in seen.get((pid, d['saying']), set())], len(now)


def seed_of(pid):
    return int.from_bytes(hashlib.sha256(('r-ws-round-4|' + pid).encode()).digest()[:8], 'big')


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('command', choices=('population', 'draw'))
    ap.add_argument('pass_id', nargs='?')
    ap.add_argument('--out')
    a = ap.parse_args()
    if a.command == 'population':
        for pid in PASSES_R4:
            pop, total = population(pid)
            print(f'{pid}: {len(pop)} unread of {total} links')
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
    print(f'{a.pass_id}: {len(pop)} unread of {total}, {len(sample)} drawn (seed {seed_of(a.pass_id)})')


if __name__ == '__main__':
    main()
