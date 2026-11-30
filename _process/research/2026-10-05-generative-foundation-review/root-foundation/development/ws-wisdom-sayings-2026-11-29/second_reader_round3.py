#!/usr/bin/env python3
"""Round 3 of the second reader, as PLAN.md's round-3 rule says: the population of links no second reader has judged
against the law they name now, the per-pass draw, and the blind packet.

    python3 -B second_reader_round3.py population            # sizes only; no draw
    python3 -B second_reader_round3.py draw <pass-id> --out <dir>

A link's law is the set of records under its cases, or else its wisdom when that is a record or a row DT theme. A
no-counterpart link names no law. A link is read when a verdict of round 1 or 2 judged its saying against the same law,
in the pass as it stood when read (READS names those commits); a no-counterpart link is read when a reader also found
no law (no-counterpart, and no other_law). AI-written, 30 November 2026, row WS.
"""
import argparse
import hashlib
import json
import os
import random
import subprocess

import second_reader_sample as srs
from second_reader_round2 import theme_laws

CHECKS = os.path.join(srs.ROOT, 'theories', 'becoming', 'results', 'wisdom', 'checks')
PASS_PATH = 'theories/becoming/results/wisdom/passes/{}/links.jsonl'
READS = (('r-ws-second-reader-2026-11-30.jsonl', 'r-dt-deeper-themes', '2bcf11de7'),
         ('r-ws-second-reader-2026-11-30.jsonl', 'r-wd-six-wisdoms-2026-11-29', '2496f9f8f'),
         ('r-ws-second-reader-round-2-2026-11-30.jsonl', 'r-dt-deeper-themes', 'c8e924912'),
         ('r-ws-second-reader-round-2-2026-11-30.jsonl', 'r-wd-six-wisdoms-2026-11-29', '9b715e1a7'))
PASSES_R3 = ('r-dt-deeper-themes', 'r-wd-six-wisdoms-2026-11-29')
NONE = frozenset({'(no law)'})


def law_of(d):
    if d.get('relation') == 'no-counterpart' and not d.get('cases'):
        return NONE
    if d.get('cases'):
        return frozenset(d['cases'])
    return frozenset([d['wisdom']]) if isinstance(d.get('wisdom'), str) else NONE


def links_at(rev, pid):
    out = subprocess.run(['git', '-C', srs.ROOT, 'show', f'{rev}:{PASS_PATH.format(pid)}'], capture_output=True, text=True, check=True)
    return [json.loads(x) for x in out.stdout.splitlines() if x.strip()]


def read_laws():
    """(pass, saying) -> the laws a second reader has judged that saying against."""
    seen = {}
    for fname, pid, rev in READS:
        then = {(d['saying'], str(d.get('wisdom'))): d for d in links_at(rev, pid)}
        with open(os.path.join(CHECKS, fname), encoding='utf-8') as fh:
            for line in fh:
                v = json.loads(line)
                if v.get('pass') != pid or v.get('targeted') or v.get('relation') is None:
                    continue
                d = then.get((v['saying'], str(v.get('wisdom'))))
                if d is None:
                    continue
                laws = seen.setdefault((pid, v['saying']), set())
                laws.add(law_of(d))
                if v.get('relation') == 'no-counterpart' and not v.get('other_law'):
                    laws.add(NONE)
    return seen


def population(pid):
    seen = read_laws()
    now = links_at('HEAD', pid)
    return [(pid, d) for d in now if law_of(d) not in seen.get((pid, d['saying']), set())], len(now)


def seed_of(pid):
    return int.from_bytes(hashlib.sha256(('r-ws-round-3|' + pid).encode()).digest()[:8], 'big')


def packet_line(n, folder, d, everywhere, themes):
    s = everywhere.get(d.get('saying')) or {}
    say = {k: s.get(k) for k in ('id', 'text', 'lang', 'script', 'scheme', 'system', 'work', 'locator', 'period', 'basis',
                                 'withheld', 'renderings', 'note', 'path', 'url', 'edition') if s.get(k) not in (None, '', [])}
    w = d.get('wisdom')
    law = {'wisdom_node': w}
    if d.get('cases'):
        law['records'] = [srs.record(c) for c in d['cases']]
        if w in themes:
            law['node_context'] = themes[w]
    elif isinstance(w, str) and w in themes and d.get('relation') != 'no-counterpart':
        law['theme_law'] = themes[w]
    elif isinstance(w, str) and srs.record(w):
        law['records'] = [srs.record(w)]
    else:
        law['none'] = 'This link names no law. Search the stock and give the law that speaks to the saying, if any.'
        if w in themes:
            law['node_context'] = themes[w]
    return {'n': n, 'pass': folder, 'saying': say, 'law': law}


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('command', choices=('population', 'draw'))
    ap.add_argument('pass_id', nargs='?')
    ap.add_argument('--out')
    a = ap.parse_args()
    if a.command == 'population':
        for pid in PASSES_R3:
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
            fp.write(json.dumps(packet_line(n, folder, d, everywhere, themes), ensure_ascii=False) + '\n')
            fk.write(json.dumps({'n': n, 'pass': folder, **d}, ensure_ascii=False) + '\n')
    print(f'{a.pass_id}: {len(pop)} unread of {total}, {len(sample)} drawn (seed {seed_of(a.pass_id)})')


if __name__ == '__main__':
    main()
