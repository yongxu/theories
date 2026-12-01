#!/usr/bin/env python3
"""Draw the second reader's sample exactly as PLAN.md's frozen rule says (sha256 15d95ba5...), and write the packet
the reader reads: for each sampled link, the link, its saying and the record it names.

    python3 -B second_reader_sample.py --out <packet.jsonl> [--rows WT DT WD]

The draws run in the rule's order, WT, DT, WD, from one random.Random(20261130), so a row drawn later never changes the
sample of a row drawn earlier. AI-written, 30 November 2026, row WS.
"""
import argparse
import glob
import json
import math
import os
import random

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), *([os.pardir] * 6)))
PASSES = os.path.join(ROOT, 'theories', 'becoming', 'results', 'wisdom', 'passes')
RECORDS = os.path.join(ROOT, 'theories', 'becoming', 'results', 'records')
ORDER = ('WT', 'DT', 'WD')
PREFIX = {'WT': 'r-wt-', 'DT': 'r-dt-', 'WD': 'r-wd-'}


def all_sayings():
    """Every saying in the store, by id: a row's links may cite another row's sayings (cite, don't copy)."""
    out = {}
    for p in sorted(glob.glob(os.path.join(PASSES, '*', 'sayings.jsonl'))):
        with open(p, encoding='utf-8') as fh:
            for line in fh:
                if line.strip():
                    d = json.loads(line)
                    out.setdefault(d['id'], d)
    return out


def rows_of(row):
    links, sayings = [], {}
    for folder in sorted(glob.glob(os.path.join(PASSES, PREFIX[row] + '*'))):
        for kind in ('links', 'sayings'):
            p = os.path.join(folder, kind + '.jsonl')
            if not os.path.isfile(p):
                continue
            with open(p, encoding='utf-8') as fh:
                for line in fh:
                    if line.strip():
                        d = json.loads(line)
                        if kind == 'links':
                            links.append((os.path.basename(folder), d))
                        else:
                            sayings[d['id']] = d
    return links, sayings


def draw(rng, links):
    """n = max(25, ceil(10%)), capped; uniform without replacement over links sorted by (saying, wisdom); then every
    relation the row uses appears at least twice where it has two, a missing one added by the same generator."""
    links = sorted(links, key=lambda x: (x[1].get('saying') or '', str(x[1].get('wisdom'))))
    n = min(len(links), max(25, math.ceil(len(links) / 10)))
    picked = set(rng.sample(range(len(links)), n))
    by_rel = {}
    for i, (_, d) in enumerate(links):
        by_rel.setdefault(d.get('relation'), []).append(i)
    for rel in sorted(by_rel, key=str):
        have = [i for i in by_rel[rel] if i in picked]
        need = min(2, len(by_rel[rel])) - len(have)
        rest = [i for i in by_rel[rel] if i not in picked]
        if need > 0:
            picked.update(rng.sample(rest, need))
    return [links[i] for i in sorted(picked)]


def record(rid):
    p = os.path.join(RECORDS, (rid or '') + '.json')
    if not rid or not os.path.isfile(p):
        return None
    with open(p, encoding='utf-8') as fh:
        r = json.load(fh)
    en = lambda v: v.get('en') if isinstance(v, dict) else v
    return {'id': rid, 'title': en(r.get('title')), 'statement': en(r.get('statement')),
            'laws': [en(x) for x in r.get('laws') or []][:6], 'does_not_show': [en(x) for x in r.get('does_not_show') or []][:6]}


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--out', required=True)
    ap.add_argument('--rows', nargs='+', default=list(ORDER))
    a = ap.parse_args()
    rng = random.Random(20261130)
    everywhere = all_sayings()
    out = []
    for row in ORDER:
        links, sayings = rows_of(row)
        if not links:
            print(f'{row}: no links in the store yet; the draw stops here, so later rows keep their order')
            break
        sample = draw(rng, links)
        print(f'{row}: {len(links)} links, {len(sample)} drawn')
        if row not in a.rows:
            continue
        for folder, d in sample:
            s = sayings.get(d.get('saying')) or everywhere.get(d.get('saying')) or {}
            out.append({'row': row, 'pass': folder, 'link': d,
                        'saying': {k: s.get(k) for k in ('id', 'text', 'lang', 'script', 'scheme', 'system', 'work', 'locator',
                                                          'period', 'basis', 'withheld', 'renderings', 'note')},
                        'record': record(d.get('wisdom') if isinstance(d.get('wisdom'), str) else None)})
    with open(a.out, 'w', encoding='utf-8') as fh:
        for x in out:
            fh.write(json.dumps(x, ensure_ascii=False) + '\n')
    print(f'{len(out)} links written to {a.out}')


if __name__ == '__main__':
    main()
