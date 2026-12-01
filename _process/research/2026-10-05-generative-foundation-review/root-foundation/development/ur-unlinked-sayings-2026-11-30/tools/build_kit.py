#!/usr/bin/env python3
"""Row UR's kit: the sayings no link reads, split into lanes, and a catalogue of the laws.

    python3 -B build_kit.py            # writes lanes/L<nn>/packet.jsonl beside this folder, and catalog.md and catalog-full.md
                                       # under tmp/ur-unlinked-sayings/ (derived, git-ignored)

A saying is unlinked when no link of any pass in the store names it. Each lane's packet gives the saying as its
pass holds it, with the links other sayings of the same work already carry (hints, not verdicts). The catalogue is
one line per result record: id, title, statement (English). AI-written, 30 November 2026, row UR.
"""
import glob
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
STUDY = os.path.dirname(HERE)
ROOT = os.path.abspath(os.path.join(STUDY, *['..'] * 6))
RES = os.path.join(ROOT, 'theories/becoming/results')
CAT = os.path.join(ROOT, 'tmp/ur-unlinked-sayings')  # derived, git-ignored
LANES = [  # (lane, [(pass, part, of)])
    ('L01', [('r-wt-abrahamic', 0, 4)]),
    ('L02', [('r-wt-abrahamic', 1, 4)]),
    ('L03', [('r-wt-abrahamic', 2, 4)]),
    ('L04', [('r-wt-abrahamic', 3, 4)]),
    ('L05', [('r-wt-greek-roman', 0, 3)]),
    ('L06', [('r-wt-greek-roman', 1, 3)]),
    ('L07', [('r-wt-greek-roman', 2, 3)]),
    ('L08', [('r-wt-indian', 0, 1), ('r-wt-medicine', 0, 1), ('r-dt-deeper-themes', 0, 1)]),
    ('L09', [('r-wt-buddhist', 0, 1), ('r-wt-unopened', 0, 1)]),
    ('L10', [('r-wt-indigenous-african', 0, 1)]),
    ('L11', [('r-wt-chinese-beyond', 0, 1)]),
]


def jsonl(path):
    with open(path, encoding='utf-8') as f:
        return [json.loads(l) for l in f if l.strip()]


def main():
    sayings, links = {}, []
    for p in sorted(glob.glob(os.path.join(RES, 'wisdom/passes/*'))):
        pid = os.path.basename(p)
        for d in jsonl(os.path.join(p, 'sayings.jsonl')):
            sayings[d['id']] = dict(d, **{'pass': pid})
        for d in jsonl(os.path.join(p, 'links.jsonl')):
            links.append(dict(d, **{'pass': pid}))
    linked = {l['saying'] for l in links}
    by_work = {}
    for l in links:
        s = sayings.get(l['saying'])
        if s:
            by_work.setdefault((s['pass'], s['work']), []).append(
                {'saying': l['saying'], 'locator': s.get('locator'), 'wisdom': l.get('wisdom'),
                 'cases': l.get('cases'), 'relation': l['relation']})
    unlinked = {}
    for s in sayings.values():
        if s['id'] not in linked:
            unlinked.setdefault(s['pass'], []).append(s)
    total = 0
    for lane, parts in LANES:
        rows = []
        for pid, k, of in parts:
            mine = sorted(unlinked.get(pid, []), key=lambda s: (s['system'], s['work'], s['locator'], s['id']))
            n = len(mine)
            rows += mine[k * n // of:(k + 1) * n // of]
        os.makedirs(os.path.join(STUDY, 'lanes', lane), exist_ok=True)
        with open(os.path.join(STUDY, 'lanes', lane, 'packet.jsonl'), 'w', encoding='utf-8') as f:
            for s in rows:
                s = dict(s, same_work_links=by_work.get((s['pass'], s['work']), []))
                f.write(json.dumps(s, ensure_ascii=False) + '\n')
        total += len(rows)
        print(lane, len(rows))
    print('unlinked', sum(map(len, unlinked.values())), 'in packets', total)
    os.makedirs(CAT, exist_ok=True)
    full = open(os.path.join(CAT, 'catalog-full.md'), 'w', encoding='utf-8')
    short = open(os.path.join(CAT, 'catalog.md'), 'w', encoding='utf-8')
    full.write('# The laws, one line each: id | title | statement (whole; for searching)\n\n')
    short.write('# The laws, one line each: id | title | (search catalog-full.md for the statements; open the record before judging)\n\n')
    n = 0
    for p in sorted(glob.glob(os.path.join(RES, 'records/*.json'))):
        d = json.load(open(p, encoding='utf-8'))
        t, st = d.get('title', {}), d.get('statement', {})
        t = t.get('en', '') if isinstance(t, dict) else t
        st = (st.get('en', '') if isinstance(st, dict) else st).replace(chr(10), ' ')
        full.write(f"- `{d['id']}` | {t} | {st}\n")
        short.write(f"- `{d['id']}` | {t}\n")
        n += 1
    full.close()
    short.close()
    print('catalogue', n, 'records')


if __name__ == '__main__':
    main()
