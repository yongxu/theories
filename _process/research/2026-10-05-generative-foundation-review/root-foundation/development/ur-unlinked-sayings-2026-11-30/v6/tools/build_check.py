#!/usr/bin/env python3
"""Row UR2: the blind check of the re-read, before it is applied.

    python3 -B build_check.py      # writes check/packet-A.jsonl, check/packet-B.jsonl, check/keys.jsonl

Checked: every link whose relation a re-reader changed, and every link a re-reader kept but marked unsure. A packet
line carries the saying, its found passage and each record whole; never the link's part, relation, note, witness,
situations or reason (the parts, old and new, word their verdicts). AI-written, 1 December 2026, row UR2.
"""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
V6 = os.path.dirname(HERE)


def jsonl(path):
    with open(path, encoding='utf-8') as f:
        return [json.loads(l) for l in f if l.strip()]


def main():
    rows = []
    for n in (1, 2, 3, 4):
        for p, o in zip(jsonl(os.path.join(V6, f'packet-{n}.jsonl')), jsonl(os.path.join(V6, f'out-{n}.jsonl'))):
            assert p['line'] == o['line'] and p['link']['saying'] == o['saying']
            if o['old_relation'] != o['new_relation'] or o.get('sure') is False:
                rows.append((n, p, o))
    rows.sort(key=lambda x: (x[1]['link']['saying'], x[1]['link'].get('wisdom') or ''))
    os.makedirs(os.path.join(V6, 'check'), exist_ok=True)
    fa = open(os.path.join(V6, 'check', 'packet-A.jsonl'), 'w', encoding='utf-8')
    fb = open(os.path.join(V6, 'check', 'packet-B.jsonl'), 'w', encoding='utf-8')
    fk = open(os.path.join(V6, 'check', 'keys.jsonl'), 'w', encoding='utf-8')
    for k, (n, p, o) in enumerate(rows, 1):
        line = {'n': k, 'saying': p['saying'], 'found_passage': p['found_passage'],
                'records': p['records']}   # no part: both the old part and the re-reader's word their verdict
        (fa if k % 2 else fb).write(json.dumps(line, ensure_ascii=False) + '\n')
        fk.write(json.dumps({'n': k, 'packet': n, 'line': p['line'], 'saying': o['saying'], 'wisdom': o['wisdom'],
                             'old_relation': o['old_relation'], 'new_relation': o['new_relation'], 'sure': o.get('sure')},
                            ensure_ascii=False) + '\n')
    for f in (fa, fb, fk):
        f.close()
    print(len(rows), 'links to check; odd n in packet A, even n in packet B')


if __name__ == '__main__':
    main()
