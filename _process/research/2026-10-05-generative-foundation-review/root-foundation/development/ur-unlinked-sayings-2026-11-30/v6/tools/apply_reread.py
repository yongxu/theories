#!/usr/bin/env python3
"""Row UR2: apply the version-6 re-read to row UR's pass.

    python3 -B apply_reread.py            # rewrites passes/r-ur-unlinked-sayings-2026-11-30/links.jsonl in place

For each of the 49 re-read links: where the row's session decided it after the blind check (decided-texts.jsonl), that
text; otherwise the re-reader's line (out-N.jsonl). A link's note keeps what it said and gains the re-read's addition;
a witness is said in the note, as the store's other passes do; a changed relation is recorded under `revised`, a list,
after any earlier revision. Nothing is deleted. AI-written, 1 December 2026, row UR2.
"""
import collections
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
V6 = os.path.dirname(HERE)
ROOT = os.path.abspath(os.path.join(V6, *['..'] * 7))
PASS = os.path.join(ROOT, 'theories/becoming/results/wisdom/passes/r-ur-unlinked-sayings-2026-11-30/links.jsonl')
TAG = 'Version 6 re-read r-ur2-v6-2026-12-01'


def jsonl(path):
    with open(path, encoding='utf-8') as f:
        return [json.loads(l) for l in f if l.strip()]


def main():
    links = jsonl(PASS)
    outs = {}
    for n in (1, 2, 3, 4):
        for o in jsonl(os.path.join(V6, f'out-{n}.jsonl')):
            assert o['line'] not in outs
            outs[o['line']] = o
    decided = {d['line']: d for d in jsonl(os.path.join(V6, 'decided-texts.jsonl'))}
    decisions = {d['line']: d for d in jsonl(os.path.join(V6, 'decisions.jsonl'))}
    need = {l for l, d in decisions.items() if d['rule'] != 'agreed'}
    assert need == set(decided), sorted(need ^ set(decided))
    moved = collections.Counter()
    for line, o in sorted(outs.items()):
        d = links[line - 1]
        assert d['saying'] == o['saying'] and d.get('wisdom') == o['wisdom'], line
        if TAG in d['note']:
            raise SystemExit(f'line {line} already carries the re-read; apply once')
        was = d['relation']
        assert was == o['old_relation'], line
        if line in decided:
            t = decided[line]
            rel, part, add, law, sits, wit = t['final_relation'], t['part'], t['note_append'], t.get('law'), t.get('situations'), t.get('witness')
            by = "row UR2's session, after a version-6 re-read and a blind check whose readings differed"
        else:
            rel, part, add, law, sits, wit = o['new_relation'], o.get('part'), o.get('note_append'), o.get('law'), o.get('situations'), o.get('witness')
            by = 'the version-6 re-read' + (', which a blind check agreed with' if line in decisions else '')
        if part:
            d['part'] = part
        if add:
            assert add.startswith(TAG), (line, add[:60])
            if wit and wit not in add:
                add = add.rstrip() + ' Witness: ' + wit + ('' if wit.rstrip().endswith('.') else '.')
            d['note'] = d['note'].rstrip() + ' ' + add
        elif rel != was:
            raise SystemExit(f'line {line}: a changed relation needs its note')
        if law:
            d['law'] = law
        if sits:
            d['situations'] = sits
        if rel != was:
            earlier = d.get('revised')
            hist = earlier if isinstance(earlier, list) else ([earlier] if earlier else [])
            hist.append({'from': {'relation': was, 'wisdom': d.get('wisdom')}, 'by': by, 'under': 'version 6'})
            d['revised'] = hist
            d['relation'] = rel
            moved[(was, rel)] += 1
        elif isinstance(d.get('revised'), dict):
            d['revised'] = [d['revised']]
        d['checked'] = False
    for d in links:
        if isinstance(d.get('revised'), dict):
            d['revised'] = [d['revised']]
    with open(PASS, 'w', encoding='utf-8') as f:
        for d in links:
            f.write(json.dumps(d, ensure_ascii=False) + '\n')
    print('re-read applied to', len(outs), 'links; relations moved:', {f'{a} → {b}': n for (a, b), n in sorted(moved.items())})
    print('the pass now:', dict(collections.Counter(d['relation'] for d in links)))
    print('with situations:', sum(1 for d in links if d.get('situations')))


if __name__ == '__main__':
    main()
