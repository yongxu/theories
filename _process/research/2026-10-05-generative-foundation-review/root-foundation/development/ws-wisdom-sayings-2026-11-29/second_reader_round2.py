#!/usr/bin/env python3
"""Draw one pass's round-2 sample exactly as PLAN.md's round-2 rule says (sha256 08a56419...), and write the blind
packet the fresh reader reads, with a keys file kept apart for computing the verdicts afterwards.

    python3 -B second_reader_round2.py <pass-id> --out <dir>

Each pass's draw stands alone: random.Random seeded with the first 8 bytes of sha256("r-ws-round-2|" + pass id).
The packet carries the saying, and the law the link names (a record; a wisdom node's case records; or a row DT
theme's paragraph without its closing sentence about a saying), never the link's relation, part or note.
AI-written, 30 November 2026, row WS.
"""
import argparse
import hashlib
import json
import os
import random
import re

import second_reader_sample as srs

DT_PAGE = os.path.join(srs.ROOT, '_process', 'research', '2026-10-05-generative-foundation-review', 'root-foundation',
                       'development', 'deeper-themes-2026-11-29', 'THE-DEEPER-THREE.md')
CROSSWALK = os.path.join(srs.ROOT, 'theories', 'becoming', 'results', 'atlas', 'entries', 'correspondences.json')


def seed_of(pass_id):
    return int.from_bytes(hashlib.sha256(('r-ws-round-2|' + pass_id).encode()).digest()[:8], 'big')


def links_of(pass_id):
    out = []
    with open(os.path.join(srs.PASSES, pass_id, 'links.jsonl'), encoding='utf-8') as fh:
        for line in fh:
            if line.strip():
                out.append((pass_id, json.loads(line)))
    return out


def theme_laws():
    """Row DT's theme paragraphs by anchor id, each without its closing sentence (which reads one saying)."""
    out = {}
    with open(DT_PAGE, encoding='utf-8') as fh:
        for line in fh:
            m = re.match(r'\d+\. \*\*(.+?)\*\* <a id="(dt-[\w-]+)"></a>(.*)', line.strip())
            if m:
                body = m.group(3).strip()
                cut = body.rstrip('.').rfind('. ')
                out[m.group(2)] = m.group(1) + ' ' + (body[:cut + 1] if cut > 0 else body)
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('pass_id')
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    links = links_of(a.pass_id)
    sample = srs.draw(random.Random(seed_of(a.pass_id)), links)
    everywhere = srs.all_sayings()
    themes = theme_laws()
    with open(CROSSWALK, encoding='utf-8') as fh:
        cw = {e['id']: e for e in json.load(fh)}
    os.makedirs(a.out, exist_ok=True)
    packet, keys = [], []
    for n, (folder, d) in enumerate(sample, 1):
        s = everywhere.get(d.get('saying')) or {}
        say = {k: s.get(k) for k in ('id', 'text', 'lang', 'script', 'scheme', 'system', 'work', 'locator', 'period', 'basis',
                                     'withheld', 'renderings', 'note', 'path', 'url', 'edition') if s.get(k) not in (None, '', [])}
        if not s.get('text') and not any((r.get('text') or '').strip() for r in s.get('renderings') or []):
            m = re.search(r'crosswalk (cx-[\w-]+)', s.get('locator') or '')
            if m and m.group(1) in cw:
                say['text_at_citation'] = {'text': cw[m.group(1)]['quote'], 'from': f'the quote of crosswalk entry {m.group(1)}'}
        w = d.get('wisdom')
        law = {'wisdom': w}
        if isinstance(w, str) and w in themes:
            law['theme_law'] = themes[w]
        elif isinstance(w, str) and srs.record(w):
            law['records'] = [srs.record(w)]
        if d.get('cases'):
            law['records'] = [srs.record(c) for c in d['cases']]
        packet.append({'n': n, 'pass': folder, 'saying': say, 'law': law})
        keys.append({'n': n, 'pass': folder, **d})
    for name, rows in (('packet', packet), ('keys', keys)):
        with open(os.path.join(a.out, f'{name}-{a.pass_id}.jsonl'), 'w', encoding='utf-8') as fh:
            for x in rows:
                fh.write(json.dumps(x, ensure_ascii=False) + '\n')
    print(f'{a.pass_id}: {len(links)} links, {len(sample)} drawn (seed {seed_of(a.pass_id)}); '
          f'{sum(1 for p in packet if not p["law"].get("records") and not p["law"].get("theme_law"))} without a law text')


if __name__ == '__main__':
    main()
