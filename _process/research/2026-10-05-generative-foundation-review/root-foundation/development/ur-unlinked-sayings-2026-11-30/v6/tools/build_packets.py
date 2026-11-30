#!/usr/bin/env python3
"""Row UR2, stage 1: the packets for the version-6 re-read of row UR's pass.

    python3 -B build_packets.py        # writes v6/packet-<N>.jsonl (four lanes)

The links re-read: every scope link, every contrary reading, and every link the row's session revised after the second
read. Each packet line carries the link whole (this is the owner's re-read, not a blind read), the saying as its pass
holds it, the passage a first reader found in a stored edition where there is one, and each record whole through the
store's `packet_record`. AI-written, 1 December 2026, row UR2.
"""
import glob
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
V6 = os.path.dirname(HERE)
STUDY = os.path.dirname(V6)
ROOT = os.path.abspath(os.path.join(STUDY, *['..'] * 6))
sys.path.insert(0, os.path.join(ROOT, 'tools/research'))
import wisdom  # noqa: E402

PASS = 'r-ur-unlinked-sayings-2026-11-30'
LANES = 4


def jsonl(path):
    with open(path, encoding='utf-8') as f:
        return [json.loads(l) for l in f if l.strip()]


def main():
    W = os.path.join(ROOT, 'theories/becoming/results/wisdom')
    sayings = {}
    for p in glob.glob(os.path.join(W, 'passes/*/sayings.jsonl')):
        for d in jsonl(p):
            sayings[d['id']] = d
    found = {d['saying']: d for d in jsonl(os.path.join(STUDY, 'texts-found.jsonl'))}
    links = jsonl(os.path.join(W, 'passes', PASS, 'links.jsonl'))
    picked = [(i + 1, d) for i, d in enumerate(links)
              if d['relation'] in ('scope', 'contrary-reading') or d.get('revised')]
    picked.sort(key=lambda x: (x[1].get('wisdom') or '', x[1]['saying']))   # one record's links to one reader, mostly
    size = -(-len(picked) // LANES)
    for lane in range(LANES):
        rows = picked[lane * size:(lane + 1) * size]
        with open(os.path.join(V6, f'packet-{lane + 1}.jsonl'), 'w', encoding='utf-8') as f:
            for n, (line, d) in enumerate(rows, 1):
                s = sayings.get(d['saying'], {})
                recs = [d['wisdom']] if d.get('wisdom') else []
                recs += [c for c in d.get('cases') or [] if c not in recs]
                f.write(json.dumps({
                    'n': n, 'pass': PASS, 'line': line, 'link': d,
                    'saying': {k: s[k] for k in ('id', 'text', 'renderings', 'lang', 'script', 'system', 'work', 'locator', 'period',
                                                 'basis', 'withheld', 'path', 'url', 'edition', 'note') if s.get(k) not in (None, '', [])},
                    'found_passage': ({k: found[d['saying']][k] for k in ('path', 'text', 'decoder') if found[d['saying']].get(k)}
                                      if d['saying'] in found else None),
                    'records': [wisdom.packet_record(r, ROOT) for r in recs],
                }, ensure_ascii=False) + '\n')
        print(f'packet-{lane + 1}: {len(rows)} links')
    print('re-read:', len(picked), 'of', len(links))


if __name__ == '__main__':
    main()
