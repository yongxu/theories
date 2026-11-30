#!/usr/bin/env python3
"""Check one lane's output against its packet.

    python3 -B check_lane.py <lane folder>

Every saying of the packet is in exactly one of: links.jsonl (one or more links), unread.jsonl, or terms.jsonl.
Every link names a live result record (or null for no-counterpart), a relation of the registry, a part, a note and
its reader. A text found is an exact substring of the stored file it names. AI-written, 30 November 2026, row UR.
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, *['..'] * 7))
RELS = ('agreement', 'scope', 'divergence', 'contrary-reading', 'no-counterpart')


def jsonl(path):
    if not os.path.isfile(path):
        return []
    out = []
    with open(path, encoding='utf-8') as f:
        for n, l in enumerate(f, 1):
            if l.strip():
                try:
                    out.append(json.loads(l))
                except json.JSONDecodeError as e:
                    sys.exit(f'{path}:{n}: not JSON ({e.msg})')
    return out


def main(lane):
    recs = {x[:-5] for x in os.listdir(os.path.join(ROOT, 'theories/becoming/results/records')) if x.endswith('.json')}
    packet = {d['id']: d for d in jsonl(os.path.join(lane, 'packet.jsonl'))}
    links, unread, terms = (jsonl(os.path.join(lane, f)) for f in ('links.jsonl', 'unread.jsonl', 'terms.jsonl'))
    errs = []
    where = {}
    for kind, rows in (('links', links), ('unread', unread), ('terms', terms)):
        for d in rows:
            s = d.get('saying')
            if s not in packet:
                errs.append(f'{kind}: {s!r} is not a saying of this packet')
            where.setdefault(s, set()).add(kind)
    for s in packet:
        k = where.get(s, set())
        if len(k) != 1:
            errs.append(f'{s}: in {sorted(k) or "nothing"} (exactly one of links, unread, terms)')
    for d in links:
        s, rel, w = d.get('saying'), d.get('relation'), d.get('wisdom')
        if rel not in RELS:
            errs.append(f'{s}: relation {rel!r}')
        if rel == 'no-counterpart':
            if w is not None or d.get('cases'):
                errs.append(f'{s}: no-counterpart names no law')
        elif w not in recs:
            errs.append(f'{s}: {w!r} is not a live result record')
        for c in d.get('cases') or []:
            if c not in recs:
                errs.append(f'{s}: case {c!r} is not a live result record')
        for k in ('part', 'note', 'read_by'):
            if not (d.get(k) or '').strip():
                errs.append(f'{s}: {k} owed')
        if d.get('checked') is not False:
            errs.append(f'{s}: checked is false until a second reader reads it')
    for d in unread:
        if not (d.get('why') or '').strip():
            errs.append(f"{d.get('saying')}: unread without why")
    for d in jsonl(os.path.join(lane, 'texts-found.jsonl')):
        p = os.path.join(ROOT, d.get('path', ''))
        if not d.get('path', '').startswith('sources/') or not os.path.isfile(p):
            errs.append(f"{d.get('saying')}: texts-found path is not a stored file under sources/")
        elif d.get('text', '') not in open(p, encoding='utf-8', errors='replace').read() and not d.get('decoder'):
            errs.append(f"{d.get('saying')}: text is not an exact substring of {d['path']} (name a decoder if it is read through one)")
    from collections import Counter
    print(len(packet), 'sayings;', len(links), 'links', dict(Counter(d.get('relation') for d in links)), ';',
          len(unread), 'unread;', len(terms), 'terms')
    for e in errs:
        print('ERROR', e)
    sys.exit(1 if errs else 0)


if __name__ == '__main__':
    main(sys.argv[1])
