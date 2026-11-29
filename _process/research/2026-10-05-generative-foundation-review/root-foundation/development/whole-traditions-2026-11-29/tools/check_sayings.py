#!/usr/bin/env python3
"""Check row WT's sayings, links and terms files against EMIT-BRIEF.md.

usage: python3 -B check_sayings.py [STUDY_DIR]
"""
import hashlib, json, re, sys
from pathlib import Path

ROOT = Path('/Users/ren/theories')
D = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / '_process/research/2026-10-05-generative-foundation-review/root-foundation/development/whole-traditions-2026-11-29'
RECORDS = ROOT / 'theories/becoming/results/records'
ROOTS = {'chinese', 'buddhist', 'indian', 'greek', 'roman', 'abrahamic', 'tibetan', 'japanese', 'korean',
         'southeast-asian', 'persian', 'near-eastern', 'african', 'indigenous', 'mesoamerican', 'science'}
BASES = {'stored', 'cited', 'recalled'}
RELS = {'agreement', 'scope', 'divergence', 'contrary-reading', 'no-counterpart'}
KINDS = {'translation', 'commentary', 'quotation', 'paraphrase', 'school'}
ID = re.compile(r'^s-[a-z0-9]+(-[a-z0-9]+)*$')

def lines(p):
    out = []
    for i, l in enumerate(p.read_text(encoding='utf-8').splitlines(), 1):
        if l.strip():
            try:
                out.append((i, json.loads(l)))
            except json.JSONDecodeError as e:
                out.append((i, e))
    return out

errors, ids, counts = [], {}, {}
for p in sorted((D / 'sayings').glob('*.jsonl')):
    slug = p.stem; c = counts.setdefault(slug, {'sayings': 0, 'links': 0, 'terms': 0, 'stored': 0, 'cited': 0, 'recalled': 0, 'withheld': 0, 'derives': 0})
    for i, s in lines(p):
        where = f'{p.name}:{i}'
        if isinstance(s, Exception): errors.append(f'{where}: not JSON: {s}'); continue
        c['sayings'] += 1
        sid = s.get('id', '')
        if not ID.match(sid): errors.append(f'{where}: bad id {sid!r}')
        if sid in ids: errors.append(f'{where}: id {sid} also in {ids[sid]}')
        ids[sid] = where
        root = (s.get('system') or '').split('/')[0]
        if root not in ROOTS: errors.append(f'{where}: system root {root!r} not listed')
        if not sid.startswith(f's-{root}-'): errors.append(f'{where}: id {sid} does not start with s-{root}-')
        if not re.fullmatch(r'[a-z]{3}', s.get('lang') or ''): errors.append(f'{where}: lang {s.get("lang")!r}')
        b = s.get('basis')
        if b not in BASES: errors.append(f'{where}: basis {b!r}'); continue
        c[b] += 1
        if s.get('withheld'): c['withheld'] += 1
        text = s.get('text', None)
        if text is None: errors.append(f'{where}: no text field')
        if b == 'stored':
            f = ROOT / (s.get('path') or '')
            if not s.get('path') or not f.is_file(): errors.append(f'{where}: stored path missing: {s.get("path")!r}')
            else:
                data = f.read_bytes()
                if s.get('sha256') != hashlib.sha256(data).hexdigest(): errors.append(f'{where}: sha256 differs for {s["path"]}')
                decoded = None
                import re as _re
                m = _re.search(rb'charset=["\']?([A-Za-z0-9_-]+)', data[:4096])
                encs = ['utf-8'] + ([m.group(1).decode('ascii', 'ignore')] if m else []) + ['cp1252', 'cp932', 'gb18030', 'big5']
                for enc in encs:
                    try:
                        decoded = data.decode(enc); break
                    except UnicodeDecodeError:
                        pass
                import unicodedata as _u
                if text and (decoded is None or _u.normalize('NFC', text) not in _u.normalize('NFC', decoded)): errors.append(f'{where}: text not verbatim in {s["path"]}')
        elif b == 'cited':
            if not s.get('url') or not s.get('edition'): errors.append(f'{where}: cited without url or edition')
        elif b == 'recalled':
            if text: errors.append(f'{where}: recalled saying carries text')
        if s.get('withheld') and text: errors.append(f'{where}: withheld saying carries text')
        for r in s.get('renderings') or []:
            if not {'lang', 'text', 'translator', 'source'} <= set(r): errors.append(f'{where}: rendering fields {sorted(r)}')
        for d in s.get('derives_from') or []:
            c['derives'] += 1
            if d.get('kind') not in KINDS: errors.append(f'{where}: derives kind {d.get("kind")!r}')
            if not (d.get('saying') or d.get('work')): errors.append(f'{where}: derives without saying or work')
# second pass: derives_from targets, links, terms
for p in sorted((D / 'sayings').glob('*.jsonl')):
    for i, s in lines(p):
        if isinstance(s, Exception): continue
        for d in s.get('derives_from') or []:
            if d.get('saying') and d['saying'] not in ids: errors.append(f'{p.name}:{i}: derives_from {d["saying"]} unknown')
for p in sorted((D / 'links').glob('*.jsonl')):
    c = counts.setdefault(p.stem, {'sayings': 0, 'links': 0, 'terms': 0})
    for i, k in lines(p):
        where = f'links/{p.name}:{i}'
        if isinstance(k, Exception): errors.append(f'{where}: not JSON: {k}'); continue
        c['links'] += 1
        if k.get('saying') not in ids: errors.append(f'{where}: saying {k.get("saying")!r} unknown')
        if k.get('relation') not in RELS: errors.append(f'{where}: relation {k.get("relation")!r}')
        w = k.get('wisdom')
        if k.get('relation') == 'no-counterpart':
            if w: errors.append(f'{where}: no-counterpart with a wisdom')
        elif not w: errors.append(f'{where}: no wisdom')
        elif '/' in w or '#' in w:
            path = w.split('#')[0]
            if not (ROOT / path).is_file(): errors.append(f'{where}: anchor file missing {path}')
        elif not (RECORDS / f'{w}.md').is_file(): errors.append(f'{where}: record {w} missing')
for p in sorted((D / 'terms').glob('*.jsonl')):
    c = counts.setdefault(p.stem, {'sayings': 0, 'links': 0, 'terms': 0})
    for i, t in lines(p):
        if isinstance(t, Exception): errors.append(f'terms/{p.name}:{i}: not JSON'); continue
        c['terms'] = c.get('terms', 0) + 1
        for f in ('id', 'word', 'lang', 'system', 'sense'):
            if not t.get(f): errors.append(f'terms/{p.name}:{i}: no {f}')
for slug, c in counts.items():
    print(slug, c)
print(f'{len(ids)} sayings in all; {len(errors)} errors')
for e in errors[:80]:
    print('  ', e)
sys.exit(1 if errors else 0)
