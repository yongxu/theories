#!/usr/bin/env python3
"""Row WT: build the import manifest of original-language texts, in three tiers.

A  public domain, or an open licence (CC0, CC BY, CC BY-SA, verbatim-copy terms): proposed for import.
B  a clear licence with a non-commercial term (CC BY-NC-SA and the like), as CBETA's Chinese texts
   were stored on 19 October: for Ren's decision.
C  skipped for now: in copyright, licence unclear, or the site refuses scripted access.

Nothing is fetched here; sizes come from the earlier measured fetches. Writes IMPORT-MANIFEST.md and
import-manifest.json beside this script.
"""
import json, re, urllib.parse, collections
from pathlib import Path

H = Path(__file__).parent
b1 = [json.loads(l) for l in open(H / 'b1.sources.jsonl', encoding='utf-8') if l.strip()]
gl = [json.loads(l) for l in open(H / 'owed-greek-latin.sources.jsonl', encoding='utf-8') if l.strip()]
ot = [json.loads(l) for l in open(H / 'owed-other.sources.jsonl', encoding='utf-8') if l.strip()]

POSSIBLY_COPYRIGHT_EDITIONS = ('Ross', 'Powell')

def tier_b1(r):
    u = r.get('source_url') or ''; host = urllib.parse.urlparse(u).netloc; lic = r.get('licence') or ''
    if not u:
        return 'C', r.get('note') or 'no open source'
    if r.get('http') != 200:
        return 'C', f"site refused or failed the scripted fetch (HTTP {r.get('http')}); {r.get('note','')}".strip('; ')
    if 'wikisource.org' in host: return 'A', ''
    if host == 'raw.githubusercontent.com':
        if 'peatysharing' in u: return 'A', 'Cannon 1929, public domain in the United States since 2025'
        return 'A', ''
    if 'sefaria' in host:
        if re.search(r'BY-NC|\bNC\b', lic): return 'B', 'non-commercial licence'
        if 'unknown' in lic.lower() or lic.endswith('None'): return 'C', 'licence unknown on Sefaria'
        return 'A', ''
    if host == 'www.thelatinlibrary.com': return 'A', ''
    if host == 'gretil.sub.uni-goettingen.de':
        if 'corpustei' in u: return 'B', 'GRETIL TEI file: CC BY-NC-SA 4.0'
        return 'C', 'GRETIL older file: "terms of usage as for source file", so unclear; a Wikisource or SARIT stand-in to be found'
    if host in ('api.quran.com', 'quran.com'): return 'C', 'Quran.com API terms unclear; Tanzil text used instead (see the owed list), saying text to be re-checked'
    if host in ('upload.wikimedia.org', 'archive.org', 'projectmadurai.org', 'journals.plos.org'): return 'A', ''
    if host == 'library.collegeofstoicphilosophers.org': return 'A', 'a scan of von Arnim, SVF III (1903), public domain'
    if host == 'beta.perseus.tufts.edu':
        if 'tlg0086.tlg035' in u: return 'C', 'Perseus Politics edition to be confirmed as public domain; Bekker stand-in in the owed list'
        return 'A', 'Perseus, CC BY-SA'
    if host == 'www.lotsawahouse.org': return 'B', 'Lotsawa House: translations CC BY-NC; the Tibetan text is public domain'
    return 'C', f'licence not stated by {host}; to be confirmed, or an open edition found'

def tier_owed(r):
    u = r.get('source_url'); lic = (r.get('licence') or ''); note = r.get('note') or ''
    if not u: return 'C', note or 'no open original found'
    if r.get('replaced'): return None, ''
    if any(e in (r.get('edition') or '') for e in POSSIBLY_COPYRIGHT_EDITIONS) and not r.get('replaces'):
        return 'C', 'edition possibly in copyright; public-domain stand-in listed'
    low = lic.lower()
    if re.search(r'\bNC\b|BY-NC|non-?commercial', lic, re.I): return 'B', 'non-commercial licence'
    if re.search(r'public domain', low) and urllib.parse.urlparse(u).netloc in ('archive.org', 'upload.wikimedia.org', 'commons.wikimedia.org'):
        return 'A', 'a scan or its OCR text of a public-domain edition'
    if re.search(r'public domain', low) and re.search(r'no licen|unknown|not stated|states no', low):
        return 'B', 'public domain by age; the platform states no licence of its own'
    if any(k in low for k in ('no licence', 'no license', 'unknown', 'not stated', 'unclear', 'to confirm')): return 'C', f'licence unclear: {lic}'
    return 'A', ''

# mark replaced lines in the Greek and Latin list
replaced = {r['replaces'] for r in gl if r.get('replaces')}
for r in gl:
    if r.get('source_url') in replaced and not r.get('replaces'):
        r['replaced'] = True

entries = []
for r in b1:
    t, why = tier_b1(r)
    entries.append({'tier': t, 'why': why, 'lang': r['lang'], 'work': r['work'], 'source_url': r.get('source_url'),
                    'size_bytes': r.get('size_bytes') if r.get('http') == 200 else None, 'licence': r.get('licence'),
                    'edition': r.get('edition'), 'sayings': r.get('saying_ids', []), 'from': 'read in the original'})
for r in gl + ot:
    t, why = tier_owed(r)
    if t is None: continue
    entries.append({'tier': t, 'why': why, 'lang': r['lang'], 'work': r['work'], 'source_url': r.get('source_url'),
                    'size_bytes': r.get('size_bytes'), 'licence': r.get('licence'), 'edition': r.get('edition'),
                    'sayings': r.get('owed_ids', []), 'from': 'original owed (read in translation)',
                    'holds_passage': r.get('holds_passage'), 'note': r.get('note')})

# one file per distinct source URL; target path by site
def target(e):
    u = e['source_url']; p = urllib.parse.urlparse(u); host = p.netloc.replace('www.', '')
    base = re.sub(r'[^A-Za-z0-9._-]+', '_', urllib.parse.unquote((p.path + ('_' + p.query if p.query else '')).strip('/')))[-120:]
    ext = '.json' if ('api' in u or e.get('licence', '') and 'json' in (e.get('format') or '')) else ''
    return f"sources/world-traditions-texts/{host}/{base}{ext}"
files = collections.OrderedDict()
for e in entries:
    if e['tier'] in ('A', 'B') and e['source_url']:
        f = files.setdefault(e['source_url'], {'tier': e['tier'], 'target': target(e), 'source_url': e['source_url'],
                                               'size_bytes': e['size_bytes'], 'licence': e['licence'], 'edition': e.get('edition'),
                                               'works': set(), 'langs': set(), 'sayings': set(), 'why': e['why']})
        f['works'].add(e['work']); f['langs'].add(e['lang']); f['sayings'].update(e['sayings'])
        if e['tier'] == 'B': f['tier'] = 'B'
skipped = [e for e in entries if e['tier'] == 'C']

def mb(b): return f'{(b or 0)/1e6:.2f} MB' if b else 'unmeasured'
tot = collections.Counter(); cnt = collections.Counter()
for f in files.values():
    tot[f['tier']] += f['size_bytes'] or 0; cnt[f['tier']] += 1
sayA = set().union(*[f['sayings'] for f in files.values() if f['tier'] == 'A']) if files else set()
sayB = set().union(*[f['sayings'] for f in files.values() if f['tier'] == 'B']) if files else set()
sayC = set().union(*[set(e['sayings']) for e in skipped]) - sayA - sayB

out = {'about': 'Row WT import manifest (30 Nov 2026). Nothing has been downloaded. AI-written.',
       'tiers': {k: {'files': cnt[k], 'bytes': tot[k]} for k in ('A', 'B')},
       'files': [{**f, 'works': sorted(f['works']), 'langs': sorted(f['langs']), 'sayings': sorted(f['sayings'])} for f in files.values()],
       'skipped': skipped}
(H / 'import-manifest.json').write_text(json.dumps(out, ensure_ascii=False, indent=1), encoding='utf-8')

L = ['# Row WT: import manifest of original-language texts', '',
     '*30 November 2026. Claude session holding row WT, at Ren\'s word "Yes, prepare it". Nothing has been downloaded. Sizes were measured by fetching each source once, without saving. AI-written.*', '',
     '| Tier | What | Files | Size | Sayings it checks |', '|---|---|---:|---:|---:|',
     f"| A | public domain, or an open licence | {cnt['A']} | {mb(tot['A'])} | {len(sayA)} |",
     f"| B | a clear licence with a non-commercial term | {cnt['B']} | {mb(tot['B'])} | {len(sayB)} |",
     f"| C | skipped for now: in copyright, licence unclear, or access refused | {len(skipped)} entries | — | {len(sayC)} |", '',
     'Each file goes to `sources/world-traditions-texts/<site>/…`, bound by its SHA-256 in a `PROVENANCE.json` (work, edition, source URL, licence, retrieval time), with a README and a verify script that checks every stored saying\'s text verbatim, as `sources/chinese-classical-texts/` does.', '']
for tier, title in (('A', 'Tier A: public domain or open licence'), ('B', 'Tier B: clear licence, non-commercial')):
    L += [f'## {title}', '', '| # | Target file | Source | Size | Licence | Works | Sayings |', '|---:|---|---|---:|---|---|---:|']
    n = 0
    for f in files.values():
        if f['tier'] != tier: continue
        n += 1
        L.append(f"| {n} | `{f['target']}` | {f['source_url'][:90]} | {mb(f['size_bytes'])} | {(f['licence'] or '')[:60]} | {'; '.join(sorted(f['works']))[:70]} | {len(f['sayings'])} |")
    L.append('')
L += ['## Tier C: skipped for now', '', '| Work | Language | Why | Sayings |', '|---|---|---|---:|']
for e in skipped:
    L.append(f"| {e['work'][:60]} | {e['lang']} | {(e['why'] or '')[:150]} | {len(e['sayings'])} |")
(H / 'IMPORT-MANIFEST.md').write_text('\n'.join(L) + '\n', encoding='utf-8')
print({k: (cnt[k], mb(tot[k])) for k in ('A', 'B')}, 'C entries', len(skipped), 'sayings A/B/C', len(sayA), len(sayB), len(sayC))
