#!/usr/bin/env python3
"""Row WT: fetch tier A of the import manifest (approved by Ren on 30 Nov 2026: "Only a is enough").

Text files go to sources/world-traditions-texts/<site>/...; the PDF scans go to an external store
outside the repository, as the October archives did. Each file is written once (never overwritten),
and its SHA-256, size and retrieval facts go into a provenance list. Nothing downloaded is executed.

usage: python3 -I fetch_tier_a.py
"""
import hashlib, json, re, subprocess, time, urllib.parse
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path('/Users/ren/theories')
HERE = ROOT / 'tmp/whole-traditions-2026-11-29/import'
OUT = ROOT / 'sources/world-traditions-texts'
EXT = Path('/Users/ren/Documents/theories-external/world-traditions-2026-11-30')
UA = 'theories-research-client/1.0 (text provenance for a local study)'
M = json.loads((HERE / 'import-manifest.json').read_text(encoding='utf-8'))

def name_for(f):
    u = f['source_url']; p = urllib.parse.urlparse(u); host = p.netloc.replace('www.', '')
    q = urllib.parse.parse_qs(p.query)
    if host.endswith('wikisource.org') and 'api.php' in p.path:
        t = (q.get('titles') or q.get('page') or ['page'])[0]
        return host, re.sub(r'[\\/:*?"<>|]', '__', t).replace(' ', '_') + '.json'
    if host == 'sefaria.org' and '/api/' in p.path:
        ref = urllib.parse.unquote(p.path.split('/texts/', 1)[1])
        ver = (q.get('version') or ['hebrew'])[0].split('|')[0]
        return host, re.sub(r'[\\/:*?"<>|, ]', '_', ref) + f'.{ver}.json'
    if host == 'tanzil.net':
        return host, 'quran-uthmani.xml'
    tail = urllib.parse.unquote(p.path.rstrip('/').split('/')[-1]) or 'index'
    if host == 'raw.githubusercontent.com':
        parts = p.path.strip('/').split('/')
        return f'{host}/{parts[0]}__{parts[1]}', urllib.parse.unquote(parts[-1])
    if host in ('thelatinlibrary.com',):
        return host, urllib.parse.unquote(p.path.strip('/')).replace('/', '__')
    if p.query:
        tail += '__' + re.sub(r'[^A-Za-z0-9._-]+', '_', p.query)[:80]
    return host, re.sub(r'[\\/:*?"<>|]', '_', tail)[:150]

def fetch(u):
    r = subprocess.run(['curl', '-sL', '-m', '120', '-A', UA, '-w', '\n%{http_code}\t%{content_type}', u],
                       capture_output=True, timeout=180)
    body, tail = r.stdout.rsplit(b'\n', 1)
    code, _, ctype = tail.decode('ascii', 'replace').partition('\t')
    return int(code or 0), ctype, body

prov, failed, last = [], [], {}
for f in M['files']:
    if f['tier'] != 'A':
        continue
    u = f['source_url']; host = urllib.parse.urlparse(u).netloc
    scan = '.pdf' in u.lower()
    sub, fname = name_for(f)
    if len(fname.encode('utf-8')) > 180:
        stem, dot, ext = fname.rpartition('.')
        fname = stem.encode('utf-8')[:140].decode('utf-8', 'ignore') + '__' + hashlib.sha256(u.encode()).hexdigest()[:10] + '.' + ext
    base = (EXT if scan else OUT) / sub
    path = base / fname
    if path.exists():
        data = path.read_bytes(); code, ctype = 200, 'existing'
        mtime = datetime.fromtimestamp(path.stat().st_mtime, timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
    else:
        wait = 6 if 'wikisource' in host else 1.5
        for attempt in range(4):
            gap = time.time() - last.get(host, 0)
            if gap < wait: time.sleep(wait - gap + 10 * attempt)
            code, ctype, data = fetch(u); last[host] = time.time()
            if code != 429: break
        ok = code == 200 and data
        if ok and ('json' in ctype or u.endswith('.json') or 'api' in u):
            try:
                j = json.loads(data)
                if 'query' in j and j['query'].get('pages') and 'missing' in j['query']['pages'][0]: ok = False
            except Exception:
                ok = False if 'json' in ctype else ok
        if not ok:
            failed.append({'source_url': u, 'http': code, 'content_type': ctype}); print('FAIL', code, u[:100], flush=True); continue
        base.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    if ctype != 'existing':
        mtime = datetime.now(timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
    rec = {'file': str(path.relative_to(OUT)) if not scan else None,
           'external_path': str(path) if scan else None,
           'sha256': hashlib.sha256(data).hexdigest(), 'bytes': len(data),
           'source_url': u, 'retrieved': mtime,
           'content_type': ctype, 'works': f['works'], 'langs': f['langs'], 'edition': f.get('edition'),
           'licence': f.get('licence'), 'sayings': f['sayings']}
    if 'wikisource' in host:
        try:
            pages = json.loads(data)['query']['pages']
            rec['wikisource'] = [{'title': pg['title'], 'revid': pg['revisions'][0]['revid'], 'timestamp': pg['revisions'][0]['timestamp']} for pg in pages if 'revisions' in pg]
        except Exception: pass
    if 'sefaria' in host:
        try:
            v = (json.loads(data).get('versions') or [{}])[0]
            rec['sefaria'] = {'versionTitle': v.get('versionTitle'), 'license': v.get('license'), 'versionSource': v.get('versionSource')}
        except Exception: pass
    prov.append(rec); print('ok', len(data), (rec['file'] or rec['external_path'])[-90:], flush=True)

(HERE / 'tier-a-provenance.json').write_text(json.dumps({'files': prov, 'failed': failed}, ensure_ascii=False, indent=1), encoding='utf-8')
print('stored', len(prov), 'failed', len(failed), 'bytes', sum(r['bytes'] for r in prov))
