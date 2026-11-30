#!/usr/bin/env python3
"""Row WT: map each original-language page the readings quoted to the form it would be stored in,
measure its size by fetching it once (nothing is saved), and note its licence.

usage: python3 -B map_b1.py   (writes b1.sources.jsonl beside it)
"""
import json, re, subprocess, time, urllib.parse
from pathlib import Path

HERE = Path(__file__).parent
B1 = json.load(open('/private/tmp/claude-501/-Users-ren-theories/7798ea05-bcfb-4c4d-b8a4-1950faf8e676/scratchpad/b1.json'))
UA = 'Mozilla/5.0 (research client; text provenance check)'

LICENCE = {
    'wikisource': ('pre-modern text public domain; Wikisource markup CC BY-SA 4.0', 'https://creativecommons.org/licenses/by-sa/4.0/'),
    'perseus': ('PerseusDL / OpenGreekAndLatin XML, CC BY-SA 4.0', 'https://creativecommons.org/licenses/by-sa/4.0/'),
    'suttacentral': ('SuttaCentral bilara-data root text, CC0', 'https://creativecommons.org/publicdomain/zero/1.0/'),
    'gretil': ('GRETIL e-text: research use; terms in each file header (to confirm per file)', 'https://gretil.sub.uni-goettingen.de/gretil.html'),
    'sefaria': ('Sefaria API: licence of the Hebrew version as the API reports it', 'https://www.sefaria.org/terms'),
    'latinlibrary': ('The Latin Library: public-domain texts, free to use', 'https://www.thelatinlibrary.com/'),
    'quran': ('Qur\'an text public domain; Quran.com API terms of use (to confirm)', 'https://api-docs.quran.com/'),
    'unknown': ('to confirm with the site', None),
}

def fetch_size(url):
    try:
        r = subprocess.run(['curl', '-sL', '-m', '60', '-A', UA, '-o', '/dev/null', '-w', '%{http_code} %{size_download} %{content_type}', url],
                           capture_output=True, text=True, timeout=90)
        code, size, ctype = (r.stdout.split(' ', 2) + ['', '', ''])[:3]
        return int(code or 0), int(float(size or 0)), ctype
    except Exception as e:
        return 0, 0, f'error {e}'

def fetch_json(url):
    r = subprocess.run(['curl', '-sL', '-m', '60', '-A', UA, url], capture_output=True, timeout=90)
    return r.stdout

def map_url(u, w):
    p = urllib.parse.urlparse(u); host = p.netloc
    if host.endswith('wikisource.org'):
        lang = host.split('.')[0]
        title = urllib.parse.unquote(p.path.split('/wiki/', 1)[-1]) if '/wiki/' in p.path else urllib.parse.unquote(p.path.lstrip('/').split('/', 1)[-1])
        api = (f'https://{host}/w/api.php?action=query&prop=revisions&rvprop=ids|timestamp|content&rvslots=main'
               f'&format=json&formatversion=2&titles={urllib.parse.quote(title)}')
        return api, 'mediawiki-api-json', 'wikisource', f'{lang}.wikisource page {title}; stored as the API response at the current revision, as in sources/chinese-classical-texts/wikisource/'
    if host == 'raw.githubusercontent.com':
        lic = 'suttacentral' if 'bilara' in u or 'suttacentral' in u.lower() else 'perseus'
        return u, 'xml' if u.endswith('.xml') else 'json' if u.endswith('.json') else 'text', lic, ''
    if host == 'gretil.sub.uni-goettingen.de':
        return u, 'html' if u.endswith(('.htm', '.html')) else 'text', 'gretil', ''
    if host in ('www.sefaria.org', 'www.sefaria.org.il'):
        ref = urllib.parse.unquote(p.path.lstrip('/'))
        m = re.match(r'(.+?)\.(\d+[ab]?)(?:\.\d+.*)?$', ref)
        chap = f'{m.group(1)}.{m.group(2)}' if m else ref
        return f'https://www.sefaria.org/api/v3/texts/{urllib.parse.quote(chap)}?version=hebrew', 'sefaria-api-json', 'sefaria', f'whole chapter {chap}, Hebrew version'
    if host == 'mechon-mamre.org':
        return None, None, None, 'Mechon Mamre text is not openly licensed; the same chapter to come from Sefaria\'s Hebrew version instead (saying text to be re-checked against it)'
    if host in ('api.quran.com', 'quran.com'):
        m = re.search(r'/(\d+)(?:[:/]|$)', p.path) or re.search(r'chapter[s]?/(\d+)', u)
        ch = m.group(1) if m else None
        if ch:
            return f'https://api.quran.com/api/v4/quran/verses/uthmani?chapter_number={ch}', 'json', 'quran', f'sura {ch}, Uthmani text'
        return u, 'json', 'quran', ''
    if host == 'www.thelatinlibrary.com':
        return u, 'html', 'latinlibrary', ''
    if host == 'ctext.org':
        return None, None, None, 'ctext refuses scripted requests; the Wikisource copy of the same text to be used instead (saying text to be re-checked)'
    if host == 'www.acu.ac.uk':
        return None, None, None, 'a modern article (copyright); only the proverb it transcribes is a saying, so nothing is stored'
    if u.lower().endswith('.pdf') or '.pdf#' in u.lower():
        return u.split('#')[0], 'pdf', 'unknown', 'a PDF; public domain only if the edition is (see note)'
    return u, 'html', 'unknown', ''

out = []
last = {}
for w in B1:
    for u in w['orig_urls']:
        imp, fmt, lic, note = map_url(u, w)
        rec = {'lang': w['lang'], 'work': w['work'], 'saying_ids': [i for i in w['sayings']], 'cited_url': u,
               'source_url': imp, 'format': fmt, 'licence': LICENCE.get(lic, (None, None))[0] if lic else None,
               'licence_url': LICENCE.get(lic, (None, None))[1] if lic else None, 'note': note}
        if imp:
            host = urllib.parse.urlparse(imp).netloc
            if time.time() - last.get(host, 0) < 1.2:
                time.sleep(1.2)
            code, size, ctype = fetch_size(imp)
            last[host] = time.time()
            rec.update({'http': code, 'size_bytes': size, 'content_type': ctype})
            if lic == 'sefaria' and code == 200:
                try:
                    j = json.loads(fetch_json(imp))
                    v = (j.get('versions') or [{}])[0]
                    rec['edition'] = v.get('versionTitle'); rec['licence'] = f"Sefaria: {v.get('license')}"
                    rec['licence_url'] = v.get('versionSource')
                except Exception as e:
                    rec['note'] += f'; licence not read ({e})'
        out.append(rec)
        print(rec.get('http'), rec.get('size_bytes'), (imp or 'NONE')[:90], flush=True)
(HERE / 'b1.sources.jsonl').write_text('\n'.join(json.dumps(r, ensure_ascii=False) for r in out) + '\n', encoding='utf-8')
print('done', len(out))
