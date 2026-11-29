#!/usr/bin/env python3
"""Check row WT's sayings against the texts stored in sources/world-traditions-texts/.

For every saying that a stored file is listed for, the file is decoded:
- Wikisource API JSON: its wikitext, with the markup removed as verify_ro.py does;
- Sefaria API JSON: its text arrays, with HTML removed;
- Tanzil XML: its aya texts;
- TEI, XML and HTML: with the tags removed;
- plain text: as stored.

The saying's text is then looked for at four levels, and the first level that finds it is reported:
- exact: as stored;
- nfc: both sides NFC-normalized, with whitespace collapsed;
- marks: the same, with Hebrew cantillation, Arabic Qur'anic annotation marks and the punctuation
  varying between editions removed;
- letters: letters only, casefolded (a loose match: the words are there, but the edition differs in
  marks or punctuation).

Only exact and nfc support basis "stored"; the other two say the saying is to be re-checked against
the edition. A saying with no text is reported as owed, with the file that now holds its passage.

usage: python3 -I verify_wt.py [--write-report PATH]
"""
import html, json, re, sys, unicodedata
from pathlib import Path

ROOT = Path(__file__).resolve().parents[7]
SRC = ROOT / 'sources/world-traditions-texts'
STUDY = Path(__file__).resolve().parents[1]

def clean_wiki(text):
    text = html.unescape(text)
    text = re.sub(r'\{\{(?:yw|\+)\|([^{}]*)\}\}', r'\1', text)
    text = re.sub(r'-\{(?:[A-Za-z]\|)?|\}-', '', text)
    text = re.sub(r'\[\[(?:[^\]|]*\|)?([^\]]*)\]\]', r'\1', text)
    text = re.sub(r'\{\{另\|([^|}]*)\|[^}]*\}\}', r'\1', text)
    text = re.sub(r'\{\{[^{}]*\}\}', '', text)
    return re.sub(r'<[^>]+>', '', text)

def flatten(x):
    if isinstance(x, str): return [x]
    if isinstance(x, list): return [s for i in x for s in flatten(i)]
    return []

def decode_bytes(raw):
    for enc in ('utf-8', 'cp932', 'gb18030', 'big5', 'cp1252'):
        try: return raw.decode(enc)
        except UnicodeDecodeError: pass
    return raw.decode('utf-8', 'replace')

def read_text(path):
    raw = path.read_bytes(); t = decode_bytes(raw); name = path.name.lower()
    if name.endswith('.json'):
        try:
            j = json.loads(t)
        except json.JSONDecodeError:
            return t
        if 'query' in j:
            return '\n'.join(clean_wiki(pg['revisions'][0]['slots']['main']['content']) for pg in j['query']['pages'] if 'revisions' in pg)
        if 'parse' in j:
            w = j['parse'].get('wikitext') or j['parse'].get('text') or ''
            if isinstance(w, dict): w = w.get('*', '')
            return clean_wiki(w) if 'wikitext' in j['parse'] else re.sub(r'<[^>]+>', '', html.unescape(w))
        if 'versions' in j:
            return '\n'.join(re.sub(r'<[^>]+>', '', html.unescape(s)) for v in j['versions'] for s in flatten(v.get('text')))
        return ' '.join(s for s in flatten(list(j.values())) if isinstance(s, str))
    if 'quran' in name and name.endswith('.xml'):
        return '\n'.join(html.unescape(m) for m in re.findall(r'text="([^"]*)"', t))
    if name.endswith(('.xml', '.htm', '.html', '.shtml')) or '<html' in t[:2000].lower() or '<tei' in t[:2000].lower():
        t = re.sub(r'(?is)<(script|style)[^>]*>.*?</\1>', ' ', t)
        return html.unescape(re.sub(r'<[^>]+>', ' ', t))
    return t

WS = re.compile(r'\s+')
MARKS = re.compile('[֑-ֽ֯׀׃׆ۖ-ۭؐ-ؚ‌‍‎‏]')
PUNCT = re.compile(r'[\s,.;:·!?¡¿\'"“”‘’«»()\[\]{}<>「」『』《》〈〉，。、；：！？…—–\-־׀׃׳״]+')

def levels(s):
    n = unicodedata.normalize('NFC', s)
    nfc = WS.sub(' ', n).strip()
    marks = PUNCT.sub(' ', MARKS.sub('', unicodedata.normalize('NFC', n))).strip()
    marks = WS.sub(' ', marks)
    letters = ''.join(c for c in unicodedata.normalize('NFKD', n) if unicodedata.category(c)[0] == 'L').casefold()
    return {'exact': s, 'nfc': nfc, 'marks': marks, 'letters': letters}

def main():
    prov = json.loads((SRC / 'PROVENANCE.json').read_text(encoding='utf-8'))
    by_saying = {}
    for f in prov['files']:
        if not f.get('file'): continue
        for sid in f['sayings']:
            by_saying.setdefault(sid, []).append(f)
    texts, lv = {}, {}
    results = []
    for p in sorted((STUDY / 'sayings').glob('*.jsonl')):
        for line in p.read_text(encoding='utf-8').splitlines():
            if not line.strip(): continue
            s = json.loads(line); sid = s['id']; files = by_saying.get(sid, [])
            if not files: continue
            text = s.get('text') or ''
            if not text:
                results.append({'saying': sid, 'result': 'owed', 'file': files[0]['file']}); continue
            got = None
            ls = levels(text)
            for f in files:
                if f['file'] not in texts:
                    texts[f['file']] = read_text(SRC / f['file']); lv[f['file']] = levels(texts[f['file']])
                for k in ('exact', 'nfc', 'marks', 'letters'):
                    if ls[k] and ls[k] in lv[f['file']][k]:
                        if got is None or ['exact', 'nfc', 'marks', 'letters'].index(k) < ['exact', 'nfc', 'marks', 'letters'].index(got[0]):
                            got = (k, f)
                        break
            results.append({'saying': sid, 'result': got[0] if got else 'not-found', 'file': (got[1] if got else files[0])['file'],
                            'sha256': (got[1] if got else files[0])['sha256']})
    from collections import Counter
    c = Counter(r['result'] for r in results)
    print(dict(c), 'of', len(results), 'sayings with a stored file')
    if '--write-report' in sys.argv:
        out = Path(sys.argv[sys.argv.index('--write-report') + 1])
        out.write_text(json.dumps({'counts': dict(c), 'results': results}, ensure_ascii=False, indent=1), encoding='utf-8')
    return results

if __name__ == '__main__':
    main()
