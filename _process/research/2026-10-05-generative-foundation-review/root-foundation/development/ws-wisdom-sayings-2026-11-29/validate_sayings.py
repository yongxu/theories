#!/usr/bin/env python3
"""Check a folder of sayings, links and terms against row WS's design (DESIGN.md beside this file).

Usage: python3 -I validate_sayings.py <folder> [--registry registry.json] [--repo <root>] [--quiet]

The folder holds sayings*.jsonl / sayings/*.jsonl, links*.jsonl / links/*.jsonl and
terms*.jsonl / terms/*.jsonl, found recursively. Errors break the shape and fail the run;
warnings name what is owed or unlisted and never fail it. The registry is open by addition:
a language, script or system root not listed is a warning, so every language and every
symbol system can enter (Ren: "The system itself should fit all languages and all symbols.").
Text is compared as the source has it: up to canonical equivalence, with CJK compatibility ideographs held
distinct (canon), and a stored file is read through the decoder and match its saying names (source.decoder:
raw, html, tei, bilara, sefaria, mediawiki, plain-dehyphen; source.match: exact, ws-even, ws-free).
Standard library only; reads files, writes nothing. AI-written, 29-30 November 2026 (v2 for row WS).
"""
import argparse, collections, functools, hashlib, html as _html, json, os, re, sys, unicodedata
import xml.etree.ElementTree as _ET

HERE = os.path.dirname(os.path.abspath(__file__))
SAYING_ID = re.compile(r'^s-[a-z0-9]+(?:-[a-z0-9]+)*$')
TERM_ID = re.compile(r'^t-[a-z0-9]+(?:-[a-z0-9]+)*$')
LANG = re.compile(r'^[a-z]{3}$')
SCRIPT = re.compile(r'^[A-Z][a-z]{3}$')
SYSTEM = re.compile(r'^[a-z0-9]+(?:-[a-z0-9]+)*(?:/[a-z0-9]+(?:-[a-z0-9]+)*)*$')
SHA = re.compile(r'^[0-9a-f]{64}$')
READ_ID = re.compile(r'^r-[a-z0-9]+(?:-[a-z0-9]+)*$')
# CJK compatibility ideographs: canonically equivalent to unified ideographs in Unicode, yet sources use them for
# real distinctions (Korean reading-specific duplicates, glyph variants), so text comparison holds them distinct.
COMPAT = re.compile('([\uF900-\uFAFF\U0002F800-\U0002FA1F])')


def canon(s):
    """Text up to canonical equivalence (Greek oxia and tonos alike), with CJK compatibility ideographs kept as written."""
    return ''.join(p if COMPAT.fullmatch(p) else unicodedata.normalize('NFC', p) for p in COMPAT.split(s))


class Report:
    def __init__(self):
        self.errors, self.warnings = [], collections.Counter()
        self.examples = collections.defaultdict(list)

    def err(self, where, msg):
        self.errors.append(f'{where}: {msg}')

    def warn(self, where, kind):
        self.warnings[kind] += 1
        if len(self.examples[kind]) < 3:
            self.examples[kind].append(where)


def repo_root(start):
    d = os.path.abspath(start)
    while d != os.path.dirname(d):
        if os.path.exists(os.path.join(d, '.git')):
            return d
        d = os.path.dirname(d)
    return None


def files_of(folder, kind):
    out = []
    for dp, dn, fn in os.walk(folder):
        dn[:] = sorted(x for x in dn if not x.startswith('.'))
        for f in sorted(fn):
            if not f.endswith('.jsonl'):
                continue
            rel = os.path.relpath(os.path.join(dp, f), folder)
            parts = rel.split(os.sep)
            if f.startswith(kind) or kind in parts[:-1]:
                out.append(os.path.join(dp, f))
    return out


def read_jsonl(path, rep):
    rows = []
    with open(path, encoding='utf-8') as fh:
        for n, line in enumerate(fh, 1):
            if not line.strip():
                continue
            try:
                rows.append((f'{path}:{n}', json.loads(line)))
            except json.JSONDecodeError as e:
                rep.err(f'{path}:{n}', f'not JSON ({e.msg})')
    return rows


def check_lang_script(where, d, reg, rep, need_script):
    lang = d.get('lang')
    if not isinstance(lang, str) or not LANG.match(lang):
        rep.err(where, f'lang {lang!r} is not an ISO 639-3 code (three lowercase letters; zxx, und, mul for special cases)')
        return
    entry = reg['langs'].get(lang)
    if entry is None:
        rep.warn(where, f'lang not in registry (add it): {lang}')
    script = d.get('script')
    if script is not None:
        if not isinstance(script, str) or not SCRIPT.match(script):
            rep.err(where, f'script {script!r} is not an ISO 15924 code (e.g. Hant, Deva, Latn, Zmth)')
        elif script not in reg['scripts']:
            rep.warn(where, f'script not in registry (add it): {script}')
    elif need_script and entry and len(entry['scripts']) > 1:
        rep.warn(where, f'script owed: {lang} is written in several scripts')


def check_system(where, d, reg, rep):
    sysp = d.get('system')
    if not isinstance(sysp, str) or not SYSTEM.match(sysp):
        rep.err(where, f'system {sysp!r} is not a nested ASCII path such as chinese/daoist/laozi')
        return
    if sysp.split('/')[0] not in reg['system_roots']:
        rep.warn(where, f'system root not in registry (add it): {sysp.split("/")[0]}')


def sha256_of(path):
    h = hashlib.sha256()
    with open(path, 'rb') as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


LEGACY = ('utf-16', 'gb18030', 'big5', 'shift_jis', 'euc_jp', 'euc_kr', 'cp1256', 'cp1255', 'cp1251', 'iso-8859-7', 'cp1252')
CHARSET = re.compile(rb'charset=["\']?([A-Za-z0-9_\-]+)', re.I)


def decode(raw):
    """Text of a stored file in any encoding: UTF-8, else the declared charset, else a legacy encoding."""
    try:
        return raw.decode('utf-8-sig')
    except UnicodeDecodeError:
        pass
    m = CHARSET.search(raw[:4096])
    for enc in ((m.group(1).decode('ascii', 'ignore'),) if m else ()) + LEGACY:
        try:
            return raw.decode(enc)
        except (UnicodeDecodeError, LookupError):
            continue
    return raw.decode('utf-8', errors='replace')


TEI_SKIP = {'teiHeader', 'note', 'rdg', 'bibl', 'ref'}
TEI_BREAK = {'lb', 'pb', 'cb'}


def _local(tag):
    return tag.rsplit('}', 1)[-1] if isinstance(tag, str) else ''


def _tei(raw):
    """TEI or EpiDoc XML: the text under <text>, without header, notes, variant readings or references;
    <lb/>, <pb/> and <cb/> become a space unless break="no"; entities resolved by the parser."""
    root = _ET.fromstring(raw)
    body = next((e for e in root.iter() if _local(e.tag) == 'text'), root)
    out = []

    def walk(e):
        name = _local(e.tag)
        if name in TEI_SKIP:
            if e.tail: out.append(e.tail)
            return
        if name in TEI_BREAK:
            out.append('' if e.get('break') == 'no' else ' ')
        if e.text: out.append(e.text)
        for c in e: walk(c)
        if e.tail: out.append(e.tail)
    walk(body)
    return ''.join(out)


def _strip_markup(t):
    t = re.sub(r'<rt>.*?</rt>|<rp>.*?</rp>', '', t, flags=re.S)
    return _html.unescape(re.sub(r'<[^>]+>', '', t))


def _bilara(raw):
    """SuttaCentral bilara segments: the segment texts in the file's order."""
    return ''.join(v for v in json.loads(raw).values() if isinstance(v, str))


def _strings(o):
    if isinstance(o, str): yield o
    elif isinstance(o, list):
        for x in o: yield from _strings(x)
    elif isinstance(o, dict):
        for x in o.values(): yield from _strings(x)


def _sefaria(raw):
    """Sefaria's API: each version's text, a nested list of verses, in order, markup stripped."""
    d = json.loads(raw)
    vs = d.get('versions') if isinstance(d, dict) else None
    texts = [v.get('text') for v in vs] if vs else [d.get('text') or d.get('he')]
    return '\n'.join(_strip_markup(' '.join(_strings(t))) for t in texts if t is not None)


def _wikitext(t):
    t = re.sub(r'<ref[^>]*/>|<ref[^>]*>.*?</ref>', '', t, flags=re.S)
    # language-converter markup (zh): -{X}- protects X from variant conversion; keep X
    t = re.sub(r'-\{(?:[^{}|]*\|)?([^{}]*)\}-', r'\1', t)
    # list and indent markup at line starts (: * # ;)
    t = re.sub(r'(?m)^[:*#;]+', '', t)
    while True:
        u = re.sub(r'\{\{[^{}]*\}\}', '', t)
        if u == t: break
        t = u
    t = re.sub(r'\[\[(?:[^\]|]*\|)?([^\]]*)\]\]', r'\1', t)
    t = t.replace("'''", '').replace("''", '')
    return _strip_markup(t)


def _mediawiki(raw):
    """A MediaWiki API response (Wikisource): the page's wikitext or parsed HTML, markup stripped."""
    d = json.loads(raw)
    out = []
    for page in (d.get('query') or {}).get('pages') or []:
        for rev in page.get('revisions') or []:
            main = (rev.get('slots') or {}).get('main') or rev
            c = main.get('content') or main.get('*')
            if isinstance(c, str): out.append(_wikitext(c))
    parsed = (d.get('parse') or {}).get('text')
    if isinstance(parsed, dict): parsed = parsed.get('*')
    if isinstance(parsed, str): out.append(_strip_markup(parsed))
    return '\n'.join(out)


DECODERS = {
    'raw': lambda raw: decode(raw),
    'html': lambda raw: _strip_markup(decode(raw)),
    'tei': _tei,
    'bilara': _bilara,
    'sefaria': _sefaria,
    'mediawiki': _mediawiki,
    'plain-dehyphen': lambda raw: re.sub(r'-\r?\n\s*', '', decode(raw)),
}
LEVELS = {
    'exact': lambda t: t,
    'ws-even': lambda t: re.sub(r'\s+', ' ', t).strip(),
    'ws-free': lambda t: re.sub(r'\s+', '', t),
}


@functools.lru_cache(maxsize=64)
def decoded(raw, decoder):
    try:
        return canon(DECODERS[decoder](raw))
    except Exception:
        return None


def match_in(text, raw, decoder, level):
    body = decoded(raw, decoder)
    if body is None: return False
    f = LEVELS[level]
    return f(canon(text)) in f(body)


def find_match(text, raw):
    """The first (decoder, level) under which the text is found, cheapest first, or None."""
    for level in LEVELS:
        for dec in DECODERS:
            if match_in(text, raw, dec, level):
                return dec, level
    return None


def bodies(path, raw):
    """The decoded text, and for markup its text without tags (ruby readings dropped)."""
    text = canon(decode(raw))
    out = [text]
    if path.lower().endswith(('.html', '.htm', '.xml', '.xhtml')):
        plain = re.sub(r'<rt>.*?</rt>|<rp>.*?</rp>', '', text, flags=re.S)
        out.append(re.sub(r'<[^>]+>', '', plain))
    return out


def check_sayings(rows, reg, root, rep):
    ids = {}
    cache = {}
    for where, d in rows:
        if not isinstance(d, dict):
            rep.err(where, 'a saying is a JSON object')
            continue
        for k in ('id', 'text', 'lang', 'system', 'basis'):
            if k not in d:
                rep.err(where, f'missing {k}')
        sid = d.get('id')
        if isinstance(sid, str):
            if not SAYING_ID.match(sid):
                rep.err(where, f'id {sid!r} must be an ASCII slug starting s-')
            if sid in ids:
                rep.err(where, f'duplicate id {sid} (first at {ids[sid]})')
            ids.setdefault(sid, where)
        if d.get('coined'):
            rep.err(where, 'a coined phrase (our own crest) is never a saying')
        text = d.get('text', '')
        if not isinstance(text, str):
            rep.err(where, 'text must be a string (empty where withheld or owed)')
            text = ''
        form = d.get('form', 'text')
        if form not in reg['forms']:
            rep.err(where, f'form {form!r} not in {reg["forms"]}')
        if form != 'text':
            a = d.get('asset')
            if not (isinstance(a, dict) and a.get('path') and isinstance(a.get('sha256'), str) and SHA.match(a['sha256'])):
                rep.err(where, f'form {form} needs asset {{path, sha256}}')
            else:
                found = [p for p in (os.path.join(root or '', a['path']), os.path.join(os.path.dirname(where.rsplit(':', 1)[0]), a['path'])) if os.path.isfile(p)]
                if not found:
                    rep.warn(where, 'asset file not found (path is from the repository root or the file\'s folder)')
                elif sha256_of(found[0]) != a['sha256']:
                    rep.err(where, f'asset {a["path"]}: sha256 differs from the one given')
            if not isinstance(d.get('description'), dict):
                rep.warn(where, 'description owed for a form other than text')
        check_lang_script(where, d, reg, rep, need_script=bool(text))
        if d.get('scheme') is not None and not isinstance(d.get('scheme'), str):
            rep.err(where, 'scheme names a transliteration scheme, as a string')
        check_system(where, d, reg, rep)
        wh = d.get('withheld')
        if wh is not None:
            if wh not in reg['withheld']:
                rep.err(where, f'withheld {wh!r} not in {reg["withheld"]}')
            if text:
                rep.err(where, f'withheld ({wh}) but text is not empty')
            if wh == 'community-protocol':
                for r in d.get('renderings') or []:
                    if isinstance(r, dict) and r.get('text'):
                        rep.err(where, 'community-protocol: no rendering text may be published either')
        basis = d.get('basis')
        if basis not in reg['bases']:
            rep.err(where, f'basis {basis!r} not in {reg["bases"]}')
        elif basis == 'stored':
            src = d.get('source') if isinstance(d.get('source'), dict) else {}
            p, s = d.get('path') or src.get('path'), d.get('sha256') or src.get('sha256')
            if not p or not isinstance(s, str) or not SHA.match(s):
                rep.err(where, 'stored needs path and a sha256 of 64 hex digits (flat, or inside source)')
            elif root:
                full = os.path.join(root, p)
                if not os.path.isfile(full):
                    rep.err(where, f'stored file not found: {p}')
                else:
                    if full not in cache:
                        try:
                            raw = open(full, 'rb').read()
                            cache[full] = (hashlib.sha256(raw).hexdigest(), bodies(full, raw), raw)
                        except OSError as e:
                            rep.err(where, f'cannot read {p}: {e}')
                            continue
                    got, texts, raw = cache[full]
                    if got != s:
                        rep.err(where, f'sha256 of {p} is {got}, not the one given')
                    dec = src.get('decoder') or d.get('decoder')
                    lvl = src.get('match') or d.get('match') or 'exact'
                    if text and dec is not None:
                        if dec not in DECODERS or lvl not in LEVELS:
                            rep.err(where, f'decoder {dec!r} or match {lvl!r} unknown: decoders {sorted(DECODERS)}, matches {list(LEVELS)}')
                        elif not match_in(text, raw, dec, lvl):
                            rep.err(where, f'text not found in {p} by its named decoder {dec} at match {lvl}')
                    elif text and not any(canon(text) in b for b in texts):
                        m = find_match(text, raw)
                        if m:
                            rep.warn(where, f'found only after decoding: name source.decoder and source.match (here {m[0]}, {m[1]})')
                        else:
                            rep.err(where, f'text not found verbatim (up to canonical equivalence, compatibility ideographs exact, by any decoder) in {p}')
        elif basis == 'cited' and not d.get('edition'):
            rep.warn(where, 'cited without an edition')
        if not text and wh is None and form == 'text' and basis != 'recalled':
            rep.warn(where, 'text owed')
        for r in d.get('renderings') or []:
            if not isinstance(r, dict) or not r.get('lang'):
                rep.err(where, 'a rendering needs lang')
                continue
            if not LANG.match(r['lang']):
                rep.err(where, f'rendering lang {r["lang"]!r} is not ISO 639-3')
            if not r.get('translator'):
                rep.warn(where, 'rendering without translator')
        for t in d.get('transcriptions') or []:
            if not isinstance(t, dict) or not t.get('script') or not t.get('text'):
                rep.err(where, 'a transcription needs script and text')
            elif not SCRIPT.match(t['script']):
                rep.err(where, f'transcription script {t["script"]!r} is not ISO 15924')
        for x in d.get('derives_from') or []:
            if not isinstance(x, dict) or x.get('kind') not in reg['derive_kinds']:
                rep.err(where, f'derives_from needs kind in {reg["derive_kinds"]}')
            elif not (x.get('saying') or x.get('work')):
                rep.err(where, 'derives_from names a saying or a work')
    return ids


def record_ids(root):
    d = os.path.join(root, 'theories', 'becoming', 'results', 'records') if root else None
    if not d or not os.path.isdir(d):
        return None
    return {f[:-5] for f in os.listdir(d) if f.endswith('.json')}


def check_links(rows, reg, said, recs, rep, elsewhere=None):
    for where, d in rows:
        if not isinstance(d, dict):
            rep.err(where, 'a link is a JSON object')
            continue
        s = d.get('saying')
        if not s:
            rep.err(where, 'missing saying')
        elif s not in said:
            if elsewhere and s in elsewhere:
                rep.warn(where, 'cites a saying held in another folder (resolved there)')
            else:
                rep.warn(where, 'saying not found in this folder or any other searched (owed, or a typo)')
        rel = d.get('relation')
        if rel not in reg['relations']:
            rep.err(where, f'relation {rel!r} not in {reg["relations"]}')
        w = d.get('wisdom')
        if w is None and rel != 'no-counterpart':
            rep.err(where, 'wisdom is empty only for no-counterpart')
        if w is not None and rel == 'no-counterpart':
            rep.warn(where, 'no-counterpart with a wisdom named')
        for x in ([w] if isinstance(w, str) else (w or [])):
            if recs is not None and isinstance(x, str) and x not in recs:
                rep.warn(where, 'wisdom is not a record id (a page or new node?)')
        if not d.get('read_by'):
            rep.warn(where, 'read_by owed')
        if not isinstance(d.get('checked'), bool):
            rep.warn(where, 'checked should be true or false')


ARABIC = {'ara', 'arb', 'jrb'}
ARTICLE = ('\u0627\u0644', '\u0671\u0644')  # ال and ٱل
LEXICALIZED = {'\u0627\u0644\u0644\u0647'}  # الله: the article is part of the word


def check_terms(rows, reg, recs, rep):
    ids = {}
    for where, d in rows:
        if not isinstance(d, dict):
            rep.err(where, 'a term is a JSON object')
            continue
        tid = d.get('id')
        if not isinstance(tid, str) or not TERM_ID.match(tid):
            rep.err(where, f'id {tid!r} must be an ASCII slug starting t-')
        elif tid in ids:
            rep.err(where, f'duplicate id {tid} (first at {ids[tid]})')
        else:
            ids[tid] = where
        word = d.get('word')
        if not word:
            rep.err(where, 'missing word (the headword, in the form a dictionary of its language lists)')
        elif d.get('lang') in ARABIC and word.startswith(ARTICLE) and word not in LEXICALIZED:
            rep.warn(where, 'headword owed: an Arabic headword drops the article; keep the surface form under forms')
        for f in d.get('forms') or []:
            if not isinstance(f, dict) or not f.get('text'):
                rep.err(where, 'a form needs text (the surface form as a saying has it) and, where known, saying')
        check_lang_script(where, d, reg, rep, need_script=False)
        check_system(where, d, reg, rep)
        sense = d.get('sense')
        if not isinstance(sense, dict) or not sense.get('en') or not sense.get('zh'):
            rep.warn(where, 'sense owed in en and zh')
        for n in d.get('notions') or []:
            if not isinstance(n, dict) or n.get('relation') not in reg['notion_relations']:
                rep.err(where, f'a notion needs relation in {reg["notion_relations"]}')
            elif recs is not None and n.get('notion') not in recs:
                rep.warn(where, 'notion is not a record id (a grammar word or new node?)')
    return ids


def check_read(folder, said, rep):
    """A reading pass's read.json, where the folder has one: its fields, and that every saying it asks to recheck is its own."""
    path = os.path.join(folder, 'read.json')
    if not os.path.isfile(path):
        rep.warn(folder, 'read.json owed (scope, method, absent list, summary, recheck)')
        return
    try:
        d = json.load(open(path, encoding='utf-8'))
    except json.JSONDecodeError as e:
        rep.err(path, f'not JSON ({e.msg})')
        return
    if not isinstance(d.get('id'), str) or not READ_ID.match(d['id']):
        rep.err(path, 'id must be an ASCII slug starting r-')
    for k in ('reader', 'date', 'scope', 'method'):
        if not d.get(k):
            rep.warn(path, f'read.json: {k} owed')
    if not isinstance(d.get('absent'), list):
        rep.warn(path, 'read.json: absent owed (what was searched for and not found, a list)')
    sm = d.get('summary')
    if not isinstance(sm, dict) or not sm.get('en') or not sm.get('zh'):
        rep.warn(path, 'read.json: summary owed in en and zh')
    for x in d.get('recheck') or []:
        sid = x if isinstance(x, str) else (x.get('saying') if isinstance(x, dict) else None)
        if not sid:
            rep.err(path, 'recheck entries are a saying id, or {saying, why}')
        elif sid not in said:
            rep.err(path, f'recheck names {sid}, which is not a saying of this pass')


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('folder')
    ap.add_argument('--registry', default=os.path.join(HERE, 'registry.json'))
    ap.add_argument('--repo', default=None)
    ap.add_argument('--quiet', action='store_true')
    ap.add_argument('--with', dest='others', action='append', default=None,
                    help='other folders whose sayings links may cite (repeatable); default: the folder\'s sibling folders')
    a = ap.parse_args()
    reg = json.load(open(a.registry, encoding='utf-8'))
    root = a.repo or repo_root(a.folder)
    rep = Report()
    rows = {k: [r for f in files_of(a.folder, k) for r in read_jsonl(f, rep)] for k in ('sayings', 'links', 'terms')}
    said = check_sayings(rows['sayings'], reg, root, rep)
    recs = record_ids(root)
    folder = os.path.abspath(a.folder)
    others = a.others if a.others is not None else [os.path.join(os.path.dirname(folder), x) for x in sorted(os.listdir(os.path.dirname(folder)))
                                                     if os.path.isdir(os.path.join(os.path.dirname(folder), x))]
    elsewhere, terms_elsewhere = {}, {}
    for o in others:
        if os.path.abspath(o) == folder:
            continue
        for kind, into in (('sayings', elsewhere), ('terms', terms_elsewhere)):
            for f in files_of(o, kind):
                for w2, d2 in read_jsonl(f, Report()):
                    if isinstance(d2, dict) and isinstance(d2.get('id'), str):
                        into.setdefault(d2['id'], w2)
    for sid, w0 in said.items():
        if sid in elsewhere:
            rep.err(w0, f'saying {sid} is also held at {elsewhere[sid]}: cite it from one folder, do not copy it')
    check_links(rows['links'], reg, said, recs, rep, elsewhere)
    termed = check_terms(rows['terms'], reg, recs, rep)
    check_read(os.path.abspath(a.folder), said, rep)
    for tid, w0 in termed.items():
        if tid in terms_elsewhere:
            rep.err(w0, f'term {tid} is also held at {terms_elsewhere[tid]}: one system\'s word is defined once; cite it, do not copy it')
    langs = collections.Counter(d.get('lang') for _, d in rows['sayings'] if isinstance(d, dict))
    systems = collections.Counter(str(d.get('system', '')).split('/')[0] for _, d in rows['sayings'] if isinstance(d, dict))
    print(f'sayings {len(rows["sayings"])}, links {len(rows["links"])}, terms {len(rows["terms"])}; '
          f'{len(langs)} languages, {len(systems)} system roots; errors {len(rep.errors)}, warnings {sum(rep.warnings.values())}')
    if not a.quiet:
        print('languages:', ', '.join(f'{k} {v}' for k, v in langs.most_common()))
        print('system roots:', ', '.join(f'{k} {v}' for k, v in systems.most_common()))
        for e in rep.errors[:60]:
            print('ERROR', e)
        if len(rep.errors) > 60:
            print(f'... {len(rep.errors) - 60} more errors')
        for k, n in rep.warnings.most_common():
            print(f'warn  {n:5d}  {k}   e.g. {"; ".join(rep.examples[k])}')
    sys.exit(1 if rep.errors else 0)


if __name__ == '__main__':
    main()
