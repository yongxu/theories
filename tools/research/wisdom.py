#!/usr/bin/env python3
"""Row WS's wisdom store: one wisdom, many sayings, in every language and every symbol system.

The store is theories/becoming/results/wisdom/. Each reading pass is a folder of its own under passes/<read-id>/:
read.json (who read, how, what was found absent), sayings.jsonl, links.jsonl and terms.jsonl, one record per line and
one writer per file. A wisdom's laws are the result records in results/records/; nothing about a law is copied here.
Design: _process/research/2026-10-05-generative-foundation-review/root-foundation/development/ws-wisdom-sayings-2026-11-29/DESIGN.md.

    python3 -B tools/research/wisdom.py check [<folder> ...] [--with <folder> ...]
        every pass in the store, or the folders given (a row's draft), each against all the others;
    python3 -B tools/research/wisdom.py pages [--out <dir>]
        one page per wisdom with a law, written by the train, never committed by a writer;
    python3 -B tools/research/wisdom.py index --db <file>
        the wisdom tables alone; atlas_index.py adds the same tables to the map's one index;
    python3 -B tools/research/wisdom.py new <system> --row <ID> [--slug <slug>] [--out <dir>]
        create a claimed draft reading pass skeleton dated from the clock;
    python3 -B tools/research/wisdom.py find "<query>"
        search result records and store sayings by plain-language meaning;
    python3 -B tools/research/wisdom.py second-read {sample|blind|verdicts} ...
        draw seeded samples, emit blind packets (no relations or correspondence), and score verdicts;
    python3 -B tools/research/wisdom.py land <draft> <read-id>
        check a draft cleanly, move it into passes/<read-id>/, and rebuild the store pages.

Errors break the shape and fail the run; warnings name what is owed. Languages and scripts are checked against the
standard tables in sources/standards-2026-11-30/ (ISO 639-3, ISO 15924), so every language and script is valid from
the start and an unknown code is a typo. Text is compared as the source has it: canonical equivalents alike, CJK
compatibility ideographs distinct (canon). A stored file is read through the decoder and match its saying names
(source.decoder: raw, html, tei, bilara, sefaria, mediawiki, plain-dehyphen; source.match: exact, ws-even, ws-free).
Standard library only; check and index read files and write nothing in the repository. AI-written, 29-30 November 2026.
"""
import argparse, collections, datetime, functools, hashlib, html as _html, json, math, os, random, re, shutil, sqlite3, sys, tempfile, unicodedata
import xml.etree.ElementTree as _ET
from itertools import combinations
from pathlib import Path

if __package__:
    from .daoli_rosetta import PARADIGMS, load_store_rosetta
else:
    from daoli_rosetta import PARADIGMS, load_store_rosetta

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
STORE = os.path.join(ROOT, 'theories', 'becoming', 'results', 'wisdom')
PAGES = os.path.join(STORE, 'pages')
PASSES = os.path.join(STORE, 'passes')
MAPS = os.path.join(STORE, 'maps')
SYSTEMS = os.path.join(STORE, 'systems')
WISDOMS = os.path.join(STORE, 'wisdoms')
REGISTRY = os.path.join(STORE, 'registry.json')
STANDARDS = os.path.join(ROOT, 'sources', 'standards-2026-11-30')
VALID_REGISTERS = frozenset({'formal', 'empirical', 'normative', 'translation'})
VALID_EMPIRICAL_VERDICTS = frozenset({'REFUTED', 'UNREFUTED_ON_PREFIX', 'UNDECIDED'})
FORBIDDEN_EMPIRICAL_VERDICTS = frozenset({'VALID', 'CERTIFIED', 'PROVED', 'TRUE'})
PASSED_RECORD_STATUSES = frozenset({'recorded-checked', 'reviewed-scoped'})
SAYING_ID = re.compile(r'^s-[a-z0-9]+(?:-[a-z0-9]+)*$')
TERM_ID = re.compile(r'^t-[a-z0-9]+(?:-[a-z0-9]+)*$')
WISDOM_ID = re.compile(r'^[a-z][a-z0-9]*(?:-[a-z0-9]+)*$')
WISDOM_CASE_ROLES = ('states', 'case', 'part')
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


def passage_key(text):
    """Candidate evidence, not identity: canon with even whitespace and optional final sentence punctuation."""
    text = ' '.join(canon(text).split())
    return text.rstrip('。.!?！？') or text or None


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


def _json(path):
    with open(path, encoding='utf-8') as fh:
        return json.load(fh)


def _bytes(path):
    with open(path, 'rb') as fh:
        return fh.read()


def _lines(path):
    with open(path, encoding='utf-8') as fh:
        return fh.read().splitlines(keepends=True)


def load_standards(folder=STANDARDS):
    """The ISO 639-3 language names and the ISO 15924 script names, from the stored standard tables, or empty dicts."""
    iso3, scripts = {}, {}
    tab, txt = os.path.join(folder, 'iso-639-3.tab'), os.path.join(folder, 'iso15924.txt')
    if os.path.isfile(tab):
        for i, line in enumerate(_lines(tab)):
            f = line.rstrip('\n').split('\t')
            if i and len(f) > 6:
                iso3[f[0]] = f[6]
    if os.path.isfile(txt):
        for line in _lines(txt):
            if line.strip() and not line.startswith('#'):
                f = line.split(';')
                scripts[f[0]] = f[2]
    return iso3, scripts


def load_registry(path=REGISTRY, standards=STANDARDS):
    """The store's closed lists, with every ISO 639-3 language and ISO 15924 script attached."""
    reg = _json(path)
    reg['iso639'], reg['iso15924'] = load_standards(standards)
    return reg


def check_lang_script(where, d, reg, rep, need_script):
    lang = d.get('lang')
    if not isinstance(lang, str) or not LANG.match(lang):
        rep.err(where, f'lang {lang!r} is not an ISO 639-3 code (three lowercase letters; zxx, und, mul for special cases)')
        return
    entry = reg['langs'].get(lang)
    if reg.get('iso639'):
        if lang not in reg['iso639']:
            rep.err(where, f'lang {lang!r} is not in ISO 639-3 (sources/standards-2026-11-30/iso-639-3.tab)')
    elif entry is None:
        rep.warn(where, f'lang not in registry (add it): {lang}')
    script = d.get('script')
    if script is not None:
        if not isinstance(script, str) or not SCRIPT.match(script):
            rep.err(where, f'script {script!r} is not an ISO 15924 code (e.g. Hant, Deva, Latn, Zmth)')
        elif reg.get('iso15924'):
            if script not in reg['iso15924']:
                rep.err(where, f'script {script!r} is not in ISO 15924 (sources/standards-2026-11-30/iso15924.txt)')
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


@functools.lru_cache(maxsize=4)
def tracked(root):
    """The repository's tracked paths: a stored source must be one of them (an ignored file is private, not a source)."""
    import subprocess
    try:
        out = subprocess.run(['git', '-C', root, 'ls-files', '-z'], capture_output=True, check=True).stdout
    except (OSError, subprocess.CalledProcessError):
        return None
    return frozenset(x.decode('utf-8', 'replace') for x in out.split(b'\0') if x)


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
                known = tracked(root)
                if known is not None and p not in known:
                    rep.err(where, f'stored file is not tracked in git: {p} (an ignored file is private; '
                                   'cite it, or withhold the text, instead of storing it)')
                    continue
                if not os.path.isfile(full):
                    rep.err(where, f'stored file not found: {p}')
                else:
                    if full not in cache:
                        try:
                            raw = _bytes(full)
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
        elif basis == 'cited' and not d.get('edition') and not (d.get('source_basis') == 'read-in-repo' and d.get('work')):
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


def record_statuses(root):
    d = os.path.join(root, 'theories', 'becoming', 'results', 'records') if root else None
    if not d or not os.path.isdir(d):
        return None
    out = {}
    for f in os.listdir(d):
        if f.endswith('.json'):
            try:
                out[f[:-5]] = _json(os.path.join(d, f)).get('status')
            except (ValueError, OSError):
                out[f[:-5]] = None
    return out


def verified_lean_decls(root):
    """Exact verified Lean declarations from passed Lake receipts only, or None if no Lean receipts exist under root."""
    if not root:
        return None
    lean_base = Path(root) / 'experiments/integrated-correction/general-framework/generative-basis/lean'
    if not (lean_base / 'becoming/becoming-verification.json').is_file():
        return None
    if __package__:
        from . import lean_anchors as la
    else:
        import lean_anchors as la
    return set(la.collect_verified_anchor_index(Path(root), strict_sha=True).keys())


def validate_register_entry(entry, where, rep, *, rec_statuses=None, verified_decls=None, require_register=True):
    """Enforce mutually exclusive register in {'formal', 'empirical', 'normative', 'translation'}."""
    reg_val = entry.get('register')
    if reg_val is None:
        if require_register:
            rep.err(where, f'missing register (must be one of {sorted(VALID_REGISTERS)})')
        return
    if not isinstance(reg_val, str) or reg_val not in VALID_REGISTERS:
        rep.err(where, f'register {reg_val!r} must be a single value in {sorted(VALID_REGISTERS)}')
        return
    if reg_val == 'formal':
        if entry.get('non_canonical'):
            rep.err(where, 'formal register must not set non_canonical=true')
        anchors = entry.get('lean_anchors')
        if not isinstance(anchors, list) or not anchors or not all(isinstance(a, str) and a.strip() for a in anchors):
            rep.err(where, 'formal register requires non-empty lean_anchors')
        elif verified_decls is not None:
            for a in anchors:
                if a not in verified_decls:
                    rep.err(where, f'formal register unverified lean_anchor: {a}')
        rids = [c.get('record') for c in (entry.get('cases') or []) if isinstance(c, dict) and c.get('record')]
        for rid in (entry.get('record_ids') or []):
            if isinstance(rid, str) and rid:
                rids.append(rid)
        if not rids:
            rep.err(where, 'formal register requires >= 1 backing record in record_ids or cases')
        elif rec_statuses is not None:
            for rid in rids:
                if rid not in rec_statuses:
                    rep.err(where, f'formal register missing backing record: {rid}')
                elif rec_statuses[rid] not in PASSED_RECORD_STATUSES:
                    rep.err(where, f'formal register backing record {rid!r} has non-passed status {rec_statuses[rid]!r}')
    elif reg_val == 'empirical':
        if entry.get('lean_anchors', []) != []:
            rep.err(where, f'empirical register forbids lean_anchors (got {entry.get("lean_anchors")!r})')
        if not _txt(entry.get('protocol')):
            rep.err(where, 'empirical register requires non-empty protocol')
        if not _txt(entry.get('falsifier')):
            rep.err(where, 'empirical register requires non-empty falsifier')
        verdict = entry.get('verdict')
        if isinstance(verdict, str) and verdict.upper() in FORBIDDEN_EMPIRICAL_VERDICTS:
            rep.err(where, f'empirical register forbids verdict {verdict!r} (must be REFUTED, UNREFUTED_ON_PREFIX, or UNDECIDED)')
        elif verdict not in VALID_EMPIRICAL_VERDICTS:
            rep.err(where, f'empirical register verdict {verdict!r} must be in {sorted(VALID_EMPIRICAL_VERDICTS)}')
    elif reg_val == 'normative':
        if 'lean_anchors' not in entry or entry.get('lean_anchors') != []:
            rep.err(where, f'normative register hard-locks lean_anchors == [] (got {entry.get("lean_anchors")!r})')
        if entry.get('record_ids', []) != []:
            rep.err(where, f'normative register hard-locks record_ids == [] (got {entry.get("record_ids")!r})')
        if entry.get('cases', []) != []:
            rep.err(where, f'normative register hard-locks cases == [] (got {entry.get("cases")!r})')
    elif reg_val == 'translation':
        if entry.get('non_canonical') is not True:
            rep.err(where, 'translation register requires non_canonical == true')
        cases = entry.get('cases')
        has_cases = isinstance(cases, list) and len(cases) > 0
        has_wisdom = bool(_txt(entry.get('wisdom')) or (isinstance(entry.get('wisdom'), list) and entry['wisdom']))
        has_target = bool(_txt(entry.get('target_ref')))
        if not (has_cases or has_wisdom or has_target):
            rep.err(where, 'translation register requires a canonical target pointer (wisdom, cases, or target_ref)')


SITUATION_KINDS = ('holds', 'fails', 'decides', 'outside', 'part')


def _record_sources(rid, root):
    p = os.path.join(root, 'theories', 'becoming', 'results', 'records', f'{rid}.json') if root and rid else None
    if not p or not os.path.isfile(p):
        return None
    return [b.get('source') for b in _json(p).get('proof_bindings') or [] if isinstance(b, dict) and b.get('source')]


_IMPORT_MOD = re.compile(r'^[ \t]*import[ \t]+([A-Za-z_][A-Za-z0-9_.]*)', re.M)


def _expand_local_imports(sources, root):
    """Expand bound Lean files with local `import ...` modules resolved under package roots in `root`."""
    if not root or not sources:
        return list(sources or [])
    abs_root = os.path.abspath(root)
    seen, seen_set, queue = [], set(), list(sources)
    while queue:
        src = queue.pop(0)
        if not src or src in seen_set:
            continue
        seen_set.add(src)
        seen.append(src)
        p = os.path.abspath(os.path.join(abs_root, src))
        if not os.path.isfile(p):
            continue
        try:
            with open(p, encoding='utf-8') as fh:
                head = fh.read(8192)
        except OSError:
            continue
        roots, d = [], os.path.dirname(p)
        while True:
            roots.append(d)
            if d == abs_root or os.path.dirname(d) == d:
                break
            d = os.path.dirname(d)
        for m in _IMPORT_MOD.finditer(head):
            rel_mod = os.path.join(*m.group(1).split('.')) + '.lean'
            for rdir in roots:
                cand = os.path.join(rdir, rel_mod)
                if os.path.isfile(cand):
                    rel = os.path.relpath(cand, abs_root).replace(os.sep, '/')
                    if rel not in seen_set:
                        queue.append(rel)
                    break
    return seen


EXTENTS = ('every', 'every-weighted', 'share-to-one', 'positive-share', 'some')     # strongest first
HOLDS_SIDE = ('every', 'every-weighted')   # a holds side for an always-claim: every course, or every course that carries weight
ENTRY_BASES = ('class', 'example')
FORMS = ('exactly-where', 'necessary', 'sufficient')
MAP_KINDS = ('region', 'decides')


def _txt(v):
    return (isinstance(v, str) and v.strip()) or (isinstance(v, dict) and str(v.get('en') or '').strip())


def load_maps(root=ROOT):
    """The laws' maps (row WS, 1 December 2026; Ren: "for what we have formalized, they can be the wisdom that guide us
    to map more out"): one file per result record under wisdom/maps/, the situations its laws tell apart, each written
    and second-read once, on which sayings are placed."""
    d = os.path.join(root, os.path.relpath(MAPS, ROOT))
    out = {}
    if os.path.isdir(d):
        for f in sorted(os.listdir(d)):
            if f.endswith('.json'):
                try:
                    out[f[:-5]] = (os.path.join(d, f), _json(os.path.join(d, f)))
                except (ValueError, OSError):
                    out[f[:-5]] = (os.path.join(d, f), None)
    return out


def map_entry(maps, ref):
    """The map entry a placement cites, as <record>#<id>, or None."""
    if not isinstance(ref, str) or '#' not in ref:
        return None
    rec, i = ref.split('#', 1)
    m = (maps.get(rec) or (None, None))[1]
    return next((e for e in (m or {}).get('entries') or [] if isinstance(e, dict) and e.get('id') == i), None)


def check_maps(maps, recs, rep, root=None):
    """Each law's map, checked once: its record is live and names its file; it has an owner row; its entries' ids are
    unique; a region says where and what the laws prove there, with its extent and basis, its declarations and a witness;
    a boundary says where, its form (exactly-where, necessary or sufficient), the two regions it separates (local ids or
    <record>#<id>) and its declarations, found in the Lean files of the records it cites."""
    for rec, (path, m) in maps.items():
        if not isinstance(m, dict):
            rep.err(path, 'a map is a JSON object')
            continue
        if m.get('record') != rec:
            rep.err(path, f'record is {m.get("record")!r}; a map is named by its record')
        if recs is not None and rec not in recs:
            rep.err(path, f'{rec} is not a live result record')
        if not m.get('owner'):
            rep.err(path, 'owner names the row that writes this map')
        if not m.get('checked_by'):
            rep.warn(path, 'a map owes its second reader (checked_by)')
        if m.get('partial') is not None and not _txt(m.get('partial')):
            rep.err(path, 'partial says what of the record is not yet mapped (en, zh)')
        ents = m.get('entries')
        if not isinstance(ents, list) or not ents or not all(isinstance(e, dict) for e in ents):
            rep.err(path, 'entries is a non-empty list of objects')
            continue
        ids = [e.get('id') for e in ents]
        for i in sorted({str(x) for x in ids if ids.count(x) > 1}):
            rep.err(path, f'entry id {i!r} is used twice')
        for e in ents:
            at = f'entry {e.get("id")!r}'
            k = e.get('kind')
            if k not in MAP_KINDS:
                rep.err(path, f'{at}: kind is one of {MAP_KINDS}')
                continue
            if not _txt(e.get('where')):
                rep.err(path, f'{at}: where says the situations (en, zh)')
            decls = e.get('declarations')
            if not isinstance(decls, list) or not decls or not all(isinstance(n, str) and n for n in decls):
                rep.err(path, f'{at}: declarations names the Lean declarations')
                decls = []
            srcs = list(_record_sources(rec, root) or [])
            if k == 'region':
                if not _txt(e.get('proves')):
                    rep.err(path, f'{at}: proves says what the laws prove happens there, with their own quantifier')
                if e.get('extent') not in EXTENTS:
                    rep.err(path, f'{at}: extent is one of {EXTENTS}')
                if e.get('basis') not in ENTRY_BASES:
                    rep.err(path, f'{at}: basis is class or example')
                wit = e.get('witness')
                if not isinstance(wit, dict) or wit.get('kind') not in ('lean', 'argued') or \
                        not (wit.get('name') if wit.get('kind') == 'lean' else str(wit.get('detail') or '').strip()):
                    rep.err(path, f'{at}: a region needs a witness, lean with name or argued with detail')
                elif wit['kind'] == 'lean':
                    decls = decls + [wit['name']]
            else:
                if e.get('form') not in FORMS:
                    rep.err(path, f'{at}: form is one of {FORMS}')
                sep = e.get('separates')
                ok = isinstance(sep, list) and len(sep) == 2
                for ref in sep if ok else []:
                    far = isinstance(ref, str) and '#' in ref
                    tgt = map_entry(maps, ref) if far else next((x for x in ents if x.get('id') == ref), None)
                    if not tgt or tgt.get('kind') != 'region':
                        ok = False
                    elif far:
                        srcs += list(_record_sources(ref.split('#', 1)[0], root) or [])
                if not ok:
                    rep.err(path, f'{at}: separates names two regions, by local id or <record>#<id>')
            if srcs:
                expanded_srcs = _expand_local_imports(srcs, root)
                for n in decls:
                    if not _decl_hits(n, expanded_srcs, root):
                        rep.warn(path, "a map names a declaration not found in its records' Lean files")


def map_relation(sits, maps=None, one_bearer=False):
    """The relation a map gives (version 7): a holds side (a holds placement of extent every) and a fails side,
    situational; a fails side and no holds side, contrary-reading (weaker holdings may be placed); holds placements and
    no fails, scope or agreement; neither, divergence (or no-counterpart). A part is never a holds side. For a saying
    about one actual bearer, only class laws decide: a holds or fails placement counts only where its basis is a class."""
    def basis(x):
        e = map_entry(maps or {}, x.get('at')) if 'at' in x else None
        return (e or x).get('basis')
    sits = [x for x in sits if not one_bearer or x.get('holds') not in ('holds', 'fails') or basis(x) == 'class']
    kinds = [x.get('holds') for x in sits]
    every = any(x.get('holds') == 'holds' and x.get('extent') in HOLDS_SIDE for x in sits)
    f = 'fails' in kinds
    if f:
        return 'situational' if every else 'contrary-reading'
    return 'scope or agreement' if 'holds' in kinds else 'divergence'


def check_situations(where, d, recs, rep, root=None, maps=None):
    """A link's map of where its saying holds and where it fails (Ren, 1 December 2026: "could be true in some situations,
    but the situationality need to be mapped"), from which version 7 reads the relation. Each entry: holds, fails or
    decides; where (en, zh); the law (a live record) and the Lean declarations that prove it there. A holds or fails
    entry gives its extent (every, every-weighted, share-to-one, positive-share, some), its basis (a class of situations meeting the
    law's premises, or an example the record states) and a witness, Lean (named) or argued (detailed), with an optional
    existence. A decides entry names the entries it separates, and may be marked outside the saying's conditions."""
    rel = d.get('relation')
    sits = d.get('situations')
    if sits is None:
        if rel in ('contrary-reading', 'situational'):
            rep.warn(where, 'situations owed: where the saying holds and where it fails, each with its law and witness')
        return
    if not isinstance(sits, list) or not sits or not all(isinstance(x, dict) for x in sits):
        rep.err(where, 'situations is a non-empty list of objects')
        return
    kinds = [x.get('holds') for x in sits]
    maps = maps or {}
    for i, x in enumerate(sits, 1):
        at = f'situation {i}'
        k = x.get('holds')
        if k not in SITUATION_KINDS:
            rep.err(where, f'{at}: holds is one of {SITUATION_KINDS}')
        if 'at' in x:                                    # a placement on a law's map
            e = map_entry(maps, x['at'])
            if not e:
                rep.err(where, f"{at}: at {x['at']!r} names no entry of a law's map (<record>#<id>)")
                continue
            if (k == 'decides') != (e.get('kind') == 'decides'):
                rep.err(where, f'{at}: a decides placement cites a boundary, and holds, fails or outside a region')
            if k in ('holds', 'fails'):
                if x.get('extent') not in EXTENTS:
                    rep.err(where, f'{at}: extent is one of {EXTENTS}')
                elif e.get('extent') in EXTENTS and EXTENTS.index(x['extent']) < EXTENTS.index(e['extent']):
                    rep.err(where, f"{at}: extent {x['extent']} exceeds what the map proves there ({e['extent']})")
            if x.get('clause') is not None and not _txt(x.get('clause')):
                rep.err(where, f'{at}: clause says what is specific to the saying (en, zh)')
            if k == 'part' and not _txt(x.get('clause')):
                rep.err(where, f'{at}: a part names in its clause the part proved and the remainder no law proves')
            continue
        w = x.get('where')
        if not ((isinstance(w, str) and w.strip()) or (isinstance(w, dict) and str(w.get('en') or '').strip())):
            rep.err(where, f'{at}: where says the situation (a string, or en and zh)')
        if k in ('holds', 'fails'):
            if x.get('extent') not in EXTENTS:
                rep.err(where, f'{at}: extent is one of {EXTENTS}')
            if x.get('basis') not in ENTRY_BASES:
                rep.err(where, f'{at}: basis is class (every situation meeting the law\'s premises) or example (one the record states)')
        if k == 'part' and not _txt(x.get('clause')):
            rep.err(where, f'{at}: a part names in its clause the part proved and the remainder no law proves')
        if k == 'decides' and x.get('form') is not None and x.get('form') not in FORMS:
            rep.err(where, f'{at}: form is one of {FORMS}')
        if k == 'decides':
            sep = x.get('separates')
            if sep is not None:
                if (not isinstance(sep, list) or len(sep) != 2 or not all(isinstance(j, int) and 1 <= j <= len(sits) for j in sep)
                        or sorted(kinds[j - 1] for j in sep) != ['fails', 'holds']):
                    rep.err(where, f'{at}: separates names one holds entry and one fails entry, by number')
            elif rel == 'situational':
                rep.err(where, f'{at}: in a situational map, a decides entry names the holds and fails entries it separates')
        law = x.get('law')
        if not isinstance(law, str) or (recs is not None and law not in recs):
            rep.err(where, f'{at}: law {law!r} is not a live result record')
            continue
        decls = x.get('declarations')
        if not isinstance(decls, list) or not decls or not all(isinstance(n, str) and n for n in decls):
            rep.err(where, f'{at}: declarations names the Lean declarations that prove it there')
            decls = []
        wit = x.get('witness')
        if k in ('holds', 'fails'):
            if not isinstance(wit, dict) or wit.get('kind') not in ('lean', 'argued'):
                rep.err(where, f'{at}: a {k} situation needs a witness, kind lean (with name) or argued (with detail)')
            elif wit['kind'] == 'lean' and not (isinstance(wit.get('name'), str) and wit['name']):
                rep.err(where, f'{at}: a Lean witness names its declaration')
            elif wit['kind'] == 'argued' and not str(wit.get('detail') or '').strip():
                rep.err(where, f'{at}: an argued witness says the situation and why each premise is met')
        sources = _record_sources(law, root)
        if sources:
            expanded_sources = _expand_local_imports(sources, root)
            names = list(decls) + ([wit['name']] if isinstance(wit, dict) and wit.get('kind') == 'lean' and isinstance(wit.get('name'), str) else [])
            for n in names:
                if not _decl_hits(n, expanded_sources, root):
                    rep.warn(where, 'a situation names a declaration not found in its law\'s Lean files')
    if d.get('bearer') is not None and d.get('bearer') != 'one':
        rep.err(where, 'bearer, where given, is "one": the saying is about one actual bearer')
    given = map_relation(sits, maps, d.get('bearer') == 'one')
    if rel in ('agreement', 'scope'):
        ok = given == 'scope or agreement'
    elif rel in ('divergence', 'no-counterpart'):
        ok = given == 'divergence'
    else:
        ok = given == rel
    if not ok:
        rep.err(where, f'the relation is read off the map (version 7): its entries give {given}, the link says {rel}')
    if rel in ('situational', 'contrary-reading') and 'decides' in kinds and not _txt(d.get('credits')):
        rep.err(where, 'credits says what the saying itself says brings its outcome, beside what the laws show decides')


def load_wisdoms(root=ROOT):
    """Curated wisdom nodes (Stage 3) under theories/becoming/results/wisdom/wisdoms/*.json, keyed by stem."""
    d = os.path.join(root, os.path.relpath(WISDOMS, ROOT)) if root else WISDOMS
    out = {}
    if os.path.isdir(d):
        for f in sorted(os.listdir(d)):
            if f.endswith('.json'):
                fp = os.path.join(d, f)
                try:
                    out[f[:-5]] = (fp, _json(fp))
                except (ValueError, OSError):
                    out[f[:-5]] = (fp, None)
    return out


def load_law_families(root=ROOT):
    """Valid law-family IDs from theories/becoming/results/data/law-families.json, or None if absent."""
    p = os.path.join(root or ROOT, 'theories', 'becoming', 'results', 'data', 'law-families.json')
    if not os.path.isfile(p):
        return None
    try:
        data = _json(p)
    except (ValueError, OSError):
        return None
    fams = data.get('families') if isinstance(data, dict) else None
    if not isinstance(fams, list):
        return None
    return {f['id'] for f in fams if isinstance(f, dict) and isinstance(f.get('id'), str)}


def wisdom_standing(w):
    """Computed standing for a curated wisdom node (DESIGN.md, Stage 3; never typed in JSON):
    'anchored' iff at least one case has role 'states' AND checked_by names an independent second reader;
    'in-part' iff at least one case, part, or formal record_ids entry exists; 'no-law' otherwise."""
    if not isinstance(w, dict):
        return 'no-law'
    cases = [c for c in (w.get('cases') or []) if isinstance(c, dict)]
    rec_ids = [r for r in (w.get('record_ids') or []) if isinstance(r, str) and r]
    parts = [p for p in (w.get('parts') or []) if isinstance(p, str) and p]
    has_states = any(c.get('role') == 'states' for c in cases)
    if has_states and bool(w.get('checked_by')):
        return 'anchored'
    if cases or parts or (w.get('register') == 'formal' and rec_ids):
        return 'in-part'
    return 'no-law'


def _norm_ws(text):
    return ' '.join(str(text or '').split()).casefold()


def load_systems(root=ROOT):
    """System framing definitions under theories/becoming/results/wisdom/systems/**/*.json."""
    d = os.path.join(root, os.path.relpath(SYSTEMS, ROOT)) if root else SYSTEMS
    out = {}
    if os.path.isdir(d):
        for dp, _, fn in os.walk(d):
            for f in sorted(fn):
                if f.endswith('.json'):
                    fp = os.path.join(dp, f)
                    rel = os.path.relpath(fp, d).replace(os.sep, '/')[:-5]
                    try:
                        out[rel] = (fp, _json(fp))
                    except (ValueError, OSError):
                        out[rel] = (fp, None)
    return out


IR_SECTIONS = ('atoms', 'firewalls', 'normative_commitments', 'breakage_atlas')


def _crosswalk_systems(store):
    sys_dir = Path(store) / 'systems'
    if not sys_dir.is_dir():
        return []
    out = []
    for p in sorted(sys_dir.rglob('*.json')):
        try:
            d = json.loads(p.read_bytes())
        except (ValueError, OSError):
            continue
        if isinstance(d, dict) and 'group' in d and 'pass' in d:
            out.append((p, d))
    out.sort(key=lambda item: (item[1].get('order', 0), item[1]['id']))
    return out


def crosswalk_input_paths(root=ROOT):
    """Curated crosswalk files in results/wisdom/ when migrated, else empty list."""
    store = Path(root) / 'theories' / 'becoming' / 'results' / 'wisdom'
    systems = _crosswalk_systems(store)
    if not systems:
        return []
    paths = []
    for p, node in systems:
        paths.append(p)
        pdir = store / node['pass']
        for fname in ('read.json', 'sayings.jsonl', 'links.jsonl'):
            fp = pdir / fname
            if fp.is_file():
                paths.append(fp)
    return sorted(paths)


def load_crosswalk(root=ROOT):
    """Reconstruct (correspondence_groups, correspondences) from results/wisdom/, or None if unmigrated."""
    store = Path(root) / 'theories' / 'becoming' / 'results' / 'wisdom'
    systems = _crosswalk_systems(store)
    if not systems:
        return None
    groups, entries = [], []
    for _, node in systems:
        pdir = store / node['pass']
        read = json.loads((pdir / 'read.json').read_bytes())
        groups.append({
            'id': node['group'],
            'domain': node['domain'],
            'title': node['name'],
            'kind': node['kind'],
            'summary': read['summary'],
            'not_mapped': read['absent'],
            **read['crosswalk'],
        })
        links_by_saying = {}
        for line in (pdir / 'links.jsonl').read_bytes().splitlines():
            if not line.strip():
                continue
            lk = json.loads(line)
            sid = lk['saying']
            if sid in links_by_saying:
                raise ValueError(f'Duplicate crosswalk link {sid} in {pdir}')
            links_by_saying[sid] = lk
        for line in (pdir / 'sayings.jsonl').read_bytes().splitlines():
            if not line.strip():
                continue
            s = json.loads(line)
            sid = s['id']
            ident = sid.removeprefix('s-')
            lk = dict(links_by_saying.pop(sid))
            del lk['saying']
            order_idx = lk.pop('order', len(entries))
            source = {'work': s['work'], 'locator': s['locator'], 'basis': s['source_basis'], **s.get('source_extra', {})}
            entries.append((order_idx, {
                'id': ident,
                'name': s['name'],
                'domain': node['domain'],
                'group': node['group'],
                'source': source,
                'sense': s['sense'],
                'quote': s['text'] if s['quote_present'] else None,
                **lk,
            }))
        if links_by_saying:
            raise ValueError(f'Unpaired crosswalk links in {pdir}: {sorted(links_by_saying)}')
    entries.sort(key=lambda item: item[0])
    return groups, [entry for _, entry in entries]


def ir_input_paths(root=ROOT):
    """Curated IR header + wisdoms/ir-*.json paths in results/wisdom/ when migrated, else empty list."""
    store = Path(root) / 'theories' / 'becoming' / 'results' / 'wisdom'
    header = store / 'ir.json'
    if not header.is_file():
        return []
    return sorted([header, *(store / 'wisdoms').glob('ir-*.json')])


def load_ir_from_store(root=ROOT):
    """Reconstruct Schema-v3 wisdom IR from results/wisdom/ir.json + wisdoms/ir-*.json, or None if absent."""
    store = Path(root) / 'theories' / 'becoming' / 'results' / 'wisdom'
    header_path = store / 'ir.json'
    if not header_path.is_file():
        return None
    ir = json.loads(header_path.read_bytes())
    buckets = {sec: [] for sec in IR_SECTIONS}
    for p in sorted((store / 'wisdoms').glob('ir-*.json')):
        node = json.loads(p.read_bytes())
        sec = node.get('ir_section')
        if sec not in buckets:
            continue
        order_idx = node.get('ir_order', 0)
        if sec == 'breakage_atlas':
            row = {
                'quadrant': node['quadrant'],
                'en_title': node['name']['en'],
                'zh_title': node['name']['zh'],
                'l2_en': node['l2_en'],
                'l2_zh': node['l2_zh'],
                'l3_en': node['l3_en'],
                'l3_zh': node['l3_zh'],
                'lean_anchors': node['lean_anchors'],
                'register': node['register'],
                'non_canonical': node.get('non_canonical', False),
                'record_ids': node['record_ids'],
            }
        else:
            if sec == 'normative_commitments' and node.get('lean_anchors'):
                raise ValueError(f'{p.name}: Firewall 2 violation (lean_anchors must be empty)')
            fields = dict(node)
            for drop in ('id', 'owner', 'cases', 'ir_section', 'ir_order'):
                fields.pop(drop, None)
            aliases = fields.pop('aliases')
            name = fields.pop('name')
            statement = fields.pop('statement')
            crest_raw = fields.pop('crest')
            crest = {'text': crest_raw['text'], 'canonical': crest_raw.get('canonical', False)}
            row = {
                'id': aliases[0],
                'en_name': name['en'],
                'zh_name': name['zh'],
                'plain_en': statement['en'],
                'plain_zh': statement['zh'],
                'crest': crest,
                **fields,
            }
        buckets[sec].append((order_idx, row))
    for sec in IR_SECTIONS:
        buckets[sec].sort(key=lambda item: item[0])
        ir[sec] = [row for _, row in buckets[sec]]
    return ir


def check_systems(systems, rep, *, rec_statuses=None, verified_decls=None):
    for sid, (path, s) in sorted((systems or {}).items()):
        if not isinstance(s, dict):
            rep.err(path, 'a system entry is a JSON object')
            continue
        if s.get('id') != sid:
            rep.err(path, f'system id {s.get("id")!r} must match relative path {sid!r}')
        if not (isinstance(s.get('owner'), str) and s['owner'].strip()):
            rep.err(path, 'system entry requires owner')
        validate_register_entry(s, path, rep, rec_statuses=rec_statuses, verified_decls=verified_decls, require_register=True)


def check_wisdoms(wisdoms, recs, rep, root=None, *, rec_statuses=None, verified_decls=None):
    """Validate curated wisdom nodes:
    1. Mutually exclusive register schema (formal / empirical / normative / translation).
    2. No dangling cases (every case.record is a live result record).
    3. Standing is computed, never typed; a 'states' case must give 'why' and awaits checked_by before anchored.
    4. Laws are not copied (a wisdom's statement must not copy a case record's statement verbatim)."""
    families_known = load_law_families(root)
    rec_dir = os.path.join(root or ROOT, 'theories', 'becoming', 'results', 'records')
    if rec_statuses is None and root:
        rec_statuses = record_statuses(root)
    if verified_decls is None and root:
        verified_decls = verified_lean_decls(root)
    for wid, (path, w) in (wisdoms or {}).items():
        if not isinstance(w, dict):
            rep.err(path, 'a wisdom node is a JSON object')
            continue
        validate_register_entry(w, path, rep, rec_statuses=rec_statuses, verified_decls=verified_decls, require_register=True)
        if 'standing' in w:
            rep.err(path, 'standing is computed, never typed')
        if w.get('id') != wid or not WISDOM_ID.match(wid):
            rep.err(path, f'id {w.get("id")!r} must match filename {wid!r} and ASCII slug format')
        for field in ('name', 'statement'):
            val = w.get(field)
            if not isinstance(val, dict) or not (isinstance(val.get('en'), str) and val['en'].strip()) or not (
                isinstance(val.get('zh'), str) and val['zh'].strip()
            ):
                rep.err(path, f'{field} requires nonempty en and zh (Tier 2)')
        if not (isinstance(w.get('owner'), str) and w['owner'].strip()):
            rep.err(path, 'owner names the row that keeps this wisdom')
        crest = w.get('crest')
        if crest is not None:
            if not isinstance(crest, dict) or not (isinstance(crest.get('text'), str) and crest['text'].strip()) or crest.get('coined') is not True:
                rep.err(path, 'crest must be {"text": "...", "coined": true} (Tier 3 is always coined)')
        fams = w.get('families')
        if fams is not None:
            if not isinstance(fams, list) or not all(isinstance(x, str) and x for x in fams):
                rep.err(path, 'families must be a list of law-family ids')
            elif families_known is not None:
                for fid in fams:
                    if fid not in families_known:
                        rep.err(path, f'family {fid!r} is not in law-families.json')
        parts = w.get('parts')
        if parts is not None:
            if not isinstance(parts, list) or not all(isinstance(x, str) and x for x in parts):
                rep.err(path, 'parts must be a list of narrower wisdom ids')
            else:
                for pid in parts:
                    if pid == wid:
                        rep.err(path, f'parts cannot include self {wid!r}')
                    elif pid not in wisdoms:
                        rep.err(path, f'part {pid!r} is not a curated wisdom in wisdoms/')
        aliases = w.get('aliases')
        if aliases is not None and (not isinstance(aliases, list) or not all(isinstance(x, str) and x for x in aliases)):
            rep.err(path, 'aliases must be a list of strings')
        cases = w.get('cases')
        if not isinstance(cases, list) or not all(isinstance(c, dict) for c in cases):
            rep.err(path, 'cases must be a list of {record, role, read} objects')
            continue
        for rid in w.get('record_ids') or []:
            if not isinstance(rid, str) or not rid:
                rep.err(path, 'record_ids entries must be non-empty strings')
            elif recs is not None and rid not in recs:
                rep.err(path, f'record_ids entry {rid!r} is not a live result record')
        seen_recs = set()
        stmt_en_norm = _norm_ws((w.get('statement') or {}).get('en', '')) if isinstance(w.get('statement'), dict) else ''
        has_states = False
        for c in cases:
            rec = c.get('record')
            role = c.get('role')
            read_id = c.get('read')
            if not isinstance(rec, str) or not rec:
                rep.err(path, 'case missing record id')
                continue
            if rec in seen_recs:
                rep.err(path, f'duplicate case record {rec!r}')
            seen_recs.add(rec)
            if recs is not None and rec not in recs:
                rep.err(path, f'case {rec!r} is not a live result record')
            if role not in WISDOM_CASE_ROLES:
                rep.err(path, f'case {rec!r}: role {role!r} must be one of {WISDOM_CASE_ROLES}')
            if role == 'states':
                has_states = True
                if not (isinstance(c.get('why'), str) and c['why'].strip()):
                    rep.err(path, f'case {rec!r}: states role requires non-empty why')
            if not (isinstance(read_id, str) and READ_ID.match(read_id)):
                rep.err(path, f'case {rec!r}: read {read_id!r} must be a pass id starting r-')
            rp = os.path.join(rec_dir, f'{rec}.json')
            if stmt_en_norm and os.path.isfile(rp):
                try:
                    rdata = _json(rp)
                    r_stmt = (rdata.get('statement') or rdata.get('claim') or {}).get('en', '')
                    if r_stmt and _norm_ws(r_stmt) == stmt_en_norm:
                        rep.err(path, f'statement copies record {rec!r} verbatim; laws are not copied')
                except (ValueError, OSError):
                    pass
        if has_states and not w.get('checked_by'):
            rep.warn(path, 'states case awaits second reader (checked_by) before standing becomes anchored')


CROSSWALK_CARRIED = frozenset({'carried', 'carried-in-part', 'changed', 'fresh-reading', 'history-only', 'not-carried'})


def is_crosswalk_link(d):
    return isinstance(d, dict) and 'carried' in d and 'targets' in d


def check_links(rows, reg, said, recs, rep, elsewhere=None, root=None, maps=None, wisdoms=None):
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
        if rel == 'paradigm-gloss':
            if s not in said:
                rep.err(where, 'Rosetta gloss must link a saying in this pass')
            if d.get('paradigm') not in PARADIGMS:
                rep.err(where, 'unknown Rosetta paradigm')
            if d.get('language') not in ('en', 'zh'):
                rep.err(where, 'Rosetta gloss language must be en or zh')
            if type(d.get('position')) is not int or d['position'] < 0:
                rep.err(where, 'Rosetta fragment position must be a nonnegative integer')
            if not isinstance(d.get('wisdom'), str) or d['wisdom'] not in (wisdoms or {}):
                rep.err(where, 'Rosetta gloss must target a curated wisdom')
            continue
        if is_crosswalk_link(d):
            if d.get('carried') not in CROSSWALK_CARRIED:
                rep.err(where, f'crosswalk carried {d.get("carried")!r} not in {sorted(CROSSWALK_CARRIED)}')
            if rel is not None and rel not in reg['relations']:
                rep.err(where, f'relation {rel!r} not in {reg["relations"]}')
            targets = d.get('targets')
            if not isinstance(targets, list):
                rep.err(where, 'crosswalk targets must be a list')
            elif recs is not None:
                for tgt in targets:
                    if isinstance(tgt, dict) and tgt.get('record') and tgt['record'] not in recs:
                        rep.err(where, f'crosswalk target record {tgt["record"]!r} is not a live result record')
            if 'order' in d and (type(d['order']) is not int or d['order'] < 0):
                rep.err(where, 'crosswalk link order must be a nonnegative integer')
            continue
        if rel not in reg['relations']:
            rep.err(where, f'relation {rel!r} not in {reg["relations"]}')
        w = d.get('wisdom')
        if w is None and rel != 'no-counterpart':
            rep.err(where, 'wisdom is empty only for no-counterpart')
        if rel == 'no-counterpart' and recs is not None and isinstance(w, str) and w in recs:
            rep.warn(where, 'no-counterpart names a law as its wisdom')    # a wisdom node it was read against may stay
        if rel == 'no-counterpart' and d.get('cases'):
            rep.warn(where, 'no-counterpart names a law under cases')
        for x in ([w] if isinstance(w, str) else (w or [])):
            if recs is not None and isinstance(x, str) and x not in recs and (not wisdoms or x not in wisdoms):
                rep.warn(where, 'wisdom is not a record id (a page or new node?)')
        cases = d.get('cases')       # a link to a wisdom node may name the laws that are its cases (DESIGN.md, wisdoms)
        if cases is not None:
            if not isinstance(cases, list) or not all(isinstance(c, str) for c in cases):
                rep.err(where, 'cases is a list of result-record ids')
            elif recs is not None:
                for c in cases:
                    if c not in recs:
                        rep.err(where, f'case {c!r} is not a live result record')
        if not d.get('read_by'):
            rep.warn(where, 'read_by owed')
        if not isinstance(d.get('checked'), bool):
            rep.warn(where, 'checked should be true or false')
        div_kind = d.get('divergence_kind')
        if div_kind is not None:
            allowed_div = set(reg.get('divergence_kinds') or ('normative', 'unproved-dynamics', 'mixed'))
            if rel != 'divergence':
                rep.err(where, f'divergence_kind is only allowed on divergence links, not {rel!r}')
            elif div_kind not in allowed_div:
                rep.err(where, f'divergence_kind {div_kind!r} not in {sorted(allowed_div)}')
        check_situations(where, d, recs, rep, root, maps)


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
        variants = d.get('variants', [])
        if not isinstance(variants, list) or any(not isinstance(v, str) or not v.strip() for v in variants):
            rep.err(where, 'variants must be a list of nonempty headword spellings')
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


def check_read(folder, said, rep, *, rec_statuses=None, verified_decls=None):
    """A reading pass's read.json, where the folder has one: its fields, register, and that every saying it asks to recheck is its own."""
    path = os.path.join(folder, 'read.json')
    if not os.path.isfile(path):
        rep.warn(folder, 'read.json owed (scope, method, absent list, summary, recheck)')
        return
    try:
        d = _json(path)
    except json.JSONDecodeError as e:
        rep.err(path, f'not JSON ({e.msg})')
        return
    validate_register_entry(d, path, rep, rec_statuses=rec_statuses, verified_decls=verified_decls, require_register=True)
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


def gather(folder, rep):
    """The sayings, links and terms of one pass folder (or a row's draft), each with where it was read."""
    return {k: [r for f in files_of(folder, k) for r in read_jsonl(f, rep)] for k in ('sayings', 'links', 'terms')}


def pass_id(folder):
    """A pass's id: its read.json's id where it has one, else its folder's name."""
    p = os.path.join(folder, 'read.json')
    if os.path.isfile(p):
        try:
            rid = _json(p).get('id')
            if isinstance(rid, str):
                return rid
        except (OSError, json.JSONDecodeError):
            pass
    return os.path.basename(os.path.normpath(folder))


def store_passes(passes=PASSES):
    if not os.path.isdir(passes):
        return []
    return [os.path.join(passes, x) for x in sorted(os.listdir(passes)) if os.path.isdir(os.path.join(passes, x))]


def check_folders(folders, others, reg, root, rep):
    """Check each folder against all the others. An id held twice is reported once, at the later folder."""
    recs = record_ids(root)
    rec_stats = record_statuses(root) if root else None
    v_decls = verified_lean_decls(root) if root else None
    maps = load_maps(root)
    wisdoms = load_wisdoms(root)
    systems = load_systems(root) if root else {}
    check_maps(maps, recs, rep, root)
    check_wisdoms(wisdoms, recs, rep, root, rec_statuses=rec_stats, verified_decls=v_decls)
    check_systems(systems, rep, rec_statuses=rec_stats, verified_decls=v_decls)
    folders = [os.path.abspath(f) for f in folders]
    rows_by = {f: gather(f, rep) for f in folders}
    extra = {os.path.abspath(o): gather(o, Report()) for o in others or [] if os.path.abspath(o) not in rows_by}
    ids = {}
    for f, rows in list(rows_by.items()) + list(extra.items()):
        for kind in ('sayings', 'terms'):
            for w, d in rows[kind]:
                if isinstance(d, dict) and isinstance(d.get('id'), str):
                    ids.setdefault((kind, d['id']), []).append((f, w))
    for f in folders:
        rows = rows_by[f]
        if root and Path(f) == Path(root, os.path.relpath(PASSES, ROOT), 'r-rosetta'):
            try:
                load_store_rosetta(Path(root))
            except (KeyError, OSError, ValueError, TypeError) as exc:
                rep.err(f, f'invalid Rosetta store: {exc}')
        said = check_sayings(rows['sayings'], reg, root, rep)
        elsewhere = {i: hs[0][1] for (k, i), hs in ids.items() if k == 'sayings' and any(h[0] != f for h in hs)}
        for sid, w0 in said.items():
            held = [h for h in ids[('sayings', sid)] if h[0] != f]
            if held and (held[0][0] in extra or folders.index(held[0][0]) < folders.index(f)):
                rep.err(w0, f'saying {sid} is also held at {held[0][1]}: cite it from one folder, do not copy it')
        check_links(rows['links'], reg, said, recs, rep, elsewhere, root, maps, wisdoms)
        termed = check_terms(rows['terms'], reg, recs, rep)
        check_read(f, said, rep, rec_statuses=rec_stats, verified_decls=v_decls)
        for tid, w0 in termed.items():
            held = [h for h in ids[('terms', tid)] if h[0] != f]
            if held and (held[0][0] in extra or folders.index(held[0][0]) < folders.index(f)):
                rep.err(w0, f'term {tid} is also held at {held[0][1]}: one system\'s word is defined once; cite it, do not copy it')
    store_dir = os.path.join(root, os.path.relpath(STORE, ROOT)) if root else STORE
    div_kinds = load_divergence_kinds(store_dir, reg, rep)
    if div_kinds:
        div_pairs = set()
        for rows in list(rows_by.values()) + list(extra.values()):
            for _, d in rows['links']:
                if isinstance(d, dict) and not is_crosswalk_link(d) and d.get('relation') == 'divergence':
                    w = d.get('wisdom')
                    for x in ([w] if isinstance(w, str) or w is None else w):
                        if isinstance(x, str):
                            div_pairs.add((d.get('saying'), x))
        for (sid, wid) in div_kinds:
            if (sid, wid) not in div_pairs:
                rep.err(os.path.join(store_dir, 'divergence_kinds'),
                        f'divergence_kinds entry ({sid}, {wid}) does not match any relation=="divergence" link')
    triage_rows = load_frontier_triage(store_dir, reg, rep)
    if triage_rows:
        open_dyn_pairs = set()
        no_cp_sayings = set()
        for rows in list(rows_by.values()) + list(extra.values()):
            for _, d in rows['links']:
                if not isinstance(d, dict) or is_crosswalk_link(d):
                    continue
                rel = d.get('relation')
                if rel == 'no-counterpart' and isinstance(d.get('saying'), str):
                    no_cp_sayings.add(d['saying'])
                elif rel == 'divergence':
                    w = d.get('wisdom')
                    for x in ([w] if isinstance(w, str) or w is None else w):
                        if isinstance(x, str):
                            dk = d.get('divergence_kind') or (div_kinds.get((d.get('saying'), x)) or {}).get('divergence_kind')
                            if dk in ('unproved-dynamics', 'mixed'):
                                open_dyn_pairs.add((d.get('saying'), x))
        for (sid, wid, ttype), row in triage_rows.items():
            if ttype == 'dynamics' and (sid, wid) not in open_dyn_pairs:
                rep.err(os.path.join(store_dir, 'frontier_triage'),
                        f'frontier_triage dynamics entry ({sid}, {wid}) does not match any unproved-dynamics/mixed divergence link')
            elif ttype == 'no-counterpart' and sid not in no_cp_sayings:
                rep.err(os.path.join(store_dir, 'frontier_triage'),
                        f'frontier_triage no-counterpart entry ({sid}) does not match any relation=="no-counterpart" link')
    return rows_by


# ---- the index: the wisdom tables of the map's one SQLite index ----

def _q(xs):
    return ', '.join("'" + x.replace("'", "''") + "'" for x in xs)


SCHEMA = """
CREATE TABLE wisdom_pass (id TEXT PRIMARY KEY, folder TEXT, reader TEXT, date TEXT, scope TEXT, method TEXT);
CREATE TABLE wisdom_lang (code TEXT PRIMARY KEY, name TEXT);
CREATE TABLE wisdom_saying (id TEXT PRIMARY KEY, pass TEXT, text TEXT NOT NULL, lang TEXT NOT NULL, script TEXT, scheme TEXT,
  form TEXT NOT NULL DEFAULT 'text' CHECK (form IN ({forms})), system TEXT NOT NULL, work TEXT, locator TEXT, period TEXT,
  basis TEXT NOT NULL CHECK (basis IN ({bases})), withheld TEXT CHECK (withheld IS NULL OR withheld IN ({withheld})),
  edition TEXT, url TEXT, path TEXT, sha256 TEXT, decoder TEXT, match TEXT, line_id TEXT, origin TEXT NOT NULL, text_key TEXT,
  CHECK (withheld IS NULL OR text = ''));
CREATE TABLE wisdom_rendering (saying TEXT NOT NULL, lang TEXT, text TEXT, translator TEXT, source TEXT);
CREATE TABLE wisdom_derivation (saying TEXT NOT NULL, from_saying TEXT, from_work TEXT, kind TEXT NOT NULL CHECK (kind IN ({kinds})));
CREATE TABLE wisdom_link (saying TEXT NOT NULL, wisdom TEXT, pass TEXT NOT NULL, is_record INTEGER NOT NULL,
  relation TEXT NOT NULL CHECK (relation IN ({relations}, 'paradigm-gloss')), part TEXT, note TEXT, read_by TEXT, checked INTEGER,
  second TEXT, second_relation TEXT, second_reason TEXT, origin TEXT NOT NULL, link_id INTEGER NOT NULL,
  divergence_kind TEXT CHECK (divergence_kind IS NULL OR divergence_kind IN ({divergence_kinds})),
  CHECK (wisdom IS NOT NULL OR relation = 'no-counterpart'));
CREATE TABLE wisdom_crosswalk_link (saying TEXT NOT NULL, carried TEXT NOT NULL, relation TEXT, agreement_of TEXT,
  pass TEXT NOT NULL, link_order INTEGER, origin TEXT NOT NULL, link_id INTEGER NOT NULL);
CREATE TABLE wisdom_crosswalk_target (link_id INTEGER NOT NULL, idx INTEGER NOT NULL, record TEXT, anchor TEXT, role TEXT, part TEXT);
CREATE TABLE wisdom_gloss (link_id INTEGER PRIMARY KEY, paradigm TEXT NOT NULL, language TEXT NOT NULL,
  position INTEGER NOT NULL, sense TEXT NOT NULL);
CREATE TABLE wisdom_situation (link_id INTEGER NOT NULL, n INTEGER NOT NULL,
  holds TEXT NOT NULL CHECK (holds IN ({situation_kinds})), where_en TEXT, where_zh TEXT, law TEXT,
  declarations TEXT, witness_kind TEXT, witness TEXT, extent TEXT, basis TEXT, outside INTEGER, existence TEXT,
  at TEXT, clause_en TEXT, clause_zh TEXT, form TEXT);
CREATE TABLE wisdom_map_entry (record TEXT NOT NULL, id TEXT NOT NULL, kind TEXT NOT NULL, where_en TEXT, where_zh TEXT,
  proves_en TEXT, proves_zh TEXT, extent TEXT, basis TEXT, form TEXT, separates TEXT, declarations TEXT, witness_kind TEXT,
  witness TEXT, existence TEXT, n INTEGER, PRIMARY KEY (record, id));
CREATE TABLE wisdom_credit (link_id INTEGER NOT NULL, en TEXT, zh TEXT);
CREATE TABLE wisdom_one_bearer (link_id INTEGER PRIMARY KEY);
CREATE TABLE wisdom_map (record TEXT PRIMARY KEY, owner TEXT, partial_en TEXT, partial_zh TEXT);
CREATE TABLE wisdom_link_case (saying TEXT NOT NULL, wisdom TEXT NOT NULL, pass TEXT NOT NULL, record TEXT NOT NULL, link_id INTEGER NOT NULL);
CREATE TABLE wisdom_term (id TEXT PRIMARY KEY, pass TEXT, word TEXT NOT NULL, lang TEXT NOT NULL, script TEXT, system TEXT NOT NULL,
  sense_en TEXT, sense_zh TEXT, origin TEXT NOT NULL);
CREATE TABLE wisdom_term_notion (term TEXT NOT NULL, notion TEXT NOT NULL, relation TEXT NOT NULL CHECK (relation IN ({nrel})));
CREATE TABLE wisdom_term_form (term TEXT NOT NULL, text TEXT NOT NULL, saying TEXT);
CREATE TABLE wisdom_term_match (word TEXT NOT NULL, other_word TEXT NOT NULL, term TEXT NOT NULL,
  PRIMARY KEY (word, other_word, term));
CREATE TABLE wisdom_node (id TEXT PRIMARY KEY, name_en TEXT NOT NULL, name_zh TEXT NOT NULL, statement_en TEXT NOT NULL,
  statement_zh TEXT NOT NULL, standing TEXT NOT NULL CHECK (standing IN ('anchored', 'in-part', 'no-law')),
  owner TEXT, checked_by TEXT, crest TEXT, families TEXT, parts TEXT, aliases TEXT, origin TEXT NOT NULL,
  register TEXT);
CREATE TABLE wisdom_node_case (wisdom TEXT NOT NULL, record TEXT NOT NULL, role TEXT NOT NULL CHECK (role IN ('states', 'case', 'part')),
  read TEXT, why TEXT, PRIMARY KEY (wisdom, record));
CREATE TABLE wisdom_frontier_triage (saying TEXT NOT NULL, wisdom TEXT NOT NULL DEFAULT '', triage_type TEXT NOT NULL CHECK (triage_type IN ('dynamics', 'no-counterpart')),
  kind TEXT NOT NULL, owner TEXT, reason TEXT, PRIMARY KEY (saying, wisdom, triage_type));
CREATE INDEX wisdom_saying_lang ON wisdom_saying(lang, system);
CREATE INDEX wisdom_text_key ON wisdom_saying(text_key) WHERE text_key IS NOT NULL;
CREATE INDEX wisdom_passage ON wisdom_saying(work, locator);
CREATE INDEX wisdom_link_wisdom ON wisdom_link(wisdom, relation);
CREATE INDEX wisdom_link_case_record ON wisdom_link_case(record);
CREATE VIRTUAL TABLE wisdom_text USING fts5(id UNINDEXED, text, renderings, folded, tokenize='trigram');
CREATE VIEW wisdom_matrix AS
  SELECT l.wisdom, s.lang, s.system, COUNT(DISTINCT s.id) AS sayings, COUNT(DISTINCT s.line_id) AS lines,
         SUM(l.relation = 'agreement') AS agreement, SUM(l.relation = 'scope') AS scope,
         SUM(l.relation = 'divergence') AS divergence, SUM(l.relation = 'contrary-reading') AS contrary,
         SUM(l.relation = 'situational') AS situational
  FROM wisdom_link l JOIN wisdom_saying s ON s.id = l.saying WHERE l.wisdom IS NOT NULL GROUP BY l.wisdom, s.lang, s.system;
CREATE VIEW wisdom_reach AS
  SELECT l.wisdom, COUNT(DISTINCT s.lang) AS languages, COUNT(DISTINCT s.system) AS systems,
         COUNT(DISTINCT s.line_id) AS lines, COUNT(DISTINCT s.id) AS sayings, COUNT(*) AS links
  FROM wisdom_link l JOIN wisdom_saying s ON s.id = l.saying WHERE l.wisdom IS NOT NULL GROUP BY l.wisdom;
CREATE VIEW wisdom_gaps AS
  SELECT 'no-counterpart' AS kind, s.id AS item, s.lang, s.system, s.work FROM wisdom_link l JOIN wisdom_saying s ON s.id = l.saying
   WHERE l.relation = 'no-counterpart'
  UNION ALL SELECT 'text-owed', id, lang, system, work FROM wisdom_saying WHERE text = '' AND withheld IS NULL AND form = 'text'
  UNION ALL SELECT 'withheld-' || withheld, id, lang, system, work FROM wisdom_saying WHERE withheld IS NOT NULL;
CREATE VIEW wisdom_word_senses AS
  SELECT m.word, COUNT(*) AS terms, GROUP_CONCAT(t.lang || ':' || t.system, ' | ') AS systems, t.lang, m.other_word
  FROM wisdom_term_match m JOIN wisdom_term t ON t.id = m.term GROUP BY t.lang, m.word, m.other_word HAVING COUNT(*) > 1;
CREATE VIEW probable_duplicates AS
  WITH candidates AS (
    SELECT a.id AS saying, b.id AS other_saying FROM wisdom_saying a JOIN wisdom_saying b
      ON a.text_key = b.text_key AND a.id < b.id
    UNION SELECT a.id, b.id FROM wisdom_saying a JOIN wisdom_saying b
      ON a.work = b.work AND a.locator = b.locator AND a.work != '' AND a.locator != '' AND a.id < b.id
  ) SELECT * FROM candidates c WHERE NOT EXISTS (
    SELECT 1 FROM wisdom_derivation d WHERE d.kind IN ('translation', 'variant', 'parallel', 'same-passage') AND
      ((d.saying = c.saying AND d.from_saying = c.other_saying) OR (d.saying = c.other_saying AND d.from_saying = c.saying)));
CREATE VIEW wisdom_law_link AS
  SELECT l.wisdom AS law, NULL AS via, l.link_id, l.saying, l.pass, l.relation, l.part, l.note, l.read_by, l.second,
         l.second_relation, l.second_reason FROM wisdom_link l WHERE l.is_record = 1
  UNION ALL
  SELECT c.record, l.wisdom, l.link_id, l.saying, l.pass, l.relation, l.part, l.note, l.read_by, l.second,
         l.second_relation, l.second_reason FROM wisdom_link l JOIN wisdom_link_case c ON c.link_id = l.link_id
   WHERE l.is_record = 0;
CREATE VIEW wisdom_law_reach AS
  SELECT ll.law, COUNT(DISTINCT s.lang) AS languages, COUNT(DISTINCT s.system) AS systems,
         COUNT(DISTINCT s.line_id) AS lines, COUNT(DISTINCT s.id) AS sayings, COUNT(*) AS links
  FROM wisdom_law_link ll JOIN wisdom_saying s ON s.id = ll.saying GROUP BY ll.law;
CREATE VIEW wisdom_contrary AS
  SELECT law, COALESCE(via, law) AS read_as, saying, pass, part, note, second, second_relation, link_id FROM wisdom_law_link
   WHERE relation = 'contrary-reading';
"""


def lines_of(sayings, derivations):
    """Independent lines: each derives_from component is named by its least saying ID, irrespective of pass order."""
    parent = {x: x for x in sayings}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for a, b in derivations:
        if a in parent and b in parent:
            left, right = find(a), find(b)
            parent[max(left, right)] = min(left, right)
    return {sid: find(sid) for sid in parent}


def second_reads(store=STORE):
    """The second reader's verdicts, keyed by (saying, wisdom), from checks/*.jsonl."""
    out = {}
    d = os.path.join(store, 'checks')
    if os.path.isdir(d):
        for f in sorted(os.listdir(d)):
            if f.endswith('.jsonl'):
                for _, v in read_jsonl(os.path.join(d, f), Report()):
                    if isinstance(v, dict) and v.get('saying'):
                        out[(v['saying'], v.get('wisdom'))] = v
    return out


def load_divergence_kinds(store=STORE, reg=None, rep=None):
    """Sidecar divergence_kind classifications from divergence_kinds/*.jsonl, keyed by (saying, wisdom)."""
    out = {}
    d = os.path.join(store, 'divergence_kinds')
    if not os.path.isdir(d):
        return out
    allowed = set((reg or {}).get('divergence_kinds') or ('normative', 'unproved-dynamics', 'mixed'))
    local_rep = rep if rep is not None else Report()
    for fname in sorted(os.listdir(d)):
        if not fname.endswith('.jsonl'):
            continue
        path = os.path.join(d, fname)
        for where, row in read_jsonl(path, local_rep):
            if not isinstance(row, dict):
                local_rep.err(where, 'divergence_kinds entry must be a JSON object')
                continue
            sid = row.get('saying')
            wid = row.get('wisdom')
            dk = row.get('divergence_kind')
            owner = row.get('owner')
            reason = row.get('reason')
            if not isinstance(sid, str) or not sid:
                local_rep.err(where, 'divergence_kinds entry missing saying')
                continue
            if not isinstance(wid, str) or not wid:
                local_rep.err(where, 'divergence_kinds entry missing wisdom')
                continue
            if dk not in allowed:
                local_rep.err(where, f'divergence_kind {dk!r} not in {sorted(allowed)}')
                continue
            if not isinstance(owner, str) or not owner.strip():
                local_rep.err(where, 'divergence_kinds entry missing owner')
                continue
            if not isinstance(reason, str) or not reason.strip():
                local_rep.err(where, 'divergence_kinds entry missing non-empty reason')
                continue
            key = (sid, wid)
            if key in out:
                local_rep.err(where, f'duplicate divergence_kinds entry for ({sid}, {wid})')
                continue
            out[key] = row
    return out


def load_frontier_triage(store=STORE, reg=None, rep=None):
    """Sidecar frontier triage classifications from frontier_triage/*.jsonl, keyed by (saying, wisdom, triage_type)."""
    out = {}
    d = os.path.join(store, 'frontier_triage')
    if not os.path.isdir(d):
        return out
    dyn_allowed = set((reg or {}).get('dynamics_subkinds') or ('open-mechanism', 'empirical-or-historical', 'metaphysical-ontology'))
    nc_allowed = set((reg or {}).get('no_counterpart_kinds') or (
        'normative-or-theological', 'already-covered-relink', 'empirical-historical', 'metaphysical-ontology', 'open-mechanism'
    ))
    local_rep = rep if rep is not None else Report()
    for fname in sorted(os.listdir(d)):
        if not fname.endswith('.jsonl'):
            continue
        path = os.path.join(d, fname)
        for where, row in read_jsonl(path, local_rep):
            if not isinstance(row, dict):
                local_rep.err(where, 'frontier_triage entry must be a JSON object')
                continue
            sid = row.get('saying')
            ttype = row.get('triage_type')
            wid = row.get('wisdom') or ''
            kind = row.get('kind')
            owner = row.get('owner')
            reason = row.get('reason')
            if not isinstance(sid, str) or not sid:
                local_rep.err(where, 'frontier_triage entry missing saying')
                continue
            if ttype not in ('dynamics', 'no-counterpart'):
                local_rep.err(where, f'frontier_triage triage_type {ttype!r} must be dynamics or no-counterpart')
                continue
            if ttype == 'dynamics' and (not isinstance(wid, str) or not wid):
                local_rep.err(where, 'frontier_triage dynamics entry missing wisdom')
                continue
            if ttype == 'no-counterpart' and wid:
                local_rep.err(where, 'frontier_triage no-counterpart entry must not specify wisdom')
                continue
            allowed = dyn_allowed if ttype == 'dynamics' else nc_allowed
            if kind not in allowed:
                local_rep.err(where, f'frontier_triage kind {kind!r} not in {sorted(allowed)}')
                continue
            if not isinstance(owner, str) or not owner.strip():
                local_rep.err(where, 'frontier_triage entry missing owner')
                continue
            if not isinstance(reason, str) or not reason.strip():
                local_rep.err(where, 'frontier_triage entry missing non-empty reason')
                continue
            key = (sid, wid, ttype)
            if key in out:
                local_rep.err(where, f'duplicate frontier_triage entry for {key}')
                continue
            out[key] = row
    return out


def index_tables(conn, rows_by, reg, recs, checks=None, maps=None, wisdoms=None, div_kinds=None, frontier_triage=None):
    """Fill the wisdom tables into an open SQLite connection (the map's index, or a file of its own)."""
    div_allowed = reg.get('divergence_kinds') or ('normative', 'unproved-dynamics', 'mixed')
    conn.executescript(SCHEMA.format(forms=_q(reg['forms']), bases=_q(reg['bases']), withheld=_q(reg['withheld']),
                                     kinds=_q(reg['derive_kinds']), relations=_q(reg['relations']),
                                     nrel=_q(reg['notion_relations']), situation_kinds=_q(SITUATION_KINDS),
                                     divergence_kinds=_q(div_allowed)))
    checks = second_reads() if checks is None else checks
    maps = maps or {}
    wisdoms = wisdoms or {}
    div_kinds = div_kinds or {}
    for wid, (wpath, w) in sorted(wisdoms.items()):
        if not isinstance(w, dict):
            continue
        nm, st = _en_zh(w.get('name')), _en_zh(w.get('statement'))
        crest_obj = w.get('crest') if isinstance(w.get('crest'), dict) else {}
        checked_by = w.get('checked_by')
        if isinstance(checked_by, dict):
            checked_by = json.dumps(checked_by, ensure_ascii=False)
        conn.execute('INSERT OR REPLACE INTO wisdom_node VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?)',
                     (wid, nm.get('en') or wid, nm.get('zh') or wid, st.get('en') or '', st.get('zh') or '',
                      wisdom_standing(w), w.get('owner'), checked_by, crest_obj.get('text'),
                      ', '.join(w.get('families') or []), ', '.join(w.get('parts') or []),
                      ', '.join(w.get('aliases') or []), os.path.relpath(wpath, ROOT) if wpath else '',
                      w.get('register')))
        raw_cases = [c for c in (w.get('cases') or []) if isinstance(c, dict) and isinstance(c.get('record'), str) and c.get('role') in WISDOM_CASE_ROLES]
        if raw_cases:
            for c in raw_cases:
                conn.execute('INSERT OR IGNORE INTO wisdom_node_case VALUES (?,?,?,?,?)',
                             (wid, c['record'], c['role'], c.get('read'), c.get('why')))
        elif w.get('register') == 'formal':
            for rid in w.get('record_ids') or []:
                if isinstance(rid, str) and rid:
                    conn.execute('INSERT OR IGNORE INTO wisdom_node_case VALUES (?,?,?,?,?)',
                                 (wid, rid, 'case', None, 'formal record_ids'))
    for rec, (_, m) in maps.items():
        pt = _en_zh((m or {}).get('partial'))
        conn.execute('INSERT OR IGNORE INTO wisdom_map VALUES (?,?,?,?)', (rec, (m or {}).get('owner'), pt.get('en'), pt.get('zh')))
        for n, e in enumerate((m or {}).get('entries') or [], 1):
            if not isinstance(e, dict) or e.get('kind') not in MAP_KINDS:
                continue
            wh, pr = _en_zh(e.get('where')), _en_zh(e.get('proves'))
            wit = e.get('witness') if isinstance(e.get('witness'), dict) else {}
            conn.execute('INSERT OR IGNORE INTO wisdom_map_entry VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)',
                         (rec, e.get('id'), e['kind'], wh.get('en'), wh.get('zh'), pr.get('en'), pr.get('zh'), e.get('extent'),
                          e.get('basis'), e.get('form'), ' | '.join(str(x) for x in e.get('separates') or []),
                          ', '.join(x for x in e.get('declarations') or [] if isinstance(x, str)), wit.get('kind'),
                          wit.get('name') or wit.get('detail'), wit.get('existence'), n))
    langs = set()
    link_id = 0
    said, derivs = [], []
    framing_lines = {}
    headwords = collections.defaultdict(list)
    for folder, rows in rows_by.items():
        pid = pass_id(folder)
        meta = {}
        rp = os.path.join(folder, 'read.json')
        if os.path.isfile(rp):
            try:
                meta = _json(rp)
            except json.JSONDecodeError:
                meta = {}
        conn.execute('INSERT OR REPLACE INTO wisdom_pass VALUES (?,?,?,?,?,?)', (pid, os.path.relpath(folder, ROOT), meta.get('reader'),
                     meta.get('date'), json.dumps(meta.get('scope'), ensure_ascii=False) if meta.get('scope') else None,
                     json.dumps(meta.get('method'), ensure_ascii=False) if meta.get('method') else None))
        senses = {}
        for where, d in rows['sayings']:
            if not isinstance(d, dict) or not isinstance(d.get('id'), str):
                continue
            src = d.get('source') if isinstance(d.get('source'), dict) else {}
            conn.execute('INSERT OR IGNORE INTO wisdom_saying (id,pass,text,lang,script,scheme,form,system,work,locator,period,basis,withheld,'
                         'edition,url,path,sha256,decoder,match,origin,text_key) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)',
                         (d['id'], pid, d.get('text') or '', d.get('lang'), d.get('script'), d.get('scheme'), d.get('form', 'text'),
                          d.get('system'), d.get('work'), d.get('locator'), d.get('period'), d.get('basis'), d.get('withheld'),
                          d.get('edition') or src.get('edition'), d.get('url') or src.get('url'), d.get('path') or src.get('path'),
                          d.get('sha256') or src.get('sha256'), src.get('decoder'), src.get('match'), os.path.relpath(where, ROOT),
                          passage_key(d.get('text') or '')))
            senses[d['id']] = d.get('sense') or {}
            said.append(d['id'])
            langs.add(d.get('lang'))
            texts = []
            for r in d.get('renderings') or []:
                if isinstance(r, dict):
                    conn.execute('INSERT INTO wisdom_rendering VALUES (?,?,?,?,?)', (d['id'], r.get('lang'), r.get('text'), r.get('translator'), r.get('source')))
                    texts.append(r.get('text') or '')
            for x in d.get('derives_from') or []:
                if isinstance(x, dict) and x.get('kind') in reg['derive_kinds']:
                    conn.execute('INSERT INTO wisdom_derivation VALUES (?,?,?,?)', (d['id'], x.get('saying'), x.get('work'), x['kind']))
                    if x.get('saying'):
                        derivs.append((d['id'], x['saying']))
            conn.execute('INSERT INTO wisdom_text VALUES (?,?,?,?)', (d['id'], d.get('text') or '', '\n'.join(texts),
                                                                     fold((d.get('text') or '') + '\n' + '\n'.join(texts))))
        for where, d in rows['links']:
            if not isinstance(d, dict):
                continue
            if is_crosswalk_link(d):
                link_id += 1
                conn.execute('INSERT INTO wisdom_crosswalk_link VALUES (?,?,?,?,?,?,?,?)',
                             (d.get('saying'), d.get('carried'), d.get('relation'), d.get('agreement_of'),
                              pid, d.get('order'), os.path.relpath(where, ROOT), link_id))
                for idx, tgt in enumerate(d.get('targets') or []):
                    if isinstance(tgt, dict):
                        conn.execute('INSERT INTO wisdom_crosswalk_target VALUES (?,?,?,?,?,?)',
                                     (link_id, idx, tgt.get('record'), tgt.get('anchor'), tgt.get('role'), tgt.get('part')))
                continue
            w = d.get('wisdom')
            for x in ([w] if isinstance(w, str) or w is None else w):
                v = checks.get((d.get('saying'), x)) or {}
                link_id += 1
                div_kind = None
                if d.get('relation') == 'divergence':
                    div_kind = d.get('divergence_kind') or (div_kinds.get((d.get('saying'), x)) or {}).get('divergence_kind')
                conn.execute('INSERT INTO wisdom_link VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)',
                             (d.get('saying'), x, pid, int(x in recs) if x else 0, d.get('relation'), d.get('part'), d.get('note'),
                              d.get('read_by'), int(bool(d.get('checked'))), v.get('verdict'), v.get('relation'), v.get('reason'),
                              os.path.relpath(where, ROOT), link_id, div_kind))
                if d.get('relation') == 'paradigm-gloss':
                    lang, sid = d['language'], d['saying']
                    conn.execute('INSERT INTO wisdom_gloss VALUES (?,?,?,?,?)',
                                 (link_id, d['paradigm'], lang, d['position'], senses[sid][lang]))
                    # Translations and fragments of one framing share one line in the coverage views.
                    first = framing_lines.setdefault((pid, x, d['paradigm']), sid)
                    derivs.append((first, sid))
                if d.get('bearer') == 'one':
                    conn.execute('INSERT OR IGNORE INTO wisdom_one_bearer VALUES (?)', (link_id,))
                if _txt(d.get('credits')):
                    cr = _en_zh(d.get('credits'))
                    conn.execute('INSERT INTO wisdom_credit VALUES (?,?,?)', (link_id, cr.get('en'), cr.get('zh')))
                for n, st in enumerate(d.get('situations') or [], 1):
                    if isinstance(st, dict) and st.get('holds') in SITUATION_KINDS:
                        e = map_entry(maps, st.get('at')) if 'at' in st else None
                        src = dict(st)
                        if e:
                            src.update(where=e.get('where'), declarations=e.get('declarations'), witness=e.get('witness'),
                                       law=st['at'].split('#', 1)[0], basis=e.get('basis'), form=e.get('form'))
                        wh = _en_zh(src.get('where'))
                        wit = src.get('witness') if isinstance(src.get('witness'), dict) else {}
                        cl = _en_zh(st.get('clause'))
                        conn.execute('INSERT INTO wisdom_situation VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)',
                                     (link_id, n, st['holds'], wh.get('en'), wh.get('zh'), src.get('law'),
                                      ', '.join(x for x in src.get('declarations') or [] if isinstance(x, str)),
                                      wit.get('kind'), wit.get('name') or wit.get('detail'), st.get('extent'), src.get('basis'),
                                      int(st['holds'] == 'outside'), wit.get('existence'), st.get('at'), cl.get('en'), cl.get('zh'),
                                      src.get('form')))
                if isinstance(x, str) and isinstance(d.get('cases'), list):
                    for c in d['cases']:
                        if isinstance(c, str):
                            conn.execute('INSERT INTO wisdom_link_case VALUES (?,?,?,?,?)', (d.get('saying'), x, pid, c, link_id))
        for where, d in rows['terms']:
            if not isinstance(d, dict) or not isinstance(d.get('id'), str):
                continue
            sn = d.get('sense') if isinstance(d.get('sense'), dict) else {}
            conn.execute('INSERT OR IGNORE INTO wisdom_term VALUES (?,?,?,?,?,?,?,?,?)', (d['id'], pid, d.get('word'), d.get('lang'), d.get('script'),
                         d.get('system'), sn.get('en'), sn.get('zh'), os.path.relpath(where, ROOT)))
            langs.add(d.get('lang'))
            for n in d.get('notions') or []:
                if isinstance(n, dict) and n.get('relation') in reg['notion_relations']:
                    conn.execute('INSERT INTO wisdom_term_notion VALUES (?,?,?)', (d['id'], n.get('notion'), n['relation']))
            conn.executemany('INSERT INTO wisdom_term_form VALUES (?,?,?)',
                             ((d['id'], form['text'], form.get('saying')) for form in d.get('forms') or []
                              if isinstance(form, dict) and form.get('text')))
            spellings = d.get('variants') or []
            variants = {headword_key(d['lang'], v) for v in spellings if isinstance(v, str)} if isinstance(spellings, list) else set()
            headwords[d['lang']].append((d['id'], headword_key(d['lang'], d['word']), variants))
    conn.executemany('INSERT INTO wisdom_term_match VALUES (?,?,?)', term_matches(headwords))
    for c in sorted(x for x in langs if x):
        conn.execute('INSERT OR IGNORE INTO wisdom_lang VALUES (?,?)', (c, (reg.get('iso639') or {}).get(c)))
    for sid, lid in lines_of(said, derivs).items():
        conn.execute('UPDATE wisdom_saying SET line_id = ? WHERE id = ?', (lid, sid))
    for (sid, wid, ttype), trow in (frontier_triage or {}).items():
        conn.execute('INSERT OR REPLACE INTO wisdom_frontier_triage VALUES (?,?,?,?,?,?)',
                     (sid, wid, ttype, trow.get('kind'), trow.get('owner'), trow.get('reason')))
    conn.commit()


def _en_zh(v):
    return v if isinstance(v, dict) else ({'en': v} if isinstance(v, str) else {})


def index_store(conn, root=ROOT):
    """Index every pass for JOINS or the full database; `wisdom.py check` separately verifies the source evidence."""
    reg = load_registry()
    store = os.path.join(root, os.path.relpath(STORE, ROOT))
    report = Report()
    rows_by = {folder: gather(folder, report) for folder in store_passes(os.path.join(store, 'passes'))}
    if report.errors:
        raise ValueError(report.errors[0])
    index_tables(conn, rows_by, reg, record_ids(root) or set(), checks=second_reads(store),
                 maps=load_maps(root), wisdoms=load_wisdoms(root), div_kinds=load_divergence_kinds(store, reg),
                 frontier_triage=load_frontier_triage(store, reg))


SEMITIC_MARKS = re.compile('[\u0591-\u05C7\u0610-\u061A\u064B-\u065F\u0670\u06D6-\u06ED\u0640]')
ALEF = str.maketrans({'\u0671': '\u0627', '\u0623': '\u0627', '\u0625': '\u0627', '\u0622': '\u0627'})


def fold(text):
    """For matching only, never stored as a saying: Arabic and Hebrew vowel, cantillation and Qur'anic marks and tatweel
    dropped, the Arabic alef forms (ٱ أ إ آ) taken as ا, and case folded. Latin diacritics (IAST, ISO 15919) are kept."""
    return SEMITIC_MARKS.sub('', canon(text)).translate(ALEF).casefold()


DEVA_CONSONANTS = dict(zip('कखगघङचछजझञटठडढणतथदधनपफबभमयरलवशषसहळ',
                          'k kh g gh ṅ c ch j jh ñ ṭ ṭh ḍ ḍh ṇ t th d dh n p ph b bh m y r l v ś ṣ s h ḻ'.split()))
DEVA_SIGNS = dict(zip('ािीुूृॄॢॣेैोौ', 'ā i ī u ū ṛ ṝ ḷ ḹ e ai o au'.split()))
DEVA_SIGNS['्'] = ''
DEVA_LETTERS = dict(zip('अआइईउऊऋॠऌॡएऐओऔंःँऽ', 'a ā i ī u ū ṛ ṝ ḷ ḹ e ai o au ṃ ḥ m̐ ’'.split()))


def headword_key(lang, word):
    """Dictionary spelling for comparison within a language; never rewrite the source word or its surface forms."""
    key = fold(word.strip())
    if lang in ARABIC and key.startswith('ال') and key not in LEXICALIZED:
        return key[2:]
    if lang not in ('san', 'pli'):
        return key
    result = []
    inherent = False
    for char in key:
        if inherent and char not in DEVA_SIGNS:
            result.append('a')
        result.append(DEVA_CONSONANTS.get(char, DEVA_SIGNS.get(char, DEVA_LETTERS.get(char, char))))
        inherent = char in DEVA_CONSONANTS
    if inherent:
        result.append('a')
    key = ''.join(result)
    for source, target in (('r̥̄', 'ṝ'), ('l̥̄', 'ḹ'), ('r̥', 'ṛ'), ('l̥', 'ḷ'), ('ē', 'e'), ('ō', 'o'), ('ṁ', 'ṃ')):
        key = key.replace(source, target)
    return key


@functools.lru_cache(maxsize=1)
def unihan_pairs():
    """Only immediate glyph and traditional/simplified edges, in either direction."""
    pairs = set()
    with open(os.path.join(STANDARDS, 'Unihan_Variants.txt'), encoding='utf-8') as source:
        for line in source:
            if not line.startswith('U+'):
                continue
            point, field, targets = line.split('\t')
            if field in ('kZVariant', 'kSimplifiedVariant', 'kTraditionalVariant'):
                left = chr(int(point[2:], 16))
                for target in targets.split():
                    right = chr(int(target.partition('<')[0][2:], 16))
                    pairs.update(((left, right), (right, left)))
    return pairs


def term_matches(headwords):
    """Membership by one spelling or one direct spelling pair, never by connected component."""
    pairs = unihan_pairs()
    for terms in headwords.values():
        groups = collections.defaultdict(set)
        for tid, word, _ in terms:
            groups[word, word].add(tid)
        for (left, word, variants), (right, other, aliases) in combinations(terms, 2):
            if word == other:
                continue
            if (other in variants or word in aliases or
                    (len(word) == len(other) and all(a == b or (a, b) in pairs for a, b in zip(word, other)))):
                groups[tuple(sorted((word, other)))].update((left, right))
        for (word, other), members in groups.items():
            for tid in sorted(members):
                yield word, other, tid


def search(conn, query, limit=50):
    """Sayings whose text or renderings contain the query, in any script. The trigram index needs three characters,
    and two-character words are common in Chinese and Japanese, so a shorter query is matched by substring instead."""
    q = fold(query)
    if len(q) >= 3:
        rows = conn.execute('SELECT id FROM wisdom_text WHERE folded MATCH ? LIMIT ?', ('"' + q.replace('"', '""') + '"', limit))
    else:
        rows = conn.execute('SELECT id FROM wisdom_text WHERE instr(folded, ?) LIMIT ?', (q, limit))
    return [r[0] for r in rows.fetchall()]


# ---- the pages: one per wisdom with a law, written by the train ----

RTL = {'heb', 'hbo', 'arb', 'ara', 'fas', 'urd', 'syc', 'arc', 'jrb', 'tmr', 'pal', 'ota'}
MEET = ('agreement', 'scope')
SITU = ('situational',)
PART = ('divergence', 'contrary-reading')
GENERATED = ('<!-- Generated by tools/research/wisdom.py from the wisdom store and the result records; '
             'edit the passes or the records, not this page. -->')


def _span(text, lang, script):
    tag = lang + ('-' + script if script else '')
    d = ' dir="rtl"' if lang in RTL else ''
    return f'<span lang="{_html.escape(tag)}"{d}>{_html.escape(text)}</span>'


def _second(v, relation=None):
    if not v or not v.get('second'):
        return 'not read by a second reader'
    if v['second'] != 'agree' and v.get('second_relation') and v['second_relation'] == relation:
        return f"relation adopted from the second reader by the link's owner ({v.get('second_reason') or 'reason in the pass'})"
    if v['second'] == 'agree':
        return '**checked** by a second reader'
    if v['second'] == 'cannot-judge':
        return f"second reader could not judge ({v.get('second_reason') or 'no reason given'})"
    return f"second reader reads it as **{v.get('second_relation') or v['second']}** ({v['second']}): {v.get('second_reason') or ''}".rstrip(': ')


SITUATION_HEADS = {'holds': 'Holds', 'fails': 'Fails', 'decides': 'What decides', 'outside': 'Outside what the saying says',
                   'part': 'Proves only part of it'}
FORM_WORDS = {'exactly-where': 'exactly where', 'necessary': 'only where', 'sufficient': 'wherever'}
EXTENT_WORDS = {'every': 'on every course', 'every-weighted': 'on every course that carries weight',
                'positive-share': 'on a share of positive weight',
                'share-to-one': 'on a share tending to one', 'some': 'on some course'}


def _situations(conn, link_id, indent='  '):
    """A link's map of where its saying holds and fails, as the page shows it first."""
    out = []
    if conn.execute('SELECT 1 FROM wisdom_one_bearer WHERE link_id = ?', (link_id,)).fetchone():
        out.append(f'{indent}- *About one actual bearer: only class laws decide; which side it is on is a recognition.*')
    cr = conn.execute('SELECT en, zh FROM wisdom_credit WHERE link_id = ?', (link_id,)).fetchone()
    if cr:
        out.append(f'{indent}- **The saying credits** {(cr[0] or "").strip().rstrip(".")}' + (f' ({cr[1].strip()})' if cr[1] else '') + '.')
    for holds, wen, wzh, law, decls, wk, wit, extent, basis, outside, existence, at, cen, czh, form in conn.execute(
            'SELECT holds, where_en, where_zh, law, declarations, witness_kind, witness, extent, basis, outside, existence, at, '
            'clause_en, clause_zh, form FROM wisdom_situation WHERE link_id = ? ORDER BY CASE holds WHEN \'holds\' THEN 0 '
            'WHEN \'part\' THEN 1 WHEN \'fails\' THEN 2 WHEN \'decides\' THEN 3 ELSE 4 END, n', (link_id,)).fetchall():
        line = f'{indent}- **{SITUATION_HEADS[holds]}**' + (f' ({EXTENT_WORDS.get(extent, extent)})' if extent else '')
        line += f' {FORM_WORDS[form]}' if holds == 'decides' and form in FORM_WORDS else ' where'
        line += f' {(wen or "").strip().rstrip(".")}'
        if wzh:
            line += f' ({wzh.strip()})'
        if cen:
            line += f': {cen.strip().rstrip(".")}' + (f' ({czh.strip()})' if czh else '')
        line += f'. By [{law}](../../records/{law}.md)' + (f' (`{decls}`)' if decls else '') + (f', map entry `{at}`' if at else '')
        if wk == 'lean':
            line += f'; witness `{wit}` in Lean'
        elif wk == 'argued':
            line += f'; witness argued, not in Lean: {wit.strip()}'
        if basis == 'example':
            line += ' (an example the record states)'
        if existence:
            line += f'; that such a case exists: {existence.strip()}'
        out.append(line + '.')
    return out


def _law_map(conn, law):
    """The law's map, where one is written: each region with what the laws prove there and the sayings placed on it,
    then what decides between regions; a region no saying is placed on says so."""
    ents = conn.execute('SELECT id, kind, where_en, where_zh, proves_en, extent, basis, form, separates, declarations, witness_kind, '
                        'witness FROM wisdom_map_entry WHERE record = ? ORDER BY kind DESC, n', (law,)).fetchall()
    if not ents:
        return []
    out = ["## The law's map", '', 'The situations its laws tell apart, written once and read against the Lean; each saying '
           'below is placed on it. Whether a saying holds in a region depends on the saying; what the laws prove there does not.', '']
    pt = conn.execute('SELECT partial_en, partial_zh FROM wisdom_map WHERE record = ?', (law,)).fetchone()
    if pt and pt[0]:
        out += [f'*This map is partial:* {pt[0].strip()}' + (f' ({pt[1].strip()})' if pt[1] else ''), '']
    for i, kind, wen, wzh, pen, extent, basis, form, sep, decls, wk, wit in ents:
        if kind == 'region':
            line = f'- **`{i}`** where {(wen or "").strip().rstrip(".")}' + (f' ({wzh.strip()})' if wzh else '')
            line += f'. The laws prove: {(pen or "").strip().rstrip(".")} ({EXTENT_WORDS.get(extent, extent)}'
            line += ', an example the record states' if basis == 'example' else ''
            line += f'; `{decls}`; witness ' + (f'`{wit}` in Lean' if wk == 'lean' else f'argued: {wit}') + ').'
            out.append(line)
            placed = conn.execute('SELECT DISTINCT w.holds, l.saying FROM wisdom_situation w JOIN wisdom_link l ON l.link_id = w.link_id '
                                  'WHERE w.at = ? ORDER BY w.holds, l.saying', (f'{law}#{i}',)).fetchall()
            out += [f'  - {h} for `{sid}`' for h, sid in placed] or ['  - no saying is placed here yet']
        else:
            out.append(f'- **`{i}`, what decides**: {FORM_WORDS.get(form, form)} {(wen or "").strip().rstrip(".")}'
                       + (f' ({wzh.strip()})' if wzh else '') + f', between `{sep}` (`{decls}`).')
    return out + ['']


def page(conn, wisdom, record):
    """One wisdom's page: the law first, then its sayings by language and, within a language, by system."""
    t = record.get('title') or {}
    st = record.get('statement') or {}
    reach = conn.execute('SELECT languages, systems, lines, sayings, links FROM wisdom_law_reach WHERE law = ?', (wisdom,)).fetchone()
    rel = dict(conn.execute('SELECT relation, COUNT(*) FROM wisdom_law_link WHERE law = ? GROUP BY relation', (wisdom,)).fetchall())
    second = dict(conn.execute("SELECT COALESCE(second, 'unread'), COUNT(*) FROM wisdom_law_link WHERE law = ? GROUP BY 1", (wisdom,)).fetchall())
    out = [GENERATED, '', f"# {t.get('en', wisdom)}", '']
    if t.get('zh'):
        out += [t['zh'], '']
    out += [f"**The law** ([record](../../records/{wisdom}.md), {record.get('status', '')}). {st.get('en', '')}", '']
    if st.get('zh'):
        out += [st['zh'], '']
    langs, systems, lines, sayings, links = reach or (0, 0, 0, 0, 0)
    out += ['| Sayings | Independent lines | Languages | Systems | Agreement | Scope | Situational | Divergence | Contrary reading | Checked by a second reader |',
            '|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|',
            f"| {sayings} | {lines} | {langs} | {systems} | {rel.get('agreement', 0)} | {rel.get('scope', 0)} | {rel.get('situational', 0)} | "
            f"{rel.get('divergence', 0)} | {rel.get('contrary-reading', 0)} | {second.get('agree', 0)} of {links} |", '',
            'An independent line counts sayings that come from one another (translation, commentary, quotation, paraphrase, school, '
            'variant, parallel) once. Agreement and scope come first; where the sayings diverge from the law or read it contrary comes '
            'after, so that disagreement is as visible as agreement.', '']
    out += _law_map(conn, wisdom)
    names = dict(conn.execute('SELECT code, name FROM wisdom_lang').fetchall())
    for title, group in (('Where the sayings meet it', MEET), ('Where they hold in some situations and fail in others', SITU),
                         ('Where they diverge from it or read it contrary', PART)):
        q = ('SELECT s.id, s.text, s.lang, s.script, s.system, s.work, s.locator, s.period, s.basis, s.withheld, s.edition, s.decoder, '
             's.match, l.relation, l.part, l.note, l.read_by, l.second, l.second_relation, l.second_reason, s.line_id, l.via, l.link_id '
             f'FROM wisdom_law_link l JOIN wisdom_saying s ON s.id = l.saying WHERE l.law = ? AND l.relation IN ({_q(group)}) '
             'ORDER BY s.lang, s.system, s.work, s.id')
        rows = conn.execute(q, (wisdom,)).fetchall()
        if not rows:
            continue
        out += [f'## {title}', '']
        by_lang = {}
        for r in rows:
            by_lang.setdefault(r[2], []).append(r)
        for lang in sorted(by_lang, key=lambda k: (-len(by_lang[k]), names.get(k) or k)):
            out += [f"### {names.get(lang) or lang} (`{lang}`)", '']
            by_sys = {}
            for r in by_lang[lang]:
                by_sys.setdefault(r[4], []).append(r)
            for sysp in sorted(by_sys):
                out += [f'#### {sysp}', '']
                for (sid, text, lg, script, _, work, loc, period, basis, withheld, edition, dec, match, relation, part, note,
                     read_by, sec, sec_rel, sec_reason, line, via, lid) in by_sys[sysp]:
                    where = ', '.join(x for x in (work, loc, period) if x)
                    if text:
                        held = 'stored, verbatim' + (f' through `{dec}` at `{match or "exact"}`' if dec else '') if basis == 'stored' else basis
                        out.append(f'- {_span(text, lg, script)}  ')
                    elif withheld:
                        held = f'withheld ({withheld})' + (f', {edition}' if edition else '')
                        out.append(f'- *the original is withheld ({withheld})*  ')
                    else:
                        held = 'text owed'
                        out.append('- *the original text is owed*  ')
                    out.append(f'  {where}; {held}; saying `{sid}`, independent line {line}')
                    for rl, rt, tr in conn.execute('SELECT lang, text, translator FROM wisdom_rendering WHERE saying = ?', (sid,)).fetchall():
                        if rt:
                            out.append(f'  - rendering ({rl}{", " + tr if tr else ""}): {_span(rt, rl or "und", None)}')
                    out += _situations(conn, lid)
                    said_of = ' — '.join(x.strip().rstrip('.') + '.' for x in (part, note) if x and x.strip())
                    out.append(f"  - **{relation}**" + (f' (read under the wisdom `{via}`, of which this law is a case)' if via else '')
                               + (f': {said_of}' if said_of else '') + (f' (read by {read_by})' if read_by else ''))
                    out.append(f"  - {_second({'second': sec, 'second_relation': sec_rel, 'second_reason': sec_reason}, relation)}")
                out.append('')
    return '\n'.join(out).rstrip() + '\n'


def contrary_page(conn, root=ROOT):
    """Every contrary-reading in the store, by the law that reads the saying against it: the record Ren asked for of
    sayings held as wisdom that a law shows to fail, kept with where they fail and where they may still hold."""
    out = [GENERATED, '', '# Where a law reads a saying against it', '',
           'Ren, 30 November 2026: "for the wisdoms that are not real wisdoms, maybe we should also keep a record of them" '
           '([his words](../../../../../sources/15-codex-theory-conversations/2026-11-30-a-record-of-wisdoms-that-are-not-real.md)).', '',
           'Ren, 1 December 2026: "could be true in some situations, but the situationality need to be mapped - not a thing '
           'that applies to all" ([his words](../../../../../sources/15-codex-theory-conversations/2026-12-01-map-where-a-saying-holds.md)). '
           'A contrary reading says only that a saying does not hold in every situation its law covers; where a link maps '
           'where the saying holds and where it fails, that map comes first.', '',
           'Sayings held as wisdom that a law shows not to hold, or not to follow, everywhere within the law\'s premises: every '
           '`contrary-reading` link in the store, by law. Each gives the part of the saying the law reads against (where '
           'it fails, and under which premises), and the reader\'s note, which says where the saying may still hold. A law holds of whatever meets its premises, and whether an actual '
           'situation meets them is a recognition, so a saying listed here may hold where they do not. Both readings are '
           'kept. Where a saying asserts only a value, a law does not decide it (Firewall 2), and its link is a divergence, '
           'not listed here.', '']
    laws = conn.execute('SELECT law, COUNT(*) FROM wisdom_contrary GROUP BY law ORDER BY COUNT(*) DESC, law').fetchall()
    if not laws:
        return '\n'.join(out + ['No contrary reading is in the store yet.']) + '\n'
    for law, n in laws:
        p = os.path.join(root, 'theories', 'becoming', 'results', 'records', law + '.json')
        rec = _json(p) if os.path.isfile(p) else {}
        title = (rec.get('title') or {}).get('en', law)
        out += [f'## {title}', '', f"[The law and its premises](../../records/{law}.md); {n} saying{'s' if n > 1 else ''}.", '']
        q = ('SELECT c.saying, c.read_as, c.part, c.note, c.second, c.second_relation, s.text, s.lang, s.script, s.system, '
             's.work, s.locator, c.link_id FROM wisdom_contrary c JOIN wisdom_saying s ON s.id = c.saying WHERE c.law = ? '
             'ORDER BY s.lang, s.system, s.id')
        for sid, read_as, part, note, sec, sec_rel, text, lang, script, system, work, loc, lid in conn.execute(q, (law,)).fetchall():
            where = ', '.join(x for x in (work, loc) if x)
            out.append(f'- {_span(text, lang, script) if text else "*the original is not stored here*"}  ')
            out.append(f'  {system}; {where}; saying `{sid}`' + (f', read under wisdom `{read_as}`' if read_as != law else ''))
            out += _situations(conn, lid)
            if part:
                out.append(f'  - **The part the law reads against:** {part.strip()}')
            if note:
                out.append(f'  - **Note:** {note.strip()}')
            out.append(f"  - {_second({'second': sec, 'second_relation': sec_rel}, 'contrary-reading')}")
        out.append('')
    return '\n'.join(out).rstrip() + '\n'


def _dedup_open_frontier(conn):
    """Saying-level deduplication for the append-only wisdom frontier (collapse multi-pass links & relinks)."""
    open_dyn_sayings = {r[0] for r in conn.execute(
        "SELECT DISTINCT saying FROM wisdom_link "
        "WHERE relation = 'divergence' AND divergence_kind IN ('unproved-dynamics', 'mixed')"
    ).fetchall()}
    dyn_open_rows, dyn_open_unique = conn.execute(
        "SELECT COUNT(*), COUNT(DISTINCT l.saying) FROM wisdom_link l "
        "JOIN wisdom_frontier_triage t ON t.saying = l.saying AND t.wisdom = COALESCE(l.wisdom, '') "
        "AND t.triage_type = 'dynamics' "
        "WHERE l.relation = 'divergence' AND l.divergence_kind IN ('unproved-dynamics', 'mixed') "
        "AND t.kind = 'open-mechanism'"
    ).fetchone()
    dyn_open_sayings = {r[0] for r in conn.execute(
        "SELECT DISTINCT l.saying FROM wisdom_link l "
        "JOIN wisdom_frontier_triage t ON t.saying = l.saying AND t.wisdom = COALESCE(l.wisdom, '') "
        "AND t.triage_type = 'dynamics' "
        "WHERE l.relation = 'divergence' AND l.divergence_kind IN ('unproved-dynamics', 'mixed') "
        "AND t.kind = 'open-mechanism'"
    ).fetchall()}
    relinked_record_sayings = {r[0] for r in conn.execute(
        "SELECT DISTINCT l.saying FROM wisdom_link l "
        "LEFT JOIN wisdom_frontier_triage t ON t.saying = l.saying AND t.wisdom = COALESCE(l.wisdom, '') "
        "AND t.triage_type = 'dynamics' "
        "WHERE l.is_record = 1 AND ("
        "  l.relation IN ('agreement', 'scope', 'situational')"
        "  OR (l.relation = 'divergence' AND l.divergence_kind = 'normative')"
        "  OR (l.relation = 'divergence' AND l.divergence_kind IN ('unproved-dynamics', 'mixed')"
        "      AND t.kind IN ('empirical-or-historical', 'metaphysical-ontology'))"
        ")"
    ).fetchall()}
    superseded_dyn = dyn_open_sayings & relinked_record_sayings
    active_dyn = dyn_open_sayings - superseded_dyn

    nc_rows = conn.execute(
        "SELECT DISTINCT l.saying, COALESCE(t.kind, 'untriaged') FROM wisdom_link l "
        "LEFT JOIN wisdom_frontier_triage t ON t.saying = l.saying AND t.wisdom = '' "
        "AND t.triage_type = 'no-counterpart' "
        "WHERE l.relation = 'no-counterpart'"
    ).fetchall()
    nc_sayings = {sid for sid, _ in nc_rows}
    any_linked_sayings = {r[0] for r in conn.execute(
        "SELECT DISTINCT saying FROM wisdom_link "
        "WHERE relation IN ('agreement', 'scope', 'divergence', 'situational', 'contrary-reading')"
    ).fetchall()}
    nc_superseded = nc_sayings & any_linked_sayings
    nc_active_by_kind = {}
    nc_active_open_sayings = set()
    for sid, kind in nc_rows:
        if sid in nc_superseded:
            continue
        nc_active_by_kind[kind] = nc_active_by_kind.get(kind, 0) + 1
        if kind == 'open-mechanism':
            nc_active_open_sayings.add(sid)
    return {
        'open_dynamics_unique_sayings': len(open_dyn_sayings),
        'open_mechanism_link_rows': dyn_open_rows,
        'open_mechanism_unique_sayings': dyn_open_unique,
        'open_mechanism_superseded_by_relink': len(superseded_dyn),
        'open_mechanism_active_sayings': len(active_dyn),
        'no_counterpart_unique_sayings': len(nc_sayings),
        'no_counterpart_superseded_by_link': len(nc_superseded),
        'no_counterpart_active_by_kind': {k: nc_active_by_kind[k] for k in sorted(nc_active_by_kind)},
        'combined_active_open_mechanism_sayings': len(active_dyn | nc_active_open_sayings),
    }


def frontier_page(conn):
    """Where the laws stop short of the wisdom: for the whole store, for each wisdom node and for each law, how much of
    what the sayings say the laws prove (agreement, scope) against how much they leave beside them (divergence) or do
    not reach (no-counterpart); and the sayings no law speaks to, by system. Ren, 1 December 2026."""
    out = [GENERATED, '', '# Where the laws stop short of the wisdom', '',
           'Ren, 1 December 2026: "Keep pushing the frontier of wisdom. I think right now we can\'t see the direction, we can\'t '
           'see the wisdom, so follow that" ([his words](../../../../../sources/15-codex-theory-conversations/2026-12-01-follow-where-we-cannot-see-the-wisdom.md)).', '',
           'Each saying is read against the laws it bears on. **Proved** counts the links a law proves (agreement or scope); '
           '**beside** counts divergence, where a law speaks to the saying\'s matter and proves neither it nor its negation; '
           '**unreached** counts no-counterpart, where no law speaks to it. A divergence is of two distinct kinds '
           '(separated below where classified, while unclassified links remain honestly `unclassified` / `unmapped_yet` per Rule 2): '
           'a normative claim the saying asserts, which no statement of the dynamics entails (Firewall 2 `独 ⊭`) and which belongs to '
           'the open offer of 生生 (`向〔生〕`), not to the laws; and a claim about the dynamics no law proves yet (`unproved-dynamics`, '
           'the open dynamical frontier `理 ⊢`). The notes of each link say which.', '']
    tot = dict(conn.execute('SELECT relation, COUNT(*) FROM wisdom_link GROUP BY relation').fetchall())
    formal = ('agreement', 'scope', 'situational', 'divergence', 'contrary-reading', 'no-counterpart')
    n = sum(tot.get(rel, 0) for rel in formal) or 1
    out += ['## The whole store', '', '| Relation | Links | Share |', '|---|---:|---:|']
    for r in formal:
        if r in tot:
            out.append(f'| {r} | {tot[r]} | {100 * tot[r] / n:.0f}% |')
    div_total = tot.get('divergence', 0)
    if div_total > 0:
        div_rows = conn.execute(
            "SELECT COALESCE(divergence_kind, 'unclassified'), COUNT(*) FROM wisdom_link "
            "WHERE relation = 'divergence' GROUP BY 1"
        ).fetchall()
        div_counts = dict(div_rows)
        out += ['', '### Divergence split: Firewall 2 (`独 ⊭`) vs. Open Dynamical Frontier (`理 ⊢`)', '',
                '| Divergence kind | Meaning | Links | Share of divergence |', '|---|---|---:|---:|']
        kind_desc = (
            ('normative', 'Firewall 2 (`独 ⊭`): value, duty, ground, or ought outside bare dynamics'),
            ('unproved-dynamics', 'Open Dynamical Frontier (`理 ⊢`): causal/structural claim not yet proved'),
            ('mixed', 'Both a normative orientation claim and an unproved dynamical claim'),
            ('unclassified', 'Not yet split (`unmapped_yet` per Rule 2; see link notes)'),
        )
        for k, desc in kind_desc:
            c = div_counts.get(k, 0)
            out.append(f'| `{k}` | {desc} | {c} | {100 * c / div_total:.1f}% |')
        dyn_triage_rows = conn.execute(
            "SELECT COALESCE(t.kind, 'untriaged'), COUNT(*) "
            "FROM wisdom_link l "
            "LEFT JOIN wisdom_frontier_triage t ON t.saying = l.saying AND t.wisdom = COALESCE(l.wisdom, '') AND t.triage_type = 'dynamics' "
            "WHERE l.relation = 'divergence' AND l.divergence_kind IN ('unproved-dynamics', 'mixed') "
            "GROUP BY 1"
        ).fetchall()
        dyn_triage_counts = dict(dyn_triage_rows)
        dyn_triage_total = sum(dyn_triage_counts.values())
        if dyn_triage_total > 0 and any(k != 'untriaged' for k in dyn_triage_counts):
            out += ['', '### Open Dynamical Frontier triage (`理 ⊢` vs. `验 ⊭` vs. metaphysical)', '',
                    '| Triage subkind | Meaning | Links | Share of open-dyn |', '|---|---|---:|---:|']
            subkind_desc = (
                ('open-mechanism', 'Genuine generalizable causal/structural mechanism (Lean queue)'),
                ('empirical-or-historical', 'Contingent history, empirical parameter, or real-world assertion (`验 ⊭`)'),
                ('metaphysical-ontology', 'Trans-empirical ontology (karmic carrier, divine agent, teleology)'),
                ('untriaged', 'Not yet triaged (`unmapped_yet`)'),
            )
            for k, desc in subkind_desc:
                c = dyn_triage_counts.get(k, 0)
                if c > 0 or k != 'untriaged':
                    out.append(f'| `{k}` | {desc} | {c} | {100 * c / dyn_triage_total:.1f}% |')
    dedup = _dedup_open_frontier(conn)
    if dedup['open_dynamics_unique_sayings'] or dedup['no_counterpart_unique_sayings']:
        nc_active_open = dedup['no_counterpart_active_by_kind'].get('open-mechanism', 0)
        out += ['', '### Saying-level deduplicated frontier (append-only relink-aware)', '',
                '| Slice | Raw link rows | Unique sayings | Superseded by relink | Active sayings |', '|---|---:|---:|---:|---:|',
                f'| Open dynamical frontier (`unproved-dynamics` + `mixed`) | {dyn_triage_total if div_total else 0} | {dedup["open_dynamics_unique_sayings"]} | — | {dedup["open_dynamics_unique_sayings"]} |',
                f'| Dynamics `open-mechanism` queue | {dedup["open_mechanism_link_rows"]} | {dedup["open_mechanism_unique_sayings"]} | {dedup["open_mechanism_superseded_by_relink"]} | {dedup["open_mechanism_active_sayings"]} |',
                f'| `no-counterpart` (`open-mechanism` active) | — | {dedup["no_counterpart_unique_sayings"]} | {dedup["no_counterpart_superseded_by_link"]} | {nc_active_open} |',
                f'| Combined active `open-mechanism` sayings | — | — | — | {dedup["combined_active_open_mechanism_sayings"]} |']
    curated_standing = {
        wid: (reg if st == 'no-law' and reg in ('normative', 'translation') else st)
        for wid, st, reg in conn.execute('SELECT id, standing, register FROM wisdom_node').fetchall()
    }
    out += ['', '## Each wisdom node: how much of it the laws prove', '',
            'A wisdom node gathers sayings of many traditions on one matter, read against the laws that are its cases.', '',
            '| Wisdom | Standing | Independent lines | Languages | Links | Proved | Beside | Contrary | Unreached |', '|---|---|---:|---:|---:|---:|---:|---:|---:|']
    q = ('SELECT l.wisdom, COUNT(DISTINCT s.line_id), COUNT(DISTINCT s.lang), COUNT(*), SUM(l.relation IN (\'agreement\', \'scope\')), '
         'SUM(l.relation = \'divergence\'), SUM(l.relation = \'contrary-reading\'), SUM(l.relation = \'no-counterpart\') '
         'FROM wisdom_link l JOIN wisdom_saying s ON s.id = l.saying WHERE l.is_record = 0 AND l.wisdom IS NOT NULL '
         "AND l.relation != 'paradigm-gloss' "
         'AND l.wisdom NOT LIKE \'%/%\' GROUP BY l.wisdom HAVING COUNT(*) >= 3 ORDER BY 2 DESC, 1')
    for w, lines, langs, links, met, beside, contra, nc in conn.execute(q).fetchall():
        st = curated_standing.get(w)
        label = f'[{w}]({w}.md)' if st else f'`{w}`'
        out.append(f'| {label} | {st or "—"} | {lines} | {langs} | {links} | {met} | {beside} | {contra} | {nc} |')
    out += ['', '## The laws the sayings say most beside', '',
            'Laws that many sayings bear on but most of which they say more than, or other than, the law proves: by links beside.', '',
            '| Law | Links | Proved | Beside | Contrary |', '|---|---:|---:|---:|---:|']
    q = ('SELECT law, COUNT(*), SUM(relation IN (\'agreement\', \'scope\')), SUM(relation = \'divergence\'), '
         'SUM(relation = \'contrary-reading\') FROM wisdom_law_link GROUP BY law HAVING SUM(relation = \'divergence\') >= 5 '
         'ORDER BY 4 DESC, 1 LIMIT 25')
    for law, links, met, beside, contra in conn.execute(q).fetchall():
        out.append(f'| [{law}](../../records/{law}.md) | {links} | {met} | {beside} | {contra} |')
    partial = conn.execute('SELECT record, partial_en FROM wisdom_map WHERE partial_en IS NOT NULL ORDER BY record').fetchall()
    if partial:
        out += ['', "## The laws' maps not yet whole", '', 'Each of these laws is mapped in part; the rest of its record is not yet mapped.', '']
        out += [f'- [{r}](../../records/{r}.md): {(t or "").strip()}' for r, t in partial]
    unplaced = conn.execute("SELECT e.record, e.id, e.where_en FROM wisdom_map_entry e WHERE e.kind = 'region' AND NOT EXISTS "
                            "(SELECT 1 FROM wisdom_situation w WHERE w.at = e.record || '#' || e.id) ORDER BY e.record, e.n").fetchall()
    if unplaced:
        out += ['', "## Regions of the laws' maps no saying is placed on", '',
                'What the laws prove here, no saying in the store yet speaks to: a place to look in the traditions.', '']
        out += [f'- [{r}](../../records/{r}.md) `{i}`: {(w or "").strip()}' for r, i, w in unplaced]
    credited = conn.execute('SELECT l.saying, l.wisdom, c.en, l.is_record FROM wisdom_credit c JOIN wisdom_link l ON l.link_id = c.link_id '
                            'ORDER BY l.wisdom, l.saying').fetchall()
    if credited:
        out += ['', '## What sayings credit, beside what the laws show decides', '',
                'Credited, not yet judged: what each saying says brings its outcome. Where its link maps what decides, the '
                'laws are the judge; a credited condition may be a law to prove, a value, a recognition, or simply wrong.', '']
        out += [f'- `{sid}` (' + (f'[{w}]({w}.md)' if rec else f'`{w}`') + f'): {(en or "").strip()}' for sid, w, en, rec in credited]
    out += ['', '## Sayings no law speaks to, by system', '',
            'Each was searched for by meaning, in the map\'s words and the saying\'s; the pass\'s `absent` list says what was searched. '
            'Some are about what no dynamics law should speak to (a god, a sacrament); others are the queue for new Lean.', '']
    nc_triage_rows = conn.execute(
        "SELECT COALESCE(t.kind, 'untriaged'), COUNT(*) "
        "FROM wisdom_link l "
        "LEFT JOIN wisdom_frontier_triage t ON t.saying = l.saying AND t.wisdom = '' AND t.triage_type = 'no-counterpart' "
        "WHERE l.relation = 'no-counterpart' GROUP BY 1"
    ).fetchall()
    nc_triage_counts = dict(nc_triage_rows)
    nc_triage_total = sum(nc_triage_counts.values())
    if nc_triage_total > 0 and any(k != 'untriaged' for k in nc_triage_counts):
        out += ['### No-counterpart triage', '',
                '| Triage kind | Meaning | Sayings | Share |', '|---|---|---:|---:|']
        nc_desc = (
            ('normative-or-theological', 'Purely normative, liturgical, or theological (`独 ⊭`)'),
            ('already-covered-relink', 'Covered by newly landed Lean theorems (queued/ready to relink)'),
            ('empirical-historical', 'Contingent historical/empirical assertion (`验 ⊭`)'),
            ('metaphysical-ontology', 'Trans-empirical metaphysical postulate'),
            ('open-mechanism', 'Genuine unformalized dynamical mechanism (Lean queue)'),
            ('untriaged', 'Not yet triaged (`unmapped_yet`)'),
        )
        for k, desc in nc_desc:
            c = nc_triage_counts.get(k, 0)
            if c > 0 or k != 'untriaged':
                out.append(f'| `{k}` | {desc} | {c} | {100 * c / nc_triage_total:.1f}% |')
        out.append('')
    rows = conn.execute('SELECT s.system, s.id, s.text FROM wisdom_link l JOIN wisdom_saying s ON s.id = l.saying '
                        "WHERE l.relation = 'no-counterpart' ORDER BY s.system, s.id").fetchall()
    by_root = {}
    for system, sid, text in rows:
        by_root.setdefault(system.split('/')[0], []).append((system, sid, text))
    for root_, items in sorted(by_root.items(), key=lambda kv: (-len(kv[1]), kv[0])):
        out += [f'### {root_} ({len(items)})', '']
        for system, sid, text in items:
            t = ' '.join((text or '').split())
            out.append(f'- `{sid}` ({system})' + (f': {_html.escape(t[:90])}{"…" if len(t) > 90 else ""}' if t else ''))
        out.append('')
    has_dyn_triage = conn.execute("SELECT COUNT(*) FROM wisdom_frontier_triage WHERE triage_type = 'dynamics'").fetchone()[0] > 0
    if has_dyn_triage:
        unproved_rows = conn.execute(
            "SELECT l.saying, l.wisdom, l.is_record, l.part, l.note "
            "FROM wisdom_link l "
            "JOIN wisdom_frontier_triage t ON t.saying = l.saying AND t.wisdom = COALESCE(l.wisdom, '') AND t.triage_type = 'dynamics' "
            "WHERE l.relation = 'divergence' AND t.kind = 'open-mechanism' "
            "ORDER BY l.wisdom, l.saying LIMIT 40"
        ).fetchall()
    else:
        unproved_rows = conn.execute(
            "SELECT l.saying, l.wisdom, l.is_record, l.part, l.note FROM wisdom_link l "
            "WHERE l.relation = 'divergence' AND l.divergence_kind = 'unproved-dynamics' "
            "ORDER BY l.wisdom, l.saying LIMIT 30"
        ).fetchall()
    if unproved_rows:
        out += ['## Open dynamical frontier (`unproved-dynamics` divergences)', '',
                'Sample of divergence links classified as asserting unproved dynamical/structural mechanisms (queue for future Lean, distinct from Firewall 2 normative claims):', '']
        for sid, w, is_rec, part, note in unproved_rows:
            target_lbl = f'[{w}]({w}.md)' if (is_rec or w in curated_standing) else (f'`{w}`' if w else '`(none)`')
            snip_src = (part or note or '').strip()
            snip = ' '.join(snip_src.split())
            if len(snip) > 120:
                snip = snip[:120] + '…'
            out.append(f'- `{sid}` → {target_lbl}' + (f': {_html.escape(snip)}' if snip else ''))
        out.append('')
    return '\n'.join(out).rstrip() + '\n'


def gloss_text(text):
    """Keep reference labels in portable pages. The stored links address the original Rosetta page."""
    return re.sub(r'\[([^\]]+)\]\([^)]+\)', r'\1', text)


def curated_wisdom_page(conn, wid, root=ROOT):
    """One generated Markdown page for a curated Stage-3 wisdom node: name, computed standing, pattern statement,
    case laws (pointing to results/records/ without copying their statements), and linked sayings."""
    row = conn.execute(
        'SELECT name_en, name_zh, statement_en, statement_zh, standing, owner, checked_by, crest, families, parts, aliases, register '
        'FROM wisdom_node WHERE id = ?', (wid,)).fetchone()
    if not row:
        return ''
    name_en, name_zh, stmt_en, stmt_zh, standing, owner, checked_by, crest, families, parts, aliases, reg_kind = row
    names = dict(conn.execute('SELECT code, name FROM wisdom_lang').fetchall())
    reach = conn.execute(
        'SELECT COUNT(DISTINCT s.line_id), COUNT(DISTINCT s.lang), COUNT(DISTINCT s.system), COUNT(*) '
        'FROM wisdom_link l JOIN wisdom_saying s ON s.id = l.saying WHERE l.wisdom = ?', (wid,)).fetchone()
    n_lines, n_langs, n_sys, n_links = reach or (0, 0, 0, 0)
    display_standing = reg_kind if standing == 'no-law' and reg_kind in ('normative', 'translation') else standing
    out = [GENERATED, '', f'# {name_en} ({name_zh})', '',
           f'**Node:** `{wid}` · **Computed standing:** `{display_standing}` · **Owner:** {owner or "—"}  ',
           f'**Reach:** {n_lines} independent lines across {n_langs} languages and {n_sys} systems ({n_links} links).', '',
           f'{stmt_en}', '', f'{stmt_zh}', '']
    if crest:
        out += [f'> *Coined crest (Tier 3):* {crest}', '']
    if checked_by:
        out += [f'*Cases second-read by:* {checked_by}', '']
    if families:
        out += [f'*Law families:* {families}', '']
    if parts:
        targets = {key for key, in conn.execute('SELECT id FROM wisdom_node UNION SELECT law FROM wisdom_law_reach')}
        plinks = ', '.join(_page_ref(part.strip(), targets) for part in parts.split(',') if part.strip())
        out += [f'*Narrower wisdom parts:* {plinks}', '']
    framings = collections.defaultdict(lambda: collections.defaultdict(list))
    for paradigm, lang, sense in conn.execute(
            'SELECT g.paradigm, g.language, g.sense FROM wisdom_gloss g JOIN wisdom_link l ON l.link_id = g.link_id '
            'WHERE l.wisdom = ? ORDER BY g.paradigm, g.language, g.position', (wid,)):
        framings[paradigm][lang].append(sense)
    if framings:
        out += ['## Rosetta framings', ''] + _table('Paradigm', 'English', '中文')
        for paradigm, label in PARADIGMS.items():
            if paradigm in framings:
                versions = framings[paradigm]
                out.append(_table_row(label, gloss_text(''.join(versions['en'])), gloss_text(''.join(versions['zh']))))
        out.append('')
    cases = conn.execute(
        "SELECT record, role, read, why FROM wisdom_node_case WHERE wisdom = ? "
        "ORDER BY CASE role WHEN 'states' THEN 1 WHEN 'case' THEN 2 ELSE 3 END, record", (wid,)).fetchall()
    if reg_kind != 'normative' and (cases or (reg_kind != 'translation' and not framings)):
        out += ['## Laws that are its cases', '',
                'Nothing about a law is copied here; each link goes to the canonical result record and its checked Lean declarations.', '',
                '| Law record | Role | Recognized in | Note |', '|---|---|---|---|']
    if reg_kind != 'normative':
        for rec_id, role, read_id, why in cases:
            rp = os.path.join(root, 'theories', 'becoming', 'results', 'records', rec_id + '.json')
            rtitle = (_json(rp).get('title') or {}).get('en', rec_id) if os.path.isfile(rp) else rec_id
            law_page = f' ([sayings]({rec_id}.md))' if conn.execute('SELECT 1 FROM wisdom_law_reach WHERE law = ?', (rec_id,)).fetchone() else ''
            out.append(f'| [{rtitle}](../../records/{rec_id}.md){law_page} | `{role}` | `{read_id or ""}` | {(why or "").strip()} |')
    out.append('')
    q = ('SELECT s.id, s.text, s.lang, s.script, s.system, s.work, s.locator, s.period, s.basis, s.withheld, s.edition, '
         's.decoder, s.match, l.relation, l.part, l.note, l.read_by, l.second, l.second_relation, l.second_reason, s.line_id, '
         'l.link_id FROM wisdom_link l JOIN wisdom_saying s ON s.id = l.saying WHERE l.wisdom = ? '
         'ORDER BY s.lang, s.system, s.id')
    all_rows = conn.execute(q, (wid,)).fetchall()
    groups = [('Where sayings agree or meet a case law in scope', ('agreement', 'scope')),
              ('Where sayings hold in some situations and fail in others', ('situational',)),
              ('Where sayings diverge from the case laws', ('divergence',)),
              ('Where a case law reads a saying against it', ('contrary-reading',)),
              ('Sayings with no counterpart law', ('no-counterpart',))]
    for title, rels in groups:
        rows = [r for r in all_rows if r[13] in rels]
        if not rows:
            continue
        out += [f'## {title}', '']
        by_lang = {}
        for r in rows:
            by_lang.setdefault(r[2], []).append(r)
        for lang in sorted(by_lang, key=lambda k: (-len(by_lang[k]), names.get(k) or k)):
            out += [f"### {names.get(lang) or lang} (`{lang}`)", '']
            by_sys = {}
            for r in by_lang[lang]:
                by_sys.setdefault(r[4], []).append(r)
            for sysp in sorted(by_sys):
                out += [f'#### {sysp}', '']
                for (sid, text, lg, script, _, work, loc, period, basis, withheld, edition, dec, match, relation, part, note,
                     read_by, sec, sec_rel, sec_reason, line, lid) in by_sys[sysp]:
                    where = ', '.join(x for x in (work, loc, period) if x)
                    if text:
                        held = 'stored, verbatim' + (f' through `{dec}` at `{match or "exact"}`' if dec else '') if basis == 'stored' else basis
                        out.append(f'- {_span(text, lg, script)}  ')
                    elif withheld:
                        held = f'withheld ({withheld})' + (f', {edition}' if edition else '')
                        out.append(f'- *the original is withheld ({withheld})*  ')
                    else:
                        held = 'text owed'
                        out.append('- *the original text is owed*  ')
                    out.append(f'  {where}; {held}; saying `{sid}`, independent line {line}')
                    for rl, rt, tr in conn.execute('SELECT lang, text, translator FROM wisdom_rendering WHERE saying = ?', (sid,)).fetchall():
                        if rt:
                            out.append(f'  - rendering ({rl}{", " + tr if tr else ""}): {_span(rt, rl or "und", None)}')
                    out += _situations(conn, lid)
                    said_of = ' — '.join(x.strip().rstrip('.') + '.' for x in (part, note) if x and x.strip())
                    out.append(f"  - **{relation}**" + (f': {said_of}' if said_of else '') + (f' (read by {read_by})' if read_by else ''))
                    out.append(f"  - {_second({'second': sec, 'second_relation': sec_rel, 'second_reason': sec_reason}, relation)}")
                out.append('')
    return '\n'.join(out).rstrip() + '\n'


def _table_row(*cells):
    return '| ' + ' | '.join(str(cell).replace('|', '&#124;').replace('\r\n', '\n').replace('\r', '\n').replace('\n', '<br>')
                            for cell in cells) + ' |'


def _table(*heads):
    return [_table_row(*heads), _table_row(*(['---'] * len(heads)))]


def _group(items, key):
    groups = collections.defaultdict(list)
    for item in items:
        groups[item[key]].append(item)
    return groups


def _browse_header(title):
    return [GENERATED, '', '# ' + title, '', '[Wisdom index](README.md)', '']


def _page_ref(key, written, prefix='', label=None):
    label = label or key
    return f'[{label}]({prefix}{key}.md)' if key in written else label


def _stats(items):
    return tuple(len({item[field] for item in items if item[field] is not None})
                 for field in ('system', 'lang', 'line_id', 'id', 'wisdom', 'link_id'))


def _saying_blocks(items, facet, languages, families, wisdoms):
    out = []
    for sid, readings in _group(items, 'id').items():
        saying = readings[0]
        context = (_page_ref(saying['family'], families, '../by-system/', saying['system']) if facet == 'lang'
                   else _page_ref(saying['lang'], languages, '../by-language/'))
        gloss = next((r['gloss'] for r in readings if r['relation'] == 'paradigm-gloss'), None)
        if gloss is not None:
            quote = _span(gloss_text(gloss), saying['lang'], None)
        else:
            quote = _span(saying['text'], saying['lang'], saying['script']) if saying['text'] else (
                f"Original withheld ({saying['withheld']})" if saying['withheld'] else
                'Original text owed' if saying['form'] == 'text' else saying['form'])
        out += [quote, '', f"- `{sid}` · independent line `{saying['line_id']}` · {context}"]
        if gloss is None:
            out.append('- Source: ' + ', '.join(filter(None, (saying['work'], saying['locator'], saying['edition']))))
        for reading in readings:
            if reading['relation']:
                target = _page_ref(reading['wisdom'], wisdoms, '../') if reading['wisdom'] else 'No counterpart'
                if reading['relation'] == 'paradigm-gloss':
                    out.append(f"- {target} · Rosetta framing")
                    continue
                out.append(f"- {target} · **{reading['relation']}** · {_second(reading, reading['relation'])}"
                           + (f" — {reading['part']}" if reading['part'] else ''))
        out.append('')
    return out


def _facet_pages(groups, facet, names, languages, families, wisdoms):
    by_language = facet == 'lang'
    index, folder = ('languages', 'by-language') if by_language else ('systems', 'by-system')
    listing = _browse_header('By language' if by_language else 'By system family')
    listing += (_table('Language (ISO 639-3)', 'Independent lines', 'Sayings', 'Systems', 'Wisdoms', 'Links') if by_language
                else _table('System family', 'Sub-systems', 'Languages', 'Independent lines', 'Sayings', 'Wisdoms', 'Links'))
    for key, items in sorted(groups.items(), key=lambda pair: (-_stats(pair[1])[2], pair[0])):
        systems, langs, lines, sayings, targets, links = _stats(items)
        title = f'{names.get(key) or key} ({key})' if by_language else key
        label = _page_ref(key, groups, folder + '/', title)
        metrics = (lines, sayings, systems, targets, links) if by_language else (systems, langs, lines, sayings, targets, links)
        listing.append(_table_row(label, *metrics))
        out = [GENERATED, '', '# ' + title, '', f'[Wisdom index](../README.md) · [All {index}](../{index}.md)', '',
               '## Systems' if by_language else '## Sub-systems', ''] + _table('System', 'Independent lines', 'Sayings', 'Links')
        for system, members in sorted(_group(items, 'system').items()):
            _, _, count, total, _, edges = _stats(members)
            out.append(_table_row(_page_ref(members[0]['family'], families, '../by-system/', system) if by_language else system,
                                  count, total, edges))
        sections = _group(items, 'wisdom' if by_language else 'system')
        for section in sorted(sections, key=lambda value: (value is None, value or '')):
            heading = (_page_ref(section, wisdoms, '../') if section else 'Unlinked or no counterpart') if by_language else section
            out += ['', '## ' + heading, ''] + _saying_blocks(sections[section], facet, languages, families, wisdoms)
        yield f'{folder}/{key}.md', out
    yield index + '.md', listing


def _words(conn, languages, families, names):
    forms = collections.defaultdict(list)
    notions = collections.defaultdict(list)
    for term, text, saying in conn.execute('SELECT term, text, saying FROM wisdom_term_form ORDER BY rowid'):
        forms[term].append((text, saying))
    for term, notion, relation in conn.execute('SELECT * FROM wisdom_term_notion ORDER BY term, notion, relation'):
        notions[term].append(f'{notion} ({relation})')
    rows, by_language = {}, collections.defaultdict(list)
    for term, word, lang, script, system, en, zh in conn.execute(
            'SELECT id, word, lang, script, system, sense_en, sense_zh FROM wisdom_term ORDER BY lang, word, system, id'):
        rows[term] = _table_row(_span(word, lang, script) + f' (`{term}`)', _page_ref(system.split('/')[0], families, 'by-system/', system),
                                '; '.join(_span(text, lang, script) + (f' (`{sid}`)' if sid else '') for text, sid in forms[term]) or '—',
                                '<br>'.join(filter(None, (en, zh))) or '—', '; '.join(notions[term]) or '—')
        by_language[lang].append(rows[term])
    header = _table('Headword', 'System', 'Forms in use', 'Sense', 'Notion (relation)')
    out = _browse_header('By word') + ["## Where one word's senses part", '', 'Compare the readings of a shared spelling or a directly matched pair.', '']
    clusters = conn.execute('SELECT lang, word, other_word FROM wisdom_word_senses ORDER BY lang, word, other_word')
    for lang, word, other in clusters:
        out += [f'### {lang}: {word}' + (f' / {other}' if other != word else ''), ''] + header
        out += [rows[term] for term, in conn.execute('SELECT m.term FROM wisdom_term_match m JOIN wisdom_term t ON t.id=m.term '
                    'WHERE t.lang=? AND m.word=? AND m.other_word=? ORDER BY t.system, m.term', (lang, word, other))] + ['']
    out += ['## All tracked terms by language', '']
    for lang, terms in by_language.items():
        out += ['### ' + _page_ref(lang, languages, 'by-language/', f'{names.get(lang) or lang} ({lang})'), ''] + header + terms + ['']
    return out


def _matrix(conn, readings, families, laws, curated, wisdoms):
    ordered = sorted(families)
    cells = collections.defaultdict(set)
    for item in readings:
        if item['line_id'] is not None:
            cells[item['wisdom'], item['family']].add(item['line_id'])
    out = _browse_header('Coverage matrix') + ['## Curated wisdoms (Stage 3) × system families', '',
           'Each cell counts distinct independent lines, not readings or translations. A dash means no line is mapped.', '']
    out += _table('Wisdom', *[_page_ref(key, families, 'by-system/') for key in ordered])
    for wid, name, *_ in curated:
        out.append(_table_row(_page_ref(wid, wisdoms, label=name), *(len(cells[wid, key]) or '—' for key in ordered)))
    relations = ('agreement', 'scope', 'divergence', 'contrary-reading', 'situational')
    counts = {(law, relation): total for law, relation, total in conn.execute(
        'SELECT law, relation, count(*) FROM wisdom_law_link GROUP BY law, relation')}
    out += ['', '## Top law wisdoms by independent lines', '', 'All reachable laws, most independent lines first. Relation columns count readings.', '']
    out += _table('Law', 'Independent lines', 'Languages', 'Systems', 'Links', *relations)
    for law, lines, langs, systems, links in laws:
        out.append(_table_row(_page_ref(law, wisdoms), lines, langs, systems, links, *(counts.get((law, rel), 0) for rel in relations)))
    systems, langs, lines, sayings, _, links = _stats(readings)
    out += ['', '## Coverage and gaps', '', f'{sayings} sayings on {lines} independent lines; {links} readings. '
            f'Browse [{langs} languages](languages.md) or [{systems} systems in {len(families)} families](systems.md).', '',
            '[Frontier](frontier.md) · [Contrary readings](contrary.md)', ''] + _table('Gap', 'Items')
    gaps = dict(conn.execute('SELECT kind, COUNT(DISTINCT item) FROM wisdom_gaps GROUP BY kind'))
    out += [_table_row(kind, gaps.get(kind, 0)) for kind in sorted({'no-counterpart', 'text-owed'} | gaps.keys())]
    return out


def _browse_pages(conn, laws, curated, wisdoms):
    query = conn.execute('SELECT s.id, s.text, s.lang, s.script, s.system, s.work, s.locator, s.edition, s.line_id, s.form, s.withheld, '
                         'l.link_id, l.wisdom, l.relation, l.part, l.second, l.second_reason, l.second_relation, g.sense AS gloss '
                         'FROM wisdom_saying s LEFT JOIN wisdom_link l ON s.id=l.saying LEFT JOIN wisdom_gloss g ON l.link_id=g.link_id ORDER BY s.id, l.link_id')
    keys = [column[0] for column in query.description]
    readings = [dict(zip(keys, row)) for row in query]
    for item in readings:
        item['family'] = item['system'].split('/')[0]
    languages, families = _group(readings, 'lang'), _group(readings, 'family')
    names = dict(conn.execute('SELECT code, name FROM wisdom_lang'))
    for groups, facet in ((languages, 'lang'), (families, 'family')):
        yield from _facet_pages(groups, facet, names, languages, families, wisdoms)
    yield 'words.md', _words(conn, languages, families, names)
    yield 'matrix.md', _matrix(conn, readings, families, laws, curated, wisdoms)


def write_pages(out_dir, conn, root=ROOT):
    """Write all views; return the count of wisdom pages (laws and curated nodes only)."""
    os.makedirs(out_dir, exist_ok=True)
    rows = conn.execute('SELECT r.law, r.lines, r.languages, r.systems, r.links FROM wisdom_law_reach r '
                        'ORDER BY r.lines DESC, r.languages DESC, r.law').fetchall()
    curated = conn.execute(
        'SELECT n.id, n.name_en, n.name_zh, n.standing, '
        '  (SELECT COUNT(*) FROM wisdom_node_case c WHERE c.wisdom = n.id), '
        '  COUNT(DISTINCT s.line_id), COUNT(DISTINCT s.lang), COUNT(l.link_id), n.register '
        'FROM wisdom_node n '
        'LEFT JOIN wisdom_link l ON l.wisdom = n.id '
        'LEFT JOIN wisdom_saying s ON s.id = l.saying '
        'GROUP BY n.id ORDER BY 6 DESC, n.id').fetchall()
    listing = [GENERATED, '', '# Wisdoms with their sayings', '',
               '[By language](languages.md) · [By system](systems.md) · [By word](words.md) · [Matrix](matrix.md) · '
               '[Contrary readings](contrary.md) · [Frontier](frontier.md)', '',
               'One page per law that sayings in some language and system of thought bear on, most independent lines first. '
               'Sayings held as wisdom that a law reads against, across all laws, are on [one page](contrary.md); where the laws '
               'stop short of the wisdom, across the whole store, on [another](frontier.md).', '']
    if curated:
        listing += ['## Curated wisdoms (Stage 3)', '',
                    'Each pattern names its case laws once (links to `results/records/`, never copying law statements); '
                    '`standing` is computed from verified cases and second-reader acceptance, never typed.', '',
                    '| Wisdom | Standing | Case laws | Independent lines | Languages | Links |',
                    '|---|---|---:|---:|---:|---:|']
        for wid, nm_en, nm_zh, standing, n_cases, n_lines, n_langs, n_links, reg_kind in curated:
            with open(os.path.join(out_dir, wid + '.md'), 'w', encoding='utf-8') as fh:
                fh.write(curated_wisdom_page(conn, wid, root))
            disp_st = reg_kind if standing == 'no-law' and reg_kind in ('normative', 'translation') else standing
            listing.append(_table_row(f'[{nm_en} ({nm_zh})]({wid}.md)', f'`{disp_st}`', n_cases, n_lines, n_langs, n_links))
        listing += ['', '## Wisdoms by law', '']
    listing += ['| Wisdom | Independent lines | Languages | Systems | Links |', '|---|---:|---:|---:|---:|']
    with open(os.path.join(out_dir, 'contrary.md'), 'w', encoding='utf-8') as fh:
        fh.write(contrary_page(conn, root))
    with open(os.path.join(out_dir, 'frontier.md'), 'w', encoding='utf-8') as fh:
        fh.write(frontier_page(conn))
    for wisdom, lines, langs, systems, links in rows:
        rec = _json(os.path.join(root, 'theories', 'becoming', 'results', 'records', wisdom + '.json'))
        with open(os.path.join(out_dir, wisdom + '.md'), 'w', encoding='utf-8') as fh:
            fh.write(page(conn, wisdom, rec))
        listing.append(_table_row(f"[{(rec.get('title') or {}).get('en', wisdom)}]({wisdom}.md)", lines, langs, systems, links))
    with open(os.path.join(out_dir, 'README.md'), 'w', encoding='utf-8') as fh:
        fh.write('\n'.join(listing) + '\n')
    wisdoms = {row[0] for row in rows} | {node[0] for node in curated}
    written = {wid + '.md' for wid in wisdoms} | {'README.md', 'contrary.md', 'frontier.md'}
    for name, content in _browse_pages(conn, rows, curated, wisdoms):
        target = Path(out_dir, name)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text('\n'.join(content).rstrip() + '\n', encoding='utf-8')
        written.add(name)
    for directory, _, files in os.walk(out_dir, topdown=False):
        for name in files:
            path = Path(directory, name)
            if name.endswith('.md') and path.relative_to(out_dir).as_posix() not in written:
                path.unlink()
        if Path(directory) != Path(out_dir) and not os.listdir(directory):
            os.rmdir(directory)
    return len(rows) + len(curated)


def pages_behind(conn, pages_dir, root=ROOT):
    """The page files that differ from what write_pages writes now, or are missing, or are left over."""
    with tempfile.TemporaryDirectory() as tmp:
        write_pages(tmp, conn, root)
        want, have = ({p.relative_to(base).as_posix(): p for p in Path(base).rglob('*.md') if p.is_file()}
                      for base in (tmp, pages_dir))
        return sorted(name for name in want.keys() | have.keys()
                      if name not in want or name not in have or want[name].read_bytes() != have[name].read_bytes())


DECL_KINDS = ('theorem', 'lemma', 'def', 'abbrev', 'structure', 'class', 'inductive', 'instance', 'example', 'axiom', 'opaque')
_DECL_HEAD = r'^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|noncomputable|partial|unsafe)[ \t]+)*({})[ \t]+(?:[^\s(:]*\.)?{}(?=[\s(:{{\[]|$)'


def _declaration(name, sources, root):
    """The kind and file of a Lean declaration, found by its last name component in the record's bound sources; None
    where the builder cannot tell (not found, or found under more than one head)."""
    if not isinstance(name, str) or not name:
        return None
    hits = _decl_hits(name, sources, root)
    return {'kind': hits[0][0], 'file': hits[0][1]} if len(hits) == 1 else None


def _decl_hits(name, sources, root):
    """Every head declaring `name` (by its last component) in these Lean files, as (kind, file)."""
    pat = re.compile(_DECL_HEAD.format('|'.join(DECL_KINDS), re.escape(name.rsplit('.', 1)[-1])), re.M)
    hits = []
    for src in sources:
        p = os.path.join(root, src)
        if os.path.isfile(p):
            with open(p, encoding='utf-8') as fh:
                hits += [(m.group(1), src) for m in pat.finditer(fh.read())]
    return hits


def packet_record(rid, root=ROOT):
    """A case record whole, as a second reader's packet carries it (version 6, step 3): statement, hypotheses, every law
    with its declarations (each with its kind and file where the builder can tell), does_not_show with its kinds, and
    counterexamples. It leaves out the correspondence, history, references and receipts, which are readings or
    provenance: no relation rests on them. None if there is no such record."""
    p = os.path.join(root, 'theories', 'becoming', 'results', 'records', f'{rid}.json') if rid else None
    if not p or not os.path.isfile(p):
        return None
    r = _json(p)
    en = lambda v: v.get('en') if isinstance(v, dict) else v
    sources = [b.get('source') for b in r.get('proof_bindings') or [] if isinstance(b, dict) and b.get('source')]

    def decl(name):
        found = _declaration(name, sources, root)
        return {'name': name, **found} if found else {'name': name}

    def law(x):
        if not isinstance(x, dict):
            return {'law': x}
        return {'law': en(x), 'declarations': [decl(n) for n in x.get('declarations') or []]}

    def unshown(x):
        return {'claim': en(x), **({'kind': x['kind']} if isinstance(x, dict) and x.get('kind') else {})}

    def counter(x):
        if not isinstance(x, dict):
            return {'detail': x}
        return {'detail': en(x.get('detail')), **({'file': x['path']} if x.get('path') else {})}

    return {'id': rid, 'title': en(r.get('title')), 'statement': en(r.get('statement')),
            'hypotheses': [en(x) for x in r.get('hypotheses') or []],
            'laws': [law(x) for x in r.get('laws') or []],
            'does_not_show': [unshown(x) for x in r.get('does_not_show') or []],
            'counterexamples': [counter(x) for x in r.get('counterexamples') or []]}


def _resolve_pass_dir(folder, root):
    if os.path.isdir(folder):
        return os.path.abspath(folder)
    cand = os.path.join(root, os.path.relpath(PASSES, ROOT), folder)
    return os.path.abspath(cand) if os.path.isdir(cand) else os.path.abspath(folder)


def _draw_sample(links, seed):
    ordered = sorted(links, key=lambda d: (d.get('saying') or '', str(d.get('wisdom'))))
    if not ordered:
        return []
    rng = random.Random(seed)
    n = min(len(ordered), max(25, math.ceil(len(ordered) / 10)))
    picked = set(rng.sample(range(len(ordered)), n))
    by_rel = {}
    for i, d in enumerate(ordered):
        by_rel.setdefault(d.get('relation'), []).append(i)
    for rel in sorted(by_rel, key=str):
        have = [i for i in by_rel[rel] if i in picked]
        need = min(2, len(by_rel[rel])) - len(have)
        rest = [i for i in by_rel[rel] if i not in picked]
        if need > 0 and rest:
            picked.update(rng.sample(rest, min(need, len(rest))))
    return [ordered[i] for i in sorted(picked)]


def cmd_new(argv, default_root=ROOT):
    ap = argparse.ArgumentParser(prog='wisdom.py new', description='Create a claimed draft reading pass skeleton.')
    ap.add_argument('system', help='system path, e.g. chinese/mohist')
    ap.add_argument('--row', required=True, help='board row id, e.g. WS3')
    ap.add_argument('--slug', default=None, help='optional pass slug override')
    ap.add_argument('--out', default=None, help='draft folder path (default: passes/<read-id>)')
    ap.add_argument('--reader', default=None, help='reader label')
    ap.add_argument('--repo', default=default_root)
    a = ap.parse_args(argv)
    if not SYSTEM.match(a.system):
        print(f'ERROR invalid system format: {a.system}', file=sys.stderr)
        return 1
    row_slug = re.sub(r'[^a-z0-9-]+', '-', a.row.lower()).strip('-')
    slug = re.sub(r'[^a-z0-9-]+', '-', (a.slug or a.system.replace('/', '-')).lower()).strip('-')
    read_id = f'r-{row_slug}-{slug}'
    if not row_slug or not slug or not READ_ID.match(read_id):
        print(f'ERROR invalid read id derived from row={a.row!r} slug={slug!r}: {read_id}', file=sys.stderr)
        return 1
    root = a.repo or default_root
    target = os.path.abspath(a.out or os.path.join(root, os.path.relpath(PASSES, ROOT), read_id))
    read_path = os.path.join(target, 'read.json')
    if os.path.exists(read_path):
        print(f'ERROR read.json already exists at {read_path}', file=sys.stderr)
        return 1
    os.makedirs(target, exist_ok=True)
    skel = {
        'id': read_id,
        'register': 'translation',
        'non_canonical': True,
        'target_ref': 'theories/becoming/results/records',
        'reader': a.reader or f'Row {a.row.upper()}',
        'date': datetime.date.today().isoformat(),
        'scope': a.system,
        'method': 'Texts read in original editions (stored or cited) and linked to result records by meaning after searching the map.',
        'absent': [],
        'summary': {'en': f'Draft pass {read_id} for {a.system}.', 'zh': f'草稿读录 {read_id}（{a.system}）。'},
        'recheck': [],
    }
    with open(read_path, 'w', encoding='utf-8') as fh:
        json.dump(skel, fh, ensure_ascii=False, indent=1)
        fh.write('\n')
    for fname in ('sayings.jsonl', 'links.jsonl', 'terms.jsonl'):
        fpath = os.path.join(target, fname)
        if not os.path.exists(fpath):
            open(fpath, 'w', encoding='utf-8').close()
    print(f'Created {read_id} at {target}')
    return 0


def cmd_find(argv, default_root=ROOT):
    ap = argparse.ArgumentParser(prog='wisdom.py find', description='Search result records and store sayings by meaning or wording.')
    ap.add_argument('query', help='plain-language query')
    ap.add_argument('--limit', type=int, default=10)
    ap.add_argument('--repo', default=default_root)
    a = ap.parse_args(argv)
    root = a.repo or default_root
    fq = fold(a.query)
    if not fq.strip():
        print('ERROR empty query', file=sys.stderr)
        return 1
    toks = []
    for t in re.findall(r'[\u4e00-\u9fff]{2,}|[\u4e00-\u9fff]|[a-z0-9]{2,}', fq):
        if t not in toks:
            toks.append(t)
    rec_dir = os.path.join(root, 'theories', 'becoming', 'results', 'records')
    hits = []
    if os.path.isdir(rec_dir):
        for fname in sorted(os.listdir(rec_dir)):
            if not fname.endswith('.json'):
                continue
            rid = fname[:-5]
            d = _json(os.path.join(rec_dir, fname))
            title_d = _en_zh(d.get('title'))
            stmt_d = _en_zh(d.get('statement'))
            title_f = fold(f"{title_d.get('en', '')} {title_d.get('zh', '')}")
            stmt_f = fold(f"{stmt_d.get('en', '')} {stmt_d.get('zh', '')}")
            laws_f = fold(' '.join(
                f"{_en_zh(x).get('en', '')} {_en_zh(x).get('zh', '')}" for x in (d.get('laws') or [])
            ))
            hyps_f = fold(' '.join(
                f"{_en_zh(x).get('en', '')} {_en_zh(x).get('zh', '')}" for x in (d.get('hypotheses') or [])
            ))
            score = 0
            if fq in title_f:
                score += 12
            if fq in stmt_f:
                score += 10
            if fq in laws_f:
                score += 8
            for t in toks:
                if t in title_f:
                    score += 3
                if t in stmt_f:
                    score += 2
                if t in laws_f or t in hyps_f:
                    score += 1
            if score > 0:
                hits.append((score, rid, title_d.get('en') or rid, stmt_d.get('en') or ''))
    hits.sort(key=lambda x: (-x[0], x[1]))
    print(f'Records matching {a.query!r}: {len(hits)} (showing top {min(a.limit, len(hits))})')
    for score, rid, title, stmt in hits[:a.limit]:
        snip = (stmt[:160] + '...') if len(stmt) > 160 else stmt
        print(f'  [{score:2d}] {rid}: {title}')
        if snip:
            print(f'       {snip}')
    passes_dir = os.path.join(root, os.path.relpath(PASSES, ROOT))
    if os.path.isdir(passes_dir):
        reg = load_registry(os.path.join(root, os.path.relpath(REGISTRY, ROOT))
                            if os.path.isfile(os.path.join(root, os.path.relpath(REGISTRY, ROOT))) else REGISTRY)
        conn = sqlite3.connect(':memory:')
        rows_by = check_folders(store_passes(passes_dir), [], reg, root, Report())
        store_dir = os.path.join(root, os.path.relpath(STORE, ROOT))
        index_tables(conn, rows_by, reg, record_ids(root) or set(), checks={}, maps=load_maps(root),
                     wisdoms=load_wisdoms(root), div_kinds=load_divergence_kinds(store_dir, reg),
                     frontier_triage=load_frontier_triage(store_dir, reg))
        sids = search(conn, a.query, limit=a.limit)
        print(f'Store sayings matching {a.query!r}: {len(sids)}')
        for sid in sids:
            print(f'  - {sid}')
    return 0


def cmd_second_read(argv, default_root=ROOT):
    ap = argparse.ArgumentParser(prog='wisdom.py second-read', description='Second-reader sample, blind packet, and verdict scoring.')
    sub = ap.add_subparsers(dest='action', required=True)
    for name in ('sample', 'blind'):
        sp = sub.add_parser(name)
        sp.add_argument('folder', help='pass folder or pass id')
        sp.add_argument('--seed', type=int, default=20261130)
        sp.add_argument('--out', default=None, help='output JSONL file (stdout if omitted)')
        sp.add_argument('--repo', default=default_root)
        if name == 'blind':
            sp.add_argument('--all', action='store_true', help='include all links instead of seeded sample')
    sv = sub.add_parser('verdicts')
    sv.add_argument('verdicts_file', help='JSONL file containing second-reader verdict records')
    sv.add_argument('--threshold-near', type=float, default=0.85)
    sv.add_argument('--threshold-agree', type=float, default=0.60)
    sv.add_argument('--max-cannot-judge', type=float, default=0.20)
    a = ap.parse_args(argv)
    if a.action == 'verdicts':
        rep = Report()
        rows = [d for _, d in read_jsonl(a.verdicts_file, rep) if isinstance(d, dict)]
        if rep.errors or not rows:
            for e in rep.errors:
                print('ERROR', e, file=sys.stderr)
            if not rows:
                print(f'ERROR no verdict records in {a.verdicts_file}', file=sys.stderr)
            return 1
        c = collections.Counter(d.get('verdict') for d in rows)
        bad = [k for k in c if k not in ('agree', 'near', 'disagree', 'cannot-judge')]
        if bad:
            print(f'ERROR unknown verdict value(s): {bad}', file=sys.stderr)
            return 1
        total = len(rows)
        judged = c['agree'] + c['near'] + c['disagree']
        agree_near = ((c['agree'] + c['near']) / judged) if judged else 0.0
        agree_r = (c['agree'] / judged) if judged else 0.0
        cj_r = c['cannot-judge'] / total
        passed = (judged > 0 and agree_near >= a.threshold_near and agree_r >= a.threshold_agree and cj_r <= a.max_cannot_judge)
        status = 'PASS' if passed else 'FAIL'
        print(f'{status}: total={total} judged={judged} agree={c["agree"]} near={c["near"]} '
              f'disagree={c["disagree"]} cannot-judge={c["cannot-judge"]} | '
              f'agree+near={agree_near:.1%} agree={agree_r:.1%} cannot-judge={cj_r:.1%}')
        return 0 if passed else 1

    root = a.repo or default_root
    fdir = _resolve_pass_dir(a.folder, root)
    rep = Report()
    rows = gather(fdir, rep)
    links = [d for _, d in rows['links'] if isinstance(d, dict)]
    chosen = links if (a.action == 'blind' and getattr(a, 'all', False)) else _draw_sample(links, a.seed)
    if a.action == 'sample':
        out_rows = chosen
    else:
        sayings = {d['id']: d for _, d in rows['sayings'] if isinstance(d, dict) and d.get('id')}
        passes_dir = os.path.join(root, os.path.relpath(PASSES, ROOT))
        for other in store_passes(passes_dir):
            if os.path.abspath(other) == os.path.abspath(fdir):
                continue
            for _, d in gather(other, Report())['sayings']:
                if isinstance(d, dict) and d.get('id'):
                    sayings.setdefault(d['id'], d)
        s_fields = ('id', 'text', 'lang', 'script', 'scheme', 'system', 'work', 'locator', 'period', 'basis', 'withheld', 'renderings', 'note')
        out_rows = []
        pname = pass_id(fdir)
        for d in chosen:
            s = sayings.get(d.get('saying')) or {}
            wid = d.get('wisdom') if isinstance(d.get('wisdom'), str) else None
            out_rows.append({
                'pass': pname,
                'saying_id': d.get('saying'),
                'wisdom': wid,
                'saying': {k: s.get(k) for k in s_fields},
                'record': packet_record(wid, root) if wid else None,
            })
    lines = [json.dumps(x, ensure_ascii=False) for x in out_rows]
    if a.out:
        os.makedirs(os.path.dirname(os.path.abspath(a.out)), exist_ok=True)
        with open(a.out, 'w', encoding='utf-8') as fh:
            fh.write('\n'.join(lines) + ('\n' if lines else ''))
        print(f'{pass_id(fdir)}: {len(links)} links, {len(out_rows)} written to {a.out}')
    else:
        for line in lines:
            print(line)
    return 0


def cmd_land(argv, default_root=ROOT):
    ap = argparse.ArgumentParser(prog='wisdom.py land', description='Validate a draft pass, move it into passes/<read-id>/, and rebuild pages.')
    ap.add_argument('draft', help='path to draft folder')
    ap.add_argument('read_id', help='target pass id r-<row>-<slug>')
    ap.add_argument('--repo', default=default_root)
    ap.add_argument('--registry', default=None)
    ap.add_argument('--skip-pages', action='store_true')
    a = ap.parse_args(argv)
    if not READ_ID.match(a.read_id):
        print(f'ERROR invalid read id: {a.read_id}', file=sys.stderr)
        return 1
    root = a.repo or default_root
    draft = os.path.abspath(a.draft)
    read_path = os.path.join(draft, 'read.json')
    if not os.path.isdir(draft) or not os.path.isfile(read_path):
        print(f'ERROR draft folder needs read.json: {draft}', file=sys.stderr)
        return 1
    passes_dir = os.path.join(root, os.path.relpath(PASSES, ROOT))
    dest = os.path.abspath(os.path.join(passes_dir, a.read_id))
    if os.path.exists(dest) and draft != dest:
        print(f'ERROR target pass already exists: {dest}', file=sys.stderr)
        return 1
    reg_path = a.registry or (os.path.join(root, os.path.relpath(REGISTRY, ROOT))
                             if os.path.isfile(os.path.join(root, os.path.relpath(REGISTRY, ROOT))) else REGISTRY)
    reg = load_registry(reg_path)
    rep = Report()
    others = [p for p in store_passes(passes_dir) if os.path.abspath(p) != draft]
    check_folders([draft], others, reg, root, rep)
    if rep.errors:
        for e in rep.errors:
            print('ERROR', e, file=sys.stderr)
        return 1
    meta = _json(read_path)
    if isinstance(meta, dict) and meta.get('id') != a.read_id:
        meta['id'] = a.read_id
        with open(read_path, 'w', encoding='utf-8') as fh:
            json.dump(meta, fh, ensure_ascii=False, indent=1)
            fh.write('\n')
    if draft != dest:
        os.makedirs(passes_dir, exist_ok=True)
        shutil.move(draft, dest)
    n_pages = 0
    if not a.skip_pages:
        pages_dir = os.path.join(root, os.path.relpath(PAGES, ROOT))
        store_dir = os.path.join(root, os.path.relpath(STORE, ROOT))
        conn = sqlite3.connect(':memory:')
        rows_by = check_folders(store_passes(passes_dir), [], reg, root, Report())
        index_tables(conn, rows_by, reg, record_ids(root) or set(), checks=second_reads(store_dir),
                     maps=load_maps(root), wisdoms=load_wisdoms(root), div_kinds=load_divergence_kinds(store_dir, reg),
                     frontier_triage=load_frontier_triage(store_dir, reg))
        n_pages = write_pages(pages_dir, conn, root)
    print(f'Landed {a.read_id} at {dest} ({n_pages} pages updated)')
    return 0


def cmd_frontier_audit(argv, default_root=ROOT):
    ap = argparse.ArgumentParser(prog='wisdom.py frontier-audit',
                                 description='Cross-check periphery-manifest / theorem records against wisdom/ open-mechanism queue.')
    ap.add_argument('--repo', default=default_root)
    ap.add_argument('--json', action='store_true')
    a = ap.parse_args(argv)
    root = os.path.abspath(a.repo or default_root)
    conn = sqlite3.connect(':memory:')
    try:
        index_store(conn, root=root)
        div_counts = dict(conn.execute(
            "SELECT COALESCE(divergence_kind, 'unclassified'), COUNT(*) FROM wisdom_link WHERE relation = 'divergence' GROUP BY 1"
        ).fetchall())
        dyn_triage = dict(conn.execute(
            "SELECT COALESCE(t.kind, 'untriaged'), COUNT(*) "
            "FROM wisdom_link l LEFT JOIN wisdom_frontier_triage t "
            "ON t.saying = l.saying AND t.wisdom = COALESCE(l.wisdom, '') AND t.triage_type = 'dynamics' "
            "WHERE l.relation = 'divergence' AND l.divergence_kind IN ('unproved-dynamics', 'mixed') GROUP BY 1"
        ).fetchall())
        nc_triage = dict(conn.execute(
            "SELECT COALESCE(t.kind, 'untriaged'), COUNT(*) "
            "FROM wisdom_link l LEFT JOIN wisdom_frontier_triage t "
            "ON t.saying = l.saying AND t.wisdom = '' AND t.triage_type = 'no-counterpart' "
            "WHERE l.relation = 'no-counterpart' GROUP BY 1"
        ).fetchall())
        partial_maps = [r for r, in conn.execute("SELECT record FROM wisdom_map WHERE partial_en IS NOT NULL ORDER BY record").fetchall()]
        recheck_count = 0
        passes_dir = os.path.join(root, os.path.relpath(PASSES, ROOT))
        for pdir in store_passes(passes_dir):
            rp = os.path.join(pdir, 'read.json')
            if os.path.isfile(rp):
                recheck_count += len(_json(rp).get('recheck') or [])

        # Records referenced anywhere in wisdom/
        linked_recs = {r for r, in conn.execute("SELECT DISTINCT wisdom FROM wisdom_link WHERE is_record = 1").fetchall()}
        linked_recs |= {r for r, in conn.execute("SELECT DISTINCT record FROM wisdom_link_case").fetchall()}
        linked_recs |= {r for r, in conn.execute("SELECT DISTINCT record FROM wisdom_node_case").fetchall()}
        linked_recs |= {r for r, in conn.execute("SELECT DISTINCT record FROM wisdom_crosswalk_target WHERE record IS NOT NULL").fetchall()}
        linked_recs |= {r for r, in conn.execute("SELECT DISTINCT record FROM wisdom_map").fetchall()}

        # Check all theorem records vs wisdom references & periphery manifest
        rec_dir = os.path.join(root, 'theories', 'becoming', 'results', 'records')
        all_recs = {}
        unlinked_recent = []
        if os.path.isdir(rec_dir):
            for fname in sorted(os.listdir(rec_dir)):
                if not fname.endswith('.json'):
                    continue
                rid = fname[:-5]
                d = _json(os.path.join(rec_dir, fname))
                all_recs[rid] = d
                if d.get('kind') == 'theorem' and d.get('status') in ('recorded-checked', 'recorded') and rid not in linked_recs:
                    rev = str(d.get('reviewed_at_utc') or '')
                    if rev.startswith('2026-12'):
                        unlinked_recent.append(rid)

        manifest_path = os.path.join(root, 'experiments', 'integrated-correction', 'general-framework', 'generative-basis', 'lean', 'periphery-manifest.json')
        unrecorded_active_pkgs = []
        if os.path.isfile(manifest_path):
            m = _json(manifest_path)
            mods = m.get('modules', []) if isinstance(m, dict) else []
            ref_texts = ' '.join(
                json.dumps(r.get('references', []), ensure_ascii=False) + ' ' + str(r.get('canonical_source', ''))
                for r in all_recs.values()
            )
            for mod in mods:
                if not isinstance(mod, dict):
                    continue
                role = str(mod.get('role', ''))
                if 'compat' in role or 'archived' in role:
                    continue
                src = str(mod.get('source', ''))
                if src and src not in ref_texts:
                    unrecorded_active_pkgs.append(mod.get('module'))

        dedup = _dedup_open_frontier(conn)
        payload = {
            'divergence_kinds': div_counts,
            'open_dynamics_triage': dyn_triage,
            'no_counterpart_triage': nc_triage,
            'saying_level_dedup': dedup,
            'partial_maps': partial_maps,
            'recheck_items': recheck_count,
            'unlinked_dec_2026_theorem_records': unlinked_recent,
            'unrecorded_active_periphery_modules': unrecorded_active_pkgs,
        }
        if a.json:
            print(json.dumps(payload, ensure_ascii=False, indent=2))
        else:
            print('=== Wisdom Frontier Audit ===')
            print('divergence_kinds:', div_counts)
            print('open_dynamics_triage:', dyn_triage)
            print('no_counterpart_triage:', nc_triage)
            print('saying_level_dedup:', dedup)
            print('partial_maps:', len(partial_maps), partial_maps)
            print('recheck_items:', recheck_count)
            print('unlinked_dec_2026_theorem_records:', len(unlinked_recent), unlinked_recent[:15])
            print('unrecorded_active_periphery_modules:', len(unrecorded_active_pkgs), unrecorded_active_pkgs[:15])
    finally:
        conn.close()
    return 0


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    if argv and argv[0] == 'new':
        return cmd_new(argv[1:])
    if argv and argv[0] == 'find':
        return cmd_find(argv[1:])
    if argv and argv[0] == 'second-read':
        return cmd_second_read(argv[1:])
    if argv and argv[0] == 'land':
        return cmd_land(argv[1:])
    if argv and argv[0] == 'frontier-audit':
        return cmd_frontier_audit(argv[1:])
    if not argv or argv[0] not in ('check', 'pages', 'index'):
        argv = ['check'] + argv          # the study folder's old form: validate_sayings.py <folder> [--with ...]
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('command', choices=('check', 'pages', 'index'))
    ap.add_argument('folders', nargs='*', help='pass folders or row drafts; default: every pass in the store')
    ap.add_argument('--registry', default=REGISTRY)
    ap.add_argument('--repo', default=None)
    ap.add_argument('--quiet', action='store_true')
    ap.add_argument('--with', dest='others', action='append', default=None,
                    help='other folders whose sayings and terms links may cite (repeatable); default: every pass in the store')
    ap.add_argument('--out', help='pages: the folder to write into')
    ap.add_argument('--db', help='index: the SQLite file to write')
    a = ap.parse_args(argv)
    reg = load_registry(a.registry)
    root = a.repo or ROOT
    folders = a.folders or store_passes()
    others = a.others if a.others is not None else store_passes()
    rep = Report()
    rows_by = check_folders(folders, others, reg, root, rep)
    if not rep.errors and a.command in ('pages', 'index'):
        target = a.db if a.command == 'index' else ':memory:'
        if a.command == 'index' and not a.db:
            ap.error('index needs --db')
        if target != ':memory:' and os.path.exists(target):
            os.remove(target)
        conn = sqlite3.connect(target)
        store_dir = os.path.join(root, os.path.relpath(STORE, ROOT))
        index_tables(conn, rows_by, reg, record_ids(root) or set(), maps=load_maps(root), wisdoms=load_wisdoms(root),
                     div_kinds=load_divergence_kinds(store_dir, reg), frontier_triage=load_frontier_triage(store_dir, reg))
        if a.command == 'pages':
            if not a.out and not a.folders and not a.repo and a.registry == REGISTRY:
                a.out = PAGES
            if not a.out:
                ap.error('pages needs --out')
            n = write_pages(a.out, conn, root)
            print(f'{n} pages written to {a.out}')
        else:
            print(f'index written to {a.db}')
    elif not rep.errors and not a.folders and os.path.isdir(os.path.join(root, os.path.relpath(PAGES, ROOT))):
        conn = sqlite3.connect(':memory:')       # the committed pages must be what the store writes now
        store_dir = os.path.join(root, os.path.relpath(STORE, ROOT))
        index_tables(conn, rows_by, reg, record_ids(root) or set(), maps=load_maps(root), wisdoms=load_wisdoms(root),
                     div_kinds=load_divergence_kinds(store_dir, reg), frontier_triage=load_frontier_triage(store_dir, reg))
        stale = pages_behind(conn, os.path.join(root, os.path.relpath(PAGES, ROOT)), root)
        if stale:
            rep.err(os.path.relpath(PAGES, ROOT), f'{len(stale)} pages are behind the store (e.g. {", ".join(stale[:3])}): '
                    f'run python3 -B tools/research/wisdom.py pages --out {os.path.relpath(PAGES, ROOT)}')
    allrows = {k: [r for rows in rows_by.values() for r in rows[k]] for k in ('sayings', 'links', 'terms')}
    langs = collections.Counter(d.get('lang') for _, d in allrows['sayings'] if isinstance(d, dict))
    systems = collections.Counter(str(d.get('system', '')).split('/')[0] for _, d in allrows['sayings'] if isinstance(d, dict))
    print(f'{len(rows_by)} passes: sayings {len(allrows["sayings"])}, links {len(allrows["links"])}, terms {len(allrows["terms"])}; '
          f'{len(langs)} languages, {len(systems)} system roots; errors {len(rep.errors)}, warnings {sum(rep.warnings.values())}')
    if not a.quiet:
        for e in rep.errors[:60]:
            print('ERROR', e)
        if len(rep.errors) > 60:
            print(f'... {len(rep.errors) - 60} more errors')
        for k, n in rep.warnings.most_common():
            print(f'warn  {n:5d}  {k}   e.g. {"; ".join(rep.examples[k])}')
    return 1 if rep.errors else 0


if __name__ == '__main__':
    sys.exit(main())
