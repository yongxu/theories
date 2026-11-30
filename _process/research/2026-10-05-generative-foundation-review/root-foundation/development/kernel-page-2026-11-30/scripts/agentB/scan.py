import re, os, json, collections, sys
ROOT = '/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming'
OUT = os.path.dirname(os.path.abspath(__file__))

files = []
for dp, dn, fn in os.walk(ROOT):
    for f in fn:
        if f.endswith('.lean'):
            files.append(os.path.join(dp, f))
files.sort()

DECL_START = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|partial|unsafe)\s+)*(theorem|lemma|def|abbrev|structure|inductive|instance|class|example|opaque|axiom)\b')
TOP_BREAK = re.compile(r'^(?:@\[|/--|/-!|end\b|namespace\b|section\b|#|open\b|variable\b|universe\b|set_option\b|attribute\b|(?:private|protected|noncomputable|nonrec|partial|unsafe)\s|theorem\b|lemma\b|def\b|abbrev\b|structure\b|inductive\b|instance\b|class\b|example\b|opaque\b|axiom\b|mutual\b|macro\b|syntax\b|notation\b|infix|scoped\b|local\b|deriving\b|initialize\b|elab\b)')

def strip_comments(text):
    # remove block comments (nested) and line comments, keep newlines
    out = []; i = 0; depth = 0; n = len(text)
    while i < n:
        if text.startswith('/-', i):
            depth += 1; i += 2; continue
        if depth and text.startswith('-/', i):
            depth -= 1; i += 2; continue
        if depth:
            if text[i] == '\n': out.append('\n')
            i += 1; continue
        if text.startswith('--', i):
            j = text.find('\n', i)
            if j < 0: j = n
            i = j; continue
        out.append(text[i]); i += 1
    return ''.join(out)

def split_stmt(body):
    """body: text after the name. return (statement, proof) splitting at first ':=' or ' where' / '|' at depth 0."""
    depth = 0; i = 0; n = len(body)
    while i < n:
        c = body[i]
        if c in '([{⟨': depth += 1
        elif c in ')]}⟩': depth -= 1
        elif depth <= 0:
            if body.startswith(':=', i):
                return body[:i], body[i+2:]
            if re.match(r'\swhere\b', body[i:i+7]) :
                return body[:i], body[i:]
            if c == '\n' and re.match(r'\n\s*\|', body[i:i+50]):
                return body[:i], body[i:]
        i += 1
    return body, ''

ws = re.compile(r'\s+')
IDENT = re.compile(r"[A-Za-z_α-ωΑ-Ω][A-Za-z0-9_'.₀-₉α-ωΑ-Ω!?]*")

def binder_names(stmt):
    names = []
    for m in re.finditer(r'[\(\{\[⦃]\s*([^:\(\)\{\}\[\]⦃⦄]+?)\s*:', stmt):
        for t in m.group(1).split():
            if IDENT.fullmatch(t): names.append(t)
    for m in re.finditer(r'(?:∀|∃|∃!|fun|λ)\s+([^,:=]+?)\s*(?:,|:|=>|↦)', stmt):
        for t in re.split(r'[\s\(\)\{\}]+', m.group(1)):
            if t and IDENT.fullmatch(t): names.append(t)
    return names

def alpha(stmt):
    names = binder_names(stmt)
    mp = {}
    for nm in names:
        if nm not in mp and nm != '_': mp[nm] = 'v%d' % len(mp)
    return IDENT.sub(lambda m: mp.get(m.group(0), m.group(0)), stmt)

recs = []; modstats = []
for path in files:
    rel = os.path.relpath(path, ROOT)
    mod = 'Becoming.' + rel[:-5].replace('/', '.')
    raw = open(path, encoding='utf-8').read()
    rawlines = raw.split('\n')
    # doc lines: lines inside /-- or /-! comments
    doc_lines = 0; in_doc = False; depth = 0
    for l in rawlines:
        s = l.strip()
        if not in_doc and (s.startswith('/--') or s.startswith('/-!')):
            in_doc = True
        if in_doc:
            doc_lines += 1
            if '-/' in s: in_doc = False
    has_moddoc = '/-!' in raw
    text = strip_comments(raw)
    lines = text.split('\n')
    # find decl starts
    starts = []
    for idx, l in enumerate(lines):
        m = DECL_START.match(l)
        if m: starts.append((idx, m.group(1)))
    breaks = [idx for idx, l in enumerate(lines) if TOP_BREAK.match(l)]
    # namespaces for full names (approx)
    nthm = ndef = 0
    bset = sorted(set(breaks))
    import bisect
    for k, (idx, kind) in enumerate(starts):
        if kind in ('theorem', 'lemma'):
            nthm += 1
        elif kind in ('def', 'abbrev', 'structure', 'inductive', 'class', 'instance', 'opaque'):
            ndef += 1
        if kind not in ('theorem', 'lemma'): continue
        j = bisect.bisect_right(bset, idx)
        end = bset[j] if j < len(bset) else len(lines)
        chunk = '\n'.join(lines[idx:end])
        m = re.match(r'^.*?\b(?:theorem|lemma)\s+(\S+)', chunk, re.S)
        name = m.group(1)
        body = chunk[m.end():]
        stmt, proof = split_stmt(body)
        stmt_n = ws.sub(' ', stmt).strip()
        proof_s = proof.strip()
        plines = [x for x in proof_s.split('\n') if x.strip()]
        # proof start on same line as := counts as first line
        recs.append(dict(mod=mod, file=rel, line=idx + 1, name=name, stmt=stmt_n,
                         proof=ws.sub(' ', proof_s), plen=len(plines), proof_raw=proof_s[:2000]))
    modstats.append(dict(mod=mod, file=rel, lines=len(rawlines), thms=nthm, defs=ndef,
                         doc_lines=doc_lines, doc_ratio=doc_lines / max(1, len(rawlines)), moddoc=has_moddoc))

json.dump(recs, open(os.path.join(OUT, 'thms.json'), 'w'))
json.dump(modstats, open(os.path.join(OUT, 'mods.json'), 'w'))
print(len(files), len(recs), sum(m['thms'] for m in modstats))
