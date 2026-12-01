import json, re, collections, os, sys
sys.path.insert(0, os.path.dirname(__file__))
from scan import binder_names, alpha, IDENT, strip_comments, ROOT
OUT = os.path.dirname(os.path.abspath(__file__))
R = json.load(open(os.path.join(OUT, 'thms.json')))
M = json.load(open(os.path.join(OUT, 'mods.json')))
V = json.load(open('/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/becoming-verification.json'))
KERN = set(V['kernel_modules'])
private = sum(1 for r in R if False)
EXT = [r for r in R if r['mod'] not in KERN]
print('all', len(R), 'ext', len(EXT), 'kernel', len(R) - len(EXT))

# variable names per file
varnames = {}
for m in M:
    t = strip_comments(open(os.path.join(ROOT, m['file']), encoding='utf-8').read())
    names = set()
    for vm in re.finditer(r'^variable\b(.*?)(?=^\S)', t, re.S | re.M):
        names |= set(binder_names(vm.group(1)))
    varnames[m['file']] = names

thm_short = collections.Counter(r['name'].split('.')[-1] for r in R)
thm_full = set(r['name'] for r in R)
short_set = set(thm_short)

def pl_bucket(rs):
    n = len(rs)
    c = collections.Counter()
    for r in rs:
        p = r['plen']
        c['<=1'] += p <= 1; c['<=3'] += p <= 3; c['<=10'] += p <= 10; c['>30'] += p > 30; c['11-30'] += 10 < p <= 30
    return {k: (v, round(100 * v / n, 1)) for k, v in c.items()}

print('(a) proof length ext', pl_bucket(EXT))
print('(a) proof length all', pl_bucket(R))
import statistics
print('median plen ext', statistics.median(r['plen'] for r in EXT), 'mean', round(statistics.mean(r['plen'] for r in EXT), 2))

CLOSERS = re.compile(r'^by\s+(rfl|decide|native_decide|trivial|simp|simp_all|simpa|omega|norm_num|exact|aesop|linarith|tauto|exact_mod_cast|cases|constructor|intro|apply|refine)\b')
def proof_kind(r):
    p = r['proof'].strip()
    if not p: return 'unparsed'
    if r['plen'] > 1:
        return 'multi'
    if p in ('rfl', 'Iff.rfl', 'by rfl', 'trivial', 'by trivial', 'id', 'Eq.refl _'): return 'rfl'
    if re.match(r'^by\s+(decide|native_decide)\s*$', p): return 'decide'
    if re.match(r'^by\s+(simp|simp_all|norm_num|simpa|aesop|omega|tauto|linarith)\b', p):
        if ';' in p or '<;>' in p: return 'tactic-combo'
        return 'by ' + re.match(r'^by\s+(\w+)', p).group(1)
    q = re.sub(r'^by\s+exact\s+', '', p)
    if q.startswith('⟨'): return 'anon-constructor'
    if q.startswith('fun ') or q.startswith('λ'): return 'fun-term'
    toks = IDENT.findall(q)
    if toks:
        head = toks[0]
        hs = head.split('.')[-1]
        if (hs in short_set or head in thm_full) and not any(t.split('.')[-1] in short_set for t in toks[1:]) and q.split()[0] == head:
            return 'alias-one-lemma'
        if q.split()[0] == head and (hs in short_set or head in thm_full):
            return 'one-line-lemma-combo'
    if p.startswith('by '): return 'by-other-1line'
    return 'term-other-1line'

kinds = collections.Counter()
for r in R:
    r['pk'] = proof_kind(r)
for r in EXT: kinds[r['pk']] += 1
print('(b) proof kinds ext', {k: (v, round(100 * v / len(EXT), 1)) for k, v in kinds.most_common()})

# (c) closed statements
def closed(r):
    s = r['stmt']
    # statement: binders before top-level ':' then type
    if binder_names(s): return False
    if re.search(r'[∀∃]|fun |λ', s): return False
    vn = varnames.get(r['file'], set())
    if any(t in vn for t in IDENT.findall(s)): return False
    return True
cl = [r for r in EXT if closed(r)]
cl2 = [r for r in cl if r['pk'] in ('decide', 'rfl', 'by simp', 'by norm_num', 'anon-constructor', 'by omega') or 'decide' in r['proof']]
ex_only = [r for r in EXT if not binder_names(r['stmt']) and not re.search(r'∀|fun |λ', r['stmt']) and '∃' in r['stmt'] and not any(t in varnames.get(r['file'], set()) for t in IDENT.findall(r['stmt']))]
dec_any = [r for r in EXT if re.search(r'\b(decide|native_decide)\b', r['proof'])]
print('(c) closed stmt (no binders/∀/∃/fun, no section variables)', len(cl), round(100 * len(cl) / len(EXT), 1))
print('(c) closed & proved by decide/rfl/simp/⟨⟩', len(cl2))
print('(c) closed but existential', len(ex_only))
print('(c) any proof using decide/native_decide', len(dec_any))
nd = [r for r in EXT if 'native_decide' in r['proof']]
print('native_decide', len(nd))

# (d) duplicates
def norm(r):
    s = r['stmt']
    s = re.sub(r'^\s*', '', s)
    return s
fam = collections.defaultdict(list)
for r in R:
    if len(r['stmt']) < 8: continue
    fam[norm(r)].append(r)
ex = {k: v for k, v in fam.items() if len(v) > 1}
print('(d) exact dup families', len(ex), 'theorems in them', sum(len(v) for v in ex.values()), 'redundant', sum(len(v) - 1 for v in ex.values()))
famA = collections.defaultdict(list)
for r in R:
    if len(r['stmt']) < 8: continue
    famA[alpha(norm(r))].append(r)
exA = {k: v for k, v in famA.items() if len(v) > 1}
print('(d) alpha dup families', len(exA), 'theorems', sum(len(v) for v in exA.values()), 'redundant', sum(len(v) - 1 for v in exA.values()))
# cross-module
xm = {k: v for k, v in exA.items() if len(set(x['mod'] for x in v)) > 1}
print('(d) alpha dup families spanning >1 module', len(xm), 'theorems', sum(len(v) for v in xm.values()))
# exclude trivially short statements
big = sorted(exA.items(), key=lambda kv: (-len(kv[1]), -len(kv[0])))
out = []
for k, v in big[:40]:
    out.append(dict(n=len(v), stmt=k[:220], where=[(x['file'], x['line'], x['name']) for x in v[:8]]))
json.dump(out, open(os.path.join(OUT, 'dups.json'), 'w'), ensure_ascii=False, indent=1)
# largest by statement length (substantive) with >=2
bigL = sorted([kv for kv in exA.items() if len(kv[0]) > 80], key=lambda kv: (-len(kv[1]), -len(kv[0])))
out2 = [dict(n=len(v), stmt=k[:300], where=[(x['file'], x['line'], x['name']) for x in v[:8]]) for k, v in bigL[:40]]
json.dump(out2, open(os.path.join(OUT, 'dups_long.json'), 'w'), ensure_ascii=False, indent=1)
print('alpha dup with stmt>80 chars: families', len([1 for k, v in exA.items() if len(k) > 80]), 'thms', sum(len(v) for k, v in exA.items() if len(k) > 80))

# same name in multiple modules
nm = collections.defaultdict(list)
for r in R: nm[r['name'].split('.')[-1]].append(r['mod'])
print('short names used in >1 module', sum(1 for k, v in nm.items() if len(set(v)) > 1))

# (e)
ME = [m for m in M if m['mod'] not in KERN]
nodoc = [m['mod'] for m in ME if not m['moddoc']]
print('(e) modules', len(ME), 'no module docstring', len(nodoc), nodoc[:30])
dr = sorted(m['doc_ratio'] for m in ME)
print('doc ratio quartiles', [round(dr[int(q * (len(dr) - 1))], 2) for q in (0, .25, .5, .75, 1)])
print('total lines ext', sum(m['lines'] for m in ME), 'doc lines', sum(m['doc_lines'] for m in ME))
json.dump(ME, open(os.path.join(OUT, 'mods_ext.json'), 'w'))
json.dump([{k: r[k] for k in ('mod', 'file', 'line', 'name', 'stmt', 'plen', 'pk')} for r in R], open(os.path.join(OUT, 'thms_k.json'), 'w'))
# per-module proof kind table
pm = collections.defaultdict(collections.Counter)
for r in EXT:
    pm[r['mod']][r['pk']] += 1
    pm[r['mod']]['closed'] += closed(r)
json.dump(pm, open(os.path.join(OUT, 'permod_pk.json'), 'w'))
