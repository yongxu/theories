import json, re, collections, os, sys
sys.path.insert(0, os.path.dirname(__file__))
from scan import binder_names, IDENT, strip_comments, ROOT
OUT = os.path.dirname(os.path.abspath(__file__))
R = json.load(open(os.path.join(OUT, 'thms.json')))
V = json.load(open('/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/becoming-verification.json'))
KERN = set(V['kernel_modules'])
PU = '/Users/ren/theories/theories/becoming/results/atlas/proof-uses/'
uses = {}
for f in os.listdir(PU):
    if not f.endswith('.jsonl'): continue
    mod = f[:-6]
    for l in open(PU + f):
        d = json.loads(l); uses.setdefault(mod, {})[d['name']] = d['uses']
allthm = {n for m in uses.values() for n in m}
usedby = collections.Counter(u for m in uses.values() for us in m.values() for u in us)

matched = 0
for r in R:
    mu = uses.get(r['mod'], {})
    n = r['name']
    cands = [k for k in mu if k == n or k.endswith('.' + n)]
    if len(cands) == 1:
        r['full'] = cands[0]; r['uses'] = mu[cands[0]]; matched += 1
    else:
        r['full'] = None; r['uses'] = None
print('matched to proof-uses', matched, 'of', len(R))

def tactic_body(p):
    p = p.strip()
    if p.startswith('by'):
        return p[2:].strip(), True
    return p, False

def kind(r):
    raw = r['proof_raw'].strip()
    body, isby = tactic_body(raw)
    lines = [l for l in body.split('\n') if l.strip()]
    one = ' '.join(body.split())
    u = r['uses']
    nu = len(u) if u is not None else None
    if one in ('rfl', 'Iff.rfl', 'trivial', 'id', 'Eq.refl _', '.refl', 'le_refl _', 'Nat.le_refl _') or one == 'rfl' and isby:
        return 'rfl/defeq'
    if isby and re.fullmatch(r'(decide|native_decide)', one):
        return 'decide'
    if isby and len(lines) == 1 and ';' not in one and '<;>' not in one and re.match(r'(simp|simp_all|simpa|omega|norm_num|aesop|tauto|linarith|exact_mod_cast|trivial|contradiction|assumption|cases \w+ <;>)\b', one):
        return 'single closing tactic (simp/omega/...)'
    struct = re.search(r'\bfun\b|λ|⟨|\bhave\b|\bmatch\b|(^|\s)\||\binduction\b|\bcases\b|\brcases\b|\bobtain\b|\bintro\b|\bcalc\b|\blet\b|;|<;>|\bshow\b', one)
    if nu == 1 and not struct and len(one) < 250:
        return 'bare application of one lemma (alias)'
    if nu == 0 and not struct and len(one) < 250:
        return 'one term, no project lemma (core/def unfolding)'
    if one.startswith('⟨') and len(lines) <= 2:
        return 'anonymous constructor (<=2 lines)'
    if len(lines) <= 1:
        return 'other one-liner'
    if len(lines) <= 3:
        return 'short (2-3 lines)'
    if len(lines) <= 10:
        return 'medium (4-10)'
    if len(lines) <= 30:
        return 'long (11-30)'
    return 'very long (>30)'

for r in R:
    body, isby = tactic_body(r['proof_raw'].strip())
    r['tlines'] = len([l for l in body.split('\n') if l.strip()])
    r['k'] = kind(r)
    r['usedby'] = usedby.get(r['full'], 0) if r['full'] else None

EXT = [r for r in R if r['mod'] not in KERN]
n = len(EXT)
c = collections.Counter(r['k'] for r in EXT)
for k, v in c.most_common(): print(f'{v:6d} {100*v/n:5.1f}%  {k}')
b = collections.Counter()
for r in EXT:
    t = r['tlines']; b['<=1'] += t <= 1; b['<=3'] += t <= 3; b['<=10'] += t <= 10; b['>30'] += t > 30
print('(a) tactic-lines (lone `by` dropped) ext', {k: (v, round(100 * v / n, 1)) for k, v in b.items()})
# uses distribution
nu = collections.Counter(min(len(r['uses']), 5) if r['uses'] is not None else -1 for r in EXT)
print('project-lemma uses per proof', sorted(nu.items()))
# leaf-and-short: used by nothing and short proof
z = [r for r in EXT if r['usedby'] == 0]
print('used by no theorem (ext, matched)', len(z))
json.dump([{k: r[k] for k in ('mod', 'file', 'line', 'name', 'full', 'stmt', 'tlines', 'k', 'usedby')} | {'nuses': len(r['uses']) if r['uses'] is not None else None} for r in R], open(os.path.join(OUT, 'thms_k.json'), 'w'))
aliases = [r for r in EXT if r['k'].startswith('bare')]
import random; random.seed(1)
for r in random.sample(aliases, 8): print('ALIAS', r['file'], r['line'], r['name'], '|', r['stmt'][:120], '||', r['proof'][:120])
