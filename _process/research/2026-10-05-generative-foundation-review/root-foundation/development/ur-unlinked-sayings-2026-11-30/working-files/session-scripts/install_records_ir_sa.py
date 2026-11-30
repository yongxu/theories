#!/usr/bin/env python3
"""Install rows IR's and SA's records and home sentences on the train's branch, from their drafts."""
import datetime
import hashlib
import json
import os
import re
import sys

ROOT = os.getcwd()
B = 'experiments/integrated-correction/general-framework/generative-basis/lean/becoming/'
RECEIPT = B + 'becoming-verification.json'
DEV = '_process/research/2026-10-05-generative-foundation-review/root-foundation/development/'
RID = '20261130T185202.384948Z'
receipt = json.load(open(RECEIPT))
assert receipt['utc'] == RID and receipt['status'] == 'passed', receipt['utc']
receipt_sha = hashlib.sha256(open(RECEIPT, 'rb').read()).hexdigest()
now = datetime.datetime.now(datetime.timezone.utc).replace(microsecond=0).isoformat()


def module_entry(mod):
    m = [x for x in receipt['modules'] if x['module'] == mod]
    assert len(m) == 1, mod
    return m[0]


def names(mod):
    out = []
    for d in module_entry(mod)['declarations']:
        out.append(d['name'] if isinstance(d, dict) else d)
    return sorted(out)


def sha(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()


def binding(mod, src):
    return {'source': src, 'receipt': RECEIPT, 'sha256_pointer': f'/source_sha256/{mod}', 'success_pointer': '/status', 'success_value': 'passed'}


def load_draft(folder):
    t = open(os.path.join(DEV, folder, 'RECORD-draft.txt'), encoding='utf-8').read()
    i = t.index('\n{') + 1
    obj, end = json.JSONDecoder().raw_decode(t[i:])
    return obj, t


def no_marks(o, where=''):
    s = json.dumps(o, ensure_ascii=False)
    left = re.findall(r'<INSTALLER[^>]*>|<COORDINATOR[^>]*>', s)
    assert not left, (where, left)


def install(folder, mod, extra_proofs=()):
    d, _ = load_draft(folder)
    src = B + 'Becoming/' + mod.split('.')[-1] + '.lean'
    assert sha(src) == receipt['source_sha256'][mod], 'the source is not the one the receipt checked'
    decls = names(mod)
    e = module_entry(mod)
    d['reviewed_at_utc'] = now
    d['canonical_source'] = src
    refs = [{'path': src, 'role': 'proof', 'declarations': decls, 'sha256': sha(src)}]
    binds = [binding(mod, src)]
    for xmod, xdecls in extra_proofs:
        xsrc = B + 'Becoming/' + '/'.join(xmod.split('.')[1:]) + '.lean'
        have = set(names(xmod))
        for n in xdecls:
            assert n in have, (xmod, n)
        refs.append({'path': xsrc, 'role': 'proof', 'declarations': list(xdecls), 'sha256': sha(xsrc)})
        binds.append(binding(xmod, xsrc))
    for name in ('INSTALL.md', 'DESIGN.md'):
        p = os.path.join(DEV, folder, name)
        refs.append({'path': p, 'role': 'review' if name == 'INSTALL.md' else 'integration', 'sha256': sha(p), 'declarations': []})
    refs.append({'path': RECEIPT, 'role': 'receipt', 'sha256': receipt_sha, 'declarations': []})
    d['references'] = refs
    d['proof_bindings'] = binds
    return d, decls, e


def fill(text, repl):
    for k, v in repl.items():
        text = text.replace(k, v)
    return text


out = {}
# ---- row IR
d, decls, e = install('ir-relational-identity-2026-11-30', 'Becoming.RelationalIdentity')
print('IR', len(decls), 'declarations in the receipt;', e.get('theorems') if not isinstance(e.get('theorems'), list) else len(e['theorems']), 'theorems')
vs = d['validation_scope']
for lang, word in (('en', f'receipt {RID}'), ('zh', f'回执 {RID}')):
    vs[lang] = re.sub(r'<INSTALLER[^>]*>', word, vs[lang])
out['continuations-within-a-symmetry-orbit'] = d
# ---- row SA
d, decls, e = install('sa-left-of-renewal-2026-11-30', 'Becoming.LeftOfRenewal')
print('SA', len(decls), 'declarations in the receipt')
vs = d['validation_scope']
vs['en'] = re.sub(r'<INSTALLER[^>]*>', f'Machine-checked by the consolidated checker in train TR-30L (receipt {RID}), every axiom report empty', vs['en'])
vs['zh'] = re.sub(r'<INSTALLER[^>]*>', f'列车 TR-30L 中由合并检查器实查（回执 {RID}），每个公理报告为空', vs['zh'])
out['what-demand-leaves-of-renewal'] = d

for rid, d in out.items():
    assert d['id'] == rid, (d['id'], rid)
    no_marks(d, rid)
    # every declaration a law names is in the receipt's list for its module
    listed = set(n for r in d['references'] for n in r.get('declarations') or [])
    for law in d['laws']:
        for n in law.get('declarations') or []:
            if n not in listed:
                print('  NOTE', rid, 'law names a declaration not in the references:', n)
    for dep in d.get('dependencies') or []:
        did = dep['id'] if isinstance(dep, dict) else dep
        assert os.path.isfile(f'theories/becoming/results/records/{did}.json'), did
    p = f'theories/becoming/results/records/{rid}.json'
    assert not os.path.exists(p), p
    json.dump(d, open(p, 'w', encoding='utf-8'), ensure_ascii=False, indent=2)
    open(p, 'a').write('\n')
    print('wrote', p, 'keys', len(d))
