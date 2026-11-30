#!/usr/bin/env python3
"""Row MP9: apply edits-linear.json (beside this script) to a checkout, on top of row MP8's edits.
Every old value is asserted to occur exactly once (or to be equal, for whole fields); nothing is
written unless all assertions hold and --write is given.

usage: apply_edits_linear.py CHECKOUT [--write] [--only home0|home1|scope|record ...]

home0 and scope are already in row MP9's payload commit; home1 (a link to the necessity record's
chapter paragraph) and record go with the install. Apply row MP8's record edit first
(mp8-finite-witness-2026-12-01/apply_edits.py CHECKOUT --only record --write).
The record's source sha256 pins are not touched: the train re-points source and receipt together.
"""
import json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
E_PATH = os.path.join(HERE, 'edits-linear.json')
if not os.path.exists(E_PATH):
    E_PATH = os.path.join(HERE, 'drafts', 'edits-linear.json')
E = json.load(open(E_PATH, encoding='utf-8'))
argv = sys.argv[1:]
write = '--write' in argv
only = set()
if '--only' in argv:
    only = set(argv[argv.index('--only') + 1:]) - {'--write'}
root = [a for a in argv if not a.startswith('--') and a not in only][0]
out, problems = {}, []


def text(path):
    if path not in out:
        out[path] = open(os.path.join(root, path), encoding='utf-8').read()
    return out[path]


def once(path, old, new, what):
    s = text(path)
    if s.count(old) != 1:
        problems.append(f'{what}: old value occurs {s.count(old)} times in {path}')
        return
    out[path] = s.replace(old, new)


def want(part):
    return not only or part in only


if want('home0'):
    h = E['home'][0]
    once(h['file'], h['old'], h['new'], 'home0')
if want('home1'):
    h = E['home'][1]
    once(h['file'], h['old'], h['new'], 'home1')
if want('scope'):
    c = E['scope_linear']
    once(c['file'], c['old'], c['new'], 'scope')
if want('record'):
    R = E['record']
    path = f"theories/becoming/results/records/{R['id']}.json"
    raw = open(os.path.join(root, path), encoding='utf-8').read()
    d = json.loads(raw)
    st = d['statement']['en']
    for i, r in enumerate(R['statement_replacements']):
        if st.count(r['old']) != 1:
            problems.append(f"statement {i + 1}: old value occurs {st.count(r['old'])} times")
        st = st.replace(r['old'], r['new'])
    d['statement']['en'] = st
    bound = {n for law in d['laws'] for n in law.get('declarations', [])}
    for law in R['laws_append']:
        dup = [n for n in law['declarations'] if n in bound]
        if dup:
            problems.append(f'law: already bound: {dup}')
        d['laws'].append(law)
    for h in R['hypotheses_replace']:
        hits = [x for x in d['hypotheses'] if x['en'] == h['old']]
        if len(hits) != 1:
            problems.append(f"hypotheses: {len(hits)} items equal to the old value")
        for x in hits:
            x['en'] = h['new']
    for gone in R['does_not_show_remove']:
        hits = [x for x in d['does_not_show'] if x['en'] == gone]
        if len(hits) != 1:
            problems.append(f'does_not_show: {len(hits)} items equal to {gone[:50]!r}')
        d['does_not_show'] = [x for x in d['does_not_show'] if x['en'] != gone]
    d['does_not_show'].extend(R['does_not_show_append'])
    if d['next_delta']['en'] != R['next_delta']['old']:
        problems.append('next_delta: the old value is not the field as it stands')
    d['next_delta']['en'] = R['next_delta']['new']
    vs = d['validation_scope']['en']
    for i, r in enumerate(R['validation_scope_replacements']):
        if vs.count(r['old']) != 1:
            problems.append(f"validation_scope {i + 1}: old value occurs {vs.count(r['old'])} times")
        vs = vs.replace(r['old'], r['new'])
    d['validation_scope']['en'] = vs
    refs = [x for x in d['references'] if x.get('role') == 'proof' and x['path'].endswith('LinearInternalModel.lean')]
    if len(refs) != 1:
        problems.append(f'references: {len(refs)} proof references to LinearInternalModel.lean')
    else:
        dup = [n for n in R['references_declarations_append'] if n in refs[0]['declarations']]
        if dup:
            problems.append(f'references: already listed: {dup}')
        refs[0]['declarations'].extend(R['references_declarations_append'])
    for a in R['aliases_append']:
        if a in d['aliases']:
            problems.append(f'aliases: already there: {a}')
        d['aliases'].append(a)
    have = {x['id'] for x in d.get('related', [])}
    for x in R['related_append']:
        if x['id'] in have:
            problems.append(f"related: already there: {x['id']}")
        d.setdefault('related', []).append(x)
    d['history'].append(R['history_append'])
    indent = 2 if raw.startswith('{\n  "') else 1
    out[path] = json.dumps(d, ensure_ascii=False, indent=indent) + ('\n' if raw.endswith('\n') else '')

if problems:
    print('NOT APPLIED:')
    for p in problems:
        print('  -', p)
    sys.exit(1)
for path, s in out.items():
    print(('wrote ' if write else 'would write ') + path)
    if write:
        with open(os.path.join(root, path), 'w', encoding='utf-8') as f:
            f.write(s)
