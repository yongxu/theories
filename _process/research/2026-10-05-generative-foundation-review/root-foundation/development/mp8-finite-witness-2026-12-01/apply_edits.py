#!/usr/bin/env python3
"""Row MP8: apply edits.json (beside this script) to a checkout. Every old value is asserted to occur exactly once
(or to be equal, for whole fields); nothing is written unless all assertions hold and --write is given.

usage: apply_edits.py CHECKOUT [--write] [--only home|regions|record ...]

The record's source sha256 pins are not touched: the train re-points source and receipt together.
"""
import json, sys, os

HERE = os.path.dirname(os.path.abspath(__file__))
args = [a for a in sys.argv[1:] if not a.startswith('--')]
write = '--write' in sys.argv
only = set()
if '--only' in sys.argv:
    only = set(sys.argv[sys.argv.index('--only') + 1:]) - {'--write'}
    args = [a for a in args if a not in only]
root = args[0]
E_PATH = os.path.join(HERE, 'edits.json')
if not os.path.exists(E_PATH):
    E_PATH = os.path.join(HERE, 'drafts', 'edits.json')
E = json.load(open(E_PATH))
out = {}
problems = []


def text(path):
    if path not in out:
        out[path] = open(os.path.join(root, path), encoding='utf-8').read()
    return out[path]


def replace_once(path, old, new, what):
    s = text(path)
    n = s.count(old)
    if n != 1:
        problems.append(f'{what}: old value occurs {n} times in {path}')
        return
    out[path] = s.replace(old, new)


if not only or 'home' in only:
    for i, h in enumerate(E['home']):
        replace_once(h['file'], h['old'], h['new'], f'home {i + 1}')
if not only or 'regions' in only:
    r = E['regions']
    replace_once(r['file'], r['old'], r['new'], 'regions note')
if not only or 'record' in only:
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
    names = {n for law in d['laws'] for n in law.get('declarations', [])}
    for law in R['laws_append']:
        dup = [n for n in law['declarations'] if n in names]
        if dup:
            problems.append(f'law: declarations already bound: {dup}')
        d['laws'].append(law)
    d['hypotheses'].extend(R['hypotheses_append'])
    for gone in R['does_not_show_remove']:
        hits = [x for x in d['does_not_show'] if x['en'] == gone]
        if len(hits) != 1:
            problems.append(f'does_not_show: {len(hits)} items equal to {gone[:50]!r}')
        d['does_not_show'] = [x for x in d['does_not_show'] if x['en'] != gone]
    d['does_not_show'].extend(R.get('does_not_show_append', []))
    c = R.get('correspondence_replacement')
    if c:
        if d['correspondence']['en'].count(c['old']) != 1:
            problems.append('correspondence: old value occurs %d times' % d['correspondence']['en'].count(c['old']))
        d['correspondence']['en'] = d['correspondence']['en'].replace(c['old'], c['new'])
    for field in ('next_delta', 'validation_scope'):
        if d[field]['en'] != R[field]['old']:
            problems.append(f'{field}: the old value is not the field as it stands')
        d[field]['en'] = R[field]['new']
    refs = [x for x in d['references'] if x.get('role') == 'proof' and x['path'].endswith('LinearInternalModel.lean')]
    if len(refs) != 1:
        problems.append(f'references: {len(refs)} proof references to LinearInternalModel.lean')
    else:
        have = set(refs[0]['declarations'])
        dup = [n for n in R['references_declarations_append'] if n in have]
        if dup:
            problems.append(f'references: already listed: {dup}')
        refs[0]['declarations'].extend(R['references_declarations_append'])
    for a in R['aliases_append']:
        if a in d['aliases']:
            problems.append(f'aliases: already there: {a}')
        d['aliases'].append(a)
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
        tmp = os.path.join(root, path)
        with open(tmp, 'w', encoding='utf-8') as f:
            f.write(s)
