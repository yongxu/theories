#!/usr/bin/env python3
"""Row MP6: install steps 3 to 6 of INSTALL.md on a branch cut from the train (TR-30L at 2460c9a11a), at the
integrator's word of 1 December 2026.

usage: install.py check | apply | verify BASE     (from the worktree root)
       check and apply read the working tree, which must be the train's tree before the install;
       verify builds the install from BASE's bytes (git show) and compares it with the working tree, writing nothing.

What it does, in INSTALL.md's order:
  3. copies the six record drafts to theories/becoming/results/records/<id>.json, bytes unchanged (status, source
     pins, receipt references and proof bindings are the integrator's);
  4. places the home paragraphs of the four lanes and the line edits to rows MP2 and MP4's own paragraphs;
  5. applies the lanes' edits to rows MP2 and MP4's six landed records;
  6. applies the crosswalk edits.
What it leaves out: every edit offered to another row's owner (the records readings-within-what-they-read,
rate-of-a-nonnegative-web-read-off-positive-profiles and rising-events-hold-together, the line edits in their
paragraphs, and halt's crosswalk edits 1 and 3, which go only with the first of those).
Every replacement asserts its exact old value; every anchor and old string is asserted to occur once."""
import json, subprocess, sys
from pathlib import Path

MODE = sys.argv[1]
assert MODE in ('check', 'apply', 'verify')
BASE = sys.argv[2] if MODE == 'verify' else None

def read(path):
    """The file's text before the install: the working tree's, or BASE's in verify mode."""
    if BASE: return subprocess.run(['git', 'show', f'{BASE}:{path}'], capture_output=True, text=True, check=True).stdout
    return Path(path).read_text()
S = Path('_process/research/2026-10-05-generative-foundation-review/root-foundation/development/mp6-second-wave-2026-11-30')
REC = Path('theories/becoming/results/records')
CH = Path('theories/becoming/chapters')
OFFERED = {'readings-within-what-they-read', 'rate-of-a-nonnegative-web-read-off-positive-profiles', 'rising-events-hold-together'}
OURS = {'sound-certifiers-of-no-short-description-fall-silent-beyond-their-overhead',
        'sound-certifiers-fall-silent-at-their-size-plus-logarithmic-terms',
        'tree-reach-keeps-a-floor-exactly-where-kept-outweighs-dropped',
        'tree-reach-below-the-threshold-falls-at-the-mean-rate-up-to-constants',
        'every-kind-breeding-into-every-kind-settles-with-a-gap-below-the-root',
        'every-kind-breeding-into-every-kind-in-k-steps-settles-at-every-step'}
problems, done = [], []
texts = {}          # path -> text being built (chapters)
jsons = {}          # path -> parsed JSON being built

indents = {}        # path -> the indent the file is written with (records 2, the atlas entries 1)

def dump(path, d): return json.dumps(d, indent=indents[path], ensure_ascii=False) + '\n'

def load_json(path):
    if path not in jsons:
        raw = read(path)
        d = json.loads(raw)
        indents[path] = next((k for k in (2, 1) if raw == json.dumps(d, indent=k, ensure_ascii=False) + '\n'), None)
        assert indents[path], f'{path}: not in a serialisation this script writes back byte for byte'
        jsons[path] = d
    return jsons[path]

def get(d, path):
    for k in path: d = d[k]
    return d

def edit_json(root, e, label):
    path = e['path']
    if e['op'] == 'replace':
        parent, key = get(root, path[:-1]), path[-1]
        try: cur = parent[key]
        except (KeyError, IndexError): problems.append(f'{label}: no value at {path}'); return
        if cur != e['old']: problems.append(f'{label}: old value differs at {path}\n     has : {json.dumps(cur, ensure_ascii=False)[:300]}\n     want: {json.dumps(e["old"], ensure_ascii=False)[:300]}'); return
        parent[key] = e['new']
    elif e['op'] == 'append':
        lst = get(root, path)
        assert isinstance(lst, list), label
        if e['new'] in lst: problems.append(f'{label}: already appended'); return
        lst.append(e['new'])
    else:
        problems.append(f'{label}: unknown op {e["op"]}'); return
    done.append(label)

# ---- step 3: the six records, in the order INSTALL.md gives
DRAFTS = [('halt', 'record-draft.json'), ('halt', 'record-draft-2.json'), ('halt', 'record-draft-3.json'),
          ('web', 'record-draft.json'), ('tree', 'record-draft.json'), ('perron3', 'record-draft.json')]
copies = []
for lane, name in DRAFTS:
    src = S / 'lanes' / lane / name
    d = json.loads(src.read_text())
    dst = REC / f"{d['id']}.json"
    if not BASE and dst.exists() and dst.read_bytes() != src.read_bytes(): problems.append(f'record {d["id"]}: already there with other bytes')
    for dep in d['dependencies']:
        if not (REC / f"{dep['id']}.json").exists() and dep['id'] not in [json.loads((S/'lanes'/l/n).read_text())['id'] for l, n in DRAFTS]:
            problems.append(f'record {d["id"]}: dependency {dep["id"]} not found')
    copies.append((src, dst)); done.append(f'record {lane}/{name} -> {dst.name}')

# ---- step 5: landed-record edits (rows MP2 and MP4's six records only)
for lane in ('halt', 'tree', 'perron3', 'web'):
    d = json.loads((S / 'lanes' / lane / 'landed-record-edits.json').read_text())
    es = d['edits'] if isinstance(d, dict) else d
    for i, e in enumerate(es, 1):
        n = e.get('n', i); rec = e['record']
        if rec in OFFERED: done.append(f'SKIP (offered to its owner) landed {lane} {n} {rec}'); continue
        assert rec in OURS, rec
        edit_json(load_json(str(REC / f'{rec}.json')), e, f'landed {lane} {n} {rec[:40]} {e["op"]} {e["path"]}')

# ---- taken from the independent read of the install (1 December): two sentences of perron3's edits 13 and 22 say the
#      placed bytes differ from the record's pins, which stops being true the moment the train re-points them. They
#      are removed; the sentence after each, on what the train re-points and binds, stays.
STALE_AT_REPIN = [
    ('every-kind-breeding-into-every-kind-settles-with-a-gap-below-the-root',
     ' These bytes differ from the source currently pinned by this record.'),
    ('every-kind-breeding-into-every-kind-in-k-steps-settles-at-every-step',
     ' The placed PerronPrimitive.lean and PerronGap.lean bytes differ from this record\u2019s current pins.'),
]
for rec, sentence in STALE_AT_REPIN:
    d = load_json(str(REC / f'{rec}.json')); v = d['validation_scope']['en']
    if v.count(sentence) != 1: problems.append(f'stale-at-repin sentence occurs {v.count(sentence)} times in {rec}'); continue
    d['validation_scope']['en'] = v.replace(sentence, ''); done.append(f'landed {rec[:40]}: one sentence of the validation scope removed (false once re-pointed)')

# ---- step 6: crosswalk edits; web's before tree's on cx-dpc-percolation; halt's 1 and 3 go only with the offered narrowing
SKIP_CX = {('halt', 1), ('halt', 3)}
for lane in ('halt', 'web', 'tree', 'perron3'):
    d = json.loads((S / 'lanes' / lane / 'crosswalk-edits.json').read_text())
    es = d['edits'] if isinstance(d, dict) else d
    for i, e in enumerate(es, 1):
        n = e.get('n', i)
        if (lane, n) in SKIP_CX: done.append(f'SKIP (goes with an offered record edit) crosswalk {lane} {n} {e["id"]}'); continue
        root = load_json(e['file'])
        entries = root if isinstance(root, list) else next(v for v in root.values() if isinstance(v, list) and v and isinstance(v[0], dict) and 'id' in v[0])
        hit = [x for x in entries if x.get('id') == e['id']]
        if len(hit) != 1: problems.append(f'crosswalk {lane} {n}: entry {e["id"]} found {len(hit)} times'); continue
        edit_json(hit[0], e, f'crosswalk {lane} {n} {e["id"]} {e["op"]} {e["path"]}')

# ---- step 4: homes
def chapter(name):
    p = str(CH / name)
    if p not in texts: texts[p] = read(p)
    return p

def swap(name, old, new, label):
    p = chapter(name); c = texts[p].count(old)
    if c != 1: problems.append(f'home {label}: old string occurs {c} times in {name}'); return
    texts[p] = texts[p].replace(old, new); done.append(f'home {label}')

def insert_before(name, anchor, block, label, after_must_contain):
    """Place `block` (paragraphs, no trailing blank line) as its own paragraphs directly before the paragraph that
    starts with `anchor`; the text just before the place must end with `after_must_contain` and a blank line."""
    p = chapter(name); t = texts[p]
    if t.count(anchor) != 1: problems.append(f'home {label}: anchor occurs {t.count(anchor)} times'); return
    i = t.index(anchor)
    if not t[:i].endswith('\n\n'): problems.append(f'home {label}: no blank line before the anchor'); return
    if not t[:i].rstrip('\n').endswith(after_must_contain): problems.append(f'home {label}: the paragraph before the place does not end as the draft says\n     ends: …{t[:i].rstrip()[-160:]!r}'); return
    texts[p] = t[:i] + block.strip('\n') + '\n\n' + t[i:]; done.append(f'home {label}')

def draft(lane): return (S / 'lanes' / lane / 'HOME-draft.txt').read_text()
def between(text, start, end):
    assert text.count(start) == 1, start
    a = text.index(start) + len(start); b = text.index(end, a) if end else len(text)
    return text[a:b].strip('\n')
def old_new(text, after):
    """The old and new strings of a line edit in a draft, after the marker `after`."""
    assert text.count(after) == 1, after
    seg = text[text.index(after):]
    lines = seg.split('\n')
    for j, ln in enumerate(lines):
        if ln == 'old:':            # halt's form: the strings on the lines after 'old:' and 'new:'
            assert lines[j + 2] == 'new:', lines[j:j + 4]
            return lines[j + 1], lines[j + 3]
        if ln.startswith('old: '):  # the other lanes' form: on the same line
            assert lines[j + 1].startswith('new: '), lines[j:j + 2]
            return ln[5:], lines[j + 1][5:]
    raise AssertionError(after)

A = lambda i: f'<a id="r-{i}"></a>'
# halt: three paragraphs in 03 §6, after MP4's periphery paragraph and before the prefix-free paragraph
h = draft('halt')
p1 = between(h, 'Paragraph 1 (core)\n', 'Paragraph 2 (core)\n')
p2 = between(h, 'Paragraph 2 (core)\n', 'Paragraph 3 (periphery)\n')
p3 = between(h, 'Paragraph 3 (periphery)\n', 'Line edits in neighbouring paragraphs')
for para, rid in ((p1, 'the-unhalted-diagonal-is-the-halting-set-of-no-member'),
                  (p2, 'a-family-without-reflection-has-a-member-universal-under-the-length-first-pairing'),
                  (p3, 'no-partial-recursive-code-decides-diagonal-halting')):
    assert para.startswith(A(rid)) and '\n\n' not in para and para.endswith(f'([record](../results/records/{rid}.md)).'), rid
insert_before('03-KNOWING.md', A('prefix-free-words-weigh-at-most-one-and-one-schedule-reads-them'), p1 + '\n\n' + p2 + '\n\n' + p3,
              'halt: three paragraphs in 03 §6', '([record](../results/records/partial-recursive-codes-have-a-universal-member-under-the-length-first-pairing.md)).')
for k, marker in ((1, "1. Row MP4's core paragraph at #r-sound-certifiers-fall-silent-at-their-size-plus-logarithmic-terms."),
                  (2, "2. Row MP2's core paragraph at #r-sound-certifiers-of-no-short-description-fall-silent-beyond-their-overhead.")):
    o, n = old_new(h, marker); swap('03-KNOWING.md', o, n, f'halt: line edit {k} in 03')
done.append("SKIP (offered to its owner) home halt: line edit 3, the paragraph at #r-readings-within-what-they-read")

# web: one theorem paragraph and its Reading in 05 §5, after the rising-events paragraph and before the tree-floor paragraph
w = draft('web')
wp = between(w, '----- paragraph -----\n', None)
assert wp.startswith(A('reach-on-a-web-of-bounded-degree-falls-geometrically-below-one-over-the-degree')) and wp.count('\n\n') == 1 and '**Reading.**' in wp
insert_before('05-COLLECTIVES.md', A('tree-reach-keeps-a-floor-exactly-where-kept-outweighs-dropped'), wp,
              'web: paragraph and Reading in 05 §5', '([record](../results/records/rising-events-hold-together.md)).')
done.append("SKIP (offered to its owner) home web: the line edit in the paragraph at #r-rising-events-hold-together")

# tree: one paragraph group in 05 §5, after the tree-floor paragraph and its Reading, before MP4's subcritical paragraph
t = draft('tree')
tp = between(t, '----- paragraph -----\n', '----- line edits to neighbours -----')
assert tp.startswith(A('tree-reach-is-root-reach-on-a-web-of-kept-links')) and tp.endswith('([record](../results/records/tree-reach-is-root-reach-on-a-web-of-kept-links.md)).')
insert_before('05-COLLECTIVES.md', A('tree-reach-below-the-threshold-falls-at-the-mean-rate-up-to-constants'), tp,
              'tree: paragraph group in 05 §5', "That an actual lineage's continuers are independent with one share is not claimed.")
for k, marker in ((1, "1. Row MP2's paragraph (#r-tree-reach-keeps-a-floor-exactly-where-kept-outweighs-dropped), the sentence on the first moment"),
                  (2, "2. Row MP2's paragraph, the recognition sentence.")):
    o, n = old_new(t, marker); swap('05-COLLECTIVES.md', o, n, f'tree: line edit {k} in 05')

# perron3: one paragraph group in 08 §4, after MP4's k-steps paragraph and before #what-a-summary-keeps; C1 to C3
p = draft('perron3')
pp = between(p, '----- paragraph -----\n', '=============================================================================\nC. Line edits in 08-METHOD.md')
assert pp.startswith(A('irreducible-web-outer-eigenvalues-are-rate-times-period-roots-positive-power-iff-period-one')) and pp.rstrip().endswith('At period one there is a single class.')
for k in ('C1', 'C2', 'C3'):       # before the insertion, so that C1's old string is tested against the neighbour as it stands
    o, n = old_new(p, f'{k}. '); swap('08-METHOD.md', o, n, f'perron3: line edit {k} in 08')
insert_before('08-METHOD.md', '<a id="what-a-summary-keeps"></a>', pp, 'perron3: paragraph group in 08 §4',
              'Their common level still depends on the initial profile.')

for line in done: print(('   ' if line.startswith('SKIP') else 'ok ') + line)
print(f'\n{len([x for x in done if not x.startswith("SKIP")])} operations, {len([x for x in done if x.startswith("SKIP")])} left out, {len(problems)} problems')
for x in problems: print('PROBLEM', x)
if problems: sys.exit(1)
if MODE == 'verify':
    bad = 0
    for src, dst in copies:
        if not dst.exists() or dst.read_bytes() != src.read_bytes(): bad += 1; print('DIFFERS', dst)
    for path, d in jsons.items():
        if Path(path).read_text() != dump(path, d): bad += 1; print('DIFFERS', path)
    for path, text in texts.items():
        if Path(path).read_text() != text: bad += 1; print('DIFFERS', path)
    print(f'verify against {BASE}:', len(copies) + len(jsons) + len(texts), 'files built,', bad, 'differ from the working tree')
    sys.exit(1 if bad else 0)
if MODE == 'apply':
    for src, dst in copies: dst.write_bytes(src.read_bytes())
    for path, d in jsons.items(): Path(path).write_text(dump(path, d))
    for path, text in texts.items(): Path(path).write_text(text)
    print('applied:', len(copies), 'records copied,', len(jsons), 'JSON files and', len(texts), 'chapters written')
