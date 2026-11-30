#!/usr/bin/env python3
"""Row UR's second reader, as PLAN.md's frozen rule says: the draw, the blind packets and the score.

    python3 -B second_read.py draw  <pass folder> --out <dir>      # packet-A.jsonl, packet-B.jsonl, keys.jsonl
    python3 -B second_read.py score <dir> --out <checks .jsonl>    # reads answers-A.jsonl, answers-B.jsonl

The draw is row WS's (`second_reader_sample.draw`: the larger of 25 and a tenth, every relation twice where it has two),
then every lane brought to at least three links by the same generator. A packet shows the saying and the law's record
whole, as the store's `packet_record` gives it (statement, hypotheses, every law with its declarations, what it does
not show, counterexamples), never the link's relation, part, note or
reader. AI-written, 30 November 2026, row UR.
"""
import argparse
import hashlib
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, *['..'] * 7))
sys.path.insert(0, os.path.join(ROOT, '_process/research/2026-10-05-generative-foundation-review/root-foundation/development/ws-wisdom-sayings-2026-11-29'))
import second_reader_sample as srs  # noqa: E402

PASS_ID = 'r-ur-unlinked-sayings-2026-11-30'
_PR = None
NEAR = ({'agreement', 'scope'}, {'divergence', 'contrary-reading'})
SAY = ('id', 'text', 'lang', 'script', 'scheme', 'system', 'work', 'locator', 'period', 'basis', 'withheld', 'renderings',
       'note', 'path', 'url', 'edition')


def jsonl(path):
    with open(path, encoding='utf-8') as f:
        return [json.loads(l) for l in f if l.strip()]


def seed():
    return int.from_bytes(hashlib.sha256(('r-ur-second-read|' + PASS_ID).encode()).digest()[:8], 'big')


def lane_of(d):
    return (d.get('read_by') or '').split(' ')[0]


WS_REF = 'fea50512cf'   # row WS's version-6 branch, where packet_record first stands; on main after its landing


def _packet_record():
    """The store's own packet record (tools/research/wisdom.py, packet_record): the record whole. Taken from this
    checkout where it has it, else from row WS's commit, read with git show and never checked out."""
    sys.path.insert(0, os.path.join(ROOT, 'tools/research'))
    import wisdom
    if hasattr(wisdom, 'packet_record'):
        return wisdom.packet_record
    import importlib.util
    import subprocess
    import tempfile
    src = subprocess.run(['git', '-C', ROOT, 'show', f'{WS_REF}:tools/research/wisdom.py'], capture_output=True, text=True, check=True).stdout
    d = tempfile.mkdtemp()
    with open(os.path.join(d, 'wisdom_ws.py'), 'w', encoding='utf-8') as f:
        f.write(src)
    spec = importlib.util.spec_from_file_location('wisdom_ws', os.path.join(d, 'wisdom_ws.py'))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m.packet_record


def record(rid):
    return _PR(rid, ROOT)


def draw(folder, out):
    global _PR
    _PR = _packet_record()
    links = jsonl(os.path.join(folder, 'links.jsonl'))
    rng = random.Random(seed())
    pop = [(PASS_ID, d) for d in links]
    picked = srs.draw(rng, pop)
    key = lambda d: (d.get('saying') or '', str(d.get('wisdom')))
    have = {key(d) for _, d in picked}
    for lane in sorted({lane_of(d) for d in links}):
        mine = sorted((d for d in links if lane_of(d) == lane), key=key)
        got = [d for d in mine if key(d) in have]
        rest = [d for d in mine if key(d) not in have]
        need = min(3, len(mine)) - len(got)
        if need > 0:
            for d in rng.sample(rest, need):
                picked.append((PASS_ID, d))
                have.add(key(d))
    picked.sort(key=lambda x: key(x[1]))
    everywhere = srs.all_sayings()
    os.makedirs(out, exist_ok=True)
    fa = open(os.path.join(out, 'packet-A.jsonl'), 'w', encoding='utf-8')
    fb = open(os.path.join(out, 'packet-B.jsonl'), 'w', encoding='utf-8')
    fk = open(os.path.join(out, 'keys.jsonl'), 'w', encoding='utf-8')
    for n, (_, d) in enumerate(picked, 1):
        s = everywhere.get(d['saying']) or {}
        say = {k: s[k] for k in SAY if s.get(k) not in (None, '', [])}
        if d.get('cases'):
            law = {'records': [record(c) for c in d['cases']]}
        elif isinstance(d.get('wisdom'), str) and record(d['wisdom']):
            law = {'records': [record(d['wisdom'])]}
        else:
            law = {'none': 'This link names no law. Search the stock and give the law that speaks to the saying, if any.'}
        (fa if n % 2 else fb).write(json.dumps({'n': n, 'saying': say, 'law': law}, ensure_ascii=False) + '\n')
        fk.write(json.dumps({'n': n, 'pass': PASS_ID, **d}, ensure_ascii=False) + '\n')
    for f in (fa, fb, fk):
        f.close()
    print(f'{len(links)} links, {len(picked)} drawn (seed {seed()}); odd n in packet A, even n in packet B')


def verdict(link, ans):
    rel = ans.get('relation')
    if rel == 'cannot-judge':
        return 'cannot-judge'
    if ans.get('other_law'):
        return 'disagree'       # the link names the wrong law, or names none where the reader found one
    if rel == link['relation']:
        return 'agree'
    if any(rel in pair and link['relation'] in pair for pair in NEAR):
        return 'near'
    return 'disagree'


def score(folder, out):
    keys = {d['n']: d for d in jsonl(os.path.join(folder, 'keys.jsonl'))}
    answers = {}
    for name in ('answers-A.jsonl', 'answers-B.jsonl'):
        for a in jsonl(os.path.join(folder, name)):
            answers[a['n']] = dict(a, reader=name[8])
    missing = sorted(set(keys) - set(answers))
    if missing:
        sys.exit(f'no answer for n = {missing}')
    counts, by_lane = {}, {}
    with open(out, 'w', encoding='utf-8') as f:
        for n in sorted(keys):
            k, a = keys[n], answers[n]
            v = verdict(k, a)
            counts[v] = counts.get(v, 0) + 1
            by_lane.setdefault(lane_of(k), {}).setdefault(v, 0)
            by_lane[lane_of(k)][v] += 1
            f.write(json.dumps({'saying': k['saying'], 'wisdom': k.get('wisdom'), 'pass': PASS_ID, 'cases': k.get('cases') or [],
                                'link_relation': k['relation'], 'verdict': v, 'relation': a.get('relation'),
                                'step': a.get('step'), 'other_law': a.get('other_law'), 'decided_by': a.get('decided_by'),
                                'reason': a.get('reason'),
                                'second_reader': a['reader']}, ensure_ascii=False) + '\n')
    n = len(keys)
    judged = n - counts.get('cannot-judge', 0)
    res = {'sample': n, **{k.replace('-', '_'): counts.get(k, 0) for k in ('agree', 'near', 'disagree', 'cannot-judge')},
           'agree_or_near_of_judged': round((counts.get('agree', 0) + counts.get('near', 0)) / judged, 3) if judged else None,
           'agree_of_judged': round(counts.get('agree', 0) / judged, 3) if judged else None,
           'cannot_judge_of_sample': round(counts.get('cannot-judge', 0) / n, 3)}
    res['pass'] = bool(judged and res['agree_or_near_of_judged'] >= 0.85 and res['agree_of_judged'] >= 0.60
                       and res['cannot_judge_of_sample'] <= 0.20)
    print(json.dumps({'result': res, 'by_lane': by_lane}, ensure_ascii=False, indent=1))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('command', choices=('draw', 'score'))
    ap.add_argument('folder')
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    (draw if a.command == 'draw' else score)(a.folder, a.out)


if __name__ == '__main__':
    main()
