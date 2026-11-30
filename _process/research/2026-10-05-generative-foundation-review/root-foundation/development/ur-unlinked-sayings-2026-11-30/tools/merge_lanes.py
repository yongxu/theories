#!/usr/bin/env python3
"""Merge row UR's lanes into the pass draft.

    python3 -B merge_lanes.py            # writes pass/links.jsonl, pass/read.json, and unread, terms and texts found

The pass holds links and its read.json only: its sayings stay where rows WT's and DT's passes hold them. Each lane is
checked against its packet first (check_lane.py); a lane that fails stops the merge. AI-written, 30 November 2026, row UR.
"""
import collections
import datetime
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
STUDY = os.path.dirname(HERE)
PASS_ID = 'r-ur-unlinked-sayings-2026-11-30'
REL = ('agreement', 'scope', 'divergence', 'contrary-reading', 'no-counterpart')
ZH = {'agreement': '相合', 'scope': '定域', 'divergence': '相分', 'contrary-reading': '反读', 'no-counterpart': '无对应'}


def jsonl(path):
    if not os.path.isfile(path):
        return []
    with open(path, encoding='utf-8') as f:
        return [json.loads(l) for l in f if l.strip()]


def dump(path, rows):
    with open(path, 'w', encoding='utf-8') as f:
        for d in rows:
            f.write(json.dumps(d, ensure_ascii=False) + '\n')


def main():
    lanes = sorted(x for x in os.listdir(os.path.join(STUDY, 'lanes')) if x.startswith('L'))
    links, unread, terms, texts, absent, packets = [], [], [], [], [], {}
    for lane in lanes:
        folder = os.path.join(STUDY, 'lanes', lane)
        r = subprocess.run([sys.executable, '-B', os.path.join(HERE, 'check_lane.py'), folder], capture_output=True, text=True)
        print(lane, r.stdout.strip().splitlines()[0] if r.stdout.strip() else '(no output)')
        if r.returncode:
            sys.exit(f'{lane} fails its check:\n{r.stdout}{r.stderr}')
        for d in jsonl(os.path.join(folder, 'packet.jsonl')):
            packets[d['id']] = d
        links += jsonl(os.path.join(folder, 'links.jsonl'))
        unread += [dict(d, lane=lane) for d in jsonl(os.path.join(folder, 'unread.jsonl'))]
        terms += [dict(d, lane=lane) for d in jsonl(os.path.join(folder, 'terms.jsonl'))]
        texts += [dict(d, lane=lane) for d in jsonl(os.path.join(folder, 'texts-found.jsonl'))]
        absent += jsonl(os.path.join(folder, 'absent.jsonl'))
    revised = 0
    for r in jsonl(os.path.join(STUDY, 'revisions.jsonl')):   # the row's decisions after the second read, kept apart from the lanes
        hit = [d for d in links if d['saying'] == r['saying'] and d.get('wisdom') == r['wisdom'] and d['relation'] == r['from']]
        if len(hit) != 1:
            sys.exit(f"revision of {r['saying']} against {r['wisdom']}: {len(hit)} links match, expected 1")
        d = hit[0]
        d['revised'] = {'from': {'relation': r['from'], 'wisdom': r['wisdom']}, 'by': "row UR's session, after the second read", 'why': r['why']}
        d['relation'] = r['to']
        if r.get('set'):
            d.update(r['set'])
            absent = [a for a in absent if a['saying'] != r['saying']]
        else:
            d['note'] = r['add'] + ' ' + d['note']
        revised += 1
    print('revisions applied:', revised)
    os.makedirs(os.path.join(STUDY, 'pass'), exist_ok=True)
    dump(os.path.join(STUDY, 'pass', 'links.jsonl'), links)
    dump(os.path.join(STUDY, 'unread.jsonl'), unread)
    dump(os.path.join(STUDY, 'terms-proposed.jsonl'), terms)
    dump(os.path.join(STUDY, 'texts-found.jsonl'), texts)
    by = collections.Counter(d['relation'] for d in links)
    said = {d['saying'] for d in links}
    laws = {d['wisdom'] for d in links if d.get('wisdom')}
    langs = {packets[s]['lang'] for s in said}
    roots = {packets[s]['system'].split('/')[0] for s in said}
    absent_lines = []
    for d in absent:
        s = packets.get(d['saying'], {})
        absent_lines.append(f"a law on the map for: {s.get('work', d['saying'])} ({s.get('locator', '')}); searched: {d.get('searched', '')}")
    read = {
        'id': PASS_ID,
        'reader': 'Eleven Claude Opus readers, one lane each (read_by names the lane), for row UR; merged and checked by the row\'s session',
        'date': datetime.date.today().isoformat(),
        'scope': 'The sayings of the store that no link named on 30 November 2026: 361 of row WT\'s eight passes (the passages its readings quoted beside the one linked for each teaching) and 2 of row DT\'s pass. The sayings stay in their passes and are cited by id.',
        'method': 'Each passage reached in its stored edition or at its cited source, in its sentence; a passage that could not be reached gets no link (unread.jsonl in the row\'s study). The law found by meaning, in the map\'s own words as well as the saying\'s, over the 713 result records, each candidate record opened before judging. The relation decided by the registry\'s four steps, version 5. Each link names the law of the record it was read against (law). Withheld texts are read at their source and not quoted.',
        'absent': absent_lines,
        'summary': {
            'en': f"{len(said)} sayings in {len(langs)} languages and {len(roots)} system roots read against {len(laws)} laws: {len(links)} links ("
                  + ', '.join(f'{by[r]} {r}' for r in REL if by[r]) + f"). {len(unread)} passages could not be reached and have no link; {len(terms)} entries are terms, not sayings.",
            'zh': f"{len(said)}条说法，{len(langs)}种语言、{len(roots)}个体系根，对照{len(laws)}条定律：链接{len(links)}条（"
                  + '、'.join(f'{ZH[r]}{by[r]}' for r in REL if by[r]) + f"）。{len(unread)}段原文未能读到，不立链接；{len(terms)}条为术语而非说法。",
        },
        'recheck': [],
    }
    read['method'] += (" A second read of 43 links, blind and under a rule frozen before any link was written, is in the store's checks "
                       "(r-ur-second-reader-2026-11-30): of 41 judged, 36 agree or near (87.8%) and 35 agree (85.4%). Scope is the pass's weakest relation: "
                       "of six scope links read, two were agreed, one was read as scope for the clause the link reads, and three were disputed. After it the "
                       "row's session revised " + str(revised) + " links (each carries revised, with the relation it had and why) and reviewed every scope link; "
                       "its decisions on the disputed links it kept are in the row's study (kept.jsonl). Every contrary-reading and every scope link is owed a "
                       "re-read under version 6 of the definitions.")
    with open(os.path.join(STUDY, 'pass', 'read.json'), 'w', encoding='utf-8') as f:
        json.dump(read, f, ensure_ascii=False, indent=2)
        f.write('\n')
    print(read['summary']['en'])
    print('texts found for row WT:', len(texts))


if __name__ == '__main__':
    main()
