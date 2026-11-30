"""Reproduce UR3 from the pre-UR3 blob, signed reader outputs and decisions."""
from collections import Counter
from copy import deepcopy

from blind import needs_check, read_pairs
from packets import HERE, OUT, PASS, STORE, json, original, rows

CHECK = 'r-ur3-v7-check-2026-12-01'
LINK_FIELDS = ('wisdom', 'law', 'part', 'cases', 'credits', 'situations', 'bearer')


def jsonl(path, data):
    path.write_text(''.join(json.dumps(x, ensure_ascii=False) + '\n' for x in data))


def exact_edits(link, edits):
    for edit in edits:
        obj = link
        for key in edit['path'][:-1]:
            obj = obj[key]
        key = edit['path'][-1]
        assert obj[key] == edit['old'], edit
        obj[key] = edit['new']


def main():
    raw = original('links.jsonl')
    source = [json.loads(s) for s in raw.splitlines()]
    pairs = list(read_pairs())
    decisions = {r['line']: r for r in rows(HERE / 'decisions.jsonl')}
    assert set(decisions) == {p['line'] for p, r in pairs if needs_check(p, r)}
    key = json.loads((OUT / 'blind-key.json').read_text())
    checks = {key[r['id']]: (group, r) for group in 'AB'
              for r in rows(HERE / f'check-{group}.jsonl')}
    assert set(checks) == set(decisions)
    maps = {r['line']: r for f in HERE.glob('map-read-*.jsonl') for r in rows(f)}
    ledger, new_absent = [], []
    meta = json.loads(original('read.json'))
    unbound = [i for i, x in enumerate(source, 1) if x['wisdom'] is None]
    assert len(unbound) == len(meta['absent'])
    former_absent = dict(zip(unbound, meta['absent']))
    correction = json.loads((HERE / 'upstream.json').read_text())
    modified = {}
    for p, r in pairs:
        n = p['line']
        old = p['link']
        assert source[n-1] == old
        link = deepcopy(old)
        d = decisions.get(n, {})
        proposal = dict(r, **d.get('override', {}))
        for field in LINK_FIELDS:
            if field in proposal:
                link[field] = proposal[field]
        link['relation'] = proposal['relation']
        if not link.get('wisdom'):
            assert link['relation'] == 'no-counterpart', n
            link['law'] = None
            link.pop('cases', None)
        if link['relation'] not in ('situational', 'contrary-reading') and d.get('discard_map'):
            for field in ('credits', 'situations', 'bearer'):
                link.pop(field, None)
        if link.get('situations'):
            m = maps[n]
            assert m['verdict'].lower() in ('accept', 'accept-with-edits', 'accepted', 'revise-and-accept'), n
            proposal['situations'] = link['situations']
            exact_edits(proposal, m['edits'])
            for field in LINK_FIELDS:
                if field in proposal:
                    link[field] = proposal[field]
        if link['relation'] in ('situational', 'contrary-reading'):
            assert link.get('situations') and link.get('credits'), n
        if n in decisions:
            group, c = checks[n]
            assert d['reason']
            ledger.append(dict(saying=link['saying'], wisdom=link['wisdom'], **{'pass': PASS.name},
                               cases=link.get('cases', []), round='ur3-v7', link_relation=r['relation'],
                               verdict=d['verdict'], relation=c['relation'], step=c['step'],
                               other_law=c.get('wisdom'), reason=c['reason'], clause=c['clause'],
                               second_reader=f'UR3 blind reader {group}', taken=link['relation'],
                               rule=d['reason']))
        if link['relation'] != old['relation'] or link['wisdom'] != old['wisdom']:
            past = link.get('revised', [])
            link['revised'] = past if isinstance(past, list) else [past]
            link['revised'].append(dict(
                **{'from': {k: old[k] for k in ('relation','wisdom','law','part') if k in old}},
                by='UR3 readers and coordinator after the independent blind check', under='version 7'))
        addition = proposal['note']
        if n in decisions and d['verdict'] != 'agree':
            addition += ' Blind read: ' + checks[n][1]['reason'] + ' Decision: ' + d['reason']
        link['note'] = old['note'].rstrip() + ' ' + addition
        if n == correction['line']:
            assert link['note'].count(correction['old']) == 1
            link['note'] = link['note'].replace(correction['old'], correction['new'])
        for line, field, before, after in correction['train']['edits']:
            if line == n:
                assert link[field].count(before) == 1
                link[field] = link[field].replace(before, after)
        source[n-1] = link
        modified[n] = link
        if link['relation'] == 'no-counterpart':
            if n in former_absent:
                entry = former_absent[n]
            else:
                saying = p['saying']
                entry = (f"a law on the map for: {saying['work']} ({saying['locator']}); searched: "
                         + ', '.join(r['consulted']) + '. ' + d['reason'])
            new_absent.append(entry)
    assert len(modified) == 293
    # The 49 earlier lines, including whitespace, survive verbatim.
    before = raw.splitlines(keepends=True)
    result = ''.join(json.dumps(modified[i], ensure_ascii=False) + '\n' if i in modified else line
                     for i, line in enumerate(before, 1))
    current = (PASS / 'links.jsonl').read_text()
    assert current in (raw, result), 'the pass changed since UR3 was based; reconcile before applying'
    (PASS / 'links.jsonl').write_text(result)
    jsonl(STORE / 'checks' / (CHECK + '.jsonl'), ledger)
    totals = Counter(x['relation'] for x in source)
    moved = sum(x['relation'] != source[x['line']-1]['relation'] for x in
                (dict(p['link'], line=p['line']) for p,r in pairs))
    num_laws = len({x['wisdom'] for x in source if x['wisdom']})
    maps_count = sum(bool(x.get('situations')) for x in source)
    assert len(new_absent) == totals['no-counterpart']
    meta['absent'] = new_absent
    meta['method'] += (f' UR3 (1 December 2026) re-read the remaining 293 links under version 7 in ten packets, '
                       f'with whole current records and available source texts. Two further readers blindly checked '
                       f'{len(checks)} changes or uncertain readings; {moved} relations moved. '
                       f'The check {CHECK} records their readings, the decisions and their grounds.')
    meta['method_zh'] = (f'UR3将其余293条分成十组，按第七版对照现有完整记录及可取得的原文重读。'
                         f'两位独立读者在未见原判和初次重读结论的情况下复读其中{len(checks)}条；最终{moved}条关系变更。')
    zh = {'agreement':'相合','scope':'定域','situational':'视情境','divergence':'相分','contrary-reading':'反读','no-counterpart':'无对应'}
    order = list(zh)
    en_terms = ', '.join(f'{totals[k]} {k}' for k in order if totals[k])
    zh_terms = '、'.join(f'{zh[k]}{totals[k]}' for k in order if totals[k])
    meta['summary'] = {
        'en': (f'332 sayings in 20 languages and 13 system roots, {num_laws} distinct laws, 342 links ({en_terms}); '
               f'{maps_count} links have situation maps. UR2 re-read 49 links and brought their maps to version 7; '
               f'UR3 re-read the remaining 293 under version 7. 27 passages remain unreached and 4 entries are terms.'),
        'zh': (f'332条说法，20种语言、13个体系根，对照{num_laws}条定律。342条链接（{zh_terms}），'
               f'其中{maps_count}条带有情境图。UR2重读49条并将其情境图按第七版写定；UR3按第七版重读其余293条。'
               f'另有27段原文未能读到，4条为术语。')}
    (PASS / 'read.json').write_text(json.dumps(meta, ensure_ascii=False, indent=2) + '\n')
    print('Moved:', moved, 'Blind:', len(ledger), 'Maps:', maps_count, 'Relations:', totals)


if __name__ == '__main__':
    main()

