"""Build the two blind packets from the original pass and independent first readings."""
from functools import lru_cache

from packets import HERE, OUT, ROOT, STORE, json, record_ids, rows, wisdom, write


def read_pairs():
    seen = set()
    for idx in range(1, 11):
        source = json.loads((OUT / f'packet-{idx:02}.json').read_text())
        reviews = {r['line']: r for r in rows(HERE / f'read-{idx:02}.jsonl')}
        assert len(reviews) == len(source)
        for packet in source:
            n = packet['line']
            r = reviews[n]
            assert n not in seen and r['saying'] == packet['saying']['id']
            assert r['note'].startswith(f'Version 7 re-read r-ur3-{idx:02}: ')
            assert isinstance(r['sure'], bool) and r['consulted']
            assert all((STORE.parent / 'records' / f'{rid}.json').is_file() for rid in r['consulted']), (n, r['consulted'])
            seen.add(n)
            yield packet, r
    assert len(seen) == 293


def needs_check(p, r):
    old = p['link']
    return (not r['sure'] or r['relation'] != old['relation']
            or r.get('wisdom', old['wisdom']) != old['wisdom']
            or r.get('cases', old.get('cases', [])) != old.get('cases', []))


def source_fields(source, keys):
    return {key: source[key] for key in keys if key in source}


def assemble():
    pending = [(p, r) for p, r in read_pairs() if needs_check(p, r)]
    pending.sort(key=lambda pair: (pair[0]['saying']['id'], pair[0]['line']))
    directory = OUT / 'blind'
    directory.mkdir(exist_ok=True)
    registry = json.loads((STORE / 'registry.json').read_text())
    write(directory / 'rules.json', {k: registry[k] for k in ('relations', 'relation_definitions', 'relation_meanings', 'relation_tests')})
    (directory / 'BRIEF.md').write_text((HERE / 'BLIND.md').read_text())
    lookup = lru_cache(None)(lambda rid: wisdom.packet_record(rid, str(ROOT)))
    keys = {}
    groups = {'A': [], 'B': []}
    for i, (p, r) in enumerate(pending):
        token = f'U{i+1:03}'
        group = 'AB'[i % 2]
        keys[token] = p['line']
        fields = 'id text lang system work locator edition basis renderings withheld period'
        saying = source_fields(p['saying'], fields.split())
        passage = source_fields(p['found_passage'] or {}, ['text', 'path', 'decoder'])
        ids = set(p['record_ids']) | set(record_ids(r)) | set(r['consulted'])
        groups[group].append(dict(id=token, saying=saying, passage=passage or None,
                                  records=[lookup(key) for key in sorted(ids)]))
    for group, cases in groups.items():
        write(directory / f'packet-{group}.json', cases)
    write(OUT / 'blind-key.json', keys)
    print(len(keys), 'links selected for blind review')


if __name__ == '__main__':
    assemble()

