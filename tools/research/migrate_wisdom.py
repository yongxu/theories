"""Row WS Stage 4A: project, invert and check a staging store; never cut over.

A bundle maps relative filenames to JSON values (lists of rows for JSONL).
The manifest carries order, not fallback copies of entries. Source-specific
fields kept for Stage 4B are inventoried by --report. No new case, identity
between teachings, quotation, or verified source witness is inferred here.
"""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from tools.research import atlas, connection_map, daoli_rosetta, registry, theory_graph, wisdom_ir

RESULTS = Path('theories/becoming/results')
SOURCES = {'correspondences': RESULTS / 'atlas/entries/correspondences.json',
           'rosetta': RESULTS / 'data/daoli-rosetta.json', 'ir': RESULTS / 'data/wisdom-ir.json'}
GROUPS = RESULTS / 'atlas/entries/correspondence_groups.json'
SECTIONS = ('invariants', 'atoms', 'firewalls', 'normative_commitments')
ROSETTA_PASS = 'passes/r-rosetta'
MANIFEST = 'migration.json'
SCIENCES = {'systems-cybernetics', 'dynamics-physics-complexity', 'ecology-evolution',
            'economics-politics-sociology', 'psychology-alignment-logic'}
LANGS = {'en': 'eng', 'zh': 'zho'}
BASES = {'read-in-repo': 'cited', 'ai-knowledge': 'recalled',
         'unverified-recollection': 'recalled'}
PAGES = (atlas.CROSSWALK, atlas.CROSSWALK_ZH, *(f'theories/becoming/{title}{suffix}.md'
         for title in ('DAOLI-ROSETTA', 'WISDOM-KERNEL', 'BREAKAGE-ATLAS') for suffix in ('', '.zh')))


def read_json(path):
    return json.loads(path.read_bytes())


def snapshot(root):
    data, hashes = {}, {}
    for key, path in dict(SOURCES, groups=GROUPS).items():
        raw = (root / path).read_bytes()
        data[key] = json.loads(raw)
        hashes[path.name] = hashlib.sha256(raw).hexdigest()
    return data, hashes


def require(condition, message):
    if not condition:
        raise ValueError(message)


def slug(value):
    require(re.fullmatch(r'[a-z0-9]+(?:-[a-z0-9]+)*', value), f'Not a slug: {value!r}')
    return value


def fragments(text, *, list_style=False):
    """Split independent clauses at list punctuation outside quotes/brackets.

    Keep separators in the preceding fragment, including following whitespace.
    Commas in running English prose are not evidence of separate teachings.
    """
    closing = {'(': ')', '[': ']', '（': '）', '「': '」', '『': '』', '“': '”', '`': '`'}
    separators = ';；,、，' if list_style else ';；'
    stack = []
    start = 0
    for index, char in enumerate(text):
        if stack and char == stack[-1]:
            stack.pop()
        elif char in closing:
            stack.append(closing[char])
        elif not stack and char in separators:
            end = index + 1
            while end < len(text) and text[end].isspace():
                end += 1
            yield text[start:end]
            start = end
    if start < len(text) or not text:
        yield text[start:]


def except_fields(row, keys):
    return {key: value for key, value in row.items() if key not in keys}


def project(data):
    manifest = {'crosswalk_order': [], 'systems': [], 'wisdoms': {},
                'rosetta': except_fields(data['rosetta'], {'invariants'}), 'ir': except_fields(data['ir'], SECTIONS[1:])}
    bundle = {MANIFEST: manifest}
    passes = {}
    for group in data['groups']:
        ident = group['id']
        name = slug(ident.removeprefix('cxg-'))
        family = ('lineage' if group['domain'] == atlas.EARLIER else
                  'science' if name in SCIENCES else 'tradition')
        system = f'{family}/{name}'
        folder = f'passes/r-{name}'
        require(ident not in passes and f'{folder}/read.json' not in bundle, f'Duplicate group {ident}')
        passes[ident] = folder, system
        manifest['systems'].append(system)
        bundle[f'systems/{system}.json'] = {'id': system, 'group': ident, 'name': group['title'],
                                            'kind': group['kind'], 'domain': group['domain'], 'pass': folder}
        bundle[f'{folder}/read.json'] = {'id': f'r-{name}', 'summary': group['summary'], 'absent': group['not_mapped'],
                                         'crosswalk': except_fields(group, ('id', 'title', 'kind', 'domain', 'summary', 'not_mapped'))}
        bundle[f'{folder}/sayings.jsonl'] = []
        bundle[f'{folder}/links.jsonl'] = []
    for entry in data['correspondences']:
        folder, system = passes[entry['group']]
        require(entry['domain'] == bundle[f'systems/{system}.json']['domain'], 'Entry/group domain mismatch')
        ident = entry['id']
        manifest['crosswalk_order'].append(ident)
        saying = 's-' + slug(ident)
        source = entry['source']
        basis = source['basis']
        row = {'id': saying, 'text': entry['quote'] or '', 'lang': 'und',
            'system': system, 'sense': entry['sense'], 'name': entry['name'], 'basis': BASES[basis],
            'source_basis': basis, 'quote_present': entry['quote'] is not None, 'work': source['work'],
            'locator': source['locator']}
        extra = except_fields(source, ('work', 'locator', 'basis'))
        if extra:
            row['source_extra'] = extra
        bundle[f'{folder}/sayings.jsonl'].append(row)
        bundle[f'{folder}/links.jsonl'].append({'saying': saying, **except_fields(entry,
            ('id', 'name', 'sense', 'quote', 'source', 'domain', 'group'))})

    bundle[f'{ROSETTA_PASS}/read.json'] = {'id': 'r-rosetta', 'method': 'recalled',
        'scope': 'Rosetta paradigm glosses; historical wording and editions are owed.'}
    sayings = bundle[f'{ROSETTA_PASS}/sayings.jsonl'] = []
    links = bundle[f'{ROSETTA_PASS}/links.jsonl'] = []
    for section in SECTIONS:
        order = manifest['wisdoms'][section] = []
        for row in (data['rosetta'] if section == 'invariants' else data['ir'])[section]:
            fields = dict(row)
            alias = fields.pop('id')
            wid = 'w-' + slug(alias.lower())
            order.append(wid)
            path = f'wisdoms/{wid}.json'
            require(path not in bundle, f'Ambiguous wisdom alias: {alias}')
            node = bundle[path] = {'id': wid, 'owner': 'WS', 'aliases': [alias], 'cases': [],
                'name': {lang: fields.pop(f'{lang}_name') for lang in LANGS},
                'statement': {lang: fields.pop(f'plain_{lang}') for lang in LANGS}}
            if section == 'invariants':
                node['crest'] = {'text': fields.pop('classical_zh'), 'coined': True}
                for paradigm, versions in fields.pop('paradigms').items():
                    system = 'rosetta/' + slug(paradigm.replace('_', '-'))
                    bundle[f'systems/{system}.json'] = {'id': system, 'kind': 'framing', 'paradigm': paradigm}
                    for lang, text in versions.items():
                        for pos, piece in enumerate(fragments(text, list_style=paradigm == 'modern_science')):
                            sid = f's-{alias}-{paradigm.replace("_", "-")}-{lang}-{pos+1}'
                            sayings.append({'id': sid, 'text': '', 'sense': {lang: piece}, 'lang': LANGS[lang],
                                'basis': 'recalled', 'system': system})
                            links.append({'saying': sid, 'wisdom': wid, 'paradigm': paradigm, 'language': lang,
                                          'position': pos, 'relation': 'paradigm-gloss'})
            else:
                node['crest'] = {**fields.pop('crest'), 'coined': True}
            require(section != 'normative_commitments' or not fields.get('lean_anchors'), f'{alias}: Firewall 2')
            node.update(fields)
    return bundle


def migrate(root=ROOT):
    data, hashes = snapshot(Path(root))
    bundle = project(data)
    bundle[MANIFEST]['source_sha256'] = hashes
    return bundle


def systems(bundle):
    for system in bundle[MANIFEST]['systems']:
        node = bundle[f'systems/{system}.json']
        require(node['id'] == system, f'Wrong system id: {system}')
        yield node


def restore_groups(bundle):
    groups = []
    for node in systems(bundle):
        read = bundle[node['pass'] + '/read.json']
        groups.append({'id': node['group'], 'title': node['name'], 'domain': node['domain'], 'kind': node['kind'],
                       'summary': read['summary'], 'not_mapped': read['absent'], **read['crosswalk']})
    return groups


def restore_entries(bundle):
    entries = {}
    owned = {f'{node["pass"]}/{kind}.jsonl' for node in systems(bundle) for kind in ('sayings', 'links')}
    found = {path for path in bundle if path.endswith(('/sayings.jsonl', '/links.jsonl'))
             and path.rsplit('/', 1)[0] != ROSETTA_PASS}
    require(found == owned, 'Unexpected or missing crosswalk pass')
    for node in systems(bundle):
        folder = node['pass']
        links = {link['saying']: link for link in bundle[f'{folder}/links.jsonl']}
        require(len(links) == len(bundle[f'{folder}/links.jsonl']), f'Duplicate link in {folder}')
        for saying in bundle[f'{folder}/sayings.jsonl']:
            sid = saying['id']
            ident = sid.removeprefix('s-')
            require(sid == 's-' + ident and ident not in entries and saying['system'] == node['id'], sid)
            fields = dict(links.pop(sid))
            del fields['saying']
            source = {'work': saying['work'], 'locator': saying['locator'], 'basis': saying['source_basis'],
                      **saying.get('source_extra', {})}
            require(saying['basis'] == BASES[source['basis']] and (saying['quote_present'] or not saying['text']), sid)
            entries[ident] = {'id': ident, 'group': node['group'], 'domain': node['domain'], 'name': saying['name'],
                'sense': saying['sense'], 'source': source, 'quote': saying['text'] if saying['quote_present'] else None,
                **fields}
        require(not links, f'Unpaired links in {folder}')
    order = bundle[MANIFEST]['crosswalk_order']
    require(Counter(order) == Counter(entries.keys()), 'Crosswalk order is not a bijection')
    return [entries[ident] for ident in order]


def restore_paradigms(bundle):
    sayings = {row['id']: row for row in bundle[f'{ROSETTA_PASS}/sayings.jsonl']}
    require(len(sayings) == len(bundle[f'{ROSETTA_PASS}/sayings.jsonl']), 'Duplicate Rosetta saying')
    strings = defaultdict(list)
    for link in bundle[f'{ROSETTA_PASS}/links.jsonl']:
        wid, paradigm, lang = link['wisdom'], link['paradigm'], link['language']
        row = sayings.pop(link['saying'])
        system = bundle[f'systems/{row["system"]}.json']
        require(wid in bundle[MANIFEST]['wisdoms']['invariants'] and row['lang'] == LANGS[lang] and
                system['paradigm'] == paradigm and system['id'] == row['system'] and row['basis'] == 'recalled'
                and row['text'] == '' and set(row['sense']) == {lang} and link['relation'] == 'paradigm-gloss', row['id'])
        strings[wid, paradigm, lang].append((link['position'], row['sense'][lang]))
    require(not sayings, 'Unlinked Rosetta saying')
    paradigms = {}
    for (wid, paradigm, lang), pieces in strings.items():
        pieces.sort()
        require([pos for pos, _ in pieces] == list(range(len(pieces))), f'{wid}/{paradigm}/{lang}: fragment order')
        paradigms.setdefault(wid, {}).setdefault(paradigm, {})[lang] = ''.join(piece for _, piece in pieces)
    return paradigms


def restore_nodes(bundle, section, paradigms=None):
    rows = []
    for wid in bundle[MANIFEST]['wisdoms'][section]:
        fields = dict(bundle[f'wisdoms/{wid}.json'])
        require(fields.pop('id') == wid, wid)
        require(fields.pop('owner') == 'WS' and fields.pop('cases') == [], f'{wid}: unexpected case or owner')
        alias, = fields.pop('aliases')
        name, statement, crest = fields.pop('name'), fields.pop('statement'), dict(fields.pop('crest'))
        require(crest.pop('coined') is True, f'{alias}: unmarked crest')
        row = {'id': alias, **{lang + '_name': name[lang] for lang in LANGS},
               **{'plain_' + lang: statement[lang] for lang in LANGS}, **fields}
        if section == 'invariants':
            row.update(classical_zh=crest['text'], paradigms=paradigms[wid])
        else:
            row['crest'] = crest
        rows.append(row)
    return rows


def restore_rosetta(bundle):
    return dict(bundle[MANIFEST]['rosetta'], invariants=restore_nodes(bundle, 'invariants', restore_paradigms(bundle)))


def restore_ir(bundle):
    return {**bundle[MANIFEST]['ir'], **{section: restore_nodes(bundle, section) for section in SECTIONS[1:]}}


def reconstruct(bundle):
    """Pure inverse; groups are returned alongside the three source stores."""
    return {'correspondences': restore_entries(bundle), 'groups': restore_groups(bundle),
            'rosetta': restore_rosetta(bundle), 'ir': restore_ir(bundle)}


def render_pages(root, data):
    """Use the production compilers and the connection map's English start-here table."""
    entries = {'correspondences': data['correspondences'], 'correspondence_groups': data['groups']}
    for key in atlas.KINDS.keys() - entries.keys():
        path = root / atlas.ENTRIES / (key + '.json')
        entries[key] = [] if key in atlas.OPTIONAL_KINDS and not path.exists() else read_json(path)
    records = [read_json(path) for folder in read_json(root / '_process/research-config.json')['record_directories']
               for path in (root / folder).glob('*.json')]
    resolved = atlas.build(entries, read_json(root / atlas.VOCABULARY), records)
    resolved['crosswalk_checks'] = read_json(root / atlas.CHECKS)
    threads = connection_map.payload(resolved, read_json(root / theory_graph.GRAPH), read_json(root / registry.SHARED_LAWS))
    english = atlas.crosswalk_page(resolved).replace(atlas.START_HERE, '\n'.join(connection_map.start_here(threads)), 1)
    outputs, errors = wisdom_ir.render_all(data['ir'], root)
    require(not errors, '; '.join(errors))
    return {atlas.CROSSWALK: english, atlas.CROSSWALK_ZH: atlas.crosswalk_zh_page(resolved),
            **{path.relative_to(root).as_posix(): text for path, text in outputs.items()}}


def page_differences(root, pages):
    require(set(pages) == set(PAGES), 'Expected all eight rendered pages')
    return [name for name in PAGES if (root / name).read_bytes() != pages[name].encode('utf-8')]


def verify(root=ROOT, bundle=None):
    root = Path(root)
    original, _ = snapshot(root)
    if bundle is None:
        bundle = project(original)

    def bijection():
        rows = restore_entries(bundle)
        require(len(rows) == 1187 and rows == original['correspondences'], 'Crosswalk count or payload differs')

    def absent():
        groups = restore_groups(bundle)
        require(len(groups) == 28 and groups == original['groups'], 'Group metadata or absent list differs')

    def paradigms():
        restored = restore_rosetta(bundle)
        pairs = [pair for row in restored['invariants'] for pair in row['paradigms'].values()]
        require(len(pairs) == 48 and all(pair.keys() == LANGS.keys() for pair in pairs), 'Expected 48 bilingual paradigms')
        require(restored == original['rosetta'], 'Rosetta fragments or wisdom metadata differ')
        for render in (daoli_rosetta.render_en, daoli_rosetta.render_zh):
            require(render(restored) == render(original['rosetta']), 'Legacy Rosetta rendering differs')

    def crests():
        ir = restore_ir(bundle)
        require(ir == original['ir'], 'IR payload differs')
        require(all(not row.get('lean_anchors') for row in ir['normative_commitments']), 'Firewall 2 violation')
        expected = {row['id']: row['classical_zh'] for row in original['rosetta']['invariants']}
        expected.update((row['id'], row['crest']['text']) for section in SECTIONS[1:] for row in ir[section])
        actual = {}
        for path, node in bundle.items():
            if path.startswith('wisdoms/'):
                alias, = node['aliases']
                require(alias not in actual and node['crest']['coined'] is True and not node['crest'].get('canonical'), path)
                actual[alias] = node['crest']['text']
        require(actual == expected, 'Missing or changed coined crest')
        for path, rows in bundle.items():
            if path.endswith('/sayings.jsonl'):
                for row in rows:
                    require(not row.get('coined') and not row.get('crest') and not any(
                        crest in value for value in saying_strings(row) for crest in expected.values()),
                        f'{path}: coined crest in saying {row.get("id")}')

    def pages():
        different = page_differences(root, render_pages(root, reconstruct(bundle)))
        require(not different, 'Different page bytes: ' + ', '.join(different))

    checks = {}
    for name, check in [('bijection', bijection), ('absent_lists', absent), ('paradigm_strings', paradigms),
                        ('crests_and_firewall_2', crests), ('byte_for_byte_pages', pages)]:
        try:
            check()
            checks[name] = {'passed': True}
        except (ValueError, KeyError, IndexError, AttributeError, TypeError, OSError) as error:
            checks[name] = {'passed': False, 'error': str(error)}
    return checks


def saying_strings(value):
    if isinstance(value, str):
        yield value
    elif isinstance(value, dict):
        for field in value.values():
            yield from saying_strings(field)
    elif isinstance(value, list):
        for item in value:
            yield from saying_strings(item)


def field_paths(rows):
    """Inventory observed fields, including optional object keys inside arrays."""
    paths = set()
    for row in rows:
        for key, value in row.items():
            paths.add(key)
            children = value if isinstance(value, list) else [value]
            prefix = key + ('[]' if isinstance(value, list) else '') + '.'
            paths.update(prefix + sub for sub in field_paths(child for child in children if isinstance(child, dict)))
    return sorted(paths)


def report(bundle, checks):
    manifest = bundle[MANIFEST]
    reads = [bundle[node['pass'] + '/read.json'] for node in systems(bundle)]
    sayings = [row for node in systems(bundle) for row in bundle[node['pass'] + '/sayings.jsonl']]
    links = [link for node in systems(bundle) for link in bundle[node['pass'] + '/links.jsonl']]
    paradigm_links = bundle[f'{ROSETTA_PASS}/links.jsonl']
    strings = {(row['wisdom'], row['paradigm'], row['language']) for row in paradigm_links}
    nodes = manifest['wisdoms']
    def extensions(rows, known):
        return field_paths(except_fields(row, known) for row in rows)
    return {'counts': {'groups': len(reads), 'group_systems_by_family': dict(Counter(system.split('/')[0] for system in manifest['systems'])),
        'paradigm_systems': sum(path.startswith('systems/rosetta/') for path in bundle),
        'absent_items': sum(len(read['absent']) for read in reads),
        'crosswalk_sayings': len(sayings), 'crosswalk_quotes': sum(row['quote_present'] for row in sayings),
        'crosswalk_links': len(links), 'targets': sum(len(link['targets']) for link in links),
        'same_as_entries_awaiting_review': sum(bool(link['same_as']) for link in links),
        'bilingual_paradigms': len({(wid, paradigm) for wid, paradigm, _ in strings}),
        'localized_paradigm_strings': len(strings),
        'paradigm_sayings': len(bundle[f'{ROSETTA_PASS}/sayings.jsonl']),
        'wisdoms_by_source': {section: len(ids) for section, ids in nodes.items()},
        'coined_crests': sum(map(len, nodes.values())), 'pages': len(PAGES)},
        'source_sha256': {path.name: manifest['source_sha256'][path.name] for path in SOURCES.values()},
        'group_source_sha256': manifest['source_sha256'][GROUPS.name],
        'schema_gaps': {'crosswalk_saying': extensions(sayings, {'id', 'text', 'lang', 'system', 'basis', 'sense', 'work', 'locator'}),
            'crosswalk_link': extensions(links, {'saying', 'relation'}),
            'crosswalk_read': field_paths(read['crosswalk'] for read in reads),
            'structured_absent': field_paths(item for read in reads for item in read['absent']),
            'system': ['group', 'domain', 'kind', 'pass'], 'paradigm_link': ['paradigm', 'language', 'position'],
            **{key: extensions((bundle[f'wisdoms/{wid}.json'] for wid in ids),
                               {'id', 'owner', 'name', 'statement', 'aliases', 'crest', 'cases'}) for key, ids in nodes.items()},
            'ir_crest': ['canonical'],
            'store_headers': {key: field_paths([manifest[key]]) for key in ('rosetta', 'ir')},
            'representation': ['source.basis: read-in-repo maps to cited, not verified stored; ai-knowledge and unverified-recollection both map to recalled',
                'relation: preserve null; targets can be multiple, non-record, or absent; no inferred wisdom or case role',
                'same_as: retain unresolved pairs, not asserted parallel derivations',
                'absent: preserve structured not_mapped items including why',
                'register tradition and rosetta system roots, and paradigm-gloss link relation: ordered localized sense fragments, historical text owed',
                'preserve source section and array order; shared Lean anchors alone do not establish wisdom identity']},
        'checks': checks}


def export_bundle(bundle, directory):
    directory = Path(directory).resolve()
    require(not directory.is_relative_to(ROOT / RESULTS) and '.git' not in directory.parts, 'Refusing live store destination')
    directory.mkdir(parents=True, exist_ok=True)
    require(not any(directory.iterdir()), 'Export requires a new or empty directory')
    for name, value in bundle.items():
        path = directory / name
        require(path.resolve().is_relative_to(directory), 'Invalid export path')
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open('x', encoding='utf-8', newline='\n') as output:
            if path.suffix == '.jsonl':
                for row in value:
                    output.write(json.dumps(row, ensure_ascii=False) + '\n')
            else:
                output.write(json.dumps(value, ensure_ascii=False, indent=2) + '\n')


def load_bundle(directory):
    directory = Path(directory)
    return {path.relative_to(directory).as_posix(): (
        [json.loads(line) for line in path.read_text(encoding='utf-8').split('\n') if line] if path.suffix == '.jsonl'
        else read_json(path)) for path in directory.rglob('*') if path.is_file() and path.suffix in ('.json', '.jsonl')}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verify', action='store_true', help='run all five acceptance checks (default)')
    parser.add_argument('--report', action='store_true', help='include counts, input digests and schema gaps as JSON')
    parser.add_argument('--out', type=Path, help='export verified projection into a new or empty staging directory')
    args = parser.parse_args(argv)
    bundle = migrate(ROOT)
    checks = verify(ROOT, bundle)
    if args.report:
        print(json.dumps(report(bundle, checks), ensure_ascii=False, indent=2))
    else:
        for name, result in checks.items():
            print(f'{name}: ' + ('PASS' if result['passed'] else 'FAIL: ' + result['error']))
    if not all(result['passed'] for result in checks.values()):
        return 1
    if args.out:
        try:
            export_bundle(bundle, args.out)
        except (ValueError, OSError) as error:
            parser.exit(1, f'{error}\n')
    return 0


if __name__ == '__main__':
    sys.exit(main())
