"""Row WS Stage 4B: project and verify staging exports from the live wisdom sources.

A bundle maps relative filenames to JSON values (lists of rows for JSONL).
The manifest carries order, not fallback copies of entries. Source-specific
fields kept for Stage 4B are inventoried by --report. No new case, identity
between teachings, quotation, or verified source witness is inferred here.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from tools.research import atlas, connection_map, daoli_rosetta, registry, theory_graph, wisdom, wisdom_ir

RESULTS = Path('theories/becoming/results')
STORE = RESULTS / 'wisdom'
HISTORY = STORE / 'history'
SOURCES = {'correspondences': RESULTS / 'atlas/entries/correspondences.json',
           'ir': RESULTS / 'data/wisdom-ir.json'}
GROUPS = RESULTS / 'atlas/entries/correspondence_groups.json'
SECTIONS = ('invariants', 'atoms', 'firewalls', 'normative_commitments')
IR_SECTIONS = wisdom.IR_SECTIONS
ROSETTA_PASS = 'passes/r-rosetta'
MANIFEST = 'migration.json'
SCIENCES = {'systems-cybernetics', 'dynamics-physics-complexity', 'ecology-evolution',
            'economics-politics-sociology', 'psychology-alignment-logic'}
LANGS = daoli_rosetta.LANGS
BASES = {'read-in-repo': 'cited', 'ai-knowledge': 'recalled',
         'unverified-recollection': 'recalled'}
PAGES = (atlas.CROSSWALK, atlas.CROSSWALK_ZH, *(f'theories/becoming/daoli/{title}{suffix}.md'
         for title in ('DAOLI-ROSETTA', 'WISDOM-KERNEL', 'BREAKAGE-ATLAS') for suffix in ('', '.zh')))


def read_json(path):
    return json.loads(path.read_bytes())


def write_bundle_file(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('w', encoding='utf-8', newline='\n') as output:
        if path.suffix == '.jsonl':
            for row in value:
                output.write(json.dumps(row, ensure_ascii=False) + '\n')
        else:
            output.write(json.dumps(value, ensure_ascii=False, indent=2) + '\n')


def snapshot(root):
    data, hashes = {}, {}
    for key, path in dict(SOURCES, groups=GROUPS).items():
        src = root / path
        if not src.is_file():
            src = root / HISTORY / path.name
        raw = src.read_bytes()
        data[key] = json.loads(raw)
        hashes[path.name] = hashlib.sha256(raw).hexdigest()
    data['rosetta'] = daoli_rosetta.load_store_rosetta(root)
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
    manifest = {'crosswalk_order': [], 'systems': [], 'wisdoms': {}}
    bundle = {MANIFEST: manifest, 'ir.json': except_fields(data['ir'], IR_SECTIONS)}
    passes = {}
    for gidx, group in enumerate(data['groups']):
        ident = group['id']
        name = slug(ident.removeprefix('cxg-'))
        family = ('lineage' if group['domain'] == atlas.EARLIER else
                  'science' if name in SCIENCES else 'tradition')
        system = f'{family}/{name}'
        folder = f'passes/r-{name}'
        require(ident not in passes and f'{folder}/read.json' not in bundle, f'Duplicate group {ident}')
        passes[ident] = folder, system
        manifest['systems'].append(system)
        bundle[f'systems/{system}.json'] = {
            'id': system, 'owner': 'WS', 'register': 'translation', 'non_canonical': True,
            'target_ref': 'theories/becoming/results/records', 'order': gidx,
            'group': ident, 'name': group['title'], 'kind': group['kind'],
            'domain': group['domain'], 'pass': folder}
        bundle[f'{folder}/read.json'] = {
            'id': f'r-{name}', 'owner': 'WS', 'register': 'translation', 'non_canonical': True,
            'target_ref': 'theories/becoming/results/records', 'reader': 'CX (crosswalk migration)',
            'date': '2026-12-06', 'scope': f"{group['domain']}: {group['title']['en']}",
            'method': 'crosswalk', 'summary': group['summary'], 'absent': group['not_mapped'],
            'crosswalk': except_fields(group, ('id', 'title', 'kind', 'domain', 'summary', 'not_mapped'))}
        bundle[f'{folder}/sayings.jsonl'] = []
        bundle[f'{folder}/links.jsonl'] = []
    for eidx, entry in enumerate(data['correspondences']):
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
        bundle[f'{folder}/links.jsonl'].append({'saying': saying, 'order': eidx, **except_fields(entry,
            ('id', 'name', 'sense', 'quote', 'source', 'domain', 'group'))})

    bundle[f'{ROSETTA_PASS}/read.json'] = {'id': 'r-rosetta', 'method': 'recalled',
        'rosetta': except_fields(data['rosetta'], {'invariants'}),
        'scope': 'Rosetta paradigm glosses; historical wording and editions are owed.'}
    sayings = bundle[f'{ROSETTA_PASS}/sayings.jsonl'] = []
    links = bundle[f'{ROSETTA_PASS}/links.jsonl'] = []
    for section in SECTIONS:
        order = manifest['wisdoms'][section] = []
        prefix = 'w-' if section == 'invariants' else 'ir-'
        owner = 'WS' if section == 'invariants' else 'SK1'
        for ridx, row in enumerate((data['rosetta'] if section == 'invariants' else data['ir'])[section]):
            fields = dict(row)
            alias = fields.pop('id')
            wid = prefix + slug(alias.lower())
            order.append(wid)
            path = f'wisdoms/{wid}.json'
            require(path not in bundle, f'Ambiguous wisdom alias: {alias}')
            node = bundle[path] = {'id': wid, 'owner': owner, 'aliases': [alias], 'cases': [],
                'name': {lang: fields.pop(f'{lang}_name') for lang in LANGS},
                'statement': {lang: fields.pop(f'plain_{lang}') for lang in LANGS}}
            if section == 'invariants':
                node['crest'] = {'text': fields.pop('classical_zh'), 'coined': True}
                for paradigm, versions in fields.pop('paradigms').items():
                    system = 'rosetta/' + slug(paradigm.replace('_', '-'))
                    bundle[f'systems/{system}.json'] = {'id': system, 'owner': 'WS', 'kind': 'framing', 'paradigm': paradigm}
                    for lang, text in versions.items():
                        for pos, piece in enumerate(fragments(text, list_style=paradigm == 'modern_science')):
                            sid = f's-{alias}-{paradigm.replace("_", "-")}-{lang}-{pos+1}'
                            sayings.append({'id': sid, 'text': '', 'sense': {lang: piece}, 'lang': LANGS[lang],
                                'basis': 'recalled', 'system': system})
                            links.append({'saying': sid, 'wisdom': wid, 'paradigm': paradigm, 'language': lang,
                                          'position': pos, 'relation': 'paradigm-gloss'})
            else:
                node['ir_section'] = section
                node['ir_order'] = ridx
                node['crest'] = {**fields.pop('crest'), 'coined': True}
            require(section != 'normative_commitments' or not fields.get('lean_anchors'), f'{alias}: Firewall 2')
            node.update(fields)

    brk_order = manifest['wisdoms']['breakage_atlas'] = []
    for bidx, row in enumerate(data['ir']['breakage_atlas']):
        wid = f'ir-breakage-{bidx + 1}'
        brk_order.append(wid)
        bundle[f'wisdoms/{wid}.json'] = {
            'id': wid, 'owner': 'SK1', 'register': row['register'],
            'non_canonical': row.get('non_canonical', False), 'cases': [],
            'name': {'en': row['en_title'], 'zh': row['zh_title']},
            'statement': {'en': f"{row['l2_en']} / {row['l3_en']}", 'zh': f"{row['l2_zh']} / {row['l3_zh']}"},
            'lean_anchors': list(row['lean_anchors']), 'record_ids': list(row['record_ids']),
            'quadrant': row['quadrant'], 'l2_en': row['l2_en'], 'l2_zh': row['l2_zh'],
            'l3_en': row['l3_en'], 'l3_zh': row['l3_zh'],
            'ir_section': 'breakage_atlas', 'ir_order': bidx}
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
    crosswalk_dirs = {
        path.rsplit('/', 1)[0]
        for path, val in bundle.items()
        if path.startswith('passes/') and path.endswith('/read.json') and isinstance(val, dict) and 'crosswalk' in val
    }
    found = {
        path for path in bundle
        if path.endswith(('/sayings.jsonl', '/links.jsonl')) and path.rsplit('/', 1)[0] in crosswalk_dirs
    }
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
            fields.pop('order', None)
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


def restore_rosetta(bundle):
    nodes = {wid: bundle[f'wisdoms/{wid}.json'] for wid in bundle[MANIFEST]['wisdoms']['invariants']}
    systems = {path[len('systems/'):-len('.json')]: value for path, value in bundle.items()
               if path.startswith('systems/rosetta/') and path.endswith('.json')}
    restored = daoli_rosetta.assemble_rosetta(
        bundle[f'{ROSETTA_PASS}/read.json']['rosetta'], nodes, systems,
        bundle[f'{ROSETTA_PASS}/sayings.jsonl'], bundle[f'{ROSETTA_PASS}/links.jsonl'])
    order = ['w-' + row['id'] for row in restored['invariants']]
    require(order == bundle[MANIFEST]['wisdoms']['invariants'], 'Rosetta manifest order differs')
    return restored


def _unpack_ir_node(wid, node):
    fields = dict(node)
    if fields.pop('id') != wid or fields.pop('owner') not in ('SK1', 'WS') or fields.pop('cases') != []:
        raise ValueError(f'{wid}: unexpected id, owner or cases')
    fields.pop('ir_section', None)
    fields.pop('ir_order', None)
    alias, = fields.pop('aliases')
    if wid != 'ir-' + alias.lower():
        raise ValueError(f'{wid}: inconsistent alias {alias}')
    name, statement = fields.pop('name'), fields.pop('statement')
    crest = dict(fields.pop('crest'))
    if crest.pop('coined') is not True:
        raise ValueError(f'{wid}: unmarked crest')
    return {'id': alias, **{lang + '_name': name[lang] for lang in LANGS},
            **{'plain_' + lang: statement[lang] for lang in LANGS}, **fields, 'crest': crest}


def restore_ir(bundle):
    ir = dict(bundle['ir.json'])
    for section in SECTIONS[1:]:
        rows = ir[section] = []
        for wid in bundle[MANIFEST]['wisdoms'][section]:
            rows.append(_unpack_ir_node(wid, bundle[f'wisdoms/{wid}.json']))
    brk = ir['breakage_atlas'] = []
    for wid in bundle[MANIFEST]['wisdoms']['breakage_atlas']:
        node = bundle[f'wisdoms/{wid}.json']
        brk.append({
            'quadrant': node['quadrant'], 'en_title': node['name']['en'], 'zh_title': node['name']['zh'],
            'l2_en': node['l2_en'], 'l2_zh': node['l2_zh'], 'l3_en': node['l3_en'], 'l3_zh': node['l3_zh'],
            'lean_anchors': node['lean_anchors'], 'register': node['register'],
            'non_canonical': node.get('non_canonical', False), 'record_ids': node['record_ids']})
    return ir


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


def live_cutover_ready(root=ROOT):
    store = Path(root) / STORE
    return (store / 'ir.json').is_file() and bool(wisdom._crosswalk_systems(store))


def load_live_bundle(root=ROOT):
    """Build a verify/report-compatible bundle view directly from the unified wisdom store."""
    root = Path(root)
    store = root / STORE
    bundle = {}
    for path in sorted(store.rglob('*')):
        if not path.is_file() or path.suffix not in ('.json', '.jsonl'):
            continue
        rel = path.relative_to(store).as_posix()
        if rel.startswith(('history/', 'pages/')) or rel in ('registry.json', 'schema.json'):
            continue
        if path.suffix == '.jsonl':
            bundle[rel] = [json.loads(line) for line in path.read_text(encoding='utf-8').splitlines() if line.strip()]
        else:
            bundle[rel] = read_json(path)
    crosswalk_sys = [
        (node.get('order', 0), rel[len('systems/'):-len('.json')])
        for rel, node in bundle.items()
        if rel.startswith('systems/') and isinstance(node, dict) and 'group' in node and 'pass' in node]
    crosswalk_sys.sort()
    crosswalk_entries = []
    for _, sid in crosswalk_sys:
        pdir = bundle[f'systems/{sid}.json']['pass']
        for lk in bundle[f'{pdir}/links.jsonl']:
            crosswalk_entries.append((lk.get('order', len(crosswalk_entries)), lk['saying'].removeprefix('s-')))
    crosswalk_entries.sort()
    rosetta_data = daoli_rosetta.load_store_rosetta(root)
    wisdoms_map = {'invariants': ['w-' + slug(row['id'].lower()) for row in rosetta_data['invariants']]}
    for sec in IR_SECTIONS:
        sec_nodes = [
            (node.get('ir_order', 0), rel[len('wisdoms/'):-len('.json')])
            for rel, node in bundle.items()
            if rel.startswith('wisdoms/ir-') and isinstance(node, dict) and node.get('ir_section') == sec]
        sec_nodes.sort()
        wisdoms_map[sec] = [wid for _, wid in sec_nodes]
    _, source_sha = snapshot(root)
    bundle[MANIFEST] = {
        'crosswalk_order': [ident for _, ident in crosswalk_entries],
        'systems': [sid for _, sid in crosswalk_sys],
        'wisdoms': wisdoms_map,
        'source_sha256': source_sha}
    return bundle


def verify(root=ROOT, bundle=None):
    root = Path(root)
    original, _ = snapshot(root)
    archive_group_ids = {group['id'] for group in original['groups']}
    if bundle is None:
        bundle = load_live_bundle(root) if live_cutover_ready(root) else project(original)

    def bijection():
        rows = [row for row in restore_entries(bundle) if row.get('group') in archive_group_ids]
        require(len(rows) == 1187 and rows == original['correspondences'], 'Crosswalk count or payload differs')

    def absent():
        groups = [group for group in restore_groups(bundle) if group.get('id') in archive_group_ids]
        require(len(groups) == 28 and groups == original['groups'], 'Group metadata or absent list differs')

    def paradigms():
        restored = restore_rosetta(bundle)
        errors = daoli_rosetta.verify_data(restored, root)
        require(not errors, '; '.join(errors))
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
        crest_wids = {wid for section in SECTIONS for wid in bundle[MANIFEST]['wisdoms'][section]}
        for wid in crest_wids:
            path = f'wisdoms/{wid}.json'
            node = bundle[path]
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
    crest_nodes = {section: manifest['wisdoms'][section] for section in SECTIONS}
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
        'coined_crests': sum(map(len, crest_nodes.values())), 'pages': len(PAGES)},
        'source_sha256': {path.name: manifest['source_sha256'][path.name] for path in SOURCES.values()},
        'group_source_sha256': manifest['source_sha256'][GROUPS.name],
        'schema_gaps': {'crosswalk_saying': extensions(sayings, {'id', 'text', 'lang', 'system', 'basis', 'sense', 'work', 'locator'}),
            'crosswalk_link': extensions(links, {'saying', 'relation'}),
            'crosswalk_read': field_paths(read['crosswalk'] for read in reads),
            'structured_absent': field_paths(item for read in reads for item in read['absent']),
            'system': ['group', 'domain', 'kind', 'pass', 'order'], 'paradigm_link': ['paradigm', 'language', 'position'],
            **{key: extensions((bundle[f'wisdoms/{wid}.json'] for wid in ids),
                               {'id', 'owner', 'name', 'statement', 'aliases', 'crest', 'cases'}) for key, ids in nodes.items()},
            'ir_crest': ['canonical'],
            'store_headers': {'ir': field_paths([bundle['ir.json']]),
                              'rosetta': field_paths([bundle[f'{ROSETTA_PASS}/read.json']['rosetta']])},
            'representation': ['source.basis: read-in-repo maps to cited, not verified stored; ai-knowledge and unverified-recollection both map to recalled',
                'relation: preserve null; targets can be multiple, non-record, or absent; no inferred wisdom or case role',
                'same_as: retain unresolved pairs, not asserted parallel derivations',
                'absent: preserve structured not_mapped items including why',
                'paradigm-gloss links order localized sense fragments in the Rosetta framing systems; historical text owed',
                'preserve source section and array order; shared Lean anchors alone do not establish wisdom identity']},
        'checks': checks}


def cutover(root=ROOT):
    """Apply Stage 4B unified wisdom store cutover idempotently inside root."""
    root = Path(root)
    store = root / STORE
    history = root / HISTORY
    original, hashes = snapshot(root)
    bundle = project(original)
    checks = verify(root, bundle)
    failing = [name for name, res in checks.items() if not res['passed']]
    require(not failing, 'Refusing cutover; verification failed: ' + ', '.join(failing))

    crosswalk_prefixes = tuple(f'systems/{s}.json' for s in bundle[MANIFEST]['systems'])
    crosswalk_pass_prefixes = tuple(bundle[f'systems/{s}.json']['pass'] + '/' for s in bundle[MANIFEST]['systems'])
    for rel, value in bundle.items():
        if rel == 'ir.json' or rel.startswith('wisdoms/ir-') or rel in crosswalk_prefixes or rel.startswith(crosswalk_pass_prefixes):
            write_bundle_file(store / rel, value)

    history.mkdir(parents=True, exist_ok=True)
    provenance = {
        'stage': 'Row WS Stage 4B',
        'date': '2026-12-06',
        'retired_sources': [],
    }
    for rel_path in [*SOURCES.values(), GROUPS]:
        src = root / rel_path
        dst = history / rel_path.name
        if src.is_file():
            raw = src.read_bytes()
            dst.write_bytes(raw)
        else:
            raw = dst.read_bytes()
        digest = hashlib.sha256(raw).hexdigest()
        require(digest == hashes[rel_path.name], f'Archive digest mismatch for {rel_path.name}')
        provenance['retired_sources'].append({
            'retired_path': rel_path.as_posix(),
            'frozen_path': (HISTORY / rel_path.name).as_posix(),
            'bytes': len(raw),
            'sha256': digest,
        })
    write_bundle_file(history / 'PROVENANCE.json', provenance)
    for rel_path in [*SOURCES.values(), GROUPS]:
        src = root / rel_path
        if src.is_file():
            src.unlink()
    return checks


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
    parser.add_argument('--cutover', action='store_true', help='apply Stage 4B unified store cutover and archive retired JSONs')
    parser.add_argument('--out', type=Path, help='export verified projection into a new or empty staging directory')
    args = parser.parse_args(argv)
    try:
        if args.cutover:
            checks = cutover(ROOT)
            bundle = load_live_bundle(ROOT)
        else:
            bundle = load_live_bundle(ROOT) if live_cutover_ready(ROOT) else migrate(ROOT)
            checks = verify(ROOT, bundle)
    except (OSError, ValueError, KeyError, TypeError) as error:
        parser.exit(1, f'Invalid migration source: {error}\n')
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
