#!/usr/bin/env python3
"""Record stores: the repository's convention for data that many sessions write at once.

A store is a folder of one kind of record. Each file has one writer; nothing is deleted (a record is retired by marking
or moving it); every view over a store is derived and never committed by a writer; text is normalized only where the
store's kind says so (verbatim kinds, such as Ren's words and sayings' text, never); and strict skips a store only where
it builds nothing from that store except views the train writes. Agreed between row WS (the wisdom store) and row NS
(the board as stores), 30 November 2026; designs at
_process/research/2026-10-05-generative-foundation-review/root-foundation/development/ws-wisdom-sayings-2026-11-29/DESIGN.md
and _process/research/2026-10-05-repository-reconciliation/architecture/ns/DESIGN.md.

    python3 -B tools/research/stores.py which <path> ...        the store each path is in
    python3 -B tools/research/stores.py owners <rev>|<a>..<b>   commits that change another owner's records
    python3 -B tools/research/stores.py commit -F <msg> -- <path> ...
        one command: checks the paths are in stores and owned by the subject's row, then `git commit --only`

Git cannot tell sessions apart (every commit is authored by Ren), so the owner check reads the row a commit's subject
names ("Row WT: ...", "Claim row DT: ..."): it flags each existing record the commit changes whose owner is another row,
unless the message gives a reason ("Reason:"). Where a subject names no row, it flags a commit that changes existing
records of two or more owners. Additions are never flagged. Standard library only. AI-written.
"""
import argparse
import fnmatch
import json
import os
import re
import subprocess
import sys
from dataclasses import dataclass, field

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


@dataclass(frozen=True)
class Store:
    name: str
    globs: tuple
    kind: str
    grain: str                      # 'record': one record per file; 'pass': one writer's folder, one record per line
    strict_skips: bool              # strict builds nothing from it except the train's views
    verbatim: bool = False          # never normalized
    owner: str = ''                 # how a record's owner is read: 'read.json' (a pass's reader row), 'field:<name>' (JSON), 'front:<name>' (front matter), or ''
    link_base: str = ''             # the folder a record's relative links resolve from, where not its own
    notes: tuple = field(default_factory=tuple)
    strict_skips_added: bool = False  # strict does not read a record added here: what an addition changes is only the
                                      # six directory indexes, which a landing writes (row NS stage 3)


STORES = (
    Store('results', ('theories/becoming/results/records/*.json',), 'result record', 'record', strict_skips=False,
          notes=('strict reads the records directly: they feed the register, the atlas and the record pages',)),
    Store('filings', ('sources/15-*/*.md', 'sources/16-*/*.md'), "Ren's words", 'record', strict_skips=False, verbatim=True,
          strict_skips_added=True,
          notes=('strict reads a changed filing (records cite them) but not an added one, which no record can cite yet: '
                 'a render with one added changes only the six directory indexes (row NS stage 3); never a .lean file',)),
    Store('wisdom-passes', ('theories/becoming/results/wisdom/passes/*/*',), 'reading pass', 'pass', strict_skips=True,
          verbatim=True, owner='read.json'),
    Store('wisdom-nodes', ('theories/becoming/results/wisdom/wisdoms/*.json', 'theories/becoming/results/wisdom/systems/*.json',
                           'theories/becoming/results/wisdom/systems/*/*.json'),
          'wisdom or system', 'record', strict_skips=True, owner='field:owner'),
    Store('wisdom-checks', ('theories/becoming/results/wisdom/checks/*',), "a second reader's verdicts", 'pass',
          strict_skips=True, owner='field:owner'),
    Store('wisdom-divergence-kinds', ('theories/becoming/results/wisdom/divergence_kinds/*',), 'divergence kind classifications', 'pass',
          strict_skips=True, owner='field:owner'),
    Store('wisdom-maps', ('theories/becoming/results/wisdom/maps/*.json',), "a law's map: the situations its laws tell apart",
          'record', strict_skips=True, owner='field:owner'),
    Store('wisdom-registry', ('theories/becoming/results/wisdom/registry.json', 'theories/becoming/results/wisdom/ir.json'),
          'closed lists', 'record', strict_skips=True),
    # The work board (row NS, stage 1): one file per open row and per Queue clause; the page is a view of them
    # (tools/research/board.py). Links in every board file are written relative to the page's folder, _process/.
    Store('board-rows', ('_process/board/rows/*.md', '_process/board/closed/*.md'), 'board row', 'record',
          strict_skips=True, owner='front:item', link_base='_process'),
    Store('board-queue', ('_process/board/queue/*.md', '_process/board/queue/archive/*.md'), 'Queue clause', 'record',
          strict_skips=True, link_base='_process',
          notes=('the lander turns its clause from head to landed; tools/research/board.py check keeps the rest',)),
    Store('board-pages', ('_process/board/*.md',), "the board page's prose", 'record', strict_skips=True,
          link_base='_process'),
)
ROW = re.compile(r'^\s*(?:claim\s+)?row\s+([A-Z][A-Z0-9]*(?:-[A-Z0-9]+)*)\b', re.I)
VALID_REGISTERS = ('formal', 'empirical', 'normative', 'translation')


def store_of(path):
    """The store a repository path is in, or None."""
    p = path.replace(os.sep, '/')
    for s in STORES:
        if any(fnmatch.fnmatchcase(p, g) for g in s.globs):
            return s
    return None


def strict_unread_added():
    """The globs whose additions strict does not read: every store it skips, and the stores whose additions it skips."""
    return tuple(sorted(set(strict_unread()) | {g for s in STORES if s.strict_skips_added for g in s.globs}))


def strict_unread():
    """The globs strict does not read: the stores it builds nothing from except the train's views."""
    out = []
    for s in STORES:
        if s.strict_skips:
            out += [g.rsplit('/', 1)[0] + '/**' if g.endswith('/*') or g.endswith('*.json') else g for g in s.globs]
    return tuple(sorted(set(out)))


def _row_of(text):
    m = re.search(r'\b(?:row\s+)?([A-Z]{2}[A-Z0-9]*)\b', text or '')
    return m.group(1) if m else None


def owner_of(path, root=ROOT, rev=None):
    """The row that owns a record, as its store says, at a revision (default: the working tree), or None."""
    s = store_of(path)
    if not s or not s.owner:
        return None

    def read(p):
        if rev:
            r = subprocess.run(['git', '-C', root, 'show', f'{rev}:{p}'], capture_output=True)
            return r.stdout.decode('utf-8', 'replace') if r.returncode == 0 else None
        fp = os.path.join(root, p)
        if not os.path.isfile(fp):
            return None
        with open(fp, encoding='utf-8') as fh:
            return fh.read()
    if s.owner == 'read.json':
        meta = read(os.path.dirname(path) + '/read.json')
        try:
            d = json.loads(meta) if meta else {}
        except json.JSONDecodeError:
            d = {}
        m = re.match(r'r-([a-z][a-z0-9]*)-', str(d.get('id') or ''))     # the pass id names its row: r-<row>-<slug>
        return d.get('owner') or (m.group(1).upper() if m else None) or _row_of(str(d.get('reader') or ''))
    if s.owner.startswith('front:'):
        body = read(path)
        if not body or not body.startswith('---\n') or '\n---\n' not in body:
            return None
        head = body[4:body.index('\n---\n')]
        return next((line.split(': ', 1)[1] for line in head.splitlines() if line.startswith(s.owner[6:] + ': ')), None)
    if s.owner.startswith('field:'):
        body = read(path)
        try:
            return (json.loads(body) or {}).get(s.owner[6:]) if body else None
        except json.JSONDecodeError:
            if s.grain == 'pass' and body:
                for line in body.splitlines():
                    if line.strip():
                        try:
                            return (json.loads(line) or {}).get(s.owner[6:])
                        except json.JSONDecodeError:
                            return None
            return None
    return None


def register_of(path, root=ROOT, rev=None):
    """The mutually exclusive register ('formal'|'empirical'|'normative'|'translation') of a wisdom-store JSON record, or None."""
    s = store_of(path)
    if not s or not s.name.startswith('wisdom-'):
        return None
    if rev:
        r = subprocess.run(['git', '-C', root, 'show', f'{rev}:{path}'], capture_output=True)
        body = r.stdout.decode('utf-8', 'replace') if r.returncode == 0 else None
    else:
        fp = os.path.join(root, path)
        if not os.path.isfile(fp):
            return None
        with open(fp, encoding='utf-8') as fh:
            body = fh.read()
    if not body:
        return None
    try:
        data = json.loads(body)
    except json.JSONDecodeError:
        return None
    reg = data.get('register') if isinstance(data, dict) else None
    return reg if isinstance(reg, str) and reg in VALID_REGISTERS else None


def owner_flags(rev, root=ROOT):
    """For one commit: the existing records it changes whose owner the rule flags, with the reason for each."""
    msg = subprocess.run(['git', '-C', root, 'log', '-1', '--format=%B', rev], capture_output=True, check=True).stdout.decode()
    subject = msg.splitlines()[0] if msg else ''
    m = ROW.match(subject)
    row = m.group(1).upper() if m else None
    if re.search(r'^\s*Reason:', msg, re.M):
        return []
    out = subprocess.run(['git', '-C', root, 'diff-tree', '--no-commit-id', '-r', '--name-status', '-M', f'{rev}^', rev],
                         capture_output=True, check=True).stdout.decode().splitlines()
    changed = []
    for line in out:
        parts = line.split('\t')
        status, paths = parts[0], parts[1:]
        if status.startswith('A'):
            continue                                  # an addition is never flagged
        old = paths[0]
        if store_of(old) is None:
            continue
        changed.append((old, owner_of(old, root, rev=f'{rev}^')))
    if row:
        return [(p, o, f'owned by row {o}, changed under row {row}') for p, o in changed if o and o.upper() != row]
    owners = {o for _, o in changed if o}
    if len(owners) > 1:
        return [(p, o, f'one commit with no row in its subject changes records of rows {", ".join(sorted(owners))}')
                for p, o in changed if o]
    return []


def commits(spec, root=ROOT):
    if '..' in spec:
        out = subprocess.run(['git', '-C', root, 'rev-list', '--reverse', '--no-merges', spec], capture_output=True, check=True).stdout
        return out.decode().split()
    return [spec]


def commit(paths, message, root=ROOT, dry=False):
    """Commit exactly these paths in one command, after checking they are in stores and owned by the subject's row."""
    subject = message.splitlines()[0] if message else ''
    m = ROW.match(subject)
    row = m.group(1).upper() if m else None
    problems = []
    for p in paths:
        s = store_of(p)
        if s is None:
            problems.append(f'{p}: in no declared store')
            continue
        o = owner_of(p, root)
        if row and o and o.upper() != row and not re.search(r'^\s*Reason:', message, re.M):
            problems.append(f'{p}: owned by row {o}, and the subject names row {row}; give a "Reason:" line or leave it')
    if problems:
        return 1, problems
    known = set(subprocess.run(['git', '-C', root, 'ls-files', '-z', '--', *paths], capture_output=True,
                               check=True).stdout.decode().split('\0'))
    new = [p for p in paths if p not in known and os.path.exists(os.path.join(root, p))]
    if dry:
        return 0, ['would commit: ' + ' '.join(paths) + (f' (new: {" ".join(new)})' if new else '')]
    if new:      # `commit --only` takes only paths git knows: mark the new ones as intended, these paths and no others
        subprocess.run(['git', '-C', root, 'add', '-N', '--', *new], capture_output=True, check=True)
    r = subprocess.run(['git', '-C', root, 'commit', '--only', '-F', '-', '--', *paths], input=message.encode(), capture_output=True)
    if r.returncode and new:     # leave the index as it was found
        subprocess.run(['git', '-C', root, 'rm', '-q', '--cached', '--', *new], capture_output=True)
    return r.returncode, [r.stdout.decode() + r.stderr.decode()]


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    sub = ap.add_subparsers(dest='command', required=True)
    w = sub.add_parser('which')
    w.add_argument('paths', nargs='+')
    o = sub.add_parser('owners')
    o.add_argument('spec')
    c = sub.add_parser('commit')
    c.add_argument('-F', dest='file', required=True, help='the commit message file ("-" for stdin)')
    c.add_argument('--dry', action='store_true')
    c.add_argument('paths', nargs='+')
    a = ap.parse_args(argv)
    if a.command == 'which':
        for p in a.paths:
            s = store_of(p)
            print(f'{p}\t{s.name if s else "-"}\t{"strict skips" if s and s.strict_skips else ""}')
        return 0
    if a.command == 'owners':
        n = 0
        for rev in commits(a.spec):
            for p, owner, why in owner_flags(rev):
                n += 1
                print(f'{rev[:9]}\t{p}\t{why}')
        print(f'{n} flagged')
        return 1 if n else 0
    if a.file == '-':
        msg = sys.stdin.read()
    else:
        with open(a.file, encoding='utf-8') as fh:
            msg = fh.read()
    code, lines = commit(a.paths, msg, dry=a.dry)
    for line in lines:
        print(line.rstrip())
    return code


if __name__ == '__main__':
    sys.exit(main())
