#!/usr/bin/env python3
"""The work board as record stores and a view (row NS, stage 1).

The board page, `_process/BECOMING-WORKBOARD.md`, is assembled from files under `_process/board/`, each with one writer:

    rows/<ID>.md                one open claim: front matter (item, order), then its table line
    closed/<ID>.md              a row that left the table (landed, dropped, lapsed), moved here whole
    queue/<UTC>-<ID>.md         one Queue clause: front matter (item, state: head | waiting | landed | left), then its text
    queue/archive/<same name>   a landed or left clause moved out of the Queue line, unchanged
    order.md                    the closing paragraph of the Queue line, before "Current queue head:"
    head.md rules.md now.md claims.md landing.md precision.md decisions.md   the page's prose, in order

The page is a view. It is git-ignored and written read-only by `board.py view`, which the git hooks run after every
commit, merge, checkout and rewrite in every worktree (`board.py install-hooks`). An edit made to the view is never lost:
the next `view` moves it to `tmp/board-unincorporated/` and says so. `board.py view --rev main` prints main's board from
git objects, with no checkout.

Why: on 29 November 2026, 86 commits wrote the one board file; three carried another session's uncommitted row, and a
script that truncated it emptied every session's edits at once. With one writer per file, what sessions add commutes and
a commit can name exactly its own paths. Ren's "Yes, agree" of 30 November 2026 to truth as text files with one writer
each and pages written only by the batch; design:
_process/research/2026-10-05-repository-reconciliation/architecture/ns/DESIGN.md. Standard library only. AI-written.

    python3 -B tools/research/board.py view [--rev REV] [--quiet]   write the view (or print REV's)
    python3 -B tools/research/board.py check [--base main]          the per-file rules (the gate's `board` check)
    python3 -B tools/research/board.py split --rev REV --out DIR    split a board page into store files (a dry run)
    python3 -B tools/research/board.py cutover -m MSG               split the tracked page and commit it, once, at the cut-over
    python3 -B tools/research/board.py absorb FILE --only ID        take row ID's line from an old board page into rows/
    python3 -B tools/research/board.py install-hooks                one line in each of the four shared git hooks
"""
from __future__ import annotations

import argparse
import datetime as _dt
import hashlib
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BOARD = '_process/BECOMING-WORKBOARD.md'
FOLDER = '_process/board'
LINK_BASE = '_process'                     # links in every board file are written relative to the page's folder
QUEUE = '- **Queue:** '
HEAD_TAIL = ' Current queue head: '
ROWS_MARK = '<!-- board: the open rows, one file each in rows/ -->'
QUEUE_MARK = '<!-- board: the Queue line, one file per clause in queue/ -->'
PAGES = ('head', 'rules', 'now', 'claims', 'landing', 'precision', 'decisions')
MARKERS = (None, '## Rules', '## Now', '## Open claims', '<a id="落地队列--landing-queue"></a>',
           '## Batched precision pass, next edition', '## Decisions pending Ren')
HEADINGS = ('## Rules', '## Now', '## Open claims', '## Landing queue', '## Decisions pending Ren')
STATES = ('head', 'waiting', 'landed', 'left')
MOVES = {'waiting': {'head', 'landed', 'left'}, 'head': {'waiting', 'landed', 'left'}, 'landed': set(), 'left': set()}
QUEUE_NAME = re.compile(r'^(\d{8}T\d{6}Z)-([A-Za-z0-9][A-Za-z0-9-]*)\.md$')
ITEM = re.compile(r'^[A-Za-z0-9][A-Za-z0-9-]*$')
HOOKS = ('post-commit', 'post-merge', 'post-checkout', 'post-rewrite')
KEEP = ('closed/.gitkeep', 'queue/archive/.gitkeep')
HOOK_LINE = ('[ -f tools/research/board.py ] && [ -d _process/board ] && '
             'python3 -B tools/research/board.py view --quiet || true  # row NS: the board view')
# The board's own rules 4 and 5, as the cut-over changes them (each old sentence must still stand, or nothing is written).
RULE_EDITS = (
    ('Update your row when ownership changes, or when the item lands or is dropped. Landed rows move to the history file '
     'in the landing commit; the open-claims table holds only open items.',
     'Your row is one file, `_process/board/rows/<ID>.md`: update it when ownership changes, or when the item lands or '
     'is dropped. A landed or dropped row moves to `_process/board/closed/` with `git mv`, and to the history file as '
     'before, in the landing commit; the open-claims table holds only open items.'),
    ('Edit the board and other shared files in your own worktree: an uncommitted edit in the shared checkout blocks a '
     'fast-forward and is swept into the next commit of that file.',
     'The board is files with one writer each under `_process/board/`, and this page is their view, rewritten by the git '
     'hooks ([how](RESULT-WORKFLOW.md#integration-and-concurrent-sessions)): claim by adding your row\'s file, put a head '
     'or waiting clause in a new queue file, and commit only your own paths. Edit other shared files in your own '
     'worktree: an uncommitted edit in the shared checkout blocks a fast-forward and is swept into the next commit of '
     'that file.'),
)
GENERATED = ('> *Generated by `tools/research/board.py` from [`board/`](board/): one file per row and per Queue clause, each '
             'with one writer. Edit your row at `_process/board/rows/<ID>.md` and commit it with '
             '`git commit --only -- <it>`; an edit made here is moved to `tmp/board-unincorporated/`.*')


def git(*args, root=ROOT, check=True) -> str:
    r = subprocess.run(['git', '-C', str(root), *args], capture_output=True)
    if check and r.returncode:
        raise RuntimeError(f'git {" ".join(args)}: {r.stderr.decode(errors="replace").strip()}')
    return r.stdout.decode('utf-8', 'replace')


# --- one file -------------------------------------------------------------------------------------------------------

def front(fields: dict) -> str:
    return '---\n' + ''.join(f'{k}: {v}\n' for k, v in fields.items()) + '---\n'


def parse(text: str) -> tuple[dict, str]:
    """A board file's front matter and body. The body is everything after the closing `---` line."""
    if not text.startswith('---\n'):
        raise ValueError('no front matter')
    end = text.index('\n---\n', 3)
    fields = {}
    for line in text[4:end].splitlines():
        key, sep, value = line.partition(': ')
        if not sep:
            raise ValueError(f'front matter line {line!r}')
        fields[key] = value
    return fields, text[end + 5:]


# --- the files of a revision or of the working tree ------------------------------------------------------------------

class Files:
    """The board's files as {path relative to FOLDER: text}, from the working tree or from a revision."""

    def __init__(self, root=ROOT, rev=None):
        self.root, self.rev = Path(root), rev
        self._oids: dict[str, str] = {}
        self._cache: dict[str, str] | None = None
        if rev:
            listed = git('ls-tree', '-r', '-z', rev, '--', FOLDER, root=root, check=False).split('\0')
            for entry in listed:
                if not entry or '\t' not in entry:
                    continue
                meta, path = entry.split('\t', 1)
                if not (path.startswith(FOLDER + '/') and path.endswith('.md')):
                    continue
                parts = meta.split(' ')
                if len(parts) == 3 and parts[1] == 'blob':
                    self._oids[path[len(FOLDER) + 1:]] = parts[2]
            self.paths = sorted(self._oids)
        else:
            base = self.root / FOLDER
            self.paths = sorted(p.relative_to(base).as_posix() for p in base.rglob('*.md')) if base.is_dir() else []

    def exists(self) -> bool:
        return bool(self.paths)

    def _load_all(self) -> None:
        """Batch-load all revision blobs in one `git cat-file --batch` call instead of one `git show` per file."""
        if not self._oids:
            self._cache = {}
            return
        unique_oids = list(dict.fromkeys(self._oids.values()))
        payload = ('\n'.join(unique_oids) + '\n').encode('ascii')
        proc = subprocess.run(['git', '-C', str(self.root), 'cat-file', '--batch'], input=payload, capture_output=True)
        if proc.returncode:
            raise RuntimeError(f'git cat-file --batch: {proc.stderr.decode(errors="replace").strip()}')
        raw = proc.stdout
        by_oid: dict[str, str] = {}
        pos, total = 0, len(raw)
        while pos < total:
            nl = raw.find(b'\n', pos)
            if nl < 0:
                break
            header = raw[pos:nl].decode('ascii', 'replace')
            if header.endswith(' missing'):
                pos = nl + 1
                continue
            parts = header.rsplit(' ', 2)
            if len(parts) != 3:
                raise RuntimeError(f'unexpected cat-file header: {header!r}')
            oid, _kind, size_str = parts
            size = int(size_str)
            start = nl + 1
            by_oid[oid] = raw[start:start + size].decode('utf-8', 'replace')
            pos = start + size + 1
        self._cache = {rel: by_oid[oid] for rel, oid in self._oids.items() if oid in by_oid}

    def read(self, rel: str) -> str:
        if self.rev:
            if self._cache is None:
                self._load_all()
            if self._cache is not None and rel in self._cache:
                return self._cache[rel]
            return git('show', f'{self.rev}:{FOLDER}/{rel}', root=self.root)
        return (self.root / FOLDER / rel).read_text(encoding='utf-8')

    def under(self, folder: str) -> list[str]:
        return [p for p in self.paths if p.startswith(folder + '/') and '/' not in p[len(folder) + 1:]]


def rows(files: Files) -> list[tuple[dict, str, str]]:
    """The open rows, in table order: (front matter, body, path)."""
    out = [(*parse(files.read(p)), p) for p in files.under('rows')]
    return sorted(out, key=lambda r: (int(r[0].get('order', 0)), r[0].get('item', '')))


def clauses(files: Files) -> list[tuple[dict, str, str]]:
    """The Queue clauses still on the line, in file-name order (their UTC time): (front matter, body, path)."""
    return [(*parse(files.read(p)), p) for p in files.under('queue')]


def view(root=ROOT, rev=None, files: Files | None = None) -> str:
    """The board page, assembled. Rows go where claims.md marks them; on the Queue line every clause but the heads,
    then order.md, then the heads after "Current queue head:" ("Open" when none)."""
    files = files or Files(root, rev)
    page = {name: files.read(name + '.md') for name in PAGES}
    table = ''.join(body for _, body, _ in rows(files))
    qs = clauses(files)
    line = ' '.join(body.rstrip('\n') for meta, body, _ in qs if meta.get('state') != 'head')
    heads = ' '.join(body.rstrip('\n') for meta, body, _ in qs if meta.get('state') == 'head') or 'Open'
    order = files.read('order.md').rstrip('\n')
    queue = QUEUE + ' '.join(x for x in (line, order) if x) + HEAD_TAIL + heads + '.\n'
    for name, mark, body in (('claims', ROWS_MARK, table), ('now', QUEUE_MARK, queue)):
        if page[name].count(mark + '\n') != 1:
            raise ValueError(f'{name}.md must hold the line {mark!r} once')
        page[name] = page[name].replace(mark + '\n', body, 1)
    return ''.join(page[name] for name in PAGES)


# --- splitting a page into files ---------------------------------------------------------------------------------------

def slug(cell: str) -> str:
    m = re.match(r'\*\*([A-Za-z0-9][A-Za-z0-9-]*):', cell)
    if m:
        return m.group(1)
    return re.sub(r'[^A-Za-z0-9]+', '-', cell.strip('* ')).strip('-')[:40].lower()


def split(text: str, stamp: str = '00000000T000000Z') -> dict[str, str]:
    """A board page as store files {path relative to FOLDER: text}. Every clause landed before the split is one legacy
    queue file, verbatim; the head, if one is held, its own file. `view` of the result gives the page back byte for byte."""
    lines = text.split('\n')
    for marker in MARKERS[1:]:
        if lines.count(marker) != 1:
            raise ValueError(f'the page must have the line {marker!r} exactly once')
    starts = [0] + [lines.index(m) for m in MARKERS[1:]]
    if starts != sorted(starts):
        raise ValueError('the page\'s sections are out of order')
    ends = starts[1:] + [len(lines)]
    part = {name: '\n'.join(lines[a:b]) + ('\n' if b < len(lines) else '') for name, a, b in zip(PAGES, starts, ends)}
    out = {}
    # Now: the Queue bullet becomes the queue files and order.md.
    now = part['now'].split('\n')
    at = [i for i, line in enumerate(now) if line.startswith(QUEUE)]
    if len(at) != 1:
        raise ValueError('the page must have exactly one Queue line')
    q = now[at[0]][len(QUEUE):]
    if not q.endswith('.') or q.count(HEAD_TAIL) != 1:
        raise ValueError('the Queue line must end "Current queue head: … ."')
    q, head = q[:q.index(HEAD_TAIL)], q[q.index(HEAD_TAIL) + len(HEAD_TAIL):-1]
    cut = next((q.find(m) for m in ('Earlier landed clauses', 'Then, in the ') if q.find(m) > 0), -1)
    landed, order = (q[:cut].rstrip(' '), q[cut:]) if cut > 0 else ('', q)
    if landed and landed + ' ' + order != q:
        raise ValueError('the clauses and the closing order are not joined by one space')
    if landed:
        out[f'queue/{stamp}-before-cutover.md'] = front({'item': 'before-cutover', 'state': 'landed'}) + landed + '\n'
    if head != 'Open':
        item = slug('**' + head.split(' ', 1)[0].removesuffix("'s") + ':')
        out[f'queue/{stamp}-{item}.md'] = front({'item': item, 'state': 'head'}) + head + '\n'
    out['order.md'] = order + '\n'
    now[at[0]] = QUEUE_MARK
    out['now.md'] = '\n'.join(now)
    # Open claims: the preamble to the table's separator, then one file per row.
    claims = part['claims'].split('\n')
    sep = next(i for i, line in enumerate(claims) if line.startswith('|---'))
    body = [i for i in range(sep + 1, len(claims)) if claims[i].startswith('| ')]
    if body != list(range(sep + 1, sep + 1 + len(body))):
        raise ValueError('the open rows are not contiguous')
    seen = set()
    for n, i in enumerate(body):
        item = slug(claims[i].split(' | ')[0][2:])
        if item in seen or not ITEM.match(item):
            raise ValueError(f'row id {item!r} is repeated or malformed')
        seen.add(item)
        out[f'rows/{item}.md'] = front({'item': item, 'order': n + 1}) + claims[i] + '\n'
    rest = claims[body[-1] + 1:] if body else claims[sep + 1:]
    out['claims.md'] = '\n'.join(claims[:sep + 1] + [ROWS_MARK] + rest)
    for name in ('head', 'rules', 'landing', 'precision', 'decisions'):
        out[name + '.md'] = part[name]
    return out


class Mapping(Files):
    """Store files held in memory, for a split before anything is written."""

    def __init__(self, files: dict):
        self.rev, self.data, self.paths = None, files, sorted(files)

    def read(self, rel: str) -> str:
        return self.data[rel]


# --- the view on disk ------------------------------------------------------------------------------------------------

def record_path(root=ROOT) -> Path:
    """Where this worktree keeps the digest of the view it last wrote (inside its own git directory)."""
    return Path(git('rev-parse', '--path-format=absolute', '--git-path', 'board-view.sha256', root=root).strip())


def write_view(root=ROOT, quiet=False) -> dict:
    """Write the view at the board's path. When `BOARD` is tracked in git and `quiet` is True (git hooks), skip
    overwriting so feature-branch commits and merge-train merges do not dirty a tracked file; run `board.py view`
    explicitly (`quiet=False`) to refresh the committed snapshot. When untracked, write read-only and preserve any
    manual edits to `tmp/board-unincorporated/`."""
    root = Path(root)
    files = Files(root)
    if not files.exists():
        return {'written': False, 'reason': f'no {FOLDER}/ here (before the cut-over)'}
    tracked = bool(git('ls-files', '--', BOARD, root=root, check=False).strip())
    if quiet and tracked:
        return {'written': False, 'reason': 'tracked_hook_skip'}
    page = view(files=files)
    target, record = root / BOARD, record_path(root)
    moved = None
    if target.exists():
        current = target.read_bytes()
        last = record.read_text().strip() if record.exists() else None
        if current != page.encode() and hashlib.sha256(current).hexdigest() != last:
            aside = root / 'tmp' / 'board-unincorporated'
            aside.mkdir(parents=True, exist_ok=True)
            moved = aside / (_dt.datetime.now(_dt.timezone.utc).strftime('%Y%m%dT%H%M%SZ') + '-BECOMING-WORKBOARD.md')
            moved.write_bytes(current)
        if current == page.encode():
            record.write_text(hashlib.sha256(current).hexdigest() + '\n')
            return {'written': False, 'reason': 'current', 'moved_aside': None}
        target.chmod(0o644)
    target.write_text(page, encoding='utf-8')
    target.chmod(0o644 if tracked else 0o444)
    record.write_text(hashlib.sha256(page.encode()).hexdigest() + '\n')
    if moved and not quiet:
        print(f'board: the page held an edit made to the view; kept at {moved.relative_to(root)}. '
              f'Move what it adds into {FOLDER}/rows/<ID>.md.', file=sys.stderr)
    return {'written': True, 'moved_aside': str(moved.relative_to(root)) if moved else None}


def install_hooks(root=ROOT) -> list[str]:
    """Append the view line to the four hooks in the repository's shared hooks folder, once."""
    hooks = Path(git('rev-parse', '--path-format=absolute', '--git-path', 'hooks', root=root).strip())
    hooks.mkdir(parents=True, exist_ok=True)
    changed = []
    for name in HOOKS:
        path = hooks / name
        text = path.read_text() if path.exists() else '#!/bin/sh\n'
        if HOOK_LINE not in text:
            path.write_text(text.rstrip('\n') + '\n' + HOOK_LINE + '\n')
            changed.append(name)
        path.chmod(path.stat().st_mode | 0o111)
    return changed


# --- the cut-over and the absorb of an old page -----------------------------------------------------------------------

def cutover(message: str, root=ROOT) -> dict:
    """Once, in a queue gap, in the lander's own worktree with nothing staged: split the tracked page into store files,
    check the view gives it back byte for byte, add the view's notice line, untrack the page, ignore it, commit exactly
    that, install the hooks and write the view. (A later `git commit -- <the page's path>` would take the view back in,
    so the cut-over commits by itself.)"""
    root = Path(root)
    if Files(root).exists():
        raise SystemExit(f'{FOLDER}/ exists: the cut-over has run')
    if git('status', '--porcelain', '--', BOARD, '.gitignore', root=root).strip() or git('diff', '--cached', '--name-only', root=root).strip():
        raise SystemExit('the board or .gitignore has uncommitted changes, or something is staged; commit or unstage it first')
    text = (root / BOARD).read_text(encoding='utf-8')
    stamp = _dt.datetime.now(_dt.timezone.utc).strftime('%Y%m%dT%H%M%SZ')
    files = split(text, stamp)
    if view(files=Mapping(files)) != text:
        raise SystemExit('the view of the split is not the page byte for byte; nothing written')
    missing = [old[:80] for old, _ in RULE_EDITS if files['rules.md'].count(old) != 1]
    if missing:
        raise SystemExit(f'rules 4–5 have changed since the cut-over was written; update RULE_EDITS: {missing}')
    for old, new in RULE_EDITS:
        files['rules.md'] = files['rules.md'].replace(old, new)
    title_end = files['head.md'].index('\n') + 1
    files['head.md'] = files['head.md'][:title_end] + '\n' + GENERATED + '\n' + files['head.md'][title_end:]
    for rel, body in files.items():
        p = root / FOLDER / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(body, encoding='utf-8')
    for keep in KEEP:                                                  # so `git mv` into them works from the start
        (root / FOLDER / keep).parent.mkdir(parents=True, exist_ok=True)
        (root / FOLDER / keep).write_text('')
    git('rm', '-q', '--cached', '--', BOARD, root=root)
    ignore = root / '.gitignore'
    lines = ignore.read_text().split('\n') if ignore.exists() else []
    if '/' + BOARD not in lines:
        kept = '\n'.join(lines).rstrip('\n')
        ignore.write_text((kept + '\n\n' if kept else '') + f'# The board page is a view of {FOLDER}/ (tools/research/board.py)\n/{BOARD}\n')
    git('add', '--', FOLDER, '.gitignore', root=root)
    staged = set(git('diff', '--cached', '--name-only', root=root).split())
    expected = {f'{FOLDER}/{rel}' for rel in (*files, *KEEP)} | {BOARD, '.gitignore'}
    if staged != expected:
        raise SystemExit(f'staged paths differ from the cut-over\'s: {sorted(staged ^ expected)[:10]}; nothing committed')
    git('commit', '-q', '-m', message, root=root)
    hooks = install_hooks(root)
    record_path(root).write_text(hashlib.sha256(text.encode()).hexdigest() + '\n')  # the old page is not an edit to keep
    written = write_view(root, quiet=True)
    return {'files': len(files), 'rows': sum(p.startswith('rows/') for p in files), 'hooks': hooks, 'view': written,
            'commit': git('rev-parse', '--short', 'HEAD', root=root).strip()}


def absorb(old_page: str, only: str, root=ROOT) -> dict:
    """A branch that edited the old page carries its row's line here: row `only`'s line from that page goes into
    rows/<only>.md (new rows take the next order). Nothing else is taken."""
    root = Path(root)
    theirs = split(old_page)
    rel = f'rows/{only}.md'
    if rel not in theirs:
        raise SystemExit(f'row {only} is not on that page')
    line = parse(theirs[rel])[1]
    path = root / FOLDER / rel
    if path.exists():
        meta, body = parse(path.read_text(encoding='utf-8'))
        if body == line:
            return {'row': only, 'changed': False}
    else:
        meta = {'item': only, 'order': max((int(m.get('order', 0)) for m, _, _ in rows(Files(root))), default=0) + 1}
    path.write_text(front(meta) + line, encoding='utf-8')
    return {'row': only, 'changed': True, 'path': f'{FOLDER}/{rel}'}


# --- the per-file check ----------------------------------------------------------------------------------------------

def heavy_reach(base='main', root=ROOT) -> list[str]:
    """What of the lander's work a change would make it redo: `strict` and the writing steps (core run, shared laws,
    proof uses, render), as the gate plans them. Outside this repository there is no gate to ask."""
    if Path(root).resolve() != ROOT:
        return []
    sys.path.insert(0, str(ROOT))
    from tools.research import gate
    planned = gate.plan(base, checks=(gate.BY_NAME['strict'], gate.BY_NAME['proof-uses']))
    return (['strict'] if 'strict' in planned['selected'] else []) + [s['step'] for s in planned['before_the_gate']]


def check(base='main', root=ROOT, reach=None) -> dict:
    """The board's rules over the committed tree against the base (the gate's `board` check after the cut-over):
    every file parses; the page is a view, not tracked; it has its headings and one Queue line; an item is in rows/
    or closed/, never both, and a row leaves only by moving to closed/; a queue file is never deleted, a landed or
    left clause never changes (it may move to queue/archive/ unchanged), a state moves only forward, and a new clause
    sorts after every clause at the base; while a clause at the base holds the head, a change that would make the lander
    redo strict or a writing step waits for a gap (stage 3: one that does not, a row, a clause, a filing, may go in,
    and the lander merges it before its fast-forward); each commit changes only its own row (the store owner check:
    a "Reason:" line in the message lets it pass). `reach` (base, root) -> names stands in for the gate in tests."""
    root = Path(root)
    merge_base = git('merge-base', base, 'HEAD', root=root).strip()
    head, old = Files(root, 'HEAD'), Files(root, merge_base)
    errors = []
    try:
        page = view(files=head)
    except (ValueError, KeyError, RuntimeError) as e:
        return {'errors': [f'the board does not assemble: {e}']}
    for heading in HEADINGS:
        if heading not in page.split('\n'):
            errors.append(f'the board has lost its section "{heading}"')
    if sum(line.startswith(QUEUE) for line in page.split('\n')) != 1:
        errors.append('the board must have exactly one Queue line')
    now_items = {}
    for p in head.paths:
        try:
            meta, _ = parse(head.read(p)) if p.startswith(('rows/', 'closed/', 'queue/')) else ({}, '')
        except ValueError as e:
            errors.append(f'{FOLDER}/{p}: {e}')
            continue
        if p.startswith(('rows/', 'closed/')):
            item = meta.get('item', '')
            if item != Path(p).stem:
                errors.append(f'{FOLDER}/{p}: item {item!r} is not its file name')
            if p.startswith('rows/') and not str(meta.get('order', '')).isdigit():
                errors.append(f'{FOLDER}/{p}: order must be a whole number')
            if item in now_items:
                errors.append(f'item {item} is in both {now_items[item]} and {p}')
            now_items[item] = p
        elif p.startswith('queue/'):
            if not QUEUE_NAME.match(Path(p).name):
                errors.append(f'{FOLDER}/{p}: a queue file is named <UTC time>-<ID>.md')
            if meta.get('state') not in STATES:
                errors.append(f'{FOLDER}/{p}: state must be one of {", ".join(STATES)}')
    if old.exists():
        for p in old.under('rows') + old.under('closed'):
            name = Path(p).name
            if f'rows/{name}' not in head.paths and f'closed/{name}' not in head.paths:
                errors.append(f'{FOLDER}/{p} was deleted; a row leaves only by moving to closed/')
        base_names = {Path(p).name for p in old.paths if p.startswith('queue/')}
        for p in old.paths:
            if not p.startswith('queue/'):
                continue
            name, was = Path(p).name, parse(old.read(p))
            now = next((q for q in (f'queue/{name}', f'queue/archive/{name}') if q in head.paths), None)
            if now is None:
                errors.append(f'{FOLDER}/{p} was deleted; a clause is never deleted')
                continue
            meta, body = parse(head.read(now))
            if was[0].get('state') in ('landed', 'left'):
                if (meta, body) != was:
                    errors.append(f'{FOLDER}/{now}: a {was[0]["state"]} clause never changes')
            elif was[0].get('state') in STATES and meta.get('state') != was[0].get('state') and meta.get('state') not in MOVES.get(was[0].get('state'), ()):
                errors.append(f'{FOLDER}/{now}: state {was[0].get("state")} cannot become {meta.get("state")}')
            if now.startswith('queue/archive/') and meta.get('state') not in ('landed', 'left'):
                errors.append(f'{FOLDER}/{now}: only a landed or left clause moves to the archive')
        latest = max(base_names, default='')
        for p in head.paths:
            if p.startswith('queue/') and Path(p).name not in base_names and Path(p).name <= latest:
                errors.append(f'{FOLDER}/{p}: a new clause sorts after every clause at the base ({latest})')
        held = [p for p in old.under('queue') if parse(old.read(p))[0].get('state') == 'head']
        changed = [line.split('\t')[-1] for line in git('diff', '--name-status', '--no-renames', merge_base, 'HEAD', root=root).splitlines()]
        if held and changed and not any(f'{FOLDER}/{p}' in changed for p in held):
            heavy = (reach or heavy_reach)(base, root)
            if heavy:
                errors.append(f'a clause holds the head, and this change reaches {", ".join(heavy)}, which the lander '
                              'would have to run again; it waits for a gap')
    flagged = owner_flags(merge_base, root)
    return {'errors': errors + [f'{rev[:9]}: {path}: {why}' for rev, path, why in flagged], 'rows': len(head.under('rows')),
            'clauses': len(head.under('queue')), 'flagged': len(flagged)}


def owner_flags(merge_base: str, root=ROOT) -> list[tuple[str, str, str]]:
    """The store owner check (tools/research/stores.py) over the branch's own commits, for the board's files: a commit
    that changes an existing row file whose `item` is not the row its subject names is flagged, unless its message gives
    a "Reason:" line; with no row in the subject, one that changes rows of two or more items."""
    sys.path.insert(0, str(ROOT))
    from tools.research import stores
    out = []
    for rev in git('rev-list', '--no-merges', f'{merge_base}..HEAD', root=root).split():
        for path, _owner, why in stores.owner_flags(rev, root=str(root)):
            if path.startswith(FOLDER + '/'):
                out.append((rev, path, why))
    return out


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    sub = ap.add_subparsers(dest='command', required=True)
    v = sub.add_parser('view')
    v.add_argument('--rev')
    v.add_argument('--quiet', action='store_true')
    c = sub.add_parser('check')
    c.add_argument('--base', default='main')
    s = sub.add_parser('split')
    s.add_argument('--rev', default='HEAD')
    s.add_argument('--out', required=True)
    k = sub.add_parser('cutover')
    k.add_argument('-m', dest='message', required=True, help='the cut-over commit\'s message')
    a = sub.add_parser('absorb')
    a.add_argument('file')
    a.add_argument('--only', required=True)
    sub.add_parser('install-hooks')
    args = ap.parse_args(argv)
    import json
    if args.command == 'view':
        if args.rev:
            sys.stdout.write(view(rev=args.rev) if Files(ROOT, args.rev).exists() else git('show', f'{args.rev}:{BOARD}'))
            return 0
        result = write_view(quiet=args.quiet)
        if not args.quiet:
            print(json.dumps(result))
        return 0
    if args.command == 'check':
        result = check(args.base)
        print(json.dumps(result, indent=2, ensure_ascii=False))
        return 1 if result['errors'] else 0
    if args.command == 'split':
        text = git('show', f'{args.rev}:{BOARD}')
        files = split(text)
        same = view(files=Mapping(files)) == text
        out = Path(args.out)
        for rel, body in files.items():
            (out / rel).parent.mkdir(parents=True, exist_ok=True)
            (out / rel).write_text(body, encoding='utf-8')
        print(json.dumps({'files': len(files), 'rows': sum(p.startswith('rows/') for p in files), 'round_trip': same}))
        return 0 if same else 1
    if args.command == 'cutover':
        print(json.dumps(cutover(args.message), indent=2))
        return 0
    if args.command == 'absorb':
        print(json.dumps(absorb(Path(args.file).read_text(encoding='utf-8'), args.only)))
        return 0
    print(json.dumps({'hooks_changed': install_hooks()}))
    return 0


if __name__ == '__main__':
    sys.exit(main())
