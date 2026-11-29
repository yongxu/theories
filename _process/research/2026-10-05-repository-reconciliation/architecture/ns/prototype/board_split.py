"""Prototype (AI-written, row NS): split the board into store files, rebuild the view, compare bytes.
Reads the board from a git revision (default HEAD), writes only under the --out folder. Not the build."""
import argparse, re, shutil, subprocess, sys
from pathlib import Path

BOARD = '_process/BECOMING-WORKBOARD.md'
SECTIONS = [('head', None), ('rules', '## Rules'), ('now', '## Now'), ('claims', '## Open claims'),
            ('landing', '<a id="落地队列--landing-queue"></a>'), ('precision', '## Batched precision pass, next edition'),
            ('decisions', '## Decisions pending Ren')]
QUEUE = '- **Queue:**'

def slug(cell: str) -> str:
    m = re.match(r'\*\*([A-Za-z0-9][A-Za-z0-9-]*):', cell)
    if m: return m.group(1)
    return re.sub(r'[^A-Za-z0-9]+', '-', cell.strip('* ')).strip('-')[:40].lower()

def front(fields: dict) -> str:
    return '---\n' + ''.join(f'{k}: {v}\n' for k, v in fields.items()) + '---\n'

def split(text: str, out: Path):
    lines = text.split('\n')
    starts = [0] + [lines.index(h) for _, h in SECTIONS[1:]]
    parts = {name: lines[a:b] for (name, _), a, b in zip(SECTIONS, starts, starts[1:] + [len(lines)])}
    out.mkdir(parents=True)
    (out / 'rows').mkdir(); (out / 'queue').mkdir()
    # Now: everything but the Queue bullet, which becomes the first queue file, verbatim.
    now = parts['now']; q = [i for i, l in enumerate(now) if l.startswith(QUEUE)]
    assert len(q) == 1, 'exactly one Queue line'
    (out / 'queue' / '00000000T000000Z-before-cutover.md').write_text(front({'state': 'landed', 'legacy': 'true'}) + now[q[0]][len(QUEUE) + 1:] + '\n')
    (out / 'now.md').write_text('\n'.join(now[:q[0]]) + '\n' + '\0QUEUE\0' + '\n' + '\n'.join(now[q[0] + 1:]))
    # Open claims: preamble up to the table's separator, then one file per row, in today's order.
    claims = parts['claims']; sep = next(i for i, l in enumerate(claims) if l.startswith('|---'))
    rows = [i for i in range(sep + 1, len(claims)) if claims[i].startswith('| ')]
    assert rows == list(range(sep + 1, sep + 1 + len(rows))), 'rows are contiguous'
    (out / 'claims.md').write_text('\n'.join(claims[:sep + 1]) + '\n' + '\0ROWS\0' + '\n' + '\n'.join(claims[rows[-1] + 1:]))
    seen = set()
    for n, i in enumerate(rows):
        item = slug(claims[i].split(' | ')[0][2:]); assert item not in seen, item; seen.add(item)
        (out / 'rows' / f'{item}.md').write_text(front({'item': item, 'order': n, 'base': BOARD}) + claims[i] + '\n')
    for name in ('head', 'rules', 'landing', 'precision', 'decisions'):
        (out / f'{name}.md').write_text('\n'.join(parts[name]))
    return len(rows)

def body(path: Path) -> tuple[dict, str]:
    t = path.read_text(); _, fm, rest = t.split('---\n', 2)
    return dict(l.split(': ', 1) for l in fm.splitlines()), rest

def view(store: Path) -> str:
    rows = sorted((body(p) for p in (store / 'rows').glob('*.md')), key=lambda r: int(r[0]['order']))
    clauses = [body(p)[1].rstrip('\n') for p in sorted((store / 'queue').glob('*.md'))]
    now = (store / 'now.md').read_text().replace('\0QUEUE\0', QUEUE + ' ' + ' '.join(clauses))
    claims = (store / 'claims.md').read_text().replace('\0ROWS\0', '\n'.join(r[1].rstrip('\n') for r in rows))
    return '\n'.join([(store / 'head.md').read_text(), (store / 'rules.md').read_text(), now, claims,
                      (store / 'landing.md').read_text(), (store / 'precision.md').read_text(), (store / 'decisions.md').read_text()])

if __name__ == '__main__':
    ap = argparse.ArgumentParser(); ap.add_argument('--rev', default='HEAD'); ap.add_argument('--out', required=True)
    a = ap.parse_args(); out = Path(a.out)
    if out.exists(): shutil.rmtree(out)
    text = subprocess.run(['git', 'show', f'{a.rev}:{BOARD}'], capture_output=True, text=True, check=True).stdout
    n = split(text, out); again = view(out)
    print(f'rows {n}, queue files {len(list((out / "queue").glob("*.md")))}, board {len(text)} chars')
    print('ROUND TRIP: byte-identical' if again == text else f'ROUND TRIP FAILED: {len(again)} vs {len(text)} chars')
    sys.exit(0 if again == text else 1)
