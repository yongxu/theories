import subprocess, re, collections
B = '_process/BECOMING-WORKBOARD.md'
def git(*a): return subprocess.run(['git', *a], capture_output=True, text=True).stdout
commits = git('log', '--since=2026-11-29 00:00', '--format=%H %P', '--', B).split('\n')
kinds = collections.Counter(); combos = collections.Counter(); merges = 0
for line in filter(None, commits):
    c, *parents = line.split()
    if len(parents) != 1: merges += 1; continue
    old = git('show', f'{parents[0]}:{B}').split('\n')
    def section(n):
        sec = 'top'
        for i, l in enumerate(old[:n], 1):
            if l.startswith('## '): sec = l[3:].strip()
            if l.startswith('- **Queue:**') and i == n: return 'Queue line'
        return sec
    hit = set()
    for h in re.finditer(r'^@@ -(\d+)(?:,(\d+))? ', git('diff', '-U0', parents[0], c, '--', B), re.M):
        start, cnt = int(h.group(1)), int(h.group(2) or 1)
        for n in range(start, start + max(cnt, 1)):
            s = section(n if cnt else n + 1) if n <= len(old) else 'end'
            if s == 'Now' and n <= len(old) and old[n-1].startswith('- **Queue:**'): s = 'Queue line'
            hit.add(s)
    for s in hit: kinds[s] += 1
    combos[' + '.join(sorted(hit))] += 1
    others = [p for p in git('show', '--name-only', '--format=', c).split('\n') if p and p != B]
    kinds['board only' if not others else 'with other files'] += 1
print('merges skipped', merges); print(dict(kinds)); print(combos.most_common(8))
