import subprocess, re, collections
B = '_process/BECOMING-WORKBOARD.md'
def git(*a): return subprocess.run(['git', *a], capture_output=True, text=True).stdout
def rid(line):
    m = re.match(r'\| \*\*([^:*]+)', line)
    return m.group(1).strip() if m else (line.split('|')[1].strip()[:30] if line.startswith('| ') else None)
multi = []; n = 0
for line in filter(None, git('log', '--since=2026-11-29 00:00', '--no-merges', '--format=%H', '--', B).split('\n')):
    d = git('diff', '-U0', line + '^', line, '--', B)
    rows = {rid(l[1:]) for l in d.split('\n') if l[:2] in ('+|', '-|') and not l[1:].startswith('|---') and rid(l[1:])}
    rows.discard('Item')
    if rows: n += 1
    if len(rows) > 1: multi.append((line[:9], git('log', '-1', '--format=%s', line)[:70].strip(), sorted(rows)))
print('commits editing rows:', n, ' editing 2+ rows:', len(multi))
for m in multi: print(m)
