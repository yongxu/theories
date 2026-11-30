#!/usr/bin/env python3
"""List each declaration's statement (keyword line up to its `:=`, `where` or first `|` line) from a Lean file read on stdin."""
import re, sys
src = sys.stdin.read()
# drop block comments (docstrings included), keeping line structure irrelevant
out = []; i = 0; depth = 0
while i < len(src):
    if src.startswith('/-', i): depth += 1; i += 2; continue
    if depth and src.startswith('-/', i): depth -= 1; i += 2; continue
    if not depth: out.append(src[i])
    i += 1
lines = ''.join(out).split('\n')
start = re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|local|noncomputable|scoped)\s+)*(theorem|def|instance|abbrev|structure|inductive|class|lemma)\b\s*([^\s:({\[]*)')
res = []; cur = None
for ln in lines:
    m = start.match(ln)
    if m and not ln.startswith(' '):
        if cur: res.append(cur)
        cur = [m.group(2) or '(anonymous)', [], False]
    if cur and not cur[2]:
        s = re.sub(r'\s--.*$', '', ln)
        cut = None
        for tok in (':=', ' where'):
            k = s.find(tok)
            if k >= 0 and (cut is None or k < cut): cut = k
        if cut is None and s.lstrip().startswith('|'): cut = 0
        if cut is not None:
            if s[:cut].strip(): cur[1].append(s[:cut].rstrip())
            cur[2] = True
        else:
            cur[1].append(s.rstrip())
if cur: res.append(cur)
for name, body, _ in res:
    print('### ' + name); print('\n'.join(b for b in body if b.strip())); print()
