#!/usr/bin/env python3
"""List each declaration of a Lean file: its name and its statement text, from the keyword to the
`:=`, `where` or `|` that opens the body. Usage: statements.py FILE > OUT."""
import re
import sys

KW = r'(?:theorem|lemma|def|abbrev|instance|structure|inductive|class|example)'
START = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|local|noncomputable|partial)\s+)*'
                   + KW + r'\b')

text = open(sys.argv[1], encoding='utf-8').read()
lines = text.split('\n')
out = []
i = 0
while i < len(lines):
    if START.match(lines[i]):
        buf = []
        j = i
        done = False
        while j < len(lines) and not done:
            line = lines[j]
            if j > i and re.match(r'^\s*\|', line):
                break
            m = re.search(r':=|\bwhere\b', line)
            if m:
                buf.append(line[:m.start()].rstrip())
                done = True
            else:
                buf.append(line.rstrip())
            j += 1
        stmt = '\n'.join(buf).rstrip()
        kw = re.search(KW + r'\s+(\S+)', stmt)
        name = kw.group(1) if kw and not stmt.lstrip().startswith('example') else '(example)'
        out.append(f'### {name}\n{stmt}\n')
        i = j
    else:
        i += 1
sys.stdout.write('\n'.join(out))
