#!/usr/bin/env python3
"""Greedy structural reducer for a failing max-idempotence Lean replay.

The reducer never changes the property: lhs = max lhs lhs. It tests every
candidate with the same real Lean toolchain and retains logs. The result is
1-minimal under subtree deletion/zero replacement, not a global minimum.
"""
from pathlib import Path
import argparse
import re
import subprocess


def parse(source):
    tokens=re.findall(r'imax|max|u\d+|\d+|[()+]',source)
    def term(i):
        t=tokens[i]
        if t=='(':
            if tokens[i+1] in ('max','imax'):
                op=tokens[i+1];a,j=term(i+2);b,j=term(j)
                if tokens[j]!=')':raise ValueError(tokens[j:])
                return (op,a,b),j+1
            a,j=term(i+1)
            if tokens[j:j+3]!=['+','1',')']:raise ValueError(tokens[j:])
            return ('succ',a),j+3
        return t,i+1
    t,i=term(0)
    if i!=len(tokens):raise ValueError('trailing tokens')
    return t

def render(t):
    if isinstance(t,str):return t
    if t[0]=='succ':return f'({render(t[1])} + 1)'
    return f'({t[0]} {render(t[1])} {render(t[2])})'

def size(t):return 1 if isinstance(t,str) else 1+sum(size(a) for a in t[1:])

def candidates(t):
    if t!='0':yield '0'
    if isinstance(t,str):return
    yield from t[1:]
    for i in range(1,len(t)):
        for x in candidates(t[i]):yield t[:i]+(x,)+t[i+1:]

def minimize(left,work,lean):
    work.mkdir(parents=True,exist_ok=True)
    current=parse(left);round_no=0;tested=0
    while True:
        variants=sorted({render(x):x for x in candidates(current) if size(x)<size(current)}.values(),key=size)
        if not variants:break
        path=work/f'Round{round_no:03}.lean'
        lines=['import Lean','set_option maxErrors 10000','universe u0 u1 u2 u3']
        for i,t in enumerate(variants):
            x=render(t);lines.append(f'def candidate{i} : Sort {x} = Sort (max {x} {x}) := rfl')
        path.write_text('\n'.join(lines)+'\n')
        proc=subprocess.run([str(lean),'+leanprover/lean4:v4.30.0-rc2','-DwarningAsError=true',str(path)],text=True,capture_output=True,timeout=120)
        output=proc.stdout+proc.stderr;path.with_suffix('.log').write_text(output);tested+=len(variants)
        failures={int(n)-4 for n in re.findall(r':(\d+):\d+: error: \(kernel\) application type mismatch',output)}
        eligible=[i for i in sorted(failures) if 0<=i<len(variants)]
        if not eligible:break
        current=variants[eligible[0]];round_no+=1
        print(f'shrink round {round_no}: {size(current)} nodes; {tested} candidates tested',flush=True)
    return {'left':render(current),'right':f'(max {render(current)} {render(current)})','nodes':size(current),'rounds':round_no,'candidates_tested':tested,'minimality':'1-minimal under subtree deletion and zero replacement'}

if __name__=='__main__':
    import json
    p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('--id',default='id_90');p.add_argument('--output',type=Path,required=True);a=p.parse_args()
    line=next(x for x in a.source.read_text().splitlines() if x.startswith('def '+a.id+'.'))
    left=line.split(' : Sort ',1)[1].split(' = Sort ',1)[0]
    result=minimize(left,a.output,Path.home()/'.elan/bin/lean')
    (a.output/'minimal.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
