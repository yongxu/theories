import sys,re,json
# usage: show.py law name1 name2 ...
root='/Users/ren/theories/.claude/worktrees/ur2-v6-20261201/'
r=json.load(open(root+'theories/becoming/results/records/%s.json'%sys.argv[1]))
decls={x:ref['path'] for ref in r['references'] for x in ref.get('declarations',[])}
for n in sys.argv[2:]:
  f=decls[n]; short=n.split('.')[-1]
  # last two components for nested
  parts=n.split('.')
  lines=open(root+f).read().split('\n')
  pat=re.compile(r'^\s*(?:@\[.*\]\s*)?(?:private |protected |noncomputable )*(theorem|lemma|def|structure|abbrev|inductive|instance|class)\s+(\S+)')
  hits=[]
  for i,l in enumerate(lines):
    m=pat.match(l)
    if m:
      nm=m.group(2)
      if nm==short or nm.endswith('.'+short) or n.endswith('.'+nm) :
        hits.append(i)
  print('#####',n,f.split('/')[-1],hits[:3])
  for i in hits[:2]:
    j=i
    # include preceding docstring
    k=i
    while k>0 and not lines[k-1].strip()=='' and k>i-25: k-=1
    out=lines[k:i]
    while j<len(lines) and j<i+30:
      out.append(lines[j])
      if ':=' in lines[j] or ' where' in lines[j]: break
      j+=1
    print('\n'.join(out))
