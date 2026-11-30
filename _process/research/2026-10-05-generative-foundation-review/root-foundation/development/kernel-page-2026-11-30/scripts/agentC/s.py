import json,re,collections,sys
S='/private/tmp/claude-501/-Users-ren--claude-spares-spare-81ynBI/2bcb47a9-bc32-42be-aae7-b6c0e031c29e/scratchpad/agentC/'
D=json.load(open(S+'decls.json'))
P=json.load(open(S+'pu.json'));mod=P['mod'];uses=P['uses']
K=set('Becoming.Kernel.'+x for x in 'Modal DissipativeOpen Enriched Diagonal FiniteCounting'.split())
rev=collections.defaultdict(set)
for t,us in uses.items():
    for u in us: rev[u].add(t)
seen=set();st=[n for n in mod if mod[n] in K]
while st:
    x=st.pop()
    for y in rev[x]:
        if y not in seen: seen.add(y);st.append(y)
short={}
for n in mod: short.setdefault((mod[n].replace('Becoming.',''),n.split('.')[-1]),[]).append(n)
rx=re.compile(sys.argv[1]); where=sys.argv[2]; lim=int(sys.argv[3])
h=[d for d in D if d['k']=='theorem' and rx.search(d[where])]
c=collections.Counter(d['f'] for d in h); print('##',len(h),'in',len(c),c.most_common(30))
for d in h[:lim]:
    full=short.get((d['f'],d['n'].split('.')[-1]),[])
    r='K' if any(x in seen for x in full) else '-'
    print(f"  [{r}] {d['f']}:{d['l']} {d['n']} :: {d['s'][:240]}")
