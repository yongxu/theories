import json,collections,sys
S='/private/tmp/claude-501/-Users-ren--claude-spares-spare-81ynBI/2bcb47a9-bc32-42be-aae7-b6c0e031c29e/scratchpad/agentC/'
D=json.load(open(S+'pu.json'));mod=D['mod'];uses=D['uses']
K=set('Becoming.Kernel.'+x for x in 'Modal DissipativeOpen Enriched Diagonal FiniteCounting'.split())
rev=collections.defaultdict(set)
for t,us in uses.items():
    for u in us: rev[u].add(t)
seen=set();st=[n for n in mod if mod[n] in K]
while st:
    x=st.pop()
    for y in rev[x]:
        if y not in seen: seen.add(y);st.append(y)
print(collections.Counter(mod[x] for x in seen if mod[x] not in K))
for a in sys.argv[1:]:
    ms=[n for n in mod if n.endswith(a)]
    for n in ms: print(n, 'REACHES-ANCHOR' if n in seen else 'no', 'uses:',uses[n][:8])
