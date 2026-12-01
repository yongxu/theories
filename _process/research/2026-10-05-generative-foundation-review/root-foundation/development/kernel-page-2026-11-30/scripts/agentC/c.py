import json,collections
S='/private/tmp/claude-501/-Users-ren--claude-spares-spare-81ynBI/2bcb47a9-bc32-42be-aae7-b6c0e031c29e/scratchpad/'
D=json.load(open(S+'agentC/pu.json'));mod=D['mod'];uses=D['uses']
U=json.load(open(S+'uses.json'));imp=U['imp']
K=set('Becoming.Kernel.'+x for x in 'Modal DissipativeOpen Enriched Diagonal FiniteCounting'.split())
for k in sorted(K): print(k,'imported by',sorted(m for m,i in imp.items() if k in i))
rev=collections.defaultdict(set)
for t,us in uses.items():
    for u in us: rev[u].add(t)
for t,us in sorted(uses.items()):
    if mod[t] in K: continue
    ku=[u for u in us if mod.get(u) in K]
    if ku: print(mod[t],t,'->',ku,'| used by',len(rev[t]))
# anchor theorems with no users at all outside their file
print('== anchor theorem users outside anchors')
for n in sorted(n for n in mod if mod[n] in K):
    out=[t for t in rev[n] if mod[t] not in K]
    if out: print(n,len(out))
print('anchor thms', sum(1 for n in mod if mod[n] in K), 'with outside user', sum(1 for n in mod if mod[n] in K and any(mod[t] not in K for t in rev[n])))
