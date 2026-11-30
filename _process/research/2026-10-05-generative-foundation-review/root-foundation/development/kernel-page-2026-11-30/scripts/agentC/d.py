import json,collections,sys
S='/private/tmp/claude-501/-Users-ren--claude-spares-spare-81ynBI/2bcb47a9-bc32-42be-aae7-b6c0e031c29e/scratchpad/agentC/'
D=json.load(open(S+'pu.json'));mod=D['mod'];uses=D['uses']
rev=collections.defaultdict(set)
for t,us in uses.items():
    for u in us: rev[u].add(t)
def reach(x):
    seen=set();st=[x]
    while st:
        a=st.pop()
        for y in rev[a]:
            if y not in seen: seen.add(y);st.append(y)
    return seen
for a in sys.argv[1:]:
    for n in [n for n in mod if n==a or n.endswith('.'+a)]:
        r=reach(n); dm={mod[t] for t in rev[n] if mod[t]!=mod[n]}
        print(f"{n} [{mod[n]}] direct={len(rev[n])} directMods={len(dm)} transitive={len(r)} transMods={len({mod[t] for t in r})}")
