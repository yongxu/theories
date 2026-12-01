import json,collections
D=json.load(open('/private/tmp/claude-501/-Users-ren--claude-spares-spare-81ynBI/2bcb47a9-bc32-42be-aae7-b6c0e031c29e/scratchpad/agentC/pu.json'));mod=D['mod'];uses=D['uses']
K=set('Becoming.Kernel.'+x for x in 'Modal DissipativeOpen Enriched Diagonal FiniteCounting'.split())
KL=set(json.load(open('/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/becoming-verification.json'))['kernel_modules'])
# module-level: distinct other modules using any theorem of M
mm=collections.defaultdict(set)
for t,us in uses.items():
    for u in us:
        if u in mod and mod[u]!=mod[t]: mm[mod[u]].add(mod[t])
print('== modules by distinct user modules (top 30)')
for m in sorted(mm,key=lambda m:-len(mm[m]))[:30]: print(len(mm[m]), m, 'KERNEL' if m in KL else '')
# top 40 excluding Prelude/CoreHelpers arithmetic
inm=collections.defaultdict(set)
for t,us in uses.items():
    for u in us:
        if u in mod and mod[u]!=mod[t]: inm[u].add(mod[t])
print('== top 40 non-Prelude theorems')
c=0
for u in sorted(inm,key=lambda u:-len(inm[u])):
    if mod[u] in ('Becoming.Prelude','Becoming.CoreHelpers'): continue
    print(len(inm[u]),mod[u],u, 'K' if mod[u] in KL else '');c+=1
    if c>=45: break
# direct anchor uses
print('== direct anchor users outside anchors')
dc=collections.Counter()
for t,us in uses.items():
    if mod[t] in K: continue
    if any(mod.get(u) in K for u in us): dc[mod[t]]+=1
print(dc)
# transitive
rev=collections.defaultdict(set)
for t,us in uses.items():
    for u in us: rev[u].add(t)
def reach(S):
    seen=set();st=list(S)
    while st:
        x=st.pop()
        for y in rev[x]:
            if y not in seen: seen.add(y);st.append(y)
    return seen
A=[n for n in mod if mod[n] in K]
r=reach(A); print('transitive non-anchor users', len([x for x in r if mod[x] not in K]))
for m in sorted(KL|{'Becoming.Flow','Becoming.Population','Becoming.Recurrence','Becoming.Iteration','Becoming.Stock'}):
    r=reach([n for n in mod if mod[n]==m]); print(m, len([x for x in r if mod[x] not in KL]), 'thms in mod', sum(1 for n in mod if mod[n]==m))
