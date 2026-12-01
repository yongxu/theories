import json,glob,os,collections
P='/Users/ren/theories/theories/becoming/results/atlas/proof-uses'
mod={};uses={}
for f in glob.glob(P+'/*.jsonl'):
    m=os.path.basename(f)[:-6]
    for line in open(f):
        r=json.loads(line); mod[r['name']]=m; uses[r['name']]=r['uses']
print('rows',len(mod),'modules',len(set(mod.values())))
K=['Becoming.Kernel.'+x for x in 'Modal DissipativeOpen Enriched Diagonal FiniteCounting'.split()]
rec=json.load(open('/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/becoming-verification.json'))
print(rec.keys())
km=rec.get('kernel_modules'); print('kernel_modules',km)
# in-degree by distinct other modules
inmods=collections.defaultdict(set); incount=collections.Counter()
for t,us in uses.items():
    for u in us:
        if u in mod and mod[u]!=mod[t]:
            inmods[u].add(mod[t]); incount[u]+=1
top=sorted(inmods,key=lambda u:(-len(inmods[u]),-incount[u]))[:60]
for u in top: print(len(inmods[u]),incount[u],mod[u],u)
json.dump({'mod':mod,'uses':uses},open('/private/tmp/claude-501/-Users-ren--claude-spares-spare-81ynBI/2bcb47a9-bc32-42be-aae7-b6c0e031c29e/scratchpad/agentC/pu.json','w'))
