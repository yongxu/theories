import json,collections,sys,os,re
sys.path.insert(0,'.')
from scan import alpha
R=json.load(open('thms.json'))
fam=collections.defaultdict(list)
for r in R:
    s=r['stmt']
    if len(s)<8: continue
    fam[alpha(s)].append(r)
ex={k:v for k,v in fam.items() if len(v)>1}
closedfam={k:v for k,v in ex.items() if 'v0' not in k}
gen={k:v for k,v in ex.items() if 'v0' in k and len(k)>60}
print('families total',len(ex),'no-binder (concrete premise/witness facts)',len(closedfam),sum(len(v) for v in closedfam.values()))
print('with binders, >60 chars',len(gen),sum(len(v) for v in gen.values()), 'cross-module', sum(1 for v in gen.values() if len({x['mod'] for x in v})>1))
same_proof=sum(1 for v in gen.values() if len({' '.join(x['proof'].split()) for x in v})<len(v))
print('of which some members share identical proof text',same_proof)
xs=sorted(gen.items(),key=lambda kv:(-len(kv[1]),-len(kv[0])))
for k,v in xs[:45]:
    print(len(v),'|',k[:110].replace('\n',' '))
    print('    ',[(x['file'],x['line'],x['name']) for x in v[:4]], 'sameproof' if len({' '.join(x['proof'].split()) for x in v})<len(v) else '')
