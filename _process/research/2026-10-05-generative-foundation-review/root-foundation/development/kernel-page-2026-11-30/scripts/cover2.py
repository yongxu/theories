import json,glob,os,collections,re
L='experiments/integrated-correction/general-framework/generative-basis/lean'
v=json.load(open(L+'/becoming/becoming-verification.json'))
decl2mod={};thm=set()
for m in v['modules']:
    for d in m['declarations']:
        decl2mod[d['name']]=m['module']
        if d['kind']=='theorem': thm.add(d['name'])
T={m['module']:m['theorems'] for m in v['modules']}
uses={}
for f in glob.glob('theories/becoming/results/atlas/proof-uses/*.jsonl'):
    for line in open(f):
        r=json.loads(line); uses[r['name']]=r['uses']
used=collections.Counter(u for us in uses.values() for u in us)
tok=re.compile(r"[A-Za-z_«一-鿿][\w.«»'一-鿿₀-₉!?]*")
def cited(paths):
    c=set()
    for p in paths:
        try: s=open(p).read()
        except: continue
        for n in set(tok.findall(s)):
            n=n.rstrip('.')
            if n in thm: c.add(n)
    return c
rec=glob.glob('theories/becoming/results/records/*.json')
cr=cited(rec)
ca=cited(glob.glob('theories/becoming/results/atlas/entries/**/*',recursive=True)+glob.glob('theories/becoming/results/atlas/crosswalk/**/*',recursive=True)+glob.glob('theories/becoming/results/atlas/premises/**/*',recursive=True)+['theories/becoming/results/data/atlas.json'])
cc=cited(glob.glob('theories/becoming/chapters/*.md'))
cf=cited(['theories/becoming/KERNEL.md','theories/becoming/CANONICAL-MAP.md','theories/becoming/ONE-PAGE.md','theories/becoming/WISDOM-KERNEL.md','theories/becoming/THE-MAP-OF-WISDOM.md','theories/becoming/ALIGNMENT-FOUNDATION.md','theories/becoming/THE-THEORY-OF-BECOMING.md','README.md','RESULTS.md'])
any_=cr|ca|cc|cf
print('theorems',len(thm),'| named in records',len(cr),'| atlas',len(ca),'| chapters',len(cc),'| fronts',len(cf),'| any',len(any_))
def closure(seed):
    seen=set();st=list(seed)
    while st:
        x=st.pop()
        if x in seen: continue
        seen.add(x); st.extend(uses.get(x,[]))
    return seen&thm
cl=closure(any_)
print('cited or supporting a cited theorem',len(cl),'| neither',len(thm)-len(cl))
un=thm-cl
unmod=collections.Counter(decl2mod[n] for n in un)
print('top modules by neither:',[(m.replace('Becoming.',''),c,T[m]) for m,c in unmod.most_common(25)])
allun=[m for m in T if T[m]>0 and unmod[m]==T[m]]
print('modules with no theorem cited/supporting:',len(allun),sum(T[m] for m in allun),[m.replace('Becoming.','') for m in allun])
crm=collections.Counter(decl2mod[n] for n in cr)
norec=[m for m in T if T[m]>0 and crm[m]==0]
print('modules with no theorem named in a record:',len(norec),'theorems',sum(T[m] for m in norec))
share=sorted(((crm[m]/T[m],m) for m in T if T[m]>0))
import statistics as st
print('median share of a module\'s theorems named in records',round(st.median(x for x,_ in share),2))
print('in0 theorems',sum(1 for n in thm if used[n]==0),'| in0 and not cited anywhere',sum(1 for n in thm if used[n]==0 and n not in any_))
json.dump({'unmod':dict(unmod),'allun':allun,'norec':norec,'crm':dict(crm)},open(os.path.dirname(os.path.abspath(__file__))+'/cover.json','w'))
