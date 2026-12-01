import json,glob,os,collections,statistics as st,re
L='experiments/integrated-correction/general-framework/generative-basis/lean'
v=json.load(open(L+'/becoming/becoming-verification.json'))
a=json.load(open(L+'/lean-architecture.json'))
mods=v['modules']
T={m['module']:m['theorems'] for m in mods}
print('modules',len(mods),'theorems',sum(T.values()),'decls',sum(len(m['declarations']) for m in mods))
print('receipt layer field:',collections.Counter(m['layer'] for m in mods))
# architecture layers
print('arch layers:')
modlayer={}
for k,x in a['layers'].items():
    if isinstance(x,dict):
        info={kk:(len(vv) if isinstance(vv,(list,dict)) else str(vv)[:60]) for kk,vv in x.items()}
        print(' ',k,info)
        for kk,vv in x.items():
            if isinstance(vv,list):
                for mm in vv:
                    if isinstance(mm,str): modlayer.setdefault(mm,k)
    else: print(' ',k,type(x),str(x)[:200])
bl=collections.Counter();bc=collections.Counter()
for m in T:
    l=modlayer.get(m,'?'); bl[l]+=T[m]; bc[l]+=1
print('core modules by arch layer (mods, thms):',{k:(bc[k],bl[k]) for k in bc})
ths=sorted(T.values())
print('median',st.median(ths),'mean',round(st.mean(ths),1),'top5',ths[-5:],'mods<=10 thms:',sum(t<=10 for t in ths),'mods>=100:',sum(t>=100 for t in ths),'thms in those:',sum(t for t in ths if t>=100))
print('top25:',[(m,t) for m,t in sorted(T.items(),key=lambda x:-x[1])[:25]])
kern=set(v['kernel_modules']); print('kernel thms',sum(T.get(m,0) for m in kern),{m:T.get(m) for m in kern})
axc=collections.Counter()
for m in mods:
    for d,ax in m['axiom_dependencies'].items():
        axc[tuple(sorted(ax))]+=1
print('axiom profiles (decl count):',axc.most_common(6))
print({k:len(v[k]) for k in ['superseded_modules','not_audited_by_name','instance_modules','application_modules','foundation_modules']})
kinds=collections.Counter(d['kind'] for m in mods for d in m['declarations']); print(kinds)
json.dump({'T':T,'modlayer':modlayer},open(os.path.dirname(__file__)+'/stock.json','w'))
