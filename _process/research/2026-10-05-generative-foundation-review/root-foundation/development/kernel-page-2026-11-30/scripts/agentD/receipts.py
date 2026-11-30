import json,os,hashlib,collections,glob
os.chdir('/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean')
man=json.load(open('periphery-manifest.json'))
core=json.load(open('becoming/becoming-verification.json'))
coremods=set(m['module'] for m in core['modules']) if 'modules' in core else set()
def sha(p):
    try: return hashlib.sha256(open(p,'rb').read()).hexdigest()
    except Exception as e: return 'MISSING'
seen=set()
for x in man['modules']:
    rp=x['receipt']
    r=json.load(open(rp))
    own=[m for m in r.get('modules',[])]
    thms=sum(m.get('theorems',0) for m in own); decls=sum(len(m.get('declarations',[])) for m in own)
    ax=collections.Counter()
    for m in own:
        for k,v in m.get('axiom_dependencies',{}).items():
            ax[tuple(sorted(v))]+=1
    axs=set(a for t in ax for a in t)
    sp=r.get('source_paths',{}); ss=r.get('source_sha256',{})
    ownnames=[m['module'] for m in own]
    # compare hashes of all source paths
    mism=[k for k in ss if sp.get(k) and sha(sp[k])!=ss[k]]
    ownm=[k for k in ss if (k in ownnames or k.startswith(x['module'].split('.')[-1]+'.') or k==x['module']) and sp.get(k) and sha(sp[k])!=ss[k]]
    nown=[k for k in ss if (k in ownnames or k.startswith(x['module'].split('.')[-1]+'.'))]
    corein=[k for k in r.get('compile_order',[]) if k in coremods]
    print(f"{x['module']}|{x['package']}|{r.get('status')}|{r.get('utc','')[:15]}|{r.get('toolchain','')[-8:]}|mods={len(own)}|thm={thms}|decl={decls}|axioms={sorted(axs)}|compile={len(r.get('compile_order',[]))}|core_in_closure={len(corein)}|ownfiles={len(nown)}|hash_mismatch_all={len(mism)}|own_mismatch={ownm[:5]}|unchanged={r.get('source_unchanged_during_check')}")
    if mism: print('   mism sample:',mism[:6])
