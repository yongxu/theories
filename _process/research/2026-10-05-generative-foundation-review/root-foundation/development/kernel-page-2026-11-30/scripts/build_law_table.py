"""Build the law table and the reader packets for the map of law families.
Unit: one law of one live record (records/*.json `laws[]`). Read-only on the repo;
writes under tmp/theorem-stock-survey-2026-11-29/map/."""
import json,glob,os,collections,re,sys,hashlib
ROOT='/Users/ren/theories'
os.chdir(ROOT)
OUT='tmp/theorem-stock-survey-2026-11-29/map'
THMS=sys.argv[1]  # agentB/thms_k.json
L='experiments/integrated-correction/general-framework/generative-basis/lean'
v=json.load(open(L+'/becoming/becoming-verification.json'))
decl2mod={};kind={}
for m in v['modules']:
    for d in m['declarations']:
        decl2mod[d['name']]=m['module']; kind[d['name']]=d['kind']
T={m['module']:m['theorems'] for m in v['modules']}
thms=json.load(open(THMS))
stmt={}
for t in thms:
    stmt.setdefault(t['full'],t)
regions=json.load(open('theories/becoming/results/data/regions.json'))
shared=json.load(open('theories/becoming/results/data/shared-laws.json'))['records']
laws=[];named=set()
for p in sorted(glob.glob('theories/becoming/results/records/*.json')):
    j=json.load(open(p))
    if j.get('status') in('superseded','withdrawn'): continue
    rid=j['id']; reg=regions['records'].get(rid,{})
    sl={x['law']:x for x in shared.get(rid,[])}
    for i,l in enumerate(j.get('laws',[]),1):
        ds=l.get('declarations',[])
        mods=collections.Counter(decl2mod[d] for d in ds if d in decl2mod)
        named.update(d for d in ds if kind.get(d)=='theorem')
        laws.append({'id':f'{rid}#{i}','record':rid,'title':j['title'].get('en',''),'family':j.get('family',''),
          'region':reg.get('region','?'),'base':reg.get('base','?'),'text':l.get('en',''),
          'declarations':ds,'modules':[m for m,_ in mods.most_common()],
          'in_core':sum(1 for d in ds if d in decl2mod),'dependence':sl.get(i,{}).get('dependence','')})
os.makedirs(OUT+'/packets',exist_ok=True)
with open(OUT+'/laws.jsonl','w') as f:
    for l in laws: f.write(json.dumps(l,ensure_ascii=False)+'\n')
with open(OUT+'/stmts.jsonl','w') as f:
    for t in thms:
        f.write(json.dumps({'name':t['full'],'mod':t['mod'],'file':t['file'],'line':t['line'],'stmt':t['stmt'],'proof_lines':t.get('tlines'),'used_by':t.get('usedby')},ensure_ascii=False)+'\n')
# theorems in no record law, by module
unrec=collections.defaultdict(list)
for n,k in kind.items():
    if k=='theorem' and n not in named: unrec[decl2mod[n]].append(n)
json.dump({m:sorted(x) for m,x in unrec.items()},open(OUT+'/unrecorded-by-module.json','w'),ensure_ascii=False)
# packets
byreg=collections.defaultdict(list)
for l in laws: byreg[l['region']].append(l)
plan=[('P1','knowing',0,2),('P2','knowing',1,2),('P3','map',0,2),('P4','map',1,2),('P5','significance',0,2),('P6','significance',1,2),('P7','root',0,2),('P8','root',1,2),('P9','collective',0,1),('P10','life+method+classical+retire+?',0,1)]
summary=[]
for pid,regs,part,parts in plan:
    ls=[l for r in regs.split('+') for l in byreg.get(r,[])]
    # keep a record's laws together; order by main module then record so neighbours are topical
    recs=collections.OrderedDict()
    for l in sorted(ls,key=lambda l:((l['modules'] or ['~'])[0],l['record'],l['id'])): recs.setdefault(l['record'],[]).append(l)
    keys=list(recs); n=len(keys); lo=part*n//parts; hi=(part+1)*n//parts
    sel=[l for k in keys[lo:hi] for l in recs[k]]
    mods=collections.Counter(m for l in sel for m in l['modules'][:1])
    with open(f'{OUT}/packets/{pid}.md','w') as f:
        f.write(f'# Packet {pid}: region {regs}, part {part+1} of {parts}\n\n{len(sel)} laws of {hi-lo} records. Each law: id, text as its record states it, declarations (Lean names; statements in ../stmts.jsonl), main module.\n\n')
        cur=None
        for l in sel:
            if l['record']!=cur:
                cur=l['record']; f.write(f"\n## {cur} — {l['title']}  (base: {l['base']})\n")
            ds=', '.join(l['declarations'][:8])+(f" … (+{len(l['declarations'])-8})" if len(l['declarations'])>8 else '')
            f.write(f"- **{l['id']}** [{(l['modules'] or ['outside core'])[0]}] {l['text']}\n  - `{ds}`\n")
    with open(f'{OUT}/packets/{pid}.jsonl','w') as f:
        for l in sel: f.write(json.dumps(l,ensure_ascii=False)+'\n')
    summary.append((pid,regs,len(sel),hi-lo,sum(len(l['declarations']) for l in sel),os.path.getsize(f'{OUT}/packets/{pid}.md'),[m.replace('Becoming.','') for m,_ in mods.most_common(8)]))
for s in summary: print(s)
print('laws',len(laws),'theorems named by a law',len(named),'unrecorded theorems',sum(len(x) for x in unrec.values()),'in modules',len(unrec))
# skeleton clusters: abstract every identifier except a small core vocabulary
CORE=set('Nat Int List Prop Type Bool Unit Option Fin Sort true false True False fun match with if then else let have show by at do in'.split())
tokre=re.compile(r"[A-Za-z_«»Ͱ-Ͽ一-鿿][\w.'«»₀-₉Ͱ-Ͽ一-鿿!?]*|\d+|[^\sA-Za-z_\d]")
def skel(s):
    m={};out=[]
    for t in tokre.findall(s):
        if re.match(r"[A-Za-z_«Ͱ-Ͽ一-鿿]",t) and t not in CORE and t not in('λ','∀','∃','Π','Σ'):
            out.append(m.setdefault(t,f'x{len(m)}'))
        elif t.isdigit(): out.append('N')
        else: out.append(t)
    return ' '.join(out),len(out),len(m)
cl=collections.defaultdict(list)
for t in thms:
    sk,n,nv=skel(t['stmt'])
    if n>=30 and nv>=5: cl[sk].append(t)
fam=[x for x in cl.values() if len({t['mod'] for t in x})>=2]
fam.sort(key=lambda x:(-len({t['mod'] for t in x}),-len(x)))
print('skeleton clusters across >=2 modules (>=30 tokens):',len(fam),'theorems',sum(len(x) for x in fam))
with open(OUT+'/skeleton-clusters.jsonl','w') as f:
    for x in fam:
        f.write(json.dumps({'modules':sorted({t['mod'] for t in x}),'n':len(x),'members':[{'name':t['full'],'file':t['file'],'line':t['line']} for t in x],'example':x[0]['stmt'][:600]},ensure_ascii=False)+'\n')
for x in fam[:8]: print(len(x),sorted({t['mod'].replace('Becoming.','') for t in x})[:6],'|',x[0]['full'],'|',x[0]['stmt'][:140])
