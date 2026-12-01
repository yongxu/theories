import json,os,subprocess,collections,re
os.chdir('/Users/ren/theories')
L='experiments/integrated-correction/general-framework/generative-basis/lean/'
idx=json.load(open('theories/becoming/results/data/lean-index.json'))
F=idx['files'];C=idx['contents_by_sha256']
recs=subprocess.run("find . -path ./.git -prune -o -path '*/.lake' -prune -o -path ./.claude -prune -o -path ./tmp -prune -o -name '*verification*.json' -print",shell=True,capture_output=True,text=True).stdout.split()
man=json.load(open(L+'periphery-manifest.json'))
current=set(os.path.normpath(L+x['receipt']) for x in man['modules'])|{os.path.normpath(L+'becoming/becoming-verification.json')}
sha2rec=collections.defaultdict(list)  # sha -> [(receipt,status,utc,toolchain,current)]
recinfo={}
for r in recs:
    r=os.path.normpath(r)
    try: j=json.load(open(r))
    except Exception: continue
    if not isinstance(j,dict): continue
    ss=j.get('source_sha256') or {}
    if not isinstance(ss,dict): continue
    st=j.get('status'); utc=str(j.get('utc') or j.get('checked_at') or j.get('generated_utc') or '')[:8]; tc=str(j.get('toolchain') or j.get('lean_version') or '')
    recinfo[r]=(st,utc,tc,len(ss))
    for k,v in ss.items():
        if isinstance(v,str): sha2rec[v].append((r,st,utc,tc,r in current))
core=json.load(open(L+'becoming/becoming-verification.json'))
sup={v['source_sha256']:k for k,v in core['superseded_modules'].items()}
suppath={os.path.normpath(L+v['source_path']):(k,v['source_sha256'],v['stated_by']) for k,v in core['superseded_modules'].items()}
def area(p):
    if p.startswith(L):
        q=p[len(L):].split('/')
        if q[0]=='becoming': return 'core:becoming/'
        if len(q)==1: return 'lean/ root files'
        if q[0]=='inquiry-root' and len(q)>1 and q[1]=='sufficiency': return 'lean/inquiry-root/sufficiency'
        return 'lean/'+q[0]
    if p.startswith('experiments/integrated-correction/general-framework/generative-basis/'):
        return 'gen-basis/'+p.split('/')[4]
    if p.startswith('_process/research/2026-10-05-generative-foundation-review/'):
        q=p.split('/'); return '_process/gfr/'+'/'.join(q[3:5]) if q[3] in('history','root-foundation') else '_process/gfr/'+q[3]
    if p.startswith('experiments/shared-renewal-capability/regulation'): return 'srcap/regulation'
    q=p.split('/'); return '/'.join(q[:2])
rows=collections.defaultdict(lambda: dict(files=0,shas=set(),thm=0,roles=collections.Counter(),st=collections.Counter(),sorry=0))
detail=[]
for f in F:
    p=f['path'];s=f['sha256'];c=C[s];a=area(p);R=rows[a]
    R['files']+=1;R['shas'].add(s);R['thm']+=c['declaration_counts'].get('theorem',0)+c['declaration_counts'].get('lemma',0);R['roles'][f['role']]+=1
    R['sorry']+=len(c['textual_markers'].get('sorry',[]))
    hits=sha2rec.get(s,[])
    if f.get('receipt_bytes_match'): st='core receipt'
    elif any(h[4] for h in hits): st='current periphery receipt'
    elif os.path.normpath(p) in suppath and suppath[os.path.normpath(p)][1]==s: st='superseded (hash match)'
    elif os.path.normpath(p) in suppath: st='superseded (hash DRIFT)'
    elif s in sup: st='superseded-copy'
    elif hits:
        ps=[h for h in hits if h[1]=='passed']
        st='older receipt passed' if ps else 'older receipt (status %s)'%hits[0][1]
    else: st='no receipt'
    R['st'][st]+=1
    detail.append((p,f['role'],st,[h[:4] for h in hits][:2]))
for a,R in sorted(rows.items(),key=lambda x:-x[1]['files']):
    print(f"{a}|{R['files']}|{len(R['shas'])}|{R['thm']}|{dict(R['roles'])}|{dict(R['st'])}|sorry={R['sorry']}")
json.dump(detail,open('/private/tmp/claude-501/-Users-ren--claude-spares-spare-81ynBI/2bcb47a9-bc32-42be-aae7-b6c0e031c29e/scratchpad/agentD/detail.json','w'))
json.dump(recinfo,open('/private/tmp/claude-501/-Users-ren--claude-spares-spare-81ynBI/2bcb47a9-bc32-42be-aae7-b6c0e031c29e/scratchpad/agentD/recinfo.json','w'))
print(len(recinfo),'receipts with source_sha256')
