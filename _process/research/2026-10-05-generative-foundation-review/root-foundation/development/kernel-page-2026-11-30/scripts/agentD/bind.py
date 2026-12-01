import json,glob,collections,hashlib,os
os.chdir('/Users/ren/theories')
L='experiments/integrated-correction/general-framework/generative-basis/lean/'
man=json.load(open(L+'periphery-manifest.json'))
current=set(os.path.normpath(L+x['receipt']) for x in man['modules'])|{os.path.normpath(L+'becoming/becoming-verification.json')}
cache={}
def load(p):
    if p not in cache:
        try: cache[p]=json.load(open(p))
        except Exception: cache[p]=None
    return cache[p]
def ptr(j,p):
    for part in p.strip('/').split('/'):
        part=part.replace('~1','/').replace('~0','~')
        if isinstance(j,dict): j=j.get(part)
        elif isinstance(j,list): j=j[int(part)]
        else: return None
    return j
cnt=collections.Counter(); bad=collections.defaultdict(list); recstat=collections.Counter()
for f in sorted(glob.glob('theories/becoming/results/records/*.json')):
    r=json.load(open(f)); rid=r['id']
    if r['status'] in('superseded','withdrawn'): continue
    pbs=r.get('proof_bindings') or []
    if not pbs: cnt['no binding']+=1; bad['no binding'].append(rid); continue
    worst='current-ok'
    for b in pbs:
        src=b.get('source'); rc=os.path.normpath(b.get('receipt',''))
        if not src or not os.path.exists(src): k='source missing'
        else:
            j=load(rc)
            if j is None: k='receipt missing'
            else:
                h=ptr(j,b.get('sha256_pointer','')); ok=ptr(j,b.get('success_pointer',''))==b.get('success_value')
                live=hashlib.sha256(open(src,'rb').read()).hexdigest()
                if h!=live: k='hash drift'
                elif not ok: k='receipt not passed'
                elif rc in current: k='current-ok'
                else: k='older-receipt-ok'
        cnt[k]+=1
        if k!='current-ok': bad[k].append((rid,src[-70:],rc[-80:]))
    recstat[r['status']]+=1
print(cnt); print(recstat)
for k,v in bad.items():
    print('==',k,len(v))
    for x in v[:12]: print('  ',x)
