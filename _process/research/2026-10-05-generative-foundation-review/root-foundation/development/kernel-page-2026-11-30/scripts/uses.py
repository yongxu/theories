import json,glob,os,collections,re,sys
sys.setrecursionlimit(100000)
L='experiments/integrated-correction/general-framework/generative-basis/lean'
v=json.load(open(L+'/becoming/becoming-verification.json'))
kern=set(v['kernel_modules'])
decl2mod={}
thm=set()
for m in v['modules']:
    for d in m['declarations']:
        decl2mod[d['name']]=m['module']
        if d['kind']=='theorem': thm.add(d['name'])
uses={}
filemod={}
for f in glob.glob('theories/becoming/results/atlas/proof-uses/*.jsonl'):
    mod=os.path.basename(f)[:-6]
    for line in open(f):
        r=json.loads(line); uses[r['name']]=r['uses']; filemod[r['name']]=mod
print('proof-uses rows',len(uses),'files',len(set(filemod.values())),'rows that are receipt theorems',len(set(uses)&thm),'receipt theorems missing',len(thm-set(uses)))
mod=lambda n: filemod.get(n) or decl2mod.get(n)
E=sum(len(u) for u in uses.values())
used=collections.Counter(u for us in uses.values() for u in us)
print('edges',E,'out0',sum(1 for u in uses.values() if not u),'in0',sum(1 for n in uses if used[n]==0),'isolated(in0&out0)',sum(1 for n,u in uses.items() if not u and used[n]==0))
cross=sum(1 for n,us in uses.items() for u in us if mod(u)!=mod(n))
print('cross-module edges',cross)
# theorems used outside their own module
ext=set(u for n,us in uses.items() for u in us if mod(u)!=mod(n))
print('theorems used from another module',len(ext))
# transitive dependence on kernel
K5={m for m in kern if m.startswith('Becoming.Kernel.')}
memo={}
def reach(n,target):
    key=(n,id(target))
    st=[n];seen=set()
    while st:
        x=st.pop()
        if x in seen: continue
        seen.add(x)
        if mod(x) in target and x!=n: return True
        st.extend(uses.get(x,[]))
    return False
nonk=[n for n in uses if mod(n) not in kern]
r16=sum(1 for n in nonk if reach(n,kern)); 
nonk5=[n for n in uses if mod(n) not in K5]
r5=sum(1 for n in nonk5 if reach(n,K5))
print('non-kernel16 theorems',len(nonk),'transitively using a kernel16 theorem',r16)
print('non-K5 theorems',len(nonk5),'transitively using a Kernel.* (5 anchors) theorem',r5)
# direct users of K5 by module
dk=collections.Counter(mod(n) for n,us in uses.items() if mod(n) not in K5 and any(mod(u) in K5 for u in us))
print('modules with a direct use of Kernel.* theorem',len(dk),dk.most_common(15))
kused=collections.Counter()
for n,us in uses.items():
    for u in us:
        if mod(u) in kern and mod(n)!=mod(u): kused[mod(u)]+=1
print('kernel module theorems used from other modules (edge counts):',dict(kused))
# per-module: externally used theorem share
permod=collections.defaultdict(lambda:[0,0,0])
for n in uses:
    m=mod(n); permod[m][0]+=1
    if n in ext: permod[m][1]+=1
    if used[n]==0: permod[m][2]+=1
noext=[m for m,x in permod.items() if x[1]==0]
print('modules none of whose theorems is used by another module:',len(noext),'theorems in them',sum(permod[m][0] for m in noext))
# imports
imp={}
for m,p in v['source_paths'].items():
    try: src=open(p if os.path.exists(p) else os.path.join(L,p)).read()
    except Exception as e: src=''
    imp[m]=set(re.findall(r'^import\s+(\S+)',src,re.M))
if not any(imp.values()): print('paths sample',list(v['source_paths'].items())[:2])
imported=collections.Counter(i for s in imp.values() for i in s)
leaf=[m for m in imp if imported[m]==0]
T={m['module']:m['theorems'] for m in v['modules']}
print('modules imported by no core module (leaves):',len(leaf),'theorems',sum(T[m] for m in leaf))
print('most imported:',imported.most_common(12))
k5imp=[m for m in imp if imp[m]&K5 and m not in K5]
print('modules importing a Kernel.* anchor directly:',len(k5imp))
# transitive import of K5
def timp(m,seen=None):
    seen=set(); st=[m]
    while st:
        x=st.pop()
        for i in imp.get(x,()):
            if i not in seen: seen.add(i); st.append(i)
    return seen
tk=[m for m in imp if m not in K5 and timp(m)&K5]
print('modules transitively importing a Kernel.* anchor:',len(tk),'theorems',sum(T[m] for m in tk))
# in0 theorems share by name pattern
in0=[n for n in uses if used[n]==0]
json.dump({'in0':len(in0),'permod':{m:x for m,x in permod.items()},'leaf':leaf,'noext':noext,'imp':{m:sorted(s) for m,s in imp.items()}},open(os.path.dirname(os.path.abspath(__file__))+'/uses.json','w'))
