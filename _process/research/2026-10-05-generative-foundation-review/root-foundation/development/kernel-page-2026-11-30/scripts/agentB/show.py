import json,sys,random
T=json.load(open('thms_k.json'))
ROOT='/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/'
mod='Becoming.'+sys.argv[1]; k=int(sys.argv[2]); seed=int(sys.argv[3]) if len(sys.argv)>3 else 0
rs=[r for r in T if r['mod']==mod]; random.seed(seed)
lines=open(ROOT+rs[0]['file']).read().split('\n')
for r in sorted(random.sample(rs,k),key=lambda r:r['line']):
    i=r['line']-1; j=i
    while j>0 and (lines[j-1].strip().startswith('/--') or lines[j-1].strip().startswith(' ') or lines[j-1].strip().endswith('-/') ) and i-j<6: j-=1
    print(f'--- {rs[0]["file"]}:{r["line"]} [{r["k"]}, usedby {r["usedby"]}]')
    print('\n'.join(l[:160] for l in lines[j:i+min(14,r['tlines']+4)]))
