import re,glob,json,os
B='/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming'
out=[]
for f in glob.glob(B+'/*.lean'):
    L=open(f).read().split('\n')
    for i,l in enumerate(L):
        m=re.match(r'^\s*(?:private |protected )?(theorem|lemma|def|abbrev|structure|inductive)\s+(\S+)',l)
        if m:
            s=[];j=i
            while j<len(L) and j<i+20:
                s.append(L[j].strip())
                if ':=' in L[j] or re.search(r'\bwhere\s*$',L[j]): break
                j+=1
            st=' '.join(s); full=' '.join(x.strip() for x in L[i:i+12]); st=st.split(':=')[0] if m.group(1) in ('theorem','lemma') else full
            out.append({'f':os.path.basename(f)[:-5],'l':i+1,'k':m.group(1),'n':m.group(2),'s':st})
json.dump(out,open('/private/tmp/claude-501/-Users-ren--claude-spares-spare-81ynBI/2bcb47a9-bc32-42be-aae7-b6c0e031c29e/scratchpad/agentC/decls.json','w'))
print(len(out), sum(1 for o in out if o['k'] in('theorem','lemma')))
