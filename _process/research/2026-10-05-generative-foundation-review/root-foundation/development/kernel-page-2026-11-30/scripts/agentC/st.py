import re,sys
for f in sys.argv[1:]:
    L=open(f).read().split('\n')
    i=0
    while i<len(L):
        if re.match(r'^(theorem|structure|def|abbrev)\b',L[i]):
            s=[];j=i
            while j<len(L) and ':=' not in L[j] and ' where' not in L[j] and j<i+14: s.append(L[j].strip()); j+=1
            if j<len(L): s.append(L[j].split(':=')[0].strip())
            print(f.split('/')[-1]+':'+str(i+1)+' '+' '.join(s)[:420])
            i=j
        i+=1
