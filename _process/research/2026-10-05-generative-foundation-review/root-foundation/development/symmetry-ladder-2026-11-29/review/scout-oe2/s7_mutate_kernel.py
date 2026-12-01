"""Search 7: local search as in s6, seeded from chains with computed terminal dimension above 1,
e.g. (16,11,8,7,6,5,5). The seed filter uses dimensions alone. Look for L > 2N-2 there.
Seeds: random sparse channels with last dimension > 1 and L >= 2N-5. A mutant is kept if its chain ends
above dimension 1 and is at most 1 shorter than its parent's.
usage: s7_mutate_kernel.py N SEED SEEDSAMPLES STEPS"""
import sys, numpy as np
from collections import Counter
from chain import *
n=int(sys.argv[1]); rng=np.random.default_rng(int(sys.argv[2])); S0=int(sys.argv[3]); S=int(sys.argv[4])
CS=[(0.6,0.8),(2**-0.5,2**-0.5),(5/13,12/13),(0.8,0.6)]
def randB():
    r=int(rng.integers(2,5)); dens=rng.choice([0.1,0.15,0.25,0.35])
    return [(rng.integers(-1,2,(n,n))*(rng.random((n,n))<dens)).astype(complex) for _ in range(r)]
def mutate(B):
    B=[b.copy() for b in B]; t=rng.integers(0,7)
    if t<=1:
        i=rng.integers(0,len(B)); B[i][rng.integers(0,n),rng.integers(0,n)]=rng.choice([0,0,1,-1,0.6,0.8,-0.6,-0.8,1j,2])
    elif t==2 and len(B)<5:
        B.append((rng.integers(-1,2,(n,n))*(rng.random((n,n))<0.2)).astype(complex))
    elif t==3 and len(B)>1:
        B.pop(int(rng.integers(0,len(B))))
    elif t==4:
        i,j=rng.choice(n,2,replace=False); c,s=CS[int(rng.integers(0,len(CS)))]
        G=np.eye(n,dtype=complex); G[i,i]=c; G[j,j]=c; G[i,j]=-s; G[j,i]=s; B=[b@G for b in B]
    elif t==5:
        p=rng.permutation(n); U=np.zeros((n,n),complex)
        for i in range(n): U[p[i],i]=rng.choice([-1,1])
        B=[b@U for b in B]
    else:
        T=np.eye(n,dtype=complex); i,j=rng.choice(n,2,replace=False); T[i,j]=rng.choice([1,-1,0.5,2])
        Ti=np.linalg.inv(T); B=[T@b@Ti for b in B]
    return B
def score(B):
    K=normalize(B)
    if K is None: return None
    return dims(K)
pop=[]
for _ in range(S0):
    B=randB(); d=score(B)
    if d is not None and d[-1]>1 and len(d)-2>=2*n-5: pop.append((B,d))
print('seeds',len(pop),Counter(d for _,d in pop).most_common(8),flush=True)
best=max(len(d)-2 for _,d in pop); seen=Counter(); tried=0
for t in range(S):
    B,d=pop[int(rng.integers(0,len(pop)))]
    B2=mutate(B); d2=score(B2)
    if d2 is None: continue
    tried+=1; l2=len(d2)-2
    if d2[-1]>1:
        seen[d2]+=1
        if l2>=len(d)-3:
            pop.append((B2,d2))
            if len(pop)>500: pop.sort(key=lambda x:-len(x[1])); pop=pop[:300]
        if l2>best:
            best=l2; print('NEW BEST',l2,d2,[b.tolist() for b in B2],flush=True)
print('N',n,'seed',sys.argv[2],'mutants scored',tried,'max L among chains ending above 1:',best,'2N-2 =',2*n-2)
for d,c in sorted(seen.items(),key=lambda x:(-len(x[0]),-x[1]))[:14]: print(len(d)-2,d,c)
