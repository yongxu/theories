"""Search 3: K_i = B_i Q^(-1/2) U, B_i sparse small-integer (Q = sum B*B), U a structured unitary:
a signed permutation times up to two plane rotations with (c,s) in {(3/5,4/5),(1/sqrt2,1/sqrt2),(5/13,12/13)}.
usage: s3_struct.py N SEED SAMPLES"""
import sys, numpy as np
from collections import Counter
from chain import *
n=int(sys.argv[1]); rng=np.random.default_rng(int(sys.argv[2])); S=int(sys.argv[3])
CS=[(0.6,0.8),(2**-0.5,2**-0.5),(5/13,12/13)]
def randU():
    p=rng.permutation(n); U=np.zeros((n,n)); 
    for i in range(n): U[p[i],i]=rng.choice([-1,1])
    for _ in range(int(rng.integers(0,3))):
        i,j=rng.choice(n,2,replace=False); c,s=CS[int(rng.integers(0,3))]
        G=np.eye(n); G[i,i]=c; G[j,j]=c; G[i,j]=-s; G[j,i]=s; U=U@G
    return U
cnt=Counter(); seqs=Counter(); best={}
for t in range(S):
    r=int(rng.integers(2,5)); dens=rng.choice([0.1,0.15,0.25,0.35,0.5]); vals=rng.choice([1,2])
    B=[rng.integers(-vals,vals+1,(n,n))*(rng.random((n,n))<dens) for _ in range(r)]
    if rng.random()<0.3:   # projections onto coordinate blocks: the pinching family
        lab=rng.integers(0,r,n); B=[np.diag((lab==i).astype(int)) for i in range(r)]
    K=normalize([b.astype(complex) for b in B])
    if K is None: continue
    U=randU(); K=[k@U for k in K]
    d=dims(K); l=len(d)-2; cnt[l]+=1
    if l>=2*n-3: seqs[d]+=1
    if l not in best: best[l]=(d,[b.tolist() for b in B],U.tolist())
print('N',n,'seed',sys.argv[2],'samples',S,'L histogram',sorted(cnt.items()))
print('sequences with L >= 2N-3:',sorted(seqs.items(),key=lambda x:-x[1])[:25])
m=max(best); print('max L',m,best[m])
