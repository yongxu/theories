"""Search 1b: as s1_sparse, recording the dimension sequences of the longest chains.
usage: s1b_sparse.py N SEED SAMPLES"""
import sys, numpy as np
from collections import Counter
from chain import *
n=int(sys.argv[1]); rng=np.random.default_rng(int(sys.argv[2])); S=int(sys.argv[3])
cnt=Counter(); seqs=Counter(); best={}
for t in range(S):
    r=int(rng.integers(2,5)); dens=rng.choice([0.1,0.15,0.25,0.35,0.5])
    vals=rng.choice([1,2,3])
    B=[rng.integers(-vals,vals+1,(n,n))*(rng.random((n,n))<dens) for _ in range(r)]
    if rng.random()<0.2: B=[b+1j*rng.integers(-1,2,(n,n))*(rng.random((n,n))<dens) for b in B]
    K=normalize([b.astype(complex) for b in B])
    if K is None: continue
    d=dims(K); l=len(d)-2; cnt[l]+=1
    if l>=2*n-3: seqs[d]+=1
    if l not in best: best[l]=(d,[b.tolist() for b in B])
print('N',n,'seed',sys.argv[2],'samples',S,'L histogram',sorted(cnt.items()))
print('sequences with L >= 2N-3:',sorted(seqs.items(),key=lambda x:-x[1])[:25])
m=max(best); print('max L',m,best[m])
