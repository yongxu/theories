"""Search 5: tally the dimension sequences found in this sample, through the first repeat.
Right-normalize sparse integer families and optionally multiply them by a structured unitary.
usage: s5_census.py N SEED SAMPLES"""
import sys, numpy as np
from collections import Counter
from chain import *
n=int(sys.argv[1]); rng=np.random.default_rng(int(sys.argv[2])); S=int(sys.argv[3])
CS=[(0.6,0.8),(2**-0.5,2**-0.5),(5/13,12/13)]
def randU():
    p=rng.permutation(n); U=np.zeros((n,n))
    for i in range(n): U[p[i],i]=rng.choice([-1,1])
    for _ in range(int(rng.integers(0,3))):
        i,j=rng.choice(n,2,replace=False); c,s=CS[int(rng.integers(0,3))]
        G=np.eye(n); G[i,i]=c; G[j,j]=c; G[i,j]=-s; G[j,i]=s; U=U@G
    return U
seqs=Counter()
for t in range(S):
    r=int(rng.integers(1,5)); dens=rng.choice([0.1,0.15,0.25,0.35,0.5,0.7]); vals=rng.choice([1,2])
    B=[rng.integers(-vals,vals+1,(n,n))*(rng.random((n,n))<dens) for _ in range(r)]
    if rng.random()<0.15: B=[b+1j*rng.integers(-1,2,(n,n))*(rng.random((n,n))<dens) for b in B]
    K=normalize([b.astype(complex) for b in B])
    if K is None: continue
    if rng.random()<0.5:
        U=randU(); K=[k@U for k in K]
    seqs[dims(K)]+=1
print('N',n,'seed',sys.argv[2],'samples',S,'channels',sum(seqs.values()),'distinct sequences',len(seqs))
for d,c in sorted(seqs.items(),key=lambda x:(-len(x[0]),x[0])): print(len(d)-2,d,c)
