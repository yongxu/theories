"""Search 6: local search. Start from the staircase channel (L = 2N-2) and from random sparse channels;
mutate (change one entry of one B_i, add or drop a B_i, right-multiply by a plane rotation or a signed
permutation, conjugate by a sparse invertible matrix), re-normalize (K_i = B_i (sum B*B)^(-1/2)), and keep
a mutant whose chain is at least as long as its parent's minus one. Looks for L > 2N-2.
usage: s6_mutate.py N SEED STEPS"""
import sys, numpy as np
from collections import Counter
from chain import *
n=int(sys.argv[1]); rng=np.random.default_rng(int(sys.argv[2])); S=int(sys.argv[3])
CS=[(0.6,0.8),(2**-0.5,2**-0.5),(5/13,12/13),(0.8,0.6)]
def stairK(n,a=.6,b=.8):
    U=np.zeros((n,n))
    for j in range(n-2): U[j+1,j]=1
    U[0,n-2]=a; U[n-1,n-2]=b; U[0,n-1]=b; U[n-1,n-1]=-a
    E=np.zeros((n,n)); E[0,0]=1
    return [(E@U).astype(complex),((np.eye(n)-E)@U).astype(complex)]
def randB():
    r=int(rng.integers(2,4)); dens=rng.choice([0.15,0.25,0.35])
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
pop=[(stairK(n),score(stairK(n)))]
for _ in range(30):
    B=randB(); d=score(B)
    if d is not None: pop.append((B,d))
best=max(len(d)-2 for _,d in pop); seen=Counter(); tried=0
for t in range(S):
    B,d=pop[int(rng.integers(0,len(pop)))]
    B2=mutate(B); d2=score(B2)
    if d2 is None: continue
    tried+=1; l2=len(d2)-2; seen[d2]+=1
    if l2>=len(d)-3:
        pop.append((B2,d2))
        if len(pop)>400: pop.sort(key=lambda x:-len(x[1])); pop=pop[:250]
    if l2>best:
        best=l2; print('NEW BEST',l2,d2,[b.tolist() for b in B2],flush=True)
print('N',n,'seed',sys.argv[2],'mutants scored',tried,'max L',best,'target (2N-2)+1 =',2*n-1)
top=sorted(seen.items(),key=lambda x:(-len(x[0]),-x[1]))[:14]
for d,c in top: print(len(d)-2,d,c)
