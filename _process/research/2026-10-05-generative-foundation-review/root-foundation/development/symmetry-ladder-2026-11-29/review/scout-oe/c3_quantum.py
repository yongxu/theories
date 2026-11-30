import numpy as np, itertools, sys
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
def isqrt(S):
    w,V=np.linalg.eigh(S); return V@np.diag(w**-0.5)@V.conj().T
def channel(n,m,r):
    P=np.zeros((n,n)); idx=rng.choice(n,r,replace=False); P[idx,idx]=1
    B=[P@(rng.integers(-2,3,(n,n))+1j*rng.integers(-2,3,(n,n))*(rng.random()<0.5)) * (rng.random((n,n))<0.6) for _ in range(m)]
    S=sum(b.conj().T@b for b in B)
    if np.linalg.matrix_rank(S)<n: return None
    T=isqrt(S); return [b@T for b in B]
def adj(K,Y): return sum(k.conj().T@Y@k for k in K)
def basis(n):
    for i in range(n):
        for j in range(n):
            E=np.zeros((n,n),complex); E[i,j]=1; yield E
def Zk(K,n,k):
    # rows: linear functional A -> entries of A W - W adj^k(A), for words W
    words=[np.eye(n)]
    for _ in range(k): words=[w@kk for w in words for kk in K]  # W = K_{i1}...K_{ik}? adjoint of k-fold uses words
    cols=[]
    for E in basis(n):
        Ak=E
        for _ in range(k): Ak=adj(K,Ak)
        cols.append(np.concatenate([(E@W - W@Ak).ravel() for W in words]))
    M=np.array(cols).T
    u,s,vh=np.linalg.svd(M)
    null=vh[(s>1e-9).sum():].conj()
    return null  # basis rows of Z_k
def same(A,B):
    if A.shape[0]!=B.shape[0]: return False
    if A.shape[0]==0: return True
    return np.linalg.matrix_rank(np.vstack([A,B]),tol=1e-7)==A.shape[0]
hits=0
for trial in range(4000):
    n=rng.choice([2,3]); m=rng.choice([1,2,3]); r=rng.integers(1,n)
    K=channel(n,m,r)
    if K is None: continue
    Z=[Zk(K,n,k) for k in range(5)]
    for k in range(1,3):
        if same(Z[k+1],Z[k]) and not same(Z[k+2],Z[k+1]):
            hits+=1
            if hits<=3:
                print('HIT n',n,'m',m,'k',k,'dims',[z.shape[0] for z in Z]); print([np.round(x,3) for x in K])
print('hits',hits)
from collections import Counter
cnt=Counter(); eqpat=Counter()
for trial in range(3000):
    n=int(rng.choice([2,3])); m=int(rng.choice([1,2,3])); r=int(rng.integers(1,n))
    K=channel(n,m,r)
    if K is None: continue
    Z=[Zk(K,n,k) for k in range(5)]
    d=tuple(z.shape[0] for z in Z); cnt[(n,d)]+=1
    eqpat[tuple(same(Z[k+1],Z[k]) for k in range(4))]+=1
print(cnt.most_common(15)); print(eqpat.most_common(10))
