import numpy as np, sys
from collections import Counter
rng=np.random.default_rng(int(sys.argv[1]))
def isqrt(S):
    w,V=np.linalg.eigh(S); return V@np.diag(w**-0.5)@V.conj().T
def adj(K,Y): return sum(k.conj().T@Y@k for k in K)
def iterZ(K,n,kmax):
    # iterZeroGap k = {A : gap(adj^j A)=0, j<k}; gap(B)=0 iff B K_i = K_i adj(B)
    dims=[]
    for k in range(kmax+1):
        cols=[]
        for i in range(n):
            for j in range(n):
                E=np.zeros((n,n),complex); E[i,j]=1
                rows=[]; B=E
                for _ in range(k):
                    aB=adj(K,B); rows+= [(B@Ki-Ki@aB).ravel() for Ki in K]; B=aB
                cols.append(np.concatenate(rows) if rows else np.zeros(0))
        if k==0: dims.append(n*n); continue
        M=np.array(cols).T; s=np.linalg.svd(M,compute_uv=False); dims.append(n*n-(s>1e-9).sum())
    return tuple(dims)
cnt=Counter(); best=None; checked=0
for t in range(20000):
    n=2; m=int(rng.integers(1,5))
    B=[(rng.integers(-3,4,(n,n))+1j*rng.integers(-3,4,(n,n))*(rng.random()<0.4))*(rng.random((n,n))<0.6) for _ in range(m)]
    S=sum(b.conj().T@b for b in B)
    if np.linalg.matrix_rank(S)<n: continue
    T=isqrt(S); K=[b@T for b in B]
    d=iterZ(K,n,4); cnt[d]+=1; checked+=1
    if d[3]!=d[2] and best is None: best=(B,d)
print('draws 20000 checked', checked); print(cnt.most_common(20)); print('witness', best)
