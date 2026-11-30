# Check of the proof's key lemma: for k>=1, Z_{k+1} <= Z_k forces supp Phi^{k+1}(1) = supp Phi^k(1).
import numpy as np, sys
from c3_flag import channel, Zk, same
rng=np.random.default_rng(7)
import c3_flag; c3_flag.rng=rng
def rho_rank(K,n,k):
    X=np.eye(n,dtype=complex)
    for _ in range(k): X=sum(a@X@a.conj().T for a in K)
    return np.linalg.matrix_rank(X,tol=1e-8)
def sub(A,B): # A <= B as row spaces
    if A.shape[0]==0: return True
    return np.linalg.matrix_rank(np.vstack([A,B]),tol=1e-6)==B.shape[0] if B.shape[0] else False
flags={3:[[3,2,1],[3,2,2],[3,1,1]],4:[[4,3,2],[4,3,1],[4,2,1],[4,3,2,1],[4,2,2],[4,3,3]]}
tot=drop=incl_with_drop=incl_nodrop=c3bad=0
for t in range(2500):
    n=int(rng.choice([3,4])); fl=flags[n][rng.integers(len(flags[n]))]; m=int(rng.choice([2,3]))
    K=channel(n,m,fl,rng.choice([0,0.3,0.5,0.8]),rng.random()<0.3)
    if K is None: continue
    tot+=1
    Z=[Zk(K,n,k) for k in range(5)]; r=[rho_rank(K,n,k) for k in range(5)]
    for k in range(1,3):
        d = r[k+1]<r[k]; inc=sub(Z[k+1],Z[k])
        drop+=d
        if inc and d: incl_with_drop+=1
        if inc and not d: incl_nodrop+=1
        if same(Z[k+1],Z[k]) and not same(Z[k+2],Z[k+1]): c3bad+=1
print('channels',tot,'steps with support drop',drop,'Z_{k+1}<=Z_k with drop',incl_with_drop,'without drop',incl_nodrop,'C3 violations',c3bad)
