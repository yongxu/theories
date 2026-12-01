# Structured search for C3: channels whose range supports rho_k (support of Phi^k(1)) strictly drop.
# Kraus K_i map rho_j into rho_{j+1} for a coordinate flag; columns of the Stinespring isometry are
# Gram-Schmidt'ed deepest-first so the flag structure survives normalisation.
import numpy as np, sys, itertools
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
def channel(n,m,flag,sparse,cplx):
    # flag: list of dims n=f0>f1>...>fl=f_{l+1} ; rho_j = span(e_0..e_{f_j -1})
    # basis vector e_j has level L(j)=max{t: j<f_t}; K maps e_j into rho_{min(L+1,last)}
    V=np.zeros((m*n,n),complex)
    for j in range(n):
        L=max(t for t in range(len(flag)) if j<flag[t])
        tgt=flag[min(L+1,len(flag)-1)]
        for _ in range(50):
            if sparse:
                v=rng.integers(-1,2,(m,n)).astype(complex)*(rng.random((m,n))<sparse)
                if cplx: v=v+1j*rng.integers(-1,2,(m,n))*(rng.random((m,n))<sparse/2)
            else:
                v=rng.normal(size=(m,n))+ (1j*rng.normal(size=(m,n)) if cplx else 0)
            v[:,tgt:]=0
            v=v.ravel()
            for i in range(j): v=v-V[:,i]*(V[:,i].conj()@v)
            nv=np.linalg.norm(v)
            if nv>1e-9: break
        else: return None
        V[:,j]=v/nv
    return [V[i*n:(i+1)*n,:] for i in range(m)]
def adj(K,Y): return sum(k.conj().T@Y@k for k in K)
def Zk(K,n,k):
    words=[np.eye(n)]
    for _ in range(k): words=[w@kk for w in words for kk in K]
    cols=[]
    for i in range(n):
        for j in range(n):
            E=np.zeros((n,n),complex); E[i,j]=1
            Ak=E
            for _ in range(k): Ak=adj(K,Ak)
            cols.append(np.concatenate([(E@W - W@Ak).ravel() for W in words]))
    M=np.array(cols).T
    u,s,vh=np.linalg.svd(M)
    return vh[(s>1e-8).sum():].conj()
def same(A,B):
    if A.shape[0]!=B.shape[0]: return False
    if A.shape[0]==0: return True
    return np.linalg.matrix_rank(np.vstack([A,B]),tol=1e-6)==A.shape[0]
if __name__=="__main__":
    from collections import Counter
    flags={3:[[3,2,1]],4:[[4,3,2],[4,3,1],[4,2,1],[4,3,2,1]]}
    hits=0; eq=0; tot=0; pats=Counter()
    N=int(sys.argv[2]) if len(sys.argv)>2 else 2000
    for trial in range(N):
        n=int(rng.choice([3,3,4])); fl=flags[n][rng.integers(len(flags[n]))]
        m=int(rng.choice([2,3,4])) if n==3 else int(rng.choice([2,3]))
        sparse=rng.choice([0,0.3,0.5,0.8]); cplx=rng.random()<0.3
        K=channel(n,m,fl,sparse,cplx)
        if K is None: continue
        tot+=1
        kmax=len(fl)+1
        Z=[Zk(K,n,k) for k in range(kmax+1)]
        d=tuple(z.shape[0] for z in Z)
        for k in range(1,kmax-1):
            if same(Z[k+1],Z[k]):
                eq+=1
                if not same(Z[k+2],Z[k+1]):
                    hits+=1; pats[(tuple(fl),k,d)]+=1
                    if hits<=6:
                        print('HIT n',n,'m',m,'flag',fl,'k',k,'dims',d,'sparse',sparse)
                        for x in K: print(np.round(x,4))
    print('tot',tot,'equal steps',eq,'hits',hits); print(pats.most_common(10))
