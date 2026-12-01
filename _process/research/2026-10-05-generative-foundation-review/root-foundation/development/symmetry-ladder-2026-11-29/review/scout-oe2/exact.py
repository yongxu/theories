"""Exact arithmetic (fractions) for real rational Kraus operators: the dimension sequence of the zero-gap
chain, by Gaussian elimination over Q. Run on the staircase channel of ChainLength.lean (stairChannel m,
N = m + 2): Kraus operators P V^T and (1 - P) V^T with P = |0><0| and V the staircase matrix."""
from fractions import Fraction as F
def mm(A,B): return [[sum(a*b for a,b in zip(r,c)) for c in zip(*B)] for r in A]
def tr(A): return [list(r) for r in zip(*A)]
def sub(A,B): return [[a-b for a,b in zip(r,s)] for r,s in zip(A,B)]
def add(A,B): return [[a+b for a,b in zip(r,s)] for r,s in zip(A,B)]
def nullspace(rows,ncols):
    """basis of {x : rows x = 0} over Q"""
    M=[list(r) for r in rows]; piv=[]; r=0
    for c in range(ncols):
        p=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; inv=1/M[r][c]; M[r]=[x*inv for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0:
                f=M[i][c]; M[i]=[x-f*y for x,y in zip(M[i],M[r])]
        piv.append(c); r+=1
        if r==len(M): break
    free=[c for c in range(ncols) if c not in piv]; out=[]
    for f in free:
        x=[F(0)]*ncols; x[f]=F(1)
        for i,c in enumerate(piv): x[c]=-M[i][f]
        out.append(x)
    return out
def adj(K,Y):
    n=len(Y); S=[[F(0)]*n for _ in range(n)]
    for k in K: S=add(S,mm(mm(tr(k),Y),k))
    return S
def dims(K,kmax=60):
    n=len(K[0]); basis=[]
    for i in range(n):
        for j in range(n):
            E=[[F(0)]*n for _ in range(n)]; E[i][j]=F(1); basis.append(E)
    out=[len(basis)]; imgs=[b for b in basis]      # imgs[t] = adj^k(basis[t])
    for k in range(kmax):
        # constraint on coefficients c: sum_t c_t (imgs_t K_i - K_i adj(imgs_t)) = 0
        cols=[]
        for B in imgs:
            aB=adj(K,B); v=[]
            for Ki in K:
                D=sub(mm(B,Ki),mm(Ki,aB)); v+= [x for r in D for x in r]
            cols.append(v)
        rows=[list(r) for r in zip(*cols)] if cols else []
        ns=nullspace(rows,len(basis)) if rows else [[F(int(i==j)) for j in range(len(basis))] for i in range(len(basis))]
        nb=[]; ni=[]
        for x in ns:
            Bn=[[sum(x[t]*basis[t][i][j] for t in range(len(basis))) for j in range(n)] for i in range(n)]
            nb.append(Bn); ni.append(adj(K,[[sum(x[t]*imgs[t][i][j] for t in range(len(basis))) for j in range(n)] for i in range(n)]))
        out.append(len(nb))
        if len(nb)==len(basis): break
        basis,imgs=nb,ni
    return out
def stair(m):
    n=m+2; V=[[F(0)]*n for _ in range(n)]
    for i in range(m): V[i][i+1]=F(1)
    V[m][0]=F(3,5); V[m][m+1]=F(4,5); V[m+1][0]=F(4,5); V[m+1][m+1]=F(-3,5)
    return V
if __name__=='__main__':
    for m in range(0,5):
        n=m+2; V=stair(m); I=[[F(int(i==j)) for j in range(n)] for i in range(n)]
        assert mm(V,tr(V))==I
        P=[[F(int(i==j==0)) for j in range(n)] for i in range(n)]
        K=[mm(P,tr(V)),mm(sub(I,P),tr(V))]
        assert add(mm(tr(K[0]),K[0]),mm(tr(K[1]),K[1]))==I
        d=dims(K); print('N',n,'exact dims',d,'L',len(d)-2,'2N-2',2*n-2)
