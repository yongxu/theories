import itertools
def matmul(A,B,n): return tuple(tuple(any(A[i][l] and B[l][j] for l in range(n)) for j in range(n)) for i in range(n))
def Z(Mk,n):
    R=frozenset(t for i in range(n) for t in range(n) if Mk[i][t])
    par=list(range(n))
    def f(x):
        while par[x]!=x: x=par[x]
        return x
    for i in range(n):
        s=[t for t in range(n) if Mk[i][t]]
        for t in s[1:]: par[f(t)]=f(s[0])
    E=frozenset(frozenset(t for t in range(n) if f(t)==f(r)) for r in range(n))
    return (R, frozenset(c for c in E if len(c)>1))
found=0
for n in (2,3,4):
    for bits in itertools.product((0,1), repeat=n*n):
        M=tuple(tuple(bits[i*n:(i+1)*n]) for i in range(n))
        if any(not any(r) for r in M): continue
        I=tuple(tuple(i==j for j in range(n)) for i in range(n))
        P=[I]
        for k in range(7): P.append(matmul(P[-1],M,n))
        Zs=[Z(p,n) for p in P]
        for k in range(1,4):
            if Zs[k+1]==Zs[k] and Zs[k+2]!=Zs[k+1]:
                found+=1
                if found<=6: print('n',n,'k',k,M,Zs[k:k+3])
print('found',found)
