"""One model, carry C: state (x, r); left = (r + R x) - d x (natural subtraction);
next level = left; next reserve = min(left, C). C = 0 is model S (next level R x - d x).
Premises checked by the program: R non-increasing, d non-decreasing (levels above 4 read as 4)."""
import itertools
def orbit(f,s,n):
    o=[s]
    for _ in range(n): s=f(s); o.append(s)
    return o
def period(o):
    t=o[len(o)//2:]
    for p in range(1,len(t)//2):
        if all(t[i]==t[i+p] for i in range(len(t)-p)): return p
res=[]
for R in itertools.product(range(5),repeat=5):
  if not all(R[i]>=R[i+1] for i in range(4)): continue
  for d in itertools.product(range(5),repeat=5):
    if not all(d[i]<=d[i+1] for i in range(4)): continue
    for C in range(0,4):
      def f(s):
          x,r=s; left=max(r+R[min(x,4)]-d[min(x,4)],0); return (left, min(left,C))
      for x0 in range(5):
        o=orbit(f,(x0,0),100); p=period(o)
        if C==0: assert p in (1,2), (R,d,x0,o[:10])
        if p and p>2: res.append((sum(R)+sum(d)+C+x0,p,R,d,C,x0,o[:p+1]))
res.sort(); print(len(res)); [print(r) for r in res[:4]]
print(sorted(set(r[1] for r in res)))
