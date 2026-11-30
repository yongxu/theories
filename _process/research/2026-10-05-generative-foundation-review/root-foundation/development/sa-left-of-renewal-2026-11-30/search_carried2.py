"""Carried reserve with renewal non-increasing in the level and demand non-decreasing (both checked).
State (x, r): take a = min(d x, r + R x); r' = min(r + R x - a, C); x' = a. Levels above 3 read as 3."""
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
for R in itertools.product(range(4),repeat=4):
  if not all(R[i]>=R[i+1] for i in range(3)): continue
  for d in itertools.product(range(4),repeat=4):
    if not all(d[i]<=d[i+1] for i in range(3)): continue
    for C in range(4):
      def f(s):
          x,r=s; a=min(d[min(x,3)], r+R[min(x,3)]); return (a, min(r+R[min(x,3)]-a, C))
      for x0 in range(4):
        for r0 in range(C+1):
          o=orbit(f,(x0,r0),80); p=period(o)
          if p and p>2: res.append((sum(R)+sum(d)+C,p,R,d,C,(x0,r0),o[:p+1]))
res.sort(); print(len(res))
for r in res[:6]: print(r)
print('periods seen', sorted(set(r[1] for r in res)))
