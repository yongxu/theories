"""Carried reserve, smallest witnesses of a period beyond two. Premises checked by the program:
demand non-decreasing (here: strictly rising families), renewal constant, cap C.
State (x, r): take a = min(d x, r + R); r' = min(r + R - a, C); x' = a."""
def orbit(f,s,n):
    o=[s]
    for _ in range(n): s=f(s); o.append(s)
    return o
def period(o):
    t=o[len(o)//2:]
    for p in range(1,len(t)//2):
        if all(t[i]==t[i+p] for i in range(len(t)-p)): return p
res=[]
for name,d in [('id',lambda x:x),('succ',lambda x:x+1),('2x',lambda x:2*x)]:
  for R in range(1,5):
    for C in range(0,6):
      f=lambda s: (lambda a: (a, min(s[1]+R-a, C)))(min(d(s[0]), s[1]+R))
      for x0 in range(0,6):
        for r0 in range(C+1):
          o=orbit(f,(x0,r0),80); p=period(o)
          assert all(d(a)<=d(a+1) for a in range(10))
          if p and p>2: res.append((R+C+x0+r0,p,name,R,C,(x0,r0),o[:12]))
res.sort()
for r in res[:8]: print(r)
print(len(res))
