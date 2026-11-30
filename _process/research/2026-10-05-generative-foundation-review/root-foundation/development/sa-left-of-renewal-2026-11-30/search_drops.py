"""Model S with one premise dropped. Programs check the premise kept and that the dropped one fails.
(a) demand not rising, renewal constant: look for a period beyond two.
(b) renewal rising, demand rising: look for a period beyond two or a run leaving every band."""
import itertools
def orbit(g,x,n):
    o=[x]
    for _ in range(n): x=g(x); o.append(x)
    return o
def period(o):
    t=o[len(o)//2:]
    for p in range(1,len(t)//2):
        if all(t[i]==t[i+p] for i in range(len(t)-p)): return p
sub=lambda a,b: max(a-b,0)
best=None
for c in range(1,5):
  for d in itertools.product(range(4),repeat=5):
    if all(d[i]<=d[i+1] for i in range(4)): continue  # Rises must fail
    g=lambda x: sub(c, d[min(x,4)])
    for x in range(c+1):
      o=orbit(g,x,60); p=period(o)
      if p and p>2:
        k=(c+sum(d),p,c,d,x,o[:p+1])
        if best is None or k<best: best=k
print('(a) demand not rising:', best)
best=None
for R in itertools.product(range(5),repeat=5):
  if all(R[i]>=R[i+1] for i in range(4)): continue
  for d in itertools.product(range(3),repeat=5):
    if not all(d[i]<=d[i+1] for i in range(4)): continue
    g=lambda x: sub(R[min(x,4)], d[min(x,4)])
    for x in range(5):
      o=orbit(g,x,60); p=period(o)
      if p and p>2:
        k=(sum(R)+sum(d),p,R,d,x,o[:p+1])
        if best is None or k<best: best=k
print('(b) renewal rising somewhere:', best)
