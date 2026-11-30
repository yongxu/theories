"""The row's two-stock model, conserving: state (level x, reserve r);
take a = min(d x, r + R x); next reserve r + R x - a (optionally capped at C, the excess lost); next level a.
Premises checked by the program on levels 0..12: d non-decreasing (and strictly, where asked), R non-increasing.
Reports the least period of the eventual cycle, and checks the start returns no sooner."""
def orbit(f,s,n):
    o=[s]
    for _ in range(n): s=f(s); o.append(s)
    return o
def period(o):
    t=o[len(o)//2:]
    for p in range(1,len(t)//2):
        if all(t[i]==t[i+p] for i in range(len(t)-p)): return p
sub=lambda a,b:max(a-b,0)
fams={
 'R=2(1-x)':lambda x: 2*sub(1,x),'R=3-x':lambda x: sub(3,x),'R=2-x':lambda x: sub(2,x),
 'R=1':lambda x:1,'R=2':lambda x:2,'R=4-x':lambda x: sub(4,x),'R=2(2-x)':lambda x:2*sub(2,x)}
dfs={'succ':lambda x:x+1,'id':lambda x:x,'2x':lambda x:2*x,'x+2':lambda x:x+2}
for cap in (None,0,1,2,3):
  found=[]
  for rn,R in fams.items():
    for dn,d in dfs.items():
      assert all(R(i)>=R(i+1) and d(i)<d(i+1) for i in range(12))
      f=lambda s:(lambda a:(a, (s[1]+R(s[0])-a) if cap is None else min(s[1]+R(s[0])-a,cap)))(min(d(s[0]),s[1]+R(s[0])))
      for x0 in range(4):
        for r0 in range(4 if cap is None else cap+1):
          o=orbit(f,(x0,r0),120); p=period(o)
          if p and p>2 and o[p]==o[0] and all(o[j]!=o[0] for j in range(1,p)):
            found.append((p,rn,dn,(x0,r0),o[:p+1]))
  found.sort(key=lambda t:(-t[0] if False else t[0], len(str(t))))
  print('cap',cap,'periods',sorted(set(t[0] for t in found)), found[:2])
