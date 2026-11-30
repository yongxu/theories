"""Closed-form regimes of model S (next level R x - d x) whose run turns and then rests at a positive rest.
Premises checked by the program on 0..20: R non-increasing, d non-decreasing."""
def orbit(g,x,n):
    o=[x]
    for _ in range(n): x=g(x); o.append(x)
    return o
sub=lambda a,b: max(a-b,0)
out=[]
for a in range(1,8):
  for kR in (0,1):
    for b in range(0,5):
      for kd in (0,1):
        for c0 in range(0,3):
          R=lambda x: sub(a, kR*x // 2) if kR else a
          d=lambda x: c0 + kd*sub(x,b)
          assert all(R(i)>=R(i+1) and d(i)<=d(i+1) for i in range(20))
          g=lambda x: sub(R(x),d(x))
          for x in range(0,a+1):
            o=orbit(g,x,12)
            p=o[-1]
            if p>0 and g(p)==p and o[0]!=p and o[1]!=p and o[2]!=p and (o[0]<o[1])!=(o[1]<o[2]):
              out.append((a+b+c0+x,a,kR,b,kd,c0,x,o[:7]))
out.sort(); [print(r) for r in out[:8]]
