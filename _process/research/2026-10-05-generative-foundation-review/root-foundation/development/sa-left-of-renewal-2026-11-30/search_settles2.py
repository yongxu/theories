"""Model S witnesses that turn and then rest at a positive rest, renewal a step down at a threshold
(R x = hiR below t, loR from t, loR <= hiR) and demand x - e (both premises checked on 0..40)."""
def orbit(g,x,n):
    o=[x]
    for _ in range(n): x=g(x); o.append(x)
    return o
sub=lambda a,b: max(a-b,0)
out=[]
for hiR in range(1,8):
 for loR in range(0,hiR+1):
  for t in range(1,8):
   for e in range(0,4):
     R=lambda x: hiR if x<t else loR; d=lambda x: sub(x,e)
     assert all(R(i)>=R(i+1) and d(i)<=d(i+1) for i in range(40))
     g=lambda x: sub(R(x),d(x))
     for x in range(hiR+1):
       o=orbit(g,x,14); p=o[-1]
       if p>0 and g(p)==p and o[0]!=p and o[1]!=p and o[2]!=p and (o[0]<o[1])!=(o[1]<o[2]):
         out.append((hiR+loR+t+e+x,hiR,loR,t,e,x,o[:7]))
out.sort(); [print(r) for r in out[:6]]
