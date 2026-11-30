"""Whole-number search for row SA. Every premise is checked by the program.
Model S: next level = R(x) - d(x) (natural subtraction), d non-decreasing, R non-increasing.
"""
import itertools, sys

def nondecr(f, top): return all(f[a] <= f[b] for a in range(top+1) for b in range(a, top+1))
def nonincr(f, top): return all(f[a] >= f[b] for a in range(top+1) for b in range(a, top+1))
def orbit(g, x, n):
    out=[x]
    for _ in range(n): x=g(x); out.append(x)
    return out
def eventual_period(seq):
    # seq long; find least p with seq[-1-k]==seq[-1-k-p] for a tail
    tail=seq[len(seq)//2:]
    for p in range(1,len(tail)//2):
        if all(tail[i]==tail[i+p] for i in range(len(tail)-p)): return p
    return None

TOP=5  # levels 0..TOP considered
def funcs(nonincr_or_nondecr, top, maxv):
    for vals in itertools.product(range(maxv+1), repeat=top+1):
        if nonincr_or_nondecr(list(vals), top): yield list(vals)

# ---- Model S: every regime, every start: antitone, keeps [0, R(0)], period <=2 from 2*R0, unique rest
count=0; found={'damped':None,'alt':None,'norest':None}
for R in funcs(nonincr, 4, 4):
    for d in funcs(nondecr, 4, 4):
        hi=R[0]
        Rf=lambda x: R[min(x,4)]; df=lambda x: d[min(x,4)]
        # extend beyond 4 constantly (keeps monotonicity)
        g=lambda x: max(Rf(x)-df(x),0)
        assert all(g(b) <= g(a) for a in range(hi+1) for b in range(a,hi+1)), "antitone failed"
        assert all(g(y) <= hi for y in range(hi+1))
        rests=[p for p in range(hi+1) if g(p)==p]
        assert len(rests)<=1
        for x in range(hi+1):
            o=orbit(g,x,2*hi+6)
            for n in range(2*hi, 2*hi+4): assert o[n+2]==o[n]
            count+=1
            N=2*hi
            if o[N+1]==o[N]:
                assert o[N] in rests
                if found['damped'] is None and o[0]!=o[1] and o[1]!=o[2] and o[0]!=o[2] and o[2]!=o[3]:
                    found['damped']=(R,d,x,o[:8])
            else:
                a,b=sorted((o[N],o[N+1]))
                for p in rests: assert a<p<b
                assert all(o[n] not in rests for n in range(len(o)))
                if found['alt'] is None and rests and o[0]!=o[2]: found['alt']=(R,d,x,o[:8],rests)
                if found['norest'] is None and not rests: found['norest']=(R,d,x,o[:8])
print('model S: checked', count, 'regime-start pairs; all antitone, rest-or-period-two, rest unique, alternation straddles rest')
for k,v in found.items(): print(k, v)

# ---- Wall 1 (carried reserve, 2D): state (x, r); take a=min(d x, r + R x); r' = min(r + R x - a, C); x' = a
best=None
for R in funcs(nonincr, 3, 3):
  for d in funcs(nondecr, 3, 3):
    for C in range(0,4):
      Rf=lambda x: R[min(x,3)]; df=lambda x: d[min(x,3)]
      def step(s):
          x,r=s; a=min(df(x), r+Rf(x)); return (a, min(r+Rf(x)-a, C))
      for x0 in range(4):
        for r0 in range(C+1):
          o=orbit(step,(x0,r0),60); p=eventual_period(o)
          if p and p>2 and (best is None or p>best[0]): best=(p,R,d,C,(x0,r0),o[:14])
print('carried reserve, longest period found:', best)

# ---- Wall 2 (the level adds what it takes, capped at hi): x' = min(x + min(d x, R), hi)
for hi in range(1,7):
  for R in range(1,4):
    for d in ([lambda x:1],[lambda x:x+1]):
      g=lambda x: min(x+min(d[0](x),R),hi)
      assert all(g(a)<=g(b) for a in range(hi+1) for b in range(a,hi+1))
      o=orbit(g,0,hi+3); assert all(o[n]<=o[n+1] for n in range(len(o)-1)) and o[hi]==hi and o[-1]==hi
print('wall: funded climb checked; witness hi=3,R=2,d=succ from 0:', orbit(lambda x:min(x+min(x+1,2),3),0,5))
print('wall unit: x->min(x+1,3) from 0:', orbit(lambda x:min(x+1,3),0,5))
