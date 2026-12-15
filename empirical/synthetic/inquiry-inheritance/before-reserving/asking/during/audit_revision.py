"""A second interpreter from real G forward. No imports from the two compared learners."""
from collections import Counter
import gzip
import hashlib
import json
import math
from pathlib import Path

from audit_day import settings, source, audit_h, output, require, np, S, check_close
from audit_return import forecast, extract, check_stored, amount_limit

HERE = Path(__file__).resolve().parent
METHODS = ("probe","fit","fit95","retract","reader","reader1","cheap","warn",
           "warnHalf","confidence","clock")
SITES = ("AA","BB","AB","BA")


def fresh(r):
    base = source.Bench(r["seed"])
    rnd = np.random.default_rng([r["seed"],20261215,133])
    x = source.settings(rnd,256,True)
    left = .94*np.tanh(x[:,:16] @ base.axes[0])
    right = .94*np.tanh(x[:,16:32] @ base.axes[1])
    right *= base.sign*np.where(x[:,base.cue]<=base.threshold,1,-1)
    a,b = rnd.random((256,2)).T
    y = np.where((2*a < 1+left)==(2*b < 1+right),1,-1)
    m = left*right
    changed = x[:,r["axis"]] > r["cut"]
    roots, meta = extract(r["sent"])
    earlier = next((k for k in range(1,len(roots)) if meta[k,1]),0)
    require(r["otherIsG"]==(roots[earlier].decode("ascii")==r["word"]),"wrong old version")
    readings = [np.rint(forecast(roots[k],x)*S).astype(int).tolist() for k in (0,earlier)]
    for site in SITES:
        active = np.repeat([s=="A" for s in site],128)
        direction = np.where(changed & active,-1,1)
        yield site,*readings,y*direction,m*direction


def verify(kind, version, room, l, r, y, m, book, counts):
    budget = amount_limit(room)
    prob = .5
    corr = size = read = 0
    history = [[0.,0.],[0.,0.]]
    triggers = ("warn","warnHalf","confidence","clock")
    start = None
    first = [None,None]
    acts = []
    for j,(x,z,v) in enumerate(zip(l,r,y.tolist(),strict=True)):
        if kind in triggers and start is None:
            evidence = 2*abs(corr)<size
            certain = not .1<=prob<=.9
            due = j==134 if kind=="clock" else certain and (evidence or kind=="confidence")
            if due:
                start = [j,prob,corr,size,budget,read]
        rule = kind
        if kind in triggers:
            rule = "probe" if start is None else "retract" if kind=="warnHalf" else "fit"
        if version=="resume" and j<134:
            rule = "probe"
        ix = int(x*z<0)
        if rule=="cheap":
            a = 0 if ix else x
        elif rule.startswith("reader"):
            u,w = history[ix]
            a = round(x*min(1,max(-1,u/(w+4000000))))
            if not a and x and (ix or version=="contact"):
                a = 1 if x>0 else -1
        else:
            if rule=="probe":
                a = round(prob*x+(1-prob)*z)
            elif rule=="retract":
                a = round((x+z)/2+(prob-.5)*(x-z)/2)
            elif rule in ("fit","fit95"):
                t = min(1,max(-1,corr/(size+4194304)))
                a = round((x+z)/2+t*(x-z)/2)
            else:
                raise ValueError(rule)
            if not a and x!=z:
                a = 1 if x>z else -1
        cap = math.isqrt(S*S+budget//8)-S
        require(cap*(2048+cap)*8<=budget<(cap+1)*(2049+cap)*8, "cap")
        a = min(cap,max(-cap,a))
        acts.append(a)
        if not a:
            continue
        budget += 2048*a*v-a*a
        read += 1
        if first[ix] is None:
            first[ix]=j+1
        if kind.startswith("reader"):
            u,w = history[ix]
            discount = .95 if kind=="reader" else 1
            history[ix] = [discount*u+S*x*v,discount*w+x*x]
        if x==z:
            continue
        decay = .95 if kind=="fit95" else 1
        corr = decay*corr + (2048*v-x-z)*(x-z)
        size = decay*size + (x-z)**2
        h = prob*(1+.8*v*(x/1024))
        other = (1-prob)*(1+.8*v*(z/1024))
        prob = h/(h+other)
    a = np.asarray(acts,dtype=np.int64)
    check_stored(book,room,a,y,m)
    p = a[128:]/1024
    check_close(book["second"], math.fsum(m[128:]**2-(p-m[128:])**2)/128)
    if version=="original":
        require(book["half"]==hashlib.sha256(a[:128].astype("<i2").tobytes()).hexdigest()[:24],
                "first half")
        require(book["change"]==start and book["seen"]==read,"decision")
    else:
        require(book["first"]==first, "first exposure")
    counts[version]+=1
    return acts


def examine(r,z,counts):
    counts["origins"]+=1
    if "start" not in r:
        require(len(r)==len(z)==1,"absent G")
        return
    counts["g"]+=1
    if min(r["start"])<81*512:
        enough = min(r["start"])>=16384
        require(r["closed"]==[[v-16384*int(enough) for v in r["start"]], r["G"] if enough else None]
                and len(z)==1,"entry")
        return
    data = next(settings(r))[1]
    old = {"arms":{"try":dict(r["h"],posted=r["mail"])}}
    money, word, _ = audit_h(dict(r,earned=r["G"],local=old),"local","try",counts,data[0])
    cash = [v-int(min(money)>=16384)*16384 for v in money]
    require(r["cash"]==cash, "opening cash")
    x,_,_,f=data[-1]
    new = f*word if isinstance(word,int) else output(word,x,f)
    if r["sent"]!=r["word"]:
        require(max(abs(forecast(r["sent"].encode("ascii"),x)-new)) < 1e-10, "wrong instructions")
    else:
        require(np.array_equal(new,f),"unchanged letter")
    room = min(cash)-81*512
    if room<0:
        require("AA" not in r and len(z)==1, "unfunded I")
        return
    counts["i"]+=1
    for site,l,u,y,m in fresh(r):
        def check(name,version,entry):
            try:
                return verify(name,version,room,l,u,y,m,entry,counts)
            except Exception as exc:
                raise RuntimeError(r["seed"],site,name,version) from exc
        actual = {k:check(k,"original",r[site][k]) for k in METHODS}
        for key,book in z[site].items():
            ver,name=key.split("/")
            path=check(name,ver,book)
            if ver=="resume":
                require(actual["probe"][:134]==path[:134],"modified history")
                if name=="fit":
                    require(path==actual["clock"],"late adoption")
            elif ver=="blank":
                require(actual[name]==path and book["first"][0] is None,"initial silent group")


def run(root,extra):
    counts=Counter()
    with gzip.open(root,"rt") as a,gzip.open(extra,"rt") as b:
        for i,r,z in zip(range(1315001,1319097),a,b,strict=True):
            u,v=json.loads(r),json.loads(z)
            require(u["seed"]==v["seed"]==i, "truncated")
            examine(u,v,counts)
    return counts


if __name__=="__main__":
    print(json.dumps(run(HERE/"revision.jsonl.gz",HERE/"repaired.jsonl.gz")))
