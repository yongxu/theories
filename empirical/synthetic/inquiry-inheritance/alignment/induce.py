"""All forecasting and buying decisions. No seed, latent phases or test directions."""
import math
import numpy as np
from wire import EMPTY, decode, encode, rescale, run


def scalar(p,t):
    norm = float(np.vdot(p,p).real)
    return complex(np.vdot(p,t))/norm if norm else 0j


def propose(x,y,t):
    # Cross moment of the residual. Whitening here uses the public input scale,
    # not a sensor orientation or a list of phase directions.
    a,s,b = np.linalg.svd(4/len(t) * (x.T @ (y*t[:,None])), full_matrices=False)
    u = a[:,0]
    pivot = u[np.argmax(abs(u))]
    orient = pivot/abs(pivot)
    return u*orient.conjugate()*math.sqrt(s[0]), b[0]*orient*math.sqrt(s[0])


def quality(word, rows):
    x,y,t = rows
    p = run(word,x,y)
    return float((2*np.vdot(p,t).real-np.vdot(p,p).real)/len(t))


def compose(buy):
    candidate = encode([propose(*buy("fit",1536))])
    q = quality(candidate,buy("select",256))
    return ("first" if q > .03 else "retire", candidate if q > .03 else EMPTY,
            dict(proposal=candidate.decode(),score=q))


def change(letter, buy, balance, price, extend=True):
    x,y,t = buy("check",96)
    r = scalar(run(letter,x,y),t).real
    info = dict(diagnosis=r)
    if r >= .78:
        return "keep",letter,info
    if r <= -.78:
        return "flip",rescale(letter,-1),info
    n = next((m for m in (1536,768,384,192,96) if (96+m+128+256+64)*price <= balance),0)
    if not n:
        return "retire",EMPTY,info
    x,y,t = buy("fit",n)
    p = run(letter,x,y)
    c = scalar(p,t)
    if abs(c)>1.5:
        c *= 1.5/abs(c)
    tuned = rescale(letter,c)
    choices = dict(retire=EMPTY,keep=letter,flip=rescale(letter,-1),refit=tuned)
    if extend:
        extra = propose(x,y,t-c*p)
        choices["extend"] = encode(decode(tuned)+[extra])
    data = buy("select",128)
    qs = {k:quality(w,data) for k,w in choices.items()}
    old = max(("keep","flip","refit"),key=qs.get)
    best = old if qs[old]>.03 else "retire"
    if extend and qs["extend"] > max(.03,qs[old]+.03):
        best = "extend"
    info.update(coef=[c.real,c.imag],scores=qs,proposal=choices.get("extend",EMPTY).decode())
    return best,choices[best],info


def review(letter,buy):
    log = []
    if letter == EMPTY:
        return "retire",EMPTY,log
    total = norm = 0.0
    for m in range(32,257,32):
        x,y,t = buy("read",32)
        p = run(letter,x,y)
        total += float(2*np.vdot(p,t).real)
        norm += float(np.vdot(p,p).real)
        log.append([total,norm])
        if (abs(total)-norm)/m > 2/math.sqrt(m):
            if total>0:
                return "keep",letter,log
            return "flip",rescale(letter,-1),log
    return "retire",EMPTY,log

