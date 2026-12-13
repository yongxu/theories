"""Canonical two-term program. Receivers do not need the writer or any training state."""
import json
import numpy as np

GRID = 2048
EMPTY = b"[1,[]]"


def encode(terms):
    def pack(v):
        if not np.isfinite(v).all():
            raise ValueError("non-finite factor")
        return np.rint(GRID*np.stack([v.real, v.imag], axis=-1)).clip(-32767,32767).astype(int).tolist()
    buf = json.dumps([1, [[pack(u), pack(v)] for u,v in terms]], separators=(",", ":")).encode()
    decode(buf)
    return buf


def decode(buf):
    if type(buf) is not bytes or len(buf) > 1600:
        raise ValueError("letter")
    raw = json.loads(buf.decode("ascii"))
    if type(raw) is not list or len(raw) != 2 or type(raw[0]) is not int or raw[0] != 1:
        raise ValueError("version")
    parts = raw[1]
    if type(parts) is not list or len(parts) > 2:
        raise ValueError("terms")
    def factor(v):
        if type(v) is not list or len(v) != 6:
            raise ValueError("dimension")
        for z in v:
            if type(z) is not list or len(z) != 2 or any(
                type(k) is not int or abs(k)>32767 for k in z
            ):
                raise ValueError("component")
        return np.array([complex(*z) for z in v])/GRID
    terms = []
    for pair in parts:
        if type(pair) is not list or len(pair) != 2:
            raise ValueError("pair")
        terms.append(tuple(factor(v) for v in pair))
    if json.dumps(raw, separators=(",",":")).encode() != buf:
        raise ValueError("noncanonical")
    return terms


def matrix(buf):
    return sum((np.outer(u,v) for u,v in decode(buf)), start=np.zeros((6,6), complex))


def run(buf,x,y):
    return sum(((x@u)*(y@v) for u,v in decode(buf)),start=np.zeros(len(x),complex))


def rescale(buf,c):
    return encode([(u*c, v) for u,v in decode(buf)])


def act(buf,x,y,directions):
    """The measurement directions are not known when the program is sent."""
    z = run(buf,x,y)
    return (directions.conj()*z[:,None]).real.argmax(axis=1)

