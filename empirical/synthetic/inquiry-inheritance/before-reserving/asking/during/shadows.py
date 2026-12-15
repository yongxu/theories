"""Audit the boundary of self_check against withheld receipts at H and I."""
import gzip
import hashlib
import json
from pathlib import Path

from audit_day import settings, require, np, MODES
from audit_return import ledgers, streams, ENDS
from audit_revision import fresh
from self_check import at_h, at_i, book, under, Missing, S
from listener import learn

HERE = Path(__file__).resolve().parent
H = (("try","normal"), ("quiet","try"), ("keep","try"))
C = (("probe","quiet"), ("token","probe"), ("quiet","token"))
D = (("reader","fit95"), ("reader","cheap"), ("probe","reader"))


def digest(tape):
    a = np.asarray([v[0] for v in tape],dtype="<i2")
    return hashlib.sha256(a.tobytes()).hexdigest()[:32]


def inspect(seed, pairs, programs, files, y, before, due, out, mail=None):
    def settled(i, a):
        return a*(2048*int(y[i])-a)
    # Only the environment creates a fully observed path. The second
    # interpreter below is never given 'settled', the project or the seed.
    actual = {}
    for name,program in programs.items():
        tape, net, offer = book(program, settled)
        entry = files[name]
        require(digest(tape)==entry["trace"],"sequence",seed,name)
        if mail:
            require(entry["end"]==[x+net for x in before] and
                    (entry["posted"] is not None)==(min(before)+net>=mail) and
                    (entry["I"] is not None)==(min(before)+net>=due),"closing",seed,name)
        else:
            require(entry["earned"]==net and entry["room"]==min(before),"earned",seed,name)
        actual[name] = (tape,net,offer)

    for source,target in [*pairs,*[(b,a) for a,b in pairs]]:
        tag = source+"_"+target
        counts = out.setdefault(tag,dict(total=0,able=0,gap=0,better=0,worse=0,
            opens=0,closes=0,sameOffer=0,mailGains=0,mailLosses=0,example={},gaps=[]))
        counts["total"] += 1
        own, gain, first = actual[source]
        expected = actual[target]
        missing = next((j for j,(u,v) in enumerate(zip(own,expected[0],strict=True),1)
                        if not u[0] and v[0]),None)
        try:
            other = book(programs[target],under(own))
        except Missing as e:
            require(e.row==missing and expected[0][missing-1][0]==e.amount,"wrong witness")
            counts["gap"] += 1
            counts["gaps"].append([seed,e.row,e.amount])
            continue
        require(missing is None and other==expected, "reconstruction")
        counts["able"] += 1
        current, alternate = min(before)+gain, min(before)+other[1]
        counts["sameOffer"] += int(first==other[2])
        counts["better"] += int(current<alternate)
        counts["worse"] += int(current>alternate)
        if mail:
            counts["mailGains"] += int(current<mail<=alternate)
            counts["mailLosses"] += int(alternate<mail<=current)
        for name,test in (("opens",current<due<=alternate),("closes",alternate<due<=current)):
            if test:
                counts[name] += 1
                counts["example"].setdefault(name,[seed,current,alternate])
        if seed in (1307565,1315366,1311781,1311299):
            counts["example"][str(seed)] = [current,alternate,missing]


def at_work():
    report = {mode:{} for mode in MODES}
    with gzip.open(HERE/"day.jsonl.gz","rt") as f:
        for seed,z in zip(range(1307001,1308537),f,strict=True):
            r = json.loads(z)
            require(r["seed"]==seed,"order")
            if "local" not in r:
                continue
            letter = r["word"].encode("ascii")
            for mode,data in settings(r):
                x,y,_,_ = data[0]
                raw = learn.reader(x)(learn.unpack(letter)[-1])
                public = list(zip(x,raw.tolist(),strict=True))
                programs = {k:at_h(letter,r["start"],public,k) for k in ("try","normal","quiet","keep")}
                inspect(seed,H,programs,r[mode]["arms"],y,r["start"],64*S,report[mode],16*S)
    return report


def at_hand():
    report = {mode:{} for mode in ENDS}
    for r in ledgers():
        if "stay" not in r.get("local",{}):
            continue
        f,g,pairs = streams(r,dict(settings(r)))
        public = list(zip(f,g,strict=True))
        for mode,(y,_) in zip(ENDS,pairs,strict=True):
            entries = r["local"][mode]
            room = entries["probe"]["room"]
            programs = {k:at_i(room,public,k) for k in ("probe","quiet","token")}
            inspect(r["seed"],C,programs,entries,y,[room],81*512,report[mode])
    return report


def at_handoff():
    report = {}
    with gzip.open(HERE/"revision.jsonl.gz","rt") as a,gzip.open(HERE/"repaired.jsonl.gz","rt") as b:
        for seed,r0,r1 in zip(range(1315001,1319097),a,b,strict=True):
            r,z = json.loads(r0),json.loads(r1)
            require(r["seed"]==z["seed"]==seed,"order")
            if "AA" not in r:
                continue
            room = min(r["cash"])-81*512
            for site,f,g,y,_ in fresh(r):
                public = list(zip(f,g,strict=True))
                programs = {k:at_i(room,public,k) for k in ("reader","fit95","cheap","probe")}
                entries = {k:z[site]["resume/"+k] for k in programs}
                inspect(seed,D,programs,entries,y,[room],81*512,report.setdefault(site,{}))
    return report


if __name__=="__main__":
    print(json.dumps(dict(H=at_work(),C=at_hand(),D=at_handoff()),separators=(",",":")))
