"""Post hoc only. Replay the same two blocks in either order, with a fixed inherited letter."""
import json

from online import Later, ask, study, wire, np
from meeting import access, require

PAIR = (0,3)
INDEX = ask.PAIRS.index(PAIR)
EVENTS = [(200,0,"mix"),(300,2,"mixflip")]


def diagnostic(events, balance, toll=0):
    t,_,_,_ = ask.context(48,0)
    key = t["initial"][INDEX]["key"]
    letter = t["continued"][INDEX]["E"]["report"].encode()
    f = (2,3,1,0)
    steps = []
    for shift,lost,world in events:
        device = Later(key,shift)
        hops = access(f)[lost][INDEX]
        require(hops > 0 and toll >= 0, "invalid route")
        if balance < 320+toll*hops:
            break
        balance -= toll*hops
        check = study.live(device,False,"three","E",world,balance,letter)
        x,y,dirs,_,_ = device.unseen(world,False)
        z = wire.run(letter,x,y)
        spread = np.ptp((dirs.conj()*z[:,None]).real,axis=1)
        before = study.assess(device,world,False,letter)
        balance = check["end"]
        letter = check["report"].encode()
        steps.append(dict(world=world, hops=hops, used=check["n"], action=check["action"],
                          previous=before, after=check["Q"], nonconstant=int((spread>0).sum()),
                          balance=balance))
    return steps


def run():
    result = {}
    for name,order,minimum in (("forward",EVENTS,352),("reverse",EVENTS[::-1],384)):
        complete = diagnostic(order,minimum)
        require(len(complete)==2 and len(diagnostic(order,minimum-1))==1, "threshold",name)
        require(all(r["after"]>.2025 and r["nonconstant"]==2048 for r in complete), name)
        require(complete[0]["used"]+320==minimum and complete[-1]["previous"]<0, name)
        result[name] = dict(minimum=minimum, atMinimum=complete, atOriginal=diagnostic(order,352))
    result["payOnePerHop"] = diagnostic(EVENTS,352,1)
    require(len(result["payOnePerHop"])==1 and result["payOnePerHop"][0]["balance"]==317,
            "toll")
    return result


if __name__ == "__main__":
    print(json.dumps(run(),indent=2))
