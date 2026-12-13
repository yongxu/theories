"""Independent replay of authorizations, charges, treatments and PC3-R endpoints."""
import hashlib
import itertools
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from audit import BOTH, SOLO, check_book, read, require

SEEDS = range(1267301,1267333)
OPTIONS = SOLO + ("separate","both","reverse","noFirst","noLast","neither",
                  "providerFee","receiverFee")


def trace(p, h, mode, j, c):
    rule = p["orders"][h][mode]
    return (p["first"][j],rule["second"][j],rule["third"][j][0 if j == h else c])


def won(p,h,mode,j,c):
    if mode == "best":
        return any(won(p,h,k,j,c) for k in SOLO)
    return p["legs"][trace(p,h,mode,j,c)[-1]]["steps"] == 90


def pair(p,h,mode,c):
    return all(won(p,h,mode,j,c) for j in BOTH)


def robust(p,h,mode):
    return all(pair(p,h,mode,c) for c in BOTH)


def verify(p):
    legs = p["legs"]
    for token, packet in p["packets"].items():
        raw = json.dumps([packet],separators=(",",":"),allow_nan=False)
        require(hashlib.sha256(raw.encode()).hexdigest() == token, "packet identity")
    for row in legs:
        if row["stop"] != "reservation":
            check_book(row, p["packets"])
    used = set()
    for j,idx in enumerate(p["first"]):
        r = legs[idx]
        require((r["cash"],r["side"],r["t"],r["request"]) == (3200000,j,0,"copy"), "start")
    require(len(p["orders"]) == len(p["first"]) == 2, "missing orientation")
    for h,modes in enumerate(p["orders"]):
        require(set(modes)==set(OPTIONS), "missing treatment")
        for mode,group in modes.items():
            require(len(group["third"][h]) == 1 and len(group["third"][1-h]) == 2,
                    "future entered the past")
            for j,c in itertools.product(BOTH,repeat=2):
                path = trace(p,h,mode,j,c)
                used.update(path)
                peer = trace(p,h,mode,1-j,c)
                paying = mode == ("providerFee" if j == h else "receiverFee")
                shared = (mode == "both" or (mode == "reverse" and j == h)
                          or (mode not in SOLO + ("reverse",) and j != h))
                if not shared and mode not in SOLO and not paying:
                    require(path == trace(p,h,"copy",j,c), "disclosing changed own history")
                for k in (1,2):
                    prev, r = legs[path[k-1]], legs[path[k]]
                    if prev["stop"] != "paid":
                        require(path[k-1] == path[k], "post-failure activity")
                        continue
                    code = 2 if j == h else (0 if k == 1 else c)
                    require((r["t"],r["change"],r["side"]) == (k*30,code,j), "task")
                    cash = prev["left"] - 36000*paying
                    if cash < 0:
                        require(r == dict(t=30*k,side=j,change=code,request="reservation",
                                          cash=prev["left"],fees=[],bills=[],births=[],steps=k*30,
                                          stop="reservation",left=prev["left"],stock=26-13*(k-1),
                                          output=""), "unpaid option")
                        continue
                    op = mode if mode in SOLO else "copy"
                    if op == "probe" and k == 2:
                        op = "local"
                    if shared:
                        op = ("combine","choose")[k-1]
                    require((r["cash"],r["request"]) == (cash,op), "route or fee")
                    if not r["bills"]:
                        continue
                    source = legs[peer[k-1]]
                    allowed = shared and mode not in ("neither", ("noFirst","noLast")[k-1])
                    other = source["output"] if allowed else ""
                    own = "" if op in ("reset","probe") else prev["output"]
                    require((r["own"],r["offer"]) == (own,other), "unauthorized access")
                    if op in ("review","copy","reset"):
                        require(r["start"] == own, "copy changed")
    require(used == set(range(len(legs))), "unused account")


def receipts(p,h):
    """Continuation of the actual old order. The fee does not enter learning."""
    if not won(p,h,"copy",h,0):
        return None
    ids = trace(p,h,"copy",h,0)
    return [b for k in ids for b in p["legs"][k]["bills"]]


def affordable(rows, amount):
    need = 0
    for t in reversed(range(90)):
        floor,flow,_ = rows[t]
        if need > 3300000:
            return False
        need = max(floor,need-flow if need>0 else 0) + (720000+amount if t in (30,60) else 0)
    return need <= 3200000


def ceiling(p,h):
    rows = receipts(p,h)
    if not rows:
        return None
    low, high = 0, 3300001
    while high-low > 1:
        price = (low+high)//2
        if affordable(rows,price):
            low = price
        else:
            high = price
    for k in (low, high):
        money, steps = 3200000, 0
        for t,(need,flow,_) in enumerate(rows):
            if t in (30,60):
                money -= 720000 + k
            if money < need:
                break
            steps += 1
            money = max(0,min(3300000,money+flow))
        require((steps==90) == (k==low), "boundary failed")
    require(won(p,h,"providerFee",h,0) == (low>=36000), "inconsistent price effect")
    return low


def new_work(p,h):
    return (won(p,h,"copy",h,0) and
            all(not won(p,h,"best",1-h,c) for c in BOTH) and
            robust(p,h,"separate") and not pair(p,h,"noFirst",0) and not pair(p,h,"noLast",1))


def forced(p):
    # In each column the left and right settings are locked, in that order.
    constant = (("copy","copy"),("both","both"),("separate","reverse"),("reverse","separate"))
    return (all(robust(p,h,"separate") for h in BOTH)
            and not any(all(robust(p,h,roles[h]) for h in BOTH) for roles in constant))


def individual(panels,h,c,mode):
    counts = {"holder":0,"other":0,"pairs":0,"lost":[],"gained":[]}
    for p in panels:
        counts["pairs"] += pair(p,h,mode,c)
        for j in BOTH:
            now = won(p,h,mode,j,c)
            counts["holder" if j == h else "other"] += now
            if now != won(p,h,"best",j,c):
                counts["gained" if now else "lost"].append(str(p["seed"])+"LR"[j])
    return counts


def score(panels):
    require([p["seed"] for p in panels] == list(SEEDS), "non-registered seeds")
    for p in panels:
        verify(p)
    groups = {"LR"[h]+str(c):{m:individual(panels,h,c,m) for m in OPTIONS+("best",)}
              for h,c in itertools.product(BOTH,repeat=2)}
    exposed = [[p["seed"] for p in panels if won(p,h,"best",h,0)] for h in BOTH]
    r1 = (sum(map(len,exposed)) >= 16 and min(map(len,exposed)) >= 4 and
          all(not g["separate"]["lost"] for g in groups.values()))
    r2 = [p["seed"] for p in panels if all(new_work(p,h) for h in BOTH)]
    orders = [p["seed"] for p in panels if forced(p)]
    cap, harmed, fee = {}, [], {"providerFee":[],"receiverFee":[]}
    once, fee_losses = [], []
    for p,h in itertools.product(panels,BOTH):
        key = str(p["seed"])+"LR"[h]
        cap[key] = ceiling(p,h)
        for who in ("providerFee","receiverFee"):
            for j in BOTH:
                hits = [c for c in BOTH if won(p,h,"separate",j,c) and not won(p,h,who,j,c)]
                if hits:
                    fee_losses.append([key,who,"LR"[j],hits])
        if not robust(p,h,"separate"):
            continue
        if won(p,h,"copy",h,0) and all(not won(p,h,"both",h,c) for c in BOTH):
            harmed.append(key)
        for pay,alt,j in (("providerFee","receiverFee",h),("receiverFee","providerFee",1-h)):
            if robust(p,h,alt):
                lost = [c for c in BOTH if not won(p,h,pay,j,c)]
                if len(lost) == 2:
                    fee[pay].append(key)
                elif lost:
                    once.append([key,pay,lost[0]])
    return dict(verdict=dict(R1=r1,R2=len(r2)>=4,R3=bool(orders and harmed),R4=bool(fee["providerFee"])),
                exposed=exposed, R2=r2, role_needed=orders, bundled_loss=harmed,
                reservation_loss=fee, one_future=once, lost_vs_separate=fee_losses,
                ceilings=cap, groups=groups)


if __name__ == "__main__":
    print(json.dumps(score(read(sys.argv[1])),indent=2))
