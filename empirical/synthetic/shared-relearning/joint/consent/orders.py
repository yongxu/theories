"""PC3-R. Reuse the frozen learner, charges, replay semantics and packets."""
from dataclasses import replace
from pathlib import Path
import sys
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import trial
from trial import pc

SEEDS = range(1267301, 1267333)
PLANS = trial.SOLO + ("separate","both","reverse","noFirst","noLast","neither",
                      "providerFee","receiverFee")


def jobs(lib, seed):
    """One geometry. In addition to C and D, each side may do the A or B order."""
    p = trial.Panel(lib, seed, ())
    g = lib.generate_seed_geometry(seed)
    for j in (0, 1):
        for generation in (1, 2):
            original = p.blocks[j,generation,0]
            for owner in (0,1):
                v = (g.u2,g.u3)[owner]
                ds = tuple(tuple(lib.dot(g.c_star,y) + lib.dot(g.u1,x)*lib.dot(v,x)
                                 for x,y in zip(xs,ys,strict=True))
                           for xs,ys in zip(original.x_batches,original.y_task_true,strict=True))
                # 0: own new job, 1: take over partner's old job, 2: continue own old job.
                code = 2 if j == owner else 1
                p.blocks[j,generation,code] = SimpleNamespace(**dict(vars(original),d_star_batches=ds))
    return p


def reserve(p, j, epoch, code, prev):
    """A separate service charge, contracted before either of the two rebuilds."""
    if not prev.paid:
        return prev
    if prev.cash >= pc.CHECK:
        return replace(prev,cash=prev.cash - pc.CHECK)
    legs = p.record["legs"]
    legs.append(dict(t=30*epoch,side=j,change=code,request="reservation",cash=prev.cash,
                     fees=[],bills=[],births=[],steps=30*epoch,stop="reservation",
                     left=prev.cash,stock=26-13*(epoch-1),output=""))
    return trial.End(len(legs)-1,prev.cash,(),False)


def assignment(plan, holder):
    if plan in trial.SOLO:
        return plan, False, False, False
    reads = plan == "both" or (holder if plan == "reverse" else not holder)
    payer = plan == ("providerFee" if holder else "receiverFee")
    return ("joint" if reads else "copy", plan not in ("noFirst","neither"),
            plan not in ("noLast","neither"),payer)


def execute(p, first, owner, plan):
    # The four decisions (route, two access permissions, charge) precede
    # re-entry. Neither the learner nor the route selector is told the future.
    contract = [assignment(plan, j == owner) for j in (0,1)]

    def next_leg(prev, j, epoch, change):
        route, permit1, permit2, pays = contract[j]
        code = 2 if j == owner else change
        local = reserve(p,j,epoch,code,prev[j]) if pays else prev[j]
        peer = prev[1-j] if (permit1 if epoch == 1 else permit2) else None
        return p.leg(j,epoch,code,trial.order(route,j,epoch),local,peer)

    mid = [next_leg(first,j,1,0) for j in (0,1)]
    last = [[next_leg(mid,j,2,c).index for c in ((0,) if j == owner else (0,1))] for j in (0,1)]
    return {"second":[a.index for a in mid],"third":last}


def run(dest, seeds=SEEDS):
    lib = pc.archive(trial.ROOT)
    with dest.open("x",encoding="utf-8") as out:
        for seed in seeds:
            p = jobs(lib,seed)
            first = [p.leg(j,0,0,"copy") for j in (0,1)]
            p.record["first"] = [a.index for a in first]
            del p.record["arms"]
            p.record["orders"] = [
                {name:execute(p,first,owner,name) for name in PLANS} for owner in (0,1)]
            print(trial.encode(p.record),file=out,flush=True)
            print("finished",seed,flush=True)


if __name__ == "__main__":
    run(Path(sys.argv[1]))
