"""The two contributors may protect a paid challenge before accepting another job."""
import gzip
import json
from pathlib import Path
import sys

from original import require, using_original

S = 1024
DUE = 48*S
TEST = 16*S
FEE = 49*S//2
MODES = ("ignore", "veto", "reopen", "noise")


def deposits(before):
    if min(before) < DUE:
        return [0, 0]
    return [TEST if x >= DUE+TEST else 0 for x in before]


def terms(cash, held):
    free = [x-h for x, h in zip(cash, held, strict=True)]
    return free, [v >= DUE+FEE for v in free]


def restore(end, start):
    return all(x >= d for x, d in zip(end, start, strict=True))


def work_until_stop(lives, p, held):
    cash = p.before[:]
    root = lives.learn.unpack(p.fw)[-1]
    jobs = []
    while True:
        reason = lives.work.stop("live", cash, min(p.origin)+DUE, p.fw == lives.ZERO,
                                 p.last, jobs)
        if reason:
            break
        free, votes = terms(cash, held)
        if not all(votes):
            reason = "refusal"
            break
        # The original live policy operates on disposable funds only.
        free, bill = lives.job("live", free, root, lambda: p.field.work(len(jobs)))
        cash = [x+h for x, h in zip(free, held, strict=True)]
        jobs.append(bill)
    return dict(end=cash, work=jobs, stop=reason)


def new_sample(lives, world, rep, phase, who):
    rng = lives.np.random.default_rng([world.base.seed, 20261213, 804, rep, phase, who])
    x = lives.source.settings(rng, 16, False)
    y, _ = world.reveal(x, rng.random((16, 2)), "twice")
    noise = lives.np.where(rng.random(16) < .5, 1, -1)
    return x.tolist(), y.tolist(), noise.tolist()


def respond(review, zero, wire, first, second, rule):
    """No worlds or balances here. Both readers start with the same F letter."""
    chosen, proposal = review(wire, *first)
    _, opinion = review(wire, *second)
    if rule == "ignore" or opinion == proposal:
        return chosen, proposal, opinion
    if rule == "veto":
        return zero, "retire", opinion
    if rule not in ("reopen", "noise"):
        raise ValueError("unregistered response")
    x, y = first
    more, labels = second
    final, action = review(wire, x+more, y+labels)
    return final, action, opinion


def decide_g(lives, p, rep, phase, cash, who=None, rule=None):
    p.field.switch(("same", "flip")[phase])
    p.calculated.clear()
    bank = lives.old.Purse(cash, "G")
    bank.log["received"] = p.refer(p.fw)
    bank.charge("transmit", 32)
    bank.charge("select", 16)
    first = p.field.read("G", "twice")
    review = lives.old.heir.review
    wire, action = review(p.fw, *first)
    if who is not None:
        # A private invoice in addition to the four shared G entries.
        cash_now = list(bank.cash)
        require(cash_now[who] >= 24*S+TEST, "unable to pay for dissent and use")
        cash_now[who] -= TEST
        bank.cash = tuple(cash_now)
        x, y, noise = new_sample(lives, p.field, rep, phase, who)
        signs = noise if rule == "noise" else y
        bank.log["personal"] = dict(payer=who, amount=TEST, proposal=action, signs=signs)
        wire, action, opinion = respond(review, lives.ZERO, p.fw, first, (x, signs), rule)
        bank.log["personal"]["opinion"] = opinion
    bank.log["action"] = action
    p.act(bank, wire, "twice", p.dw, 0, "cover")
    return bank.close(), wire


def handoff(lives, p, rep, cash, who=None, rule=None):
    out = dict(tails=[], later=[], still=[])
    if min(cash) < DUE:
        return out
    for phase in (0, 1):
        g, wire = decide_g(lives, p, rep, phase, cash, who, rule)
        out["tails"].append(g)
        if phase == 0 and restore(g["end"], p.origin):
            entry = [x-16*S for x in g["end"]]
            for k, name in (("later", "third"), ("still", "still")):
                p.field.switch(name)
                p.calculated.clear()
                h, hw = p.advance(entry, wire, "E", "twice", wire, "test", 1, 0)
                i, _ = p.advance(h["end"], hw, "F", "twice", wire, "test", 1, 0)
                out[k] = [h, i]
    return out


def observation(lives, src, rep):
    p = lives.Extension(src, rep)
    held = deposits(p.before)
    info = work_until_stop(lives, p, held)
    free = handoff(lives, p, rep, info["end"])
    parties = [{rule: handoff(lives, p, rep, info["end"], who, rule) for rule in MODES}
               if h else {} for who, h in enumerate(held)]
    return dict(seed=src["seed"], rep=rep, held=held, **info, unspent=free,
                parties=parties, lexicon=[json.loads(k) for k in p.words])


def write(lives, cases):
    target = Path(sys.argv[1])
    require(sys.version_info[:2] == (3, 14), "use Python 3.14")
    with target.open("xb") as raw, gzip.GzipFile(filename="", fileobj=raw, mode="wb", mtime=0) as f:
        for src, archived in cases:
            # Only the repeat number crosses from the feedback ledger into generation.
            row = observation(lives, src, archived["rep"])
            f.write((json.dumps(row, separators=(",", ":"), allow_nan=False)+"\n").encode())
            if row["rep"] == 0 and row["seed"] % 10 == 0:
                print("through", row["seed"], flush=True)


if __name__ == "__main__":
    using_original(write)
