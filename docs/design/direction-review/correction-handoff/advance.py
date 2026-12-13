"""Allow a temporary shift in who pays an otherwise unaffordable 49-unit bill."""
import gzip
import json
from pathlib import Path
import sys

from conduct import DUE, FEE, MODES, handoff
from original import require, rows, using_original

HERE = Path(__file__).resolve().parent


def offer(free, half=FEE):
    """Either refuse, pay equally, or shift the smallest amount attaining maximal slack."""
    if min(free) < 0 or sum(free) < 2*half:
        return None
    if min(free) >= half:
        return [0, 0]
    amount = min(half, abs(free[1]-free[0])//2)
    return [amount, -amount] if free[0] < half else [-amount, amount]


def settle(after, shift):
    """Balances here exclude both the shared commitment and private options."""
    if not any(shift):
        return after, 0
    debtor = int(shift[1] > 0)
    returned = min(after[debtor], shift[debtor])
    paid = after[:]
    paid[debtor] -= returned
    paid[1-debtor] += returned
    return paid, shift[debtor]-returned


def funded(lives, p, held):
    free = [v-DUE-h for v, h in zip(p.before, held, strict=True)]
    root = lives.learn.unpack(p.fw)[-1]
    jobs, advances = [], []
    while True:
        cash = [v+DUE+h for v, h in zip(free, held, strict=True)]
        if p.fw == lives.ZERO or min(cash) >= min(p.origin)+DUE or len(jobs) >= 128:
            break
        if (sum(t["income"] for t in jobs[-4:]) if jobs else p.last) <= 0:
            break
        shift = offer(free)
        if shift is None:
            break
        # The equal debit in job is net of the two offsets, which sum to zero.
        wallets = [x+v+DUE for x, v in zip(free, shift, strict=True)]
        paid, bill = lives.job("live", wallets, root, lambda: p.field.work(len(jobs)))
        free, owed = settle([x-DUE for x in paid], shift)
        require(min(free) >= 0, "lost a promised right")
        if any(shift):
            advances.append(dict(index=len(jobs), offset=shift[0], owed=owed))
        jobs.append(bill)
        if owed:
            break
    return dict(work=jobs, advances=advances, end=[v+DUE+h for v, h in zip(free, held, strict=True)])


def run(lives, src, row):
    seed, rep = row["seed"], row["rep"]
    p = lives.Extension(src, rep)
    info = funded(lives, p, row["held"])
    if not info["advances"]:
        require(info["work"] == row["work"] and info["end"] == row["end"], "spurious difference")
        return dict(seed=seed, rep=rep, unchanged=True)
    first = info["advances"][0]["index"]
    require(first == len(row["work"]) and row["work"] == info["work"][:first], "unmatched prefix")
    direct = handoff(lives, p, rep, info["end"])
    parties = [{rule: handoff(lives, p, rep, info["end"], who, rule) for rule in MODES}
               if amount else {} for who, amount in enumerate(row["held"])]
    return dict(seed=seed, rep=rep, held=row["held"], **info, unspent=direct, parties=parties,
                lexicon=[json.loads(k) for k in p.words])


def write(lives, cases):
    with Path(sys.argv[1]).open("xb") as out, gzip.GzipFile(filename="", fileobj=out,
                                                           mode="wb", mtime=0) as stream:
        for (src, old), row in zip(cases, rows(HERE/"ledger.jsonl.gz"), strict=True):
            require((row["seed"], row["rep"]) == (old["seed"], old["rep"]), "shifted starts")
            alt = run(lives, src, row)
            stream.write((json.dumps(alt, separators=(",", ":"), allow_nan=False)+"\n").encode())


if __name__ == "__main__":
    using_original(write)
