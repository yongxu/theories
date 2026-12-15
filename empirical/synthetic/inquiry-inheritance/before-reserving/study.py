"""Generate the frozen synthetic records, without changing room's source."""
from fractions import Fraction
import gzip
import json
from pathlib import Path
import sys

from sender import Notebook, OPTIONS, group, cell

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "room"), str(ROOT / "feedback")]
import run as old
from run import S, np, learn, lab, Purse
import work

TRAIN = range(1275101, 1275357)
TEST = range(1276101, 1276229)
MODES = ("split", "hold")
DUE = 48*S
KEY = (20261215, 71)


def draws():
    rng = np.random.default_rng(KEY)
    return [(int(rng.integers(2)), OPTIONS[int(rng.integers(2))]) for _ in TRAIN]


def return_bill(tails):
    if not tails:
        return None
    g = tails[0]
    mail = Purse(g["end"], "return")
    sent = None
    if mail.can(32):
        mail.charge("postage", 32)
        sent = dict(g["bills"])["income"]
    return dict(mail.close(), receipt=sent)


def reply(branch):
    invoice = branch["return"]
    return invoice["receipt"] if invoice else None


class Project(old.Project):
    def __init__(self, seed, assignment=None, policies=None):
        super().__init__(seed)
        self.assignment = assignment
        self.policies = policies

    def act(self, bank, wire, mode, base, reserve, style, flip=False):
        if style not in ("fixed", "live", "late"):
            return super().act(bank, wire, mode, base, reserve, style, flip)
        if bank.log["stage"] != "F" or mode != "split" or reserve or flip:
            raise ValueError("misplaced feedback")
        if not bank.can(48 + 96):
            bank.log["timing"] = "cover"
            return super().act(bank, wire, mode, base, 0, "cover")
        if style == "fixed" or not bank.can(48 + 96 + 1):
            bank.log["timing"] = "fixed"
            return super().act(bank, wire, mode, base, 96, "cover")

        bank.log.update(timing=style, letter=self.refer(wire))
        bank.charge("work", 48)
        bank.charge("feedback", 1)
        room = min(bank.cash)-DUE
        x = self.field.inputs("F", "act", mode)[:, 0]
        raw, gap = self.predict("F", mode, wire, x)
        ticks = np.rint(raw*S).astype(np.int64)
        # Sealed batch. Only the posted row's realized numerator can leave here.
        y, m = self.field.reveal(x, self.field.deck("F", "act")[1][:, 0], mode)
        posted = []

        def settle(i, a):
            if i != len(posted):
                raise ValueError("nonconsecutive payment")
            change = 2*S*a*int(y[i])-a*a
            posted.append(change)
            return change

        actions = work.actions(ticks, 2*S*room + S - room % 2, settle if style == "live" else None)
        num = sum(2*S*h*int(v)-h*h for h, v in zip(actions, y, strict=True))
        if posted and (len(posted) != len(y) or num != sum(posted)):
            raise ValueError("wrong posting")
        p = np.asarray(actions)/S
        bank.log["use"] = dict(quality=old.quality(p, m), raw=old.quality(raw, m),
                               numerator=num, replay=gap, actions=actions, rows=len(y))
        bank.change("income", round(Fraction(num, 2*S)))
        if min(bank.cash) < DUE:
            raise ValueError("G reserve spent")

    def finish(self, prior, incoming, mode, cw, extra, style="cover"):
        f, fw = self.advance(prior, incoming, "F", mode, cw, style, 1, extra)
        tails = []
        if min(f["end"]) >= DUE:
            for flip in (False, True):
                g, _ = self.advance(f["end"], fw, "G", mode, cw, "cover", 1, 0, flip)
                tails.append(g)
        return {"F": f, "tails": tails, "return": return_bill(tails)}

    def onward(self, d, word, mode, cw, extra, hold_out=False):
        e, ew = self.advance(d["end"], word, "E", mode, cw, "cover", 1, extra)
        path = dict(E=e, **self.finish(e["end"], ew, mode, cw, extra))
        if hold_out:
            # Same E, same fees. Only the already paid letter changes.
            path["copy"] = self.finish(e["end"], word, mode, cw, extra)
        return path

    def branches(self, row, cw):
        cash = row["assembly"]["learn"]["end"]
        if 2*min(cash) < 304*S:
            return
        if self.assignment is None:
            da, wa = self.advance(cash, cw, "D", "split", cw, "cover", 1, 0)
            ea, ua = self.advance(da["end"], wa, "E", "split", cw, "cover", 1, 0)
            row["A"] = dict(D=da, E=ea)
            for style in ("cover", "fixed", "late", "live"):
                row["A"][style] = self.finish(ea["end"], ua, "split", cw, 0, style)
        extra = 96 if 2*min(cash) >= 400*S else 0
        d, dw = self.advance(cash, cw, "D", "split", cw, "extra", 1, extra)
        row["B"] = dict(D=d, reserve=extra)
        offered = dict(C=cw, D=dw)
        if self.assignment is not None:
            site, chosen = self.assignment
            row["B"]["actual"] = self.onward(d, offered[chosen], MODES[site], cw, extra, True)
            return

        # Lock all choices before either downstream arm runs.
        kind = group(d["action"])
        row["choice"] = {name: [rule[cell(site, kind)] for site in range(2)]
                         for name, rule in self.policies.items()}
        for mode in MODES:
            row["B"][mode] = {k: self.onward(d, offered[k], mode, cw, extra,
                                              hold_out=(mode == "split" and k == "C"))
                               for k in OPTIONS}
        # Substitute an unrelated pair, matching the old dormant comparison.
        words = [learn.unpack(lab.signal(self.elsewhere, side))[-1] for side in (0, 1)]
        wrong = learn.pack((4, 0, ((2, *words), S)))
        row["B"]["wrong"] = self.onward(d, wrong, "split", cw, extra)


def booklets():
    return {k: Notebook("cash" if k == "copy" else k)
            for k in ("cash", "copy", "arrived", "ignoreSite", "ignoreAction")}


def update(books, r):
    if "B" not in r:
        return
    site, option = r["assigned"]
    kind = group(r["B"]["D"]["action"])
    actual = r["B"]["actual"]
    for name, book in books.items():
        path = actual["copy"] if name == "copy" else actual
        book.record(site, kind, option, reply(path))


def histories():
    books = booklets()
    for seed, assignment in zip(TRAIN, draws(), strict=True):
        row = Project(seed, assignment=assignment).panel()
        row.update(part="train", assigned=assignment)
        update(books, row)
        yield row
    policies = {name: book.policy() for name, book in books.items()}
    for seed in TEST:
        row = Project(seed, policies=policies).panel()
        row["part"] = "test"
        yield row


def main(dest):
    with dest.open("xb") as raw, gzip.GzipFile(filename="", mode="wb", mtime=0,
                                              compresslevel=6, fileobj=raw) as output:
        for i, row in enumerate(histories(), 1):
            line = json.dumps(row, separators=(",", ":"), allow_nan=False)
            output.write((line+"\n").encode("ascii"))
            if i % 32 == 0:
                print(i, row["seed"], flush=True)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
