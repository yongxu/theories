"""Reconstruct H without importing any participant, simulator, or risk search."""
from collections import Counter
from fractions import Fraction
import json
import math
from pathlib import Path

import after_score
from score import load, book, need, SITES, group, S, gpass
from verify_room import Replay, close, source, action, heir, np
from trace import scales, loss

HERE = Path(__file__).resolve().parent
POST = 16*S


class Reader(Replay):
    def deck(self, stage, part, twice=False):
        k = (stage, part)
        if k not in self.decks:
            i = int(stage == "H-")
            j = int(part == "act")
            rng = np.random.default_rng([self.world.seed, 20261215, 85, i, j])
            if j:
                raw = source.settings(rng, 128, True)
                other = raw.copy()
                other[:, 32:] = -other[:, 32:]
                x = np.stack([raw, other], axis=1).reshape(256, 1, 40)
            else:
                x = source.settings(rng, 16, False)[:, None]
            self.decks[k] = x, rng.random((len(x), 1, 2))
        return self.decks[k]

    def inspect(self, mode, flip, h):
        stage = "H-" if flip else "H+"
        i = h["received"]
        _, labels, _ = self.readings(stage, "select", mode, flip)
        need(labels.tolist() == h["signs"], "wrong H signs")
        pred = self.predictions(stage, "select", i)[:, 0]
        opts = {"keep": math.fsum((labels-pred)**2), "retire": len(labels)}
        if len(heir._reverse(heir._decode(self.words[i]))) <= 2048:
            opts["reverse"] = math.fsum((labels+pred)**2)
        chosen = min(opts, key=opts.get)
        need(h["action"] == chosen, "wrong H action")
        raw = self.predictions(stage, "act", i)[:, 0]*dict(keep=1, reverse=-1, retire=0)[chosen]
        _, y, m = self.readings(stage, "act", mode, flip)
        u = h["use"]
        p = action(raw, u, min(h["start"])-48*S, False)
        need(math.fsum(1-(y-p)**2)*S**2 == u["numerator"], "wrong H outcome")
        close(math.fsum(m**2-(m-p)**2)/256, u["quality"], "wrong H quality")
        close(math.fsum(((m[::2]+m[1::2])/2)**2)/128, u["ceiling"], "wrong H ceiling")
        root = self.row["assembly"]["learn"]["letter"]
        base = self.predictions(stage, "act", root)[:, 0]
        need(not u["oldSplit"] and (base[::2] == base[1::2]).all() and
             np.count_nonzero(p[::2] != p[1::2]) == u["newSplit"], "wrong H separation")
        self.counts["verified"] += 1
        return raw, m

    def limits(self, path):
        record = {}
        for i, h in enumerate(path["read"]["tails"]):
            raw, m = self.inspect("split", bool(i), h)
            u = h["use"]
            left = u["r"]-POST
            candidates = scales(raw)
            can = loss(candidates) <= left
            alternative = int(np.count_nonzero(can))-1
            if left >= 0:
                need(path["post"]["tails"][i]["use"]["c"] == alternative, "different safe set")
            c = candidates/S
            margin = np.mean(2*c*m-c*c, axis=1)-u["ceiling"]
            need(np.min(np.abs(margin-.05)) > 1e-10, "ambiguous threshold")
            altered = np.any(candidates[:, ::2] != candidates[:, 1::2], axis=1)
            works = (margin > .05) & altered
            bound = 2*S*left+S-left % 2
            record[str(i)] = dict(decision=h["action"], current=u["c"], maxProtected=alternative,
                                  available=u["r"], minimum=int(np.argmax(works)) if works.any() else None,
                                  deficit=POST+round(Fraction(u["loss"], 2*S))-u["r"],
                                  worksProtected=int(np.count_nonzero(can & works)),
                                  anyActionExcluded=bool(20*bound <= 256*S*S),
                                  anyActionExcludedWithoutMail=bool(20*(2*S*u["r"]+S-u["r"]%2)
                                                                   <= 256*S*S),
                                  margin=float(margin[u["c"]]),
                                  protectedMargin=float(margin[alternative]) if alternative >= 0 else None)
        return record


def run():
    rows, data = [load(HERE/i) for i in ("ledger.jsonl.gz", "after.jsonl.gz")]
    z = after_score.summarize(rows, data)
    need(json.dumps(z, indent=2, allow_nan=False)+"\n" == (HERE/"after.json").read_text(),
         "wrong H summary")
    given = book(rows[:256], "cash")[0]
    counts = Counter()
    out = dict(gained={}, newlyOpened={})
    for row, record in zip(rows, data, strict=True):
        if "B" not in row:
            continue
        rep = Reader(row, counts)
        if "assigned" in row:
            paths = [(SITES[row["assigned"][0]], record["actual"])]
        else:
            paths = [(mode, record[mode][a]) for mode in SITES for a in "DC"]
            target = record["split"][given["0/"+group(row)]]
            before, after = target["post"], target["read"]
            if gpass(after) and not gpass(before):
                out["gained"][row["seed"]] = rep.limits(target)
            if after["tails"] and not before["tails"]:
                out["newlyOpened"][row["seed"]] = rep.limits(target)
        for mode, path in paths:
            for order in ("post", "read"):
                for flip, h in enumerate(path[order]["tails"]):
                    rep.inspect(mode, bool(flip), h)
                    counts["uses"] += 1
        rep.world.deck.cache_clear()
    return dict(counts=counts, **out)


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, allow_nan=False))
