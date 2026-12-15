"""New starts for a repeat of R1. Only one paid reply ever reaches the sender."""
import gzip
import json
from pathlib import Path
import sys

from study import Project, Notebook, np, MODES, OPTIONS, group, reply
import score

HERE = Path(__file__).resolve().parent
TRAIN = range(1281001, 1285097)
TEST = range(1287001, 1288025)


def compact(path):
    g = path["tails"]
    return dict(q=score.first.q(g, 0), passed=score.gpass(path),
                earned=dict(g[0]["bills"])["income"] if g else None,
                received=reply(path), end=path["return"] and path["return"]["end"])


def signed(path, check):
    return dict(compact(path), copy=compact(path["copy"])) if check else compact(path)


class SameTransfer(Project):
    def row(self, assignment, locked=None):
        seed = self.world.seed
        r = dict(seed=seed, assigned=assignment, paths={})
        parents, words = zip(*(self.parent(i) for i in (0, 1)), strict=True)
        if None in words:
            return r
        # The learned assembly ignores the foreign argument.
        c, cw = self.assemble([p["end"][0] for p in parents], words, None, "learn")
        if cw is None or 2*min(c["end"]) < 304*1024:
            return r
        extra = 96 if 2*min(c["end"]) >= 400*1024 else 0
        d, dw = self.advance(c["end"], cw, "D", "split", cw, "extra", 1, extra)
        kind = group(d["action"])
        offered = dict(C=cw, D=dw)
        r.update(group=kind, same=cw == dw, extra=extra)
        check = assignment is not None and kind == "new"
        if assignment is None:
            r["choice"] = [locked[f"{site}/{kind}"] for site in range(2)]
            sites, options = range(2), OPTIONS
        else:
            sites = [assignment[0]]
            options = OPTIONS if check else [assignment[1]]
        for i in sites:
            r["paths"][str(i)] = {
                a: signed(self.onward(d, offered[a], MODES[i], cw, extra, check), check)
                for a in options}
        return r


def generate(seed, assignment, locked=None):
    t = SameTransfer(seed)
    try:
        return t.row(assignment, locked)
    finally:
        t.world.deck.cache_clear()
        t.field.deck.cache_clear()


def compare(row):
    """Every retained original cell, even when two letters are identical."""
    actual = row.get("assigned")
    result = generate(row["seed"], actual, Notebook().policy())
    need = score.need
    need(("B" in row) == bool(result["paths"]), "different entry")
    if "B" not in row:
        return result
    b = row["B"]
    need(result["extra"] == b["reserve"] and result["group"] == score.group(row)
         and result["same"] == (b["D"]["letter"] == b["D"]["received"]), "D mismatch")
    if actual:
        i, a = actual
        need(result["paths"][str(i)][a] == signed(b["actual"], result["group"] == "new"),
             "training continuation mismatch")
    else:
        for i, name in enumerate(MODES):
            for a in OPTIONS:
                need(result["paths"][str(i)][a] == compact(b[name][a]), "test mismatch")
    return result


def histories():
    rng = np.random.default_rng([20261215, 73])
    learner = Notebook()
    for seed in TRAIN:
        site, letter = int(rng.integers(2)), OPTIONS[int(rng.integers(2))]
        row = generate(seed, (site, letter))
        if row["paths"]:
            receipt = row["paths"][str(site)][letter]["received"]
            learner.record(site, row["group"], letter, receipt)
        yield row
    locked = learner.policy()
    for seed in TEST:
        yield generate(seed, None, locked)


def main(dest, original):
    rows = (map(compare, score.load(HERE/"ledger.jsonl.gz")) if original else histories())
    with dest.open("xb") as file, gzip.GzipFile(filename="", mode="wb", mtime=0,
                                               compresslevel=6, fileobj=file) as output:
        for i, row in enumerate(rows, 1):
            line = json.dumps(row, allow_nan=False, separators=(",", ":"))
            output.write((line+"\n").encode("ascii"))
            if i % 128 == 0:
                print(i, row["seed"], flush=True)


if __name__ == "__main__":
    main(Path(sys.argv[1]), sys.argv[2:] == ["--check-old"])
