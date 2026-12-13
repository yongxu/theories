"""PC3 with a stopping rule inside the original eight paid base predictions."""
from __future__ import annotations

import inspect
import json
import math
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[4]
SOURCE = "dd71186e702a27424bb511367c4f9849499e5ae2"
JOINT = Path("empirical/synthetic/shared-relearning/joint")
LIMIT = 2 * (2 * 0.25) ** 2 * math.log(20)


def stop(prefix):
    """Sees only noisy base residual and two predictions, one paid row at a time."""
    if len(prefix) == 8:
        return True
    if prefix[-1][1] is None or prefix[-1][2] is None:
        return False
    a = sum((y-u)**2 for y, u, _ in prefix)
    b = sum((y-v)**2 for y, _, v in prefix)
    return abs(a-b) >= LIMIT


def source(path):
    return subprocess.check_output(["git", "show", f"{SOURCE}:{path}"], cwd=ROOT)


def load(folder):
    """Retrieve just four pinned local files. Never import a sibling's working draft."""
    files = [JOINT / "trial.py", JOINT / "policy.py", JOINT.parent / "pair.py",
             JOINT.parents[1] / "paid-concepts/run.py"]
    for name in files:
        dest = folder / name
        dest.parent.mkdir(exist_ok=True, parents=True)
        dest.write_bytes(source(name))
    sys.path.insert(0, str(folder / JOINT))
    import trial
    for mod, name in zip((trial, trial.policy, trial.pair, trial.pc), files, strict=True):
        trial.check(Path(mod.__file__).resolve() == (folder/name).resolve(), name)
    return trial


def variant(pc3):
    """Change only paid prefix length, after the PC3 entry checks have succeeded."""
    def read(lib, block, own, offered, cap):
        rows = []
        for k in range(1, 9):
            # PC3 preview is a deterministic slice of the very same noisy block.
            x, y = pc3.preview(lib, block, k)[-1]
            rows.append([y, *(pc3.policy.effect(lib, q, x) if q else None
                               for q in (own, offered))])
            if k == cap or (cap is None and stop(rows)):
                return k, rows
        raise ValueError("preview overflow")

    # Retain the original charging, estimator, ranking, transfer and learner.
    # 'leg' memoizes without a length. New continuations call execute directly.
    src = inspect.getsource(pc3.Panel)
    at = "        row.update(own=token(own), offer=token(offered), probe=n)"
    patch = """        if t == 60 and read:
            n, row["observed"] = take_rows(lib, block, own, offered, self.cap)
"""
    scope = dict(vars(pc3), take_rows=read)
    src = pc3.pc.replace_once(src, at, patch + at)
    exec(compile(src, "pc3-prefix-only", "exec"), scope)
    return scope["Panel"]


def forced_book(r):
    return {k: r[k] for k in ("fees", "stock", "left", "steps", "stop", "bills",
                                "births", "start", "output") if k in r}


def without_extra(r):
    return {k: v for k, v in r.items() if k != "observed"}


def one(pc3, lib, cls, seed, old):
    panel = cls(lib, seed, ())
    legs = panel.record["legs"]
    first = [panel.leg(j, 0, 0, "copy") for j in (0, 1)]
    middle = [panel.leg(j, 1, 0, "combine", first[j], first[1-j]) for j in (0, 1)]
    case = dict(seed=seed, first=[legs[a.index] for a in first],
                middle=[legs[a.index] for a in middle],
                packets=dict(panel.record["packets"]), endings=[])
    if old is not None:
        for key, ids in (("first", old["first"]), ("middle", old["arms"]["joint"]["second"])):
            pc3.check(case[key] == [old["legs"][i] for i in ids], ("history", seed, key))

    def branch(j, c):
        before, peer = middle[j], middle[1-j]
        if not before.paid:
            return None
        args = before.cash, before.packet, peer.packet if peer.paid else ()

        def fork(cap, request):
            panel.cap = cap
            r = legs[panel.execute(j, 2, c, request, *args).index]
            if cap in (0, 8):
                # Exact endpoints. Old panel checks every bill against the published ledger.
                # New panel compares with an unmodified call on exactly these blocks.
                if old is not None:
                    name = "joint" if request == "choose" else request
                    ref = old["legs"][old["arms"][name]["third"][j][c]]
                else:
                    e = pc3.Panel.execute(panel, j, 2, c, request, *args)
                    ref = legs[e.index]
                pc3.check(without_extra(r) == ref, ("endpoint", seed, j, c, cap, request))
            return r

        # No table from the controls exists at the time of this decision.
        auto = fork(None, "choose")
        fixed = [fork(k, "choose") for k in range(1, 9)]
        observed = fixed[-1].get("observed", [])
        books = []
        for k in range(9):
            names = ("keep", "switch") if k else ("directKeep", "directSwitch")
            rows = [fork(k, a) for a in names]
            for i, r in enumerate(rows):
                pc3.check(r.get("observed", []) == observed[:k], "forced prefix")
                if "probe" in r:
                    pc3.check((r["probe"], r["move"]) == (k, i), "forced action")
            books.append([forced_book(r) for r in rows])

        def chosen(r):
            if "probe" not in r:
                pc3.check(forced_book(r) == books[1][0] and not observed, "failed entry")
                return None
            k, m = r["probe"], r["move"]
            pc3.check(r["observed"] == observed[:k], ("prefix", seed, j, c, k))
            pc3.check(forced_book(r) == books[k][m], ("replication", seed, j, c, k, m))
            return [k, m]

        return dict(observed=observed, auto=chosen(auto),
                    fixed=[chosen(r) for r in fixed], books=books)

    case["endings"] = [[branch(j, c) for c in (0, 1)] for j in (0, 1)]
    return case


def run(target):
    old = [json.loads(line) for line in source(JOINT/"ledger.jsonl").splitlines()]
    if [q["seed"] for q in old] != list(range(1263301, 1263333)):
        raise ValueError("original PC3 ledger changed")
    with TemporaryDirectory() as tmp, target.open("x", encoding="utf-8") as out:
        trial = load(Path(tmp))
        lib = trial.pc.archive(ROOT)
        panel = variant(trial)
        for start in (1263301, 1264301):
            for i in range(32):
                s = start + i
                row = one(trial, lib, panel, s, old[i] if s < 1264301 else None)
                print(trial.encode(row), file=out, flush=True)
                print(f"checked through {s}", flush=True)


if __name__ == "__main__":
    run(Path(sys.argv[1]))
