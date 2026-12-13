"""Retrospective PC3 comparison, fixed at 5176d79dee. Run with Python 3.14.3."""
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[3]
REV = "dd71186e702a27424bb511367c4f9849499e5ae2"
BASE = "empirical/synthetic/shared-relearning"
JOINT = BASE + "/joint"
BOTH = (0, 1)


def source(path):
    return subprocess.check_output(["git", "show", f"{REV}:{path}"], cwd=ROOT)


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def extra_limit(row, pc):
    """Maximum extra entry cost on this particular completed bill sequence."""
    cap = pc.CAP
    cash = row["cash"] - pc.PRICE - 2 * pc.CHECK
    bills = row["bills"]
    # PC1's backwards bound. Delivery and inspection were already paid at entry.
    required = pc.required([pc.Cost(n, flow, False, False) for n, flow, _ in bills], 0)
    check(required is not None, "impossible continuation")

    def passes(amount):
        for need, flow, _ in bills:
            if amount < need:
                return False
            amount = min(cap, max(0, amount + flow))
        return True

    check(len(bills) == 30 and cash >= required and passes(required)
          and not passes(required - 1), "entry boundary")
    return cash - required


def replay(trial, panel, data, side, changed):
    def saved(arm):
        return data["legs"][data["arms"][arm]["third"][side][changed]]

    def packet(key):
        p, m, c = data["packets"][key]
        return ((tuple(p), tuple(m), c),)

    old = saved("joint")
    own, other = packet(old["own"]), packet(old["offer"])

    def run():
        end = panel.execute(side, 2, changed, "choose", old["cash"], own, other)
        return panel.record["legs"][end.index]

    check(json.loads(trial.encode(run())) == old, "frozen leg mismatch; check Python version")

    def mid(x):
        return (trial.policy.effect(panel.lib, own, x)
                + trial.policy.effect(panel.lib, other, x)) / 2

    def observe(lib, block, n):
        check(n == 8, "unexpected pilot length")
        out = []
        g = block.geom
        for i, x in enumerate(block.x_batches[0][:n]):
            u = mid(x)
            forecast = lib.dot(g.c_star, lib.mat_vec(g.phi0, x)) + u
            err = block.d_star_batches[0][i] - forecast
            signed = err + block.env_drifts[0] + block.obs_noises[0][i]
            out.append((x, signed + u))
        return out

    base_loss = trial.actual_loss

    def loss(lib, block, start, n, full):
        # Replace only the realized cost of the first n predictions.
        billed = base_loss(lib, block, start, n, full)
        g = block.geom
        for i, x in enumerate(block.x_batches[0][:n]):
            y = block.d_star_batches[0][i] - lib.dot(g.c_star, lib.mat_vec(g.phi0, x))
            billed += ((y - mid(x))**2 - y**2) / 96
        return billed

    with patch.object(trial, "preview", observe), patch.object(trial, "actual_loss", loss):
        new = run()
    for name in ("own", "offer", "fees", "cash", "probe", "stock"):
        check(new[name] == old[name], name)
    check(new["fees"] == ["build", "check", "channel"], "entry fee")
    drift = max(abs(i-j) for x,y in zip(old["evidence"], new["evidence"], strict=True)
                for i,j in zip(x,y,strict=True))
    check(drift < 1e-12, "evidence mismatch")

    def need(arm):
        check(saved(arm)["bills"][0][2] == 6, "width mismatch")
        return saved(arm)["bills"][0][0]

    gap = sum((a-b)**2 for _,a,b in old["evidence"]) / 96
    expected = (need(("keep", "switch")[new["move"]])
                + (need("directKeep") - need("keep")
                   + need("directSwitch") - need("switch")) / 2 - 250000 * gap)
    check(abs(expected - new["bills"][0][0]) < 3, "midpoint identity")
    return new, drift


def compare(trial, audit):
    lib = trial.pc.archive(ROOT)
    data = list(map(json.loads, source(JOINT + "/ledger.jsonl").splitlines()))
    check([p["seed"] for p in data] == list(audit.SEEDS), "panel")
    old_wins, new_wins, limits, moves = set(), set(), {}, []
    higher, smaller = [], []
    maximum = 0
    for p in data:
        audit.verify(p)
        panel = None
        for side, change in product(BOTH, repeat=2):
            key = (p["seed"], side, change)
            old = audit.final(p, "joint", side, change)
            if old["steps"] == 90:
                old_wins.add(key)
            changed = old["t"] == 60 and old.get("probe") == 8 and old["own"] and old["offer"]
            if changed:
                panel = panel or trial.Panel(lib, p["seed"], ())
                new, drift = replay(trial, panel, p, side, change)
                maximum = max(maximum, drift)
                audit.check_book(new, panel.record["packets"])
                if new["move"] != old["move"]:
                    moves.append(key)
                limits[key] = extra_limit(new, trial.pc) if new["steps"] == 90 else None
                if new["bills"][0][0] > old["bills"][0][0]:
                    higher.append(key)
                if new["steps"] == old["steps"] == 90 and new["left"] < old["left"]:
                    smaller.append(key)
                print(*key, old["move"], new["move"], old["cash"]-792000,
                      old["bills"][0][0], new["bills"][0][0], old["steps"],
                      new["steps"], old["left"], new["left"], limits[key])
            else:
                new = old
            if new["steps"] == 90:
                new_wins.add(key)

    def robust(wins):
        people = {(s,j) for s,j,_ in wins if all((s,j,c) in wins for c in BOTH)}
        pairs = {s for s,_ in people if all((s,j) in people for j in BOTH)}
        return people, pairs

    a,b = robust(old_wins)
    c,d = robust(new_wins)
    print("people before", sorted(a), "after", sorted(c))
    print("people gained", sorted(c-a), "lost", sorted(a-c))
    print("higher first bill", len(higher), higher)
    print("less left at completion", len(smaller), smaller)
    print("replayed", len(limits), "changed choices", moves, "max drift", maximum)
    print("old/new: paths, people, pairs", len(old_wins), len(a), len(b),
          len(new_wins), len(c), len(d))
    print("added", sorted(new_wins-old_wins), "lost", sorted(old_wins-new_wins))
    print("pairs added", sorted(d-b), "lost", sorted(b-d))
    print("entry limit per robust pair (millionths)",
          {s: min(limits[s,j,k] for j,k in product(BOTH, repeat=2)) for s in sorted(d)})
    for cost in (35461, 35462, 36000):
        at_price = {k for k in new_wins if k not in limits or limits[k] >= cost}
        paid_people, paid_pairs = robust(at_price)
        print("fixed bills +", cost, len(paid_people), len(paid_pairs),
              "new vs original", sorted(paid_pairs-b), "lost", sorted(b-paid_pairs))
    print("unrecovered", sorted(k for k,v in limits.items() if v is None))


if __name__ == "__main__":
    check(sys.version_info[:2] == (3, 14), "use CPython 3.14 for PC3 float replay")
    with TemporaryDirectory() as tmp:
        for path in (JOINT + "/trial.py", JOINT + "/policy.py", JOINT + "/audit.py",
                     BASE + "/pair.py", "empirical/synthetic/paid-concepts/run.py"):
            dest = Path(tmp)/path
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(source(path))
        sys.path.insert(0, str(Path(tmp)/JOINT))
        import trial
        import audit
        compare(trial, audit)
