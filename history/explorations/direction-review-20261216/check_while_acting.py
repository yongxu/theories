"""Retrospective PC3 comparison, fixed at 5176d79dee. Run with Python 3.14.3."""
from itertools import product
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[3]
REV = "dd71186e702a27424bb511367c4f9849499e5ae2"
STOP_REV = "7a1e097db731995ab758f580c511b2c73ce37a81"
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


def replay(trial, panel, data, side, changed, stop_rule):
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
        check(1 <= n <= 8, "unexpected pilot length")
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
    adaptive = None
    if stop_rule:
        # Same blocks and packets. A new execution never uses the leg cache.
        panel.cap = None

        def stopping_leg():
            end = stop_rule.variant(trial).execute(
                panel, side, 2, changed, "choose", old["cash"], own, other)
            result = panel.record["legs"][end.index]
            check(result["probe"] == len(result["observed"])
                  and result["observed"] == result["evidence"], "stopped prefix")
            check(result["fees"] == old["fees"] and result["cash"] == old["cash"],
                  "stopping charges")
            return result

        base = stopping_leg()
        check(base["evidence"] == old["evidence"][:base["probe"]], "base prefix")
        with patch.object(trial, "preview", observe), patch.object(trial, "actual_loss", loss):
            combined = stopping_leg()
        check(combined["evidence"] == new["evidence"][:combined["probe"]], "mean prefix")
        adaptive = base, combined
    return new, drift, adaptive


def robust(wins):
    people = {(s,j) for s,j,_ in wins if all((s,j,c) in wins for c in BOTH)}
    pairs = {s for s,_ in people if all((s,j) in people for j in BOTH)}
    return people, pairs


def reconcile_stop(rows, stop_rule):
    """Compare every old-panel endpoint after all decisions have been made."""
    from itertools import islice

    ledger = ROOT / "empirical/synthetic/inquiry-inheritance/preview/ledger.jsonl"
    seeds = sorted({s for s, _, _ in rows})
    with ledger.open(encoding="utf-8") as f:
        panel = list(map(json.loads, islice(f, len(seeds))))
    check([p["seed"] for p in panel] == seeds, "wrong stopping panel or order")
    reached = done = 0
    for p in panel:
        for side, change in product(BOTH, repeat=2):
            key = (p["seed"], side, change)
            row = rows[key]
            end = p["endings"][side][change]
            if end is None:
                check(row == p["middle"][side] and row["stop"] != "paid",
                      ("stopped before handoff", key))
                continue
            reached += 1
            k, move = end["auto"]
            check((row["probe"], row["move"]) == (k, move), ("stopping decision", key))
            expected = end["books"][k][move]
            actual = json.loads(json.dumps(stop_rule.forced_book(row), allow_nan=False))
            check(expected == actual, ("stopping bill", key))
            done += row["steps"] == 90
    print("matched stopping paths, reached, completed", len(rows), reached, done)


def next_entry(trial, lib, books):
    """Conditional fourth entry only. No fourth stream or new outcome is generated."""
    pc = trial.pc
    fee = pc.PRICE + 2 * pc.CHECK
    floors = [0] + [pc.cost(lib, 0, w, 0, False, False).need for w in (4, 6)]
    check((fee, floors) == (792000, [0, 660000, 840000]), "entry prices")

    def can_pay(row, material, extra, floor):
        acc = trial.pair.Account(reserve=min(pc.CAP, row["left"] + extra),
                                 stock=row["stock"] + material, steps=row["steps"])
        acc.open_epoch(90, (), True)
        if acc.stop or acc.reserve < pc.CHECK:
            return False
        acc.reserve -= pc.CHECK  # separate PC3 channel charge
        return acc.reserve >= floor

    passed = {}
    for name, rows in books.items():
        complete = {k: r for k, r in rows.items() if r["steps"] == 90}
        check(len(rows) == 128 and all(r["stock"] == 0 for r in complete.values()),
              "missing path or unspent material")
        check(not any(can_pay(r, 0, 0, 0) for r in complete.values()), "material gate")
        for key, row in sorted(complete.items()):
            print("closed", name, *key, row["left"], row["stock"], row["output"] or "-")
        pairs = robust(complete)[1]
        low, who = min((r["left"], k) for k, r in complete.items() if k[0] in pairs)
        print("closing", name, len(complete), "packets", sum(bool(r["output"]) for r in complete.values()),
              "pair minimum", low, who)
        for floor in floors:
            target = fee + floor
            wins = {k for k, r in complete.items() if can_pay(r, 13, 0, floor)}
            check(wins == {k for k, r in complete.items() if r["left"] >= target}, "cash gate")
            passed[name, target] = wins
            people, funded = robust(wins)
            topup = max(0, target - low)
            for amount in ([topup, topup-1] if topup else [0]):
                full = {k for k,r in complete.items() if can_pay(r, 13, amount, floor)}
                check((robust(full)[1] == pairs) == (amount == topup), "top-up boundary")
            print("entry", name, target, len(wins), len(people), len(funded), "top-up", topup)
            if name == "combined":
                ref = passed["stop", target]
                print("vs stop gained", sorted(wins-ref), "lost", sorted(ref-wins))
                prev_people, prev_pairs = robust(ref)
                print("people gained", sorted(people-prev_people), "lost", sorted(prev_people-people))
                print("pairs gained", sorted(funded-prev_pairs), "lost", sorted(prev_pairs-funded))
    if "combined" in books:
        a, b = books["stop"], books["combined"]
        common = sorted(k for k in a if a[k]["steps"] == b[k]["steps"] == 90)
        diff = {k: b[k]["left"] - a[k]["left"] for k in common}
        print("changed output packets", [k for k in common if a[k]["output"] != b[k]["output"]])
        print("balance changes", diff)
        print("higher, equal, lower", sum(v > 0 for v in diff.values()),
              sum(v == 0 for v in diff.values()), sum(v < 0 for v in diff.values()))


def compare(trial, audit, stop_rule):
    books = {"old": {}, "mean": {}}
    if stop_rule:
        books.update(stop={}, combined={})
    stop_wins, combined_wins, different = set(), set(), []
    lengths = []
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
            books["old"][key] = old
            if stop_rule:
                books["stop"][key] = books["combined"][key] = old
            if old["steps"] == 90:
                old_wins.add(key)
            changed = old["t"] == 60 and old.get("probe") == 8 and old["own"] and old["offer"]
            if changed:
                panel = panel or trial.Panel(lib, p["seed"], ())
                new, drift, adaptive = replay(trial, panel, p, side, change, stop_rule)
                if adaptive:
                    base, combined = adaptive
                    books["stop"][key], books["combined"][key] = adaptive
                    lengths.append((base["probe"], combined["probe"]))
                    if base["probe"] != combined["probe"] or base["move"] != combined["move"]:
                        different.append((key, lengths[-1], base["move"], combined["move"]))
                    if base["steps"] == 90:
                        stop_wins.add(key)
                    if combined["steps"] == 90:
                        combined_wins.add(key)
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
                if old["steps"] == 90:
                    stop_wins.add(key)
                    combined_wins.add(key)
            books["mean"][key] = new
            if new["steps"] == 90:
                new_wins.add(key)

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

    if stop_rule:
        check(len(lengths) == 72, "missing double-packet legs")
        reconcile_stop(books["stop"], stop_rule)
        print("adaptive probes", tuple(map(sum, zip(*lengths))), "mismatches", different)
        for name, wins in (("stop", stop_wins), ("combined", combined_wins)):
            people, pairs = robust(wins)
            print(name, len(wins), len(people), len(pairs), sorted(pairs))
            for ref, baseline in (("old", old_wins), ("mean", new_wins), ("stop", stop_wins)):
                if ref != name:
                    print(name, "vs", ref, "gained", sorted(wins-baseline),
                          "lost", sorted(baseline-wins))

    next_entry(trial, lib, books)


def load_stop(folder):
    # Import the pinned stopping policy only, never its data generator or new panel.
    path = "empirical/synthetic/inquiry-inheritance/preview/preview.py"
    dest = Path(folder)/path
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(subprocess.check_output(["git", "show", f"{STOP_REV}:{path}"], cwd=ROOT))
    spec = importlib.util.spec_from_file_location("paid_stop", dest)
    rule = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(rule)
    check(rule.SOURCE == REV, "different PC3 source")
    return rule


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
        check(sys.argv[1:] in ([], ["--with-stop"]), "expected [--with-stop]")
        compare(trial, audit, load_stop(tmp) if sys.argv[1:] else None)
