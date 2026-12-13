"""Price limits on the existing PC3-R books only. Never used to choose a route."""
from dataclasses import dataclass
import sys

from judge_orders import BOTH, HERE, read, require, score, trace, won

sys.path.insert(0, str(HERE.parent))
from trial import pc


@dataclass(frozen=True)
class Book:
    tag: str       # seed, provider's seat, then g = provider, u/v = other unchanged/changed
    base: int
    room: int
    bills: tuple

    @property
    def provider(self):
        return self.tag[-1] == "g"

    @property
    def left(self):
        return (self.tag[-2] == "L") == self.provider


def account(p, h, j, c):
    """Only a full paid history may be used to certify extra charges."""
    if not won(p, h, "separate", j, c):
        return None
    path = trace(p, h, "separate", j, c)
    bills = []
    base = 720000 if h == j else 792000
    for i, idx in enumerate(path):
        r = p["legs"][idx]
        require(r["stop"] == "paid" and len(r["bills"]) == 30, "truncated account")
        fees = sum(dict(build=720000, check=36000, channel=36000)[k] for k in r["fees"])
        require(fees == (base if i else 0), "wrong base")
        bills.extend(pc.Cost(n, f, bool(i and t == 0), False)
                     for t, (n, f, _) in enumerate(r["bills"]))
    room = pc.ceiling(bills) - base
    require(room >= 0 and pc.replay(bills, base + room)[0] == 90 and
            pc.replay(bills, base + room + 1)[0] < 90, "incorrect price tolerance")
    tag = str(p["seed"]) + "LR"[h] + ("g" if h == j else "uv"[c])
    return Book(tag, base, room, tuple(bills))


def books(panels):
    original = score(panels)
    data = []
    for p in panels:
        for h in BOTH:
            key = str(p["seed"]) + "LR"[h]
            giver = account(p, h, h, 0)
            require((giver.room if giver else None) == original["ceilings"][key], key)
            if giver:
                data.append(giver)
            for c in BOTH:
                user = account(p, h, 1-h, c)
                if user:
                    data.append(user)
                    require(won(p, h, "receiverFee", 1-h, c) == (user.room >= 36000),
                            ("price check", user.tag))
    return data


def tables(data):
    """One protected claim per book. A provider has the same bill in both futures."""
    providers = {b.tag[:-1] for b in data if b.provider}
    users = {b.tag[:-1] for b in data if not b.provider}
    paired = [b for b in data if b.tag[:-1] in providers & users]
    # The split x is charged to the first group, price - x to the second.
    # Do not pass a role, a seed or a realised future to the learner.
    return {
        "seats": [(0, b.left, b) for b in paired],
        "roles": [(0, b.provider, b) for b in paired],
        "bySeed": [(int(b.tag[:-2]), b.left, b) for b in paired],
        "allRoles": [(0, b.provider, b) for b in data],
    }


def boundary(rows):
    """The two binding claims may come from different futures of one report."""
    bounds = {}
    for report, first, b in rows:
        group = bounds.setdefault(report, {})
        if first not in group or b.room < group[first].room:
            group[first] = b
    # A report with only one side places no upper bound on the total split.
    return min((g[True].room + g[False].room, z, g[True].tag, g[False].tag)
               for z, g in bounds.items() if len(g) == 2)


def export(data):
    """Keep the proofs about the whole table tied to the same certified accounts."""
    print("import Expense\nopen Consent PaidConcepts Dao.Core.Observation")
    print("set_option maxRecDepth 8192\nset_option maxHeartbeats 1500000")
    for b in data:
        tag = b.tag
        formula = (f"⟨{x.need},by decide,({x.flow}),{str(x.delivery).lower()},false⟩"
                   for x in b.bills)
        print(f"def a{tag} : Account := ⟨[" + ",".join(formula) + f"],{b.base},{b.room}⟩")
        print(f"theorem ok{tag} : certified a{tag} = true := by decide +kernel")
        print(f"theorem cap{tag} : ∀ x, accepts a{tag} x ↔ x ≤ {b.room} :=")
        print(f"  fun x => limitIff ok{tag} x")
        print(f"#print axioms cap{tag}")
    for name, rows in tables(data).items():
        limit = boundary(rows)[0]
        claims = (f"⟨{z},{str(first).lower()},a{b.tag},ok{b.tag}⟩" for z, first, b in rows)
        print(f"def {name} : List (Claim Nat) := [" + ",".join(claims) + "]")
        print(f"theorem {name}Iff (p : Nat) : Response.Shared (fun s => s ∈ {name})")
        print(f"    Claim.report (fits p) ↔ p ≤ {limit} :=")
        print(f"  tableIff p {name} {limit} (by decide +kernel) (by decide +kernel)")
        print(f"#print axioms {name}Iff")


def summary(data):
    g = {b.tag[:-1]: b for b in data if b.provider}
    r = [b for b in data if not b.provider]
    paid = [(g[b.tag[:-1]], b) for b in r if b.tag[:-1] in g]
    print("completed providers, recipient futures, paired futures:", len(g), len(r), len(paid))
    grids = tables(data)
    for name, rows in grids.items():
        limit, report, left, right = boundary(rows)
        print(name, len(rows), "claims, limit", limit, "report", report,
              "binding", left, right)
    by_tag = {b.tag: b for b in data}
    fee, _, donor, user = boundary(grids["roles"])
    print("role split at paired limit:", by_tag[donor].room, by_tag[user].room)
    print("other provider completions lost at this split:",
          [(b.tag, b.room) for b in g.values() if b.room < fee - by_tag[user].room])
    print("minimum provider share at 36000:", max(0, 36000 - by_tag[user].room))
    print("paired futures retained at shares 0, 18000, 36000:",
          [sum(a.room >= x and b.room >= 36000-x for a, b in paid) for x in (0, 18000, 36000)])
    print("smallest sum on any one paired future:",
          min((a.room+b.room, b.tag) for a, b in paid))


if __name__ == "__main__":
    dataset = books(read(HERE / "accounts.jsonl"))
    if sys.argv[1:] == ["--lean"]:
        export(dataset)
    elif not sys.argv[1:]:
        summary(dataset)
    else:
        sys.exit("usage: limits.py [--lean]")
