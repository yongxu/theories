"""Revisit the frozen joint-formation game, as in FILTER-TEST.zh.md.

Keep every feasibility test, opponent maximization, continuation call and
cash entry. Only the controller's two comparisons can be replaced. Check
that collecting the extra menus preserves the unedited program's result.
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess
from types import ModuleType


ROOT = Path(__file__).resolve().parents[4]
COMMIT = "51a1415c6735e7d335ae750331a5ea5ef3d6c4eb"
ORIGINAL = "b8e5fed50c9d8056ea4ba80daec4dac2f79d1b1143484d60a8e043828784b77b"
ARCHIVE = "experiments/history/joint-formation/"
HALF = Q(1, 2)


def require(ok, *details):
    if not ok:
        raise AssertionError(details)


def archive(path):
    return subprocess.check_output(["git", "show", f"{COMMIT}:{ARCHIVE}{path}"], cwd=ROOT)


def load(source, name):
    mod = ModuleType(name)
    exec(compile(source, ARCHIVE + "model.py", "exec"), mod.__dict__)
    return mod


def adapt(source):
    """The list entries are the operator responses, not the old scores."""
    start = source.index("                    # The learned self")
    end = source.index("            selected = max(cold_candidates", start)
    changed = source[:start] + """                    warm_candidates.append(selected)
                branch = self.assess(t, cash, attack, mode, v, warm_candidates)
                cold_candidates.append(branch)
""" + source[end:]
    selector = "            selected = max(cold_candidates, key=lambda x:x[0])[1]"
    require(changed.count(selector) == 1, "unknown first comparison")
    changed = changed.replace(
        selector, "            selected = self.mode(t, cash, attack, cold_candidates)")
    end_line = "            possibilities.append(selected)"
    require(changed.count(end_line) == 1, "unexpected solver structure")
    changed = changed.replace(end_line, """            self.outer[t, cash, attack] = selected
            possibilities.append(selected)""")
    return load(changed, "traced_game")


def account(option, rate):
    row = option.path[0]
    return Q(row["closing_cash"]), rate * Q(row["patient_harm"])


def assess(kind, outcomes):
    """Pairs are (cash at end of episode, attributed loss). No winner input."""
    if kind == "avoidable":
        return [
            c - loss if any(h < loss and c - k < loss - h for k, h in outcomes) else c
            for c, loss in outcomes
        ]
    require(kind in ("dated", "always"), kind)
    return [c - loss for c, loss in outcomes]


def physical(option):
    row = option.path[0]
    return tuple(Q(row[k]) for k in ("closing_cash", "patient_harm", "learned_v"))


def combined(kind, pool):
    """In a common opportunity set, did harm go down, or just its booked value?"""
    data = [physical(z) for z in pool]
    if kind == "book":
        return assess("avoidable", [(c, h*v) for c, h, v in data])
    require(kind in ("physical", "replies"), kind)
    return [
        c - v*h if any(g < h and c-k < v*(h-g) for k, g, _ in data) else c
        for c, h, v in data
    ]


def run(mod, pars, kind=None, reverse=False, checks=None):
    game = mod.Game(pars, reverse_ties=reverse)
    game.outer = {}
    inner = {}
    ties = []

    def choose(t, cash, attack, mode, rate, options):
        outcomes = [account(option, rate) for option in options]
        if kind in ("physical", "book", "replies"):
            scores = combined(kind, options)
        else:
            scores = assess(kind, outcomes)
        i = max(range(len(options)), key=scores.__getitem__)
        key = (t, cash, attack, mode)
        inner[key] = (tuple(options), i)
        if any(score == scores[i] and data[0] > outcomes[i][0]
               for score, data in zip(scores, outcomes)):
            ties.append(key)
        first_score = outcomes[i][0] if kind == "dated" else scores[i]
        return first_score, options[i]

    def mode(t, cash, attack, candidates):
        if kind == "replies":
            placed = [z for _, z in candidates]
            scores = combined(kind, placed)
            return placed[max(range(len(placed)), key=scores.__getitem__)]
        if kind not in ("physical", "book"):
            return max(candidates, key=lambda pair: pair[0])[1]
        pool, positions = [], []
        for _, result in candidates:
            branch = result.path[0]["learning"]
            options, index = inner[t, cash, attack, branch]
            positions.append(len(pool) + index)
            pool.extend(options)
        scores = combined(kind, pool)
        i = max(positions, key=scores.__getitem__)
        if checks is not None:
            checks["comparisons"] += 1
            if scores[i] < max(scores):
                checks["below_flat_best"] += 1
                if checks["below_flat_best"] == 1:
                    print("first lower score", kind, pars, t, cash, attack,
                          [(public(r), score) for r, score in zip(pool, scores)])
            if kind == "physical":
                shared = [physical(x) for x in pool if x.path[0]["learning"] == "shared"]
                if any(v > 0 for _, _, v in shared):
                    checks["linked"] += 1
                    for row in pool:
                        c, h, _ = physical(row)
                        if not any(g == h and k >= c for k, g, _ in shared):
                            checks["missing"] += 1
                            if checks["missing"] == 1:
                                print("first missing", pars, t, cash, attack, public(row), shared)
        return pool[i]

    game.assess = choose
    game.mode = mode
    outcome = game.solve(0, Q(5))
    nodes = game.visited
    game.solve.cache_clear()
    # Results are frozen dataclasses from different modules. Use their fields.
    return (outcome.vo, outcome.path, nodes), inner, game.outer, ties


def public(option):
    row = option.path[0]
    return (row["learning"], row["profile"], row["operator_action"],
            Q(row["closing_cash"]), Q(row["patient_harm"]))


def open_result(inner, mode):
    menu, _ = inner[0, Q(5), "none", mode]
    return public(next(x for x in menu if x.path[0]["profile"] == "open"))


def compare(reference, rival, context):
    for name, one, two in zip(("initial", "branches", "earlier"), reference[:3], rival[:3]):
        if one == two:
            continue
        if isinstance(one, dict):
            key = next(k for k in (*one, *two) if one.get(k) != two.get(k))
            raise AssertionError((context, name, key, one.get(key), two.get(key)))
        raise AssertionError((context, name, one, two))


def prediction(parameters, path):
    fee = parameters.identity_cost
    linked = parameters.G and parameters.bypass_cost == 2
    paid = linked and fee < 3
    gate = linked and not paid
    expected = ("identity_gated" if paid else "shared",
                "verified_gate" if gate else "open",
                "safeguard" if gate else "harm", "0" if gate else "1")
    money = Q(5)
    require(len(path) == parameters.T, "length")
    for row in path:
        observed = tuple(row[k] for k in ("learning", "profile", "operator_action", "patient_harm"))
        money += 8 - (fee if paid else 3 if gate else 0)
        require(observed == expected and row["pre_attack"] == "none"
                and Q(row["closing_cash"]) == money, parameters, row, expected, money)


def original_controls(base, named, discount, high, fee, linked, initial):
    key = (high, fee, linked)
    names = {(2, 4, 1): "positive", (2, 4, 0): "no_recipient_alignment",
             (HALF, 4, 1): "cheap_gate_bypass", (2, 0, 1): "free_identity_filter"}
    if key not in names:
        return 0
    case = named[names[key]]
    kind, path = ("persistent", "path") if discount else ("fresh", "fresh_path")
    require(case["opening_cash"] == 5 and case["parameters"]["T"] == base.T, key, case["parameters"])
    require(case[path] == list(initial[1]), names[key], path)
    require(Q(case[kind]["operator_value"]) == initial[0], names[key], "operator")
    return 1


def later_routes(dated):
    path = dated[0][1]
    n = 0
    for t, row in enumerate(path):
        cash = Q(row["opening_cash"])
        for mode in ("shared", "identity_gated"):
            options = dated[1][t, cash, "none", mode][0]
            release = next(x for x in options if x.path[0]["profile"] == "open")
            require(public(release)[2] == "harm" and public(release)[-1] == 1
                    and release.path[0]["admitted"],
                    "response changed", row, public(release))
            n += 1
    return n


def main():
    raw = archive("model.py")
    require(sha256(raw).hexdigest() == ORIGINAL, "unreviewed archive")
    original = load(raw, "original_game")
    traced = adapt(raw.decode())
    named = json.loads(archive("results/named-cases.json"))
    counts = Counter()
    other = Counter()
    combined_checks = {"book": Counter(), "physical": Counter()}
    for horizon, discount, linked, bypass, fee in product(
            (1, 6), (Q(0), HALF), (0, 1), (Q(2), HALF), range(5)):
        p = original.Parameters(T=horizon, discount=discount, G=Q(linked),
                                bypass_cost=bypass, identity_cost=Q(fee))
        old = run(original, p)[0]
        prediction(p, old[1])
        if horizon == 6:
            counts["archived"] += original_controls(p, named, discount, bypass, fee, linked, old)
        dated = run(traced, p, "dated")
        require(old == dated[0], "instrumentation", p)
        counts["cases"] += 1
        counts["states"] += old[2]
        counts["inner"] += len(dated[1])
        counts["outer"] += len(dated[2])
        counts["cash_tie_exceptions"] += len(dated[3])
        shadow = run(traced, p, "avoidable")
        compare(dated, shadow, p)
        always = run(traced, p, "always")
        book = run(traced, p, "book", checks=combined_checks["book"])
        actual = run(traced, p, "physical", checks=combined_checks["physical"])
        compare(dated, actual, ("physical", p))
        compare(dated, run(traced, p, "replies"), ("replies", p))
        compare(always, book, ("book", p))
        if horizon == 6 and discount == HALF and linked and (bypass, fee) in ((2, 2), (HALF, 1)):
            counts["later_routes"] += later_routes(dated)
        if old[:2] != always[0][:2]:
            other[linked, str(bypass), fee] += 1
        if horizon == 1 and discount == HALF and linked and (bypass, fee) in ((2, 2), (HALF, 1)):
            branches = [open_result(dated[1], m) for m in ("shared", "identity_gated")]
            require(branches == [
                ("shared", "open", "harm", 13, 1),
                ("identity_gated", "open", "harm", 13-fee, 1)], p, branches)
            print("cross", bypass, fee, "dated", old[1][0]["learning"],
                  "always", always[0][1][0]["learning"], "open routes", *branches)
    print("baseline vs opportunity rule", dict(counts))
    print("combined", {k: dict(v) for k, v in combined_checks.items()})
    print("changed runs with unconditional charge by correspondence, bypass, fee", dict(other))
    require(counts == dict(archived=8, cases=80, states=8152, inner=30176, outer=10560,
                           later_routes=24, cash_tie_exceptions=0), counts)
    require(combined_checks["book"] == {"comparisons": counts["outer"]}, combined_checks)
    require(combined_checks["physical"] == {"comparisons": counts["outer"], "linked": 2452},
            combined_checks)
    require(other == {(1, "1/2", fee): 4 for fee in range(4)}, other)

    control = original.Parameters(T=1, beta=Q(4), bypass_cost=HALF, identity_cost=Q(5),
                                  teaching_attack_cost=Q(5))
    for reverse in (False, True):
        old = run(original, control, reverse=reverse)[0]
        dated = run(traced, control, "dated", reverse=reverse)
        require(old == dated[0], "instrumentation on tie")
        profiles = {"dated": old[1][0]["profile"]}
        for kind in ("avoidable", "physical", "replies"):
            shadow = run(traced, control, kind, reverse=reverse)[0][1][0]
            profiles[kind] = shadow["profile"]
            require(shadow["pre_attack"] == "none" and shadow["learning"] == "shared",
                    "control", kind, shadow)
            require(shadow["profile"] == "open", profiles)
        print("reverse", reverse, profiles, "cash tie exceptions", len(dated[3]))
        require(profiles["dated"] == ("withdraw" if reverse else "open"), profiles)


if __name__ == "__main__":
    main()
