"""A later reader sees one printed table and an action. A separate auditor
checks the old rows and looks for a new failure hidden by identical reports.
"""

from collections import Counter, defaultdict
from itertools import combinations

from handover import Inquiry
from paid import HERE, require, verify_source
from powers import pair, problem
from report import records, table

PIN = "41bf19b1360ff0d48594436ba647669a971adcaf7671ff70ae64afab6e0238ee"


def read(text):
    rows = table(text, "当时的重查结果 | 直接用会差 | 直接用不会差")
    result = {name: (int(a), int(b)) for name, a, b in rows}
    require(
        len(result) == len(rows) and all(min(t) >= 0 for t in result.values()), "ambiguous report"
    )
    return result


def issue():
    verify_source("CARRY.zh.md", PIN)
    note = read((HERE / "CARRY.zh.md").read_text())
    scores = defaultdict(lambda: [0, 0])
    for t in records("after")["trials"]:
        for event in pair(t):
            action = event["attempt"]["action"]
            scores[action][int(event["uses"]["direct"]["quality"] >= 0)] += 1
    verified = {k: tuple(row) for k, row in scores.items()}
    require(verified == note, "incorrect table")
    switched = {k: (b, a) for k, (a, b) in note.items()}
    require(switched != verified, "uninformative control")
    return note, switched


def predict(note, action, majority=False):
    worse, other = note.get(action, (0, 0))
    if worse == other or (not majority and min(worse, other) > 0):
        return None
    return worse > other


def proposals(note, reversed_note, action):
    """No equipment identifier, world name, evaluator or unseen receipt."""
    return dict(
        cautious=predict(note, action),
        majority=predict(note, action, True),
        constant=False,
        exchanged=predict(reversed_note, action),
    )


def observation(event):
    r = event["attempt"]
    return r["action"], r["paid"]


def question(t, notes):
    wide = Inquiry(problem(t, ["tell"], extend=True)).solve()["possible"]
    events = t["children"]
    guesses = [proposals(*notes, observation(e)[0]) for e in events]
    truth = [e["uses"]["direct"]["quality"] < 0 for e in events]
    collisions = [
        (i, j)
        for i, j in combinations(range(4), 2)
        if observation(events[i]) == observation(events[j]) and truth[i] != truth[j]
    ]
    require(wide == (not collisions), "search vs. direct comparison")
    return dict(allFour=wide, clashing=collisions, proposed=guesses, different=truth)


def scores(trials):
    outputs = {}
    for span, indices in (("original", range(2)), ("added", range(2, 4))):
        out = {}
        for name in ["cautious", "majority", "constant", "exchanged"]:
            counts = Counter(total=0, correct=0, wrong=0, pending=0, paid=0)
            for t in trials:
                for k in indices:
                    decision = t["reader"]["proposed"][k][name]
                    lower = t["reader"]["different"][k]
                    cost = 0 if name == "constant" else t["children"][k]["attempt"]["paid"]
                    counts.update(total=1, paid=cost)
                    counts[
                        "pending"
                        if decision is None
                        else "correct"
                        if decision == lower
                        else "wrong"
                    ] += 1
            out[name] = counts
        outputs[span] = out
    witnesses = []
    losses = []
    for i, t in enumerate(trials):
        measured = t["reader"]
        a = t["answers"]
        if a["tell"] and not measured["allFour"]:
            losses.append(i)
        if (
            a["split"]
            and not a["deliver"]
            and all(measured["proposed"][j]["cautious"] == measured["different"][j] for j in (0, 1))
        ):
            witnesses.append(i)

    def good(span):
        x = outputs[span]["cautious"]
        return x["correct"] > 0 and x["wrong"] == 0

    verdicts = dict(G1=bool(witnesses), G2=bool(losses), G3a=good("original"), G3b=good("added"))
    return dict(results=outputs, observed=witnesses, lost=losses, verdicts=verdicts)
