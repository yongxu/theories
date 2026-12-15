"""Choose today's plan before learning tomorrow's question.

The public positive certificate contains no hidden state indices. The negative
one is for an auditor. Fork.lean proves the branch rule, including the case
where the recipient's failure needs more than two possible histories.
"""

import argparse
from collections import defaultdict
from functools import lru_cache
import json

from decisions import audit, demand, read_unique, result, schema


class Inquiry:
    def __init__(self, problem):
        demand(set(problem) == {"now", "later"}, "expect now and later")
        self.now = schema(problem["now"])
        later = problem["later"]
        demand(set(self.now) == {"start", "rows", "probes", "replies", "limit"}, "today's fields")
        demand(set(later) == {"questions", "rows", "probes", "replies", "limit"}, "later fields")
        titles = later["questions"]
        demand(
            type(titles) is list
            and titles
            and len(titles) == len(set(titles))
            and all(type(q) is str for q in titles),
            "empty or ambiguous questions",
        )
        demand(type(later["rows"]) is list, "bad later rows")
        self.words = []
        for r in later["rows"]:
            demand(
                set(r) == {"word", "step", "accept"}
                and type(r["word"]) is str
                and type(r["accept"]) is dict
                and set(r["accept"]) == set(titles),
                "missing word or question",
            )
            self.words.append(r["word"])
        self.later = {}
        for q in titles:
            rows = [dict(accept=r["accept"][q], step=r["step"]) for r in later["rows"]]
            self.later[q] = schema(
                dict(
                    probes=later["probes"],
                    replies=later["replies"],
                    limit=later["limit"],
                    rows=rows,
                    start=[0],
                )
            )
        self.give = {}
        for i, row in enumerate(self.now["rows"]):
            demand(
                set(row) == {"step", "accept", "give"}
                and type(row["give"]) is dict
                and set(row["give"]) == set(row["accept"]),
                "declare every handover, even an empty one",
            )
            for reply, targets in row["give"].items():
                demand(
                    type(targets) is list
                    and all(type(j) is int and 0 <= j < len(self.words) for j in targets),
                    "absent successor",
                )
                if targets:
                    self.give[i, reply] = tuple(targets)
        self.bank = frozenset(self.give)

    def restricted(self, bank):
        # A missing handover is never a vacuously successful outcome.
        rows = [
            dict(step=row["step"], accept=[a for a in row["accept"] if (i, a) in bank])
            for i, row in enumerate(self.now["rows"])
        ]
        return dict(self.now, rows=rows)

    def reached(self, plan):
        """All actual terminal receipts, including every nondeterministic outcome."""

        def walk(i, p):
            if "reply" in p:
                yield (i, p["reply"])
            else:
                for j, observation, _ in self.now["rows"][i]["step"][p["ask"]]:
                    yield from walk(j, p["then"][observation])

        return frozenset(e for i in self.now["start"] for e in walk(i, plan))

    def boxes(self, endpoints):
        boxes = defaultdict(set)
        for e in sorted(endpoints):
            for s in self.give[e]:
                boxes[self.words[s]].add(s)
        return {w: sorted(group) for w, group in boxes.items()}

    def obstruction(self, endpoints, q, word):
        """Shrink the real receipts, not the total universe of later states."""

        def lost(es):
            group = self.boxes(es).get(word)
            if group:
                out = result(dict(self.later[q], start=group))
                if not out["possible"]:
                    return out["certificate"]

        chosen = set(endpoints)
        for e in sorted(endpoints):
            if lost(chosen - {e}) is not None:
                chosen.remove(e)
        core = sorted(chosen)
        return dict(question=q, word=word, via=[list(e) for e in core], denial=lost(core)), core

    def solve(self):
        @lru_cache(None)
        def search(bank):
            start = result(self.restricted(bank))
            if not start["possible"]:
                return dict(blocked=start["certificate"])
            today = start["certificate"]
            endpoints = self.reached(today)
            boxes = self.boxes(endpoints)
            answers = {}
            for q, future in self.later.items():
                answers[q] = {}
                for w, group in boxes.items():
                    out = result(dict(future, start=group))
                    if not out["possible"]:
                        reason, core = self.obstruction(endpoints, q, w)
                        alternatives = []
                        for e in core:
                            child = search(bank - {e})
                            if "today" in child:
                                return child
                            alternatives.append(child)
                        return dict(clash=reason, omit=alternatives)
                    answers[q][w] = out["certificate"]
            return dict(today=today, then=answers)

        try:
            proof = search(self.bank)
            answer = dict(possible="today" in proof, certificate=proof)
            self.check(answer)
            return answer
        finally:
            search.cache_clear()

    def check(self, answer):
        """Validate a submitted proof with no call to either search procedure."""
        demand(
            set(answer) == {"possible", "certificate"} and type(answer["possible"]) is bool,
            "bad conclusion",
        )
        cert = answer["certificate"]
        if answer["possible"]:
            demand(set(cert) == {"today", "then"}, "unexpected positive proof")
            demand(audit(self.restricted(self.bank), cert["today"]), "not a valid first plan")
            boxes = self.boxes(self.reached(cert["today"]))
            demand(boxes and set(cert["then"]) == set(self.later), "omitted later question")
            for q, menu in self.later.items():
                choices = cert["then"][q]
                demand(set(choices) == set(boxes), "absent or impossible message")
                for w, group in boxes.items():
                    demand(audit(dict(menu, start=group), choices[w]), "not a valid later plan")
        else:
            self.reject(self.bank, cert)
        return dict(possible=answer["possible"])

    def reject(self, bank, node):
        if set(node) == {"blocked"}:
            demand(not audit(self.restricted(bank), node["blocked"]), "unjustified stop")
            return
        demand(set(node) == {"clash", "omit"}, "unexplained refusal")
        c = node["clash"]
        demand(
            set(c) == {"question", "word", "via", "denial"} and c["question"] in self.later,
            "unregistered objection",
        )
        core = []
        for i, a in c["via"]:
            demand(type(i) is int and (i, a) in bank and (i, a) not in core, "ineligible receipt")
            core.append((i, a))
        demand(core and len(core) == len(node["omit"]), "missing alternative")
        groups = self.boxes(core)
        demand(c["word"] in groups, "invented message")
        task = dict(self.later[c["question"]], start=groups[c["word"]])
        demand(not audit(task, c["denial"]), "no such obstruction")
        for e, child in zip(core, node["omit"], strict=True):
            self.reject(bank - {e}, child)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("problem")
    p.add_argument("--check")
    args = p.parse_args()
    with open(args.problem) as source:
        task = Inquiry(read_unique(source))
    if args.check:
        with open(args.check) as supplied:
            answer = task.check(read_unique(supplied))
    else:
        answer = task.solve()
    print(json.dumps(answer, ensure_ascii=False, indent=2))
