"""Transfer a former recipient's own outcomes to the payer's decision."""
from itertools import product
from pathlib import Path
from runpy import run_path
from statistics import mean

source = Path(__file__).resolve().parents[2] / "synthetic/learning-opportunities/permission/check.py"
task = run_path(str(source))
P, O = task["P"], task["O"]
TAIL = range(task["DEADLINE"] + 1, task["N"])


def experience():
    """Only the former recipient's observations, without audit-only counterfactuals."""
    for final, reply in product((P, O), (None, P, O)):
        site = P if reply is None else reply
        row = task["path"]("hold", site, {20}, willing=reply is not None, final=final)
        yield final, row["receipt"], tuple(row["results"][i] for i in TAIL)


def learn(history):
    samples = {}
    for final, receipt, outcomes in history:
        for slot, hit in zip(TAIL, outcomes, strict=True):
            samples.setdefault((final, receipt, slot), []).append(hit)
    return {key: mean(values) for key, values in samples.items()}


def old_gain(memory, final, letter, missing):
    return sum(memory.get((final, letter, i), 0) - memory.get((final, None, i), 0)
               for i in TAIL if i not in missing)


def trials(memory):
    """Compute both past score differences before running the continuations."""
    tri = list(task["questions"]())[task["MIDDLE"]]
    chosen = task["choose"](task["MIDDLE"], task["predictions"](tri), None)
    for site, final, lost in product((P, O), (P, O), TAIL):
        letter = task["review"](tri, chosen, site)
        missing = {20, lost}
        whole = old_gain(memory, final, letter, ())
        remaining = old_gain(memory, final, letter, missing)
        keep, post = (task["path"]("hold", site, missing, willing=w, final=final)
                      for w in (False, True))
        if keep["posted"] or post["receipt"] != letter:
            raise ValueError("the reconstructed choice or reply is unavailable")
        delta = post["hits"] - keep["hits"]
        for cost in (1, 2):
            yield dict(letter=letter, final=final, lost=lost, cost=cost, delta=delta,
                       keep=keep["left"], post=post["left"],
                       self_only=post["left"] * cost > keep["left"] * cost,
                       whole=2 * whole > cost, remaining=2 * remaining > cost,
                       benchmark=2 * delta > cost)


if __name__ == "__main__":
    memory = learn(experience())
    rows = list(trials(memory))
    for row in rows:
        if row["letter"] == P and row["lost"] in (39, 40) and row["cost"] == 1:
            print(row)
    for name in ("self_only", "whole", "remaining"):
        print(name, "disagreements", sum(r[name] != r["benchmark"] for r in rows), "/", len(rows))
