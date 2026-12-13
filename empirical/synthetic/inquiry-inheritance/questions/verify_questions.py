"""Independent receipt checks for bffb30f2a7, including the withdrawn letters.

The grader rechecks payments and registered endpoints. Here we reconstruct the
selected column (not a second search over every losing column), both posterior
updates, the price of the offered signs, and the bytes actually sent. Reuse
the previous independent reader for the usage area, safe scales and incomes.
"""
from collections import Counter
import gzip
from itertools import combinations_with_replacement
import json
import math
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "room"))
from verify_room import Replay, S, close, ensure, np
import decide

ZERO = (4, 0)
RAW = tuple((1, j) for j in range(40))
UNAIDED = RAW + tuple((2, a, b) for a, b in combinations_with_replacement(RAW, 2))


def terms(word):
    """Replace local instruction numbers by the referenced expressions."""
    result = []
    for line in json.loads(word)[1]:
        if line[0] in (2, 3):
            line[1:3] = [result[j] for j in line[1:3]]
        if line[0] == 4:
            line[2::2] = [result[j] for j in line[2::2]]
        result.append(tuple(line))
    return result


def value(node, x):
    op = node[0]
    if op == 0:
        return node[2]/S * np.tanh(x[:, node[1]:node[1]+16] @ (np.array(node[3:])/S))
    if op == 1:
        return x[:, node[1]]
    if op == 2:
        return value(node[1], x)*value(node[2], x)
    if op == 3:
        return value(node[1], x)*np.where(value(node[2], x) <= node[3]/S, 1, -1)
    p = np.full(len(x), node[1]/S)
    for sub, coef in zip(node[2::2], node[3::2], strict=True):
        p += value(sub, x)*(coef/S)
    return np.clip(p, -1, 1)


def quant(x):
    return max(-32767, min(32767, round(float(x)*S)))


def regression(nodes, x, y):
    """Solve the whole small design at once, independently of residual search."""
    design = np.column_stack([np.ones(len(y)), *(value(t, x) for t in nodes)])
    beta = np.linalg.lstsq(design, y, rcond=1e-10)[0]
    code = [4, quant(beta[0])]
    for term, coefficient in zip(nodes, beta[1:], strict=True):
        if quant(coefficient):
            code.extend((term, quant(coefficient)))
    return tuple(code), np.sum((design @ beta - y)**2)


def selected_fit(nodes, x, y, stats):
    if nodes:
        variables = list(dict.fromkeys((*RAW, *nodes)))
        ensure(stats["count"] == 9*len(variables) <= 432, "column count")
        j, k = divmod(stats["index"], 9)
        col = variables[j]
        baseline = [nodes[-1]]
        if k == 1:
            col = (2, nodes[-1], col)
        elif k > 1:
            cut = quant(np.quantile(value(col, x), (k-1)/8))
            col = (3, nodes[-1], col, cut)
    else:
        ensure(stats["count"] == len(UNAIDED), "unaided menu")
        baseline, col = [], UNAIDED[stats["index"]]
    ensure(0 <= stats["index"] < stats["count"], "column index")
    base, before = regression(baseline, x, y)
    fit, after = regression([*baseline, col], x, y)
    close(before-after, stats["gain"], "column gain")
    close(before-np.sum((value(fit, x)-y)**2), stats["encoded"], "quantized gain")
    return {"refit": base, "new": fit}


def short_fit(parts, x, y, logged):
    if not parts:
        ensure(logged is None, "no reusable fragment")
        return None
    options = []
    for i, node in enumerate(parts):
        p = value(node, x)
        norm = np.sum(p*p)
        coef = quant(np.sum(p*y)/norm) if norm > 1e-10 else 0
        candidate = (4, 0, node, coef)
        options.append((np.sum((value(candidate, x)-y)**2), i, candidate))
    loss, i, candidate = min(options)
    close(loss, logged["loss"], "fragment loss")
    ensure((i, candidate[-1]) == (logged["index"], logged["coef"]), "fragment identity")
    return candidate


def quotes(weights, models, utility, future):
    """Enumerate both outcomes. For two questions allow a different second
    setting, or stopping, after each first answer. All observed prices are one.
    """
    out = np.zeros(models.shape[1])
    for y in (-1, 1):
        post = weights*(1+y*models.T)/2
        mass = post.sum(axis=1)
        if utility is None:
            shift = (post @ models)/mass[:, None] - weights @ models
            out += 256*mass*np.mean(shift**2, axis=1)
        else:
            stop = (post @ utility).max(axis=1)
            if future is not None:
                two = sum((post[:, None, :]*((1+z*future.T)/2) @ utility).max(axis=-1)
                          for z in (-1, 1))
                stop = np.maximum(stop, two.max(axis=1)-mass)
            out += stop
    return out if utility is None else out - max(weights @ utility)


class Questions(Replay):
    def board(self, stage, part, node):
        key = stage, part, node
        if key not in self.cache:
            x = self.deck(stage, part)[0]
            self.cache[key] = value(node, x.reshape(-1, 40)).reshape(x.shape[:2])
        return self.cache[key]

    def ask(self, stage, mode, arm, part, record, menu, funds):
        legacy = arm in ("cover", "copyOld")
        priced = not legacy and (part == "confirm" or arm in ("pair", "single", "half"))
        half = part == "diagnose" and arm == "half"
        depth = 1 if part == "diagnose" and arm in ("single", "half") else 2
        options = {}
        for name, node in menu.items():
            if node not in options.values():
                options[name] = node
        extra = set(options) - {"keep", "reverse", "retire"}
        weights = np.array([1/len(extra) if priced and k in extra else 1. for k in options])
        weights /= sum(weights)
        moves = dict(options)
        if half:
            moves.update(half=(4, 0, menu["keep"], 512), oppHalf=(4, 0, menu["keep"], -512))
        ensure(list(record["weights"]) == list(options), "mistaken model or control")
        ensure(("depth" in record) == priced, "wrong pricing")
        tables = np.array([self.board(stage, part, a) for a in moves.values()])
        models = .8*tables[:len(options)]
        utility = None
        if priced:
            ensure(record["depth"] == depth and record["menu_only"] == (funds == 1),
                   "wrong depth or allowance")
            ref = models[:, 0, None, :]
            utility = 256*np.mean(ref**2 - (ref - tables[None, :, 0, :])**2, axis=2)
            if not funds:
                utility.fill(0)
            if funds == 1:
                funds -= 1
        paid = [(j, y) for j, _, y in record["steps"] if y]
        if paid:
            labels = self.readings(stage, part, mode, slots=[j for j, _ in paid])[1]
            ensure(labels.tolist() == [y for _, y in paid], "question label")
        for i, (pick, price, sign) in enumerate(record["steps"]):
            funds -= int(i % 8 == 0)
            ensure(funds >= 1, "unfunded question")
            future = None
            choices = 1 if arm == "blind" else 8
            if priced and depth == 2 and i % 2 == 0 and funds >= 2:
                future = models[:, i+1, :choices]
            bids = quotes(weights, models[:, i], utility, future)
            best = bids[:choices].max()
            ensure(0 <= pick < choices and abs(bids[pick]-best) <= 1e-10
                   and abs(bids[pick]-price) <= 5.1e-9, "inconsistent bid or setting")
            ensure(bool(sign) == (best > (1+1e-10 if priced else 1)), "price decision")
            if sign:
                funds -= 1
                weights *= 1 + sign*models[:, i, pick]
                weights /= np.sum(weights)
            self.counts["bids"] += 1
        for k, w in zip(options, weights, strict=True):
            close(w, record["weights"][k], "posterior")
        scores = record["weights"]
        if priced:
            scores = record["value"]
            ensure(list(moves) == list(scores), "wrong available actions")
            for k, v in zip(moves, weights @ utility, strict=True):
                close(v, scores[k], "delivery value")
        chosen = max(scores, key=scores.get)
        if priced:
            ensure(record["pick"] == chosen, "not the best delivery")
        self.counts["paid questions"] += len(paid)
        self.counts["posteriors"] += 1
        return (chosen, moves[chosen]), funds, bool(paid)

    def paid_letter(self, t, arm, mode):
        stage, log = t["stage"], t["inquiry"]
        floor = 304 if stage == "D" else 160
        funds = (2*min(t["start"])-S*floor)*2//(3*S)
        nodes = self.nodes[t["received"]]
        root = nodes[-1]
        menu = dict(keep=root, reverse=(4, 0, root, -S), retire=ZERO)
        first = log["diagnose"]
        result, funds, bought = self.ask(stage, mode, arm, "diagnose", first, menu, funds)
        reopen = arm in ("reuse", "blocked", "blind", "copyE")
        n = 0
        if bought and max(first["weights"][s] for s in ("keep", "reverse")) < .95:
            n = next((k for k in (64, 48, 32, 24) if k+k//8+28+int(reopen) <= funds), 0)
        ensure(n == len(log.get("study", "")) and bool(n) == ("confirm" in log), "study scope")
        if n:
            parts = [node for node in nodes[:-1] if node[0] in (0, 4)] if reopen else []
            magnitude = abs(self.board(stage, "study", root)[:n])
            if parts:
                focus = np.maximum.reduce([abs(self.board(stage, "study", h)[:n]) for h in parts])
                magnitude[1::2] = (focus - magnitude)[1::2]
            slots = list(map(int, log["study"]))
            if arm == "blind":
                ensure(slots == [0]*n, "blind study")
            else:
                ensure(np.all(magnitude[np.arange(n), slots] >= magnitude.max(axis=1)-1e-10),
                       "unjustified study setting")
            x, y, _ = self.readings(stage, "study", mode, slots=slots)
            ensure(log["observed"] == "".join("+" if s > 0 else "-" for s in y), "study label")
            menu.update(selected_fit(nodes, x, y, log["fit"]))
            ensure(("short" in log) == reopen, "fragment fee")
            if reopen:
                short = short_fit(parts, x, y, log["short"])
                if short is not None and arm != "blocked":
                    menu["part"] = short
            funds -= n + n//8 + 14 + int(reopen)
            confirmed, funds, changed = self.ask(stage, mode, arm, "confirm", log["confirm"],
                                                  menu, funds)
            if changed:
                result = confirmed
            self.counts["studies"] += 1
            self.counts["study labels"] += n
        name, node = result
        ensure(t["proposal"] == name, "wrong proposal")
        if stage == "E" and arm in ("copyE", "copyOld"):
            name, node = "forced", root
        ensure(t["action"] == name and self.nodes[t["letter"]][-1] == node,
               "not the selected letter")
        self.counts["D/E choices"] += 1

    def dormant_receipts(self, original):
        paths = self.row["dormant"].get("trials", {})
        for key, (e, f) in paths.items():
            mode, arm = key.split("/")
            x, y, _ = self.readings("E", "select", mode, slots=[0]*34)
            ensure(e["observed"] == "".join("+" if s > 0 else "-" for s in y), "dormant labels")
            menu = dict(retire=ZERO, **selected_fit([], x[:20], y[:20], e["stats"]))
            received = self.nodes[e["received"]][-1]
            if arm != "delete":
                ensure(received[:2] == (4, 0) and received[3:] == (0,), "active enclosure")
                menu.update(reuse=received[2], reverse=(4, 0, received[2], -S))
            else:
                ensure(received == ZERO, "undeleted term")
            losses = e["stats"]["errors"]
            for name, node in menu.items():
                close(np.sum((value(node, x[20:])-y[20:])**2), losses[name], "recall loss")
            chosen = min(menu, key=losses.get)
            ensure(e["action"] == chosen and menu[chosen] == self.nodes[e["letter"]][-1],
                   "dormant delivery")
            self.use(e, mode, "cover", original, 0, False)
            self.review(f, mode, False)
            self.use(f, mode, "cover", original, 0, False)
            self.counts["dormant continuations"] += 1

    def run(self):
        self.early.run()
        if not self.row["trials"]:
            return
        self.cache = {}
        self.nodes = [terms(word) for word in self.words]
        original = self.row["assembly"]["learn"]["letter"]
        for key, trial in self.row["trials"].items():
            _, end, _ = key.split("/")
            arm, steps = trial["route"], trial["steps"]
            for t in steps:
                try:
                    stage = t["stage"]
                    mode = "split" if stage == "D" and end in ("twice", "after") else end
                    ref = steps[0]["letter"] if mode == "twice" else original
                    if stage == "D" and arm == "repeat":
                        self.early.paid_probes(t, mode, arm, 1)
                    elif stage == "F" or arm == "repeat":
                        self.review(t, mode, False)
                    else:
                        self.paid_letter(t, arm, mode)
                    self.use(t, mode, arm, ref, 0, False)
                except Exception as exc:
                    raise ValueError(f"{key} {stage}: {exc}") from exc
        self.dormant_receipts(original)
        self.world.deck.cache_clear()


def main():
    with gzip.open(HERE/"ledger.jsonl.gz", "rt", encoding="utf8") as source:
        rows = list(map(json.loads, source))
    expected = json.loads((HERE/"score.json").read_text(encoding="utf8"))
    ensure(decide.summarize(rows) == expected, "published verdict mismatch")
    counts = Counter()
    for row in rows:
        try:
            Questions(row, counts).run()
        except Exception as exc:
            raise ValueError(f"seed {row['seed']}: {exc}") from exc
    print("Checked", len(rows), "seeds")
    print(json.dumps(counts, sort_keys=True))


if __name__ == "__main__":
    main()
