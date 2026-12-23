"""Score the frozen predictions. Two of three readers must meet a condition for a word to count."""
import json
from pathlib import Path
HERE = Path(__file__).resolve().parent
RULE = {
    "arise": lambda a: a["before"] == "不在" and a["after"] == "在" and a["gap"] == "否",
    "stay": lambda a: a["before"] == "在" and a["after"] == "在" and a["gap"] == "否",
    "gone": lambda a: a["before"] == "在" and a["after"] == "不在",
    "back": lambda a: a["gap"] == "是" and a["after"] == "在",
    "pass": lambda a: a["moved"] == "是" and a["after"] == "在",
}
PREDICT = dict(生="arise", 存="stay", 失="gone", 复="back", 传="pass", 起="arise", 续="stay", 止="gone", 断="gone")
KIND = dict(失="甲", 止="乙", 断="丙", 存="甲", 续="乙丙")
READERS = ("astra", "sol", "sonnet")

def main():
    items = json.loads((HERE / "items.json").read_text())
    ans = {r: {x["word"]: x for x in json.loads((HERE / "answers" / f"{r}.json").read_text())["items"]} for r in READERS}
    for r in READERS:
        missing = [w for w in items["order"] if w not in ans[r]]
        if missing: raise SystemExit(f"{r} left out {missing}")
    votes = lambda w, f: sum(bool(f(ans[r][w])) for r in READERS)
    out = {"fresh": {}, "kinds": {}, "each_reader": {}, "giver": {}}
    for c, ws in items["fresh"].items():
        out["fresh"][c] = {"n": len(ws), "predict": PREDICT[c], **{k: sum(votes(w, f) >= 2 for w in ws) for k, f in RULE.items()},
                           "missed": [w for w in ws if votes(w, RULE[PREDICT[c]]) < 2]}
        out["each_reader"][c] = {r: sum(bool(RULE[PREDICT[c]](ans[r][w])) for w in ws) for r in READERS}
    for group in ("失止断", "存续"):
        for c in group:
            hit = [w for w in items["fresh"][c] + items["again"][c] if votes(w, RULE[PREDICT[c]]) >= 2]
            out["kinds"][c] = {"n": len(hit), "own": sum(votes(w, lambda a: a["kind"] in KIND[c]) >= 2 for w in hit),
                               **{k: [w for w in hit if votes(w, lambda a: a["kind"] == k) >= 2] for k in "甲乙丙丁"}}
    for w in items["fresh"]["传"]:
        if votes(w, RULE["pass"]) >= 2: out["giver"][w] = [ans[r][w]["giver"] for r in READERS] + [ans["astra"][w]["thing"]]
    verdict = {c: {"covers": 2 * v[PREDICT[c]] > v["n"]} for c, v in out["fresh"].items()}
    for group in ("失止断", "存续"):
        for c in group:
            k = out["kinds"]
            own = k[c]["n"] > 0 and 3 * k[c]["own"] >= 2 * k[c]["n"]
            other = all(3 * sum(len(k[d][x]) for x in KIND[c]) <= k[d]["n"] for d in group if d != c)
            verdict[c]["told_apart"] = own and other
    out["verdict"] = verdict
    print(json.dumps(out, ensure_ascii=False, indent=1))

if __name__ == "__main__":
    main()
