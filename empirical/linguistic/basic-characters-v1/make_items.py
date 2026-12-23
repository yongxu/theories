"""Build items.json and prompt.txt from round 1. Run once, before anyone answers."""
import json, sys
from math import gcd
from pathlib import Path
HERE = Path(__file__).resolve().parent
r = json.loads((HERE / "round1.json").read_text())
CHARS = "生存失复传起续止断"
SPLIT = {"了起"}  # the tail of 了不起, not a word
def listed(k): return {c["char"]: [w for w in dict.fromkeys(c["words"]) if len(w) == 2 and c["char"] in w] for c in r[k]}
a, b = listed("listA"), listed("listB")
fresh = {}
for c in CHARS:
    pool = [w for w in a[c] if w in b[c]] + [w for w in a[c] + b[c] if (w in a[c]) != (w in b[c])]
    ok = [w for w in dict.fromkeys(pool) if w not in r["detail"] and w not in SPLIT and sum(x in CHARS for x in w) == 1]
    fresh[c] = ok[:14]
again = {c: [w for w in r["pick"][c] if {"gone", "stay"} & set(r["detail"][w]["rules"])] for c in "失止断存续"}
words = [w for g in (fresh, again) for c in g for w in g[c]]
assert len(words) == len(set(words)), "duplicate"
n, s = len(words), 61
while gcd(s, n) != 1: s += 1
order = [words[(k * s + 7) % n] for k in range(n)]
(HERE / "items.json").write_text(json.dumps({"fresh": fresh, "again": again, "order": order}, ensure_ascii=False, indent=1) + "\n")
(HERE / "prompt.txt").write_text((HERE / "questionnaire.txt").read_text() + f"共 {n} 个，每个都答，word 照抄：\n" + "、".join(order) + "\n")
print(n, {c: len(v) for c, v in fresh.items()}, {c: len(v) for c, v in again.items()})
