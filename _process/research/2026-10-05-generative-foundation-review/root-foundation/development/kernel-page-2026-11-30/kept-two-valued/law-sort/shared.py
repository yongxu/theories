"""What the thirteen laws share by proof, from uses.tsv (one theorem per law: the proposal's first-named).

usage: python3 shared.py uses.tsv
A law's closure is every package constant its statement and proof pass through (theorems and
definitions). Prints: the package constants in most closures; which closures hold the reach law
and the grammar's notions; the pairs of laws whose closures share nothing.
"""
import sys, collections, itertools
rows = collections.OrderedDict()
for line in open(sys.argv[1], encoding="utf-8"):
    p = line.rstrip("\n").split("\t")
    if len(p) == 4:
        p.append("")
    if len(p) < 5:
        continue
    rows.setdefault(p[1], {})[p[3]] = set(p[4].split())
MAIN = ["kept-along-reach", "greatest-kept-region", "balance-over-stretch", "descent",
        "drawdown-of-a-family", "judge(agree-refutes)", "alike-off-closure", "lock", "firewall",
        "diagonal", "pigeonhole(revisits)", "turning-too-late", "composition(lax)"]
P = {k: rows[k]["PROJ"] for k in MAIN}
count = collections.Counter(c for k in MAIN for c in P[k])
print("package constants in the closures of 4 or more of the 13 laws:")
for c, n in count.most_common():
    if n >= 4:
        print(f"  {n:2d}  {c}")
print()
for key in ["Becoming.«际»", "Becoming.«闭»", "Becoming.«所闭»", "Becoming.Kernel.Modal.Closed",
            "Becoming.«闭之及»", "Becoming.Invariant.reach"]:
    print(f"{key:32s}", [k for k in MAIN if key in P[k]])
print()
pairs = list(itertools.combinations(MAIN, 2))
none = [(a, b) for a, b in pairs if not (P[a] & P[b])]
print(f"pairs of laws: {len(pairs)}; sharing no package constant: {len(none)}")
for a, b in pairs:
    if P[a] & P[b]:
        print("  share:", a, "|", b, "|", len(P[a] & P[b]))
