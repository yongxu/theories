#!/usr/bin/env python3
"""Mechanical connectivity analysis of the Dao declaration graph (depgraph.tsv)."""
import collections, json, re, sys

S = ""  # run from the directory holding depgraph.tsv and pillar_index.txt
rows = {}
for line in open(S + "depgraph.tsv"):
    p = line.rstrip("\n").split("\t")
    if len(p) < 9:
        p += [""] * (9 - len(p))
    name, mod, kind, l0, l1, td, vd, depth, ext = p[:9]
    rows[name] = dict(mod=mod, kind=kind, l0=int(l0), l1=int(l1),
                      td=[x for x in td.split(",") if x], vd=[x for x in vd.split(",") if x],
                      ext=int(ext or 0))

AUX = re.compile(r"(^|\.)(_[A-Za-z_0-9]*|match_\d+|proof_\d+|eq_\d+|eq_def|sizeOf_spec|injEq|inj|noConfusion|noConfusionType|rec|recOn|casesOn|brecOn|below|binductionOn|ibelow|sizeOf|ctorIdx|toCtorIdx|ofNat|elim|ctorElim|ctorElimType|induct|induct_unfolding|fun_cases|fun_cases_unfolding|mutual_induct|unfold|ndrec|ndrecOn)($|\.)")

def is_primary(n):
    r = rows[n]
    if r["mod"].startswith("Dao.Core.Meta"):
        return False
    if r["kind"] not in ("thm", "def", "ind", "opaque"):
        return False
    if r["l0"] == 0:
        return False
    if AUX.search(n):
        return False
    if "inst" in n.split(".")[-1][:4] and r["kind"] == "def" and n.split(".")[-1].startswith("inst"):
        return True
    return True

primary = {n for n in rows if is_primary(n)}

def parent(n):
    if n in primary:
        return n
    parts = n.split(".")
    for k in range(len(parts) - 1, 0, -1):
        c = ".".join(parts[:k])
        if c in primary:
            return c
    return None

par = {n: parent(n) for n in rows}
# fold edges
T = collections.defaultdict(set)   # statement deps
V = collections.defaultdict(set)   # proof/value deps
for n, r in rows.items():
    p = par[n]
    if p is None:
        continue
    for d in r["td"]:
        q = par.get(d)
        if q and q != p:
            (T if n == p else V)[p].add(q)
    for d in r["vd"]:
        q = par.get(d)
        if q and q != p:
            V[p].add(q)
for p in primary:
    V[p] -= T[p]
    T[p]; V[p]
ALL = {p: T[p] | V[p] for p in primary}
REV = collections.defaultdict(set)
for p, ds in ALL.items():
    for d in ds:
        REV[d].add(p)

def short(m):
    return m.replace("Dao.", "")
def rank(m):
    return {"Core": 0, "Analysis": 1, "Learning": 2, "Alignment": 3}.get(m.split(".")[1], 9)
mods = sorted({rows[p]["mod"] for p in primary}, key=lambda m: (rank(m), m))
is_thm = lambda p: rows[p]["kind"] == "thm"
# Prop-valued defs are 'def' kind; theorems are 'thm'.
out = {}
print("== totals ==")
nt = sum(1 for p in primary if is_thm(p)); nd = len(primary) - nt
print(f"primary decls {len(primary)}: theorems {nt}, defs/structures {nd}")

print("\n== per module ==")
print("module\tthm\tdef\tthm_use_no_Dao_thm\tthm_unused_anywhere\tisolated(both)\tthm_used_other_module\tdead_defs")
tot = collections.Counter()
permod = {}
for m in mods:
    P = [p for p in primary if rows[p]["mod"] == m]
    th = [p for p in P if is_thm(p)]
    df = [p for p in P if not is_thm(p)]
    no_thm_dep = [p for p in th if not any(is_thm(d) for d in V[p])]
    unused = [p for p in th if not REV[p]]
    iso = [p for p in th if p in set(no_thm_dep) and not REV[p]]
    used_other = [p for p in th if any(rows[u]["mod"] != m for u in REV[p])]
    dead = [p for p in df if not REV[p]]
    permod[m] = dict(th=len(th), df=len(df), no=len(no_thm_dep), unused=len(unused), iso=len(iso), xo=len(used_other), dead=len(dead), dead_names=dead, iso_names=iso)
    print(f"{short(m)}\t{len(th)}\t{len(df)}\t{len(no_thm_dep)}\t{len(unused)}\t{len(iso)}\t{len(used_other)}\t{len(dead)}")
    for k, v in (("th", len(th)), ("df", len(df)), ("no", len(no_thm_dep)), ("unused", len(unused)), ("iso", len(iso)), ("xo", len(used_other)), ("dead", len(dead))):
        tot[k] += v
print("TOTAL\t" + "\t".join(str(tot[k]) for k in ("th", "df", "no", "unused", "iso", "xo", "dead")))

print("\n== module -> module use (decl pairs): stmt-def / proof-thm / proof-def ==")
MM = collections.defaultdict(lambda: [0, 0, 0])
for p in primary:
    a = rows[p]["mod"]
    for d in T[p]:
        b = rows[d]["mod"]
        if a != b:
            MM[(a, b)][0] += 1
    for d in V[p]:
        b = rows[d]["mod"]
        if a != b:
            MM[(a, b)][1 if is_thm(d) else 2] += 1
imports = {}
import subprocess, glob, os
for f in glob.glob("../../../../formal/Dao/*/*.lean"):
    m = "Dao." + os.path.relpath(f, "../../../../formal/Dao")[:-5].replace("/", ".")
    imports[m] = [l.split()[1] for l in open(f) if l.startswith("import Dao.")]
unused_imports = []
thm_free_imports = []
for m in mods:
    for b in imports.get(m, []):
        if b.endswith(".Meta"):
            continue
        s = MM.get((m, b), [0, 0, 0])
        if sum(s) == 0:
            unused_imports.append((m, b))
        elif s[1] == 0:
            thm_free_imports.append((m, b, s))
for (a, b), s in sorted(MM.items(), key=lambda kv: (rank(kv[0][0]), kv[0][0], kv[0][1])):
    print(f"{short(a)} -> {short(b)}\t{s[0]}/{s[1]}/{s[2]}")
print("\n== imports with ZERO declaration-level use ==")
for a, b in unused_imports:
    print(f"{short(a)} imports {short(b)}")
print(f"count {len(unused_imports)} of {sum(len([b for b in v if not b.endswith('.Meta')]) for v in imports.values())} non-Meta imports")
print("\n== imports used only through definitions (no theorem of the import is applied) ==")
for a, b, s in thm_free_imports:
    print(f"{short(a)} imports {short(b)}\tstmt-def {s[0]} proof-def {s[2]}")

# transitive closure helpers
sys.setrecursionlimit(100000)
memo = {}
def closure(p):
    if p in memo:
        return memo[p]
    seen = set(); stack = [p]
    while stack:
        x = stack.pop()
        for d in ALL.get(x, ()):
            if d not in seen:
                seen.add(d); stack.append(d)
    memo[p] = seen
    return seen

print("\n== vertical descent: share of theorems in each upper module whose proof (transitively) rests on ... ==")
print("module\tthms\tany_Core_def\tany_Core_thm\tany_lower_rank_thm\tnone(no Dao thm outside own module)")
for m in mods:
    if rank(m) == 0:
        continue
    th = [p for p in primary if rows[p]["mod"] == m and is_thm(p)]
    cd = ct = lt = none = 0
    for p in th:
        c = closure(p)
        if any(rank(rows[d]["mod"]) == 0 for d in c): cd += 1
        if any(rank(rows[d]["mod"]) == 0 and is_thm(d) for d in c): ct += 1
        if any(rank(rows[d]["mod"]) < rank(m) and is_thm(d) for d in c): lt += 1
        if not any(rows[d]["mod"] != m and is_thm(d) for d in c): none += 1
    print(f"{short(m)}\t{len(th)}\t{cd}\t{ct}\t{lt}\t{none}")

print("\n== Core modules: theorems used from outside Core (by rank>=1), and Core->Core ==")
for m in mods:
    if rank(m) != 0:
        continue
    th = [p for p in primary if rows[p]["mod"] == m and is_thm(p)]
    df = [p for p in primary if rows[p]["mod"] == m and not is_thm(p)]
    up_t = [p for p in th if any(rank(rows[u]["mod"]) > 0 for u in REV[p])]
    up_d = [p for p in df if any(rank(rows[u]["mod"]) > 0 for u in REV[p])]
    cc_t = [p for p in th if any(rows[u]["mod"] != m and rank(rows[u]["mod"]) == 0 for u in REV[p])]
    cc_d = [p for p in df if any(rows[u]["mod"] != m and rank(rows[u]["mod"]) == 0 for u in REV[p])]
    print(f"{short(m)}\tthm {len(th)}: used by upper ranks {len(up_t)}, by other Core {len(cc_t)}\tdef {len(df)}: upper {len(up_d)}, other Core {len(cc_d)}")

print("\n== hub declarations: used by most distinct modules (outside own) ==")
hub = []
for p in primary:
    ms = {rows[u]["mod"] for u in REV[p]} - {rows[p]["mod"]}
    if len(ms) >= 4:
        hub.append((len(ms), len(REV[p]), p, rows[p]["kind"]))
for h in sorted(hub, reverse=True)[:45]:
    print(f"{h[0]} modules\t{h[1]} users\t{h[3]}\t{h[2]}")

# refines / pillars
pill = []; refs = []
sec = None
for line in open(S + "pillar_index.txt"):
    line = line.strip()
    if line == "[pillar]": sec = "p"; continue
    if line == "[refines]": sec = "r"; continue
    if sec == "p" and line:
        a = line.split(); pill.append((a[0], a[1], a[2]))
    if sec == "r" and "->" in line:
        a, b = [x.strip() for x in line.split("->")]
        refs.append((a, b))
print(f"\n== pillars: {len(pill)} entries; refines links: {len(refs)} ==")
c = collections.Counter((p, r) for p, r, _ in pill); print(dict(c))
cm = collections.Counter(short(rows[n]["mod"]).split(".")[0] for _, _, n in pill if n in rows); print("by rank", dict(cm))
print("\n-- refines links: does the declaration's proof/statement reach the target? --")
kinds = collections.Counter(); nominal = []
for a, b in refs:
    if a not in rows or b not in rows:
        kinds["missing"] += 1; continue
    pa, pb = par[a], par[b]
    direct = pb in ALL.get(pa, ())
    trans = pb in closure(pa)
    shared = (closure(pa) & (closure(pb) | {pb}))
    shared_defs = {d for d in (T.get(pa, set())) & (T.get(pb, set()))}
    if direct: k = "direct use of target"
    elif trans: k = "transitive use of target"
    elif shared_defs: k = "no use; statements share a Dao definition"
    elif shared: k = "no use; share something deeper only"
    else: k = "no use; nothing shared"
    kinds[k] += 1
    if not trans:
        nominal.append((a, b, k, sorted(shared_defs)[:4]))
for k, v in kinds.most_common():
    print(f"{v}\t{k}")
print("\n-- refines links whose declaration never uses the target --")
for a, b, k, sd in nominal:
    print(f"{a.replace('Dao.','')} -> {b.replace('Dao.','')}\t[{k}]\t{','.join(x.replace('Dao.','') for x in sd)}")

print("\n== pillar theorems: Dao theorems applied in proof (direct), users downstream ==")
pz = []
for P, role, n in pill:
    if n not in rows: continue
    p = par[n]
    dt = [d for d in V[p] if is_thm(d)]
    dx = [d for d in dt if rows[d]["mod"] != rows[p]["mod"]]
    pz.append((P, role, n.replace("Dao.", ""), len(dt), len(dx), len(REV[p]), rows[p]["l1"] - rows[p]["l0"] + 1, rows[p]["ext"]))
print("pillar thms using NO Dao theorem in proof:", sum(1 for x in pz if x[3] == 0), "of", len(pz))
print("pillar thms using a theorem from another module:", sum(1 for x in pz if x[4] > 0), "of", len(pz))
print("pillar thms used by any later declaration:", sum(1 for x in pz if x[5] > 0), "of", len(pz))
json.dump(dict(pz=pz, permod=permod, nominal=nominal, unused_imports=unused_imports), open(S + "analysis.json", "w"), ensure_ascii=False, indent=1)

# weakly connected components over theorem+def graph, ignoring hub-only links through Arithmetic
print("\n== weakly connected components of the declaration graph ==")
adj = collections.defaultdict(set)
for p, ds in ALL.items():
    for d in ds:
        adj[p].add(d); adj[d].add(p)
seen = set(); comps = []
for p in primary:
    if p in seen: continue
    comp = set(); st = [p]
    while st:
        x = st.pop()
        if x in comp: continue
        comp.add(x); st.extend(adj[x] - comp)
    seen |= comp; comps.append(comp)
comps.sort(key=len, reverse=True)
print("components:", len(comps), "largest:", [len(c) for c in comps[:6]], "singletons:", sum(1 for c in comps if len(c) == 1))
small = collections.Counter()
for c in comps[1:]:
    for p in c:
        small[short(rows[p]["mod"])] += 1
print("declarations outside the giant component, by module:", dict(small.most_common()))

# theorem-only graph components (theorem applies theorem)
adjt = collections.defaultdict(set)
ths = [p for p in primary if is_thm(p)]
for p in ths:
    for d in V[p]:
        if is_thm(d):
            adjt[p].add(d); adjt[d].add(p)
seen = set(); compt = []
for p in ths:
    if p in seen: continue
    comp = set(); st = [p]
    while st:
        x = st.pop()
        if x in comp: continue
        comp.add(x); st.extend(adjt[x] - comp)
    seen |= comp; compt.append(comp)
compt.sort(key=len, reverse=True)
print("theorem-applies-theorem graph: components", len(compt), "largest", [len(c) for c in compt[:8]], "singletons", sum(1 for c in compt if len(c) == 1))
big = compt[0]
print("giant theorem component by rank:", dict(collections.Counter(short(rows[p]['mod']).split('.')[0] for p in big)))
# how many theorem components span more than one module / rank
span_mod = sum(1 for c in compt if len({rows[p]['mod'] for p in c}) > 1)
span_rank = sum(1 for c in compt if len({rank(rows[p]['mod']) for p in c}) > 1)
print("theorem components spanning >1 module:", span_mod, "; spanning >1 rank:", span_rank)
# cross-module theorem application edges
xe = collections.Counter()
for p in ths:
    for d in V[p]:
        if is_thm(d) and rows[d]["mod"] != rows[p]["mod"]:
            xe[(rank(rows[p]["mod"]), rank(rows[d]["mod"]))] += 1
print("cross-module theorem applications by (user rank, used rank):", dict(sorted(xe.items())))
intra = sum(1 for p in ths for d in V[p] if is_thm(d) and rows[d]["mod"] == rows[p]["mod"])
print("intra-module theorem applications:", intra)
