#!/usr/bin/env python3
"""Mechanical layer of the Rank 1-3 classification. Run from the directory holding depgraph.tsv (written by depgraph_with_private.lean); writes rank13.json there."""
import collections, glob, json, os, re, sys

import pathlib
REPO = str(pathlib.Path(__file__).resolve().parents[4])
sys.path.insert(0, ".")
rows = {}
for line in open("depgraph.tsv"):
    p = line.rstrip("\n").split("\t")
    p += [""] * (9 - len(p))
    name, mod, kind, l0, l1, td, vd, depth, ext = p[:9]
    rows[name] = dict(mod=mod, kind=kind, l0=int(l0 or 0), l1=int(l1 or 0),
                      td=[x for x in td.split(",") if x], vd=[x for x in vd.split(",") if x])

AUX = re.compile(r"(^|\.)(_[A-Za-z_0-9]*|match_\d+|proof_\d+|eq_\d+|eq_def|sizeOf_spec|injEq|inj|noConfusion|noConfusionType|rec|recOn|casesOn|brecOn|below|binductionOn|ibelow|sizeOf|ctorIdx|toCtorIdx|ofNat|elim|ctorElim|ctorElimType|induct|induct_unfolding|fun_cases|fun_cases_unfolding|mutual_induct|unfold|ndrec|ndrecOn)($|\.)")
def is_primary(n):
    r = rows[n]
    return (not r["mod"].startswith("Dao.Core.Meta") and r["kind"] in ("thm", "def", "ind", "opaque")
            and r["l0"] != 0 and not AUX.search(n))
primary = {n for n in rows if is_primary(n)}
def parent(n):
    if n in primary: return n
    parts = n.split(".")
    for k in range(len(parts) - 1, 0, -1):
        c = ".".join(parts[:k])
        if c in primary: return c
par = {n: parent(n) for n in rows}
T = collections.defaultdict(set); V = collections.defaultdict(set)
for n, r in rows.items():
    p = par[n]
    if p is None: continue
    for d in r["td"]:
        q = par.get(d)
        if q and q != p: (T if n == p else V)[p].add(q)
    for d in r["vd"]:
        q = par.get(d)
        if q and q != p: V[p].add(q)

def rank(n):
    return {"Core": 0, "Analysis": 1, "Learning": 2, "Alignment": 3}.get(rows[n]["mod"].split(".")[1], 9)
is_thm = lambda n: rows[n]["kind"] == "thm"
HELPER_MODS = ("Dao.Core.Arithmetic", "Dao.Core.Meta")
core_thm = lambda d: rank(d) == 0 and is_thm(d) and not rows[d]["mod"].startswith(HELPER_MODS)
private_names = set()
for f in glob.glob(f"{REPO}/formal/Dao/*/*.lean"):
    for m in re.finditer(r"^\s*private\s+(?:theorem|lemma|def)\s+([\w.']+)", open(f).read(), re.M):
        private_names.add(m.group(1).split(".")[-1])
# RelationalGenesis / CoAlignment / Refinement are zero-axiom but still rank 2/3 by namespace.

# transitive Core theorems reached through the proof, following only upper-rank nodes
memo = {}
def reach_core(n, stack=()):
    if n in memo: return memo[n]
    out = set()
    for d in V[n] | T[n]:
        if rank(d) == 0:
            if core_thm(d): out.add(d)
        elif d not in stack and rank(d) in (1, 2, 3):
            out |= reach_core(d, stack + (n,))
    memo[n] = out
    return out

# tags from source
tags = {}
for f in glob.glob(f"{REPO}/formal/Dao/{{Analysis,Learning,Alignment}}/*.lean".replace("{Analysis,Learning,Alignment}", "*")):
    if "/Core/" in f or "/Test/" in f: continue
    txt = open(f).read()
    for m in re.finditer(r"@\[([^\]]*)\]\s*(?:/--.*?-/\s*)?(?:private |protected |noncomputable )*theorem\s+([\w.']+)", txt, re.S):
        attrs, nm = m.group(1), m.group(2)
        pil = re.findall(r"pillar\s+(P\d)\s+(\w+)", attrs)
        ref = re.findall(r"refines\s+([\w.']+)", attrs)
        tags.setdefault(nm.split(".")[-1], []).append((pil, ref))

reg = json.load(open(f"{REPO}/wen/spec/lean_anchor_registry.json"))["anchors"]
reg_names = {a.get("lean_name", "").split(".")[-1] for a in reg}
cite_names = set()
for p in glob.glob(f"{REPO}/docs/papers/*/citations.json"):
    for a in json.load(open(p)).get("lean_anchors", []):
        cite_names.add(a.get("decl", "").split(".")[-1])
readme = open(f"{REPO}/formal/README.md").read()

BOUNDARY = re.compile(r"soundPrefixMonitorPassesBad|ParamIndep\.|notEntails|cannotEntail|PrefixNeverCertifies")
out = []
for n in sorted(primary, key=lambda n: (rank(n), rows[n]["mod"], rows[n]["l0"])):
    if rank(n) not in (1, 2, 3) or not is_thm(n) or n.split(".")[-1] in private_names: continue
    s = n.split(".")[-1]
    tg = tags.get(s, [])
    pil = sorted({f"{a}:{b}" for t in tg for a, b in t[0]})
    ref = sorted({r for t in tg for r in t[1]})
    anch = [k for k, ok in (("reg", s in reg_names), ("cite", s in cite_names), ("readme", f"`{s}`" in readme or f"[`{s}`]" in readme)) if ok]
    tcore = sorted(d for d in T[n] if rank(d) == 0 and not rows[d]["mod"].startswith(HELPER_MODS))
    vcore_thm = sorted(d for d in V[n] if core_thm(d) and not BOUNDARY.search(d))
    rc = reach_core(n)
    rc_nonb = sorted(d for d in rc if not BOUNDARY.search(d))
    # does the proof path reach the refines target?
    ref_ok = []
    for r in ref:
        full = [k for k in primary if k.endswith("." + r.split(".")[-1]) or k == r]
        hit = any(k in rc or k in V[n] or k in T[n] for k in full)
        if not hit:
            # also allow upper-rank refines targets reached transitively
            seen, stack = set(), [n]
            while stack:
                x = stack.pop()
                for d in V[x] | T[x]:
                    if d in full: hit = True
                    if d not in seen and rank(d) in (0, 1, 2, 3):
                        seen.add(d); stack.append(d)
        ref_ok.append(f"{r.split('.')[-1]}={'path' if hit else 'NOPATH'}")
    public = bool(pil or ref or anch)
    if rc and not rc_nonb: mech = "MB"       # only boundary theorems
    elif tcore and vcore_thm: mech = "M1"      # statement speaks Core, proof uses Core theorem directly
    elif rc_nonb and tcore: mech = "M1t"     # via other upper-rank theorems
    elif rc_nonb: mech = "M2"                # proof reaches Core but statement has no Core notion
    elif tcore: mech = "M3"                  # statement mentions Core, proof reaches no Core theorem
    else: mech = "M0"                        # no Core at all
    out.append(dict(name=n, mod=rows[n]["mod"].replace("Dao.", ""), line=rows[n]["l0"], end=rows[n]["l1"],
                    public=public, pillar=pil, refines=ref_ok, anchored=anch, mech=mech,
                    tcore=[d.replace("Dao.Core.", "") for d in tcore],
                    vcore=[d.replace("Dao.Core.", "") for d in vcore_thm],
                    reach=[d.replace("Dao.Core.", "") for d in sorted(rc)][:12]))
json.dump(out, open("rank13.json", "w"), ensure_ascii=False, indent=1)
c = collections.Counter((o["mod"].split(".")[0], o["public"], o["mech"]) for o in out)
for r in ("Analysis", "Learning", "Alignment"):
    tot = [o for o in out if o["mod"].startswith(r)]
    pub = [o for o in tot if o["public"]]
    print(r, "theorems", len(tot), "public", len(pub),
          "public by mech", dict(collections.Counter(o["mech"] for o in pub)),
          "all by mech", dict(collections.Counter(o["mech"] for o in tot)))
nop = [o for o in out if any("NOPATH" in x for x in o["refines"])]
print("refines without path:", len(nop), "of", sum(1 for o in out if o["refines"]))
