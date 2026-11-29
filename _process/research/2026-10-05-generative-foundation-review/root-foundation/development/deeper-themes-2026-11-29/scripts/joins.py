"""Record pairs in each deeper theme whose declarations call each other by proof term.
Usage: python3 -I joins.py <repo root>"""
import json, sys, glob, os, re, itertools
root = sys.argv[1]
rec_dir = os.path.join(root, "theories/becoming/results/records")
THEMES = {
 "ending": "a-whole-carried-by-lasting-parts a-whole-of-every-part whole-persists-through-generation ceasing-needs-arising coming-and-ceasing-keep-pace unceasing-generation-needs-renewal whole-drawing-beyond-renewal-ends reserve-defers-ending succession-on-a-funded-carrier ending-laws-as-regimes-on-a-lineage reach-past-ones-own-end dormancy-over-a-stretch reserved-shutdown-during-recovery what-holding-for-a-reading-is-worth when-holding-for-a-reading-stands-above-a-route when-no-route-stands-above-a-revision when-complying-when-read-is-best returning-novelty-forgetting-on-levels more-needs-renewers generation-is-replenishment",
 "flourishing": "widening-as-what-every-positive-weighting-ranks eventual-widening what-keeping-widening-needs own-widening-within-the-margin keeping-widening-is-generation-losing-nothing where-the-possible-grows where-novelty-gain-comes-from positive-ground-open-futures what-a-course-keeps-reachable continued-change-needs-openness non-possessive-generative-coupling-and-love-field what-a-course-chosen-through-its-model-does-not-test experiment-needs-return a-narrowing-above-its-widening comparison-by-widening a-need-with-a-cap the-boundary-of-enough-under-undetermined-laws significance-retained-within-margin",
 "practical": "the-move-alone-underdetermines readings-a-response-needs same-carrier-need-not-fix-the-response when-to-inquire-and-when-to-respond what-seeking-cannot-separate adaptive-closure-cannot-resolve learning-through-a-map-is-tracking-in-the-limit what-a-finite-history-refutes what-a-finite-stretch-verifies finite-fallible-inquiry-necessity two-sided-regulation-and-late-reading regulation-from-one-side-and-locally requirement-is-the-weakest-sound-reading self-reference-does-not-certify-itself how-fast-a-rule-may-change the-gap-for-ones-own-act selection-right-exactly-where-read wisdom-root-without-axiom",
}
uses = {}
for f in glob.glob(os.path.join(root, "theories/becoming/results/atlas/proof-uses/*.jsonl")):
    for line in open(f):
        d = json.loads(line); uses[d["name"]] = set(d["uses"])
tok = re.compile(r"[A-Z][A-Za-z0-9_']*(?:\.[A-Za-z0-9_'«»]+)+")
def decls(rid):
    d = json.load(open(os.path.join(rec_dir, rid + ".json")))
    s = set()
    for law in d.get("laws", []):
        txt = json.dumps(law)
        s |= {t for t in tok.findall(txt) if t in uses}
    for b in d.get("proof_bindings", []) or []:
        s |= {t for t in tok.findall(json.dumps(b)) if t in uses}
    return s
owner = {}
all_themes = {}
for th, ids in THEMES.items():
    for rid in ids.split():
        ds = decls(rid); all_themes[rid] = (th, ds)
        for x in ds: owner.setdefault(x, set()).add(rid)
print("record\ttheme\tdecls")
for rid,(th,ds) in all_themes.items(): print(f"{rid}\t{th}\t{len(ds)}")
pairs = set()
for rid,(th,ds) in all_themes.items():
    for x in ds:
        for y in uses.get(x, ()):
            for r2 in owner.get(y, ()):
                if r2 != rid: pairs.add((rid, r2))
print("\nJOINED PAIRS (caller -> callee):")
for a,b in sorted(pairs): print(f"{all_themes[a][0]}:{a} -> {all_themes[b][0]}:{b}")
