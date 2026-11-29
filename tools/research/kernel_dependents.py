#!/usr/bin/env python3
"""Count what depends on the kernel, from the proof-use print (AI-written, 29 November 2026).

usage: python3 -B kernel_dependents.py [PROOF_USES_DIR] > report.json

Reads theories/becoming/results/atlas/proof-uses/*.jsonl (one line a theorem, with the theorems
its proof term names). For every theorem declared in a Becoming.Kernel.* module it follows the
callers transitively and counts the modules outside Becoming.Kernel.* that depend on it. A use of
a definition is not in the print, so a module that only uses a kernel type shows no edge.
"""
import collections, glob, json, os, sys

def main():
    root = sys.argv[1] if len(sys.argv) > 1 else "theories/becoming/results/atlas/proof-uses"
    thm_mod, uses = {}, {}
    for f in sorted(glob.glob(os.path.join(root, "*.jsonl"))):
        mod = os.path.basename(f)[:-6]
        for line in open(f, encoding="utf-8"):
            r = json.loads(line)
            thm_mod[r["name"]] = mod
            uses[r["name"]] = r["uses"]
    callers = collections.defaultdict(set)
    for t, us in uses.items():
        for u in us:
            callers[u].add(t)

    def dependents(t):
        seen, stack = set(), [t]
        while stack:
            for c in callers[stack.pop()]:
                if c not in seen:
                    seen.add(c)
                    stack.append(c)
        return seen

    is_kernel = lambda m: m.startswith("Becoming.Kernel.")
    per_file = collections.defaultdict(lambda: {"theorem_rows": 0, "with_outside_dependent": 0, "none": []})
    rows = []
    for t, m in sorted(thm_mod.items()):
        if not is_kernel(m):
            continue
        outside = sorted({thm_mod[d] for d in dependents(t)} - {x for x in set(thm_mod.values()) if is_kernel(x)})
        e = per_file[m]
        e["theorem_rows"] += 1
        if outside:
            e["with_outside_dependent"] += 1
        else:
            e["none"].append(t)
        rows.append({"theorem": t, "dependent_modules_outside_kernel": len(outside)})
    total = sum(e["theorem_rows"] for e in per_file.values())
    used = sum(e["with_outside_dependent"] for e in per_file.values())
    index = json.load(open(os.path.join(root, "INDEX.json"), encoding="utf-8")) if os.path.exists(os.path.join(root, "INDEX.json")) else {}
    json.dump({
        "printed_from": index.get("printed_from"),
        "kernel_theorem_rows": total,
        "with_dependent_outside_kernel": used,
        "without": total - used,
        "per_file": per_file,
        "top": sorted(rows, key=lambda r: -r["dependent_modules_outside_kernel"])[:15],
    }, sys.stdout, indent=1, ensure_ascii=False)
    sys.stdout.write("\n")

if __name__ == "__main__":
    main()
