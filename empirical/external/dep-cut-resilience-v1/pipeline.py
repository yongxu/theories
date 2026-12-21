"""Collect the frozen sample, the predictors at T and the post-T exposure events.

Run only after FREEZE-SPEC.json exists. ``--predictors-only`` is a dev mode
that resolves graphs at T for named crates and prints the predictors. It
never touches OSV and writes nothing.
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from collections import defaultdict
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[2]))

from cargo_semver import osv_affects, parse_version, req  # noqa: E402
from fetch import Fetcher  # noqa: E402
from freeze import verify  # noqa: E402
from resolver import Universe, resolve, ts  # noqa: E402
from mirror.hypergraph_cut import regeneration_cut  # noqa: E402

CONFIG = {
    "T": "2024-01-01T00:00:00Z",
    "window_days": 730,
    "censor": "2026-12-01T00:00:00Z",
    "target_roots": 60,
    "min_roots": 30,
    "min_transitive": 10,
    "root_created_before": "2023-01-01T00:00:00Z",
    "max_pages": 10,
    "checkpoint_days": 91,
}
DAY = 86400.0


def predictors(graph) -> dict:
    children = graph.children()
    parents = graph.parents()
    incoming = defaultdict(list)
    for p, c, r in graph.edges:
        incoming[c].append(r)
    regenerable = {}
    for node, version in graph.versions.items():
        reqs = incoming.get(node, [])
        try:
            regenerable[node] = all(req(r).admits_next_patch(version) for r in reqs)
        except ValueError:
            regenerable[node] = False
    packages = {node: sorted(children.get(node, ()), key=repr) for node in graph.versions}
    cut = regeneration_cut(packages, graph.root, regenerable)
    n = len(graph.versions)
    distinct_edges = {(p, c) for p, c, _ in graph.edges}
    return {
        "B1_direct": len(children.get(graph.root, ())),
        "B2_transitive": n - 1,
        "B3_max_fanout": max((len(v) for v in children.values()), default=0),
        "H_rigid_cut": cut["size"],
        "H2_extra_constraints": len(distinct_edges) - (n - 1),
        "rigid_nodes": [list(k) for k in cut["cut"]],
        "rebuild_depth": cut["depth"],
        "max_parents": max((len(v) for v in parents.values()), default=0),
    }


def norm_repo(url):
    if not url:
        return None
    u = url.strip().lower().rstrip("/")
    for suffix in (".git",):
        if u.endswith(suffix):
            u = u[: -len(suffix)]
    parts = u.split("/")
    # Keep host/owner/repo, dropping tree/... subpaths of monorepos.
    return "/".join(parts[:5]) if len(parts) >= 5 else u


def select_sample(fetcher, universe, T):
    accepted, rejected, repos = [], [], set()
    cutoff = ts(CONFIG["root_created_before"])
    rank = 0
    for page in range(1, CONFIG["max_pages"] + 1):
        for c in fetcher.top_crates(page):
            rank += 1
            name = c["name"]
            if len(accepted) >= CONFIG["target_roots"]:
                return accepted, rejected
            if ts(c["created_at"]) >= cutoff:
                rejected.append({"name": name, "rank": rank, "reason": "created_after_cutoff"})
                continue
            repo = norm_repo(c.get("repository"))
            if repo and repo in repos:
                rejected.append({"name": name, "rank": rank, "reason": "repository_already_sampled"})
                continue
            graph = resolve(universe, name, T)
            if graph is None:
                rejected.append({"name": name, "rank": rank, "reason": "no_release_before_T"})
                continue
            if len(graph.versions) - 1 < CONFIG["min_transitive"]:
                rejected.append({"name": name, "rank": rank, "reason": "fewer_than_min_transitive",
                                 "transitive": len(graph.versions) - 1})
                continue
            if repo:
                repos.add(repo)
            accepted.append({"name": name, "rank": rank, "repository": c.get("repository"),
                             "created_at": c["created_at"], "graph": graph})
            print(f"accepted {len(accepted):2d} {name} rank={rank} nodes={len(graph.versions)}", flush=True)
    return accepted, rejected


def controls(universe, name, T):
    rels = universe.releases(name, need_crates_io=True) or []
    first = min(r.created for r in rels)
    root = universe.latest_release(name, T)
    return {
        "age_days": round((T - first) / DAY, 3),
        "activity_prior_365d": sum(1 for r in rels if T - 365 * DAY <= r.created < T),
        "crate_size": root.size or 0,
    }


def advisory_groups(fetcher, names, start, end):
    """Deduplicate OSV records by aliases, keeping crates.io-affecting ones in the window."""
    ids = fetcher.osv_ids(sorted(names))
    records = {}
    for n in sorted(ids):
        for vid in ids[n]:
            if vid not in records:
                rec = fetcher.osv_record(vid)
                if rec is not None:
                    records[vid] = rec
    parent = {}

    def find(x):
        parent.setdefault(x, x)
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[max(ra, rb)] = min(ra, rb)

    for vid, rec in records.items():
        for alias in rec.get("aliases", []) or []:
            union(vid, alias)
    groups = defaultdict(list)
    for vid, rec in records.items():
        groups[find(vid)].append(rec)
    out = []
    for gid, recs in sorted(groups.items()):
        live = [r for r in recs if not r.get("withdrawn")]
        if not live:
            continue
        affected = [a for r in live for a in r.get("affected", [])
                    if (a.get("package") or {}).get("ecosystem") == "crates.io"]
        if not affected:
            continue
        published = min(ts(r["published"]) for r in live if r.get("published"))
        if not (start < published <= end):
            continue
        informational = any((r.get("database_specific") or {}).get("informational") for r in live) or any(
            (a.get("database_specific") or {}).get("informational") for a in affected)
        out.append({"group_id": gid, "ids": sorted(r["id"] for r in live), "published": published,
                    "informational": bool(informational),
                    "packages": sorted({a["package"]["name"] for a in affected}), "affected": affected})
    return out, len(records)


def affected_nodes(graph, group):
    hits = []
    for node, version in graph.versions.items():
        for a in group["affected"]:
            if a["package"]["name"] == node[0]:
                try:
                    if osv_affects(a, version):
                        hits.append(node)
                        break
                except ValueError:
                    continue
    return hits


def ancestors(graph, nodes):
    parents = graph.parents()
    seen, stack = set(), list(nodes)
    while stack:
        n = stack.pop()
        for p in parents.get(n, ()):
            if p not in seen:
                seen.add(p)
                stack.append(p)
    return seen


def collect(out_path: Path):
    verify()
    fetcher = Fetcher()
    universe = Universe(fetcher)
    T = ts(CONFIG["T"])
    end = T + CONFIG["window_days"] * DAY
    censor = ts(CONFIG["censor"])
    started = datetime.now(timezone.utc).isoformat()

    accepted, rejected = select_sample(fetcher, universe, T)
    sample = []
    candidate_names = {}
    checkpoints = [T + k * CONFIG["checkpoint_days"] * DAY
                   for k in range(1, int(CONFIG["window_days"] // CONFIG["checkpoint_days"]) + 1)]
    for row in accepted:
        g = row.pop("graph")
        names = {k[0] for k in g.versions}
        for cp in checkpoints:
            gc = resolve(universe, row["name"], cp)
            if gc is not None:
                names |= {k[0] for k in gc.versions}
        candidate_names[row["name"]] = names
        sample.append({**row, "root_version_T": str(g.versions[g.root]), "predictors": predictors(g),
                       "controls": controls(universe, row["name"], T), "resolver_problems": g.problems})
    all_names = set().union(*candidate_names.values()) if candidate_names else set()
    groups, n_records = advisory_groups(fetcher, all_names, T, end)
    print(f"advisory groups in window: {len(groups)} from {n_records} records", flush=True)

    memo = {}

    def graph_at(root, t):
        key = (root, t)
        if key not in memo:
            memo[key] = resolve(universe, root, t)
        return memo[key]

    events = []
    for row in sample:
        root = row["name"]
        for grp in groups:
            if not set(grp["packages"]) & candidate_names[root]:
                continue
            t0 = grp["published"]
            g0 = graph_at(root, t0)
            if g0 is None:
                continue
            hits = affected_nodes(g0, grp)
            if not hits:
                continue
            incoming = defaultdict(list)
            for p, c, r in g0.edges:
                incoming[c].append(r)
            rigid = False
            for h in hits:
                for r in incoming.get(h, []):
                    try:
                        if not req(r).admits_next_patch(g0.versions[h]):
                            rigid = True
                    except ValueError:
                        rigid = True
            crates = {root} | {h[0] for h in hits} | {a[0] for a in ancestors(g0, hits)}
            times = sorted({x for c in crates for rel in (universe.releases(c) or [])
                            for x in (rel.created, rel.yanked_at) if t0 < x <= censor})
            lag, censored = (censor - t0) / DAY, True
            for t in times:
                gt = graph_at(root, t)
                if gt is not None and not affected_nodes(gt, grp):
                    lag, censored = (t - t0) / DAY, False
                    break
            events.append({"root": root, "group_id": grp["group_id"], "ids": grp["ids"],
                           "published": datetime.fromtimestamp(t0, timezone.utc).isoformat(),
                           "informational": grp["informational"],
                           "affected_nodes": [[h[0], h[1], str(g0.versions[h])] for h in hits],
                           "rigid_into_affected": rigid, "lag_days": round(lag, 6), "censored": censored})
        print(f"events so far {len(events)} after {root}", flush=True)
        memo = {k: v for k, v in memo.items() if k[0] != root}

    snapshot = {
        "config": CONFIG, "started_utc": started, "finished_utc": datetime.now(timezone.utc).isoformat(),
        "requests": fetcher.requests, "universe_problems": dict(universe.problems),
        "sample": sample, "rejected": rejected,
        "advisory_groups": [{k: v for k, v in g.items() if k != "affected"} for g in groups],
        "osv_records_fetched": n_records, "events": events,
    }
    snapshot["cache_manifest"] = fetcher.manifest()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(snapshot, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    print(f"wrote {out_path}", flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--predictors-only", nargs="+", metavar="CRATE")
    ap.add_argument("--out", type=Path, default=HERE / "data" / "snapshot.json")
    args = ap.parse_args()
    if args.predictors_only:
        fetcher = Fetcher()
        universe = Universe(fetcher)
        T = ts(CONFIG["T"])
        for name in args.predictors_only:
            t = time.time()
            g = resolve(universe, name, T)
            p = predictors(g)
            p.pop("rigid_nodes")
            print(name, g.versions[g.root], p, g.problems, f"{time.time() - t:.1f}s", flush=True)
        return
    collect(args.out)


if __name__ == "__main__":
    main()
