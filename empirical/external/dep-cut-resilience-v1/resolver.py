"""Replay a Cargo-like dependency resolution as of a past instant.

Only versions published at or before ``t`` and not yet yanked at ``t`` are
eligible. crates.io does not publish yank times. For a yanked version the
API's ``updated_at`` is used as the yank time, because yanking updates the
row (for example, the 2026-12-02 mass yank of old ``pin-project-lite``
releases). Each requirement picks the newest eligible version. Requirements
on the same crate are unified per compatibility class, so the class keeps
one version that satisfies all of them when one exists. Features follow the
manifest's feature table. Dev dependencies are skipped, and target-specific
dependencies are kept only if they apply to x86_64-unknown-linux-gnu.

This approximates Cargo. It does not model lockfiles, the minimal-versions
resolver, links conflicts, resolver-v2 feature separation, or patch
sections, and it counts every inconsistency it meets instead of hiding it.
"""

from __future__ import annotations

import math
from collections import defaultdict
from dataclasses import dataclass, field
from datetime import datetime

from cargo_semver import Version, bucket, parse_version, req, target_applies


def ts(text: str) -> float:
    return datetime.fromisoformat(text.replace("Z", "+00:00")).timestamp()


@dataclass
class Release:
    version: Version
    created: float
    yanked_at: float  # math.inf when never yanked
    deps: list
    features: dict
    size: int | None

    def available(self, t: float) -> bool:
        return self.created <= t < self.yanked_at


class Universe:
    """Crate metadata joined from the sparse index and the crates.io API."""

    def __init__(self, fetcher):
        self.fetcher = fetcher
        self._crates: dict[str, list[Release] | None] = {}
        self.problems = defaultdict(int)

    def releases(self, name: str, *, need_crates_io: bool = False) -> list[Release] | None:
        if name in self._crates:
            cached = self._crates[name]
            if not need_crates_io or cached is None or any(r.size is not None for r in cached):
                return cached
        lines = self.fetcher.index(name)
        if not lines:
            self._crates[name] = None
            self.problems["missing_crate"] += 1
            return None
        has_yanked = any(bool(line.get("yanked")) for line in lines)
        meta = None
        if not has_yanked and not need_crates_io and hasattr(self.fetcher, "depsdev_versions"):
            meta = self.fetcher.depsdev_versions(name)
            if meta is not None:
                have_nums = {m["num"] for m in meta}
                if any(line["vers"] not in have_nums for line in lines):
                    meta = None
        if meta is None:
            meta = self.fetcher.versions(name)
        if not meta:
            self._crates[name] = None
            self.problems["missing_crate"] += 1
            return None
        created = {m["num"]: m for m in meta}
        out = []
        for line in lines:
            m = created.get(line["vers"])
            if m is None:
                self.problems["version_without_timestamp"] += 1
                continue
            try:
                v = parse_version(line["vers"])
            except ValueError:
                self.problems["bad_version"] += 1
                continue
            feats = dict(line.get("features") or {})
            for k, vals in (line.get("features2") or {}).items():
                feats[k] = list(feats.get(k, [])) + list(vals)
            yanked_at = math.inf
            if line.get("yanked") or m.get("yanked"):
                yanked_at = ts(m["updated_at"]) if m.get("updated_at") else ts(m["created_at"])
            out.append(Release(v, ts(m["created_at"]), yanked_at,
                               line.get("deps") or [], feats, m.get("crate_size")))
        out.sort(key=lambda r: r.version._key(), reverse=True)
        self._crates[name] = out
        return out

    def newest(self, name: str, t: float, reqs: list[str]) -> Release | None:
        rels = self.releases(name)
        if not rels:
            return None
        parsed = []
        for r in reqs:
            try:
                parsed.append(req(r))
            except ValueError:
                self.problems["unsupported_requirement"] += 1
                return None
        for rel in rels:
            if rel.available(t) and all(p.matches(rel.version) for p in parsed):
                return rel
        return None

    def latest_release(self, name: str, t: float) -> Release | None:
        rels = self.releases(name) or []
        for rel in rels:
            if rel.available(t) and not rel.version.pre:
                return rel
        return None


def active_dependencies(rel: Release, features: set[str], default: bool):
    """Dependencies switched on by the requested features, with forwarded features."""
    table = rel.features
    deps = [d for d in rel.deps if d.get("kind", "normal") in ("normal", "build")]
    optional = {d["name"] for d in deps if d.get("optional")}
    explicit_dep = {item[4:] for vals in table.values() for item in vals if item.startswith("dep:")}
    enabled_deps: set[str] = set()
    forwarded: dict[str, set[str]] = defaultdict(set)
    weak: dict[str, set[str]] = defaultdict(set)
    seen: set[str] = set()
    queue = list(features) + (["default"] if default else [])
    while queue:
        f = queue.pop()
        if f in seen:
            continue
        seen.add(f)
        if f in table:
            for item in table[f]:
                if item.startswith("dep:"):
                    enabled_deps.add(item[4:])
                elif "/" in item:
                    name, feat = item.split("/", 1)
                    if name.endswith("?"):
                        weak[name[:-1]].add(feat)
                    else:
                        if name in optional:
                            enabled_deps.add(name)
                        forwarded[name].add(feat)
                else:
                    queue.append(item)
        elif f in optional and f not in explicit_dep:
            enabled_deps.add(f)
    out = []
    for d in deps:
        try:
            if not target_applies(d.get("target")):
                continue
        except ValueError:
            continue
        name = d["name"]
        if d.get("optional") and name not in enabled_deps:
            continue
        feats = set(d.get("features") or []) | forwarded.get(name, set())
        if name in enabled_deps or not d.get("optional"):
            feats |= weak.get(name, set())
        out.append({"crate": d.get("package") or name, "req": d["req"], "features": feats,
                    "default": d.get("default_features", True)})
    return out


@dataclass
class Graph:
    root: tuple
    versions: dict
    edges: list  # (parent_key, child_key, requirement text)
    problems: dict = field(default_factory=dict)

    def children(self):
        out = defaultdict(set)
        for p, c, _ in self.edges:
            out[p].add(c)
        return out

    def parents(self):
        out = defaultdict(set)
        for p, c, _ in self.edges:
            out[c].add(p)
        return out


def resolve(universe: Universe, root: str, t: float, max_steps: int = 50000) -> Graph | None:
    root_rel = universe.latest_release(root, t)
    if root_rel is None:
        return None
    problems = defaultdict(int)
    root_key = (root, bucket(root_rel.version))
    reqs: dict[tuple, set[str]] = defaultdict(set)
    feats: dict[tuple, set[str]] = defaultdict(set)
    default: dict[tuple, bool] = defaultdict(bool)
    chosen: dict[tuple, Release] = {root_key: root_rel}
    feats[root_key] = set()
    default[root_key] = True

    def child_key(dep):
        alone = universe.newest(dep["crate"], t, [dep["req"]])
        if alone is None:
            return None
        return (dep["crate"], bucket(alone.version))

    work = [root_key]
    steps = 0
    while work:
        steps += 1
        if steps > max_steps:
            problems["step_limit"] += 1
            break
        key = work.pop()
        rel = chosen.get(key)
        if rel is None:
            continue
        for dep in active_dependencies(rel, feats[key], default[key]):
            ck = child_key(dep)
            if ck is None:
                problems["unresolvable_requirement"] += 1
                continue
            changed = False
            if dep["req"] not in reqs[ck]:
                reqs[ck].add(dep["req"])
                changed = True
            if not dep["features"] <= feats[ck]:
                feats[ck] |= dep["features"]
                changed = True
            if dep["default"] and not default[ck]:
                default[ck] = True
                changed = True
            if changed or ck not in chosen:
                pick = universe.newest(ck[0], t, sorted(reqs[ck]))
                if pick is None or bucket(pick.version) != ck[1]:
                    problems["unification_conflict"] += 1
                    pick = universe.newest(ck[0], t, [dep["req"]]) if pick is None else pick
                chosen[ck] = pick
                work.append(ck)

    # Rebuild the edges from the final choices so that stale branches drop out.
    versions = {}
    edges = []
    stack = [root_key]
    while stack:
        key = stack.pop()
        if key in versions:
            continue
        rel = chosen[key]
        versions[key] = rel.version
        for dep in active_dependencies(rel, feats[key], default[key]):
            ck = child_key(dep)
            if ck is None or ck not in chosen:
                continue
            edges.append((key, ck, dep["req"]))
            stack.append(ck)
    edges = sorted(set(edges), key=repr)
    return Graph(root_key, versions, edges, dict(problems))
