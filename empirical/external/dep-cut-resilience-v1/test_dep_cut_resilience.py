"""Offline checks for dep-cut-resilience-v1. No network access."""

import json
import math
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[2]))

import analyze  # noqa: E402
from cargo_semver import osv_affects, parse_version as V, req, target_applies  # noqa: E402
from resolver import Graph, Universe, active_dependencies, resolve, ts  # noqa: E402

DAY = 86400


class FakeFetcher:
    """In-memory stand-in for the sparse index and the versions API."""

    def __init__(self, crates):
        self.crates = crates  # name -> list of (vers, created_iso, deps, features, yanked_iso|None)

    def index(self, name):
        rows = self.crates.get(name)
        if rows is None:
            return None
        return [{"name": name, "vers": v, "deps": deps, "features": feats} for v, _, deps, feats, _ in rows]

    def versions(self, name):
        rows = self.crates.get(name)
        if rows is None:
            return None
        return [{"num": v, "created_at": c, "yanked": y is not None, "updated_at": y or c, "crate_size": 1}
                for v, c, _, _, y in rows]


def dep(name, r, optional=False, features=(), default=True, target=None, kind="normal", package=None):
    d = {"name": name, "req": r, "optional": optional, "features": list(features),
         "default_features": default, "target": target, "kind": kind}
    if package:
        d["package"] = package
    return d


class SemverTests(unittest.TestCase):
    def test_cargo_requirements(self):
        cases = [("^1.2.3", "1.9.0", True), ("^1.2.3", "2.0.0", False), ("^0.2.3", "0.3.0", False),
                 ("^0.0.3", "0.0.4", False), ("0.11", "0.11.27", True), ("~1.2", "1.3.0", False),
                 ("=1.2.3", "1.2.4", False), (">=1.0, <1.5", "1.5.0", False), ("1.2.*", "1.3.0", False),
                 ("*", "3.0.0", True), ("^1", "1.0.0-rc.1", False), ("^1.0.0-beta.1", "1.0.0-beta.2", True)]
        for text, version, want in cases:
            with self.subTest(text=text, version=version):
                self.assertEqual(req(text).matches(V(version)), want)

    def test_next_patch_rigidity(self):
        self.assertFalse(req("=1.2.3").admits_next_patch(V("1.2.3")))
        self.assertFalse(req(">=1.0, <1.2.4").admits_next_patch(V("1.2.3")))
        self.assertTrue(req("^1.2").admits_next_patch(V("1.2.3")))
        self.assertTrue(req("~0.3.1").admits_next_patch(V("0.3.9")))

    def test_osv_ranges(self):
        aff = {"ranges": [{"type": "SEMVER", "events": [{"introduced": "0"}, {"fixed": "0.3.17"},
                                                         {"introduced": "0.4.0"}, {"fixed": "0.4.2"}]}]}
        got = [osv_affects(aff, V(x)) for x in ("0.3.16", "0.3.17", "0.4.1", "0.4.2", "1.0.0")]
        self.assertEqual(got, [True, False, True, False, False])
        unmaintained = {"ranges": [{"type": "SEMVER", "events": [{"introduced": "0.0.0-0"}]}]}
        self.assertTrue(osv_affects(unmaintained, V("9.9.9")))
        last = {"ranges": [{"type": "SEMVER", "events": [{"introduced": "1.0.0"}, {"last_affected": "1.2.0"}]}]}
        self.assertEqual([osv_affects(last, V(x)) for x in ("0.9.0", "1.2.0", "1.2.1")], [False, True, False])

    def test_cfg_targets(self):
        self.assertTrue(target_applies(None))
        self.assertTrue(target_applies('cfg(not(all(target_arch = "wasm32", target_os = "unknown")))'))
        self.assertFalse(target_applies("cfg(windows)"))
        self.assertTrue(target_applies('cfg(any(unix, target_os = "wasi"))'))
        self.assertFalse(target_applies("x86_64-pc-windows-msvc"))


class ResolverTests(unittest.TestCase):
    def universe(self):
        f = FakeFetcher({
            "root": [("1.0.0", "2023-01-10T00:00:00Z",
                      [dep("a", "^1.0"), dep("b", "=0.2.1"), dep("opt", "^1", optional=True),
                       dep("win", "^1", target="cfg(windows)"), dep("devonly", "^1", kind="dev")],
                      {"default": ["fast"], "fast": ["dep:opt"]}, None)],
            "a": [("1.0.0", "2022-01-01T00:00:00Z", [dep("b", "^0.2")], {}, None),
                  ("1.1.0", "2023-12-01T00:00:00Z", [dep("b", "^0.2")], {}, None),
                  ("1.2.0", "2024-03-01T00:00:00Z", [dep("b", "^0.2")], {}, None)],
            "b": [("0.2.1", "2022-01-01T00:00:00Z", [], {}, None),
                  ("0.2.2", "2023-01-01T00:00:00Z", [], {}, "2023-02-01T00:00:00Z")],
            "opt": [("1.0.0", "2022-01-01T00:00:00Z", [], {}, None)],
            "win": [("1.0.0", "2022-01-01T00:00:00Z", [], {}, None)],
            "devonly": [("1.0.0", "2022-01-01T00:00:00Z", [], {}, None)],
        })
        return Universe(f)

    def test_time_filter_yank_unification_features_targets(self):
        u = self.universe()
        g = resolve(u, "root", ts("2024-01-01T00:00:00Z"))
        names = {k[0]: str(v) for k, v in g.versions.items()}
        self.assertEqual(names, {"root": "1.0.0", "a": "1.1.0", "b": "0.2.1", "opt": "1.0.0"})
        # Before the yank, b 0.2.2 is eligible for a's ^0.2, but root's =0.2.1 unifies the class.
        g2 = resolve(u, "root", ts("2023-01-15T00:00:00Z"))
        self.assertEqual({k[0]: str(v) for k, v in g2.versions.items()}["b"], "0.2.1")
        self.assertIsNone(resolve(u, "root", ts("2023-01-01T00:00:00Z")))

    def test_predictors_count_rigid_incoming_requirements(self):
        import pipeline
        u = self.universe()
        g = resolve(u, "root", ts("2024-01-01T00:00:00Z"))
        p = pipeline.predictors(g)
        self.assertEqual(p["B1_direct"], 3)
        self.assertEqual(p["B2_transitive"], 3)
        self.assertEqual(p["H_rigid_cut"], 1)  # b is pinned exactly by root
        self.assertEqual(p["rigid_nodes"], [["b", "0.2"]])
        self.assertEqual(p["H2_extra_constraints"], 1)

    def test_feature_expansion(self):
        from resolver import Release
        rel = Release(V("1.0.0"), 0, math.inf,
                      [dep("x", "^1", optional=True), dep("y", "^1", optional=True), dep("z", "^1"),
                       dep("w", "^1", optional=True)],
                      {"default": ["x/serde", "y?/extra"], "full": ["w"]}, 1)
        out = {d["crate"]: d["features"] for d in active_dependencies(rel, set(), True)}
        self.assertEqual(set(out), {"x", "z"})
        self.assertEqual(out["x"], {"serde"})
        out = {d["crate"] for d in active_dependencies(rel, {"full"}, False)}
        self.assertEqual(out, {"z", "w"})


class StatsTests(unittest.TestCase):
    def test_ranks_and_partial(self):
        self.assertEqual(analyze.ranks([3, 1, 3, 2]), [3.5, 1.0, 3.5, 2.0])
        x = list(range(30))
        y = [v + (7 if v % 3 == 0 else 0) for v in x]
        self.assertGreater(analyze.spearman(x, y), 0.9)
        saved = analyze.PERMUTATIONS
        analyze.PERMUTATIONS = 2000
        try:
            res = analyze.partial_test([float(v) for v in x], [float(v) for v in y], [[1.0] * 30], "x")
            self.assertLess(res["permutation_p_float"], 0.01)
            flat = analyze.partial_test([0.0] * 30, [float(v) for v in y], [[float(v) for v in x]], "flat")
            self.assertTrue(flat["degenerate"])
            self.assertEqual(flat["partial_spearman"], 0.0)
        finally:
            analyze.PERMUTATIONS = saved


class FrozenArtifactTests(unittest.TestCase):
    def test_freeze_and_results_recompute(self):
        spec_path = HERE / "FREEZE-SPEC.json"
        if not spec_path.exists():
            self.skipTest("not frozen yet")
        repo_root = HERE.parents[2]
        if str(repo_root) not in sys.path:
            sys.path.insert(0, str(repo_root))
        from mirror.freeze_locks import verify_freeze_spec

        rep = verify_freeze_spec(spec_path, repo_root)
        self.assertTrue(rep.ok, rep.to_dict())
        spec = json.loads(spec_path.read_text(encoding="utf-8"))
        combined_sha = {
            **spec["file_sha256"],
            **spec["code_snapshot_pins"]["files"],
        }
        snap = HERE / "data" / "snapshot.json"
        results = HERE / "RESULTS.json"
        if not (snap.exists() and results.exists()):
            self.skipTest("outcomes not collected yet")
        got = analyze.score(json.loads(snap.read_text(encoding="utf-8")))
        saved = json.loads(results.read_text(encoding="utf-8"))
        self.assertEqual(saved["freeze_spec_sha256"], combined_sha)
        self.assertEqual(got["verdict"], saved["verdict"])
        self.assertEqual(got["raw_spearman_vs_Y"], saved["raw_spearman_vs_Y"])
        if "G1_partial" in saved:
            self.assertEqual(got["G1_partial"]["permutation_p"], saved["G1_partial"]["permutation_p"])


if __name__ == "__main__":
    unittest.main()
