#!/usr/bin/env python3
"""Focused stdlib unittest suite for wen/atlas/ tooling, schema gates, and renderer."""
from __future__ import annotations

import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

ATLAS_ROOT = Path(__file__).resolve().parent.parent
REPO_ROOT = ATLAS_ROOT.parent.parent
TOOL = ATLAS_ROOT / "scripts" / "atlas_tool.py"
FORMAL_DAO = REPO_ROOT / "formal" / "Dao"

sys.path.insert(0, str(ATLAS_ROOT / "scripts"))
import atlas_tool  # noqa: E402


def _write_json(path: Path, obj: object) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def _make_mini_fixture(tmp: Path) -> tuple[Path, Path]:
    """Create a minimal valid atlas + formal/Dao fixture inside tmp."""
    atlas = tmp / "atlas"
    formal = tmp / "formal" / "Dao"
    (formal / "Core").mkdir(parents=True, exist_ok=True)
    (formal / "Core" / "Mini.lean").write_text(
        """/-! Mini test module with nested /- comment -/ -/
namespace Dao.Core.Mini
/-- Doc comment def FakeDoc : Nat := 0 -/
structure State where
  val : Nat
noncomputable def step (s : State) : State := s
private def hiddenHelper : Nat := 1
namespace Sub
theorem ok : True := trivial
end Sub
end Dao.Core.Mini
""",
        encoding="utf-8",
    )

    _write_json(
        atlas / "dynamics_catalog.json",
        {
            "schema_version": "wen-atlas-dynamics-v1",
            "total_leaf_modules": 1,
            "modules": ["Dao.Core.Mini"],
            "dynamics": [
                {
                    "id": "D-CORE-001",
                    "rank": "Core",
                    "family": "01_unfolding_time",
                    "title": "迷你状态",
                    "summary": "Minimal test dynamic.",
                    "modules": ["Dao.Core.Mini"],
                    "lean_anchors": [
                        "Dao.Core.Mini.State",
                        "Dao.Core.Mini.step",
                        "Dao.Core.Mini.Sub.ok",
                    ],
                    "pillar": "none",
                    "wall": "none",
                    "axiom_tier": "zero",
                }
            ],
        },
    )
    _write_json(
        atlas / "glyphs" / "01_unfolding_time.json",
        {
            "schema_version": "wen-atlas-glyphs-v1",
            "family_id": "01_unfolding_time",
            "family_title": "展开与时序",
            "glyphs": [
                {
                    "char": "分",
                    "family": "01_unfolding_time",
                    "readings": ["fēn", "fèn"],
                    "etymology_h0": "从八从刀",
                    "unifying_core": "划界析分",
                    "atlas_position": "观测切分",
                    "senses": [
                        {
                            "id": "分@fēn@H1",
                            "reading": "fēn",
                            "era": "H1",
                            "slot": "obs_op",
                            "shifts_allowed": ["none"],
                            "stratum": "S1",
                            "status": "mapped",
                            "gloss": "区分、切分",
                        },
                        {
                            "id": "分@fèn@H1",
                            "reading": "fèn",
                            "era": "H1",
                            "slot": "carrier",
                            "shifts_allowed": ["none"],
                            "stratum": "S2",
                            "status": "candidate",
                            "gloss": "名分、本分",
                        },
                    ],
                }
            ],
        },
    )
    _write_json(atlas / "edges" / "intra_glyph.json", {"schema_version": "wen-atlas-intra-v1", "edges": []})
    _write_json(atlas / "edges" / "inter_glyph.json", {"schema_version": "wen-atlas-inter-v1", "edges": []})
    _write_json(
        atlas / "edges" / "sense_to_dynamic.json",
        {
            "schema_version": "wen-atlas-s2d-v1",
            "mappings": [
                {
                    "sense_id": "分@fēn@H1",
                    "dynamic_id": "D-CORE-001",
                    "fit": "exact_primitive",
                    "note": "Exact test mapping.",
                }
            ],
        },
    )
    _write_json(atlas / "compounds.json", {"schema_version": "wen-atlas-compounds-v1", "compounds": [], "specimens": []})
    return atlas, formal


class AtlasRepoTest(unittest.TestCase):
    def test_repo_validate_and_stats(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(TOOL), "validate", "--json"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr + proc.stdout)
        payload = json.loads(proc.stdout)
        self.assertTrue(payload["ok"])
        st = payload["stats"]
        self.assertEqual(st["covered_leaf_modules"], 110)
        self.assertEqual(st["live_leaf_modules"], 110)
        self.assertGreaterEqual(st["dynamics"], 195)
        self.assertLessEqual(st["dynamics"], 220)
        self.assertEqual(st["dynamics_by_rank"]["CrossRank"], 10)
        self.assertEqual(st["anchors_verified"], st["anchors_checked"])
        self.assertGreater(st["anchors_checked"], 700)

        st_proc = subprocess.run(
            [sys.executable, "-B", "-O", str(TOOL), "stats", "--json"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(st_proc.returncode, 0, msg=st_proc.stderr)
        st_payload = json.loads(st_proc.stdout)
        self.assertEqual(st_payload["dynamics"], st["dynamics"])

    def test_render_idempotency_and_offline_html(self) -> None:
        res = atlas_tool.validate_atlas(ATLAS_ROOT, FORMAL_DAO)
        self.assertTrue(res["ok"], msg=res["errors"])
        cov1 = atlas_tool.render_coverage_report(res)
        cov2 = atlas_tool.render_coverage_report(res)
        self.assertEqual(cov1, cov2)
        col1 = atlas_tool.render_collision_matrix(res)
        col2 = atlas_tool.render_collision_matrix(res)
        self.assertEqual(col1, col2)
        html1 = atlas_tool.render_html_explorer(res)
        html2 = atlas_tool.render_html_explorer(res)
        self.assertEqual(html1, html2)

        # Zero external CDN URLs
        self.assertIsNone(re.search(r"https?://", html1), "HTML must have zero external URLs")

        # All 5 interactive offline tabs present
        for tab_id, label in (
            ("tab-glyphs", "字谱视图"),
            ("tab-dynamics", "道核反查"),
            ("tab-polyphony", "多音破音专列"),
            ("tab-hazards", "跨代混用红线"),
            ("tab-compounds", "复合与文言范例"),
        ):
            self.assertIn(f'id="{tab_id}"', html1)
            self.assertIn(label, html1)

        # Valid embedded JSON
        m = re.search(
            r'<script id="atlas-data" type="application/json">(.*?)</script>',
            html1,
            re.S,
        )
        self.assertIsNotNone(m)
        embedded = json.loads(m.group(1))
        self.assertEqual(embedded["stats"]["covered_leaf_modules"], 110)
        self.assertEqual(embedded["stats"]["dynamics_by_rank"]["CrossRank"], 10)
        self.assertEqual(len(embedded["dynamics"]), res["stats"]["dynamics"])
        self.assertIn("pairs_red", embedded)
        self.assertIn("pairs_yellow", embedded)

    def test_query_cli_smoke(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(TOOL), "query", "--dynamic", "D-CORE-001", "--json"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        out = json.loads(proc.stdout)
        self.assertEqual(len(out["dynamics"]), 1)
        self.assertEqual(out["dynamics"][0]["dynamic"]["id"], "D-CORE-001")

        proc2 = subprocess.run(
            [sys.executable, "-B", "-O", str(TOOL), "query", "--module", "Dao.Core.Unfolding"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc2.returncode, 0, msg=proc2.stderr)
        self.assertIn("D-CORE-001", proc2.stdout)


class AtlasValidationGatesTest(unittest.TestCase):
    def test_mini_fixture_passes(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            atlas, formal = _make_mini_fixture(Path(td))
            res = atlas_tool.validate_atlas(atlas, formal)
            self.assertTrue(res["ok"], msg=res["errors"])
            self.assertEqual(res["stats"]["pairs_green"], 1)

    def test_rejects_duplicate_glyph_char(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            atlas, formal = _make_mini_fixture(Path(td))
            shard = json.loads((atlas / "glyphs" / "01_unfolding_time.json").read_text(encoding="utf-8"))
            dup = json.loads(json.dumps(shard["glyphs"][0]))
            dup["senses"] = []
            shard["glyphs"].append(dup)
            _write_json(atlas / "glyphs" / "01_unfolding_time.json", shard)
            res = atlas_tool.validate_atlas(atlas, formal)
            self.assertFalse(res["ok"])
            self.assertTrue(any("duplicate Glyph.char" in e for e in res["errors"]))

    def test_rejects_duplicate_sense_id(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            atlas, formal = _make_mini_fixture(Path(td))
            shard = json.loads((atlas / "glyphs" / "01_unfolding_time.json").read_text(encoding="utf-8"))
            shard["glyphs"][0]["senses"].append(dict(shard["glyphs"][0]["senses"][0]))
            _write_json(atlas / "glyphs" / "01_unfolding_time.json", shard)
            res = atlas_tool.validate_atlas(atlas, formal)
            self.assertFalse(res["ok"])
            self.assertTrue(any("duplicate Sense.id" in e for e in res["errors"]))

    def test_rejects_dangling_edge_ref(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            atlas, formal = _make_mini_fixture(Path(td))
            _write_json(
                atlas / "edges" / "inter_glyph.json",
                {
                    "schema_version": "wen-atlas-inter-v1",
                    "edges": [{"from": "分", "to": "不存在", "type": "dual_of", "note": "bad"}],
                },
            )
            res = atlas_tool.validate_atlas(atlas, formal)
            self.assertFalse(res["ok"])
            self.assertTrue(any("dangling inter_glyph" in e for e in res["errors"]))

    def test_rejects_nonexistent_and_private_lean_anchor(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            atlas, formal = _make_mini_fixture(Path(td))
            cat = json.loads((atlas / "dynamics_catalog.json").read_text(encoding="utf-8"))
            cat["dynamics"][0]["lean_anchors"].extend(
                ["Dao.Core.Mini.FakeDoc", "Dao.Core.Mini.hiddenHelper"]
            )
            _write_json(atlas / "dynamics_catalog.json", cat)
            res = atlas_tool.validate_atlas(atlas, formal)
            self.assertFalse(res["ok"])
            self.assertTrue(any("FakeDoc" in e for e in res["errors"]))
            self.assertTrue(any("private/local" in e and "hiddenHelper" in e for e in res["errors"]))

    def test_rejects_s3_exact_primitive_four_wall_gate(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            atlas, formal = _make_mini_fixture(Path(td))
            shard = json.loads((atlas / "glyphs" / "01_unfolding_time.json").read_text(encoding="utf-8"))
            shard["glyphs"][0]["senses"][0]["stratum"] = "S3"
            _write_json(atlas / "glyphs" / "01_unfolding_time.json", shard)
            res = atlas_tool.validate_atlas(atlas, formal)
            self.assertFalse(res["ok"])
            self.assertTrue(any("Four-Wall violation" in e for e in res["errors"]))

    def test_rejects_historical_only_exact_primitive(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            atlas, formal = _make_mini_fixture(Path(td))
            shard = json.loads((atlas / "glyphs" / "01_unfolding_time.json").read_text(encoding="utf-8"))
            shard["glyphs"][0]["senses"][0]["status"] = "historical_only"
            _write_json(atlas / "glyphs" / "01_unfolding_time.json", shard)
            res = atlas_tool.validate_atlas(atlas, formal)
            self.assertFalse(res["ok"])
            self.assertTrue(any("historical_only" in e for e in res["errors"]))

    def test_rejects_unflagged_red_collision(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            atlas, formal = _make_mini_fixture(Path(td))
            shard = json.loads((atlas / "glyphs" / "01_unfolding_time.json").read_text(encoding="utf-8"))
            shard["glyphs"][0]["senses"] = [
                {
                    "id": "分@fēn@H1#1",
                    "reading": "fēn",
                    "era": "H1",
                    "slot": "obs_op",
                    "shifts_allowed": ["none"],
                    "stratum": "S1",
                    "status": "mapped",
                    "gloss": "义一",
                },
                {
                    "id": "分@fēn@H1#2",
                    "reading": "fēn",
                    "era": "H1",
                    "slot": "obs_op",
                    "shifts_allowed": ["none"],
                    "stratum": "S1",
                    "status": "mapped",
                    "gloss": "义二",
                },
            ]
            _write_json(atlas / "glyphs" / "01_unfolding_time.json", shard)
            _write_json(atlas / "edges" / "sense_to_dynamic.json", {"schema_version": "wen-atlas-s2d-v1", "mappings": []})
            res = atlas_tool.validate_atlas(atlas, formal)
            self.assertFalse(res["ok"])
            self.assertTrue(any("Unresolved RED collision" in e for e in res["errors"]))

            # Adding explicit conflation_hazard edge resolves it
            _write_json(
                atlas / "edges" / "intra_glyph.json",
                {
                    "schema_version": "wen-atlas-intra-v1",
                    "edges": [
                        {
                            "from": "分@fēn@H1#1",
                            "to": "分@fēn@H1#2",
                            "type": "conflation_hazard",
                            "hazard_kind": "same_slot",
                            "note": "Explicitly separated.",
                        }
                    ],
                },
            )
            res2 = atlas_tool.validate_atlas(atlas, formal)
            self.assertTrue(res2["ok"], msg=res2["errors"])
            self.assertEqual(res2["stats"]["pairs_red"], 1)

    def test_rejects_undocumented_yellow_cross_era_pair(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            atlas, formal = _make_mini_fixture(Path(td))
            shard = json.loads((atlas / "glyphs" / "01_unfolding_time.json").read_text(encoding="utf-8"))
            shard["glyphs"][0]["senses"].append(
                {
                    "id": "分@fēn@H3",
                    "reading": "fēn",
                    "era": "H3",
                    "slot": "obs_op",
                    "shifts_allowed": ["none"],
                    "stratum": "S1",
                    "status": "candidate",
                    "gloss": "宋明义",
                }
            )
            _write_json(atlas / "glyphs" / "01_unfolding_time.json", shard)
            res = atlas_tool.validate_atlas(atlas, formal)
            self.assertFalse(res["ok"])
            self.assertTrue(any("YELLOW pair without connecting edge" in e for e in res["errors"]))

            # Adding evolves_to edge resolves it
            _write_json(
                atlas / "edges" / "intra_glyph.json",
                {
                    "schema_version": "wen-atlas-intra-v1",
                    "edges": [
                        {
                            "from": "分@fēn@H1",
                            "to": "分@fēn@H3",
                            "type": "evolves_to",
                            "note": "Diachronic extension.",
                        }
                    ],
                },
            )
            res2 = atlas_tool.validate_atlas(atlas, formal)
            self.assertTrue(res2["ok"], msg=res2["errors"])
            self.assertEqual(res2["stats"]["pairs_yellow"], 1)

    def test_include_shards_flag(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            atlas, formal = _make_mini_fixture(Path(td))
            _write_json(
                atlas / "edges" / "shard_s2d_01.json",
                {
                    "schema_version": "wen-atlas-s2d-v1",
                    "mappings": [
                        {
                            "sense_id": "分@fèn@H1",
                            "dynamic_id": "D-CORE-001",
                            "fit": "partial_facet",
                            "note": "From shard.",
                        }
                    ],
                },
            )
            res = atlas_tool.validate_atlas(atlas, formal, include_shards=True)
            self.assertTrue(res["ok"], msg=res["errors"])
            self.assertEqual(res["stats"]["sense_to_dynamic"], 2)

    def test_cross_rank_validation(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            atlas, formal = _make_mini_fixture(Path(td))
            (formal / "Analysis").mkdir(parents=True, exist_ok=True)
            (formal / "Analysis" / "MiniA.lean").write_text(
                "namespace Dao.Analysis.MiniA\ntheorem helper : True := trivial\nend Dao.Analysis.MiniA\n",
                encoding="utf-8",
            )
            cat = json.loads((atlas / "dynamics_catalog.json").read_text(encoding="utf-8"))
            cat["total_leaf_modules"] = 2
            cat["modules"].append("Dao.Analysis.MiniA")
            cat["dynamics"].append(
                {
                    "id": "D-ANAL-001",
                    "rank": "Analysis",
                    "family": "05_quant_learning_dynamics",
                    "title": "分析迷你",
                    "summary": "Mini analysis dynamic.",
                    "modules": ["Dao.Analysis.MiniA"],
                    "lean_anchors": ["Dao.Analysis.MiniA.helper"],
                    "pillar": "none",
                    "wall": "none",
                    "axiom_tier": "mathlib",
                }
            )
            # Valid CrossRank spanning 2 modules
            cat["dynamics"].append(
                {
                    "id": "D-XMOD-001",
                    "rank": "CrossRank",
                    "family": "01_unfolding_time",
                    "title": "跨层母律",
                    "summary": "Valid CrossRank dynamic.",
                    "modules": ["Dao.Core.Mini", "Dao.Analysis.MiniA"],
                    "lean_anchors": ["Dao.Core.Mini.step", "Dao.Analysis.MiniA.helper"],
                    "pillar": "P1",
                    "wall": "none",
                    "axiom_tier": "mathlib",
                }
            )
            _write_json(atlas / "dynamics_catalog.json", cat)
            res = atlas_tool.validate_atlas(atlas, formal)
            self.assertTrue(res["ok"], msg=res["errors"])
            self.assertEqual(res["stats"]["dynamics_by_rank"]["CrossRank"], 1)

            # Invalid CrossRank with only 1 module
            cat["dynamics"][-1]["modules"] = ["Dao.Core.Mini"]
            cat["dynamics"][-1]["lean_anchors"] = ["Dao.Core.Mini.step"]
            _write_json(atlas / "dynamics_catalog.json", cat)
            res2 = atlas_tool.validate_atlas(atlas, formal)
            self.assertFalse(res2["ok"])
            self.assertTrue(any("CrossRank dynamic must span >= 2 modules" in e for e in res2["errors"]))

    def test_strict_topology_gates(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            atlas, formal = _make_mini_fixture(Path(td))
            shard = json.loads((atlas / "glyphs" / "01_unfolding_time.json").read_text(encoding="utf-8"))
            shard["glyphs"].append(
                {
                    "char": "合",
                    "family": "01_unfolding_time",
                    "readings": ["hé"],
                    "etymology_h0": "从亼从口",
                    "unifying_core": "会合",
                    "atlas_position": "聚合",
                    "senses": [
                        {
                            "id": "合@hé@H0",
                            "reading": "hé",
                            "era": "H0",
                            "slot": "step_op",
                            "shifts_allowed": ["none"],
                            "stratum": "S1",
                            "status": "candidate",
                            "gloss": "合口",
                        }
                    ],
                }
            )
            _write_json(atlas / "glyphs" / "01_unfolding_time.json", shard)

            # Default validate passes even with islands, bare endpoints, missing H0, extra specimen chars
            _write_json(
                atlas / "edges" / "inter_glyph.json",
                {
                    "schema_version": "wen-atlas-inter-v1",
                    "edges": [{"from": "分", "to": "合@hé@H0", "type": "dual_of", "note": "bare endpoint test"}],
                },
            )
            _write_json(
                atlas / "compounds.json",
                {
                    "schema_version": "wen-atlas-compounds-v1",
                    "compounds": [],
                    "specimens": [
                        {
                            "id": "SPEC-01",
                            "title": "test",
                            "text": "分合「领域专名」一二三未收字",
                            "sense_ids": ["分@fēn@H1", "合@hé@H0"],
                            "dynamic_ids": ["D-CORE-001"],
                            "lean_anchors": ["Dao.Core.Mini.step"],
                            "note": "purity test",
                        }
                    ],
                },
            )
            res_default = atlas_tool.validate_atlas(atlas, formal)
            self.assertTrue(res_default["ok"], msg=res_default["errors"])

            # Strict topology catches bare endpoint, missing H0, and non-atlas specimen CJK chars
            res_strict = atlas_tool.validate_atlas(atlas, formal, strict_topology=True)
            self.assertFalse(res_strict["ok"])
            errs = "\n".join(res_strict["errors"])
            self.assertIn("bare-char / non-sense inter_glyph 'from' endpoint", errs)
            self.assertIn("glyph '分' has no H0 sense and is not marked h0_exempt=true", errs)
            self.assertIn("['字', '收', '未']", errs)

            # Now test island glyph detection + h0_exempt + clean specimen & sense-id endpoints
            shard["glyphs"][0]["h0_exempt"] = True
            _write_json(atlas / "glyphs" / "01_unfolding_time.json", shard)
            _write_json(
                atlas / "edges" / "inter_glyph.json",
                {"schema_version": "wen-atlas-inter-v1", "edges": []},
            )
            _write_json(
                atlas / "compounds.json",
                {
                    "schema_version": "wen-atlas-compounds-v1",
                    "compounds": [],
                    "specimens": [
                        {
                            "id": "SPEC-01",
                            "title": "test",
                            "text": "分合「领域专名」一二三",
                            "sense_ids": ["分@fēn@H1", "合@hé@H0"],
                            "dynamic_ids": ["D-CORE-001"],
                            "lean_anchors": ["Dao.Core.Mini.step"],
                            "note": "clean text",
                        }
                    ],
                },
            )
            res_island = atlas_tool.validate_atlas(atlas, formal, strict_topology=True)
            self.assertFalse(res_island["ok"])
            self.assertTrue(any("0 inter_glyph edges" in e for e in res_island["errors"]))
            self.assertFalse(any("no H0 sense" in e for e in res_island["errors"]))
            self.assertFalse(any("non-atlas CJK" in e for e in res_island["errors"]))

            # Adding valid sense-id inter_glyph edge makes --strict-topology PASS!
            _write_json(
                atlas / "edges" / "inter_glyph.json",
                {
                    "schema_version": "wen-atlas-inter-v1",
                    "edges": [{"from": "分@fēn@H1", "to": "合@hé@H0", "type": "dual_of", "note": "clean edge"}],
                },
            )
            res_ok = atlas_tool.validate_atlas(atlas, formal, strict_topology=True)
            self.assertTrue(res_ok["ok"], msg=res_ok["errors"])


if __name__ == "__main__":
    unittest.main()
