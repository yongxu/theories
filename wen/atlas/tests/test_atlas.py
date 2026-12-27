#!/usr/bin/env python3
"""Focused stdlib unittest suite for wen/atlas/ tooling, schema gates, and renderer."""
from __future__ import annotations

import argparse
import json
from argparse import Namespace
from pathlib import Path
import re
import shutil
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
import resolve_wen  # noqa: E402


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
    LIVE_MODULES = {
        ".".join(path.relative_to(FORMAL_DAO.parent).with_suffix("").parts)
        for rank in atlas_tool.MODULE_RANKS
        for path in (FORMAL_DAO / rank).rglob("*.lean")
    }

    def test_module_paths_agree_with_schema(self) -> None:
        defs = json.loads((ATLAS_ROOT / "schema.json").read_text(encoding="utf-8"))["$defs"]
        for owner in ("dynamic", "dynamicsCatalogFile"):
            items = defs[owner]["properties"]["modules"]["items"]
            self.assertEqual(items, {"$ref": "#/$defs/daoModule"})
        module = re.compile(defs["daoModule"]["pattern"])
        for name in self.LIVE_MODULES:
            self.assertRegex(name, module)
        for name in ("Dao.Core", "Dao.Core..Reading", "Dao.Test.Audit", "Dao.Alignment.Theory."):
            self.assertNotRegex(name, module)
            self.assertNotRegex(name, atlas_tool.MODULE_RE)

    def test_repo_validate_and_stats(self) -> None:
        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                "-O",
                str(TOOL),
                "validate",
                "--strict-topology",
                "--json",
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr + proc.stdout)
        payload = json.loads(proc.stdout)
        self.assertTrue(payload["ok"])
        st = payload["stats"]
        reexports = set(st["reexport_modules"])
        self.assertLessEqual({"Dao.Core.Kernel", "Dao.Core.Spine"}, reexports)
        self.assertLessEqual(reexports, self.LIVE_MODULES)
        self.assertEqual(st["covered_leaf_modules"], len(self.LIVE_MODULES - reexports))
        self.assertEqual(st["live_leaf_modules"], len(self.LIVE_MODULES - reexports))
        self.assertEqual(st["dynamics"], 247)
        self.assertEqual(st["dynamics_by_rank"]["CrossRank"], 12)
        self.assertEqual(st["anchors_verified"], st["anchors_checked"])
        self.assertGreaterEqual(st["anchors_checked"], 1269)
        self.assertEqual(st["dynamic_relations"], 434)
        self.assertEqual(st["isolated_dynamics"], 0)
        self.assertEqual(st["non_wasm_dynamics"], 241)
        self.assertGreaterEqual(st["combined_exact_dynamics"], st["exact_primitive_dynamics"])
        self.assertTrue((ATLAS_ROOT / "laws.json").is_file(), "laws.json must exist in repo")
        self.assertTrue((ATLAS_ROOT / "lowering_contracts.json").is_file(), "lowering_contracts.json must exist in repo")
        self.assertEqual(st["laws"], 51)
        self.assertEqual(
            st["laws_by_kind"],
            {"wall_law": 2, "instance_binding": 3, "law_formula": 46},
        )
        self.assertEqual(st["lowering_contracts"], 6)
        self.assertEqual(
            st["lowering_contracts_by_layer"],
            {"L4_machine_refinement": 5, "L4_meta_index": 1},
        )
        self.assertEqual(sum(st["arch_layers"].values()), st["dynamics"])
        self.assertEqual(
            st["arch_layers"],
            {
                "L1_primitive": 117,
                "L2_combinator": 53,
                "L3_law": 51,
                "L4_contract": 6,
                "unrepresented": 20,
            },
        )
        # Every L2 entry rests on a name made for it, not on a word Chinese already had.
        self.assertEqual(st["named_only_dynamics"], st["arch_layers"]["L2_combinator"])
        self.assertEqual(st["arch_layers"]["L1_primitive"], st["exact_primitive_dynamics"])
        self.assertEqual(st["arch_layers"]["unrepresented"], st["unrepresented_dynamics"])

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
        res = atlas_tool.validate_atlas(
            ATLAS_ROOT,
            FORMAL_DAO,
            strict_topology=True,
        )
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
        comp1 = atlas_tool.render_components(res)
        bases1 = atlas_tool.render_bases(res)
        for name, rendered in (("coverage_report.md", cov1), ("atlas_explorer.html", html1), ("components.md", comp1),
                               ("bases.md", bases1), ("expectation.md", atlas_tool.render_expectation(res))):
            self.assertTrue((ATLAS_ROOT / "views" / name).read_text(encoding="utf-8") == rendered,
                            msg=f"stale {name}, run atlas_tool.py render")

        # Zero external CDN URLs
        self.assertIsNone(re.search(r"https?://", html1), "HTML must have zero external URLs")

        # All 7 interactive offline tabs present
        for tab_id, label in (
            ("tab-glyphs", "字谱视图"),
            ("tab-dynamics", "道核与动力学关系"),
            ("tab-polyphony", "多音破音专列"),
            ("tab-hazards", "跨代混用红线"),
            ("tab-compounds", "复合与文言范例"),
            ("tab-resolver", "文句试解"),
            ("tab-laws", "律句与执核层"),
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
        leaves = {m for d in embedded["dynamics"] for m in d["modules"]}
        self.assertEqual(embedded["stats"]["covered_leaf_modules"], len(leaves))
        self.assertEqual(set(embedded["stats"]["reexport_modules"]), self.LIVE_MODULES - leaves)
        # Keep the constructive result and the limits on its scope visible together.
        dynamics = {d["id"]: d for d in embedded["dynamics"]}
        caveats = embedded["stats"]["module_caveats"]
        self.assertEqual(caveats["Dao.Alignment.Quarantined.ChangeEvidence"], ["quarantined", "retracted"])
        self.assertEqual(caveats["Dao.Alignment.Quarantined.SharedPulse"], ["quarantined", "narrowed"])
        self.assertEqual(caveats["Dao.Alignment.Quarantined.SwitchCapacity"], ["quarantined", "narrowed"])
        self.assertIn("quarantined", caveats["Dao.Alignment.Quarantined.OssCommitSplitBridge"])
        self.assertIn("DE-36", dynamics["D-ALN-038"]["summary"])
        self.assertIn("历史注，适用范围见上方说明", html1)
        laws = {law["id"]: law for law in embedded["laws"]}
        self.assertNotIn("Dao.Alignment.Quarantined.OssCommitSplitBridge", dynamics["D-XMOD-008"]["modules"])
        self.assertFalse(any(a.startswith("Dao.Alignment.OssCommitSplitBridge.") for a in laws["LAW-001"]["lean_anchors"]))
        self.assertIn("Dao.Alignment.OssCommitSplitBridge.ossW0RefutesExactCert", laws["LAW-005"]["lean_anchors"])
        links = {(r["from"], r["to"]) for r in embedded["dynamic_relations"] if r["evidence"] == "lean_import"}
        self.assertLessEqual({("D-ALN-001", "D-ALN-024"), ("D-CORE-091", "D-ALN-024")}, links)
        for did, module, anchors in (
            ("D-CORE-011", "Dao.Core.Communication.Segments",
             ("liveIffHandoffInterior", "upperLiveIffReturns", "Countermodel.neverReturns")),
            ("D-CORE-011", "Dao.Core.Communication.Completion",
             ("PoolCycle.upperLiveAtHigh",)),
            ("D-CORE-014", "Dao.Core.Kernel.FiniteResponse",
             ("ask", "solve", "repairIff", "onDemandIff", "sharp", "sharedIff")),
            ("D-CORE-014", "Dao.Core.Kernel.ResponseDiagnosis",
             ("Obstruction.Irreducible", "Obstruction.shrink", "Pointwise", "repairableIff", "diagnose")),
            ("D-CORE-031", "Dao.Core.Communication.RepairEvidence", ("alwaysWrite", "Selective", "askSecondIff")),
            ("D-CORE-056", "Dao.Core.Structure.Carrier",
             ("QuoteSeam.wellStratified", "CarrierBijection")),
            ("D-CORE-056", "Dao.Core.WenSemantics.SituationOperator",
             ("refinesLabelSwapEquiv", "refinesImpliesNonEmpty")),
            ("D-CORE-062", "Dao.Core.Kernel.FiniteReading", ("solve", "extendIff", "extraIff")),
            ("D-ALN-001", "Dao.Alignment.Theory.TimelyObservation",
             ("timelyObservationPointwiseFiniteIff", "timelyObservationSplitsIff")),
            ("D-ALN-023", "Dao.Alignment.Governance.VoteHandoff",
             ("sameAfterMail", "reauthorizeIff", "TwoSeats.tallyFails",
              "TwoSeats.bitAtOne", "TwoSeats.bitAloneFails")),
            ("D-ALN-024", "Dao.Alignment.Runtime.VerdictAdapters",
             ("ofProbeVerdict_obstruct_iff", "ofProbeVerdict_blocked_obstruct", "alignmentHardBreachesMapToObstruct")),
            ("D-ALN-060", "Dao.Alignment.Theory.GenesisSeamBridge",
             ("keepViableIffAffordable", "keepUpkeepBoundaryWitness", "coupledDropViableIff")),
        ):
            self.assertIn(module, dynamics[did]["modules"])
            for anchor in anchors:
                self.assertIn(f"{module}.{anchor}", dynamics[did]["lean_anchors"])
        applications = {
            r["to"] for r in embedded["dynamic_relations"]
            if r["from"] == "D-CORE-014" and r["evidence"] == "lean_import"
        }
        self.assertLessEqual({"D-CORE-031", "D-ALN-001"}, applications)
        self.assertEqual(embedded["stats"]["dynamics_by_rank"]["CrossRank"], 12)
        self.assertEqual(len(embedded["dynamics"]), res["stats"]["dynamics"])
        self.assertEqual(len(embedded["dynamic_relations"]), res["stats"]["dynamic_relations"])
        self.assertIn("pairs_red", embedded)
        self.assertIn("pairs_yellow", embedded)
        self.assertIn("laws", embedded)
        self.assertIn("lowering_contracts", embedded)
        self.assertEqual(len(embedded["laws"]), 51)
        self.assertEqual(len(embedded["lowering_contracts"]), 6)
        self.assertIn("dynamic_arch_layer", embedded)
        self.assertEqual(len(embedded["dynamic_arch_layer"]), res["stats"]["dynamics"])

        # Verify inline JS parses cleanly with node --check
        scripts = re.findall(r"<script(?:\s+[^>]*)?>(.*?)</script>", html1, re.S)
        self.assertEqual(len(scripts), 2)
        with tempfile.NamedTemporaryFile("w", suffix=".js", encoding="utf-8") as tf:
            tf.write(scripts[1])
            tf.flush()
            chk = subprocess.run(["node", "--check", tf.name], capture_output=True, text=True, check=False)
            self.assertEqual(chk.returncode, 0, msg=chk.stderr)

        # Safe escaping check: HTML script JSON never contains raw </script> or unescaped <
        self.assertNotIn("<", m.group(1))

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
            [sys.executable, "-B", "-O", str(TOOL), "query", "--module", "Dao.Core.Kernel.Unfolding"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc2.returncode, 0, msg=proc2.stderr)
        self.assertIn("D-CORE-001", proc2.stdout)


    def test_component_index_and_reverse_lookup(self) -> None:
        res = atlas_tool.validate_atlas(ATLAS_ROOT, FORMAL_DAO)
        self.assertTrue(res["ok"], msg=res["errors"])

        def ask(**kw: str) -> dict:
            base = dict.fromkeys(("char", "pinyin", "era", "stratum", "dynamic", "module", "component", "rest", "anchor"))
            return atlas_tool.query_atlas(res, argparse.Namespace(**{**base, "hazards": False, **kw}))

        rows = {r["char"]: r for r in ask(component="走之")["components"]}
        self.assertEqual(len(rows), 260)
        self.assertEqual(rows["迭"]["rest"], "失")
        # Every character of this group that has a glyph entry is reachable, and a variant finds its main form.
        self.assertEqual(rows["達"]["mappings"], rows["达"]["mappings"])
        self.assertIn("Dao.Core.Kernel.Unfolding.Reach", rows["達"]["mappings"][0]["lean_anchors"])
        self.assertFalse(rows["逼"]["in_atlas"])
        self.assertEqual({r["char"] for r in ask(rest="失")["components"]}, {"迭"})

        found = ask(anchor="Unfolding.Reach")["anchor"]
        self.assertEqual({m["sense_id"] for m in found["mappings"]}, {"达@dá@H4", "通@tōng@H1#1"})
        found = ask(anchor="irrevCutEscapesRollback")["anchor"]
        self.assertEqual([(e["from"][0], e["to"][0]) for e in found["inter_edges"]], [("退", "返")])
        found = ask(anchor="GoingOn.Doing.goesOnIff")["anchor"]
        self.assertEqual([c["form"] for c in found["compounds"]], ["回归"])
        # A basic character gives its senses, words and proved relations; a word gives its own reading.
        self.assertTrue(ask(base="失")["bases"][0]["relations"])
        self.assertEqual([(c["char"], [w["sense"] for w in c["words"]]) for c in ask(base="复合")["bases"]], [("复", ["复3", "复1"])])
        self.assertTrue(ask(anchor="SelfKeeping.atOnceOrNever")["anchor"]["base_relations"])
        # A word that weighs expectation against fact gives itself, its relations, compounds and misfits.
        found = ask(expectation="岂")["expectation"]
        self.assertEqual(found[0]["group"], "驳回")
        self.assertLessEqual({"已证", "收回"}, {x["status"] for x in found if "status" in x})
        self.assertIn("why", ask(expectation="乃")["expectation"][-1])
        # A warning that merely names a declaration is kept apart from a correspondence.
        closed = ask(anchor="Observation.Closed")["anchor"]
        self.assertIn("相@xiàng@H2", {m["sense_id"] for m in closed["named_in_notes"]})
        self.assertNotIn("相@xiàng@H2", {m["sense_id"] for m in closed["mappings"]})


class AtlasValidationGatesTest(unittest.TestCase):
    def test_exact_anchor_gates(self) -> None:
        for where in ("sense_to_dynamic", "inter_glyph", "compounds"):
            for anchors, message in (
                (["Dao.Core.Mini.step"], None),
                (["Dao.Core.Mini.noSuchName"], "Lean anchor not found"),
                (["Dao.Core.Mini.hiddenHelper"], "private/local"),
                (["Dao.Core.Mini.step", "Dao.Core.Mini.step"], "duplicate entries"),
                ([], "non-empty list"),
            ):
                with self.subTest(where=where, anchors=anchors), tempfile.TemporaryDirectory() as td:
                    atlas, formal = _make_mini_fixture(Path(td))
                    path = atlas / "compounds.json" if where == "compounds" else atlas / "edges" / f"{where}.json"
                    obj = json.loads(path.read_text(encoding="utf-8"))
                    if where == "sense_to_dynamic":
                        entry = obj["mappings"][0]
                    elif where == "compounds":
                        entry = {"form": "分分", "kind": "reduplication", "parts": ["分@fēn@H1"], "meaning": "x",
                                 "dynamic_ids": ["D-CORE-001"]}
                        obj["compounds"].append(entry)
                    else:
                        entry = {"from": "分@fēn@H1", "to": "分@fèn@H1", "type": "dual_of", "note": "x"}
                        obj["edges"].append(entry)
                    entry["lean_anchors"] = anchors
                    _write_json(path, obj)
                    errors = atlas_tool.validate_atlas(atlas, formal)["errors"]
                    if message is None:
                        self.assertEqual(errors, [])
                    else:
                        self.assertTrue(any(message in e for e in errors), errors)

    def test_exact_anchor_must_come_from_the_dynamics_own_modules(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            atlas, formal = _make_mini_fixture(Path(td))
            (formal / "Core" / "Other.lean").write_text(
                "namespace Dao.Core.Other\ntheorem elsewhere : True := trivial\nend Dao.Core.Other\n", encoding="utf-8")
            path = atlas / "edges" / "sense_to_dynamic.json"
            obj = json.loads(path.read_text(encoding="utf-8"))
            obj["mappings"][0]["lean_anchors"] = ["Dao.Core.Other.elsewhere"]
            _write_json(path, obj)
            errors = atlas_tool.validate_atlas(atlas, formal)["errors"]
            self.assertTrue(any("not found in the modules of D-CORE-001" in e for e in errors), errors)

    def test_component_gates(self) -> None:
        good = {"char": "切", "rest": "七"}
        for members, message in (
            ([good, {"char": "分", "rest": "八"}], None),
            ([good, good], "listed twice"),
            ([{"char": "切", "rest": ""}], "non-empty 'rest'"),
            ([{**good, "same_as": "初"}], "must name another member"),
            ([{**good, "same_as": "分"}, {"char": "分", "rest": "八", "same_as": "切"}], "not itself a variant"),
            ([{"char": "分", "rest": "八", "why_unmapped": "x"}], "does not apply"),
        ):
            with self.subTest(message=message), tempfile.TemporaryDirectory() as td:
                atlas, formal = _make_mini_fixture(Path(td))
                _write_json(atlas / "components.json", {
                    "schema_version": "wen-atlas-components-v1",
                    "groups": [{"component": "刀", "aliases": ["刂"], "scope": "x", "note": "x", "members": members}],
                })
                errors = atlas_tool.validate_atlas(atlas, formal)["errors"]
                if message is None:
                    self.assertEqual(errors, [])
                else:
                    self.assertTrue(any(message in e for e in errors), errors)

    def test_expectation_relations_name_a_law_that_exists(self) -> None:
        proved = {"chars": ["岂"], "status": "已证", "says": "x", "needs": "x", "sentence": "x", "wen_anchors": ["a.gwen#real_law"]}
        for change, message in (
            ({}, None),
            ({"wen_anchors": ["a.gwen#real"]}, "no such 律"),
            ({"wen_anchors": ["a.gwen#only_defined"]}, "no such 律"),
            ({"wen_anchors": ["b.gwen#real_law"]}, "no such 律"),
            ({"wen_anchors": []}, "names the 律"),
            ({"status": "收回"}, "names the 律"),
            ({"status": "x"}, "unknown status"),
            ({"says": ""}, "empty field"),
        ):
            with self.subTest(change=change), tempfile.TemporaryDirectory() as td:
                atlas, formal = _make_mini_fixture(Path(td))
                chapters = atlas.parent / "examples" / "general"
                chapters.mkdir(parents=True)
                (chapters / "a.gwen").write_text("定义 甲|only_defined : 理境 := 真。\n律曰 乙|real_law : 真 证 := 真立。\n", encoding="utf-8")
                _write_json(atlas / "expectation.json", {
                    "schema_version": "wen-atlas-expectation-v1", "note": "x", "gaps": [], "parts": [], "words": [],
                    "compounds": [], "misfits": [], "relations": [{**proved, **change}]})
                errors = atlas_tool.validate_atlas(atlas, formal)["errors"]
                self.assertTrue(errors == [] if message is None else any(message in e for e in errors), errors)

    def test_base_gates(self) -> None:
        word = {"form": "分手", "sense": "分1", "partner": "手", "join": "带后", "adds": "x", "verdict": "推出一半", "meaning": "x"}
        rel = {"chars": ["分", "合"], "says": "x", "needs": "x", "lean_anchors": ["Dao.Core.Mini.step"],
               "dynamic_ids": ["D-CORE-001"]}
        for word_change, rel_change, message in (
            ({}, {}, None),
            ({"form": "离开"}, {}, "two characters with 分"),
            ({"sense": "分9"}, {}, "unknown sense"),
            ({"join": "x"}, {}, "invalid join"),
            ({"sense": "无", "verdict": "推得出", "adds": "无"}, {}, "cannot be derived"),
            ({"verdict": "推得出"}, {}, "exactly when"),
            ({"form": "分手（一）"}, {}, None),
            ({"adds": ""}, {}, "empty adds"),
            ({}, {"chars": ["分"]}, "at least two"),
            ({}, {"lean_anchors": ["Dao.Core.Mini.noSuchName"]}, "Lean anchor not found"),
            ({}, {"lean_anchors": ["Dao.Core.Mini.hiddenHelper"]}, "private/local"),
        ):
            with self.subTest(message=message), tempfile.TemporaryDirectory() as td:
                atlas, formal = _make_mini_fixture(Path(td))
                sense = lambda c: {"id": f"{c}1", "says": "x", "unsaid": "x"}
                _write_json(atlas / "bases.json", {
                    "schema_version": "wen-atlas-bases-v1", "note": "x", "gaps": [],
                    "characters": [{"char": "分", "senses": [sense("分")], "words": [{**word, **word_change}]},
                                   {"char": "合", "senses": [sense("合")], "words": [{**word, "form": "合手", "sense": "合1"}]}],
                    "relations": [{**rel, **rel_change}],
                })
                errors = atlas_tool.validate_atlas(atlas, formal)["errors"]
                if message is None:
                    self.assertEqual(errors, [])
                else:
                    self.assertTrue(any(message in e for e in errors), errors)

    def test_parser_reads_declarations_inside_mutual_blocks(self) -> None:
        public, private = atlas_tool.parse_lean_declarations(
            "namespace A\n"
            "mutual\n"
            "  theorem inBlock : True := by\n"
            "    exact trivial\n"
            "  private def hidden : Nat := 0\n"
            "end\n"
            "theorem after : True := by\n"
            "  have def' := trivial\n"
            "  exact def'\n"
            "  theorem indentedOutside : True := trivial\n"
            "end A\n"
        )
        self.assertEqual(public, {"A.inBlock", "A.after"})
        self.assertEqual(private, {"A.hidden"})

    def test_mini_fixture_passes(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            atlas, formal = _make_mini_fixture(Path(td))
            res = atlas_tool.validate_atlas(atlas, formal)
            self.assertTrue(res["ok"], msg=res["errors"])
            self.assertEqual(res["stats"]["pairs_green"], 1)

    def test_caveats_follow_layer_policy_and_claim_scope_independently(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            atlas, formal = _make_mini_fixture(Path(td))
            layers = formal.parent / "layers.toml"
            layers.write_text('[policy]\nquarantined_modules = ["Dao.Core.Mini"]\n', encoding="utf-8")
            source = formal / "Core" / "Mini.lean"
            src = source.read_text(encoding="utf-8")
            source.write_text("-- STATUS 2026-12-21: RETRACTED\n" + src, encoding="utf-8")
            result = atlas_tool.validate_atlas(atlas, formal)
            self.assertTrue(any("module_caveats drift" in e for e in result["errors"]))

            path = atlas / "dynamics_catalog.json"
            catalog = json.loads(path.read_text(encoding="utf-8"))
            tags = {"Dao.Core.Mini": ["quarantined", "retracted"]}
            catalog["module_caveats"] = tags
            _write_json(path, catalog)
            result = atlas_tool.validate_atlas(atlas, formal)
            self.assertTrue(result["ok"], result["errors"])
            self.assertIn("`Dao.Core.Mini` **quarantined** **retracted**", atlas_tool.render_coverage_report(result))
            args = Namespace(module="Dao.Core.Mini", dynamic=None, hazards=False,
                             char=None, pinyin=None, era=None, stratum=None)
            self.assertEqual(atlas_tool.query_atlas(result, args)["dynamics"][0]["module_caveats"], tags)
            reading = resolve_wen.resolve_text("分", resolve_wen.load_resolver_data(atlas), {"分@fēn@H1"})
            self.assertEqual(reading["module_caveats"], tags)

            source.write_text("-- STATUS 2026-12-21: NARROWED\n" + src, encoding="utf-8")
            self.assertFalse(atlas_tool.validate_atlas(atlas, formal)["ok"])
            source.write_text("-- STATUS 2026-12-21: RETRACTED\n" + src, encoding="utf-8")
            layers.write_text("[policy]\nquarantined_modules = []\n", encoding="utf-8")
            self.assertFalse(atlas_tool.validate_atlas(atlas, formal)["ok"])

    def test_only_pure_imports_are_exempt_from_leaf_coverage(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            atlas, formal = _make_mini_fixture(Path(td))
            entry = formal / "Core" / "Entry.lean"
            imports = (
                "module prelude public import /-! docs /- def fake := 0 -/ -/\n"
                "Dao.Core.«Mini» meta import all«Dao».Core.Mini -- index\n"
            )
            entry.write_text(imports, encoding="utf-8")
            res = atlas_tool.validate_atlas(atlas, formal)
            self.assertTrue(res["ok"], msg=res["errors"])
            self.assertEqual(res["stats"]["reexport_modules"], ["Dao.Core.Entry"])
            self.assertEqual(res["live_modules"], ["Dao.Core.Mini"])
            for src in ("-- empty", imports + "private def x := 0", imports + "example : True := trivial"):
                with self.subTest(src=src):
                    entry.write_text(src, encoding="utf-8")
                    res = atlas_tool.validate_atlas(atlas, formal)
                    self.assertFalse(res["ok"])
                    self.assertIn("Dao.Core.Entry", res["live_modules"])
            entry.write_text("import Dao.Core.Missing", encoding="utf-8")
            res = atlas_tool.validate_atlas(atlas, formal)
            self.assertTrue(any("missing re-export targets" in e for e in res["errors"]))

    def test_static_gate_warns_about_modules_without_an_entry(self) -> None:
        sys.path.insert(0, str(REPO_ROOT / "wen" / "scripts"))
        try:
            import cutover_verify
        finally:
            sys.path.pop(0)
        with tempfile.TemporaryDirectory() as td:
            root = Path(td).resolve()
            self.assertIn("atlas not checked", cutover_verify.atlas_warnings(root)[0])
            atlas, formal = _make_mini_fixture(root)
            (root / "wen").mkdir()
            atlas = atlas.rename(root / "wen" / "atlas")
            shutil.copytree(ATLAS_ROOT / "scripts", atlas / "scripts", ignore=shutil.ignore_patterns("__pycache__"))
            (root / "formal" / "scripts").mkdir()
            for script in ("lean_source.py", "check_architecture.py"):
                shutil.copy(REPO_ROOT / "formal" / "scripts" / script, root / "formal" / "scripts")
            self.assertEqual(cutover_verify.atlas_warnings(root), [])

            extra = formal / "Core" / "Extra.lean"
            extra.write_text("namespace Dao.Core.Extra\ndef extra := 1\nend Dao.Core.Extra\n", encoding="utf-8")
            self.assertEqual(
                cutover_verify.atlas_warnings(root), ["1 Lean module(s) with no atlas entry: Dao.Core.Extra"]
            )
            extra.unlink()

            path = atlas / "dynamics_catalog.json"
            text = path.read_text(encoding="utf-8")
            path.write_text(text.replace("Dao.Core.Mini.step", "Dao.Core.Mini.gone"), encoding="utf-8")
            self.assertIn("other errors", cutover_verify.atlas_warnings(root)[0])
            (atlas / "scripts" / "atlas_tool.py").write_text("raise SystemExit(1)\n", encoding="utf-8")
            self.assertIn("atlas not checked", cutover_verify.atlas_warnings(root)[0])

    def test_each_leaf_contributes_an_anchor_even_when_namespaces_are_shared(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            atlas, formal = _make_mini_fixture(Path(td))
            (formal / "Core" / "Extra.lean").write_text(
                "namespace Dao.Core.Mini\ndef extra := 1\nend Dao.Core.Mini\n", encoding="utf-8"
            )
            path = atlas / "dynamics_catalog.json"
            cat = json.loads(path.read_text(encoding="utf-8"))
            cat["total_leaf_modules"] = 2
            cat["modules"].append("Dao.Core.Extra")
            cat["dynamics"][0]["modules"].append("Dao.Core.Extra")
            _write_json(path, cat)
            res = atlas_tool.validate_atlas(atlas, formal)
            self.assertTrue(any("without a public anchor" in e and "Dao.Core.Extra" in e for e in res["errors"]))
            cat["dynamics"][0]["lean_anchors"].append("Dao.Core.Mini.extra")
            _write_json(path, cat)
            res = atlas_tool.validate_atlas(atlas, formal)
            self.assertTrue(res["ok"], msg=res["errors"])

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
            _write_json(atlas / "edges" / "sense_to_dynamic.json", {"schema_version": "wen-atlas-s2d-v1", "mappings": [
                {"sense_id": sid, "dynamic_id": "D-CORE-001", "fit": "partial_facet", "note": "Fixture."}
                for sid in ("分@fēn@H1#1", "分@fēn@H1#2")
            ]})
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

    def test_rejects_mapped_status_without_a_mapping(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            atlas, formal = _make_mini_fixture(Path(td))
            _write_json(atlas / "edges" / "sense_to_dynamic.json", {"schema_version": "wen-atlas-s2d-v1", "mappings": []})
            res = atlas_tool.validate_atlas(atlas, formal)
            self.assertTrue(any("marked mapped but no mapping names it" in e for e in res["errors"]))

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
            # In strict_topology mode, degree-0 dynamic in dynamic_relations fails
            self.assertFalse(res_ok["ok"])
            self.assertTrue(any("isolated dynamic" in e for e in res_ok["errors"]))

            # Connect dynamic via valid dynamic_relations.json (2-dynamic fixture)
            (formal / "Core" / "Mini2.lean").write_text(
                "namespace Dao.Core.Mini2\ntheorem ok2 : True := trivial\nend Dao.Core.Mini2\n",
                encoding="utf-8",
            )
            cat = json.loads((atlas / "dynamics_catalog.json").read_text(encoding="utf-8"))
            cat["total_leaf_modules"] = 2
            cat["modules"].append("Dao.Core.Mini2")
            cat["dynamics"].append(
                {
                    "id": "D-CORE-002",
                    "rank": "Core",
                    "family": "01_unfolding_time",
                    "title": "迷你二",
                    "summary": "Second mini dynamic.",
                    "modules": ["Dao.Core.Mini2"],
                    "lean_anchors": ["Dao.Core.Mini2.ok2"],
                    "pillar": "none",
                    "wall": "none",
                    "axiom_tier": "zero",
                }
            )
            _write_json(atlas / "dynamics_catalog.json", cat)
            _write_json(
                atlas / "edges" / "dynamic_relations.json",
                {
                    "schema_version": "wen-atlas-dynrel-v1",
                    "relations": [
                        {
                            "from": "D-CORE-001",
                            "to": "D-CORE-002",
                            "type": "composes_with",
                            "evidence": "lean_import",
                            "note": "Test relation.",
                        }
                    ],
                },
            )
            res_ok2 = atlas_tool.validate_atlas(atlas, formal, strict_topology=True)
            self.assertTrue(res_ok2["ok"], msg=res_ok2["errors"])

    def test_dynamic_relations_negative_gates(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            atlas, formal = _make_mini_fixture(Path(td))
            _write_json(
                atlas / "edges" / "dynamic_relations.json",
                {
                    "schema_version": "wen-atlas-dynrel-v1",
                    "relations": [
                        {
                            "from": "D-CORE-001",
                            "to": "D-CORE-001",
                            "type": "dual_of",
                            "evidence": "math_dual",
                            "note": "self loop",
                        },
                        {
                            "from": "D-CORE-001",
                            "to": "D-CORE-999",
                            "type": "refines",
                            "evidence": "lean_refines",
                            "note": "dangling",
                        },
                    ],
                },
            )
            res = atlas_tool.validate_atlas(atlas, formal)
            self.assertFalse(res["ok"])
            errs = "\n".join(res["errors"])
            self.assertIn("self-loop in dynamic_relations", errs)
            self.assertIn("dangling dynamic_relations 'to' dynamic_id", errs)

    def test_compound_fit_and_combined_precision_coverage(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            atlas, formal = _make_mini_fixture(Path(td))
            (formal / "Core" / "Mini2.lean").write_text(
                "namespace Dao.Core.Mini2\ntheorem ok2 : True := trivial\nend Dao.Core.Mini2\n",
                encoding="utf-8",
            )
            cat = json.loads((atlas / "dynamics_catalog.json").read_text(encoding="utf-8"))
            cat["total_leaf_modules"] = 2
            cat["modules"].append("Dao.Core.Mini2")
            cat["dynamics"].append(
                {
                    "id": "D-CORE-002",
                    "rank": "Core",
                    "family": "01_unfolding_time",
                    "title": "组合目标",
                    "summary": "Covered only by exact_combinator compound.",
                    "modules": ["Dao.Core.Mini2"],
                    "lean_anchors": ["Dao.Core.Mini2.ok2"],
                    "pillar": "none",
                    "wall": "none",
                    "axiom_tier": "zero",
                }
            )
            _write_json(atlas / "dynamics_catalog.json", cat)
            _write_json(
                atlas / "compounds.json",
                {
                    "schema_version": "wen-atlas-compounds-v1",
                    "compounds": [
                        {
                            "form": "分分",
                            "kind": "reduplication",
                            "fit": "exact_combinator",
                            "parts": ["分@fēn@H1"],
                            "meaning": "Exact combinator test.",
                            "dynamic_ids": ["D-CORE-002"],
                            "lean_anchors": ["Dao.Core.Mini2.ok2"],
                        }
                    ],
                    "specimens": [],
                },
            )
            res = atlas_tool.validate_atlas(atlas, formal)
            self.assertTrue(res["ok"], msg=res["errors"])
            st = res["stats"]
            self.assertEqual(st["exact_primitive_dynamics"], 1)
            self.assertEqual(st["exact_combinator_dynamics"], 1)
            self.assertEqual(st["combined_exact_dynamics"], 2)
            self.assertEqual(st["named_only_dynamics"], 0)

            # An exact word must name its declaration, unless the form was made for the dynamic.
            cobj = json.loads((atlas / "compounds.json").read_text(encoding="utf-8"))
            del cobj["compounds"][0]["lean_anchors"]
            _write_json(atlas / "compounds.json", cobj)
            bare = atlas_tool.validate_atlas(atlas, formal)
            self.assertTrue(any("needs lean_anchors" in e for e in bare["errors"]))
            cobj["compounds"][0]["coined"] = True
            _write_json(atlas / "compounds.json", cobj)
            named = atlas_tool.validate_atlas(atlas, formal)
            self.assertTrue(named["ok"], msg=named["errors"])
            self.assertEqual(named["stats"]["named_only_dynamics"], 1)

            # Invalid fit rejected
            cobj = json.loads((atlas / "compounds.json").read_text(encoding="utf-8"))
            cobj["compounds"][0]["fit"] = "bogus_fit"
            _write_json(atlas / "compounds.json", cobj)
            res_bad = atlas_tool.validate_atlas(atlas, formal)
            self.assertFalse(res_bad["ok"])
            self.assertTrue(any("invalid fit=" in e for e in res_bad["errors"]))


class ResolverTest(unittest.TestCase):
    def test_check_specimens_and_cli_delegate(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(ATLAS_ROOT / "scripts" / "resolve_wen.py"), "--check-specimens", "--json"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr + proc.stdout)
        chk = json.loads(proc.stdout)
        self.assertTrue(chk["ok"])
        self.assertEqual(chk["passed"], 20)
        self.assertEqual(chk["total"], 20)

        proc2 = subprocess.run(
            [sys.executable, "-B", "-O", str(TOOL), "resolve", "--text", "度以度之", "--json"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc2.returncode, 0, msg=proc2.stderr + proc2.stdout)
        out = json.loads(proc2.stdout)
        sids = [t.get("sense_id") for t in out["tokens"]]
        self.assertEqual(sids, ["度@dù@H1", "以@yǐ@H1", "度@duó@H1", "之@zhī@H1#2"])

    def test_polyphonic_compound_and_bare_hazard_disambiguation(self) -> None:
        data = resolve_wen.load_resolver_data(ATLAS_ROOT)
        cases = {
            "闭而无补": ("闭@bì@H1", 0),
            "象闭可读": ("闭@bì@H4", 1),
            "应之": ("应@yìng@H1", 0),
            "应当": ("应@yīng@H2", 0),
            "藏于藏": ("藏@cáng@H1", 0),
            "省约与自省": ("省@shěng@H1", 0),
        }
        for txt, (expected_sid, idx) in cases.items():
            res = resolve_wen.resolve_text(txt, data)
            self.assertEqual(res["tokens"][idx]["sense_id"], expected_sid, msg=f"failed on {txt}")

        # Compound longest-match in 缝五缝
        r_seam = resolve_wen.resolve_text("缝五缝", data)
        self.assertEqual(r_seam["tokens"][0]["sense_id"], "缝@féng@H1")
        self.assertEqual(r_seam["tokens"][1]["kind"], "COMPOUND")
        self.assertEqual(r_seam["tokens"][1]["surface"], "五缝")

        # Bare polyphonic / hazard glyph triggers AMBIGUOUS_OPEN_LOCUS
        for bare in ("闭", "度"):
            rb = resolve_wen.resolve_text(bare, data)
            self.assertEqual(rb["ambiguous_count"], 1)
            self.assertEqual(rb["tokens"][0]["kind"], "AMBIGUOUS_OPEN_LOCUS")
            self.assertEqual(rb["tokens"][0]["status"], "未")

    def test_check_laws_cli_and_negative_cases(self) -> None:
        # Repo 51 L3 laws pass cleanly
        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(ATLAS_ROOT / "scripts" / "resolve_wen.py"), "--check-laws", "--json"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr + proc.stdout)
        chk = json.loads(proc.stdout)
        self.assertTrue(chk["ok"])
        self.assertEqual(chk["passed"], 51)
        self.assertEqual(chk["total"], 51)

        # Negative & shard test using live atlas glyphs via temp root
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "glyphs").mkdir()
            (root / "edges").mkdir()
            for gp in sorted((ATLAS_ROOT / "glyphs").glob("*.json")):
                (root / "glyphs" / gp.name).write_text(gp.read_text(encoding="utf-8"), encoding="utf-8")
            for name in ("dynamics_catalog.json", "compounds.json"):
                (root / name).write_text((ATLAS_ROOT / name).read_text(encoding="utf-8"), encoding="utf-8")
            for name in ("intra_glyph.json", "sense_to_dynamic.json"):
                (root / "edges" / name).write_text((ATLAS_ROOT / "edges" / name).read_text(encoding="utf-8"), encoding="utf-8")

            # Clean law in laws.json
            _write_json(
                root / "laws.json",
                {
                    "schema_version": "wen-atlas-laws-v1",
                    "laws": [
                        {
                            "id": "LAW-001",
                            "dynamic_id": "D-CORE-001",
                            "kind": "law_formula",
                            "title": "度以度之",
                            "text": "度以度之，闭而无补。",
                            "slots": {
                                "premises": "度以度之",
                                "mechanism": "闭而无补",
                                "conclusion": "象闭可读",
                            },
                            "sense_ids": ["度@dù@H1"],
                            "compound_forms": [],
                            "lean_anchors": [],
                            "note": "Clean fixture law.",
                        }
                    ],
                },
            )
            data_ok = resolve_wen.load_resolver_data(root)
            chk_ok = resolve_wen.check_laws(data_ok)
            self.assertTrue(chk_ok["ok"], msg=chk_ok)
            self.assertEqual(chk_ok["passed"], 1)

            # Ambiguous bare glyph in shard must FAIL even when sense_ids includes it
            _write_json(
                root / "laws_shard_01.json",
                {
                    "schema_version": "wen-atlas-laws-v1",
                    "laws": [
                        {
                            "id": "LAW-002",
                            "dynamic_id": "D-CORE-002",
                            "kind": "law_formula",
                            "title": "裸闭歧义",
                            "text": "闭",
                            "slots": {
                                "premises": "度以度之",
                                "mechanism": "闭而无补",
                                "conclusion": "象闭可读",
                            },
                            "sense_ids": ["闭@bì@H1"],
                            "compound_forms": [],
                            "lean_anchors": [],
                            "note": "Should trigger AMBIGUOUS_OPEN_LOCUS.",
                        }
                    ],
                },
            )
            data_sh = resolve_wen.load_resolver_data(root, include_shards=True)
            chk_bad = resolve_wen.check_laws(data_sh)
            self.assertFalse(chk_bad["ok"])
            self.assertEqual(chk_bad["passed"], 1)
            self.assertEqual(chk_bad["total"], 2)
            self.assertGreaterEqual(chk_bad["laws"][1]["ambiguous_count"], 1)

            # Unmapped CJK char inside slots must FAIL
            _write_json(
                root / "laws_shard_01.json",
                {
                    "schema_version": "wen-atlas-laws-v1",
                    "laws": [
                        {
                            "id": "LAW-003",
                            "dynamic_id": "D-CORE-003",
                            "kind": "law_formula",
                            "title": "未收字",
                            "text": "度以度之",
                            "slots": {
                                "premises": "度以度之",
                                "mechanism": "饕餮",
                                "conclusion": "象闭可读",
                            },
                            "sense_ids": [],
                            "compound_forms": [],
                            "lean_anchors": [],
                            "note": "Unmapped CJK in slots.mechanism.",
                        }
                    ],
                },
            )
            p_bad = subprocess.run(
                [sys.executable, "-B", "-O", str(ATLAS_ROOT / "scripts" / "resolve_wen.py"),
                 "--root", str(root), "--include-shards", "--check-laws", "--json"],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_bad.returncode, 1)
            out_bad = json.loads(p_bad.stdout)
            self.assertEqual(out_bad["laws"][1]["unmapped_chars"], ["饕", "餮"])


class Phase4ArchitectureTest(unittest.TestCase):
    def _make_two_dyn_fixture(self, tmp: Path) -> tuple[Path, Path]:
        atlas, formal = _make_mini_fixture(tmp)
        (formal / "Core" / "Mini2.lean").write_text(
            "namespace Dao.Core.Mini2\ntheorem ok2 : True := trivial\nend Dao.Core.Mini2\n",
            encoding="utf-8",
        )
        cat = json.loads((atlas / "dynamics_catalog.json").read_text(encoding="utf-8"))
        cat["total_leaf_modules"] = 2
        cat["modules"].append("Dao.Core.Mini2")
        cat["dynamics"].append(
            {
                "id": "D-CORE-002",
                "rank": "Core",
                "family": "01_unfolding_time",
                "title": "第二道核",
                "summary": "Unmapped by L1/L2, target for L3/L4 tests.",
                "modules": ["Dao.Core.Mini2"],
                "lean_anchors": ["Dao.Core.Mini2.ok2"],
                "pillar": "none",
                "wall": "none",
                "axiom_tier": "zero",
            }
        )
        _write_json(atlas / "dynamics_catalog.json", cat)
        return atlas, formal

    def test_laws_validation_negative_gates_and_shards(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            atlas, formal = self._make_two_dyn_fixture(Path(td))
            _write_json(
                atlas / "laws.json",
                {
                    "schema_version": "wen-atlas-laws-v1",
                    "laws": [
                        {
                            "id": "LAW-001",
                            "dynamic_id": "D-CORE-002",
                            "kind": "wall_law",
                            "title": "壁律误标",
                            "text": "分分",
                            "slots": {"premises": "分", "mechanism": "分", "conclusion": "分"},
                            "sense_ids": ["分@fēn@H1"],
                            "compound_forms": ["不存在词"],
                            "lean_anchors": ["Dao.Core.Mini.FakeAnchor"],
                            "note": "wall_law on wall=none + bad compound + fake anchor",
                        },
                        {
                            "id": "LAW-002",
                            "dynamic_id": "D-CORE-001",
                            "kind": "instance_binding",
                            "title": "缺见证",
                            "text": "分「专名」饕",
                            "slots": {"premises": "分", "mechanism": "分", "conclusion": "餮"},
                            "sense_ids": [],
                            "compound_forms": [],
                            "lean_anchors": ["Dao.Core.Mini.hiddenHelper"],
                            "note": "Missing instantiation_of/domain_witness, private anchor, non-atlas CJK",
                        },
                    ],
                },
            )
            _write_json(atlas / "lowering_contracts.json", {"schema_version": "wen-atlas-lowering-v1", "contracts": []})
            res = atlas_tool.validate_atlas(atlas, formal, strict_topology=True)
            self.assertFalse(res["ok"])
            errs = "\n".join(res["errors"])
            self.assertIn("wall_law dynamic D-CORE-002 must have wall != 'none'", errs)
            self.assertIn("dangling law compound_form='不存在词'", errs)
            self.assertIn("FakeAnchor", errs)
            self.assertIn("instance_binding requires valid 'instantiation_of'", errs)
            self.assertIn("instance_binding requires non-empty 'domain_witness'", errs)
            self.assertIn("private/local: Dao.Core.Mini.hiddenHelper", errs)
            self.assertIn("law LAW-002 field 'text' contains non-atlas CJK", errs)
            self.assertIn("law LAW-002 field 'slots.conclusion' contains non-atlas CJK", errs)

            # Valid law via laws_shard_01.json passes and promotes D-CORE-002 to L3_law
            _write_json(atlas / "laws.json", {"schema_version": "wen-atlas-laws-v1", "laws": []})
            _write_json(
                atlas / "laws_shard_01.json",
                {
                    "schema_version": "wen-atlas-laws-v1",
                    "laws": [
                        {
                            "id": "LAW-001",
                            "dynamic_id": "D-CORE-002",
                            "kind": "instance_binding",
                            "title": "分例绑定",
                            "text": "分「领域专名」一二",
                            "slots": {"premises": "分", "mechanism": "分", "conclusion": "分"},
                            "instantiation_of": "D-CORE-001",
                            "domain_witness": "Mini2.ok2 witness",
                            "sense_ids": ["分@fēn@H1"],
                            "compound_forms": [],
                            "lean_anchors": ["Dao.Core.Mini2.ok2"],
                            "note": "Valid instance_binding in shard.",
                        }
                    ],
                },
            )
            res_ok = atlas_tool.validate_atlas(atlas, formal, include_shards=True)
            self.assertTrue(res_ok["ok"], msg=res_ok["errors"])
            self.assertEqual(res_ok["stats"]["laws"], 1)
            self.assertEqual(res_ok["dynamic_arch_layer"]["D-CORE-001"], "L1_primitive")
            self.assertEqual(res_ok["dynamic_arch_layer"]["D-CORE-002"], "L3_law")

    def test_lowering_contracts_and_overlap_negative_gates(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            atlas, formal = self._make_two_dyn_fixture(Path(td))
            _write_json(
                atlas / "laws.json",
                {
                    "schema_version": "wen-atlas-laws-v1",
                    "laws": [
                        {
                            "id": "LAW-001",
                            "dynamic_id": "D-CORE-002",
                            "kind": "law_formula",
                            "title": "占位律",
                            "text": "分",
                            "slots": {"premises": "分", "mechanism": "分", "conclusion": "分"},
                            "sense_ids": [],
                            "compound_forms": [],
                            "lean_anchors": ["Dao.Core.Mini2.ok2"],
                            "note": "Triggers overlap with L4 contract.",
                        }
                    ],
                },
            )
            _write_json(
                atlas / "lowering_contracts.json",
                {
                    "schema_version": "wen-atlas-lowering-v1",
                    "contracts": [
                        {
                            "id": "L4-001",
                            "dynamic_id": "D-CORE-002",
                            "layer": "L4_machine_refinement",
                            "no_classical_glyph_by_design": False,
                            "title": "坏执核",
                            "lowering_of": ["D-CORE-999"],
                            "invariants": ["inv1"],
                            "lean_anchors": ["Dao.Core.Mini2.NoSuchDecl"],
                            "rationale": "Negative test contract.",
                        }
                    ],
                },
            )
            res = atlas_tool.validate_atlas(atlas, formal)
            self.assertFalse(res["ok"])
            errs = "\n".join(res["errors"])
            self.assertIn("no_classical_glyph_by_design must be literally true", errs)
            self.assertIn("dangling lowering_of dynamic_id='D-CORE-999'", errs)
            self.assertIn("NoSuchDecl", errs)
            self.assertIn("appears in both laws.json (LAW-001) and lowering_contracts.json (L4-001)", errs)

    def test_require_full_4layer_flag_and_populated_7tab_html(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            atlas, formal = self._make_two_dyn_fixture(Path(td))
            _write_json(atlas / "laws.json", {"schema_version": "wen-atlas-laws-v1", "laws": []})
            _write_json(atlas / "lowering_contracts.json", {"schema_version": "wen-atlas-lowering-v1", "contracts": []})

            # Fails when D-CORE-002 is unrepresented
            res_unrep = atlas_tool.validate_atlas(atlas, formal, require_full_4layer=True)
            self.assertFalse(res_unrep["ok"])
            self.assertTrue(any("require-full-4layer: 1 dynamic(s) unrepresented" in e for e in res_unrep["errors"]))

            # CLI flag also exits non-zero
            p_cli = subprocess.run(
                [sys.executable, "-B", "-O", str(TOOL), "validate",
                 "--root", str(atlas), "--formal-root", str(formal), "--require-full-4layer"],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_cli.returncode, 1)

            # Covering D-CORE-002 with an L4 contract makes --require-full-4layer PASS
            _write_json(
                atlas / "lowering_contracts.json",
                {
                    "schema_version": "wen-atlas-lowering-v1",
                    "contracts": [
                        {
                            "id": "L4-001",
                            "dynamic_id": "D-CORE-002",
                            "layer": "L4_meta_index",
                            "no_classical_glyph_by_design": True,
                            "title": "元索引契约",
                            "lowering_of": ["D-CORE-001"],
                            "invariants": ["roundtrip <script> safety"],
                            "lean_anchors": ["Dao.Core.Mini2.ok2"],
                            "rationale": "Pure index infrastructure.",
                        }
                    ],
                },
            )
            res_full = atlas_tool.validate_atlas(atlas, formal, require_full_4layer=True)
            self.assertTrue(res_full["ok"], msg=res_full["errors"])
            self.assertEqual(res_full["stats"]["unrepresented_dynamics"], 0)
            self.assertEqual(res_full["stats"]["arch_layers"]["L1_primitive"], 1)
            self.assertEqual(res_full["stats"]["arch_layers"]["L4_contract"], 1)

            # HTML explorer escapes <script> safely & parses cleanly in node --check
            html_out = atlas_tool.render_html_explorer(res_full)
            self.assertIn('id="tab-laws"', html_out)
            self.assertIn("no_classical_glyph_by_design", html_out)
            m = re.search(r'<script id="atlas-data" type="application/json">(.*?)</script>', html_out, re.S)
            self.assertIsNotNone(m)
            self.assertNotIn("<", m.group(1))
            scripts = re.findall(r"<script(?:\s+[^>]*)?>(.*?)</script>", html_out, re.S)
            self.assertEqual(len(scripts), 2)
            with tempfile.NamedTemporaryFile("w", suffix=".js", encoding="utf-8") as tf:
                tf.write(scripts[1])
                tf.flush()
                chk = subprocess.run(["node", "--check", tf.name], capture_output=True, text=True, check=False)
                self.assertEqual(chk.returncode, 0, msg=chk.stderr)

    def test_classical_keywords_absent_resilience_and_escaping(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            atlas, formal = self._make_two_dyn_fixture(root)
            snapshot_path = atlas / "classical_keywords_snapshot.json"
            # Confirm classical_keywords_snapshot.json does not exist in temp dir
            self.assertFalse(snapshot_path.exists())
            kw_empty = atlas_tool.load_classical_keywords(atlas)
            self.assertIsNone(kw_empty["schema_version"])
            self.assertEqual(kw_empty["keywords"], [])
            self.assertEqual(kw_empty["bindings"], [])

            res = atlas_tool.validate_atlas(atlas, formal)
            self.assertTrue(res["ok"], msg=res["errors"])
            html_out = atlas_tool.render_html_explorer(res)
            self.assertIsNone(re.search(r"https?://", html_out))
            self.assertIn('id="cw-preview-card"', html_out)
            m = re.search(r'<script id="atlas-data" type="application/json">(.*?)</script>', html_out, re.S)
            self.assertIsNotNone(m)
            embedded = json.loads(m.group(1))
            self.assertEqual(embedded["classical_keywords"]["keywords"], [])
            self.assertEqual(len(embedded["classical_presets"]), 4)

            # Write synthetic snapshot with HTML/script chars and duplicate keyword merging
            # to confirm static read-only parsing safely escapes output.
            snapshot_path.write_text(
                json.dumps(
                    {
                        "schema_version": "daoli-wen-skin-static-v1",
                        "bindings": [
                            {"keyword": "凡", "role": "ck_forall", "category": "keyword", "source": "daoli_wen_skin_lexer", "sense_id": "daoli_wen_skin_lexer:Ck::Forall", "styles": ["lexer"]},
                            {"keyword": "且", "role": "ck_and", "category": "keyword", "source": "daoli_wen_skin_lexer", "sense_id": "daoli_wen_skin_lexer:Ck::And", "styles": ["lexer"]},
                            {"keyword": "且", "role": "notation:合", "category": "notation_且", "source": "daoli_wen_skin_notation", "sense_id": "daoli_wen_skin_notation:合:且", "styles": ["notation"]},
                            {"keyword": "<script>alert(1)</script>", "role": "ck_law", "category": "keyword", "source": "daoli_wen_skin_lexer", "sense_id": "daoli_wen_skin_lexer:Ck::Law", "styles": ["lexer"]},
                            {"keyword": "同", "role": "notation:同", "category": "notation_关系", "source": "daoli_wen_skin_notation", "sense_id": "daoli_wen_skin_notation:同:关系", "styles": ["notation"]},
                            {"keyword": "<img src=x>", "role": "notation:XSS", "category": "notation_关系", "source": "daoli_wen_skin_notation", "sense_id": "daoli_wen_skin_notation:XSS:关系", "styles": ["notation"]},
                        ],
                    },
                    ensure_ascii=False,
                ),
                encoding="utf-8",
            )
            res2 = atlas_tool.validate_atlas(atlas, formal)
            self.assertTrue(res2["ok"], msg=res2["errors"])
            html2 = atlas_tool.render_html_explorer(res2)
            m2 = re.search(r'<script id="atlas-data" type="application/json">(.*?)</script>', html2, re.S)
            self.assertIsNotNone(m2)
            self.assertNotIn("<", m2.group(1))
            self.assertNotIn("<script>alert(1)</script>", html2)
            self.assertNotIn("<img src=x>", html2)
            emb2 = json.loads(m2.group(1))
            kw2 = emb2["classical_keywords"]
            self.assertEqual(kw2["schema_version"], "daoli-wen-skin-static-v1")
            self.assertEqual(
                kw2["keywords"],
                sorted(["<img src=x>", "<script>alert(1)</script>", "且", "凡", "同"]),
            )
            self.assertEqual(kw2["wenz_ir_mapping"]["凡"], "ck_forall")
            self.assertEqual(kw2["wenz_ir_mapping"]["同"], "notation:同")
            self.assertEqual(kw2["wenz_ir_mapping"]["<script>alert(1)</script>"], "ck_law")
            by_kw = {b["keyword"]: b for b in kw2["bindings"]}
            self.assertEqual(by_kw["凡"]["source"], "daoli_wen_skin_lexer")
            self.assertEqual(by_kw["且"]["source"], "daoli_wen_skin_lexer")
            self.assertEqual(by_kw["且"]["styles"], ["lexer", "notation"])
            self.assertEqual(by_kw["同"]["source"], "daoli_wen_skin_notation")
            self.assertEqual(by_kw["<img src=x>"]["source"], "daoli_wen_skin_notation")

    def test_tab6_classical_preview_markers_and_live_dom_roundtrip(self) -> None:
        res = atlas_tool.validate_atlas(
            ATLAS_ROOT,
            FORMAL_DAO,
            strict_topology=True,
        )
        self.assertTrue(res["ok"], msg=res["errors"])
        html_out = atlas_tool.render_html_explorer(res)
        self.assertIsNone(re.search(r"https?://", html_out))

        # Required Tab-6 additive UI markers, 3 styles, honest CLI pointers
        for marker in (
            'id="cw-preview-card"',
            'id="cw-style-toggle"',
            'id="cw-input"',
            'id="cw-output"',
            'id="cw-rt-badge"',
            'id="cw-swap-btn"',
            "墨经体 (mojing)",
            "浅近说理体 (sanwen)",
            "经说双层体 (jingshuo)",
            "不在浏览器中运行 Lean 或 WASM",
            "CARGO_BUILD_JOBS=2 cargo test --manifest-path wen/Cargo.toml -p daoli-wen-skin",
            "wen/atlas/classical_keywords_snapshot.json",
        ):
            self.assertIn(marker, html_out)
        for retired in (
            "verdict" + "_bridge.py",
            "STYLE_" + "COMPARISON.zh.md",
            "keyword_" + "bindings.json",
            "wen/classical/discourse/",
        ):
            self.assertNotIn(retired, html_out)

        m = re.search(r'<script id="atlas-data" type="application/json">(.*?)</script>', html_out, re.S)
        self.assertIsNotNone(m)
        self.assertNotIn("<", m.group(1))
        embedded = json.loads(m.group(1))
        ck = embedded["classical_keywords"]
        loaded = atlas_tool.load_classical_keywords(ATLAS_ROOT)
        self.assertEqual(ck, loaded)
        self.assertEqual(ck["schema_version"], "daoli-wen-skin-static-v1")
        self.assertEqual(len(ck["keywords"]), 58)
        self.assertEqual(ck["keywords"], sorted(set(ck["keywords"])))
        sources = {b["source"] for b in ck["bindings"]}
        self.assertEqual(sources, {"daoli_wen_skin_lexer", "daoli_wen_skin_notation"})
        preset_ids = [p["id"] for p in embedded["classical_presets"]]
        self.assertEqual(
            preset_ids,
            [
                "ad1_overlap_overclaim",
                "ad1_non_overlap_allow",
                "snow_crab_l3",
                "constitutional_brake_l3",
            ],
        )

        # Verify client-side JS runs cleanly in Node and round-trips AD1 presets across all 3 styles
        scripts = re.findall(r"<script(?:\s+[^>]*)?>(.*?)</script>", html_out, re.S)
        self.assertEqual(len(scripts), 2)
        node_driver = r"""
const fs = require("fs");
const html = fs.readFileSync(process.argv[1], "utf8");
const mJson = html.match(/<script id="atlas-data" type="application\/json">([\s\S]*?)<\/script>/);
const scripts = [...html.matchAll(/<script(?:\s+[^>]*)?>([\s\S]*?)<\/script>/g)].map(m => m[1]);
const data = JSON.parse(mJson[1]);
const els = new Map();
function makeEl(id) {
  const listeners = {};
  const el = {
    id, value: "", textContent: "", innerHTML: "", className: "", _attrs: {},
    classList: { _set: new Set(), toggle(){}, add(){}, remove(){}, contains(){return false;} },
    getAttribute(k) { return this._attrs[k] || ""; }, setAttribute(k, v) { this._attrs[k] = String(v); },
    addEventListener(ev, fn) { (listeners[ev] ||= []).push(fn); },
    dispatch(ev) { (listeners[ev] || []).forEach(fn => fn({ key: "Enter" })); },
    querySelectorAll() { return []; }, querySelector() { return null; }, appendChild() {}, add() {}, scrollIntoView() {},
  };
  els.set(id, el); return el;
}
const styleBtns = ["mojing", "sanwen", "jingshuo"].map(st => { const b = makeEl("s-"+st); b.setAttribute("data-style", st); return b; });
const presetBtns = data.classical_presets.map(p => { const b = makeEl("p-"+p.id); b.setAttribute("data-pid", p.id); return b; });
makeEl("atlas-data").textContent = mJson[1];
const cwPresetsEl = makeEl("cw-presets");
cwPresetsEl.querySelectorAll = (sel) => sel === ".cw-preset-btn" ? presetBtns : [];
new Function("document", "window", "Option", scripts[1])({
  getElementById: id => els.get(id) || makeEl(id),
  querySelectorAll: sel => sel === ".cw-style-btn" ? styleBtns : [],
  querySelector: () => makeEl("_q"), createElement: () => makeEl("_c"),
}, { addEventListener() {} }, function(){});
const badge = () => els.get("cw-rt-badge").textContent;
const warns = () => els.get("cw-warnings").innerHTML;
for (const pBtn of presetBtns) {
  for (const sBtn of styleBtns) {
    pBtn.dispatch("click"); sBtn.dispatch("click");
    const pid = pBtn.getAttribute("data-pid");
    if (pid.startsWith("ad1_")) {
      if (!badge().includes("往返一致")) throw new Error("forward rt fail: " + pid + " " + badge());
      els.get("cw-swap-btn").dispatch("click");
      if (!badge().includes("往返一致")) throw new Error("swap rt fail: " + pid + " " + badge());
    } else {
      if (!badge().includes("L3 结构有效")) throw new Error("l3 fail: " + pid + " " + badge());
    }
  }
}
const inp = els.get("cw-input");
inp.value = "境「误墙试」〔理〕：\n设：此举应当禁止。";
inp.dispatch("input");
if (!warns().includes("WALL_LEAK")) throw new Error("expected WALL_LEAK");
inp.value = "境「裸闭试」〔验〕：\n设：闭。";
inp.dispatch("input");
if (!warns().includes("AMBIGUOUS_OPEN_LOCUS")) throw new Error("expected AMBIGUOUS_OPEN_LOCUS");
inp.value = "境「<script>alert(1)</script>」〔理〕：\n设：此举应当<img src=x>禁止。";
inp.dispatch("input");
if (warns().includes("<script>") || warns().includes("<img")) throw new Error("unescaped html");
"""
        with tempfile.NamedTemporaryFile("w", suffix=".html", encoding="utf-8") as hf:
            hf.write(html_out)
            hf.flush()
            chk = subprocess.run(["node", "-e", node_driver, hf.name], capture_output=True, text=True, check=False)
            self.assertEqual(chk.returncode, 0, msg=chk.stderr + chk.stdout)


if __name__ == "__main__":
    unittest.main()
