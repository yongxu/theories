#!/usr/bin/env python3
"""Tests for wen/scripts/audit_native_def_graph.py.

Pure stdlib unittest; ZERO float literals or float() calls; ZERO bare assert
statements (safe under python3 -B -O); zero host-path leaks.
"""
from __future__ import annotations

import ast
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parents[2]
SCRIPTS_DIR = REPO_ROOT / "wen" / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import audit_native_def_graph as audit_mod  # noqa: E402


def _has_forbidden_host_path(text: str) -> bool:
    return ("/" + "Users/") in text or ("/" + "home/") in text


class TestAuditNativeDefGraph(unittest.TestCase):
    def test_comment_and_string_stripping_no_false_edges(self) -> None:
        src = """
        ; (出 用 透 假环 (理) () : 理境 := 假环)
        (子 U-STR|"测试;假环"|"test;cycle"
          (出 体 透 空 空归 (理) () : 理境)
          ; comment mentioning 乙 and 假引用
          (出 用 透 甲 (理) ([x : 空]) : 空 := x)
          (出 律 藏 乙 (理) ([x : 空]) : 空 := (甲 x))
        )
        """
        units = audit_mod.parse_wenz_units(src, file_rel="synthetic.wenz")
        self.assertEqual(len(units), 1)
        self.assertEqual(units[0].uid, "U-STR")
        self.assertEqual(units[0].zh_label, "测试;假环")

        res = audit_mod.audit_wenz_units(units)
        self.assertEqual(res["declarations_count"], 3)
        self.assertEqual(res["undefined_references_count"], 0)
        self.assertTrue(res["cycles"]["is_acyclic"])
        self.assertEqual(res["primitives"]["is_primitive_nodes"], ["空"])
        self.assertEqual(res["ranked_def"]["max_rank"], 2)
        self.assertEqual(res["ranked_def"]["per_stratum_counts"], {"0": 1, "1": 1, "2": 1})

    def test_synthetic_inductive_self_recursion_and_kinds(self) -> None:
        src = """
        (子 U-SYN|"合成"|"Synthetic"
          (出 体 透 空 空归 (理) () : 理境)
          (出 体 透 真 真归 (理) () : 理境
            (构 真立 () : 真))
          (出 体 透 数 数归 (理) () : (型 零)
            (构 数零 () : 数)
            (构 数继 ([n : 数]) : 数))
          (出 用 透 恒同 (理) ([x : 数]) : 数 := x)
          (出 用 藏 秘数 (理) () : 数 := (恒同 数零))
          (出 律 藏 秘数律 (理) () : 真 := 真立)
        )
        """
        units = audit_mod.parse_wenz_units(src, file_rel="syn_ind.wenz")
        res = audit_mod.audit_wenz_units(units)
        self.assertEqual(
            res["kind_counts"],
            {"定义": 1, "封藏": 1, "归纳": 3, "律": 1},
        )
        ind = res["inductive_self_recursion"]
        self.assertEqual(ind["total_inductives"], 3)
        self.assertEqual(ind["total_self_loop_inductives"], 2)
        self.assertEqual(ind["zero_ctor_inductives"], ["空"])
        self.assertEqual(ind["field_recursive_inductives"], ["数"])
        self.assertEqual(ind["return_type_only_inductives"], ["真"])

        self.assertTrue(res["cycles"]["is_acyclic"])
        self.assertEqual(res["cycles"]["non_inductive_self_cycles_count"], 0)
        self.assertEqual(res["cycles"]["multi_node_sccs_count"], 0)
        self.assertEqual(res["primitives"]["raw_zero_dep_nodes"], ["空"])
        self.assertEqual(res["primitives"]["is_primitive_nodes"], ["数", "真", "空"])
        self.assertEqual(res["ranked_def"]["max_rank"], 2)
        self.assertEqual(res["ranked_def"]["per_stratum_counts"], {"0": 3, "1": 2, "2": 1})

    def test_synthetic_multi_node_cycle_never_hidden(self) -> None:
        src = """
        (子 U-CYC|"双环"|"MutualCycle"
          (出 体 透 空 空归 (理) () : 理境)
          (出 用 透 甲 (理) ([x : 空]) : 空 := (乙 x))
          (出 用 透 乙 (理) ([x : 空]) : 空 := (甲 x))
        )
        """
        units = audit_mod.parse_wenz_units(src, file_rel="syn_cyc.wenz")
        res = audit_mod.audit_wenz_units(units)
        self.assertFalse(res["cycles"]["is_acyclic"])
        self.assertEqual(res["cycles"]["multi_node_sccs"], [sorted(["甲", "乙"])])
        self.assertEqual(res["cycles"]["non_inductive_self_cycles"], [])
        self.assertFalse(res["ranked_def"]["valid"])
        self.assertIsNone(res["ranked_def"]["max_rank"])
        self.assertEqual(res["ranked_def"]["per_stratum_counts"], {})

        graph = audit_mod.analyze_fin_def_graph(
            nodes=["A", "B", "C", "Root"],
            raw_edges={"A": {"B"}, "B": {"C"}, "C": {"A", "Root"}, "Root": set()},
            inductive_nodes=set(),
        )
        self.assertFalse(graph.is_acyclic)
        self.assertEqual(graph.multi_node_sccs, [["A", "B", "C"]])
        self.assertEqual(graph.is_primitive_nodes, ["Root"])
        self.assertIsNone(graph.ranks)

    def test_synthetic_non_inductive_self_cycle_never_hidden(self) -> None:
        src = """
        (子 U-SELF|"非归纳自环"|"NonInductiveSelfCycle"
          (出 体 透 空 空归 (理) () : 理境)
          (出 用 透 死循环 (理) () : 空 := 死循环)
          (出 用 透 合法驻点 (理) () : 空 := (驻 [x : 空] x))
        )
        """
        units = audit_mod.parse_wenz_units(src, file_rel="syn_self.wenz")
        res = audit_mod.audit_wenz_units(units)
        self.assertFalse(res["cycles"]["is_acyclic"])
        self.assertEqual(res["cycles"]["non_inductive_self_cycles"], ["死循环"])
        self.assertEqual(res["cycles"]["multi_node_sccs"], [])
        self.assertFalse(res["ranked_def"]["valid"])

    def test_synthetic_undefined_symbol_reported(self) -> None:
        src = """
        (子 U-UNDEF|"未定义"|"Undef"
          (出 用 透 甲 (理) () : 未定义根 := 未定义值)
        )
        """
        units = audit_mod.parse_wenz_units(src, file_rel="syn_undef.wenz")
        res = audit_mod.audit_wenz_units(units)
        self.assertEqual(res["undefined_references_count"], 2)
        self.assertEqual(
            res["undefined_references"],
            [
                {"from": "甲", "symbol": "未定义值"},
                {"from": "甲", "symbol": "未定义根"},
            ],
        )

    def test_synthetic_formal_dao_dag_and_cycle_detection(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            core = tmp_root / "formal" / "Dao" / "Core"
            analysis = tmp_root / "formal" / "Dao" / "Analysis"
            core.mkdir(parents=True)
            analysis.mkdir(parents=True)

            (core / "A.lean").write_text(
                "-- import Dao.Fake\n/- import Dao.Core.B -/\n"
                'def msg := "import Dao.Core.B"\n',
                encoding="utf-8",
            )
            (core / "B.lean").write_text(
                "module public import«Dao».Core.A meta import all /- split -/\nDao.Core.«A»\n",
                encoding="utf-8",
            )
            (analysis / "C.lean").write_text(
                "import Mathlib.Data.Real.Basic\nimport Dao.Core.B\n",
                encoding="utf-8",
            )
            clean = audit_mod.audit_formal_dao_dag(tmp_root)
            self.assertTrue(clean["cycles"]["is_acyclic"])
            self.assertEqual(clean["modules_count"], 3)
            self.assertEqual(clean["barrel_modules"], ["Dao.Core.B"])
            self.assertEqual(clean["internal_edges_count"], 2)
            self.assertEqual(clean["unresolved_imports"], [])
            self.assertEqual(clean["leaf_modules_count"], 2)
            self.assertEqual(clean["root_primitives"]["init_only_roots"], ["Dao.Core.A"])
            self.assertEqual(clean["ranked_def"]["max_rank"], 2)

            # A declaration prevents an exemption, even if it is anonymous.
            with (core / "B.lean").open("a", encoding="utf-8") as stream:
                stream.write("example : True := trivial\n")
            self.assertEqual(audit_mod.audit_formal_dao_dag(tmp_root)["barrel_modules"], [])

            # Introduce real cycle A -> B -> A
            (core / "A.lean").write_text("import Dao.Core.B\n", encoding="utf-8")
            cyclic = audit_mod.audit_formal_dao_dag(tmp_root)
            self.assertFalse(cyclic["cycles"]["is_acyclic"])
            self.assertEqual(
                cyclic["cycles"]["multi_node_sccs"],
                [["Dao.Core.A", "Dao.Core.B"]],
            )
            self.assertFalse(cyclic["ranked_def"]["valid"])

    def test_live_corpus_check_and_invariants(self) -> None:
        ok, errors = audit_mod.check_audit_report(REPO_ROOT)
        self.assertTrue(ok, msg=f"check_audit_report failed: {errors}")

        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                "-O",
                str(REPO_ROOT / "wen" / "scripts" / "audit_native_def_graph.py"),
                "--check",
            ],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr or proc.stdout)
        payload = json.loads(proc.stdout)
        self.assertTrue(payload["ok"])

        report = json.loads(
            (REPO_ROOT / "wen" / "spec" / "native_def_graph_audit.json").read_text(
                encoding="utf-8"
            )
        )
        wc = report["wenz_corpus"]
        self.assertEqual(wc["units_count"], 31)
        self.assertEqual(wc["declarations_count"], 1097)
        self.assertEqual(wc["undefined_references_count"], 0)
        self.assertTrue(wc["cycles"]["is_acyclic"])
        self.assertEqual(wc["cycles"]["non_inductive_self_cycles_count"], 0)
        self.assertEqual(wc["cycles"]["multi_node_sccs_count"], 0)
        self.assertTrue(report["native_port_ledger_parity"]["exact_match"])

        fd = report["formal_dao_dag"]
        self.assertTrue(fd["cycles"]["is_acyclic"])
        self.assertEqual(fd["unresolved_imports_count"], 0)
        self.assertLessEqual(
            {*audit_mod.DAO_TARGET_PREFIXES, "Dao.Core.Kernel", "Dao.Core.Spine"},
            set(fd["barrel_modules"]),
        )
        init_only_roots = fd["root_primitives"]["init_only_roots"]
        core_roots = {
            "Dao.Core.Communication.LocalDependence",
            "Dao.Core.Kernel.Arithmetic",
            "Dao.Core.Structure.Carrier",
        }
        self.assertLessEqual(core_roots, set(init_only_roots))
        self.assertEqual(init_only_roots, sorted(set(init_only_roots)))
        zero_dao_mods = set(fd["root_primitives"]["zero_dao_import_modules"])
        files_sha256 = fd["files_sha256"]
        for mod in init_only_roots:
            self.assertIn(mod, zero_dao_mods)
            rel_path = "formal/" + mod.replace(".", "/") + ".lean"
            self.assertIn(rel_path, files_sha256)
            src = (REPO_ROOT / rel_path).read_text(encoding="utf-8", errors="replace")
            scrubbed = audit_mod.scrub_lean_comments_and_strings(src)
            imports = {
                name
                for names in audit_mod.import_lines(scrubbed).values()
                for name in names
            }
            dao_imports = {name for name in imports if name.startswith("Dao.")}
            self.assertEqual(
                dao_imports,
                set(),
                msg=f"unexpected Dao.* import in {mod}: {sorted(dao_imports)}",
            )
            ext_tops = {name.split(".")[0] for name in imports - dao_imports}
            self.assertTrue(
                not ext_tops or ext_tops == {"Init"},
                msg=f"non-Init external import in {mod}: {sorted(ext_tops)}",
            )

    def test_tamper_rejection_wenz_json_and_lean(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            shutil.copytree(REPO_ROOT / "wen" / "wen-native", tmp_root / "wen" / "wen-native")
            (tmp_root / "wen" / "spec").mkdir(parents=True)
            shutil.copy2(
                REPO_ROOT / "wen" / "spec" / "native_port_ledger.json",
                tmp_root / "wen" / "spec" / "native_port_ledger.json",
            )
            shutil.copy2(
                REPO_ROOT / "wen" / "spec" / "native_def_graph_audit.json",
                tmp_root / "wen" / "spec" / "native_def_graph_audit.json",
            )
            shutil.copytree(REPO_ROOT / "formal" / "Dao", tmp_root / "formal" / "Dao")

            ok0, errs0 = audit_mod.check_audit_report(tmp_root)
            self.assertTrue(ok0, msg=f"baseline copy failed: {errs0}")

            # 1. Tamper audit JSON count
            audit_p = tmp_root / "wen" / "spec" / "native_def_graph_audit.json"
            orig_json = audit_p.read_text(encoding="utf-8")
            tampered_data = json.loads(orig_json)
            tampered_data["wenz_corpus"]["declarations_count"] += 1
            audit_p.write_text(json.dumps(tampered_data), encoding="utf-8")
            ok1, errs1 = audit_mod.check_audit_report(tmp_root)
            self.assertFalse(ok1)
            self.assertTrue(any("wenz_corpus" in e for e in errs1))
            audit_p.write_text(orig_json, encoding="utf-8")

            # 2. Tamper .wenz file (SHA-256 mismatch)
            wenz_p = tmp_root / "wen" / "wen-native" / "00_c0_bootstrap.wenz"
            orig_wenz = wenz_p.read_text(encoding="utf-8")
            wenz_p.write_text(orig_wenz + "\n; tampered\n", encoding="utf-8")
            ok2, errs2 = audit_mod.check_audit_report(tmp_root)
            self.assertFalse(ok2)
            self.assertTrue(any("sha256 mismatch" in e for e in errs2))
            wenz_p.write_text(orig_wenz, encoding="utf-8")

            # 3. Tamper Lean file (formal/Dao SHA-256 mismatch)
            lean_p = tmp_root / "formal" / "Dao" / "Core" / "Kernel" / "Arithmetic.lean"
            orig_lean = lean_p.read_text(encoding="utf-8")
            lean_p.write_text(orig_lean + "\n-- tampered\n", encoding="utf-8")
            ok3, errs3 = audit_mod.check_audit_report(tmp_root)
            self.assertFalse(ok3)
            self.assertTrue(any("formal_dao_dag" in e for e in errs3))

    def test_ast_zero_float_zero_assert_and_zero_host_paths(self) -> None:
        py_files = [
            REPO_ROOT / "wen" / "scripts" / "audit_native_def_graph.py",
            REPO_ROOT / "wen" / "tests" / "test_audit_native_def_graph.py",
        ]
        for py_path in py_files:
            src = py_path.read_text(encoding="utf-8")
            self.assertFalse(_has_forbidden_host_path(src), msg=f"host path in {py_path.name}")
            tree = ast.parse(src, filename=str(py_path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(
                    node,
                    ast.Assert,
                    msg=f"bare assert found in {py_path.name}",
                )
                if isinstance(node, ast.Constant):
                    self.assertNotIsInstance(
                        node.value,
                        float,
                        msg=f"float literal found in {py_path.name}: {node.value!r}",
                    )
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                    self.assertNotEqual(
                        node.func.id,
                        "float",
                        msg=f"float() call found in {py_path.name}",
                    )

        json_path = REPO_ROOT / "wen" / "spec" / "native_def_graph_audit.json"
        self.assertFalse(_has_forbidden_host_path(json_path.read_text(encoding="utf-8")))
        doc_path = (
            REPO_ROOT / "docs" / "design" / "nature-of-wen" / "46-q2-native-def-graph-audit.zh.md"
        )
        if doc_path.is_file():
            self.assertFalse(_has_forbidden_host_path(doc_path.read_text(encoding="utf-8")))


if __name__ == "__main__":
    unittest.main()
