"""Unit and mandatory tamper/negative-control tests for `tools/lean_to_dcert/` and `daoli.verify_dcert_cmd`.

Run with: `python3 -B -O -m unittest discover -s tools/lean_to_dcert -v`
Zero bare `assert` statements (`-O` safe), zero `float` literals.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

REPO_ROOT: Path = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from daoli.verify_dcert_cmd import (  # noqa: E402
    add_verify_dcert_command,
    run_verify_dcert_command,
    verify_dcert_files,
)
from tools.lean_to_dcert import census  # noqa: E402


def _resolve_kernel_wasm_repo_root() -> Path:
    rel_candidates = (
        Path("daoli-wasm") / "target" / "wasm32-unknown-unknown" / "release" / "daoli_kernel_wasm.wasm",
        Path("daoli-wasm") / "web" / "dist" / "daoli_kernel_wasm.wasm",
    )
    if any((REPO_ROOT / rel).is_file() for rel in rel_candidates):
        return REPO_ROOT
    proc = subprocess.run(
        ["git", "-C", str(REPO_ROOT), "rev-parse", "--git-common-dir"],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode == 0 and proc.stdout.strip():
        git_common = Path(proc.stdout.strip())
        if not git_common.is_absolute():
            git_common = (REPO_ROOT / git_common).resolve()
        main_root = git_common.parent
        if any((main_root / rel).is_file() for rel in rel_candidates):
            return main_root
    return REPO_ROOT


def _has_kernel_wasm() -> bool:
    root = _resolve_kernel_wasm_repo_root()
    return any(
        p.is_file()
        for p in (
            root / "daoli-wasm" / "target" / "wasm32-unknown-unknown" / "release" / "daoli_kernel_wasm.wasm",
            root / "daoli-wasm" / "web" / "dist" / "daoli_kernel_wasm.wasm",
        )
    )


class LeanToDcertPipelineTests(unittest.TestCase):
    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "EXACT_LEAN=0: Lean-invoking check deferred to Solo -j 1 slot",
    )
    def test_01_finite_prefix_firewall_roundtrip_and_cli(self) -> None:
        dump = census.run_dump_lean(["Becoming.FinitePrefixFirewall"])
        self.assertEqual(dump["goal_source"], "lean-exported")
        self.assertIs(dump["provenance_ext_loaded"], False)
        receipt = census.run_census_on_dump(dump, export_lean=True)
        self.assertEqual(receipt["totals"]["dual_checked"], len(dump["targets"]))
        self.assertEqual(receipt["totals"]["lean_checked_0ax"], 0)
        self.assertEqual(receipt["totals"]["lean_checked_std3_cited"], 0)

        # Also exercise encode.mjs --out-cert/--out-goal/--out-lean + daoli.verify_dcert_cmd
        target = "Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier"
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            dump_path = td_path / "dump.json"
            cert_path = td_path / "test.dcert"
            goal_path = td_path / "test.goal.dcert"
            lean_out = td_path / "exported.lean"
            dump_path.write_text(json.dumps(dump), encoding="utf-8")

            node = census.resolve_node_bin()
            proc = subprocess.run(
                [
                    node,
                    str(census.ENCODE_MJS),
                    "--dump",
                    str(dump_path),
                    "--target",
                    target,
                    "--out-cert",
                    str(cert_path),
                    "--out-goal",
                    str(goal_path),
                    "--out-lean",
                    str(lean_out),
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, msg=proc.stderr + proc.stdout)
            enc_res = json.loads(proc.stdout)
            self.assertTrue(enc_res["ok"])
            self.assertEqual(enc_res["goal_source"], "lean-exported")
            self.assertTrue(cert_path.read_bytes().startswith(b"DCERT\x01"))
            self.assertIn("#print axioms", lean_out.read_text(encoding="utf-8"))

            # Verify through daoli.verify_dcert_cmd API and argparse hook
            wasm_repo_root = _resolve_kernel_wasm_repo_root()
            lean_out2 = td_path / "cli_exported.lean"
            v_res = verify_dcert_files(
                cert_path,
                goal_path,
                export_lean_out=lean_out2,
                repo_root=wasm_repo_root,
            )
            self.assertTrue(v_res["ok"], msg=str(v_res))
            self.assertEqual(v_res["stratum"], "S1")
            self.assertEqual(v_res["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertIn("DaoliKernelExport", lean_out2.read_text(encoding="utf-8"))

            parser = argparse.ArgumentParser(prog="daoli")
            sub = parser.add_subparsers(dest="command", required=True)
            add_verify_dcert_command(sub)
            ns = parser.parse_args(["verify-dcert", str(cert_path), str(goal_path), "--json"])
            rc = run_verify_dcert_command(ns, repo_root=wasm_repo_root)
            self.assertEqual(rc, 0)

            # Corrupt checksum -> must reject
            bad_cert = td_path / "bad.dcert"
            raw = bytearray(cert_path.read_bytes())
            raw[-1] ^= 0xFF
            bad_cert.write_bytes(bytes(raw))
            bad_res = verify_dcert_files(bad_cert, goal_path, repo_root=wasm_repo_root)
            self.assertFalse(bad_res["ok"])
            self.assertEqual(bad_res["code"], "E-CERT-BAD-CHECKSUM")

            # Trailing byte -> must reject
            trail_cert = td_path / "trail.dcert"
            trail_cert.write_bytes(cert_path.read_bytes() + b"\x00")
            trail_res = verify_dcert_files(trail_cert, goal_path, repo_root=wasm_repo_root)
            self.assertFalse(trail_res["ok"])
            self.assertEqual(trail_res["code"], "E-CERT-TRAILING-BYTES")

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0" and not _has_kernel_wasm(),
        "EXACT_LEAN=0: daoli_kernel_wasm.wasm not built yet",
    )
    def test_02_tamper_s2_to_s1_taint_drop_rejected(self) -> None:
        # Construct a minimal DeclInput bundle where dep has S2 and root claims S1 -> E-FW2-TAINT-DROP
        tampered_dump = {
            "schema_version": "lean-to-dcert-v1",
            "goal_source": "lean-exported",
            "modules": ["Tamper"],
            "targets": ["Tamper.drop_s2_to_s1"],
            "decls": [
                {
                    "name": "Tamper.PropId",
                    "kind": "def",
                    "module": "Tamper",
                    "declared_stratum": "S2",
                    "offers": [7],
                    "level_params": 0,
                    "eff_params": 0,
                    "transparent": False,
                    "totality": "Total",
                    "deps": [],
                    "ty": ["pi", ["sort", ["zero"]], ["sort", ["zero"]]],
                    "val": ["lam", ["sort", ["zero"]], ["var", 0]],
                },
                {
                    "name": "Tamper.drop_s2_to_s1",
                    "kind": "def",
                    "module": "Tamper",
                    "declared_stratum": "S1",
                    "level_params": 0,
                    "eff_params": 0,
                    "transparent": False,
                    "totality": "Total",
                    "deps": ["Tamper.PropId"],
                    "ty": ["pi", ["sort", ["zero"]], ["sort", ["zero"]]],
                    "val": ["const", "Tamper.PropId", []],
                },
            ],
        }
        with census.EncodeServer() as srv:
            res = srv.request(
                {
                    "action": "verify_dump_target",
                    "target": "Tamper.drop_s2_to_s1",
                    "dump": tampered_dump,
                }
            )
            self.assertFalse(res["ok"])
            self.assertEqual(res["code"], "E-FW2-TAINT-DROP")

            # Also verify outer declared_stratum mismatch (kernel S2 > declared S1) catches E-FW2-TAINT-DROP
            s2_dump = {
                "schema_version": "lean-to-dcert-v1",
                "goal_source": "lean-exported",
                "decls": [
                    {
                        "name": "Tamper.s2_ok",
                        "kind": "def",
                        "declared_stratum": "S2",
                        "offers": [7],
                        "level_params": 0,
                        "eff_params": 0,
                        "transparent": False,
                        "totality": "Total",
                        "deps": [],
                        "ty": ["pi", ["sort", ["zero"]], ["sort", ["zero"]]],
                        "val": ["lam", ["sort", ["zero"]], ["var", 0]],
                    }
                ],
            }
            res2 = srv.request(
                {
                    "action": "verify_dump_target",
                    "target": "Tamper.s2_ok",
                    "declared_stratum": "S1",
                    "dump": s2_dump,
                }
            )
            self.assertFalse(res2["ok"])
            self.assertEqual(res2["code"], "E-FW2-TAINT-DROP")

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0" and not _has_kernel_wasm(),
        "EXACT_LEAN=0: daoli_kernel_wasm.wasm not built yet",
    )
    def test_03_tamper_offer_yu_to_s1_relabel_rejected(self) -> None:
        # Offer (愿) with lean anchors or relabeled to S1 must be rejected by daoli-kernel
        offer_dump = {
            "schema_version": "lean-to-dcert-v1",
            "goal_source": "lean-exported",
            "decls": [
                {
                    "name": "Tamper.OfferS3",
                    "kind": "offer",
                    "offer_id": 9,
                    "summary": "Normative offer",
                    "has_lean_anchors": True,
                    "declared_stratum": "S1",
                    "deps": [],
                }
            ],
        }
        with census.EncodeServer() as srv:
            res = srv.request(
                {
                    "action": "verify_dump_target",
                    "target": "Tamper.OfferS3",
                    "dump": offer_dump,
                }
            )
            self.assertFalse(res["ok"])
            self.assertIn(res["code"], ("E-FW2-OFFER-LEAN-ANCHOR", "E-CERT-ROOT-MISMATCH", "E-FW2-OFFER-LOGICAL"))

            # Also test S3 taint relabeled to S1 in logical Def
            s3_relabel = {
                "schema_version": "lean-to-dcert-v1",
                "goal_source": "lean-exported",
                "decls": [
                    {
                        "name": "Tamper.S3Def",
                        "kind": "def",
                        "declared_stratum": "S3",
                        "offers": [9],
                        "level_params": 0,
                        "eff_params": 0,
                        "transparent": False,
                        "totality": "Total",
                        "deps": [],
                        "ty": ["pi", ["sort", ["zero"]], ["sort", ["zero"]]],
                        "val": ["lam", ["sort", ["zero"]], ["var", 0]],
                    }
                ],
            }
            res_relabel = srv.request(
                {
                    "action": "verify_dump_target",
                    "target": "Tamper.S3Def",
                    "declared_stratum": "S1",
                    "export_lean": True,
                    "dump": s3_relabel,
                }
            )
            self.assertFalse(res_relabel["ok"])
            self.assertEqual(res_relabel["code"], "E-FW2-TAINT-DROP")

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "EXACT_LEAN=0: Lean-invoking check deferred to Solo -j 1 slot",
    )
    def test_04_negative_ordered_scale_injeq_and_sorryax_rejected(self) -> None:
        dump = census.run_dump_lean(
            ["Becoming.Kernel.DissipativeOpen"],
            decls=[
                "Becoming.Kernel.DissipativeOpen.OrderedScale.mk.injEq",
                "sorryAx",
            ],
            include_helpers=True,
        )
        by_name = {d["name"]: d for d in dump["decls"]}
        inj_eq = by_name["Becoming.Kernel.DissipativeOpen.OrderedScale.mk.injEq"]
        self.assertFalse(inj_eq["ok"])
        self.assertEqual(inj_eq["reject_reason"], "propext")
        self.assertIn("propext", inj_eq["axioms"])

        sorry_decl = by_name["sorryAx"]
        self.assertFalse(sorry_decl["ok"])
        self.assertEqual(sorry_decl["reject_reason"], "sorryAx")

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "EXACT_LEAN=0: Lean-invoking check deferred to Solo -j 1 slot",
    )
    def test_05_negative_operational_space_base_rejected_from_s1(self) -> None:
        dump = census.run_dump_lean(
            ["OperationalSpace.Base"],
            decls=["OperationalSpace.OperationalChannel.baseDist_dpi"],
        )
        by_name = {d["name"]: d for d in dump["decls"]}
        base_dpi = by_name["OperationalSpace.OperationalChannel.baseDist_dpi"]
        self.assertFalse(base_dpi["ok"])
        self.assertIn(base_dpi["reject_reason"], ("Classical.choice", "Quot.sound", "propext"))
        self.assertTrue(
            any(a in base_dpi["axioms"] for a in ("Classical.choice", "Quot.sound", "propext")),
            msg=str(base_dpi),
        )
        receipt = census.run_census_on_dump(dump, export_lean=False)
        self.assertEqual(receipt["totals"]["dual_checked"], 0)
        self.assertEqual(receipt["totals"]["lean_checked_std3_cited"], 1)
        self.assertEqual(receipt["items"][0]["execution_class"], "host_lean_only")

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "EXACT_LEAN=0: Lean-invoking check deferred to Solo -j 1 slot",
    )
    def test_06_negative_closed_capture_1100_nat_depth_refusal(self) -> None:
        # Verify ClosedCapture.lean:1100 still carries the exact unary-decide proposition
        cc_path = (
            REPO_ROOT
            / "experiments"
            / "integrated-correction"
            / "general-framework"
            / "generative-basis"
            / "lean"
            / "becoming"
            / "Becoming"
            / "ClosedCapture.lean"
        )
        self.assertIn("48 * 9504 ≤ 1152 * 264", cc_path.read_text(encoding="utf-8"))

        # Test a standalone Init-only module encoding ClosedCapture:1100 (`¬ 48 * 9504 ≤ 1152 * 264 by decide`)
        # via Dump.lean -> encode.mjs -> daoli-kernel op 5 to verify clean `nat_depth` refusal.
        lean_bin = census.resolve_lean_bin()
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            probe_lean = td_path / "ClosedCapture1100Probe.lean"
            probe_olean = td_path / "ClosedCapture1100Probe.olean"
            (td_path / "lean-toolchain").write_text(
                (census.LEAN_DIR / "lean-toolchain").read_text(encoding="utf-8"),
                encoding="utf-8",
            )
            probe_lean.write_text(
                "theorem closed_capture_1100 : ¬ (48 * 9504 ≤ 1152 * 264) := by decide\n",
                encoding="utf-8",
            )
            env = dict(os.environ)
            env["LEAN_NUM_THREADS"] = "1"
            env["BECOMING_LEAN_SLOTS"] = "1"
            env["LEAN_PATH"] = f"{td_path}{os.pathsep}{census.resolve_lean_path(census.LEAN_DIR)}"
            comp = subprocess.run(
                [lean_bin, "-o", str(probe_olean), str(probe_lean)],
                cwd=str(td_path),
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(comp.returncode, 0, msg=comp.stderr + comp.stdout)

            dump_proc = subprocess.run(
                [lean_bin, "--run", str(census.DUMP_LEAN), "ClosedCapture1100Probe", "closed_capture_1100"],
                cwd=str(census.LEAN_DIR),
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(dump_proc.returncode, 0, msg=dump_proc.stderr + dump_proc.stdout)
            dump = json.loads(dump_proc.stdout)

        receipt = census.run_census_on_dump(dump, export_lean=False)
        self.assertEqual(receipt["totals"]["targets"], 1)
        self.assertEqual(receipt["totals"]["dual_checked"], 0)
        self.assertEqual(receipt["totals"]["lean_checked_0ax"], 1)
        item = receipt["items"][0]
        self.assertIn(item["failure_bucket"], ("nat_depth", "budget"))
        self.assertIn(item["code"], ("E-LIMIT:DEPTH", "E-LIMIT:MEMORY_BUDGET"))

        # Also verify direct `nat_depth` (`E-LIMIT:DEPTH`) classification on a unary Nat depth > 2048 term.
        deep_nat: list[object] = ["const", "Nat.zero", []]
        for _ in range(2100):
            deep_nat = ["app", ["const", "Nat.succ", []], deep_nat]
        nat_depth_dump = {
            "schema_version": "lean-to-dcert-v1",
            "goal_source": "lean-exported",
            "modules": ["NatDepth"],
            "targets": ["NatDepth.deep"],
            "decls": [
                {
                    "name": "Nat",
                    "kind": "ind",
                    "module": "Init",
                    "declared_stratum": "S1",
                    "level_params": 0,
                    "eff_params": 0,
                    "num_params": 0,
                    "mutual_count": 1,
                    "rec_name": "Nat.rec",
                    "deps": [],
                    "ty": ["sort", ["succ", ["zero"]]],
                    "ctors": [
                        {"name": "Nat.zero", "ty": ["const", "Nat", []]},
                        {"name": "Nat.succ", "ty": ["pi", ["const", "Nat", []], ["const", "Nat", []]]},
                    ],
                },
                {
                    "name": "NatDepth.deep",
                    "kind": "def",
                    "module": "NatDepth",
                    "declared_stratum": "S1",
                    "level_params": 0,
                    "eff_params": 0,
                    "transparent": False,
                    "totality": "Total",
                    "deps": ["Nat"],
                    "ty": ["const", "Nat", []],
                    "val": deep_nat,
                },
            ],
        }
        depth_receipt = census.run_census_on_dump(nat_depth_dump, export_lean=False)
        self.assertEqual(depth_receipt["totals"]["failure_buckets"]["nat_depth"], 1)
        self.assertEqual(depth_receipt["items"][0]["code"], "E-LIMIT:DEPTH")

    def test_07_daoli_dsl_object_static_and_checker_hygiene(self) -> None:
        ct_dir = census.LEAN_DIR / "compiler-target"
        checker_path = ct_dir / "check_compiler_target.py"
        spec = importlib.util.spec_from_file_location("_test_ct_checker_obj", checker_path)
        self.assertIsNotNone(spec)
        loader = spec.loader
        self.assertIsNotNone(loader)
        ct_mod = importlib.util.module_from_spec(spec)
        loader.exec_module(ct_mod)

        self.assertIn("DaoliDSL.Object", ct_mod.CT_MODULES)
        self.assertLess(
            ct_mod.CT_MODULES.index("DaoliDSL.Object"),
            ct_mod.CT_MODULES.index("DaoliDSL"),
        )

        obj_src = (ct_dir / "DaoliDSL" / "Object.lean").read_text(encoding="utf-8")
        dsl_src = (ct_dir / "DaoliDSL.lean").read_text(encoding="utf-8")

        ct_mod.ct_check_source(obj_src, module="DaoliDSL.Object")
        ct_mod.ct_check_source(dsl_src, module="DaoliDSL")
        self.assertIn("import DaoliDSL.Object", dsl_src)
        self.assertIn("set_option genInjectivity false in", obj_src)
        for required in (
            "LossStatus",
            "BoundaryStratum",
            "OpenBoundaryTag",
            "ObservableObject",
            "StepLedger",
            "object_fiber_collision_refutes_exact_cert",
            "object_uncoupled_step_invariant",
            "object_dissipative_step_preserves_sublevel",
            "object_open_future_preserved_under_handoff",
            "object_finite_ledger_never_eternal",
            "object_dynamics_cannot_entail_normative",
        ):
            self.assertIn(required, obj_src)

        # Negative static hygiene gates for DaoliDSL.Object
        base_hdr = "import CompilerTarget\nimport DaoliDSL.Notation\nimport DaoliDSL.Glyphs\n"
        for bad_src in (
            base_hdr + "import Lean\n",
            base_hdr + "import Mathlib\n",
            base_hdr + "def badStr : String := \"x\"\n",
            base_hdr + "theorem badSorry : True := sorry\n",
            base_hdr + "def badS3 : Nat := 愿\n",
        ):
            with self.assertRaises(ValueError):
                ct_mod.ct_check_source(bad_src, module="DaoliDSL.Object")

        # Report-level gates for DaoliDSL.Object (Init-only closure, 0 axioms, required decls)
        valid_decls = [
            {
                "name": ".".join(parts),
                "parts": list(parts),
                "kind": kind,
                "axioms": [],
            }
            for parts, kind in ct_mod.CT_OBJECT_REQUIRED_DECLS
        ]
        valid_report = {
            "direct": ["CompilerTarget", "DaoliDSL.Notation", "DaoliDSL.Glyphs"],
            "closure": [
                "CompilerTarget",
                "DaoliDSL.Notation",
                "DaoliDSL.Glyphs",
                "Becoming.Kernel.Modal",
                "Init.Core",
            ],
            "decls": valid_decls,
        }
        ct_mod.ct_check_report("DaoliDSL.Object", valid_report)

        with self.assertRaises(ValueError):
            ct_mod.ct_check_report(
                "DaoliDSL.Object",
                {**valid_report, "closure": [*valid_report["closure"], "Lean.Expr"]},
            )
        with self.assertRaises(ValueError):
            bad_decls = [dict(valid_decls[0], axioms=["propext"]), *valid_decls[1:]]
            ct_mod.ct_check_report("DaoliDSL.Object", {**valid_report, "decls": bad_decls})
        with self.assertRaises(ValueError):
            ct_mod.ct_check_report("DaoliDSL.Object", {**valid_report, "decls": valid_decls[:-1]})

    def _build_object_mock_dump(self) -> dict[str, object]:
        return {
            "schema_version": "lean-to-dcert-v1",
            "goal_source": "lean-exported",
            "modules": ["DaoliDSL.Object"],
            "targets": ["Daoli.DSL.Object.object_boundary_stratum_safe"],
            "decls": [
                {
                    "name": "Daoli.DSL.Object.BoundaryStratum",
                    "kind": "ind",
                    "module": "DaoliDSL.Object",
                    "declared_stratum": "S1",
                    "level_params": 0,
                    "eff_params": 0,
                    "num_params": 0,
                    "mutual_count": 1,
                    "rec_name": "Daoli.DSL.Object.BoundaryStratum.rec",
                    "deps": [],
                    "ty": ["sort", ["succ", ["zero"]]],
                    "ctors": [
                        {
                            "name": "Daoli.DSL.Object.BoundaryStratum.s1",
                            "ty": ["const", "Daoli.DSL.Object.BoundaryStratum", []],
                        },
                        {
                            "name": "Daoli.DSL.Object.BoundaryStratum.s2",
                            "ty": ["const", "Daoli.DSL.Object.BoundaryStratum", []],
                        },
                    ],
                },
                {
                    "name": "Daoli.DSL.Object.object_boundary_stratum_safe",
                    "kind": "thm",
                    "module": "DaoliDSL.Object",
                    "declared_stratum": "S1",
                    "level_params": 0,
                    "eff_params": 0,
                    "totality": "Total",
                    "deps": ["Daoli.DSL.Object.BoundaryStratum"],
                    "ty": [
                        "pi",
                        ["const", "Daoli.DSL.Object.BoundaryStratum", []],
                        [
                            "pi",
                            ["sort", ["zero"]],
                            ["pi", ["var", 0], ["var", 1]],
                        ],
                    ],
                    "val": [
                        "lam",
                        ["const", "Daoli.DSL.Object.BoundaryStratum", []],
                        [
                            "lam",
                            ["sort", ["zero"]],
                            ["lam", ["var", 0], ["var", 0]],
                        ],
                    ],
                },
            ],
        }

    def test_08_daoli_dsl_object_mock_dump_and_census(self) -> None:
        self.assertEqual(census.OBJECT_DSL_MODULES, ("DaoliDSL.Object",))
        obj_path = census.LEAN_DIR / "compiler-target" / "DaoliDSL" / "Object.lean"
        expected_sha = hashlib.sha256(obj_path.read_bytes()).hexdigest()
        self.assertEqual(census._module_source_hash("DaoliDSL.Object"), expected_sha)

        mock_dump = self._build_object_mock_dump()

        class _FakeEncodeServer:
            def __enter__(self) -> "_FakeEncodeServer":
                return self

            def __exit__(self, *_exc: object) -> None:
                return None

            def request(self, payload: dict[str, object]) -> dict[str, object]:
                act = payload.get("action")
                if act == "info":
                    return {"ok": True, "info": {"kernel": "daoli-ucic", "version": 1}}
                if act == "set_dump":
                    return {"ok": True, "count": len(mock_dump["decls"])}  # type: ignore[arg-type]
                if act == "verify_target":
                    return {
                        "ok": True,
                        "stratum": "S1",
                        "sha256": "0" * 64,
                        "steps": 4,
                        "closure_size": 2,
                        "cert_len": 128,
                        "twins": [],
                        "goal_source": "lean-exported",
                    }
                return {"ok": False, "code": "E-MOCK"}

        with mock.patch.object(census, "EncodeServer", _FakeEncodeServer):
            with tempfile.TemporaryDirectory() as td:
                td_path = Path(td)
                dump_path = td_path / "mock_obj_dump.json"
                out_path = td_path / "mock_obj_census.json"
                dump_path.write_text(json.dumps(mock_dump), encoding="utf-8")
                rc = census.main(
                    [
                        "--preset",
                        "object",
                        "--dump-json",
                        str(dump_path),
                        "--out",
                        str(out_path),
                    ]
                )
                self.assertEqual(rc, 0)
                receipt = json.loads(out_path.read_text(encoding="utf-8"))

        self.assertEqual(receipt["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(receipt["totals"]["targets"], 1)
        self.assertEqual(receipt["totals"]["dual_checked"], 1)
        self.assertEqual(receipt["totals"]["lean_checked_0ax"], 0)
        self.assertEqual(receipt["per_module"][0]["module"], "DaoliDSL.Object")
        self.assertEqual(receipt["per_module"][0]["source_sha256"], expected_sha)
        self.assertEqual(receipt["items"][0]["goal_source"], "lean-exported")

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0" and not _has_kernel_wasm(),
        "EXACT_LEAN=0: daoli_kernel_wasm.wasm not built yet",
    )
    def test_08b_daoli_dsl_object_mock_dump_wasm_roundtrip(self) -> None:
        mock_dump = self._build_object_mock_dump()
        receipt = census.run_census_on_dump(mock_dump, export_lean=True)
        self.assertEqual(receipt["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(receipt["totals"]["targets"], 1)
        self.assertEqual(receipt["totals"]["dual_checked"], 1)
        self.assertEqual(receipt["totals"]["lean_checked_0ax"], 0)
        self.assertEqual(receipt["items"][0]["goal_source"], "lean-exported")

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "EXACT_LEAN=0: Lean-invoking check deferred to Solo -j 1 slot",
    )
    def test_09_daoli_dsl_object_lean_dcert_roundtrip(self) -> None:
        dump = census.run_dump_lean(["DaoliDSL.Object"])
        self.assertEqual(dump["goal_source"], "lean-exported")
        self.assertIs(dump["provenance_ext_loaded"], False)
        receipt = census.run_census_on_dump(dump, export_lean=True)
        self.assertEqual(receipt["totals"]["dual_checked"], len(dump["targets"]))
        self.assertEqual(receipt["totals"]["lean_checked_0ax"], 0)
        self.assertEqual(receipt["totals"]["lean_checked_std3_cited"], 0)

        target = "Daoli.DSL.Object.object_fiber_collision_refutes_exact_cert"
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            dump_path = td_path / "obj_dump.json"
            cert_path = td_path / "obj.dcert"
            goal_path = td_path / "obj.goal.dcert"
            lean_out = td_path / "obj_exported.lean"
            dump_path.write_text(json.dumps(dump), encoding="utf-8")

            node = census.resolve_node_bin()
            proc = subprocess.run(
                [
                    node,
                    str(census.ENCODE_MJS),
                    "--dump",
                    str(dump_path),
                    "--target",
                    target,
                    "--out-cert",
                    str(cert_path),
                    "--out-goal",
                    str(goal_path),
                    "--out-lean",
                    str(lean_out),
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, msg=proc.stderr + proc.stdout)
            enc_res = json.loads(proc.stdout)
            self.assertTrue(enc_res["ok"])
            self.assertEqual(enc_res["goal_source"], "lean-exported")
            self.assertTrue(cert_path.read_bytes().startswith(b"DCERT\x01"))
            self.assertIn("#print axioms", lean_out.read_text(encoding="utf-8"))

            v_res = verify_dcert_files(cert_path, goal_path, repo_root=_resolve_kernel_wasm_repo_root())
            self.assertTrue(v_res["ok"], msg=str(v_res))
            self.assertEqual(v_res["stratum"], "S1")
            self.assertEqual(v_res["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "EXACT_LEAN=0: Lean-invoking check deferred to Solo -j 1 slot",
    )
    def test_10_imax_level_normalization_roundtrip(self) -> None:
        # Verify `imax 1 (max u v) -> max u v` level normalization so Lean 4.30 roundtrip exports
        # never emit un-normalized `imax (succ zero) ...` nodes.
        lean_bin = census.resolve_lean_bin()
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            probe_lean = td_path / "ImaxNormProbe.lean"
            probe_olean = td_path / "ImaxNormProbe.olean"
            (td_path / "lean-toolchain").write_text(
                (census.LEAN_DIR / "lean-toolchain").read_text(encoding="utf-8"),
                encoding="utf-8",
            )
            probe_lean.write_text(
                "universe u v\n"
                "def imax_norm_probe (A : Sort u) (B : Sort v) : Sort (imax 1 (max u v)) → Sort (imax 1 (max u v)) :=\n"
                "  fun x => x\n",
                encoding="utf-8",
            )
            env = dict(os.environ)
            env["LEAN_NUM_THREADS"] = "1"
            env["BECOMING_LEAN_SLOTS"] = "1"
            env["LEAN_PATH"] = f"{td_path}{os.pathsep}{census.resolve_lean_path(census.LEAN_DIR)}"
            comp = subprocess.run(
                [lean_bin, "-o", str(probe_olean), str(probe_lean)],
                cwd=str(td_path),
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(comp.returncode, 0, msg=comp.stderr + comp.stdout)

            dump_proc = subprocess.run(
                [lean_bin, "--run", str(census.DUMP_LEAN), "ImaxNormProbe", "imax_norm_probe"],
                cwd=str(census.LEAN_DIR),
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(dump_proc.returncode, 0, msg=dump_proc.stderr + dump_proc.stdout)
            dump = json.loads(dump_proc.stdout)

        def has_imax_one(node: object) -> bool:
            if isinstance(node, list):
                if len(node) == 3 and node[0] == "imax" and node[1] == ["succ", ["zero"]]:
                    return True
                return any(has_imax_one(ch) for ch in node)
            if isinstance(node, dict):
                return any(has_imax_one(v) for v in node.values())
            return False

        self.assertFalse(has_imax_one(dump), msg="Found un-normalized imax 1 _ in Dump.lean output")
        receipt = census.run_census_on_dump(dump, export_lean=True)
        self.assertEqual(receipt["totals"]["dual_checked"], 1)
        self.assertEqual(receipt["totals"]["lean_checked_0ax"], 0)

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "EXACT_LEAN=0: Lean-invoking check deferred to Solo -j 1 slot",
    )
    def test_11_struct_eta_unit_and_pullback_closure(self) -> None:
        # Unit/PUnit eta (`natTallyDoubleCat`, `weightInterp`) + PullbackElem single-ctor eta (`coprod_pullback_iso`)
        dk_dump = census.run_dump_lean(
            ["Becoming.DoubleKernel"],
            decls=[
                "Becoming.DoubleKernel.natTallyDoubleCat",
                "Becoming.DoubleKernel.weightInterp",
            ],
        )
        dk_receipt = census.run_census_on_dump(dk_dump, export_lean=False)
        self.assertEqual(dk_receipt["totals"]["dual_checked"], 2, msg=str(dk_receipt["items"]))
        self.assertEqual(dk_receipt["totals"]["failure_buckets"]["struct_eta"], 0)

        oh_dump = census.run_dump_lean(
            ["Becoming.OplaxHistory"],
            decls=["Becoming.OplaxHistory.coprod_pullback_iso"],
        )
        oh_receipt = census.run_census_on_dump(oh_dump, export_lean=False)
        self.assertEqual(oh_receipt["totals"]["dual_checked"], 1, msg=str(oh_receipt["items"]))
        self.assertEqual(oh_receipt["totals"]["failure_buckets"]["struct_eta"], 0)

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "EXACT_LEAN=0: Lean-invoking check deferred to Solo -j 1 slot",
    )
    def test_12_k_like_and_nat_direct_rec_twins(self) -> None:
        # K-free twins (`eq_of_heq`, `Nat.eq_of_beq_eq_true`, `bcRight_val_eq_of_eq`) + transparent Init Eq combinators
        dk_dump = census.run_dump_lean(
            ["Becoming.DoubleKernel"],
            decls=[
                "Becoming.DoubleKernel.pathComp_nil_r",
                "Becoming.DoubleKernel.SqTerm.noConfusion",
            ],
        )
        dk_receipt = census.run_census_on_dump(dk_dump, export_lean=False)
        self.assertEqual(dk_receipt["totals"]["dual_checked"], 2, msg=str(dk_receipt["items"]))
        self.assertEqual(dk_receipt["totals"]["failure_buckets"]["k_like"], 0)

        oh_dump = census.run_dump_lean(
            ["Becoming.OplaxHistory"],
            decls=[
                "Becoming.OplaxHistory.bcRight_val_eq_of_eq",
                "Becoming.OplaxHistory.guarded_interchange_upgrades_iff_bc",
            ],
        )
        oh_receipt = census.run_census_on_dump(oh_dump, export_lean=False)
        self.assertEqual(oh_receipt["totals"]["dual_checked"], 2, msg=str(oh_receipt["items"]))
        self.assertEqual(oh_receipt["totals"]["failure_buckets"]["k_like"], 0)
        twin_tags = {
            tw["twin"]
            for it in oh_receipt["items"]
            for tw in (it.get("twins") or [])
        }
        self.assertIn("bcRight_val_eq_kfree", twin_tags)

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "EXACT_LEAN=0: Lean-invoking check deferred to Solo -j 1 slot",
    )
    def test_13_budget_escalation_and_explicit_cap(self) -> None:
        # Direct Nat.rec twins + staged op 5 budget escalation pass PremiseRecognition witness cert,
        # while an explicit tight caller cap is still strictly enforced.
        dump = census.run_dump_lean(
            ["Becoming.PremiseRecognition"],
            decls=["Becoming.PremiseRecognition.optVal_misspec_tight_witness_cert"],
        )
        ok_receipt = census.run_census_on_dump(dump, export_lean=False)
        self.assertEqual(ok_receipt["totals"]["dual_checked"], 1, msg=str(ok_receipt["items"]))
        self.assertEqual(ok_receipt["totals"]["failure_buckets"]["budget"], 0)

        tight_receipt = census.run_census_on_dump(
            dump,
            export_lean=False,
            budget={"max_traversals": 50000},
        )
        self.assertEqual(tight_receipt["totals"]["dual_checked"], 0)
        self.assertEqual(tight_receipt["totals"]["failure_buckets"]["budget"], 1)
        self.assertEqual(tight_receipt["items"][0]["code"], "E-LIMIT:TRAVERSAL")

    def test_14_preserve_std3_from_checks_grade_and_fresh_source_sha256(self) -> None:
        fresh_sha = census._module_source_hash("OperationalSpace.Base")
        self.assertIsNotNone(fresh_sha)
        self.assertEqual(len(str(fresh_sha)), 64)

        mock_dump = self._build_object_mock_dump()
        base_std3_item = {
            "name": "OperationalSpace.OperationalChannel.baseDist_dpi",
            "module": "OperationalSpace.Base",
            "grade": "lean_checked_std3_cited",
            "axioms": ["Classical.choice", "Quot.sound", "propext"],
        }
        base_per_mod = {
            "module": "OperationalSpace.Base",
            "source_sha256": fresh_sha,
            "targets": 1,
            "dual_checked": 0,
            "lean_checked_0ax": 0,
            "lean_checked_std3_cited": 1,
        }

        class _FakeEncodeServer:
            def __enter__(self) -> "_FakeEncodeServer":
                return self

            def __exit__(self, *_exc: object) -> None:
                return None

            def request(self, payload: dict[str, object]) -> dict[str, object]:
                act = payload.get("action")
                if act == "info":
                    return {"ok": True, "info": {"kernel": "daoli-ucic", "version": 1}}
                if act == "set_dump":
                    return {"ok": True, "count": len(mock_dump["decls"])}  # type: ignore[arg-type]
                if act == "verify_target":
                    return {
                        "ok": True,
                        "stratum": "S1",
                        "sha256": "0" * 64,
                        "steps": 4,
                        "closure_size": 2,
                        "cert_len": 128,
                        "twins": [],
                        "goal_source": "lean-exported",
                    }
                return {"ok": False, "code": "E-MOCK"}

        with mock.patch.object(census, "EncodeServer", _FakeEncodeServer):
            with tempfile.TemporaryDirectory() as td:
                td_path = Path(td)
                dump_path = td_path / "dump.json"
                dump_path.write_text(json.dumps(mock_dump), encoding="utf-8")

                # 1. Fresh source_sha256 + valid grade -> preserved cleanly
                fresh_prev = td_path / "fresh_prev.json"
                fresh_out = td_path / "fresh_out.json"
                fresh_prev.write_text(
                    json.dumps({"std3_sample": [base_std3_item], "per_module": [base_per_mod]}),
                    encoding="utf-8",
                )
                rc = census.main(
                    [
                        "--dump-json",
                        str(dump_path),
                        "--preserve-std3-from",
                        str(fresh_prev),
                        "--out",
                        str(fresh_out),
                    ]
                )
                self.assertEqual(rc, 0)
                receipt = json.loads(fresh_out.read_text(encoding="utf-8"))
                self.assertEqual(receipt["totals"]["lean_checked_std3_cited"], 1)
                self.assertEqual(receipt["totals"]["targets"], 2)
                self.assertEqual(len(receipt["std3_sample"]), 1)

                # 2. Stale source_sha256 -> rejected cleanly
                stale_prev = td_path / "stale_prev.json"
                stale_prev.write_text(
                    json.dumps(
                        {
                            "std3_sample": [base_std3_item],
                            "per_module": [{**base_per_mod, "source_sha256": "f" * 64}],
                        }
                    ),
                    encoding="utf-8",
                )
                with self.assertRaisesRegex(ValueError, "stale source_sha256"):
                    census.main(["--dump-json", str(dump_path), "--preserve-std3-from", str(stale_prev)])

                # 3. Wrong grade in std3_sample -> rejected cleanly
                bad_grade_prev = td_path / "bad_grade_prev.json"
                bad_grade_prev.write_text(
                    json.dumps(
                        {
                            "std3_sample": [{**base_std3_item, "grade": "dual_checked"}],
                            "per_module": [base_per_mod],
                        }
                    ),
                    encoding="utf-8",
                )
                with self.assertRaisesRegex(ValueError, "invalid grade"):
                    census.main(["--dump-json", str(dump_path), "--preserve-std3-from", str(bad_grade_prev)])

    @unittest.skipUnless(_has_kernel_wasm(), "daoli_kernel_wasm.wasm not built yet")
    def test_15_ty_only_goal_slicing_and_tamper(self) -> None:
        base_tag = {
            "name": "TestSlice.Tag",
            "kind": "ind",
            "module": "TestSlice",
            "declared_stratum": "S1",
            "level_params": 0,
            "eff_params": 0,
            "num_params": 0,
            "mutual_count": 1,
            "rec_name": "TestSlice.Tag.rec",
            "deps": [],
            "ty": ["sort", ["succ", ["zero"]]],
            "ctors": [
                {"name": "TestSlice.Tag.a", "ty": ["const", "TestSlice.Tag", []]},
                {"name": "TestSlice.Tag.b", "ty": ["const", "TestSlice.Tag", []]},
            ],
        }
        proof_helper = {
            "name": "TestSlice.proofHelper",
            "kind": "def",
            "module": "TestSlice",
            "declared_stratum": "S1",
            "level_params": 0,
            "eff_params": 0,
            "transparent": True,
            "totality": "Total",
            "deps": ["TestSlice.Tag"],
            "ty": ["pi", ["const", "TestSlice.Tag", []], ["const", "TestSlice.Tag", []]],
            "val": ["lam", ["const", "TestSlice.Tag", []], ["var", 0]],
        }
        root_ok = {
            "name": "TestSlice.root",
            "kind": "thm",
            "module": "TestSlice",
            "declared_stratum": "S1",
            "level_params": 0,
            "eff_params": 0,
            "totality": "Total",
            "deps": ["TestSlice.Tag", "TestSlice.proofHelper"],
            "ty": [
                "pi",
                ["const", "TestSlice.Tag", []],
                ["pi", ["sort", ["zero"]], ["pi", ["var", 0], ["var", 1]]],
            ],
            "val": [
                "lam",
                ["const", "TestSlice.Tag", []],
                [
                    "lam",
                    ["sort", ["zero"]],
                    [
                        "lam",
                        ["var", 0],
                        [
                            "app",
                            ["lam", ["const", "TestSlice.Tag", []], ["var", 1]],
                            ["app", ["const", "TestSlice.proofHelper", []], ["var", 2]],
                        ],
                    ],
                ],
            ],
        }
        root_tamper = {
            "name": "TestSlice.root",
            "kind": "thm",
            "module": "TestSlice",
            "declared_stratum": "S1",
            "level_params": 0,
            "eff_params": 0,
            "totality": "Total",
            "deps": ["TestSlice.Tag"],
            "ty": [
                "pi",
                ["const", "TestSlice.Tag", []],
                [
                    "pi",
                    ["sort", ["zero"]],
                    ["pi", ["var", 0], ["pi", ["var", 1], ["var", 2]]],
                ],
            ],
            "val": [
                "lam",
                ["const", "TestSlice.Tag", []],
                [
                    "lam",
                    ["sort", ["zero"]],
                    ["lam", ["var", 0], ["lam", ["var", 1], ["var", 0]]],
                ],
            ],
        }
        ok_dump = {
            "schema_version": "lean-to-dcert-v1",
            "goal_source": "lean-exported",
            "modules": ["TestSlice"],
            "targets": ["TestSlice.root"],
            "decls": [base_tag, proof_helper, root_ok],
        }
        tamper_dump = {
            "schema_version": "lean-to-dcert-v1",
            "goal_source": "lean-exported",
            "modules": ["TestSlice"],
            "targets": ["TestSlice.root"],
            "decls": [base_tag, root_tamper],
        }

        node = census.resolve_node_bin()
        wasm_repo_root = _resolve_kernel_wasm_repo_root()
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            ok_dump_path = td_path / "ok_dump.json"
            tamper_dump_path = td_path / "tamper_dump.json"
            cert_path = td_path / "ok.dcert"
            goal_path = td_path / "ok.goal.dcert"
            bad_cert_path = td_path / "bad.dcert"
            bad_goal_path = td_path / "bad.goal.dcert"
            ok_dump_path.write_text(json.dumps(ok_dump), encoding="utf-8")
            tamper_dump_path.write_text(json.dumps(tamper_dump), encoding="utf-8")

            proc_ok = subprocess.run(
                [
                    node,
                    "--no-maglev",
                    str(census.ENCODE_MJS),
                    "--dump",
                    str(ok_dump_path),
                    "--target",
                    "TestSlice.root",
                    "--out-cert",
                    str(cert_path),
                    "--out-goal",
                    str(goal_path),
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_ok.returncode, 0, msg=proc_ok.stderr + proc_ok.stdout)
            enc_ok = json.loads(proc_ok.stdout)
            self.assertTrue(enc_ok["ok"])
            self.assertEqual(enc_ok["closure_size"], 3)
            self.assertLess(enc_ok["goal_len"], enc_ok["cert_len"])

            v_ok = verify_dcert_files(cert_path, goal_path, repo_root=wasm_repo_root)
            self.assertTrue(v_ok["ok"], msg=str(v_ok))
            self.assertEqual(v_ok["stratum"], "S1")

            proc_bad = subprocess.run(
                [
                    node,
                    "--no-maglev",
                    str(census.ENCODE_MJS),
                    "--dump",
                    str(tamper_dump_path),
                    "--target",
                    "TestSlice.root",
                    "--out-cert",
                    str(bad_cert_path),
                    "--out-goal",
                    str(bad_goal_path),
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_bad.returncode, 0, msg=proc_bad.stderr + proc_bad.stdout)
            v_tamper = verify_dcert_files(cert_path, bad_goal_path, repo_root=wasm_repo_root)
            self.assertFalse(v_tamper["ok"])
            self.assertIn(v_tamper.get("code"), ("E-CERT-ROOT-MISMATCH", "E-GOAL-MISMATCH"))

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "EXACT_LEAN=0: Lean-invoking check deferred to Solo -j 1 slot",
    )
    @unittest.skipUnless(_has_kernel_wasm(), "daoli_kernel_wasm.wasm not built yet")
    def test_16_double_kernel_projection_chunking_and_opacity_closure(self) -> None:
        dump = census.run_dump_lean(
            ["Becoming.DoubleKernel"],
            decls=[
                "Becoming.DoubleKernel.Sig3Interp.ctorIdx",
                "Becoming.DoubleKernel.Sig3Interp.cell3Src_eq",
                "Becoming.DoubleKernel.finite_non_invertible_chiStep_witness",
            ],
        )
        decl_names = {d["name"] for d in dump["decls"]}
        for k in range(20):
            self.assertNotIn(
                f"Becoming.DoubleKernel.StrictDoubleCat._proj_{k}",
                decl_names,
                msg="Canonical .defnInfo projection should not duplicate as _proj_k",
            )
        receipt = census.run_census_on_dump(dump, export_lean=False)
        self.assertEqual(receipt["totals"]["dual_checked"], 3, msg=str(receipt["items"]))
        self.assertEqual(receipt["totals"]["lean_checked_0ax"], 0)
        self.assertEqual(receipt["totals"]["failure_buckets"]["budget"], 0)

    @unittest.skipUnless(_has_kernel_wasm(), "daoli_kernel_wasm.wasm not built yet")
    def test_17_law_projection_chunking_and_opacity_poison_recovery(self) -> None:
        # 1. Verify chunkLargeStructProjections chunks law fields (idx >= lawStart) across multiple chunks
        #    and passes frozen daoli_kernel_wasm.wasm without errors.
        eq_ind = {
            "name": "Eq",
            "kind": "ind",
            "module": "Init",
            "declared_stratum": "S1",
            "level_params": 1,
            "eff_params": 0,
            "num_params": 2,
            "mutual_count": 1,
            "rec_name": "Eq.rec",
            "deps": [],
            "ty": ["pi", ["sort", ["param", 0]], ["pi", ["var", 0], ["pi", ["var", 1], ["sort", ["zero"]]]]],
            "ctors": [
                {
                    "name": "Eq.refl",
                    "ty": [
                        "pi",
                        ["sort", ["param", 0]],
                        [
                            "pi",
                            ["var", 0],
                            [
                                "app",
                                ["app", ["app", ["const", "Eq", [["param", 0]]], ["var", 1]], ["var", 0]],
                                ["var", 0],
                            ],
                        ],
                    ],
                }
            ],
        }
        fields: list[object] = [["sort", ["succ", ["zero"]]], ["var", 0]]
        for i in range(26):
            fields.append(
                [
                    "app",
                    ["app", ["app", ["const", "Eq", [["succ", ["zero"]]]], ["var", 1 + i]], ["var", i]],
                    ["var", i],
                ]
            )
        ctor_ty: object = ["const", "TestLawStruct", []]
        for fld in reversed(fields):
            ctor_ty = ["pi", fld, ctor_ty]
        struct_ind = {
            "name": "TestLawStruct",
            "kind": "ind",
            "module": "TestLaw",
            "declared_stratum": "S1",
            "level_params": 0,
            "eff_params": 0,
            "num_params": 0,
            "mutual_count": 1,
            "rec_name": "TestLawStruct.rec",
            "deps": ["Eq"],
            "ty": ["sort", ["succ", ["succ", ["zero"]]]],
            "ctors": [{"name": "TestLawStruct.mk", "ty": ctor_ty}],
        }

        def make_proj(pname: str, idx: int) -> dict[str, object]:
            if idx == 0:
                field_expr: object = ["sort", ["succ", ["zero"]]]
                motive_lvl: list[object] = ["succ", ["succ", ["zero"]]]
                deps = ["TestLawStruct"]
            elif idx == 1:
                field_expr = ["app", ["const", "TestLawStruct.A", []], ["var", 0]]
                motive_lvl = ["succ", ["zero"]]
                deps = ["TestLawStruct", "TestLawStruct.A"]
            else:
                field_expr = [
                    "app",
                    [
                        "app",
                        ["app", ["const", "Eq", [["succ", ["zero"]]]], ["app", ["const", "TestLawStruct.A", []], ["var", 0]]],
                        ["app", ["const", "TestLawStruct.x", []], ["var", 0]],
                    ],
                    ["app", ["const", "TestLawStruct.x", []], ["var", 0]],
                ]
                motive_lvl = ["zero"]
                deps = ["TestLawStruct", "TestLawStruct.A", "TestLawStruct.x", "Eq"]
            motive = ["lam", ["const", "TestLawStruct", []], field_expr]
            minor: object = ["var", len(fields) - 1 - idx]
            for fld in reversed(fields):
                minor = ["lam", fld, minor]
            val = [
                "lam",
                ["const", "TestLawStruct", []],
                ["app", ["app", ["app", ["const", "TestLawStruct.rec", [motive_lvl]], motive], minor], ["var", 0]],
            ]
            ty = ["pi", ["const", "TestLawStruct", []], field_expr]
            return {
                "name": pname,
                "kind": "def",
                "module": "TestLaw",
                "declared_stratum": "S1",
                "level_params": 0,
                "eff_params": 0,
                "transparent": True,
                "totality": "Total",
                "deps": deps,
                "ty": ty,
                "val": val,
            }

        targets = [
            "TestLawStruct.A",
            "TestLawStruct.x",
            "TestLawStruct.l0",
            "TestLawStruct.l12",
            "TestLawStruct.l24",
        ]
        dump = {
            "schema_version": "lean-to-dcert-v1",
            "goal_source": "lean-exported",
            "modules": ["TestLaw"],
            "targets": targets,
            "decls": [
                eq_ind,
                struct_ind,
                make_proj("TestLawStruct.A", 0),
                make_proj("TestLawStruct.x", 1),
                make_proj("TestLawStruct.l0", 2),
                make_proj("TestLawStruct.l12", 14),
                make_proj("TestLawStruct.l24", 26),
            ],
        }
        receipt = census.run_census_on_dump(dump, export_lean=False)
        self.assertEqual(receipt["totals"]["dual_checked"], 5, msg=str(receipt["items"]))
        self.assertEqual(receipt["totals"]["lean_checked_0ax"], 0)
        self.assertEqual(receipt["totals"]["failure_buckets"]["budget"], 0)

        # 2. Verify verifyTargetWithOpacityFallback recovers from baseSafe poisoning
        node = census.resolve_node_bin()
        encode_url = census.ENCODE_MJS.as_uri()
        js_probe = f"""
import({json.dumps(encode_url)}).then(async (m) => {{
  const mkDef = (name, deps) => ({{
    name, kind: 'def', module: 'M', declared_stratum: 'S1',
    level_params: 0, eff_params: 0, transparent: true, totality: 'Total',
    deps, ty: ['sort', ['zero']], val: ['sort', ['zero']]
  }});
  // D_poison is checked before D_blocker; if D_blocker is transparent, kernel hits MEMORY_BUDGET
  // before reaching the late type-mismatch caused by D_poison being opaque.
  const byName = new Map([
    ['M.D_poison', mkDef('M.D_poison', [])],
    ['M.D_blocker', mkDef('M.D_blocker', [])],
    ['M.root', {{ ...mkDef('M.root', ['M.D_poison', 'M.D_blocker']), kind: 'thm' }}],
  ]);
  const origBuild = m.buildDcertPairFromIndex;
  const verifier = {{
    info: {{ ceilings: {{ max_steps: 200000000, max_level_branches: 16777216, max_traversals: 2000000000, max_depth: 2048, max_alloc_bytes: 1073741824 }} }},
    async verifyDcert(certBytes, goalBytes) {{
      // Inspect opaque flags by decoding or checking certBytes length? Better: track via mock on KernelVerifier?
      return {{ ok: true, stratum: 'S1' }};
    }}
  }};
  // Use a real mock verifier that intercepts buildDcertPairFromIndex-encoded transparent flags directly from DCERT bytes:
  // In DCERT, each def encodes transparent byte (0 or 1); instead just test via a closure-aware stub by scanning decl names.
  const opaqueVerifier = {{
    info: verifier.info,
    async verifyDcert(certBytes) {{
      // M.D_poison is id=1, M.D_blocker is id=2; find each name in certBytes and read transparent byte right after eff_params+taint+totality.
      const buf = Buffer.from(certBytes);
      const isOpaque = (nm) => {{
        const nb = Buffer.from(nm, 'utf8');
        const idx = buf.indexOf(nb);
        // After name: level_params(4) + eff_params(4) + taint(1+4+4=9) + totality(1) + transparent(1)
        const off = idx + nb.length + 4 + 4 + 9 + 1;
        return buf[off] === 0;
      }};
      if (!isOpaque('M.D_blocker')) return {{ ok: false, code: 'E-LIMIT:MEMORY_BUDGET', detail: 'LimitMemoryBudget' }};
      if (isOpaque('M.D_poison')) return {{ ok: false, code: 'E-KERNEL-TYPE-MISMATCH', detail: 'TypeMismatch' }};
      return {{ ok: true, stratum: 'S1', sha256: '0'.repeat(64), steps: 10 }};
    }}
  }};
  const out = await m.verifyTargetWithOpacityFallback(opaqueVerifier, byName, 'M.root');
  console.log(JSON.stringify(out.res));
}});
"""
        proc = subprocess.run(
            [node, "--no-maglev", "--input-type=module", "-e", js_probe],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr + proc.stdout)
        probe_res = json.loads(proc.stdout.strip().splitlines()[-1])
        self.assertTrue(probe_res["ok"], msg=str(probe_res))
        self.assertEqual(probe_res.get("opaque_defs_count"), 1)

    @unittest.skipIf(
        os.environ.get("EXACT_LEAN") == "0",
        "EXACT_LEAN=0: Lean-invoking check deferred to Solo -j 1 slot",
    )
    @unittest.skipUnless(_has_kernel_wasm(), "daoli_kernel_wasm.wasm not built yet")
    def test_18_double_kernel_budget_targets(self) -> None:
        targets = [
            "Becoming.DoubleKernel.evalGuardedProof._f",
            "Becoming.DoubleKernel.evalGuardedProof._sunfold",
            "Becoming.DoubleKernel.evalGuardedProof",
            "Becoming.DoubleKernel.guarded_oplax_sound",
            "Becoming.DoubleKernel.eqCert_sound",
            "Becoming.DoubleKernel.eqCert_preserves_weight",
            "Becoming.DoubleKernel.distinct_same_frame_gens_not_cert_eq",
            "Becoming.DoubleKernel.cell3_eq_preserves_endpoints",
            "Becoming.DoubleKernel.conservative_over_base_2d",
            "Becoming.DoubleKernel.hasEndpoints3_weight_mono",
            "Becoming.DoubleKernel.strict_2d_3d_noncollapse_witness",
            "Becoming.DoubleKernel.evalCell3Term_endpoints",
            "Becoming.DoubleKernel.evalCell3Term_compR_compat",
            "Becoming.DoubleKernel.free_3d_eval_sound.match_1_7",
            "Becoming.DoubleKernel.free_3d_eval_sound",
        ]
        dump = census.run_dump_lean(["Becoming.DoubleKernel"], decls=targets, include_helpers=True)
        receipt = census.run_census_on_dump(dump, export_lean=False)
        self.assertEqual(receipt["totals"]["dual_checked"], len(targets), msg=str(receipt["items"]))
        self.assertEqual(receipt["totals"]["lean_checked_0ax"], 0)
        self.assertEqual(receipt["totals"]["failure_buckets"]["budget"], 0)


if __name__ == "__main__":
    unittest.main()
