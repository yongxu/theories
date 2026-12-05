#!/usr/bin/env python3
"""Regression tests for systemic root-cause fixes (pure stdlib, `-B -O` safe).

AI-written (28 November 2026). Verifies:
1. Zero Python `ast.Assert` statements across active Lean checkers, periphery
   checkers, fetchers, and core verification tools (`-O` safety).
2. `scratch_build.py` rejects nonexistent overlay directories without creating
   any `.build/` leak in cwd.
3. `atlas_index.py --check` never unlinks a user-supplied `--db` file.
4. `check_periphery.py` fails closed when a selected/all receipt remains stale
   even if a child checker exits 0.
5. `gate.py push` fails closed when `push_screen.sh` exits nonzero with
   unrecognized output.
6. `artifacts_policy.py` rejects new `*-checks/`, `verification-history/`,
   `.build/`, `.olean`, oversized blobs, and add-then-delete intermediate
   commits while allowing deletions of grandfathered legacy debt.
7. `architecture_map.py` dynamically renders live counts into SVG `<desc>`,
   `subtitle`, `l1a_head`, and `l1b_head` (no stale `444`/`423`/`19-module`/`39 tests`).
8. `architecture_map.py` fits a label several times its present length (row NW): no exception, every word of it in
   the SVG, its boxes still apart and inside their containers, the picture taller.
"""
from __future__ import annotations

import ast
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[3]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.research import architecture_map, artifacts_policy, atlas_index, gate, live_metrics

LEAN_ROOT = ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean"


class VerifierDashOSafetyTests(unittest.TestCase):
    def test_no_bare_asserts_in_active_verifiers_and_fetchers(self) -> None:
        manifest = json.loads((LEAN_ROOT / "periphery-manifest.json").read_text(encoding="utf-8"))
        paths = [
            LEAN_ROOT / "becoming/check_becoming.py",
            LEAN_ROOT / "becoming/scratch_build.py",
            LEAN_ROOT / "module_checker.py",
            LEAN_ROOT / "check_periphery.py",
            LEAN_ROOT / "audit_support.py",
            LEAN_ROOT / "universal-ethics/generative-capacity/check.py",
            ROOT / "experiments/integrated-correction/general-framework/generative-basis/inquiry-correspondence/situated-recovery/fetch_sources.py",
            ROOT / "tools/research/check_foundation_freeze.py",
            ROOT / "tools/research/zh_fronts.py",
            ROOT / "tools/research/atlas_index.py",
            ROOT / "tools/research/gate.py",
            ROOT / "tools/research/artifacts_policy.py",
            ROOT / "tools/research/evidence_migration.py",
            ROOT / "tools/research/run_experiment_tests.py",
            ROOT / "tools/research/tests/test_map_sheet.py",
            ROOT / "tools/research/tests/test_the_map.py",
        ]
        for entry in manifest["modules"]:
            p = LEAN_ROOT / entry["checker"]
            if p not in paths:
                paths.append(p)

        offenders: dict[str, list[int]] = {}
        for p in paths:
            self.assertTrue(p.is_file(), f"missing verifier file: {p}")
            tree = ast.parse(p.read_text(encoding="utf-8"), filename=str(p))
            lines = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            if lines:
                offenders[str(p.relative_to(ROOT))] = lines
        self.assertEqual(offenders, {}, f"bare `assert` statements vanish under python3 -O: {offenders}")


class ScratchBuildLeakPreventionTests(unittest.TestCase):
    def test_nonexistent_overlay_refused_without_creating_dir(self) -> None:
        script = LEAN_ROOT / "becoming/scratch_build.py"
        with tempfile.TemporaryDirectory() as tmp:
            proc = subprocess.run(
                [sys.executable, "-B", "-O", str(script), "Becoming.PaceCore", "Becoming.SeekingRuns"],
                cwd=tmp,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            self.assertEqual(proc.returncode, 2, f"stdout={proc.stdout}\nstderr={proc.stderr}")
            self.assertFalse((Path(tmp) / "Becoming.PaceCore").exists(),
                             "scratch_build.py leaked a directory into cwd for a nonexistent overlay!")


class AtlasIndexCheckSafetyTests(unittest.TestCase):
    def test_check_mode_never_unlinks_existing_db_target(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            precious = Path(tmp) / "do_not_delete.txt"
            precious.write_text("precious user file", encoding="utf-8")
            minimal_src = {
                "atlas": {"dynamics": [], "exits": [], "transitions": [], "hypotheses": [], "tests": [], "crosswalk": []},
                "graph": {"nodes": [], "edges": []},
                "records": [],
                "families": [],
            }
            with mock.patch.object(atlas_index, "load", return_value=minimal_src), \
                 mock.patch.object(atlas_index, "build", return_value=None), \
                 mock.patch.object(atlas_index, "measure", return_value={
                     "exits_to_dynamic": 0, "exits_to_text": 0, "exits_named_without_law": 0, "exits": 0,
                     "tests_record_exact": 0, "tests_record_ambiguous": 0, "tests_record_mention_only": 0,
                     "tests_record_none": 0, "targets_record": 0, "targets_home_only": 0, "targets": 0,
                     "uncited": 0, "live_theorems": 0,
                 }), \
                 mock.patch.object(atlas_index, "page", return_value="stub"):
                atlas_index.main(["--check", "--db", str(precious)])
            self.assertTrue(precious.is_file(), "atlas_index --check deleted an existing --db target!")
            self.assertEqual(precious.read_text(encoding="utf-8"), "precious user file")


class GatePushFailClosedTests(unittest.TestCase):
    def test_unrecognized_nonzero_push_screen_fails_closed(self) -> None:
        fake_proc = subprocess.CompletedProcess(
            args=["bash", "push_screen.sh"],
            returncode=127,
            stdout="bash: push_screen.sh: unexpected crash without section header\n",
        )
        ok_proc = subprocess.CompletedProcess(args=["git"], returncode=0, stdout="")
        with mock.patch.object(gate.subprocess, "run", side_effect=[ok_proc, fake_proc]), \
             mock.patch.object(gate, "git", return_value="deadbee\n"):
            code, res = gate.push("HEAD", "0123456789abcdef")
        self.assertEqual(code, 1, f"gate.push converted unrecognized nonzero exit to pass: {res}")
        self.assertIn("push_screen_error", res["other_findings"])


class CheckPeripheryFailClosedTests(unittest.TestCase):
    def test_stale_after_fails_even_when_child_exits_zero(self) -> None:
        import importlib.util
        spec = importlib.util.spec_from_file_location("check_periphery_mod", LEAN_ROOT / "check_periphery.py")
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)

        fake_manifest = {
            "toolchain": "leanprover/lean4:v4.30.0-rc2",
            "modules": [{
                "module": "FakeMod",
                "layer": "L2-continuous",
                "package": "FakePkg",
                "toolchain": "leanprover/lean4:v4.30.0-rc2",
                "checker": "fake/check.py",
                "receipt": "fake/receipt.json",
                "source": "fake/FakeMod.lean",
            }],
        }
        fake_stale = {"module": "FakeMod", "stale": True, "problems": ["stale own-source"]}
        zero_proc = subprocess.CompletedProcess(args=["python3"], returncode=0, stdout="ok\n")
        with mock.patch.object(mod.MANIFEST.__class__, "read_text", return_value=json.dumps(fake_manifest)), \
             mock.patch.object(mod, "expected_workspace_toolchain", return_value="leanprover/lean4:v4.30.0-rc2"), \
             mock.patch.object(mod, "audit_entry", return_value=fake_stale), \
             mock.patch.object(mod.subprocess, "run", return_value=zero_proc), \
             mock.patch.object(sys, "argv", ["check_periphery.py", "--all"]):
            rc = mod.main()
        self.assertEqual(rc, 1, "check_periphery --all returned 0 even though stale_after was non-empty!")


class ArtifactAdmissionPolicyTests(unittest.TestCase):
    def _git(self, cwd: Path, *args: str) -> str:
        proc = subprocess.run(["git", *args], cwd=str(cwd), stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if proc.returncode != 0:
            raise RuntimeError(f"git {args} failed: {proc.stderr}")
        return proc.stdout.strip()

    def test_staged_tree_and_range_admission_rules(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            self._git(repo, "init", "-q")
            self._git(repo, "config", "user.email", "test@example.com")
            self._git(repo, "config", "user.name", "Test")
            # Initial commit contains grandfathered legacy debt + normal source.
            (repo / "src.lean").write_text("def x := 1\n", encoding="utf-8")
            (repo / "legacy-checks/run1").mkdir(parents=True)
            (repo / "legacy-checks/run1/old.json").write_text("{}\n", encoding="utf-8")
            (repo / "crosswalk-checks.json").write_text("{}\n", encoding="utf-8")
            self._git(repo, "add", ".")
            self._git(repo, "commit", "-q", "-m", "base")
            base = self._git(repo, "rev-parse", "HEAD")

            # Clean staged index with grandfathered debt passes.
            res = artifacts_policy.check_staged(repo, grandfather_ref=base)
            self.assertTrue(res["ok"], res)

            # Deleting legacy debt passes.
            self._git(repo, "rm", "-q", "legacy-checks/run1/old.json")
            res_del = artifacts_policy.check_staged(repo, grandfather_ref=base)
            self.assertTrue(res_del["ok"], res_del)
            self._git(repo, "reset", "-q", "HEAD", "--", "legacy-checks/run1/old.json")
            self._git(repo, "checkout", "-q", "--", "legacy-checks/run1/old.json")

            # Staging new *-checks, .build, .olean, or >max_bytes fails closed.
            (repo / "new-checks").mkdir()
            (repo / "new-checks/snap.json").write_text("{}\n", encoding="utf-8")
            (repo / "Foo.olean").write_bytes(b"bin")
            (repo / "sub/.build").mkdir(parents=True)
            (repo / "sub/.build/a.txt").write_text("x", encoding="utf-8")
            (repo / "big.bin").write_bytes(b"0" * 101)
            self._git(repo, "add", "new-checks/snap.json", "Foo.olean", "sub/.build/a.txt", "big.bin")
            res_bad = artifacts_policy.check_staged(repo, grandfather_ref=base, max_bytes=100)
            self.assertFalse(res_bad["ok"])
            bad_paths = {v["path"] for v in res_bad["violations"]}
            self.assertEqual(bad_paths, {"new-checks/snap.json", "Foo.olean", "sub/.build/a.txt", "big.bin"})

            # Commit then delete in a second commit: --range STILL catches the intermediate addition!
            self._git(repo, "commit", "-q", "-m", "introduce bad")
            self._git(repo, "rm", "-q", "new-checks/snap.json", "Foo.olean", "sub/.build/a.txt", "big.bin")
            self._git(repo, "commit", "-q", "-m", "hide bad")
            res_range = artifacts_policy.check_range(repo, f"{base}..HEAD", grandfather_ref=base, max_bytes=100)
            self.assertFalse(res_range["ok"], "range mode missed add-then-delete forbidden artifacts!")
            self.assertEqual({v["path"] for v in res_range["violations"]}, bad_paths)


class ExternalRunAndReceiptAtomicityTests(unittest.TestCase):
    def test_output_paths_defaults_external_and_publish_preserves_passing_receipt(self) -> None:
        import importlib.util
        spec = importlib.util.spec_from_file_location("check_becoming_mod", LEAN_ROOT / "becoming/check_becoming.py")
        cb = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(cb)

        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            fake_receipt = tmp_path / "pkg/pkg-verification.json"
            fake_retained = tmp_path / "pkg/pkg-checks"
            with mock.patch.object(cb, "OUT", None), \
                 mock.patch.object(cb, "IN_TREE_RUNS", False), \
                 mock.patch.object(cb, "CACHE", tmp_path / "ext-cache"):
                out_r, out_runs = cb.output_paths(fake_receipt, fake_retained)
            self.assertEqual(out_r, fake_receipt)
            self.assertEqual(out_runs, tmp_path / "ext-cache/runs/pkg-checks")
            self.assertNotIn(fake_retained.parent, out_runs.parents)

            # Passing receipt promoted atomically; subsequent failed run leaves passing receipt intact!
            run1 = tmp_path / "ext-cache/runs/pkg-checks/run1"
            run2 = tmp_path / "ext-cache/runs/pkg-checks/run2"
            run1.mkdir(parents=True)
            run2.mkdir(parents=True)
            cb.publish_receipt(fake_receipt, run1, {"status": "passed", "utc": "run1"})
            self.assertEqual(json.loads(fake_receipt.read_text(encoding="utf-8"))["utc"], "run1")
            cb.publish_receipt(fake_receipt, run2, {"status": "failed", "utc": "run2", "error": "boom"})
            self.assertEqual(json.loads(fake_receipt.read_text(encoding="utf-8"))["utc"], "run1")
            self.assertEqual(json.loads((run2 / "verification.json").read_text(encoding="utf-8"))["status"], "failed")

    def test_passed_receipts_prunes_snapshot_dirs_by_default(self) -> None:
        import importlib.util
        spec = importlib.util.spec_from_file_location("check_becoming_mod2", LEAN_ROOT / "becoming/check_becoming.py")
        cb = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(cb)

        receipts = cb.passed_receipts()
        paths = [rel for rel, _ in receipts]
        snap_paths = [
            p for p in paths
            if any(part.endswith("-checks") or part in {"verification-history", "verification-runs"}
                   for part in Path(p).parts[:-1])
        ]
        self.assertEqual(snap_paths, [], f"passed_receipts still traversed snapshot dirs: {snap_paths[:5]}")


class ArchitectureSvgSingleSourceTests(unittest.TestCase):
    def test_svg_desc_and_headers_match_live_metrics(self) -> None:
        snap = live_metrics.snapshot(ROOT)
        ln, pm, rt = snap["lean"], snap["periphery"], snap["runtime"]
        for lang in ("en", "zh"):
            svg = architecture_map.build_svg(lang)
            self.assertIn(ln["closure_modules"], svg)
            self.assertIn(ln["core_modules"], svg)
            self.assertIn(f"{pm['total']}-MODULE" if lang == "en" else f"{pm['total']} 模块", svg)
            self.assertIn(f"{rt['tests']} tests" if lang == "en" else f"{rt['tests']} 单测", svg)
            for stale in ("444 closure", "423 core", "19-module", "39 tests", "444 闭包", "423 核心", "19 模块", "39 单测"):
                self.assertIsNone(
                    re.search(rf"(?<!\d){re.escape(stale)}", svg),
                    f"stale count {stale!r} leaked into {lang} SVG",
                )


class ArchitectureSvgLongLabelTests(unittest.TestCase):
    """Row NW, at Ren's word: a longer label wraps and its box grows; nothing is cut and nothing stops the render."""

    def build(self, lang: str, labels: dict) -> tuple[str, object]:
        from xml.sax.saxutils import escape
        built = []
        render = architecture_map.SvgBuilder.render

        def keep(self, total_height):
            built.append(self)
            return render(self, total_height)
        with mock.patch.dict(architecture_map.SPEC[lang], labels), \
                mock.patch.object(architecture_map.SvgBuilder, "render", keep):
            svg = architecture_map.build_svg(lang)
        self.escape = escape
        return svg, built[0]

    def test_labels_several_times_longer_fit(self) -> None:
        for lang in ("en", "zh"):
            spec = architecture_map.SPEC[lang]
            long = {
                "laws": [(name * 4, sub * 4) for name, sub in spec["laws"]],
                "pillars": [(t, " · ".join([sub] * 4)) for t, sub in spec["pillars"]],
                "rule2_pill": " ".join([spec["rule2_pill"]] * 3),
                "emp_lines": [(" ".join([line] * 3), red) for line, red in spec["emp_lines"]],
                "l3_cards": [tuple(" ".join([x] * 4) for x in card) for card in spec["l3_cards"]],
                "bridge_note": " ".join([spec["bridge_note"]] * 6),
            }
            plain = architecture_map.build_svg(lang)
            svg, builder = self.build(lang, long)
            self.assertEqual(builder.validate(int(svg.split('height="', 1)[1].split('"', 1)[0])), [], lang)
            texts = " ".join(c[0] for c in builder.text_checks)
            for label in [long["rule2_pill"], long["bridge_note"], *(l for l, _ in long["emp_lines"]),
                          *(x for card in long["l3_cards"] for x in card), *(x for pair in long["laws"] for x in pair)]:
                if lang == "en":  # Chinese wraps between characters, so only English words are whole on a line
                    for word in label.split():
                        self.assertIn(self.escape(word), svg)
                self.assertIn(label.replace(" ", ""), texts.replace(" ", ""), label[:40])
            height = lambda s: float(s.split('height="', 1)[1].split('"', 1)[0])  # noqa: E731
            self.assertGreater(height(svg), height(plain))


class EvidenceMigrationSafetyTests(unittest.TestCase):
    def test_classify_snapshot_separates_authored_proof_receipt_and_disposable(self) -> None:
        from tools.research import evidence_migration as em
        self.assertEqual(
            em.classify_snapshot_entry("x/review-checks/HM.lean", None),
            "authored_or_proof_in_snapshot",
        )
        self.assertEqual(
            em.classify_snapshot_entry(
                "x/foo-checks/2026/a.json",
                {"ref_records": ["r1"], "roles": ["receipt"], "binding_records": ["r1"], "canonical_records": []},
            ),
            "receipt_bound_snapshot",
        )
        self.assertEqual(
            em.classify_snapshot_entry("x/foo-checks/2026/debug.log", None),
            "disposable_snapshot_artifact",
        )

    def test_rehearse_export_refuses_destination_inside_repo(self) -> None:
        from tools.research import evidence_migration as em
        with self.assertRaises(ValueError):
            em.rehearse_clean_export(ROOT, ROOT / "tmp/illegal-in-repo-export", run_checks=False)


if __name__ == "__main__":
    unittest.main()
