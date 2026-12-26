#!/usr/bin/env python3
"""Unit tests for wen/bridges/verify_bridges.py and wen/bridges/general/verify_general_bridges.py.

Pure Python stdlib only; safe under `python3 -B -O` (no bare `assert` statements).
Requires neither Lean nor Cargo.
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import contextlib
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import time
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
if str(REPO) not in sys.path:
    sys.path.insert(0, str(REPO))
if str(HERE / "general") not in sys.path:
    sys.path.insert(0, str(HERE / "general"))

from wen.bridges import verify_bridges as classic  # noqa: E402
from wen.bridges.general import verify_general_bridges as general  # noqa: E402

BOTH_MODULES = (("classic", classic), ("general", general))


class CacheDirAndSafetyTests(unittest.TestCase):
    def test_default_cache_dir_precedence_and_outside_repo(self) -> None:
        for label, mod in BOTH_MODULES:
            with self.subTest(module=label):
                with mock.patch.dict(os.environ, {}, clear=True):
                    d = mod.default_cache_dir()
                    self.assertNotEqual(d, REPO.resolve())
                    self.assertNotIn(REPO.resolve(), d.parents)
                    self.assertTrue(str(d).endswith("theories-wen-bridges"))
                with tempfile.TemporaryDirectory() as tmp:
                    xdg_path = Path(tmp) / "xdg"
                    with mock.patch.dict(os.environ, {"XDG_CACHE_HOME": str(xdg_path)}, clear=True):
                        self.assertEqual(
                            mod.default_cache_dir(),
                            (xdg_path / "theories-wen-bridges").resolve(),
                        )
                    custom_path = Path(tmp) / "custom-cache"
                    with mock.patch.dict(
                        os.environ,
                        {"XDG_CACHE_HOME": str(xdg_path), "WEN_BRIDGES_CACHE_DIR": str(custom_path)},
                        clear=True,
                    ):
                        self.assertEqual(mod.default_cache_dir(), custom_path.resolve())

    def test_ensure_safe_cache_dir_rejects_formal_and_repo_root(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            fake_formal = Path(tmp) / "formal"
            fake_formal.mkdir()
            safe_dir = Path(tmp) / "cache"
            for label, mod in BOTH_MODULES:
                with self.subTest(module=label):
                    self.assertEqual(mod.ensure_safe_cache_dir(safe_dir, fake_formal), safe_dir.resolve())
                    with self.assertRaises(mod.BridgeError):
                        mod.ensure_safe_cache_dir(fake_formal, fake_formal)
                    with self.assertRaises(mod.BridgeError):
                        mod.ensure_safe_cache_dir(fake_formal / "sub" / "cache", fake_formal)
                    with self.assertRaises(mod.BridgeError):
                        mod.ensure_safe_cache_dir(REPO / "formal" / ".cache", fake_formal)
                    with self.assertRaises(mod.BridgeError):
                        mod.ensure_safe_cache_dir(REPO, fake_formal)
                    with self.assertRaises(mod.BridgeError):
                        mod.ensure_safe_cache_dir(REPO / ".cache" / "wen-bridges", fake_formal)


class CacheKeyInvalidationTests(unittest.TestCase):
    def _make_fake_formal(self, root: Path) -> Path:
        formal = root / "formal"
        src_dir = formal / "Dao" / "Core"
        olean_dir = formal / ".lake" / "build" / "lib" / "lean" / "Dao" / "Core"
        src_dir.mkdir(parents=True)
        olean_dir.mkdir(parents=True)
        (src_dir / "Foo.lean").write_text("import Init\ndef x := 1\n", encoding="utf-8")
        (olean_dir / "Foo.olean").write_bytes(b"OLEAN-V1")
        return formal

    def test_dao_dep_digests_invalidates_on_source_olean_and_sidecar(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            formal = self._make_fake_formal(Path(tmp))
            for label, mod in BOTH_MODULES:
                with self.subTest(module=label):
                    d1 = mod.dao_dep_digests(formal, ["Dao.Core.Foo"])
                    k1 = mod.canonical_hash(d1)

                    # Changing .olean alone (same .lean source) MUST change the digest!
                    olean = formal / ".lake" / "build" / "lib" / "lean" / "Dao" / "Core" / "Foo.olean"
                    olean.write_bytes(b"OLEAN-V2")
                    d2 = mod.dao_dep_digests(formal, ["Dao.Core.Foo"])
                    k2 = mod.canonical_hash(d2)
                    self.assertNotEqual(k1, k2)

                    # Changing .lean source alone MUST change the digest!
                    src = formal / "Dao" / "Core" / "Foo.lean"
                    src.write_text("import Init\ndef x := 2\n", encoding="utf-8")
                    d3 = mod.dao_dep_digests(formal, ["Dao.Core.Foo"])
                    k3 = mod.canonical_hash(d3)
                    self.assertNotEqual(k2, k3)

                    # Adding a .olean.private sidecar MUST change the digest!
                    sidecar = olean.with_name("Foo.olean.private")
                    sidecar.write_bytes(b"PRIVATE-V1")
                    d4 = mod.dao_dep_digests(formal, ["Dao.Core.Foo"])
                    k4 = mod.canonical_hash(d4)
                    self.assertNotEqual(k3, k4)
                    sidecar.unlink()

                    # Restore baseline for next subtest.
                    src.write_text("import Init\ndef x := 1\n", encoding="utf-8")
                    olean.write_bytes(b"OLEAN-V1")

    def test_general_overlay_olean_takes_precedence_in_digests(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            formal = self._make_fake_formal(root)
            overlay = root / "overlay"
            ov_dir = overlay / "Dao" / "Core"
            ov_dir.mkdir(parents=True)
            (ov_dir / "InitOnly.olean").write_bytes(b"OVERLAY-V1")
            (formal / "Dao" / "Core" / "InitOnly.lean").write_text("import Init\n", encoding="utf-8")

            d1 = general.dao_dep_digests(formal, ["Dao.Core.InitOnly"], overlay=overlay)
            (ov_dir / "InitOnly.olean").write_bytes(b"OVERLAY-V2")
            d2 = general.dao_dep_digests(formal, ["Dao.Core.InitOnly"], overlay=overlay)
            self.assertNotEqual(general.canonical_hash(d1), general.canonical_hash(d2))

    def test_canonical_hash_sensitive_to_all_key_fields(self) -> None:
        base = {
            "schema": classic.CACHE_SCHEMA_VERSION + ":classic:bridge",
            "platform": "darwin/arm64",
            "toolchain": "leanprover/lean4:v4.30.0-rc2",
            "lean_flags": ["-DwarningAsError=true"],
            "lake_manifest_sha256": "aaa",
            "module": "WenBridges.GfpFixed",
            "source_sha256": "bbb",
            "export_key": "ccc",
            "export_olean_sha256": "ddd",
            "common_key": "eee",
            "common_olean_sha256": "fff",
            "dao_deps": [{"module": "Dao.Core.Kernel.Fixpoint", "src_sha256": "111", "olean_sha256": "222"}],
        }
        base_hash = classic.canonical_hash(base)
        for field, alt in (
            ("toolchain", "leanprover/lean4:v4.31.0"),
            ("platform", "linux/x86_64"),
            ("lean_flags", []),
            ("lake_manifest_sha256", "zzz"),
            ("source_sha256", "bbb2"),
            ("export_olean_sha256", "ddd2"),
            ("common_olean_sha256", "fff2"),
            ("dao_deps", [{"module": "Dao.Core.Kernel.Fixpoint", "src_sha256": "111", "olean_sha256": "333"}]),
        ):
            mutated = dict(base)
            mutated[field] = alt
            self.assertNotEqual(base_hash, classic.canonical_hash(mutated), msg=f"field {field} did not invalidate key")


class CorruptCacheFallbackTests(unittest.TestCase):
    def test_olean_cache_roundtrip_and_tamper_rejection(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for label, mod in BOTH_MODULES:
                with self.subTest(module=label):
                    cdir = root / label / "cache"
                    src_olean = root / label / "src.olean"
                    dst_olean = root / label / "dst.olean"
                    src_olean.parent.mkdir(parents=True, exist_ok=True)
                    src_olean.write_bytes(b"CLEAN-OLEAN-PAYLOAD")
                    key = "a" * 64
                    schema = mod.CACHE_SCHEMA_VERSION + ":test:olean"
                    module_name = "WenBridges.Common"

                    sha = mod.store_olean_cache(cdir, key, schema, module_name, src_olean, "")
                    self.assertEqual(sha, mod.sha256(src_olean))
                    # No leftover temp files.
                    self.assertEqual([p.name for p in cdir.glob(".tmp-*")], [])

                    hit = mod.load_olean_cache(cdir, key, schema, module_name, dst_olean)
                    self.assertIsNotNone(hit)
                    self.assertEqual(dst_olean.read_bytes(), b"CLEAN-OLEAN-PAYLOAD")

                    # Tamper .olean with same length (bitflip) -> must reject!
                    (cdir / (key + ".olean")).write_bytes(b"XLEAN-OLEAN-PAYLOAD")
                    with contextlib.redirect_stderr(io.StringIO()):
                        self.assertIsNone(mod.load_olean_cache(cdir, key, schema, module_name, dst_olean))

                    # Restore .olean and corrupt .meta.json -> must reject!
                    (cdir / (key + ".olean")).write_bytes(b"CLEAN-OLEAN-PAYLOAD")
                    (cdir / (key + ".meta.json")).write_text("{truncated", encoding="utf-8")
                    with contextlib.redirect_stderr(io.StringIO()):
                        self.assertIsNone(mod.load_olean_cache(cdir, key, schema, module_name, dst_olean))

                    # Wrong schema -> must reject!
                    mod.store_olean_cache(cdir, key, schema, module_name, src_olean, "")
                    with contextlib.redirect_stderr(io.StringIO()):
                        self.assertIsNone(mod.load_olean_cache(cdir, key, schema + ":other", module_name, dst_olean))

    def test_bridge_cache_roundtrip_and_tamper_rejection(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for label, mod in BOTH_MODULES:
                with self.subTest(module=label):
                    cdir = root / label / "bcache"
                    src_olean = root / label / "B.olean"
                    dst_olean = root / label / "restored.olean"
                    src_olean.parent.mkdir(parents=True, exist_ok=True)
                    src_olean.write_bytes(b"BRIDGE-OLEAN")
                    key = "b" * 64
                    schema = mod.CACHE_SCHEMA_VERSION + ":test:bridge"
                    module_name = "WenBridges.FakeBridge"
                    good_out = "bridge fake: guard passed\n'foo' does not depend on any axioms\n"
                    good_report = json.dumps({"id": "fake", "ok": True})

                    mod.store_bridge_cache(
                        cdir, key, schema, module_name, good_out,
                        [("fake.json", good_report)],
                        src_olean=src_olean,
                    )
                    hit = mod.load_bridge_cache(cdir, key, schema, module_name, dst_olean=dst_olean)
                    self.assertIsNotNone(hit)
                    self.assertEqual(hit["stdout"], good_out)
                    self.assertEqual(hit["reports"], [("fake.json", {"id": "fake", "ok": True})])
                    self.assertEqual(dst_olean.read_bytes(), b"BRIDGE-OLEAN")

                    meta_path = cdir / (key + ".meta.json")
                    base_meta = json.loads(meta_path.read_text(encoding="utf-8"))

                    # 1. Tamper report content without updating sha256 -> reject!
                    m1 = json.loads(json.dumps(base_meta))
                    m1["reports"][0]["content"] = json.dumps({"id": "evil"})
                    meta_path.write_text(json.dumps(m1), encoding="utf-8")
                    with contextlib.redirect_stderr(io.StringIO()):
                        self.assertIsNone(mod.load_bridge_cache(cdir, key, schema, module_name, dst_olean=dst_olean))

                    # 2. Tamper stdout to remove guard passed (even with updated sha256) -> reject!
                    m2 = json.loads(json.dumps(base_meta))
                    m2["stdout"] = "'foo' does not depend on any axioms\n"
                    m2["stdout_sha256"] = mod.sha256_bytes(m2["stdout"].encode("utf-8"))
                    meta_path.write_text(json.dumps(m2), encoding="utf-8")
                    with contextlib.redirect_stderr(io.StringIO()):
                        self.assertIsNone(mod.load_bridge_cache(cdir, key, schema, module_name, dst_olean=dst_olean))

                    # 3. Tamper stdout to inject dirty axiom -> reject!
                    m3 = json.loads(json.dumps(base_meta))
                    m3["stdout"] = "bridge fake: guard passed\n'foo' depends on axioms: [sorryAx]\n"
                    m3["stdout_sha256"] = mod.sha256_bytes(m3["stdout"].encode("utf-8"))
                    meta_path.write_text(json.dumps(m3), encoding="utf-8")
                    with contextlib.redirect_stderr(io.StringIO()):
                        self.assertIsNone(mod.load_bridge_cache(cdir, key, schema, module_name, dst_olean=dst_olean))

                    # 4. Unsafe path-traversal report filename -> reject!
                    m4 = json.loads(json.dumps(base_meta))
                    m4["reports"][0]["name"] = "../escape.json"
                    meta_path.write_text(json.dumps(m4), encoding="utf-8")
                    with contextlib.redirect_stderr(io.StringIO()):
                        self.assertIsNone(mod.load_bridge_cache(cdir, key, schema, module_name, dst_olean=dst_olean))

                    # 5. Empty reports list -> reject!
                    m5 = json.loads(json.dumps(base_meta))
                    m5["reports"] = []
                    meta_path.write_text(json.dumps(m5), encoding="utf-8")
                    with contextlib.redirect_stderr(io.StringIO()):
                        self.assertIsNone(mod.load_bridge_cache(cdir, key, schema, module_name, dst_olean=dst_olean))


class DaoFreshMtimeCompatibilityTests(unittest.TestCase):
    def _setup_tree(self, root: Path) -> tuple[Path, Path, Path, Path]:
        formal = root / "formal"
        src = formal / "Dao" / "Core" / "Sample.lean"
        olean = formal / ".lake" / "build" / "lib" / "lean" / "Dao" / "Core" / "Sample.olean"
        trace = olean.with_suffix(".trace")
        src.parent.mkdir(parents=True)
        olean.parent.mkdir(parents=True)
        src.write_text("import Init\ndef s := 1\n", encoding="utf-8")
        olean.write_bytes(b"OLEAN")
        return formal, src, olean, trace

    def test_stale_olean_rejected_and_lake_cache_restored_trace_accepted(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            formal, src, olean, trace = self._setup_tree(root)
            now = time.time()
            os.utime(olean, (now - 120, now - 120))
            os.utime(src, (now - 10, now - 10))

            for label, mod in BOTH_MODULES:
                with self.subTest(module=label):
                    with mock.patch.object(mod, "REPO", root):
                        # Stale .olean with no .trace -> MUST fail!
                        if trace.exists():
                            trace.unlink()
                        with contextlib.redirect_stderr(io.StringIO()):
                            with self.assertRaises(SystemExit) as cm:
                                mod.check_dao_fresh(formal, ["Dao.Core.Sample"])
                        self.assertEqual(cm.exception.code, 1)

                        # Stale .olean AND stale .trace -> MUST still fail!
                        trace.write_text('{"synthetic":true}', encoding="utf-8")
                        os.utime(trace, (now - 60, now - 60))
                        with contextlib.redirect_stderr(io.StringIO()):
                            with self.assertRaises(SystemExit) as cm:
                                mod.check_dao_fresh(formal, ["Dao.Core.Sample"])
                        self.assertEqual(cm.exception.code, 1)

                        # Hardlinked cache-restored .olean (older mtime) with fresh .trace -> MUST pass!
                        os.utime(trace, (now, now))
                        res = mod.check_dao_fresh(formal, ["Dao.Core.Sample"])
                        if label == "general":
                            sha_map, missing = res
                            self.assertEqual(missing, [])
                        else:
                            sha_map = res
                        self.assertIn("formal/Dao/Core/Sample.lean", sha_map)


class SelectionParallelAndOnlyLedgerSafetyTests(unittest.TestCase):
    def test_select_bridges_by_stem_and_dao_module(self) -> None:
        all_classic = sorted(p.stem for p in classic.HERE.glob("*.lean") if p.stem != classic.COMMON)
        sel, partial = classic.select_bridges(all_classic, classic.HERE, ["GfpFixed,ReadsOffIffFibers"])
        self.assertTrue(partial)
        self.assertEqual(sel, ["GfpFixed", "ReadsOffIffFibers"])

        # Dao module referenced in body (AgreeRefutesClosedCert only imports WenBridges.Common)
        sel_obs, partial_obs = classic.select_bridges(
            all_classic, classic.HERE, ["Dao.Core.Kernel.Observation"]
        )
        self.assertTrue(partial_obs)
        self.assertIn("AgreeRefutesClosedCert", sel_obs)
        self.assertIn("ReadsOffIffFibers", sel_obs)

        # Unknown selector MUST raise BridgeError
        with self.assertRaises(classic.BridgeError):
            classic.select_bridges(all_classic, classic.HERE, ["NoSuchBridgeXYZ"])

        # General bridges selection by exact stem and by Dao module
        all_gen = sorted(p.stem for p in general.HERE.glob("*.lean") if p.stem != general.COMMON)
        sel_g_stem, partial_g_stem = general.select_bridges(all_gen, general.HERE, ["FiniteLogReadableBridge"])
        self.assertTrue(partial_g_stem)
        self.assertEqual(sel_g_stem, ["FiniteLogReadableBridge"])
        sel_g, partial_g = general.select_bridges(all_gen, general.HERE, ["Dao.Core.Kernel.FiniteLog"])
        self.assertTrue(partial_g)
        self.assertIn("FiniteLogReadableBridge", sel_g)

    def test_bridge_layers_topological_and_cycle_detection(self) -> None:
        for label, mod in BOTH_MODULES:
            with self.subTest(module=label):
                self.assertEqual(
                    mod.bridge_layers(["B", "A", "C"], {"A": [], "B": ["A"], "C": []}),
                    [["A", "C"], ["B"]],
                )
                with self.assertRaises(mod.BridgeError):
                    mod.bridge_layers(["A", "B"], {"A": ["B"], "B": ["A"]})

    def test_per_bridge_report_dir_isolation_under_concurrency(self) -> None:
        """Concurrent workers writing identical filenames into per-bridge report dirs never collide."""
        with tempfile.TemporaryDirectory() as tmp:
            reports_root = Path(tmp) / "reports"
            reports_root.mkdir()
            names = [f"Bridge{i:02d}" for i in range(12)]

            def worker(name: str) -> tuple[str, dict]:
                rdir = reports_root / name
                rdir.mkdir(parents=True, exist_ok=True)
                # Intentionally write the SAME filename "report.json" in every worker!
                rp = rdir / "report.json"
                rp.write_text(json.dumps({"bridge": name}), encoding="utf-8")
                time.sleep(0.01)
                loaded = json.loads(rp.read_text(encoding="utf-8"))
                return name, loaded

            with ThreadPoolExecutor(max_workers=4) as pool:
                futs = {n: pool.submit(worker, n) for n in names}
                results = [futs[n].result() for n in names]

            self.assertEqual([n for n, _ in results], names)
            for n, payload in results:
                self.assertEqual(payload, {"bridge": n})

    def test_partial_ledger_check_and_no_overwrite(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            ledger_path = Path(tmp) / "ledger.json"
            original = {
                "export": {"sha256": "exp123"},
                "dao_toolchain": "leanprover/lean4:v4.30.0-rc2",
                "bridges": [
                    {"id": "law_a", "status": "verified"},
                    {"id": "law_b", "status": "verified"},
                ],
            }
            raw_before = json.dumps(original, indent=2, sort_keys=True) + "\n"
            ledger_path.write_text(raw_before, encoding="utf-8")

            for label, mod in BOTH_MODULES:
                with self.subTest(module=label):
                    # Matching subset passes without modifying ledger file
                    mod.check_partial_ledger(
                        ledger_path,
                        [{"id": "law_a", "status": "verified"}],
                        "exp123",
                        "leanprover/lean4:v4.30.0-rc2",
                    )
                    self.assertEqual(ledger_path.read_text(encoding="utf-8"), raw_before)

                    # Mismatched subset record fails cleanly
                    with self.assertRaises(mod.BridgeError):
                        mod.check_partial_ledger(
                            ledger_path,
                            [{"id": "law_a", "status": "changed"}],
                            "exp123",
                            "leanprover/lean4:v4.30.0-rc2",
                        )

                    # Export sha mismatch fails cleanly
                    with self.assertRaises(mod.BridgeError):
                        mod.check_partial_ledger(
                            ledger_path,
                            [{"id": "law_a", "status": "verified"}],
                            "different_exp",
                            "leanprover/lean4:v4.30.0-rc2",
                        )

                    # Ledger file was NEVER overwritten
                    self.assertEqual(ledger_path.read_text(encoding="utf-8"), raw_before)

    def test_only_mode_refuses_to_overwrite_full_ledger_end_to_end_mocked(self) -> None:
        """End-to-end mocked general main() with --only MUST NOT overwrite ledger and prints [PARTIAL]."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            cache_dir = Path(tmp) / "cache"
            formal = root / "formal"
            (formal / ".lake" / "build" / "lib" / "lean" / "Dao").mkdir(parents=True)
            (formal / "lean-toolchain").write_text("leanprover/lean4:v4.30.0-rc2\n", encoding="utf-8")
            (formal / "lake-manifest.json").write_text(json.dumps({"packagesDir": ".lake/packages", "packages": []}), encoding="utf-8")
            (formal / "Dao" / "Core" / "Kernel").mkdir(parents=True)
            (formal / "Dao" / "Core" / "Kernel" / "ModA.lean").write_text("import Init\n", encoding="utf-8")
            mod_a_olean = formal / ".lake" / "build" / "lib" / "lean" / "Dao" / "Core" / "Kernel" / "ModA.olean"
            mod_a_olean.parent.mkdir(parents=True)
            mod_a_olean.write_bytes(b"OLEAN-MODA")

            # Fake general bridge directory & Wen source
            gdir = root / "wen" / "bridges" / "general"
            (gdir / "export").mkdir(parents=True)
            export_path = gdir / "export" / "GeneralCorpus.lean"
            export_path.write_text(
                "import Init\nnamespace WenCone.law_a\nnamespace DaoliKernelV2Export\ntheorem law_a : True := trivial\nend DaoliKernelV2Export\nend WenCone.law_a\n",
                encoding="utf-8",
            )
            (gdir / "Common.lean").write_text("import WenBridges.General.Export.GeneralCorpus\n", encoding="utf-8")
            (gdir / "BridgeA.lean").write_text("import WenBridges.General.Common\nimport Dao.Core.Kernel.ModA\n", encoding="utf-8")
            (gdir / "BridgeB.lean").write_text("import WenBridges.General.Common\nimport Dao.Core.Kernel.ModA\n", encoding="utf-8")
            wen_src = root / "wen" / "sample.gwen"
            wen_src.write_text("律甲|law_a\n", encoding="utf-8")

            ledger_path = gdir / "general_bridges_ledger.json"
            sentinel = '{"sentinel":"DO_NOT_OVERWRITE"}\n'
            ledger_path.write_text(sentinel, encoding="utf-8")

            def fake_lean_process(formal_arg, lean_bin, base_lp, lroot, module, report_dir, *, extra_paths=(), num_threads=None):
                src = lroot / Path(*module.split(".")).with_suffix(".lean")
                src.with_suffix(".olean").write_bytes(b"FAKE-OLEAN:" + module.encode("utf-8"))
                if module == "WenBridges.General.BridgeA":
                    rec = {
                        "id": "law_a",
                        "wen": {
                            "name_zh": "律甲",
                            "name_en": "law_a",
                            "exported_as": "WenCone.law_a.DaoliKernelV2Export.law_a",
                            "file": "wen/sample.gwen",
                        },
                        "dao": {"file": "formal/Dao/Core/Kernel/ModA.lean", "name": "Dao.Core.Kernel.ModA.thm"},
                        "correspondence": {"grade": "a", "relation": "exact", "direction": "both"},
                        "axioms": [],
                    }
                    (report_dir / "law_a.json").write_text(json.dumps(rec), encoding="utf-8")
                    return "general bridge law_a: guard passed\n'law_a' does not depend on any axioms\n", 0.01
                return "", 0.01

            stdout_buf = io.StringIO()
            with (
                mock.patch.object(general, "HERE", gdir),
                mock.patch.object(general, "REPO", root),
                mock.patch.object(general, "EXPORT", export_path),
                mock.patch.object(general, "LEDGER", ledger_path),
                mock.patch.object(general, "check_outputs", return_value=None),
                mock.patch.object(general, "lean_env", return_value=("/fake/lean", "/fake/path")),
                mock.patch.object(general, "_run_lean_process", side_effect=fake_lean_process) as lean_mock,
                mock.patch.object(
                    sys,
                    "argv",
                    [
                        "verify_general_bridges.py",
                        "--formal-dir", str(formal),
                        "--no-regen",
                        "--only", "BridgeA",
                        "--cache-dir", str(cache_dir),
                        "--jobs", "2",
                    ],
                ),
                contextlib.redirect_stdout(stdout_buf),
            ):
                general.main()

            out1 = stdout_buf.getvalue()
            self.assertIn("[PARTIAL]", out1)
            self.assertIn("[PARTIAL] OK:", out1)
            # Must NOT start any line with unprefixed "OK:" so cutover_verify can't mistake it for a full pass
            self.assertFalse(any(ln.startswith("OK:") for ln in out1.splitlines()))
            # Committed ledger MUST be byte-for-byte untouched!
            self.assertEqual(ledger_path.read_text(encoding="utf-8"), sentinel)
            # First run compiled Export, Common, BridgeA = 3 calls
            self.assertEqual(lean_mock.call_count, 3)

            # Second run with same cache MUST hit cache (0 Lean invocations) AND STILL run Python checks!
            stdout_buf2 = io.StringIO()
            with (
                mock.patch.object(general, "HERE", gdir),
                mock.patch.object(general, "REPO", root),
                mock.patch.object(general, "EXPORT", export_path),
                mock.patch.object(general, "LEDGER", ledger_path),
                mock.patch.object(general, "check_outputs", return_value=None),
                mock.patch.object(general, "lean_env", return_value=("/fake/lean", "/fake/path")),
                mock.patch.object(general, "_run_lean_process", side_effect=fake_lean_process) as lean_mock2,
                mock.patch.object(
                    sys,
                    "argv",
                    [
                        "verify_general_bridges.py",
                        "--formal-dir", str(formal),
                        "--no-regen",
                        "--only", "BridgeA",
                        "--cache-dir", str(cache_dir),
                        "--jobs", "2",
                    ],
                ),
                contextlib.redirect_stdout(stdout_buf2),
            ):
                general.main()
            self.assertEqual(lean_mock2.call_count, 0)
            self.assertIn("bridge cache: 1/1 hit(s)", stdout_buf2.getvalue())

            # Third run: tamper live Wen source -> EVEN ON CACHE HIT, Python-side check_wen_source MUST FAIL!
            wen_src.write_text("renamed|other_law\n", encoding="utf-8")
            with (
                mock.patch.object(general, "HERE", gdir),
                mock.patch.object(general, "REPO", root),
                mock.patch.object(general, "EXPORT", export_path),
                mock.patch.object(general, "LEDGER", ledger_path),
                mock.patch.object(general, "check_outputs", return_value=None),
                mock.patch.object(general, "lean_env", return_value=("/fake/lean", "/fake/path")),
                mock.patch.object(general, "_run_lean_process", side_effect=fake_lean_process) as lean_mock3,
                mock.patch.object(
                    sys,
                    "argv",
                    [
                        "verify_general_bridges.py",
                        "--formal-dir", str(formal),
                        "--no-regen",
                        "--only", "BridgeA",
                        "--cache-dir", str(cache_dir),
                        "--jobs", "2",
                    ],
                ),
                contextlib.redirect_stdout(io.StringIO()),
                contextlib.redirect_stderr(io.StringIO()),
            ):
                with self.assertRaises(SystemExit) as cm:
                    general.main()
            self.assertEqual(cm.exception.code, 1)
            self.assertEqual(lean_mock3.call_count, 0)

            # Fourth run: --no-cache MUST recompile everything even with warm cache!
            wen_src.write_text("律甲|law_a\n", encoding="utf-8")
            with (
                mock.patch.object(general, "HERE", gdir),
                mock.patch.object(general, "REPO", root),
                mock.patch.object(general, "EXPORT", export_path),
                mock.patch.object(general, "LEDGER", ledger_path),
                mock.patch.object(general, "check_outputs", return_value=None),
                mock.patch.object(general, "lean_env", return_value=("/fake/lean", "/fake/path")),
                mock.patch.object(general, "_run_lean_process", side_effect=fake_lean_process) as lean_mock4,
                mock.patch.object(
                    sys,
                    "argv",
                    [
                        "verify_general_bridges.py",
                        "--formal-dir", str(formal),
                        "--no-regen",
                        "--only", "BridgeA",
                        "--no-cache",
                        "--cache-dir", str(cache_dir),
                        "--jobs", "2",
                    ],
                ),
                contextlib.redirect_stdout(io.StringIO()),
            ):
                general.main()
            self.assertEqual(lean_mock4.call_count, 3)

    def test_classic_corrupt_cache_fallback_and_only_ledger_safety_mocked(self) -> None:
        """End-to-end mocked classic main(): cache hit, corrupt-cache fallback, and --only safety."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            cache_dir = Path(tmp) / "cache"
            formal = root / "formal"
            (formal / ".lake" / "build" / "lib" / "lean" / "Dao").mkdir(parents=True)
            (formal / "lean-toolchain").write_text("leanprover/lean4:v4.30.0-rc2\n", encoding="utf-8")
            (formal / "lake-manifest.json").write_text(
                json.dumps({"packagesDir": ".lake/packages", "packages": []}), encoding="utf-8"
            )
            (formal / "Dao" / "Core" / "Kernel").mkdir(parents=True)
            (formal / "Dao" / "Core" / "Kernel" / "ModA.lean").write_text("import Init\n", encoding="utf-8")
            mod_a_olean = formal / ".lake" / "build" / "lib" / "lean" / "Dao" / "Core" / "Kernel" / "ModA.olean"
            mod_a_olean.parent.mkdir(parents=True)
            mod_a_olean.write_bytes(b"OLEAN-MODA")

            bdir = root / "wen" / "bridges"
            (bdir / "export").mkdir(parents=True)
            export_path = bdir / "export" / "NativeCorpus.lean"
            export_path.write_text(
                "import Init\nnamespace WenCone.law_a\nnamespace DaoliKernelV2Export\n"
                "theorem law_a : True := trivial\nend DaoliKernelV2Export\nend WenCone.law_a\n",
                encoding="utf-8",
            )
            (bdir / "Common.lean").write_text("import WenBridges.Export.NativeCorpus\n", encoding="utf-8")
            (bdir / "BridgeA.lean").write_text("import WenBridges.Common\nimport Dao.Core.Kernel.ModA\n", encoding="utf-8")
            (bdir / "BridgeB.lean").write_text("import WenBridges.Common\nimport Dao.Core.Kernel.ModA\n", encoding="utf-8")
            # Minimal downstream proof stubs so main() can read their imports
            proofs = root / "wen" / "proofs"
            proofs.mkdir(parents=True)
            for pname in ("RepairFromWen.lean", "ReadingFromWen.lean", "ShengshengFromWen.lean"):
                (proofs / pname).write_text("import WenBridges.BridgeB\nimport Dao.Core.Kernel.ModA\n", encoding="utf-8")
            wen_src = root / "wen" / "sample.wenz"
            wen_src.write_text("律甲|law_a (理) ( [x : Nat] )\n", encoding="utf-8")

            ledger_path = root / "wen" / "spec" / "bridges_ledger.json"
            ledger_path.parent.mkdir(parents=True)
            sentinel = '{"sentinel":"CLASSIC_DO_NOT_OVERWRITE"}\n'
            ledger_path.write_text(sentinel, encoding="utf-8")

            def fake_lean_process(
                formal_arg, toolchain, lroot, module, report_dir, *,
                run_args=None, lean_bin=None, base_lean_path=None, num_threads=None,
            ):
                src = lroot / Path(*module.split(".")).with_suffix(".lean")
                src.with_suffix(".olean").write_bytes(b"CLASSIC-OLEAN:" + module.encode("utf-8"))
                if module == "WenBridges.BridgeA":
                    rec = {
                        "id": "law_a",
                        "wen": {
                            "name_zh": "律甲",
                            "name_en": "law_a",
                            "exported_as": "WenCone.law_a.DaoliKernelV2Export.law_a",
                            "file": "wen/sample.wenz",
                            "wen_core_file": "wen/sample.wenz",
                        },
                        "dao": {"file": "formal/Dao/Core/Kernel/ModA.lean", "name": "Dao.Core.Kernel.ModA.thm"},
                        "correspondence": {"grade": "a", "relation": "exact"},
                        "entries": [
                            {"sort": "carrier", "wen": {"index": 0, "name": "x"}},
                            {"sort": "conclusion", "wen": {"index": 1, "name": "c"}},
                        ],
                        "usage_cross_check": {
                            "agree": True,
                            "dao_unused_premises": [],
                            "leaves": [],
                        },
                    }
                    (report_dir / "law_a.json").write_text(json.dumps(rec), encoding="utf-8")
                    return "bridge law_a: guard passed\n'law_a' does not depend on any axioms\n", 0.01
                return "", 0.01

            def run_once(extra_argv: list[str]) -> tuple[str, int]:
                buf = io.StringIO()
                err = io.StringIO()
                with (
                    mock.patch.object(classic, "HERE", bdir),
                    mock.patch.object(classic, "REPO", root),
                    mock.patch.object(classic, "EXPORT", export_path),
                    mock.patch.object(classic, "LEDGER", ledger_path),
                    mock.patch.object(classic, "SPINE_EXTRACT", root / "missing_spine.json"),
                    mock.patch.object(classic, "check_outputs", return_value=None),
                    mock.patch.object(classic, "lean_env", return_value=("/fake/lean", "/fake/path")),
                    mock.patch.object(classic, "_run_lean_process", side_effect=fake_lean_process) as m,
                    mock.patch.object(
                        sys,
                        "argv",
                        [
                            "verify_bridges.py",
                            "--formal-dir", str(formal),
                            "--no-regen",
                            "--cache-dir", str(cache_dir),
                            *extra_argv,
                        ],
                    ),
                    contextlib.redirect_stdout(buf),
                    contextlib.redirect_stderr(err),
                ):
                    classic.main()
                return buf.getvalue(), m.call_count

            # 1. Cold --only BridgeA compiles Export + Common + BridgeA (3 calls), refuses to overwrite ledger
            out1, calls1 = run_once(["--only", "BridgeA", "--jobs", "2"])
            self.assertEqual(calls1, 3)
            self.assertIn("[PARTIAL] OK:", out1)
            self.assertEqual(ledger_path.read_text(encoding="utf-8"), sentinel)

            # 2. Warm --only BridgeA hits cache (0 calls)
            out2, calls2 = run_once(["--only", "BridgeA", "--jobs", "2"])
            self.assertEqual(calls2, 0)
            self.assertIn("bridge cache: 1/1 hit(s)", out2)

            # 3. Corrupt BridgeA's cached .meta.json -> falls back to recompiling ONLY BridgeA (1 call)!
            bridge_metas = list((cache_dir / "classic" / "v1" / "bridges").glob("*.meta.json"))
            self.assertEqual(len(bridge_metas), 1)
            bridge_metas[0].write_text("{CORRUPT_JSON", encoding="utf-8")
            _, calls3 = run_once(["--only", "BridgeA", "--jobs", "2"])
            self.assertEqual(calls3, 1)

            # 4. Corrupt Export's cached .olean -> falls back to recompiling Export (1 call),
            #    while Common + BridgeA still hit because regenerated Export.olean has identical hash!
            export_oleans = list((cache_dir / "classic" / "v1" / "export").glob("*.olean"))
            self.assertEqual(len(export_oleans), 1)
            export_oleans[0].write_bytes(b"TAMPERED")
            _, calls4 = run_once(["--only", "BridgeA", "--jobs", "2"])
            self.assertEqual(calls4, 1)


if __name__ == "__main__":
    unittest.main(verbosity=2)
