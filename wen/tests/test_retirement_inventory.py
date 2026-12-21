#!/usr/bin/env python3
"""Tests for wen/scripts/retirement_inventory.py (standard library only; safe under -O).

Run: python3 -B -m unittest wen/tests/test_retirement_inventory.py
"""
from __future__ import annotations

import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import time
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "scripts"))

import retirement_inventory as ri  # noqa: E402


def write(root: Path, rel: str, text: str) -> None:
    p = root / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(text, encoding="utf-8")


class FixtureTree(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="ri-test-")
        self.root = Path(self._tmp.name)
        ri.build_fixture(self.root)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def scan(self) -> dict[str, ri.Artefact]:
        arts, _ = ri.scan(ri.WorkTree(self.root))
        return {a.id: a for a in arts}


class TheThreeHardConsumers(FixtureTree):
    """Each artefact below has exactly one consumer, of a kind a careless scan misses."""

    def test_dev_dependency_is_a_consumer(self) -> None:
        art = self.scan()["pkg:helper-dev"]
        self.assertEqual(
            sorted(art.consumers.items()),
            [(("wen/crates/app/Cargo.toml", "cargo-manifest"), {"cargo:dev-dependencies"})],
        )

    def test_wasm_name_built_at_run_time_is_a_consumer(self) -> None:
        art = self.scan()["pkg:glyph-wasm"]
        self.assertEqual(list(art.consumers), [("wen/web/loader.mjs", "web")])

    def test_markdown_link_is_a_consumer(self) -> None:
        art = self.scan()["pkg:doc-only"]
        self.assertEqual(list(art.consumers), [("docs/notes.md", "markdown")])
        self.assertEqual(art.consumers[("docs/notes.md", "markdown")], {"path:link", "name:link", "name:code"})

    def test_own_tree_history_and_membership_are_not_uses(self) -> None:
        self.assertEqual(self.scan()["pkg:orphan"].consumers, {})

    def test_fixture_errors_empty_for_the_real_scanner(self) -> None:
        self.assertEqual(ri.fixture_errors(), [])


class TheGateCatchesABrokenScanner(unittest.TestCase):
    """Mutations of the scanner: the gate's fixture must notice each one."""

    def test_without_dev_dependencies(self) -> None:
        with mock.patch.object(ri, "DEP_TABLES", ("dependencies", "build-dependencies")):
            errors = ri.fixture_errors()
        self.assertTrue(any("pkg:helper-dev" in e for e in errors), errors)

    def test_without_name_matching(self) -> None:
        with mock.patch.object(ri.Index, "names_in", lambda self, text: iter(())):
            errors = ri.fixture_errors()
        self.assertTrue(any("pkg:glyph-wasm" in e for e in errors), errors)

    def test_without_markdown(self) -> None:
        with mock.patch.object(ri, "is_excluded", lambda rel: rel.endswith(".md") or rel in ri.SELF_FILES):
            errors = ri.fixture_errors()
        self.assertTrue(any("pkg:doc-only" in e for e in errors), errors)

    def test_raw_search_reports_a_scanner_miss(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            ri.build_fixture(root)
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                self.assertEqual(ri.run_check(root), 0)
            # Blind the structured scan to names: the independent raw search must report the miss.
            with mock.patch.object(ri.Index, "names_in", lambda self, text: iter(())):
                arts, _ = ri.scan(ri.WorkTree(root))
            unused = [a for a in arts if not a.consumers]
            hits = ri.raw_mentions(ri.WorkTree(root), unused)
            self.assertIn("pkg:glyph-wasm", hits)
            self.assertNotIn("pkg:orphan", hits)


class Consumers(unittest.TestCase):
    def test_unittest_discovery_uses_matching_files(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write(root, "wen/bridge/test_alpha.py", "")
            write(root, "wen/bridge/helper_beta.py", "")
            write(root, "wen/tests/runner.mjs", 'run("x", "python3", ["-m", "unittest", "discover", "-s", wenRel("bridge"), "-p", "test_*.py"]);\n')
            arts = {a.id: a for a in ri.scan(ri.WorkTree(root))[0]}
            self.assertIn(("wen/tests/runner.mjs", "js"), arts["file:wen/bridge/test_alpha.py"].consumers)
            self.assertEqual(arts["file:wen/bridge/helper_beta.py"].consumers, {})

    def test_relative_url_and_python_import(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write(root, "wen/bridges/Common.lean", "")
            write(root, "wen/scripts/lexer_mod.py", "")
            write(root, "wen/web/copy.mjs", "new URL('../bridges/Common.lean', import.meta.url);\n")
            write(root, "wen/scripts/user.py", "from lexer_mod import x\n")
            arts = {a.id: a for a in ri.scan(ri.WorkTree(root))[0]}
            self.assertEqual(
                arts["dir:wen/bridges"].consumers,
                {("wen/web/copy.mjs", "web"): {"path"}},
            )
            self.assertEqual(
                arts["file:wen/scripts/lexer_mod.py"].consumers,
                {("wen/scripts/user.py", "python"): {"python-import"}},
            )

    def test_name_boundaries(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write(root, "wen/crates/daoli-x/Cargo.toml", '[package]\nname = "daoli-x"\n')
            write(root, "wen/crates/daoli-x-wasm/Cargo.toml", '[package]\nname = "daoli-x-wasm"\n')
            write(root, "docs/a.md", "only `daoli-x-wasm` here\n")
            arts = {a.id: a for a in ri.scan(ri.WorkTree(root))[0]}
            self.assertEqual(arts["pkg:daoli-x"].consumers, {})
            self.assertEqual(list(arts["pkg:daoli-x-wasm"].consumers), [("docs/a.md", "markdown")])


def scan_ids(root: Path) -> dict[str, ri.Artefact]:
    return {a.id: a for a in ri.scan(ri.WorkTree(root))[0]}


class GeneratedBundles(unittest.TestCase):
    """A clean checkout has no web/dist binaries (wen/.gitignore): the packager names them."""

    def test_bundle_absent_from_the_tree_is_inventoried_with_its_consumer(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write(
                root,
                "wen/web/copy_wasm.mjs",
                "const dist=new URL('./dist/',import.meta.url);\n"
                "async function copyWenKernel(){\n const filename='wen-kernel.wasm';\n"
                " await writeFile(new URL(filename,dist),bytes);\n}\n"
                "for(const name of ['daoli_core_wasm'])await copy(name,release,false);\n"
                "await copy('wen-stage2',phase4b,true);\n"
                "await copyJsonFirst([new URL('../spec/x.json',import.meta.url)],'hover_docs.json',false);\n"
                "await writeFile(new URL('manifest.json',dist),'{}');\n",
            )
            write(
                root,
                "wen/web/worker.mjs",
                "const resp = await fetch(new URL(`./dist/${distName}.wasm`, import.meta.url));\n"
                "async function getWenKernel() { return (wenKernel ??= await getModuleInvoker('wen-kernel')); }\n",
            )
            arts = scan_ids(root)
            art = arts["file:wen/web/dist/wen-kernel.wasm"]
            self.assertEqual(art.kind, "wasm-bundle")
            self.assertFalse(art.present)
            self.assertIn("wen/web/copy_wasm.mjs", art.producers)
            self.assertEqual(list(art.consumers), [("wen/web/worker.mjs", "web")])
            for name in ("daoli_core_wasm.wasm", "wen-stage2.wasm", "hover_docs.json", "manifest.json"):
                self.assertIn(f"file:wen/web/dist/{name}", arts)


class DynamicNames(unittest.TestCase):
    def test_split_stem_through_run_check(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            ri.build_fixture(root)
            loader = (root / "wen/web/loader.mjs").read_text(encoding="utf-8")
            self.assertIn("'glyph' + '_wasm'", loader)
            self.assertNotIn("'glyph_wasm'", loader)
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                self.assertEqual(ri.run_check(root), 0, out.getvalue())
            self.assertEqual(list(scan_ids(root)["pkg:glyph-wasm"].consumers), [("wen/web/loader.mjs", "web")])

    def test_without_literal_joining_the_fixture_fails(self) -> None:
        with mock.patch.object(ri, "join_literals", lambda text, suffix: text):
            errors = ri.fixture_errors()
        self.assertTrue(any("pkg:glyph-wasm" in e for e in errors), errors)

    def test_unresolved_dynamic_load_puts_unnamed_bundle_under_review(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write(root, "wen/web/dist/mystery.wasm", "")
            write(root, "wen/web/loader.mjs", "fetch(new URL(`./dist/${n}.wasm`, import.meta.url));\n")
            arts = scan_ids(root)
            art = arts["file:wen/web/dist/mystery.wasm"]
            self.assertEqual(art.consumers, {})
            self.assertEqual(art.review, ["wen/web/loader.mjs:1 ./dist/${n}.wasm"])
            b = ri.buckets(list(arts.values()))
            self.assertIn("file:wen/web/dist/mystery.wasm", b["review"])
            self.assertNotIn("file:wen/web/dist/mystery.wasm", b["unused"])

    def test_registry_stems_are_edges(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write(root, "wen/proofs/QuietProof.lean", "")
            write(root, ri.RUN_WEN4_ALL, "")
            write(
                root,
                ri.ORACLE_REGISTRY,
                json.dumps(
                    {
                        "oracles": [
                            {
                                "id": "o",
                                "command": "x",
                                "guards": "y",
                                "owner": "z",
                                "files_by_stem": {"dir": "wen/proofs", "suffix": ".lean", "stems": ["QuietProof"]},
                            }
                        ]
                    }
                ),
            )
            art = scan_ids(root)["file:wen/proofs/QuietProof.lean"]
            self.assertEqual(art.consumers, {(ri.ORACLE_REGISTRY, "oracle-registry"): {"registry:o"}})


class WorkspaceWideCargo(unittest.TestCase):
    def test_runner_without_package_flags_uses_every_member(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write(root, "wen/Cargo.toml", '[workspace]\nmembers = ["crates/alpha", "crates/quiet-member"]\n')
            write(root, "wen/crates/alpha/Cargo.toml", '[package]\nname = "alpha"\n')
            write(root, "wen/crates/quiet-member/Cargo.toml", '[package]\nname = "quiet-member"\n')
            write(
                root,
                "wen/tests/runner.mjs",
                'const pkgFlags = full ? [] : sel.flatMap((c) => ["-p", c]);\n'
                'run("1. Rust", "cargo", [\n  "test",\n  "--manifest-path",\n  wenRel("Cargo.toml"),\n'
                '  ...pkgFlags,\n  "--no-fail-fast",\n]);\n',
            )
            write(root, "wen/tests/narrow.mjs", 'run("n", "cargo", ["test", "--manifest-path", "wen/Cargo.toml", "-p", "alpha"]);\n')
            write(root, "wen/scripts/gate.py", 'run([cargo, "test", "--manifest-path", str(root / "wen" / "Cargo.toml")])\n')
            # Not the whole workspace: one member's manifest through path.join, and a -p on the
            # next line of an implicitly concatenated Python string.
            write(
                root,
                "wen/tests/one.mjs",
                'run("b", "cargo", ["build", "--manifest-path", path.join("wen", "crates", "alpha", "Cargo.toml")]);\n',
            )
            write(
                root,
                "wen/scripts/doc.py",
                'HOW = {"regenerate": "cargo test --manifest-path wen/Cargo.toml "\n    "-p alpha --test e2e"}\n',
            )
            arts = scan_ids(root)
            quiet = arts["pkg:quiet-member"]
            self.assertEqual(
                quiet.consumers,
                {
                    ("wen/tests/runner.mjs", "js"): {"cargo-workspace"},
                    ("wen/scripts/gate.py", "python"): {"cargo-workspace"},
                },
            )
            self.assertIn(("wen/tests/narrow.mjs", "js"), arts["pkg:alpha"].consumers)


class ArchivedExecutables(unittest.TestCase):
    def test_archived_script_run_by_an_active_gate_is_a_consumer(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write(
                root,
                "wen/scripts/gate.py",
                'run([sys.executable, str(root / "wen" / "history" / "old" / "verify_x.py")])\n',
            )
            write(root, "wen/history/old/verify_x.py", 'subprocess.run(["node", ROOT / "tests/test_live_thing.mjs"])\n')
            write(root, "wen/history/old/notes.md", "see wen/tests/test_prose_thing.mjs\n")
            write(root, "wen/history/stale/verify_y.py", 'subprocess.run(["node", "wen/tests/test_stale_thing.mjs"])\n')
            write(root, "wen/tests/test_live_thing.mjs", "")
            write(root, "wen/tests/test_prose_thing.mjs", "")
            write(root, "wen/tests/test_stale_thing.mjs", "")
            arts = scan_ids(root)
            self.assertEqual(
                arts["file:wen/tests/test_live_thing.mjs"].consumers,
                {("wen/history/old/verify_x.py", "archived-executable"): {"path", "name"}},
            )
            self.assertEqual(arts["file:wen/tests/test_prose_thing.mjs"].consumers, {})
            self.assertEqual(arts["file:wen/tests/test_stale_thing.mjs"].consumers, {})


class AuditReads(unittest.TestCase):
    def test_repository_wide_reader_is_an_audit_consumer_only(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write(
                root,
                "wen/scripts/audit.py",
                'cp = subprocess.run(["git", "-C", str(root), "ls-files", "-z"])\nraw = p.read_bytes()\n',
            )
            write(root, "wen/tests/test_lonely_thing.mjs", "")
            arts = scan_ids(root)
            art = arts["file:wen/tests/test_lonely_thing.mjs"]
            self.assertEqual(art.consumers, {("wen/scripts/audit.py", "audit-read"): {"repository-wide read"}})
            b = ri.buckets(list(arts.values()))
            self.assertIn(art.id, b["audit_only"])
            self.assertNotIn(art.id, b["unused"])


class OracleRegistry(unittest.TestCase):
    def test_repository_registry_holds(self) -> None:
        oracles, errors = ri.load_oracles(ri.WorkTree(ri.ROOT))
        self.assertEqual(errors, [])
        ids = {o["id"] for o in oracles}
        self.assertNotIn("daoli-wen-port-ledger", ids)
        self.assertIn("phase4b-proof-oracles", ids)

    def test_phase4b_lists_every_oracle_and_cert_source_it_opens(self) -> None:
        oracles, _ = ri.load_oracles(ri.WorkTree(ri.ROOT))
        listed = set(ri.oracle_files(next(o for o in oracles if o["id"] == "phase4b-proof-oracles")))
        for sub in ("wen/scripts/oracles", "wen/scripts/cert_sources"):
            for p in sorted((ri.ROOT / sub).glob("*.lean")):
                rel = p.relative_to(ri.ROOT).as_posix()
                if rel in ("wen/scripts/cert_sources/Finite.lean", "wen/scripts/cert_sources/FiniteRows.lean"):
                    continue  # not opened by the phase 4B command (see the registry entry)
                self.assertIn(rel, listed)
        self.assertIn("wen/tests/test_phase4b_proofs.mjs", listed)

    def test_check_names_a_deleted_export_oracle(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            ri.build_fixture(root)
            registry = (ri.ROOT / ri.ORACLE_REGISTRY).read_text(encoding="utf-8")
            write(root, ri.ORACLE_REGISTRY, registry)
            oracles, _ = ri.load_oracles(ri.WorkTree(ri.ROOT))
            gone = "wen/scripts/oracles/export_TriSurfaceRoundtrip.lean"
            for o in oracles:
                for f in ri.oracle_files(o):
                    if f != gone:
                        write(root, f, "")
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                rc = ri.run_check(root)
            self.assertEqual(rc, 1)
            self.assertIn(f"listed file no longer exists: {gone}", out.getvalue())

    def test_missing_file_gate_name_and_missing_field_fail(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write(root, ri.RUN_WEN4_ALL, 'const steps = [{ name: "named-gate" }];\n')
            write(
                root,
                ri.ORACLE_REGISTRY,
                json.dumps(
                    {
                        "oracles": [
                            {"id": "gone", "command": "x", "guards": "y", "owner": "z", "files": ["wen/nope.py"]},
                            {"id": "named-gate", "command": "x", "guards": "y", "owner": "z", "files": [ri.RUN_WEN4_ALL]},
                            {"id": "ownerless", "command": "x", "guards": "y", "files": [ri.RUN_WEN4_ALL]},
                            {
                                "id": "stems",
                                "command": "x",
                                "guards": "y",
                                "owner": "z",
                                "files_by_stem": {"dir": "wen/proofs", "suffix": ".lean", "stems": ["Gone"]},
                            },
                            {"id": "fileless", "command": "x", "guards": "y", "owner": "z"},
                        ]
                    }
                ),
            )
            _, errors = ri.load_oracles(ri.WorkTree(root))
            text = "\n".join(errors)
            self.assertIn("no longer exists: wen/nope.py", text)
            self.assertIn("'named-gate' is a named gate", text)
            self.assertIn("missing or empty 'owner'", text)
            self.assertIn("no longer exists: wen/proofs/Gone.lean", text)
            self.assertIn("oracles[4]: lists no file", text)


class Counts(unittest.TestCase):
    def test_enum_variants(self) -> None:
        src = """
        pub enum E {
            /// doc, with a comma
            A { x: Vec<(u32, u8)>, y: bool },
            #[allow(dead_code)]
            B(Term, Term),
            C, // trailing
        }
        """
        self.assertEqual(ri.enum_variants(src, "E"), ["A", "B", "C"])

    def test_counts_on_a_small_tree(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write(root, "wen/spec/native_port_ledger.json", json.dumps({"totals": {"admitted": {"items": 3, "laws": 1, "pure_laws": 1, "posits": 2}}}))
            write(root, ri.ENV_RS, "pub enum DeclKindV2 { Def { v: T }, Law }\npub enum DeclInputV2 { Def(T) }\n")
            write(root, "wen/crates/a/src/p.rs", "pub fn parse_module(s: &str) {}\nimpl X {\n    pub fn parse_module(&self) {}\n}\npub fn install_a_prelude_v2() {}\n")
            write(root, "wen/wen-native/x.wenz", "")
            write(root, "wen/spec/statement_fidelity_ledger.json", json.dumps({"files": {"f": {"theorems": {"t1": {"class": "typed"}, "t2": {"class": "skeleton"}}}}}))
            counts = {c["key"]: c for c in ri.compute_counts(ri.WorkTree(root))}
            self.assertEqual(counts["item_forms.native"]["members"], ["laws", "posits"])
            self.assertEqual(counts["item_forms.kernel_v2_kind"]["members"], ["Def", "Law"])
            self.assertEqual(counts["item_forms.kernel_v2_input"]["value"], 1)
            self.assertEqual(counts["readers"]["members"], ["wen/crates/a/src/p.rs::parse_module"])
            self.assertEqual(
                counts["library_representations"]["members"],
                ["wen/wen-native", "wen/crates/a/src/p.rs::install_a_prelude_v2"],
            )
            self.assertEqual(counts["fidelity_typed"]["value"], 1)
            self.assertEqual(counts["fidelity_typed"]["note"], "of 2 theorems in the ledger")

    def test_fidelity_count_agrees_with_the_ledger_totals(self) -> None:
        tree = ri.WorkTree(ri.ROOT)
        counts = {c["key"]: c for c in ri.compute_counts(tree)}
        ledger = json.loads(tree.read("wen/spec/statement_fidelity_ledger.json") or "{}")
        self.assertEqual(counts["fidelity_typed"]["value"], ledger["totals"]["overall"]["typed"])

    def test_linear_time_on_long_hex_and_dot_tokens(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            ri.build_fixture(root)
            write(root, "wen/spec/alpha.json", "{}")
            write(root, "wen/spec/beta.json", "{}")
            write(
                root,
                "docs/heavy.md",
                ("a" * 200_000)
                + "\n"
                + ".".join(["seg"] * 5000)
                + "\nwen/spec/alpha.json\nwen/spec/b*.json\n",
            )
            t0 = time.monotonic()
            arts, _ = ri.scan(ri.WorkTree(root))
            elapsed = time.monotonic() - t0
            self.assertLess(elapsed, 2.0)
            by_id = {a.id: a for a in arts}
            self.assertIn(("docs/heavy.md", "markdown"), by_id["file:wen/spec/alpha.json"].consumers)
            self.assertIn(("docs/heavy.md", "markdown"), by_id["file:wen/spec/beta.json"].consumers)


if __name__ == "__main__":
    unittest.main()
