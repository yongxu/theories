"""Offline checks of the v3 nanoda receipts. Runs no Lean."""

from __future__ import annotations

import contextlib
import copy
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

_PATH = REPO_ROOT / "empirical" / "mirror" / "nanoda-receipts-v3" / "generate_receipts.py"
_SPEC = importlib.util.spec_from_file_location("nanoda_receipts_v3", _PATH)
gen = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(gen)

TOOLS = {
    "nanoda_bin": "nanoda_bin test",
    "nanoda_bin_sha256": "0" * 64,
    "lean4export_sha256": "0" * 64,
    "lean_toolchain": gen._toolchain(REPO_ROOT),
}


def made_up_entries(tree: gen.Tree) -> dict[str, dict]:
    """Entries shaped like real ones and bound to the current tree. They never leave a temporary file."""
    entries = {}
    for module in gen.strict_modules(REPO_ROOT):
        entry = {"module": module, **tree.binding(module)}
        if gen.is_import_only(REPO_ROOT, module):
            entry["status"] = gen.IMPORT_ONLY
        else:
            entry.update(
                status=gen.VERIFIED, named_declarations=1, named_declarations_sha256="0" * 64,
                export_sha256="0" * 64, checked_declarations=2, axioms=[],
                checker_output="Checked 2 declarations with no errors",
            )
        entries[module] = entry
    return entries


class CommittedReceipts(unittest.TestCase):
    def test_nothing_speaks_against_the_receipts(self) -> None:
        self.assertEqual(gen.check_receipts(REPO_ROOT, gen.DEFAULT_OUTPUT)[0], [])

    def test_index_marks_changed_import_or_build_inputs_stale(self) -> None:
        from formal.scripts.sync_formal_docs import NANODA_RECEIPTS, _load_pin_tags

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            formal = root / "formal"
            core = formal / "Dao/Core"
            core.mkdir(parents=True)
            (formal / "lean-toolchain").write_text(TOOLS["lean_toolchain"])
            (formal / "lakefile.toml").write_text('name = "fixture"')
            (formal / "lake-manifest.json").write_text("{}")
            (formal / "layers.toml").write_text('[policy]\nzero_axiom_prefixes = ["Dao.Core"]')
            imported = core / "Imported.lean"
            imported.write_text("def a := 1\n")
            (core / "Leaf.lean").write_text("import Dao.Core.Imported\ndef b := a\n")
            name = "Dao.Core.Leaf"
            entry = dict(module=name, status=gen.VERIFIED, **gen.Tree(root).binding(name),
                         axioms=[], checked_declarations=2, named_declarations=1,
                         checker_output="Checked 2 declarations with no errors")
            bundle = gen.make_bundle(root, TOOLS, {name: entry})
            gen.write_bundle(root / NANODA_RECEIPTS["nanoda-v3"], bundle)

            def pins():
                return _load_pin_tags(root)[1]["formal/Dao/Core/Leaf.lean"]

            self.assertEqual(pins(), ["nanoda-v3"])
            for path in (imported, formal / "lakefile.toml", core / "Leaf.lean"):
                with self.subTest(path=path.name):
                    original = path.read_text()
                    path.write_text(original + "\n")
                    self.assertEqual(pins(), ["nanoda-v3-stale"])
                    path.write_text(original)
                    self.assertEqual(pins(), ["nanoda-v3"])


class FourthKernelReceipt(unittest.TestCase):
    def test_a_changed_source_is_no_longer_counted_as_the_checked_one(self) -> None:
        from formal.scripts.sync_formal_docs import FOURTH_RECEIPT_REL, _compute_fourth_receipt_stats

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.assertEqual(_compute_fourth_receipt_stats(root), {})
            results = []
            for name, checked in (("A.lean", 1200), ("B.lean", 34)):
                (root / name).write_text(name)
                digest = hashlib.sha256(name.encode()).hexdigest()
                results.append(dict(source_path=name, source_sha256=digest, checked_declarations_count=checked))
            receipt = root / FOURTH_RECEIPT_REL
            receipt.parent.mkdir(parents=True)
            receipt.write_text(json.dumps({"results": results}))

            def stats(current):
                return dict(fourth_receipt_decls="1,234", fourth_receipt_targets=2, fourth_receipt_current=current)

            self.assertEqual(_compute_fourth_receipt_stats(root), stats(2))
            (root / "A.lean").write_text("changed")
            self.assertEqual(_compute_fourth_receipt_stats(root), stats(1))
            (root / "B.lean").unlink()
            self.assertEqual(_compute_fourth_receipt_stats(root), stats(0))


class CheckItself(unittest.TestCase):
    """The offline check must notice each way a receipt can stop vouching for the tree."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.tree = gen.Tree(REPO_ROOT)
        cls.good = made_up_entries(cls.tree)
        shared = mock.patch.object(gen, "Tree", lambda root: cls.tree)  # read the sources once
        shared.start()
        cls.addClassCleanup(shared.stop)

    def problems(self, entries: dict[str, dict], tools: dict[str, str] = TOOLS, edit=None) -> tuple[list[str], list[str]]:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "receipts.json"
            gen.write_bundle(path, gen.make_bundle(REPO_ROOT, tools, entries))
            if edit:
                path.write_text(edit(path.read_text(encoding="utf-8")), encoding="utf-8")
            return gen.check_receipts(REPO_ROOT, path)

    def changed(self, name: str, **fields) -> tuple[list[str], list[str]]:
        entries = copy.deepcopy(self.good)
        entries.setdefault(name, {"module": name}).update(fields)
        return self.problems(entries)

    def test_strict_list_is_the_one_in_the_generated_index(self) -> None:
        index = (REPO_ROOT / "formal" / "INDEX.md").read_text(encoding="utf-8")
        rows = re.findall(r"^\| \[`(Dao[\w.]*)`\]\([^)]*\) \|.*\| 0-ax strict `#\[\]` \|", index, re.MULTILINE)
        self.assertEqual(gen.strict_modules(REPO_ROOT), sorted(rows))

    def test_closure_is_the_shared_one(self) -> None:
        from formal.scripts.lean_source import dao_closure

        for module in ("Dao.Core.Kernel.Unit", "Dao.Core.Kernel.Boundaries"):
            self.assertEqual(self.tree.closure(module), dao_closure(REPO_ROOT / "formal", [module]))

    def test_complete_current_receipts_pass(self) -> None:
        self.assertEqual(self.problems(self.good), ([], []))

    def test_missing_module_is_named(self) -> None:
        entries = {m: e for m, e in self.good.items() if m != "Dao.Core.Kernel.Unit"}
        self.assertEqual(
            self.problems(entries), ([], ["Dao.Core.Kernel.Unit: no receipt"])
        )

    def test_one_bad_entry_is_one_named_problem(self) -> None:
        unit = "Dao.Core.Kernel.Unit"
        cases = {
            "source": (False, {"source_sha256": "1" * 64}),
            "imports": (False, {"closure_sha256": "1" * 64}),
            "unexpected axioms": (True, {"axioms": ["propext"], "closure_sha256": "1" * 64}),
            "confirm": (True, {"checked_declarations": 3}),
            "TIMEOUT": (False, {"status": gen.TIMEOUT, "note": "nanoda_bin ran past 600 s"}),
            "FAILED": (True, {"status": gen.FAILED, "note": "rejected"}),
            "NOT_BUILT": (False, {"status": gen.NOT_BUILT, "note": "stale"}),
            "import-only": (False, {"status": gen.IMPORT_ONLY}),
        }
        for word, (is_wrong, fields) in cases.items():
            with self.subTest(word):
                wrong, open_ = self.changed(unit, **fields)
                self.assertEqual((len(wrong), len(open_)), (1, 0) if is_wrong else (0, 1), (wrong, open_))
                found = wrong or open_
                self.assertTrue(found[0].startswith(unit + ": ") and word in found[0], found)

    def test_optional_mathlib_module_may_use_only_the_standard_axioms(self) -> None:
        module = gen.OPTIONAL_MATHLIB_MODULES[0]
        base = {**self.good["Dao.Core.Kernel.Unit"], "module": module, **self.tree.binding(module)}
        self.assertEqual(self.changed(module, **{**base, "axioms": sorted(gen.STANDARD_LEAN_AXIOMS)}), ([], []))
        self.assertEqual(len(self.changed(module, **{**base, "axioms": ["sorryAx"]})[0]), 1)

    def test_hand_edit_and_other_toolchain_are_noticed(self) -> None:
        edited, _ = self.problems(self.good, edit=lambda text: text.replace("Checked 2 ", "Checked 9 ", 1))
        self.assertEqual(len(edited), 1)
        self.assertIn("digest_sha256", edited[0])
        moved = self.problems(self.good, tools={**TOOLS, "lean_toolchain": "leanprover/lean4:v0.0.0"})
        self.assertEqual(moved, ([], ["formal/lean-toolchain changed since the receipts were made"]))

    def test_summary_count_and_not_run_mismatches_are_rejected(self) -> None:
        unit = "Dao.Core.Kernel.Unit"
        missing_unit = {m: e for m, e in self.good.items() if m != unit}
        cases = [
            (
                "strict_modules mismatch",
                missing_unit,
                lambda s: s.__setitem__("strict_modules", s["strict_modules"] - 1),
                "summary does not match",
            ),
            (
                "not_run missing module",
                missing_unit,
                lambda s: s.__setitem__("not_run", []),
                "summary does not match",
            ),
            (
                "not_run extra module",
                self.good,
                lambda s: s.__setitem__("not_run", [unit]),
                "summary does not match",
            ),
            (
                "not_run duplicate module",
                missing_unit,
                lambda s: s.__setitem__("not_run", [unit, unit]),
                "summary does not match",
            ),
            (
                "not_run wrong type",
                self.good,
                lambda s: s.__setitem__("not_run", "not-a-list"),
                "summary does not match",
            ),
            (
                "spine_modules mismatch",
                self.good,
                lambda s: s.__setitem__("spine_modules", s["spine_modules"] - 1),
                "spine summary does not match",
            ),
            (
                "spine_not_run mismatch",
                self.good,
                lambda s: s.__setitem__("spine_not_run", [unit]),
                "spine summary does not match",
            ),
        ]
        for label, entries, mutate, expected in cases:
            with self.subTest(label), tempfile.TemporaryDirectory() as tmp:
                path = Path(tmp) / "receipts.json"
                bundle = gen.make_bundle(REPO_ROOT, TOOLS, entries)
                mutate(bundle["summary"])
                bundle.pop("digest_sha256", None)
                bundle["digest_sha256"] = gen._digest(bundle)
                gen.write_bundle(path, bundle)
                wrong, _ = gen.check_receipts(REPO_ROOT, path)
                self.assertTrue(any(expected in w for w in wrong), (label, wrong))

    def test_run_prunes_non_known_entries_even_when_nothing_todo(self) -> None:
        stale_mod = "Dao.Alignment.Quarantined.RemovedFromStrict"
        entries = copy.deepcopy(self.good)
        entries[stale_mod] = {
            "module": stale_mod,
            "source_sha256": "0" * 64,
            "closure_modules": 1,
            "closure_sha256": "0" * 64,
            "status": gen.VERIFIED,
            "named_declarations": 1,
            "named_declarations_sha256": "0" * 64,
            "export_sha256": "0" * 64,
            "checked_declarations": 2,
            "axioms": [],
            "checker_output": "Checked 2 declarations with no errors",
        }
        tools = mock.Mock(available=True)
        with tempfile.TemporaryDirectory() as tmp:
            output = Path(tmp) / "receipts.json"
            bundle = gen.make_bundle(REPO_ROOT, TOOLS, entries)
            # Simulate a pre-quarantine receipt file that still lists stale_mod.
            bundle["modules"].append(entries[stale_mod])
            bundle.pop("digest_sha256", None)
            bundle["digest_sha256"] = gen._digest(bundle)
            gen.write_bundle(output, bundle)
            args = mock.Mock(output=output, timeout_s=600, time_budget_s=0, num_threads=1)
            with (
                mock.patch.object(gen, "find_second_checker_tools", return_value=tools),
                mock.patch.object(gen, "tool_identity", return_value=TOOLS),
                mock.patch.object(gen, "list_declarations", return_value={}),
                contextlib.redirect_stdout(io.StringIO()),
            ):
                rc = gen.run(args, REPO_ROOT, sorted(self.good))
            self.assertEqual(rc, 0)
            saved = gen.load_bundle(output)
            self.assertNotIn(stale_mod, {e["module"] for e in saved["modules"]})
            self.assertEqual(gen.check_receipts(REPO_ROOT, output), ([], []))

    def test_a_step_timeout_is_recorded_but_the_end_of_the_budget_is_not(self) -> None:
        module = "Dao.Core.Kernel.Unit"
        tools = mock.Mock(available=True)
        for ran_for, budget, recorded in ((600, 0, [gen.TIMEOUT]), (7, 0, None), (600, 1, None)):
            with self.subTest(ran_for=ran_for, budget=budget), tempfile.TemporaryDirectory() as tmp:
                output = Path(tmp) / "receipts.json"
                args = mock.Mock(output=output, timeout_s=600, time_budget_s=budget, num_threads=1)

                def too_long(*_args) -> None:
                    if budget:
                        time.sleep(budget)
                    raise subprocess.TimeoutExpired(["nanoda_bin"], ran_for)

                with (
                    mock.patch.object(gen, "find_second_checker_tools", return_value=tools),
                    mock.patch.object(gen, "tool_identity", return_value=TOOLS),
                    mock.patch.object(gen, "list_declarations", return_value={}),
                    mock.patch.object(gen, "check_module", side_effect=too_long),
                    contextlib.redirect_stdout(io.StringIO()),
                ):
                    self.assertEqual(gen.run(args, REPO_ROOT, [module]), 1)
                found = [e["status"] for e in gen.load_bundle(output)["modules"]] if output.is_file() else None
                self.assertEqual(found, recorded)

    def test_merge_joins_shards_and_prefers_the_current_receipt(self) -> None:
        names = sorted(self.good)
        stale = {**self.good[names[0]], "closure_sha256": "1" * 64}
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            parts = [Path(tmp) / "a.json", Path(tmp) / "b.json"]
            gen.write_bundle(parts[0], gen.make_bundle(
                REPO_ROOT, TOOLS, {names[0]: stale, **{m: self.good[m] for m in names[1::2]}}))
            gen.write_bundle(parts[1], gen.make_bundle(REPO_ROOT, TOOLS, {m: self.good[m] for m in names[::2]}))
            joined = Path(tmp) / "all.json"
            self.assertEqual(gen.merge(REPO_ROOT, parts, joined), 0)
            self.assertEqual(gen.check_receipts(REPO_ROOT, joined), ([], []))
            self.assertEqual(gen.merge(REPO_ROOT, parts[:1], joined), 0)
            self.assertEqual(gen.check_receipts(REPO_ROOT, joined)[0], [])


if __name__ == "__main__":
    unittest.main()
