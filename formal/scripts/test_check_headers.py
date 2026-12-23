#!/usr/bin/env python3
"""Tests for `check_headers.py` (stdlib `unittest`, safe under `python3 -B -O`)."""
from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import check_headers as ch  # noqa: E402

GOOD = """\
import Dao.Core.Kernel.Base

/-!
# When does a guard last?

**Main theorem.** `lasts`: it lasts when every step keeps it. See `Base.Step`.
-/

namespace Dao.Core.Kernel.Lasting

theorem lasts : True := trivial

end Dao.Core.Kernel.Lasting
"""
BASE = """\
/-!
# What is a step?

**Main definition.** `Step`: one change.
-/

namespace Dao.Core.Kernel.Base

structure Step where
  now : Nat

end Dao.Core.Kernel.Base
"""


class Headers(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.write("Dao/Core/Kernel/Base.lean", BASE)
        self.write("Dao/Core/Kernel/Lasting.lean", GOOD)
        self.baseline({}, [])

    def write(self, rel: str, text: str) -> None:
        path = self.root / "formal" / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def baseline(self, modules: dict, cycles: list) -> None:
        path = self.root / ch.BASELINE_REL
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps({"modules": modules, "folder_cycles": cycles}), encoding="utf-8")

    def faults(self, old: str, new: str) -> list[str]:
        """The faults of the good file after one replacement."""
        self.assertEqual(GOOD.count(old), 1, old)
        self.write("Dao/Core/Kernel/Lasting.lean", GOOD.replace(old, new))
        return sorted(ch.survey(self.root)[0].get("Dao.Core.Kernel.Lasting", {}))

    def test_good_files_pass(self) -> None:
        self.assertEqual(ch.check(self.root), [])

    def test_each_fault_is_seen(self) -> None:
        see = "See `Base.Step`."
        cases = [
            ("# When does a guard last?", "When does a guard last?", ["title"]),
            ("# When does a guard last?", "# Lasting (`Dao.Core.Kernel.Lasting`)", ["title"]),
            ("# When does a guard last?", "# Lasting", ["title"]),
            (see, "/- aside -/ A Tier 1 module.", ["tier"]),
            (see, "本文件零公理。", ["axioms"]),
            ("**Main theorem.** `lasts`", "Here `lasts`", ["main"]),
            (": it lasts when every step keeps it.", ":\n\nSee below.", ["main"]),
            (": it lasts when every step keeps it.", ":\n**Assumes.** Nothing.", ["main"]),
            ("**Main theorem.** `lasts`", "**Main definition.** `lasts`", ["main-unknown"]),
            ("**Main theorem.** `lasts`", "**Main theorem.** `endures`", ["main-unknown"]),
            (see, "A Tier 1 module.", ["tier"]),
            (see, "This avoids DE-30.", ["ticket"]),
            (see, "From `54f50c0549`.", ["commit"]),
            (see, "All `#[]`.", ["axioms"]),
            (see, "Zero axioms, zero `sorry`.", ["axioms"]),
            (see, "See `Base.Stride`.", ["dead-name"]),
            (see, "See `Persistence.Step`.", ["dead-name"]),
            ("`lasts`: it lasts when every step keeps it.", "`lasts`", ["main"]),
            ("**Main theorem.** `lasts`", "**Main theorem.** `lasts`, `one`, and `endures`", ["main-unknown"]),
            ("theorem lasts : True := trivial", "def lasts : Nat := 0", ["main-unknown"]),
            ("theorem lasts", "/-! ## Tier 1 facts -/\n\ntheorem lasts", ["tier"]),
            ("namespace Dao.Core.Kernel.Lasting", "", ["namespace"]),
            (see, "See `Dao.Core.Kernel.Gone.thing`.", ["dead-name"]),
            ("namespace Dao.Core.Kernel.Lasting", "namespace Dao.Core.Kernel.Enduring", ["namespace"]),
        ]
        for old, new, want in cases:
            with self.subTest(new=new):
                self.assertEqual(self.faults(old, new), want)

    def test_plain_words_are_not_faults(self) -> None:
        see = "See `Base.Step`."
        for words in (
            "Two tiers of seats.",
            "No premise on `P.step`, `Nat.le_refl` or `s.now`.",
            "The word defaced, and the number 20261216.",
            "See `Base.Step.now` and `docs/KERNEL.md`.",
            "See `Step.casesOn`, `Step.inheritedField` and `Nonempty.intro`.",
            "See `Dao.Core.Kernel.Base` and `Ordering.lt`.",
            "Here `P₁.step` and `P'.step` are variables.",
            "A checker with no axioms proves little, and so does one without axiom K.",
        ):
            with self.subTest(words=words):
                self.assertEqual(self.faults(see, words), [])

    def test_a_wrapped_or_non_ascii_name_is_read(self) -> None:
        raw = GOOD.replace("**Main theorem.** `lasts`", "**Main theorem.**\n`lasts₁`").replace("theorem lasts", "theorem lasts₁")
        self.assertEqual(ch.main_names(raw), ["lasts₁"])
        self.write("Dao/Core/Kernel/Lasting.lean", raw)
        self.assertEqual(ch.check(self.root), [])

    def test_what_a_main_line_may_say(self) -> None:
        for words in (": `Step` is kept.", ": *every* step keeps it.", ": **no** step breaks it.", ":\nit is kept.", ": ∀ s, it is kept.", ": (for finite logs) kept.", "：每一步都守住。"):
            with self.subTest(words=words):
                self.assertEqual(self.faults(": it lasts when every step keeps it.", words), [])

    def test_the_header_comes_before_the_namespace(self) -> None:
        head = GOOD[GOOD.index("/-!"): GOOD.index("-/") + 2]
        self.write("Dao/Core/Kernel/Lasting.lean", GOOD.replace(head, "") + head + "\n")
        self.assertEqual(sorted(ch.survey(self.root)[0]["Dao.Core.Kernel.Lasting"]), ["main", "title"])

    def test_a_namespace_in_a_comment_does_not_count(self) -> None:
        self.assertEqual(self.faults("See `Base.Step`.", "It is a\nnamespace of names."), [])

    def test_the_message_quotes_the_fault(self) -> None:
        self.faults("See `Base.Step`.", "See `Base.Stride`.")
        self.assertIn("Base.Stride", ch.check(self.root)[0])

    def test_a_module_that_is_gone_is_said_to_be_gone(self) -> None:
        self.baseline({"Dao.Core.Kernel.Old": ["main"]}, [])
        self.assertIn("has no file", ch.check(self.root)[0])

    def test_the_list_is_compared_with_where_the_branch_left_main(self) -> None:
        def git(*args: str) -> None:
            subprocess.run(
                ["git", "-C", str(self.root), "-c", "user.name=t", "-c", "user.email=t@example.invalid",
                 "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null", *args],
                check=True, capture_output=True,
            )

        def commit() -> None:
            git("add", "-A")
            git("commit", "-q", "-m", "x")

        self.faults("See `Base.Step`.", "A Tier 1 module.")
        self.baseline({"Dao.Core.Kernel.Lasting": ["tier"]}, [])
        git("init", "-q", "-b", "main")
        commit()
        git("branch", "old")
        # main repairs the header; a branch that left before that is not to blame
        self.write("Dao/Core/Kernel/Lasting.lean", GOOD)
        self.baseline({}, [])
        commit()
        self.assertEqual(ch.check(self.root), [])
        git("checkout", "-q", "old")
        self.write("Dao/Core/Kernel/Other.lean", BASE.replace("Kernel.Base", "Kernel.Other"))
        commit()
        self.assertEqual(ch.check(self.root), [])
        # a new entry fails on the branch, once committed on main, and where there is no main
        self.write("Dao/Core/Kernel/Other.lean", BASE.replace("Kernel.Base", "Kernel.Other").replace("What", "Tier 1: what"))
        self.baseline({"Dao.Core.Kernel.Lasting": ["tier"], "Dao.Core.Kernel.Other": ["tier"]}, [])
        self.assertIn("may only shrink", " ".join(ch.check(self.root)))
        commit()
        git("branch", "-f", "main")
        self.assertIn("may only shrink", " ".join(ch.check(self.root)))
        git("checkout", "-q", "--detach")
        git("branch", "-D", "main", "old")
        self.assertIn("may only shrink", " ".join(ch.check(self.root)))

    def test_a_branch_may_not_add_to_the_list(self) -> None:
        old = {"modules": {"A": ["main"]}, "folder_cycles": ["x -> y"]}
        self.assertEqual(ch.additions(old, {"modules": {}, "folder_cycles": []}), [])
        self.assertEqual(ch.additions(old, old), [])
        grown = {"modules": {"A": ["main", "tier"], "B": ["main"]}, "folder_cycles": ["x -> y", "y -> z"]}
        self.assertEqual(len(ch.additions(old, grown)), 3)

    def test_main_theorem_must_live_in_the_file(self) -> None:
        self.assertEqual(self.faults("**Main theorem.** `lasts`", "**Main theorem.** `Step`"), ["main-unknown"])

    def test_namespace_may_leave_out_a_topic_folder(self) -> None:
        self.assertTrue(ch.namespace_fits("Dao.Alignment.Theory.Lineage", "Dao.Alignment.Lineage"))
        self.assertTrue(ch.namespace_fits("Dao.Core.Kernel.Unit", "Dao.Core.Kernel.Unit"))
        for other in ("Dao.Alignment.Theory", "Dao.Alignment.Lineage.More", "Dao.Lineage", "Lineage"):
            self.assertFalse(ch.namespace_fits("Dao.Alignment.Theory.Lineage", other), other)

    def test_the_list_excuses_only_what_it_names(self) -> None:
        self.faults("See `Base.Step`.", "A Tier 1 module, see DE-30.")
        self.baseline({"Dao.Core.Kernel.Lasting": ["tier"]}, [])
        errors = ch.check(self.root)
        self.assertEqual(len(errors), 1, errors)
        self.assertIn(ch.FAULTS["ticket"], errors[0])

    def test_a_repaired_fault_must_leave_the_list(self) -> None:
        self.baseline({"Dao.Core.Kernel.Lasting": ["tier"]}, [])
        self.assertIn("--shrink", " ".join(ch.check(self.root)))
        self.assertEqual(ch.main(["--root", str(self.root), "--shrink"]), 0)
        self.assertEqual(ch.load_baseline(self.root), {"modules": {}, "folder_cycles": []})

    def test_shrinking_never_adds(self) -> None:
        found = {"A": {"main": "", "tier": "Tier 1"}, "B": {"main": ""}}
        small = ch.shrunk(found, {"x -> y": "", "y -> x": ""}, {"modules": {"A": ["tier", "title"]}, "folder_cycles": ["x -> y"]})
        self.assertEqual(small, {"modules": {"A": ["tier"]}, "folder_cycles": ["x -> y"]})

    def test_folders_may_not_import_in_a_circle(self) -> None:
        def module(name: str, target: str) -> str:
            return (
                f"import {target}\n\n/-!\n# A question\n\n**Main theorem.** `fact`: a fact.\n-/\n\n"
                f"namespace {name}\n\ntheorem fact : True := trivial\n\nend {name}\n"
            )

        self.write("Dao/Core/Structure/Up.lean", module("Dao.Core.Structure.Up", "Dao.Core.Kernel.Base"))
        self.assertEqual(ch.check(self.root), [])
        self.write("Dao/Core/Kernel/Down.lean", module("Dao.Core.Kernel.Down", "Dao.Core.Structure.Up"))
        errors = ch.check(self.root)
        self.assertEqual(len(errors), 2, errors)
        self.assertIn("Dao.Core.Kernel.Down imports Dao.Core.Structure.Up", " ".join(errors))

    def test_a_missing_list_is_an_error(self) -> None:
        (self.root / ch.BASELINE_REL).unlink()
        self.assertEqual(len(ch.check(self.root)), 1)


if __name__ == "__main__":
    unittest.main()
