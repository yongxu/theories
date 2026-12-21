"""Replay a commitment, its information limits, and the actual receiver's program."""
from copy import deepcopy
from itertools import combinations
import os
from pathlib import Path
import subprocess
import unittest

if __package__:
    from . import handoff as h
    from . import handoff_native as w
else:
    import handoff as h
    import handoff_native as w


class Handoff(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not Path(w.WEN).is_file():
            raise RuntimeError("build the local wen_m0 before running the ticket checks")
        subprocess.run(["./lakew", "build", "Dao.Core.Kernel.ResponseDiagnosis"],
                       cwd=w.ROOT / "formal", check=True,
                       env={**os.environ, "LEAN_NUM_THREADS": "1"}, timeout=180)
        cls.cases = {
            "three": h.boards("XYZ"), "pair": h.boards("XY"), "lost": h.boards("XY", "A2"),
            "unknown": h.first(("AB", "AC")), "spare": h.first(("AB", "AC", "A")),
            "impossible": h.first(("AB", "A")),
        }
        cls.reports = h.solve(cls.cases, lean=True)

    def test_receiver_and_whole_obstruction(self):
        for key, report in self.reports.items():
            self.assertTrue(report["leanChecked"])
            self.assertEqual("policy" in report, key != "impossible")
        group = self.reports["three"]
        self.assertEqual(group["decision"]["conflicts"], [("X", "Y", "Z")])
        for a, b in combinations(group["rows"], 2):
            self.assertEqual(len(set(a["paths"]) & set(b["paths"])), 1)
        self.assertEqual(self.reports["pair"]["decision"], {"kind": "rule", "choices": ["213"]})
        lost = self.reports["lost"]
        self.assertEqual(lost["decision"]["conflicts"], [("X", "Y")])
        self.assertEqual(lost["decision"]["supplement"],
                         {"ask": ("A1",), "reply": {"是": "132", "否": "321"}})
        # The announcement itself excludes Z, where A2 never held.
        self.assertEqual(h.boards("XYZ", "A2"), self.cases["lost"])
        with self.assertRaises(ValueError):
            h.boards("Z", "A2")

    def test_timely_or_impossible(self):
        decisions = {k: report["decision"] for k, report in self.reports.items()}
        self.assertEqual(decisions["unknown"]["supplement"]["reply"], {"是": "2", "否": "1"})
        self.assertIn("原时序下甲先领票", w.policy_source(self.cases["unknown"], decisions["unknown"]))
        self.assertEqual(decisions["spare"], {"kind": "rule", "choices": ["3"]})
        self.assertEqual(decisions["impossible"], {"kind": "noAction", "rows": ["C"]})
        with self.assertRaises(ValueError):
            w.policy_source(self.cases["impossible"], decisions["impossible"])
        # A single dead end dominates a separate conflict in other rows.
        self.assertEqual(h.diagnose({"x": {"1"}, "y": {"2"}, "z": set()})["kind"], "noAction")

    def test_first_ticket_before_public_notice(self):
        rows = h.before_notice("X")
        report = h.solve({"X": rows}, lean=True, first_only=True)["X"]
        self.assertEqual({r["id"]: r["paths"] for r in report["rows"]},
                         {"B1": ["132"], "B3": ["213"], "C2": ["213"], "C3": ["132"]})
        self.assertIn(("B1", "B3"), report["decision"]["conflicts"])
        self.assertEqual(len(report["decision"]["conflicts"]), 4)
        fix = report["decision"]["supplement"]
        self.assertEqual(len(fix["ask"]), 2)
        self.assertIn("提前", fix["timing"])
        book = report["decision"]["advanceCode"]
        self.assertEqual(book["size"], 2)
        for group, action in zip(book["encode"], book["decode"]["提前得知"], strict=True):
            for row in report["rows"]:
                if row["id"] in group:
                    self.assertIn(action, row["choices"])

    def test_wrong_answer_or_wrong_wiring_cannot_pass(self):
        rows = self.cases["lost"]
        proposed = deepcopy(self.reports["lost"]["decision"])
        good = w.policy_source(rows, proposed)
        self.assertIn("接手律", good)
        self.assertIn("(资格0 w 数零)", good)
        proposed["supplement"]["reply"]["否"] = "132"
        for bad in [w.policy_source(rows, proposed), good.replace("(资格0 w 数零)", "(资格0 w (数继 数零))")]:
            self.assertNotEqual(bad, good)
            with self.assertRaisesRegex(RuntimeError, "接手律.*TypeMismatch"):
                w.native(bad, ["交后可行"])
        # The receiver's proposal cannot even see the world number.
        chosen = good.split("(子 TICKET-POLICY")[1].split("(出 用 透 交后可行")[0]
        self.assertNotIn("资格0", chosen)
        self.assertNotIn("[w :", chosen)
        self.assertIn("答0", chosen)

    def test_changing_consumption_changes_the_native_answer(self):
        rows = h.first(("AB", "AC"))
        source, names = w.questions(rows)
        self.assertNotIn("接手律", source)
        self.assertIn("境0路11", names)
        original = w.native(source, names)["values"]
        self.assertFalse(original["境0路11"])
        source = source.replace("(数钉票 (数继 (数继 数零)) (资格0 数零) 数零)",
                                "(数借 (数继 (数继 数零)) (函 ([x : 数]) "
                                "(然合 (资格0 数零 x) (数判同 x 数零))))")
        wrong = w.native(source, names)["values"]
        self.assertTrue(wrong["境0路11"])
        with self.assertRaisesRegex(ValueError, "路径"):
            w.routes(rows, wrong)
        original["可先决定"] = True
        with self.assertRaisesRegex(ValueError, "共同决定"):
            w.routes(rows, original)

    def test_minimal_codebooks_and_every_decoding(self):
        all_tables = h.atlas(lean=True)
        self.assertEqual([all_tables[k]["size"] for k in ("fixed", "before", "after")], [4, 6, 4])
        self.assertEqual(len(list(h.partitions(tuple(h.BOARDS)))), 203)
        tables = {}
        for event, report in all_tables["groups"].items():
            table = {r["id"]: set(r["paths"]) for r in report["rows"]}
            tables[event] = table
            self.assertEqual(len(table), 6 if event == "原" else 4)
            books = [all_tables["before"], all_tables["after"]["byEvent"][event]]
            if event == "原":
                books.append(all_tables["fixed"])
            else:
                # Four forced reports after one real cancellation give a lower bound.
                self.assertEqual(len(set.union(*table.values())), 4)
                self.assertTrue(all(len(choices) == 1 for choices in table.values()))
            for book in books:
                decoder = book["decode"][event]
                self.assertEqual(len(decoder), book["size"])
                for board, feasible in table.items():
                    signals = [i for i, block in enumerate(book["encode"]) if board in block]
                    self.assertEqual(len(signals), 1)
                    self.assertIn(decoder[signals[0]], feasible)
        # Check lower bounds independently of the partition search.
        report_menu = set.union(*tables["原"].values())
        for three in combinations(report_menu, 3):
            self.assertTrue(any(not opts.intersection(three) for opts in tables["原"].values()))
        for a, b in combinations(h.BOARDS, 2):
            self.assertTrue(any(a in t and b in t and not t[a] & t[b] for t in tables.values()))

    def test_lean_boundaries(self):
        _, log = w.lean_diagnoses([[[True]]])
        for theorem in ("timelyIff", "signalIff", "impossibleRow", "First.choiceIff",
                        "First.earlyVsLate", "First.noMessage", "Allocation.triple",
                        "Allocation.sixBoards", "Allocation.afterRevocation", "Allocation.commitX"):
            self.assertIn(f"'TicketHandoff.{theorem}' does not depend on any axioms", log)
        for reply in [{"kind": "rule", "action": 0}, {"kind": "needsSignal", "rows": [0]},
                      {"kind": "needsSignal", "rows": [-1, 0]}, {"kind": "needsSignal", "rows": [1, 0, 1]}]:
            with self.assertRaises(ValueError):
                h.check_lean({"X": {"1"}, "Y": {"2"}}, ["1", "2"], reply)


if __name__ == "__main__":
    unittest.main()
