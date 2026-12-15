"""Focused adversarial and cross-layer regression checks. Also run with -O."""

from copy import deepcopy
import json
import unittest

import cases
from decisions import audit, check_submission, minimal, result
import drift
import evidence
import extension
import frontier
import heir
import notice
import reader
import report
import retrospect
import veil


class Inquiry(unittest.TestCase):
    def test_reversed_conclusion(self):
        for case in [cases.visitor(3), notice.menu()[0]]:
            report = result(case)
            verdict = report["possible"]
            self.assertIs(check_submission(case, report)["possible"], verdict)
            self.assertEqual(
                check_submission(case, {"certificate": report["certificate"]}),
                {"possible": verdict},
            )
            for forgery in (not verdict, int(verdict)):
                with self.assertRaises(ValueError):
                    check_submission(case, dict(report, possible=forgery))

    def test_countercertificates(self):
        case = cases.visitor(3)
        self.assertEqual(minimal(case), [0, 1, 2])
        for j in case["start"]:
            self.assertTrue(result(dict(case, start=[i for i in range(3) if i != j]))["possible"])
        denial = result(case)["certificate"]
        denial["fails"].pop("1")
        with self.assertRaises(ValueError):
            audit(case, denial)
        with self.assertRaises(ValueError):
            result(dict(case, start=[]))

    def test_safe_and_unsafe(self):
        case = dict(
            probes=["look"],
            replies=["a", "b"],
            limit=1,
            start=[0],
            rows=[
                dict(step={"look": [[1, "left", True], [2, "right", True]]}, accept=[]),
                dict(step={}, accept=["a"]),
                dict(step={}, accept=["b"]),
            ],
        )
        good = result(case)
        self.assertTrue(good["possible"])
        tree = good["certificate"]
        short = deepcopy(tree)
        del short["then"]["right"]
        with self.assertRaises(ValueError):
            audit(case, short)
        case["rows"][0]["step"]["look"][0][-1] = False
        bad = result(case)
        self.assertFalse(bad["possible"])
        with self.assertRaises(ValueError):
            audit(case, tree)
        case["rows"][0]["step"]["look"][0][-1] = True
        with self.assertRaises(ValueError):
            audit(case, bad["certificate"])
        case["rows"][0]["step"]["look"][0][1] = "right"
        denied = result(case)["certificate"]
        denied["blocks"]["look"]["reading"] = "made up"
        with self.assertRaises(ValueError):
            audit(case, denied)

    def test_local(self):
        study = notice.run()
        self.assertEqual((len(study["known"]), len(study["stress"])), (2, 6))
        truth = {k for k, v in study["cases"].items() if v["possible"]}
        self.assertEqual(
            truth,
            {"known", "one", "duty", "joint", "otherConvention", "extra", "otherFailureExtra"},
        )
        self.assertEqual(study["replay"]["0"]["after"]["end"], 252)
        for raw in ("1", "blank"):
            self.assertIsNone(study["replay"][raw]["after"])
        self.assertTrue(all(r["length"] == 1 for r in study["direct"]))
        for code in ("0", "1"):
            c, worlds = notice.menu(memory=code)
            policy = result(c)["certificate"]
            for w in worlds:
                calls, answer = notice.follow(
                    policy, lambda: w["posted"], lambda: "came" if w["plan"][0] == 3 else "absent"
                )
                self.assertEqual(answer.startswith("opened"), w["role"])
                self.assertEqual(answer.endswith("/move"), w["role"] and w["invited"])
                self.assertLessEqual(len(calls) + int(answer.endswith("/move")), 2)

    def test_repeated_readings(self):
        for n in range(4):
            self.assertFalse(result(notice.menu(changed=True, budget=n)[0])["possible"])
        c = drift.ambiguity()["counts"]
        self.assertEqual((c["paired"], c["formerlyServed"]), (296, 134))
        self.assertEqual(drift.gate_at_source()["authorizedMoves"], 148)

    def test_two_question_prices(self):
        x = frontier.run()["score"]
        self.assertEqual(x["adaptive"]["either"], [None, 12, 3, 2, 1])
        self.assertEqual(x["fixed"]["either"], [None, 12, 4, 2, 1])
        self.assertEqual(x["adaptive"]["joint"], [None, None, 6, 2, 1])
        self.assertEqual(x["fixed"]["joint"], [None, None, 6, 3, 1])
        for v in veil.run().values():
            self.assertEqual((v["either"], v["joint"]), (3, 2))
        for raw in extension.FILES:
            w = extension.edge(raw)
            self.assertEqual(extension.recover(w, raw.__getitem__), raw)
            for goal in ("A", "B"):
                self.assertEqual(
                    extension.query(w, goal, lambda i: extension.visible(raw[i])), raw.index(goal)
                )

    def test_automatic_retraction(self):
        z = extension.extra_question()
        self.assertEqual(z["old"]["collisions"], [])
        self.assertEqual((z["novel"]["old"], z["novel"]["needed"]), (24, 48))
        self.assertEqual(z["unconstrained"], dict(old=72, needed=288))
        a, b = z["witness"]
        self.assertEqual(a[1], b[1])
        self.assertEqual(extension.edge(a[0]), extension.edge(b[0]))
        self.assertNotEqual(a[0], b[0])


class Records(unittest.TestCase):
    def test_reject_draft_scores(self):
        text = (report.HERE / "REVIEW.zh.md").read_text()
        # Retain the two transcription errors from the first draft as adversaries.
        rows = list(report.score_rows(report.records("readback")["trials"]))
        for correct, wrong in [
            ("LBB | 224,423", "LBB | 228,652"),
            ("LBL | 228,652", "LBL | 230,171"),
        ]:
            with self.assertRaisesRegex(ValueError, "reported row differs"):
                report.rows_match(text.replace(correct, wrong), report.SCORE_HEADER, rows)

    def test_report_is_a_message(self):
        text = (report.HERE / "PAYMENT.zh.md").read_text()
        # Without support the reader can make a guess, never restore evidence
        # from a packet written afterwards. The latter would beg the question.
        seen = []

        def sealed(key):
            seen.append(key)
            return None

        self.assertEqual(
            report.handover(text, sealed), dict(asPrinted="BL", supported=None, linked=None)
        )
        self.assertEqual(seen, ["challenge"])
        data = report.records("challenge")

        def old(key):
            return data if key == "challenge" else None

        self.assertEqual(
            report.handover(text, old), dict(asPrinted="BL", supported=True, linked=None)
        )
        self.assertEqual(
            report.handover(report.exchange(text), old),
            dict(asPrinted="LB", supported=False, linked=None),
        )
        with self.assertRaisesRegex(ValueError, "bad difference"):
            report.handover(text.replace("30,069", "20,069"), old)

    def test_known_history(self):
        x = retrospect.forty_eight()
        for order in ("forward", "reverse"):
            for fee in (0, 1):
                row = x[f"batch.{order}.{fee}"]
                self.assertTrue(all(o["passed"] for o in row))
                self.assertEqual(row[1]["end"], 256 - 4 * fee)
                self.assertEqual(
                    x[f"full.{order}.{fee}"][1]["passed"], order == "forward" and fee == 0
                )

    def test_tampering(self):
        old = json.loads(evidence.checked("price"))
        evidence.price_checks(old)
        first = next(r for r in old["trials"][0]["records"] if r.get("paid"))
        first["paid"] -= 1
        with self.assertRaises(ValueError):
            evidence.audit_rows(old["trials"][0])
        with self.assertRaises(ValueError):
            evidence.checked("price", b'{"realized":true}')
        note = dict(high=dict(B=3, L=1), low=dict(B=1, L=2))
        self.assertEqual(reader.authorize(note, dict(realized=True)), "test")
        self.assertEqual(reader.authorize(note, dict(realized=False, net=dict(BL=999))), "test")
        self.assertEqual(reader.authorize({}, {}), "no proposal")
        self.assertIsNone(reader.propose(dict(low=dict(B=False, L=1))))

    def test_gate(self):
        r = retrospect.run()
        g = r["gate"]
        self.assertEqual(
            (g["patterns"], g["distinct"], g["previous"], g["overall"]), (15, 15, "BLL", "BLL")
        )
        self.assertEqual(g["opponents"]["BBB"]["win"], 27)
        self.assertEqual(r["split"]["at352"]["net"]["sameCash.sameLetter"], -992)
        self.assertNotIn("differentWindow", r["split"]["at352"]["counts"])
        self.assertEqual(sum(row["delta"] > 0 for row in g["bySeed"].values()), 2)

    def test_delegated_credit(self):
        result = heir.run()
        need = result["threshold"]
        self.assertEqual((need["receipts"], need["conclusion"], need["naive"]), (20, 36, 60))
        self.assertEqual(len(result["outside"]["explicit"]), 2)
        self.assertEqual(len(result["outside"]["retained"]), 8)
        for n in range(257):
            for mode in heir.MODES:
                r = result["sweep"][mode][n]
                self.assertEqual(
                    r["firstPaid"] + r["recheck"] + len(r["trial"]["findings"]) + r["balance"], n
                )
                self.assertEqual(
                    n >= (need[mode] or 300),
                    r["decision"] == "reopen comparison" and len(r["trial"]["findings"]) == 4,
                )

    def test_onward(self):
        z = retrospect.load("after")
        self.assertEqual(len(z["summary"]["splits"]), 14)
        self.assertEqual(z["summary"]["outcomes"]["A.unresolved"]["direct"]["harm"], 28)
        old = retrospect.load("arrival")
        rows = [s for t in old["trials"] for s in t["scenes"]]
        self.assertEqual(len(rows), 105)
        for s in rows:
            for z in s["signals"]:
                a = z["actions"]
                self.assertEqual(a["invite"]["move"], a["joint"]["move"])
                self.assertEqual(a["joint"]["cause"], s["role"])
                self.assertLessEqual(max(len(x["trace"]) for x in a.values()), 2)


if __name__ == "__main__":
    unittest.main()
