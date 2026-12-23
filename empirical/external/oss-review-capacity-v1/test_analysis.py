"""Tests on invented data only. Run from this folder: python3 -B -m unittest test_analysis"""
from contextlib import redirect_stderr, redirect_stdout
from datetime import datetime, timezone
from fractions import Fraction as F
import io
import json
import math
from pathlib import Path
import random
import tempfile
import unittest
from unittest import mock

import power
import run_analysis as ra
from run_analysis import DAY, Item

PLAN = " ".join((ra.HERE / "PROTOCOL.md").read_text(encoding="utf-8").split())
RUNS = 200


def at(text):
    return int(datetime.strptime(text, "%Y-%m-%d %H:%M").replace(tzinfo=timezone.utc).timestamp())


def spread_over(n, value):
    return {f"p{k}": value for k in range(n)}


# -------------------------------------------------------------- invented worlds
# Each project-year holds 40 items opened from Tuesday 1 June, Wednesday 1 June or Monday
# 1 June on. Ordinary items: 60% accepted, 20% refused, 20% never decided. Waits have median
# 3 days and spread 2 on the log scale; project-years shift by 0.3 and projects by 0.3 in 2026.

def days(rng, median, spread):
    return max(1, round(DAY * median * math.exp(rng.gauss(0, spread))))


def ordinary(rng, start, shift, open_share, accept_share, factor=1.0, hang_above=None, rounds=None, review=1.0,
             late_share=0.0):
    u = rng.random()
    if u < open_share:
        return Item(start, None, None, False, "User")
    if u < open_share + accept_share:
        if rounds:  # each round: the reviewer's delay, then the author's
            low, high = rounds
            wait = sum(review * days(rng, math.exp(shift), 1.5) + days(rng, 0.1, 1.5)
                       for _ in range(rng.randint(low, high)))
        else:
            z = rng.gauss(0, 2)
            if hang_above is not None and z > hang_above:
                return Item(start, None, None, False, "User")
            wait = max(1, round(DAY * 3 * factor * math.exp(shift + z)))
        return Item(start, start + wait, start + wait, False, "User")
    if u < open_share + accept_share + late_share:
        return Item(start, start + round(rng.uniform(31, 89) * DAY), None, False, "User")
    return Item(start, start + days(rng, 5, 1), None, False, "User")


def world(rng, kind, noise=0.3, factor=1.0):
    projects = []
    for k in range(13):
        items = {}
        for year in ra.YEARS:
            now = year == 2026
            shift = rng.gauss(0, noise) + (rng.gauss(0, 0.3) if now else 0)
            open_share = min(0.6, max(0.02, 0.2 + rng.gauss(0, 0.03)))
            options = {"factor": factor} if now else {}
            weak = 20 if now and kind in "CHI" else 0
            if kind == "B" and now:
                options = {"factor": 3}
            if kind == "D" and now:
                options = {"hang_above": 2 * 0.5244}  # the slowest 30% are left hanging
            if kind == "G1":
                options = {"rounds": (1, 3), "review": 4 if now else 1}
            if kind == "G2":
                options = {"rounds": (5, 9) if now else (1, 3)}
            accept = 0.6
            if kind == "H" and now:
                open_share, accept = open_share + 0.15, 0.45
            if kind == "I":
                open_share, accept = open_share - 0.1, 0.5 if now else 0.6
                options["late_share"] = 0.2 if now else 0.1
            batch = []
            for n in range(40):
                start = at(f"{year}-06-01 00:00") + n * 7200
                if n % 2 == 0 and n // 2 < weak:
                    batch.append(Item(start, start + round(rng.uniform(0.05, 3) * DAY), None, False, "User"))
                else:
                    batch.append(ordinary(rng, start, shift, open_share, accept, **options))
            items[year] = batch
        count = {y: 1000 for y in ra.YEARS}
        projects.append({"name": f"invented/{k}", "items": items, "created": count, "merged": count,
                         "unmerged_closed": count, "june": {y: 100 + k * (y - 2020) for y in ra.YEARS}})
    return projects


def by_hand(n, before, now, name=None):
    """n equal projects, all items opened on a Monday to Wednesday. Each year is given as (merged, refused after
    a day, undecided, closed on day 20). Merging took 1 day in 2021, 2022 and 2024 and 2 days in 2025 and 2026."""
    def year(y, merged, refused, undecided, late=0):
        t = at(f"{y}-06-0{ {2024: 3, 2025: 2}.get(y, 1) } 00:00")
        w = DAY * (2 if y >= 2025 else 1)
        return ([Item(t, t + w, t + w, False, "User")] * merged + [Item(t, t + DAY, None, False, "User")] * refused
                + [Item(t, t + 20 * DAY, None, False, "User")] * late + [Item(t, None, None, False, "User")] * undecided)
    count = {y: 1000 for y in ra.YEARS}
    return [{"name": name or f"p{k}", "items": {y: year(y, *(now if y >= 2025 else before)) for y in ra.YEARS},
             "created": count, "merged": count, "unmerged_closed": count, "june": count} for k in range(n)]


def as_file(project):
    """The same layout as the saved GitHub files."""
    show = lambda t: None if t is None else datetime.fromtimestamp(t, timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    data = {"repo": {"nameWithOwner": project["name"]}}
    for y in ra.YEARS:
        for kind in ("created", "merged", "unmerged_closed"):
            data[f"{kind}_{y}"] = {"issueCount": project[kind][y]}
        data[f"june_{y}"] = {"issueCount": project["june"][y], "nodes": [
            {"number": n, "createdAt": show(i.created), "closedAt": show(i.closed), "mergedAt": show(i.merged),
             "state": "MERGED" if i.merged else "CLOSED" if i.closed else "OPEN", "isDraft": i.draft,
             "author": {"__typename": i.author} if i.author else None}
            for n, i in enumerate(project["items"][y])]}
    return {"data": data}


def first_reading(projects):
    """Labels before the checks of section 6, and the row they lead to."""
    values, ratios, thin = ra.m1(projects)
    label = ra.label_m1(values, ratios, any(c[2026] < ra.MIN_MERGED for c in thin.values()))
    shares = ra.share_measures(projects)
    s = {k: v["label"] for k, v in shares.items()}
    alone = {k: v["label_alone"] for k, v in shares.items()}
    row = ra.read_row(label, s["M2"], s["M2b"], s["M3"])
    # the row if accepted work is simply taken as not much slower: tests M2, M2b and M3 alone
    forced = ra.read_row(ra.NOT_MUCH_SLOWER, s["M2"], s["M2b"], s["M3"])
    return {"label": label, "row": row, "forced": forced, **s,
            "fits without M4b": all(alone[k] == ra.NOT_UP for k in ("M2", "M2b", "M4")) and alone["M3"] == ra.UP}


class Worlds(unittest.TestCase):
    def rate(self, kind, *questions):
        rng = random.Random(f"20261223/{kind}")
        seen = [first_reading(world(rng, kind)) for _ in range(RUNS)]
        rates = [sum(map(q, seen)) / RUNS for q in questions]
        print(f"world {kind}:", rates)
        return rates

    def test_A_nothing_changes(self):
        slower, = self.rate("A", lambda r: r["label"] == ra.SLOWER)
        self.assertLessEqual(slower, 0.08)

    def test_B_every_wait_three_times_longer(self):
        slower, = self.rate("B", lambda r: r["label"] == ra.SLOWER)
        self.assertGreaterEqual(slower, 0.85)

    def test_C_half_the_items_weak_and_refused_good_work_unchanged(self):
        slower, quick, fits, _ = self.rate("C", lambda r: r["label"] == ra.SLOWER, lambda r: r["M3"] == ra.UP,
                                        lambda r: r["forced"] == "changed_mix",
                                        lambda r: r["row"] == "changed_mix")
        self.assertLessEqual(slower, 0.08)
        self.assertGreaterEqual(quick, 0.85)
        self.assertGreaterEqual(fits, 0.60)

    def test_D_easy_work_merged_hard_work_left(self):
        undecided, fits = self.rate("D", lambda r: ra.ROWS[r["row"]].startswith("Undecided"),
                                    lambda r: "changed_mix" in (r["row"], r["forced"]))
        self.assertGreaterEqual(undecided, 0.75)
        self.assertLessEqual(fits, 0.05)

    def test_H_abandoned_work_hidden_by_quick_refusals(self):
        fits, without_m2b = self.rate("H", lambda r: "changed_mix" in (r["row"], r["forced"]),
                                      lambda r: r["M2"] == ra.NOT_UP and r["M3"] == ra.UP)
        self.assertLessEqual(fits, 0.10)
        self.assertGreaterEqual(without_m2b, 0.30)  # the fault M2b is there to repair

    def test_I_abandoned_work_closed_late_and_hidden_by_quick_refusals(self):
        fits, without_m4b = self.rate("I", lambda r: "changed_mix" in (r["row"], r["forced"]),
                                      lambda r: r["fits without M4b"])
        self.assertLessEqual(fits, 0.05)
        self.assertGreaterEqual(without_m4b, 0.30)  # the fault M4b is there to repair

    def test_G_the_measure_cannot_tell_slow_reviewers_from_harder_work(self):
        said = {}
        for kind in ("G1", "G2"):
            slower, = self.rate(kind, lambda r: r["label"] == ra.SLOWER)
            self.assertGreaterEqual(slower, 0.85)
            rng = random.Random(f"20261223/full/{kind}")
            for _ in range(20):  # the first full run that ends as SLOWER
                result = ra.analyse(world(rng, kind))
                if result["label"] == ra.SLOWER:
                    said[kind] = result["what_we_say"]
                    break
        for sentences in said.values():
            self.assertIn(ra.MEASURED, sentences)
            self.assertIn(ra.NARROW, sentences)
        self.assertEqual(len(said), 2)


class SmallCases(unittest.TestCase):
    def test_chance_longer(self):
        self.assertEqual(ra.chance_longer([1, 3], [2, 2]), F(1, 2))
        self.assertEqual(ra.chance_longer([5], [1, 5]), F(3, 4))
        self.assertEqual(ra.chance_longer([1, 5], [5]), F(1, 4))

    def test_typical_ratio(self):
        self.assertAlmostEqual(math.exp(ra.median_log_ratio([2, 8], [1, 1])), 4)
        self.assertEqual(ra.median_log_ratio([0], [1]), 0)

    def test_sign_flip(self):
        self.assertEqual(ra.sign_flip_p([F(1, 3)] * 13), F(2, 8192))
        self.assertEqual(ra.sign_flip_p([F(1), F(-1)]), 1)
        # sums of 3, 1, -1 with free signs: |sum| >= 3 for 5, 3, 3 and their mirrors
        self.assertEqual(ra.sign_flip_p([3, 1, -1]), F(6, 8))
        rng = random.Random(1)
        for _ in range(20):
            v = [F(rng.randint(-9, 9), rng.randint(1, 7)) for _ in range(8)]
            sums = [F(0)]
            for x in v:
                sums = [s + x for s in sums] + [s - x for s in sums]
            self.assertEqual(ra.sign_flip_p(v), F(sum(abs(s) >= abs(sum(v)) for s in sums), 256))

    def test_interval(self):
        low, high = ra.interval90([F(0)] * 6 + [F(1)] * 6 + [F(1, 2)])
        self.assertAlmostEqual((low + high) / 2, 0.5)
        self.assertAlmostEqual(high - 0.5, 1.782 * 0.5 / math.sqrt(13))
        self.assertIsNone(ra.interval90([F(1)] * 10))

    def test_the_cut_includes_its_last_second(self):
        t = at("2021-06-01 00:00")
        end = t + 168 * DAY
        self.assertEqual(ra.outcome(Item(t, end, end, False, "User"), 168), "merged")
        self.assertEqual(ra.outcome(Item(t, end + 1, end + 1, False, "User"), 168), "undecided")
        self.assertEqual(ra.outcome(Item(t, end, None, False, "User"), 168), "closed_unmerged")
        self.assertEqual(ra.waits([Item(t, end + 1, end + 1, False, "User")]), [])

    def test_working_days(self):
        self.assertEqual(ra.working_clock(at("2026-06-08 06:00")) - ra.working_clock(at("2026-06-05 18:00")), 12 * 3600)
        self.assertEqual(ra.working_clock(at("2026-06-07 09:00")) - ra.working_clock(at("2026-06-06 09:00")), 0)
        self.assertEqual([ra.weekday(at(f"2026-06-0{d} 12:00")) for d in (5, 6, 7, 8)], [True, False, False, True])

    def test_who_is_left_out(self):
        t = at("2021-06-01 00:00")
        items = [Item(t, None, None, d, a) for d, a in ((False, "User"), (True, "User"), (False, "Bot"), (False, None))]
        self.assertEqual(len(ra.sample(items)), 1)
        self.assertEqual(len(ra.sample(items, put_back=True)), 4)

    def test_rank_correlation(self):
        x = {k: k for k in range(5)}
        self.assertAlmostEqual(ra.rank_correlation(x, {k: k * k for k in range(5)}), 1)
        self.assertAlmostEqual(ra.rank_correlation(x, {0: 1, 1: 0, 2: 2, 3: 3, 4: 4}), 0.9)
        self.assertIsNone(ra.rank_correlation(x, {k: 1 for k in range(5)}))


class Rules(unittest.TestCase):
    def test_labels_of_m1(self):
        flat = spread_over(13, 0.0)
        wide = {f"p{k}": F(1, 10) if k % 2 else F(9, 10) for k in range(13)}
        self.assertEqual(ra.label_m1(spread_over(13, F(7, 10)), flat, False), ra.SLOWER)
        self.assertEqual(ra.label_m1(spread_over(13, F(3, 10)), flat, False), ra.FASTER)
        self.assertEqual(ra.label_m1(spread_over(13, F(1, 2)), flat, False), ra.NOT_MUCH_SLOWER)
        self.assertEqual(ra.label_m1(spread_over(13, F(1, 2)), flat, True), ra.UNCLEAR)
        self.assertEqual(ra.label_m1(spread_over(13, F(1, 2)), spread_over(13, math.log(2.1)), False), ra.UNCLEAR)
        self.assertEqual(ra.label_m1(wide, flat, False), ra.UNCLEAR)
        self.assertEqual(ra.label_m1(spread_over(10, F(7, 10)), spread_over(10, 0.0), False), ra.UNCLEAR)

    def test_labels_of_shares(self):
        self.assertEqual(ra.label_share(spread_over(13, F(1, 5))), ra.UP)
        self.assertEqual(ra.label_share(spread_over(13, F(0))), ra.NOT_UP)
        self.assertEqual(ra.label_share({k: F((-1) ** k, 2) for k in range(13)}), ra.UNCLEAR)

    def test_late_closing_guard(self):
        for late in ("M4", "M4b"):
            m = {k: {"label": ra.NOT_UP} for k in ("M2", "M2b", "M4", "M4b")} | {late: {"label": ra.UP}}
            ra.guard_late_closing(m)
            self.assertEqual((m["M2"]["label"], m["M2b"]["label"]), (ra.UNCLEAR, ra.UNCLEAR))

    def test_checks_can_fail(self):
        main = F(6, 10)
        self.assertTrue(ra.keeps_label(ra.SLOWER, main, spread_over(13, F(55, 100))))
        self.assertFalse(ra.keeps_label(ra.SLOWER, main, spread_over(13, F(54, 100))))
        self.assertFalse(ra.keeps_label(ra.SLOWER, main, spread_over(10, F(6, 10))))
        lone = {**spread_over(12, F(501, 1000)), "big": F(1)}
        self.assertEqual(ra.sign_flip_p([v - ra.HALF for v in lone.values()]), F(2, 8192))
        self.assertEqual(ra.leave_one_out(ra.SLOWER, lone), ["big"])

    def test_undecided_among_work_not_refused(self):
        """The critic's case: 8/40 undecided before, 7/40 after 20 quick refusals."""
        m = ra.share_measures(by_hand(1, (24, 8, 8), (9, 24, 7)))
        self.assertEqual(m["M2"]["values"]["p0"], F(7, 40) - F(1, 5))
        self.assertEqual(m["M2b"]["values"]["p0"], F(7, 16) - F(1, 4))
        self.assertEqual(m["M3"]["values"]["p0"], F(24, 40) - F(1, 5))

    def test_late_closing_among_work_not_refused_quickly(self):
        """Closings on day 20: 4 of 32 items not refused quickly before, 7 of 16 in 2026. M4 does not move."""
        m = ra.share_measures(by_hand(13, (24, 8, 4, 4), (8, 24, 1, 7)))
        # before this rule the four labels read NOT UP, NOT UP, NOT UP, UP: "fits a changed mix"
        self.assertEqual([m[k]["label"] for k in ("M2", "M2b", "M3")], [ra.UNCLEAR, ra.UNCLEAR, ra.UP])
        self.assertEqual([m[k]["label_alone"] for k in ("M2", "M2b", "M4")], [ra.NOT_UP] * 3)
        self.assertEqual(m["M4"]["values"]["p0"], 0)
        self.assertEqual(m["M4b"]["values"]["p0"], F(7, 16) - F(4, 32))

    def test_undecided_drafts_put_back(self):
        """2026: 3 of 33 undecided once 7 undecided drafts are left out, 10 of 40 with them. Before: 4 of 40."""
        projects = by_hand(13, (24, 12, 4), (20, 10, 10))
        for p in projects:
            p["items"][2026][-7:] = [i._replace(draft=True) for i in p["items"][2026][-7:]]
        m = ra.share_measures(projects)["M2"]
        self.assertEqual(m["label"], ra.UNCLEAR)
        self.assertEqual((m["label_alone"], m["values"]["p0"]), (ra.NOT_UP, F(3, 33) - F(1, 10)))
        self.assertEqual(m["with_bots_and_drafts"]["values"]["p0"], F(10, 40) - F(1, 10))

    def test_slower_is_told_with_the_undecided_share_among_work_not_refused(self):
        """M2 stays at 8 of 40. M2b: 8 of 32 before; in 2026 8 of 20, 8 of 32, or 8 of 16 in 4 projects only."""
        for refused, sentence in (((20,) * 13, "the undecided share rose."), ((8,) * 13, "by a large amount either."),
                                  ((8,) * 9 + (24,) * 4, "it is unclear whether the undecided share rose.")):
            projects = [by_hand(1, (24, 8, 8), (32 - r, r, 8), name=f"p{k}")[0] for k, r in enumerate(refused)]
            result = ra.analyse(projects)
            self.assertEqual(result["reading_row"], "slower_not_up")
            self.assertTrue(any(s.startswith("Among items not refused") and s.endswith(sentence)
                                for s in result["what_we_say"]), result["what_we_say"])

    def test_no_word_on_2025_from_a_few_projects(self):
        """2025 waits equal those of 2026, so the mean is 0.50; only the number of projects differs."""
        for with_2025, said in ((13, True), (11, True), (10, False), (3, False)):
            projects = by_hand(13, (24, 8, 8), (24, 8, 8))
            for p in projects[with_2025:]:
                p["items"][2025] = []
            result = ra.analyse(projects)
            self.assertEqual(result["compared_with_2025_working_days"]["summary"]["mean"], ra.HALF)
            self.assertEqual(ra.NOT_SINCE_2025 in result["what_we_say"], said, with_2025)
            self.assertEqual(ra.NOT_DATED in result["what_we_say"], not said)

    def test_every_combination_has_a_row(self):
        used = {ra.read_row(a, b, c, d) for a in (ra.SLOWER, ra.FASTER, ra.NOT_MUCH_SLOWER, ra.UNCLEAR)
                for b in (ra.UP, ra.NOT_UP, ra.UNCLEAR) for c in (ra.UP, ra.NOT_UP, ra.UNCLEAR)
                for d in (ra.UP, ra.NOT_UP, ra.UNCLEAR)}
        self.assertEqual(used, set(ra.ROWS))

    def test_sentences_match_the_plan(self):
        for text in (*ra.ROWS.values(), ra.MEASURED, ra.NARROW, ra.WITHDRAW, ra.BURDEN_UNKNOWN, ra.SHARED_EVENT,
                     ra.ONLY_KNOWN_PART, ra.NOT_SINCE_2025, ra.NOT_DATED, ra.LINK_YES, ra.LINK_NO,
                     *ra.M2B_BESIDE.values()):
            self.assertIn(text, PLAN)
        for row in ra.ROWS.values():
            self.assertRegex(row, "from opening to merging")


class Files(unittest.TestCase):
    def run_main(self, *args):
        err = io.StringIO()
        with redirect_stderr(err), redirect_stdout(io.StringIO()):
            return ra.main([str(a) for a in args]), err.getvalue()

    def test_invented_files_from_end_to_end(self):
        projects = world(random.Random(5), "B")
        t = projects[0]["items"][2026][0].created
        projects[0]["items"][2026][:2] = [Item(t, None, None, False, "Bot"), Item(t, None, None, True, "User")]
        with tempfile.TemporaryDirectory() as d:
            folder = Path(d) / "in"
            folder.mkdir()
            for k, p in enumerate(projects):
                (folder / f"{k}.json").write_text(json.dumps(as_file(p)))
            self.assertEqual(self.run_main("--input", folder, "--output", Path(d) / "out.json")[0], 0)
            result = json.loads((Path(d) / "out.json").read_text())
        self.assertEqual(result["data"], "INVENTED")
        self.assertEqual(result["M1"]["by_project"], ra.plain(ra.analyse(projects)["M1"]["by_project"]))
        for name in ("M2", "M2b", "M3", "M4", "M4b", "undecided_30_days_already_known"):
            self.assertIn("by_project", result["shares"][name]["with_bots_and_drafts"])
        first = result["projects"]["invented/0"]["2026"]
        self.assertEqual((first["items"], first["left_out_bot_or_missing_author"], first["left_out_draft"], first["kept"]),
                         (40, 1, 1, 38))
        for split in first["split_after_days"].values():
            self.assertEqual(sum(split.values()), 38)

    def test_saved_files_stay_closed_without_the_flag(self):
        with mock.patch.object(ra, "parse_project", side_effect=AssertionError("opened")):
            code, why = self.run_main("--input", ra.REAL_DIR, "--output", "/nonexistent/x.json")
            self.assertEqual(code, 2)
            self.assertIn("only with --real", why)
        with tempfile.TemporaryDirectory() as d, mock.patch.object(ra, "parse_project", side_effect=AssertionError("opened")):
            source = ra.REAL_DIR / "django__django.json"
            (Path(d) / "renamed.json").write_bytes(source.read_bytes())
            self.assertIn("copy", self.run_main("--input", d, "--output", Path(d) / "x")[1])

    def test_freeze_is_required_and_a_changed_file_stops_the_run(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            with self.assertRaisesRegex(ra.StudyError, "missing"):
                ra.check_freeze(root / "none.json", root)
            (root / "a").write_text("one")
            spec = root / "spec.json"
            spec.write_text(json.dumps({"locked_sha256": {"a": ra.sha256(root / "a")}, "input_sha256": {}}))
            ra.check_freeze(spec, root)
            (root / "a").write_text("two")
            with self.assertRaisesRegex(ra.StudyError, "differs"):
                ra.check_freeze(spec, root)

    def test_contradictions_stop_the_run(self):
        good = as_file(world(random.Random(3), "A")[0])
        ra.parse_project(good)
        for change in ({"state": "OPEN", "closedAt": "2026-07-01T00:00:00Z"}, {"createdAt": "2026-05-31T23:59:59Z"},
                       {"state": "CLOSED", "closedAt": "2026-05-01T00:00:00Z", "mergedAt": None}):
            bad = json.loads(json.dumps(good))
            bad["data"]["june_2026"]["nodes"][0].update(change)
            with self.assertRaises(ra.StudyError):
                ra.parse_project(bad)


class PowerTable(unittest.TestCase):
    def test_table_in_the_plan(self):
        """Fresh draws (another seed) must agree with the plan's table to within 0.04."""
        for ratio, name in ((1, "none"), (1.5, "1.5 times"), (2, "2 times"), (3, "3 times")):
            cells = [c.strip() for c in PLAN.split(f"| {name} | ")[1].split("|")[:2]]
            slower, not_much = [[float(v) for v in c.split(" / ")] for c in cells]
            for k, noise in enumerate(power.YEAR_NOISE.values()):
                got = power.label_rates(ratio, noise, 600, seed="another")
                with self.subTest(ratio=ratio, noise=noise):
                    self.assertAlmostEqual(got[ra.SLOWER], slower[k], delta=0.04)
                    self.assertAlmostEqual(got[ra.NOT_MUCH_SLOWER], not_much[k], delta=0.04)


if __name__ == "__main__":
    unittest.main()
