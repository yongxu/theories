#!/usr/bin/env python3
"""Fast mocked unit tests for formal/scripts/swarm_preflight.py."""
from __future__ import annotations

import ast
import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest

SCRIPT_PATH = Path(__file__).resolve().parent / "swarm_preflight.py"


def _load_module():
    spec = importlib.util.spec_from_file_location("swarm_preflight", SCRIPT_PATH)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"failed to load {SCRIPT_PATH}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules["swarm_preflight"] = mod
    spec.loader.exec_module(mod)
    return mod


sp = _load_module()


class TestCodeHygiene(unittest.TestCase):
    def test_no_bare_assert_or_float_in_script(self) -> None:
        src = SCRIPT_PATH.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(SCRIPT_PATH))
        for node in ast.walk(tree):
            self.assertNotIsInstance(node, ast.Assert, "bare assert forbidden")
            if isinstance(node, ast.Constant):
                self.assertNotIsInstance(node.value, float, "float literal forbidden")
            if isinstance(node, ast.Name):
                self.assertNotEqual(node.id, "float", "float() call forbidden")


class TestParsersAndVerdict(unittest.TestCase):
    def test_parse_uptime_macos_and_linux(self) -> None:
        mac = sp.parse_uptime_output(
            "16:47  up 28 days, 11:03, 3 users, load averages: 35.44 26.22 20.69"
        )
        self.assertTrue(mac["ok"])
        self.assertEqual(mac["load1m_hundredths"], 3544)
        self.assertEqual(mac["load5m_hundredths"], 2622)
        self.assertEqual(mac["load15m_hundredths"], 2069)

        linux = sp.parse_uptime_output(
            " 12:00:01 up 3 days, 1 user,  load average: 19.5, 20.00, 24"
        )
        self.assertTrue(linux["ok"])
        self.assertEqual(linux["load1m_hundredths"], 1950)
        self.assertEqual(linux["load5m_hundredths"], 2000)
        self.assertEqual(linux["load15m_hundredths"], 2400)

        bad = sp.parse_uptime_output("broken uptime output")
        self.assertFalse(bad["ok"])
        self.assertTrue(bad["unknown"])

    def test_parse_swapusage(self) -> None:
        out = sp.parse_swapusage_output(
            "vm.swapusage: total = 16384.00M  used = 14611.81M  free = 1772.19M  (encrypted)"
        )
        self.assertTrue(out["ok"])
        self.assertEqual(out["total_bytes"], 16384 * 1024 * 1024)
        expected_used = (1461181 * 1024 * 1024) // 100
        self.assertEqual(out["used_bytes"], expected_used)

        bad = sp.parse_swapusage_output("vm.swapusage: unavailable")
        self.assertFalse(bad["ok"])
        self.assertTrue(bad["unknown"])

    def test_load_integer_boundaries(self) -> None:
        swap_ok = {"ok": True, "total_bytes": 100, "used_bytes": 0}
        self.assertEqual(
            sp.compute_verdict({"ok": True, "load1m_hundredths": 2000}, swap_ok)["verdict"],
            "GREEN",
        )
        self.assertEqual(
            sp.compute_verdict({"ok": True, "load1m_hundredths": 2001}, swap_ok)["verdict"],
            "AMBER",
        )
        self.assertEqual(
            sp.compute_verdict({"ok": True, "load1m_hundredths": 2399}, swap_ok)["verdict"],
            "AMBER",
        )
        self.assertEqual(
            sp.compute_verdict({"ok": True, "load1m_hundredths": 2400}, swap_ok)["verdict"],
            "RED",
        )

    def test_swap_integer_boundaries(self) -> None:
        load_ok = {"ok": True, "load1m_hundredths": 100}
        for pct, expected in [(84, "GREEN"), (85, "AMBER"), (90, "AMBER"), (91, "RED")]:
            res = sp.compute_verdict(
                load_ok,
                {"ok": True, "total_bytes": 100, "used_bytes": pct},
            )
            self.assertEqual(res["verdict"], expected, f"pct={pct}")

        # Sub-percent boundary tests: 84.99% -> GREEN, 85.00% -> AMBER, 90.00% -> AMBER, 90.01% -> RED.
        self.assertEqual(
            sp.compute_verdict(load_ok, {"ok": True, "total_bytes": 10000, "used_bytes": 8499})["verdict"],
            "GREEN",
        )
        self.assertEqual(
            sp.compute_verdict(load_ok, {"ok": True, "total_bytes": 10000, "used_bytes": 8500})["verdict"],
            "AMBER",
        )
        self.assertEqual(
            sp.compute_verdict(load_ok, {"ok": True, "total_bytes": 10000, "used_bytes": 9000})["verdict"],
            "AMBER",
        )
        self.assertEqual(
            sp.compute_verdict(load_ok, {"ok": True, "total_bytes": 10000, "used_bytes": 9001})["verdict"],
            "RED",
        )

    def test_unknown_telemetry_never_green(self) -> None:
        res = sp.compute_verdict(
            {"ok": False, "unknown": True},
            {"ok": True, "total_bytes": 100, "used_bytes": 10},
        )
        self.assertEqual(res["verdict"], "UNKNOWN")
        self.assertIn("uptime_load", res["unknown"])

        res_both = sp.compute_verdict({"ok": False}, {"ok": False})
        self.assertEqual(res_both["verdict"], "UNKNOWN")
        self.assertEqual(res_both["unknown"], ["uptime_load", "swapusage"])

        res_red_and_unknown = sp.compute_verdict(
            {"ok": True, "load1m_hundredths": 2400},
            {"ok": False},
        )
        self.assertEqual(res_red_and_unknown["verdict"], "RED")
        self.assertEqual(res_red_and_unknown["unknown"], ["swapusage"])

    def test_parse_df_k(self) -> None:
        out = sp.parse_df_k_output(
            "Filesystem   1024-blocks      Used Available Capacity  iused     ifree %iused  Mounted on\n"
            "/dev/disk3s5   971350180 865111348  63746212    94% 20131770 637462120    3%   /System/Volumes/Data\n"
        )
        self.assertTrue(out["ok"])
        self.assertEqual(out["available_kib"], 63746212)
        self.assertEqual(out["capacity_pct"], "94%")

        wrapped = sp.parse_df_k_output(
            "Filesystem 1024-blocks Used Available Capacity Mounted on\n"
            "/dev/very-long-mapper-name\n"
            "  500000 100000 400000 20% /var\n"
        )
        self.assertTrue(wrapped["ok"])
        self.assertEqual(wrapped["available_kib"], 400000)


class TestLightSlotAndCollab(unittest.TestCase):
    def test_light_slot_read_only_inspection(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            slot_dir = Path(td) / "slots"
            absent = sp.inspect_light_slot(slot_dir)
            self.assertFalse(absent["exists"])
            self.assertFalse(slot_dir.exists())

            slot_dir.mkdir()
            (slot_dir / "slot-1.lock").mkdir()
            (slot_dir / "slot-1.lock" / "pid").write_text("111\n", encoding="utf-8")
            (slot_dir / "slot-2.lock").mkdir()
            (slot_dir / "slot-2.lock" / "pid").write_text("222\n", encoding="utf-8")
            (slot_dir / "reap-1").mkdir()

            res = sp.inspect_light_slot(slot_dir, pid_alive_fn=lambda pid: pid == 111)
            self.assertTrue(res["exists"])
            self.assertEqual(res["active_count"], 1)
            self.assertEqual(res["stale_count"], 1)
            self.assertEqual(res["other_entries"], ["reap-1"])

    def test_bonfire_collab_missing_and_failing(self) -> None:
        missing = sp.collect_bonfire_collab_status(which_fn=lambda _name: None)
        self.assertFalse(missing["available"])
        self.assertFalse(missing["ok"])

        def fail_run(_cmd, **_kw):
            return sp.CmdResult(rc=1, stdout="", stderr="boom")

        failed = sp.collect_bonfire_collab_status(
            run=fail_run,
            which_fn=lambda _name: "/fake/bin/bonfire-collab",
        )
        self.assertTrue(failed["available"])
        self.assertFalse(failed["ok"])
        self.assertEqual(failed["rc"], 1)


class TestGitHealthAndWorktrees(unittest.TestCase):
    def test_gc_log_and_loose_object_threshold(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo_root = Path(td) / "wt"
            common_git = Path(td) / "main" / ".git"
            repo_root.mkdir(parents=True)
            common_git.mkdir(parents=True)
            (common_git / "gc.log").write_text("warning: too many loose objects\nline2\n", encoding="utf-8")

            def make_runner(count: int):
                def _run(cmd, **_kw):
                    if cmd[-1] == "--git-common-dir":
                        return sp.CmdResult(rc=0, stdout=f"{common_git}\n", stderr="")
                    if cmd[-2:] == ["count-objects", "-v"]:
                        return sp.CmdResult(
                            rc=0,
                            stdout=f"count: {count}\nin-pack: 100\npacks: 1\ngarbage: 0\n",
                            stderr="",
                        )
                    return sp.CmdResult(rc=1, stdout="", stderr="unexpected")
                return _run

            at_limit = sp.inspect_git_health(repo_root, run=make_runner(6700))
            self.assertTrue(at_limit["gc_log"]["exists"])
            self.assertEqual(at_limit["gc_log"]["first_line"], "warning: too many loose objects")
            self.assertEqual(at_limit["count_objects"]["loose_count"], 6700)
            self.assertFalse(at_limit["loose_over_threshold"])

            over_limit = sp.inspect_git_health(repo_root, run=make_runner(6701))
            self.assertEqual(over_limit["count_objects"]["loose_count"], 6701)
            self.assertTrue(over_limit["loose_over_threshold"])

    def test_ssot_and_check_path_overlaps(self) -> None:
        self.assertEqual(len(sp.SINGLE_INTEGRATOR_SSOT_PATHS), 26)
        with tempfile.TemporaryDirectory() as td:
            main_wt = Path(td) / "main"
            common_git = main_wt / ".git"
            lane_wt = Path(td) / "lane"
            main_wt.mkdir()
            common_git.mkdir()
            lane_wt.mkdir()

            wt_porcelain = (
                f"worktree {main_wt}\nHEAD aaa\nbranch refs/heads/main\n\n"
                f"worktree {lane_wt}\nHEAD bbb\nbranch refs/heads/lane\n\n"
            )

            def _run(cmd, **_kw):
                if "worktree" in cmd:
                    return sp.CmdResult(rc=0, stdout=wt_porcelain, stderr="")
                if "status" in cmd:
                    idx = cmd.index("-C") + 1
                    if Path(cmd[idx]) == lane_wt:
                        return sp.CmdResult(
                            rc=0,
                            stdout=(
                                " M docs/LOOP.md\n"
                                "R  custom/old.py -> custom/new.py\n"
                                "?? empirical/TESTS.zh.md\n"
                            ),
                            stderr="",
                        )
                    return sp.CmdResult(rc=0, stdout="", stderr="")
                return sp.CmdResult(rc=1, stdout="", stderr="unexpected")

            res = sp.inspect_worktrees(
                lane_wt,
                common_git_dir=common_git,
                check_paths=["custom/new.py", "other/missing.py"],
                audit=False,
                run=_run,
            )
            self.assertEqual(len(res["ssot_overlaps"]), 1)
            self.assertEqual(
                res["ssot_overlaps"][0]["paths"],
                ["docs/LOOP.md", "empirical/TESTS.zh.md"],
            )
            self.assertEqual(len(res["check_path_overlaps"]), 1)
            self.assertEqual(res["check_path_overlaps"][0]["paths"], ["custom/new.py"])

    def test_worktree_audit_classification(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            main_wt = base / "main"
            common_git = main_wt / ".git"
            merged_wt = base / "merged"
            unmerged_wt = base / "unmerged"
            dirty_wt = base / "dirty"
            unreadable_wt = base / "unreadable"
            for p in (main_wt, common_git, merged_wt, unmerged_wt, dirty_wt, unreadable_wt):
                p.mkdir(parents=True)

            wt_porcelain = "\n".join(
                [
                    f"worktree {main_wt}\nHEAD h0\nbranch refs/heads/main\n",
                    f"worktree {merged_wt}\nHEAD h_merged\nbranch refs/heads/merged\n",
                    f"worktree {unmerged_wt}\nHEAD h_unmerged\nbranch refs/heads/unmerged\n",
                    f"worktree {dirty_wt}\nHEAD h_dirty\nbranch refs/heads/dirty\n",
                    f"worktree {unreadable_wt}\nHEAD h_unreadable\nbranch refs/heads/bad\n",
                ]
            )

            def _run(cmd, **_kw):
                if "worktree" in cmd:
                    return sp.CmdResult(rc=0, stdout=wt_porcelain, stderr="")
                if "status" in cmd:
                    target = Path(cmd[cmd.index("-C") + 1])
                    if target == dirty_wt:
                        return sp.CmdResult(rc=0, stdout="?? temp.txt\n", stderr="")
                    if target == unreadable_wt:
                        return sp.CmdResult(rc=128, stdout="", stderr="permission denied")
                    return sp.CmdResult(rc=0, stdout="", stderr="")
                if "merge-base" in cmd:
                    head = cmd[-2]
                    if head == "h_merged":
                        return sp.CmdResult(rc=0, stdout="", stderr="")
                    if head == "h_unmerged":
                        return sp.CmdResult(rc=1, stdout="", stderr="")
                    return sp.CmdResult(rc=128, stdout="", stderr="no main")
                return sp.CmdResult(rc=1, stdout="", stderr="unexpected")

            res = sp.inspect_worktrees(
                main_wt,
                common_git_dir=common_git,
                audit=True,
                run=_run,
            )
            by_branch = {w["branch"].split("/")[-1]: w["classification"] for w in res["worktrees"]}
            self.assertEqual(by_branch["main"], "main_checkout")
            self.assertEqual(by_branch["merged"], "merged_clean_candidate")
            self.assertEqual(by_branch["unmerged"], "unmerged_clean_preserve")
            self.assertEqual(by_branch["dirty"], "active_dirty_preserve")
            self.assertEqual(by_branch["bad"], "active_dirty_preserve")
            self.assertEqual(
                res["audit_summary"],
                {
                    "main_checkout": 1,
                    "merged_clean_candidate": 1,
                    "unmerged_clean_preserve": 1,
                    "active_dirty_preserve": 2,
                },
            )


if __name__ == "__main__":
    unittest.main()
