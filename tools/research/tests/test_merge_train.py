"""Tests for tools/research/merge_train.py dropbox queue, conflict isolation, and auto-retry."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from tools.research import merge_train


def _git(cwd: Path, *args: str) -> str:
    proc = subprocess.run(
        ['git', *args],
        cwd=str(cwd),
        check=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    return proc.stdout.strip()


class MergeTrainTests(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(tempfile.mkdtemp(prefix='merge-train-test-'))
        _git(self.root, 'init', '-q', '-b', 'main')
        _git(self.root, 'config', 'user.name', 'Test')
        _git(self.root, 'config', 'user.email', 'test@example.invalid')
        (self.root / 'shared.txt').write_text('line1\nline2\n', encoding='utf-8')
        _git(self.root, 'add', 'shared.txt')
        _git(self.root, 'commit', '-q', '-m', 'base')
        self.base_sha = _git(self.root, 'rev-parse', 'main')

    def tearDown(self) -> None:
        # Clean up any linked worktrees inside self.root before rmtree
        shutil.rmtree(self.root, ignore_errors=True)

    def _make_branch(self, name: str, files: dict[str, str], msg: str) -> str:
        _git(self.root, 'checkout', '-q', '-b', name, 'main')
        for rel, body in files.items():
            p = self.root / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(body, encoding='utf-8')
        _git(self.root, 'add', '-A')
        _git(self.root, 'commit', '-q', '-m', msg)
        sha = _git(self.root, 'rev-parse', 'HEAD')
        _git(self.root, 'checkout', '-q', 'main')
        return sha

    def test_enqueue_does_not_touch_main_and_batch_lands_disjoint_branches(self) -> None:
        self._make_branch('feat-a', {'a.txt': 'alpha\n'}, 'add a')
        self._make_branch('feat-b', {'b.txt': 'beta\n'}, 'add b')

        r1 = merge_train.enqueue('feat-a', here=self.root, row='R1', title='feature a')
        r2 = merge_train.enqueue('feat-b', here=self.root, row='R2', title='feature b')
        self.assertTrue(r1['enqueued'])
        self.assertTrue(r2['enqueued'])
        # Enqueue must not commit anything to main
        self.assertEqual(_git(self.root, 'rev-parse', 'main'), self.base_sha)

        st = merge_train.status(here=self.root)
        self.assertEqual(st['pending_count'], 2)

        dry_code, dry_res = merge_train.run_train(here=self.root, from_queue=True, dry_run=True)
        self.assertEqual(dry_code, 0)
        self.assertEqual(dry_res['status'], 'dry_run')
        self.assertEqual(_git(self.root, 'rev-parse', 'main'), self.base_sha)

        code, res = merge_train.run_train(
            here=self.root,
            from_queue=True,
            train_id='T-BATCH-1',
            allow_headroom_override=True,
        )
        self.assertEqual(code, 0, res)
        self.assertEqual(res['status'], 'landed')
        self.assertEqual(len(res['merged']), 2)
        self.assertTrue((self.root / 'a.txt').is_file())
        self.assertTrue((self.root / 'b.txt').is_file())

        st_after = merge_train.status(here=self.root)
        self.assertEqual(st_after['pending_count'], 0)
        self.assertEqual(len(st_after['landed_recent']), 2)

    def test_conflict_isolation_defers_conflicting_branch_and_lands_clean_branch(self) -> None:
        self._make_branch('feat-c1', {'shared.txt': 'changed-by-c1\nline2\n'}, 'c1')
        self._make_branch('feat-c2', {'shared.txt': 'changed-by-c2\nline2\n'}, 'c2')
        self._make_branch('feat-clean', {'clean.txt': 'ok\n'}, 'clean')

        merge_train.enqueue('feat-c1', here=self.root, row='C1')
        merge_train.enqueue('feat-c2', here=self.root, row='C2')
        merge_train.enqueue('feat-clean', here=self.root, row='OK1')

        code, res = merge_train.run_train(
            here=self.root,
            from_queue=True,
            train_id='T-CONFLICT-1',
            allow_headroom_override=True,
        )
        self.assertEqual(code, 0, res)
        self.assertEqual(res['status'], 'landed')
        merged_branches = {m['branch'] for m in res['merged']}
        self.assertEqual(merged_branches, {'feat-c1', 'feat-clean'})
        self.assertEqual(len(res['deferred_conflicts']), 1)
        self.assertEqual(res['deferred_conflicts'][0]['branch'], 'feat-c2')
        self.assertTrue((self.root / 'clean.txt').is_file())
        st = merge_train.status(here=self.root)
        self.assertEqual(st['pending_count'], 0)
        self.assertEqual(st['deferred_count'], 1)

    def test_main_move_during_validation_triggers_auto_retry_and_lands(self) -> None:
        self._make_branch('feat-x', {'x.txt': 'from-x\n'}, 'add x')
        # Add a tiny gate stub that moves main once during the first gate run, simulating a concurrent filing
        gate_stub = self.root / 'tools/research/gate.py'
        gate_stub.parent.mkdir(parents=True, exist_ok=True)
        marker = self.root / '.git/moved_once'
        gate_stub.write_text(
            'import json, os, pathlib, subprocess, sys\n'
            'cmd = sys.argv[1]\n'
            'if cmd == "plan":\n'
            '    print(json.dumps({"selected": {}, "before_the_gate": []}))\n'
            'elif cmd == "run":\n'
            f'    m = pathlib.Path({str(marker)!r})\n'
            f'    main_repo = pathlib.Path({str(self.root)!r})\n'
            '    if not m.exists():\n'
            '        m.write_text("1")\n'
            '        (main_repo / "concurrent.txt").write_text("main-moved\\n")\n'
            '        subprocess.run(["git", "add", "concurrent.txt"], cwd=main_repo, check=True)\n'
            '        subprocess.run(["git", "commit", "-q", "-m", "concurrent main commit"], cwd=main_repo, check=True)\n'
            '    print(json.dumps({"failed": [], "results": {"stub": {"status": "passed"}}}))\n',
            encoding='utf-8',
        )
        _git(self.root, 'add', 'tools/research/gate.py')
        _git(self.root, 'commit', '-q', '-m', 'add gate stub')

        code, res = merge_train.run_train(
            ['feat-x'],
            here=self.root,
            train_id='T-RETRY-1',
            allow_headroom_override=True,
        )
        self.assertEqual(code, 0, res)
        self.assertEqual(res['status'], 'landed')
        self.assertEqual(res['retries_used'], 1)
        self.assertTrue((self.root / 'x.txt').is_file())
        self.assertTrue((self.root / 'concurrent.txt').is_file())

    def test_lock_prevents_concurrent_runs(self) -> None:
        common = merge_train.git_common_dir(self.root)
        self._make_branch('feat-lock', {'l.txt': 'locked\n'}, 'add l')
        with merge_train.train_lock(common):
            with self.assertRaises(RuntimeError):
                merge_train.run_train(
                    ['feat-lock'],
                    here=self.root,
                    allow_headroom_override=True,
                )

    def test_run_close_row_and_status_waiting_cards(self) -> None:
        # Set up minimal _process/board/ store on main with a waiting clause and an open row
        for rel, body in {
            '_process/board/rows/DEMO.md': '---\nitem: DEMO\norder: 1\n---\n| **DEMO** | a | claimed | w | n |\n',
            '_process/board/queue/20261206T000001Z-W1.md': '---\nitem: W1\nstate: waiting\n---\nW1 waits.\n',
        }.items():
            p = self.root / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(body, encoding='utf-8')
        _git(self.root, 'add', '_process/board')
        _git(self.root, 'commit', '-q', '-m', 'add board store')

        st = merge_train.status(here=self.root)
        self.assertTrue(st['board_queue']['present'])
        self.assertTrue(st['board_queue']['open'])
        self.assertEqual(st['board_queue']['waiting_count'], 1)
        self.assertEqual(st['board_queue']['waiting'][0]['item'], 'W1')

        self._make_branch('feat-demo', {'demo.txt': 'ok\n'}, 'demo payload')
        code, res = merge_train.run_train(
            ['feat-demo'],
            here=self.root,
            train_id='T-CLOSE-1',
            close_rows=['DEMO'],
            allow_headroom_override=True,
        )
        self.assertEqual(code, 0, res)
        self.assertFalse((self.root / '_process/board/rows/DEMO.md').exists())
        self.assertTrue((self.root / '_process/board/closed/DEMO.md').is_file())

    def test_hotspot_conflict_auto_resolution_and_lean_slots_policy(self) -> None:
        self.assertEqual(merge_train._recommended_lean_slots({'swap_used_gb': 12.5, 'free_disk_gb': 45.0, 'short': []}), 2)
        self.assertEqual(merge_train._recommended_lean_slots({'swap_used_gb': 15.0, 'free_disk_gb': 45.0, 'short': []}), 1)
        self.assertEqual(merge_train._recommended_lean_slots({'swap_used_gb': 12.5, 'free_disk_gb': 25.0, 'short': []}), 1)
        self.assertEqual(merge_train._recommended_lean_slots({'swap_used_gb': 25.0, 'free_disk_gb': 45.0, 'short': ['swap']}), 0)
        st = merge_train.status(here=self.root)
        self.assertIn(st['lean_slots_recommended'], (0, 1, 2))

        self._make_branch(
            'feat-hot-1',
            {
                'sources/README.md': '# idx 1\n',
                '_process/DIRECTIVE-INDEX.md': '# dir 1\n',
                'f1.txt': 'one\n',
            },
            'hot 1',
        )
        self._make_branch(
            'feat-hot-2',
            {
                'sources/README.md': '# idx 2\n',
                '_process/DIRECTIVE-INDEX.md': '# dir 2\n',
                'f2.txt': 'two\n',
            },
            'hot 2',
        )
        merge_train.enqueue('feat-hot-1', here=self.root, row='H1')
        merge_train.enqueue('feat-hot-2', here=self.root, row='H2')
        code, res = merge_train.run_train(
            here=self.root,
            from_queue=True,
            train_id='T-HOT-1',
            allow_headroom_override=True,
        )
        self.assertEqual(code, 0, res)
        self.assertEqual({m['branch'] for m in res['merged']}, {'feat-hot-1', 'feat-hot-2'})
        self.assertEqual(res['deferred_conflicts'], [])
        self.assertEqual(sorted(res['hotspot_conflicts_resolved']), ['_process/DIRECTIVE-INDEX.md', 'sources/README.md'])
        self.assertTrue((self.root / 'f1.txt').is_file())
        self.assertTrue((self.root / 'f2.txt').is_file())


if __name__ == '__main__':
    unittest.main()
