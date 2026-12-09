"""Tests for tools/research/merge_train.py dropbox queue, conflict isolation, and auto-retry."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest import mock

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
        wt_root = self.root / '.claude/worktrees'
        if wt_root.is_dir():
            for child in wt_root.iterdir():
                subprocess.run(
                    ['git', 'worktree', 'remove', '--force', str(child)],
                    cwd=str(self.root),
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    text=True,
                )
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
        self.assertEqual(merge_train._recommended_lean_light_slots({'swap_used_gb': 12.5, 'free_disk_gb': 45.0, 'short': []}), 4)
        self.assertEqual(merge_train._recommended_lean_light_slots({'swap_used_gb': 20.0, 'free_disk_gb': 45.0, 'short': []}), 2)
        self.assertEqual(merge_train._recommended_lean_light_slots({'swap_used_gb': 25.0, 'free_disk_gb': 45.0, 'short': ['swap']}), 0)
        self.assertEqual(merge_train._recommended_lean_threads(1, cpus=12), 4)
        self.assertEqual(merge_train._recommended_lean_threads(2, cpus=12), 2)
        self.assertEqual(merge_train._recommended_lean_threads(0, cpus=12), 0)
        st = merge_train.status(here=self.root)
        self.assertIn(st['lean_slots_recommended'], (0, 1, 2))
        self.assertIn(st['lean_light_slots_recommended'], (0, 2, 4))
        self.assertIn(st['lean_threads_recommended'], (0, 2, 3, 4))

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

    def test_drop_on_red_single_blame_evicts_culprit_and_lands_good_branches(self) -> None:
        self._make_branch('good-1', {'g1.txt': 'ok1\n'}, 'good 1')
        bad_sha = self._make_branch('bad-1', {'bad.txt': 'boom\n'}, 'bad 1')
        self._make_branch('good-2', {'g2.txt': 'ok2\n'}, 'good 2')

        gate_stub = self.root / 'tools/research/gate.py'
        gate_stub.parent.mkdir(parents=True, exist_ok=True)
        gate_stub.write_text(
            'import json, pathlib, sys\n'
            'if sys.argv[1] == "plan":\n'
            '    print(json.dumps({"selected": {}, "before_the_gate": []}))\n'
            'elif sys.argv[1] == "run":\n'
            '    if pathlib.Path("bad.txt").exists():\n'
            f'        print(json.dumps({{"failed": ["stub"], "results": {{"stub": {{"status": "failed", "landings": [{bad_sha!r}]}}}}}}))\n'
            '        sys.exit(1)\n'
            '    print(json.dumps({"failed": [], "results": {"stub": {"status": "passed"}}}))\n',
            encoding='utf-8',
        )
        _git(self.root, 'add', 'tools/research/gate.py')
        _git(self.root, 'commit', '-q', '-m', 'add single-blame gate stub')

        merge_train.enqueue('good-1', here=self.root, row='G1')
        merge_train.enqueue('bad-1', here=self.root, row='B1')
        merge_train.enqueue('good-2', here=self.root, row='G2')

        code, res = merge_train.run_train(
            here=self.root,
            from_queue=True,
            train_id='T-BLAME-1',
            allow_headroom_override=True,
        )
        self.assertEqual(code, 0, res)
        self.assertEqual(res['status'], 'landed')
        self.assertEqual({m['branch'] for m in res['merged']}, {'good-1', 'good-2'})
        self.assertEqual(len(res['deferred_gate_failures']), 1)
        self.assertEqual(res['deferred_gate_failures'][0]['branch'], 'bad-1')
        self.assertEqual(res['deferred_gate_failures'][0]['reason'], 'gate_blame')
        self.assertTrue((self.root / 'g1.txt').is_file())
        self.assertTrue((self.root / 'g2.txt').is_file())
        self.assertFalse((self.root / 'bad.txt').exists())
        st = merge_train.status(here=self.root)
        self.assertEqual(st['pending_count'], 0)
        self.assertEqual(st['deferred_count'], 1)
        self.assertEqual(len(st['landed_recent']), 2)

    def test_drop_on_red_bisect_without_blame_isolates_culprit_and_lands_rest(self) -> None:
        self._make_branch('ok-a', {'oka.txt': 'a\n'}, 'ok a')
        self._make_branch('poison', {'poison.txt': 'toxic\n'}, 'poison')
        self._make_branch('ok-b', {'okb.txt': 'b\n'}, 'ok b')

        gate_stub = self.root / 'tools/research/gate.py'
        gate_stub.parent.mkdir(parents=True, exist_ok=True)
        gate_stub.write_text(
            'import json, pathlib, sys\n'
            'if sys.argv[1] == "plan":\n'
            '    print(json.dumps({"selected": {}, "before_the_gate": []}))\n'
            'elif sys.argv[1] == "run":\n'
            '    if pathlib.Path("poison.txt").exists():\n'
            '        print(json.dumps({"failed": ["stub"], "results": {"stub": {"status": "failed"}}}))\n'
            '        sys.exit(1)\n'
            '    print(json.dumps({"failed": [], "results": {"stub": {"status": "passed"}}}))\n',
            encoding='utf-8',
        )
        _git(self.root, 'add', 'tools/research/gate.py')
        _git(self.root, 'commit', '-q', '-m', 'add bisect gate stub')

        merge_train.enqueue('ok-a', here=self.root, row='OA')
        merge_train.enqueue('poison', here=self.root, row='PX')
        merge_train.enqueue('ok-b', here=self.root, row='OB')

        code, res = merge_train.run_train(
            here=self.root,
            from_queue=True,
            train_id='T-BISECT-1',
            allow_headroom_override=True,
        )
        self.assertEqual(code, 0, res)
        self.assertEqual(res['status'], 'landed')
        self.assertEqual({m['branch'] for m in res['merged']}, {'ok-a', 'ok-b'})
        self.assertEqual([d['branch'] for d in res['deferred_gate_failures']], ['poison'])
        self.assertTrue((self.root / 'oka.txt').is_file())
        self.assertTrue((self.root / 'okb.txt').is_file())
        self.assertFalse((self.root / 'poison.txt').exists())

    def test_board_waiting_card_parsing_and_ingestion_respects_held_head(self) -> None:
        sha1 = self._make_branch('w-branch-1', {'w1.txt': 'w1\n'}, 'w1')
        # Advance w-branch-1 past pinned sha1 to verify pinned SHA takes precedence
        _git(self.root, 'checkout', '-q', 'w-branch-1')
        (self.root / 'w1_extra.txt').write_text('extra\n', encoding='utf-8')
        _git(self.root, 'add', 'w1_extra.txt')
        _git(self.root, 'commit', '-q', '-m', 'advance beyond pin')
        _git(self.root, 'checkout', '-q', 'main')

        sha2 = self._make_branch('w-branch-2', {'w2.txt': 'w2\n'}, 'w2')
        _git(self.root, 'update-ref', 'refs/salvage/w2-test', sha2)

        cards = {
            '_process/board/queue/20261206T000001Z-W1.md': (
                f'---\nitem: W1\nstate: waiting\n---\n`W1` (`w-branch-1` @ `{sha1}`, strictly local).\n'
            ),
            '_process/board/queue/20261206T000002Z-W2.md': (
                f'---\nitem: W2\nstate: waiting\n---\n`W2` passed on branch `w-branch-2` (`commit: {sha2}`, `salvage: refs/salvage/w2-test`).\n'
            ),
            '_process/board/queue/20261206T000003Z-BADTXT.md': (
                '---\nitem: BADTXT\nstate: waiting\n---\nUnparseable prose-only waiting note.\n'
            ),
            '_process/board/queue/20261206T000004Z-HEAD.md': (
                '---\nitem: HC-TEST\nstate: head\n---\nActive head.\n'
            ),
        }
        for rel, body in cards.items():
            p = self.root / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(body, encoding='utf-8')
        _git(self.root, 'add', '_process/board')
        _git(self.root, 'commit', '-q', '-m', 'add board waiting and head cards')

        st = merge_train.status(here=self.root)
        by_item = {w['item']: w for w in st['board_queue']['waiting']}
        self.assertTrue(by_item['W1']['parseable'])
        self.assertEqual(by_item['W1']['resolved_sha'], sha1)
        self.assertTrue(by_item['W1']['branch_head_differs'])
        self.assertTrue(by_item['W2']['parseable'])
        self.assertEqual(by_item['W2']['resolved_sha'], sha2)
        self.assertFalse(by_item['BADTXT']['parseable'])

        # Held head must block normal landing
        blocked_code, blocked_res = merge_train.run_train(
            here=self.root,
            from_queue=True,
            include_board_waiting=True,
            train_id='T-HELD',
            allow_headroom_override=True,
        )
        self.assertEqual(blocked_code, 2)
        self.assertEqual(blocked_res['status'], 'board_head_held')

        # Release held head and ingest waiting cards cleanly
        _git(self.root, 'rm', '-q', '_process/board/queue/20261206T000004Z-HEAD.md')
        _git(self.root, 'commit', '-q', '-m', 'release queue head')

        code, res = merge_train.run_train(
            here=self.root,
            from_queue=True,
            include_board_waiting=True,
            train_id='T-WAIT-1',
            allow_headroom_override=True,
        )
        self.assertEqual(code, 0, res)
        self.assertEqual(res['status'], 'landed')
        self.assertTrue((self.root / 'w1.txt').is_file())
        self.assertFalse((self.root / 'w1_extra.txt').exists())
        self.assertTrue((self.root / 'w2.txt').is_file())
        self.assertEqual([u['item'] for u in res['unparsed_waiting_cards']], ['BADTXT'])
        self.assertIn('state: landed', (self.root / '_process/board/queue/20261206T000001Z-W1.md').read_text(encoding='utf-8'))
        self.assertIn('state: landed', (self.root / '_process/board/queue/20261206T000002Z-W2.md').read_text(encoding='utf-8'))

    def test_reduce_only_preconverges_into_output_branch_without_touching_main_or_tickets(self) -> None:
        self._make_branch('red-a', {'ra.txt': 'ok\n'}, 'ra')
        bad_sha = self._make_branch('red-bad', {'bad.txt': 'fail\n'}, 'rbad')
        self._make_branch('red-b', {'rb.txt': 'ok\n'}, 'rb')

        gate_stub = self.root / 'tools/research/gate.py'
        gate_stub.parent.mkdir(parents=True, exist_ok=True)
        gate_stub.write_text(
            'import json, pathlib, sys\n'
            'if sys.argv[1] == "plan":\n'
            '    print(json.dumps({"selected": {}, "before_the_gate": []}))\n'
            'elif sys.argv[1] == "run":\n'
            '    if pathlib.Path("bad.txt").exists():\n'
            f'        print(json.dumps({{"failed": ["stub"], "results": {{"stub": {{"status": "failed", "landings": [{bad_sha!r}]}}}}}}))\n'
            '        sys.exit(1)\n'
            '    print(json.dumps({"failed": [], "results": {"stub": {"status": "passed"}}}))\n',
            encoding='utf-8',
        )
        head_card = self.root / '_process/board/queue/20261206T000005Z-HEAD.md'
        head_card.parent.mkdir(parents=True, exist_ok=True)
        head_card.write_text('---\nitem: H1\nstate: head\n---\nHeld.\n', encoding='utf-8')
        _git(self.root, 'add', 'tools/research/gate.py', '_process/board')
        _git(self.root, 'commit', '-q', '-m', 'add gate stub and held head')
        main_before = _git(self.root, 'rev-parse', 'main')

        merge_train.enqueue('red-a', here=self.root, row='RA')
        merge_train.enqueue('red-bad', here=self.root, row='RBAD')
        merge_train.enqueue('red-b', here=self.root, row='RB')

        code, res = merge_train.run_train(
            here=self.root,
            from_queue=True,
            reduce_only=True,
            output_branch='reduce/preview',
            train_id='T-REDUCE-1',
            allow_headroom_override=True,
        )
        self.assertEqual(code, 0, res)
        self.assertEqual(res['status'], 'reduced')
        self.assertEqual({m['branch'] for m in res['merged']}, {'red-a', 'red-b'})
        self.assertEqual([d['branch'] for d in res['deferred_gate_failures']], ['red-bad'])
        # Main and dropbox tickets must remain completely untouched
        self.assertEqual(_git(self.root, 'rev-parse', 'main'), main_before)
        self.assertEqual(merge_train.status(here=self.root)['pending_count'], 3)
        out_sha = _git(self.root, 'rev-parse', '--verify', 'reduce/preview')
        self.assertTrue(out_sha.startswith(res['reduce_head']))

    def test_micro_batch_dispatch_policy_and_main_sync_hotspot_autoresolve(self) -> None:
        self.assertFalse(merge_train._should_dispatch_batch(0, 0.0, 200.0, batch_size=3, batch_wait=120))
        self.assertFalse(merge_train._should_dispatch_batch(2, 100.0, 150.0, batch_size=3, batch_wait=120))
        self.assertTrue(merge_train._should_dispatch_batch(3, 100.0, 101.0, batch_size=3, batch_wait=120))
        self.assertTrue(merge_train._should_dispatch_batch(1, 100.0, 225.0, batch_size=3, batch_wait=120))

        self._make_branch('feat-idx', {'sources/README.md': '# branch idx\n', 'payload.txt': 'p\n'}, 'branch idx')
        gate_stub = self.root / 'tools/research/gate.py'
        gate_stub.parent.mkdir(parents=True, exist_ok=True)
        marker = self.root / '.git/sync_hotspot_once'
        gate_stub.write_text(
            'import json, pathlib, subprocess, sys\n'
            'cmd = sys.argv[1]\n'
            'if cmd == "plan":\n'
            '    print(json.dumps({"selected": {}, "before_the_gate": []}))\n'
            'elif cmd == "run":\n'
            f'    m = pathlib.Path({str(marker)!r})\n'
            f'    main_repo = pathlib.Path({str(self.root)!r})\n'
            '    if not m.exists():\n'
            '        m.write_text("1")\n'
            '        s = main_repo / "sources/README.md"\n'
            '        s.parent.mkdir(parents=True, exist_ok=True)\n'
            '        s.write_text("# concurrent main idx\\n")\n'
            '        subprocess.run(["git", "add", "sources/README.md"], cwd=main_repo, check=True)\n'
            '        subprocess.run(["git", "commit", "-q", "-m", "concurrent hotspot move"], cwd=main_repo, check=True)\n'
            '    print(json.dumps({"failed": [], "results": {"stub": {"status": "passed"}}}))\n',
            encoding='utf-8',
        )
        _git(self.root, 'add', 'tools/research/gate.py')
        _git(self.root, 'commit', '-q', '-m', 'add hotspot retry gate stub')

        code, res = merge_train.run_train(
            ['feat-idx'],
            here=self.root,
            train_id='T-HOTRETRY-1',
            allow_headroom_override=True,
        )
        self.assertEqual(code, 0, res)
        self.assertEqual(res['status'], 'landed')
        self.assertEqual(res['retries_used'], 1)
        self.assertIn('sources/README.md', res['hotspot_conflicts_resolved'])
        self.assertTrue((self.root / 'payload.txt').is_file())

    def test_enqueue_preflight_advisory_and_strict_clean(self) -> None:
        manifest = self.root / '_process/architecture/generated-manifest.json'
        manifest.parent.mkdir(parents=True, exist_ok=True)
        manifest.write_text(
            json.dumps({'schema_version': 1, 'files': {'RESULTS.md': 'abc'}}),
            encoding='utf-8',
        )
        catalog = self.root / 'papers/CATALOG.json'
        catalog.parent.mkdir(parents=True, exist_ok=True)
        catalog.write_text(
            json.dumps({
                'papers': [
                    {'id': 'paper22', 'series_number': 22, 'directory': 'papers/old-paper'},
                ]
            }),
            encoding='utf-8',
        )
        _git(self.root, 'add', '_process/architecture/generated-manifest.json', 'papers/CATALOG.json')
        _git(self.root, 'commit', '-q', '-m', 'seed manifest and catalog')

        self._make_branch(
            'feat-dirty-paper',
            {
                'RESULTS.md': '# regenerated\n',
                'papers/new-paper/paper.json': '{"title": "New"}\n',
                'theories/topic.md': (
                    'See [Paper 31](../../papers/new-paper/paper-en.md) and '
                    '[Paper 22](../../papers/old-paper/paper-en.md).\n'
                ),
            },
            'dirty rendered and hardcoded paper label',
        )

        strict_res = merge_train.enqueue('feat-dirty-paper', here=self.root, row='NP1', strict_clean=True)
        self.assertFalse(strict_res['enqueued'])
        self.assertEqual(strict_res['status'], 'preflight_failed')
        self.assertEqual(merge_train.status(here=self.root)['pending_count'], 0)

        res = merge_train.enqueue('feat-dirty-paper', here=self.root, row='NP1')
        self.assertTrue(res['enqueued'])
        pf = res['preflight']
        self.assertFalse(pf['clean'])
        self.assertEqual(pf['rendered_files_touched'], ['RESULTS.md'])
        self.assertEqual(len(pf['new_paper_label_warnings']), 1)
        self.assertEqual(pf['new_paper_label_warnings'][0]['slug'], 'new-paper')
        self.assertEqual(pf['new_paper_label_warnings'][0]['file'], 'theories/topic.md')

    def test_status_batch_analysis_detects_overlaps_and_order_collisions(self) -> None:
        self._make_branch(
            'feat-o1',
            {
                'shared_mod.py': 'x = 1\n',
                '_process/board/rows/O1.md': '---\nitem: O1\norder: 350\n---\n| O1 |\n',
            },
            'o1',
        )
        self._make_branch(
            'feat-o2',
            {
                'shared_mod.py': 'y = 2\n',
                '_process/board/rows/O2.md': '---\nitem: O2\norder: 350\n---\n| O2 |\n',
            },
            'o2',
        )
        self._make_branch('feat-clean-3', {'isolated.py': 'z = 3\n'}, 'clean3')

        main_before = _git(self.root, 'rev-parse', 'main')
        merge_train.enqueue('feat-o1', here=self.root, row='O1')
        merge_train.enqueue('feat-o2', here=self.root, row='O2')
        merge_train.enqueue('feat-clean-3', here=self.root, row='C3')

        st = merge_train.status(here=self.root)
        self.assertEqual(_git(self.root, 'rev-parse', 'main'), main_before)
        ba = st['batch_analysis']
        self.assertEqual(ba['file_overlaps_count'], 1)
        self.assertEqual(ba['file_overlaps'][0]['path'], 'shared_mod.py')
        self.assertEqual(len(ba['file_overlaps'][0]['tickets']), 2)
        self.assertEqual(len(ba['order_collisions']), 1)
        self.assertEqual(ba['order_collisions'][0]['order'], 350)
        self.assertEqual(len(ba['order_collisions'][0]['tickets']), 2)

    def test_peers_lists_only_unmerged_active_branches(self) -> None:
        _git(self.root, 'checkout', '-q', '-b', 'merged-done', 'main')
        _git(self.root, 'checkout', '-q', 'main')

        self._make_branch('feat-peer-a', {'tools/research/mod_a.py': 'a = 1\n'}, 'peer a')
        self._make_branch('antigravity/hc-train-1', {'train_only.txt': 't\n'}, 'train branch')
        merge_train.enqueue('feat-peer-a', here=self.root, row='PA')

        res_default = merge_train.peers(here=self.root)
        self.assertEqual(res_default['total_unmerged'], 1)
        self.assertEqual(len(res_default['peers']), 1)
        peer = res_default['peers'][0]
        self.assertEqual(peer['branch'], 'feat-peer-a')
        self.assertEqual(peer['ahead_of_base'], 1)
        self.assertTrue(peer['in_pending_queue'])
        self.assertIn('tools/research', peer['top_paths'])

        res_with_trains = merge_train.peers(here=self.root, include_trains=True)
        self.assertEqual(res_with_trains['total_unmerged'], 2)
        self.assertEqual(
            {p['branch'] for p in res_with_trains['peers']},
            {'feat-peer-a', 'antigravity/hc-train-1'},
        )

    def test_hc1_active_guard_blocks_concurrent_run_and_allows_override(self) -> None:
        hc1_wt = self.root / '.claude/worktrees/hc-train-1'
        hc1_wt.parent.mkdir(parents=True, exist_ok=True)
        _git(self.root, 'worktree', 'add', '-q', '-b', 'antigravity/hc-train-999-20261208', str(hc1_wt), 'main')
        (hc1_wt / 'hc1_progress.txt').write_text('in progress\n', encoding='utf-8')
        _git(hc1_wt, 'add', 'hc1_progress.txt')
        _git(hc1_wt, 'commit', '-q', '-m', 'hc1 active commit')

        self._make_branch('feat-normal', {'normal.txt': 'ok\n'}, 'normal payload')
        main_before = _git(self.root, 'rev-parse', 'main')

        st = merge_train.status(here=self.root)
        self.assertEqual(len(st['hc1_active_trains']), 1)
        self.assertEqual(st['hc1_active_trains'][0]['branch'], 'antigravity/hc-train-999-20261208')
        self.assertEqual(st['hc1_active_trains'][0]['ahead_of_main'], 1)

        blocked_code, blocked_res = merge_train.run_train(
            ['feat-normal'],
            here=self.root,
            train_id='T-HC1-GUARD',
            allow_headroom_override=True,
        )
        self.assertEqual(blocked_code, 2)
        self.assertEqual(blocked_res['status'], 'hc1_active')
        self.assertEqual(_git(self.root, 'rev-parse', 'main'), main_before)

        ok_code, ok_res = merge_train.run_train(
            ['feat-normal'],
            here=self.root,
            train_id='T-HC1-OVERRIDE',
            allow_headroom_override=True,
            ignore_hc1_active=True,
        )
        self.assertEqual(ok_code, 0, ok_res)
        self.assertEqual(ok_res['status'], 'landed')
        self.assertTrue((self.root / 'normal.txt').is_file())

    def test_resolve_conversation_owner_walks_child_to_root_and_persists_on_ticket(self) -> None:
        conv_map = {
            'child-1': {
                'id': 'child-1',
                'metadata': {
                    'parentConversationId': 'root-1',
                    'rootConversationId': 'root-1',
                },
                'annotations': {},
                'state': {},
            },
            'root-1': {
                'id': 'root-1',
                'metadata': {'rootConversationId': 'root-1'},
                'annotations': {'title': 'Main Session'},
                'state': {'summary': 'Fallback summary'},
            },
        }
        owner = merge_train.resolve_conversation_owner('child-1', fetcher=conv_map.get)
        self.assertEqual(owner['conversation_id'], 'child-1')
        self.assertEqual(owner['root_conversation_id'], 'root-1')
        self.assertTrue(owner['is_child_session'])
        self.assertEqual(owner['parent_conversation_id'], 'root-1')
        self.assertEqual(owner['root_title'], 'Main Session')
        self.assertEqual(owner['root_link'], '[Main Session](conversation://root-1)')

        # Graceful fallback when fetcher fails or returns None, and empty when ID missing
        def _boom(_cid: str) -> dict | None:
            raise RuntimeError('ls offline')

        orphan = merge_train.resolve_conversation_owner('orphan-1', fetcher=_boom)
        self.assertEqual(orphan['root_conversation_id'], 'orphan-1')
        self.assertFalse(orphan['is_child_session'])
        self.assertEqual(merge_train.resolve_conversation_owner('', env={}), {})

        # Verify enqueue persists root_conversation_id & owner_conversation onto ticket JSON
        self._make_branch('feat-owned', {'owned.txt': 'ok\n'}, 'owned')
        merge_train._CONVERSATION_OWNER_CACHE.clear()
        with mock.patch.dict(
            os.environ,
            {
                'ANTIGRAVITY_LS_ADDRESS': '127.0.0.1:1',
                'ANTIGRAVITY_CSRF_TOKEN': 'tok',
                'ANTIGRAVITY_CONVERSATION_ID': 'child-1',
            },
            clear=False,
        ), mock.patch.object(
            merge_train,
            '_fetch_conversation_ls',
            side_effect=lambda _addr, _csrf, cid, timeout=2.0: conv_map.get(cid),
        ):
            eq_res = merge_train.enqueue('feat-owned', here=self.root, row='OWN1')

        self.assertTrue(eq_res['enqueued'])
        ticket_data = json.loads(Path(eq_res['ticket_file']).read_text(encoding='utf-8'))
        self.assertEqual(ticket_data['root_conversation_id'], 'root-1')
        self.assertEqual(ticket_data['owner_conversation']['root_link'], '[Main Session](conversation://root-1)')
        merge_train._CONVERSATION_OWNER_CACHE.clear()

    def test_preflight_and_strict_enqueue_catch_anti_drift_violations(self) -> None:
        lean_rel = 'experiments/integrated-correction/general-framework/generative-basis/lean/demo-pkg/Demo.lean'
        bad_src = (
            'namespace Demo\n'
            'theorem bad_prem (_hUnused : True) : True := trivial\n'
            'theorem bad_conj (a b c d : Prop) (ha : a) (hb : b) (hc : c) (hd : d) :\n'
            '    a ∧ b ∧ c ∧ d :=\n'
            '  ⟨ha, hb, hc, hd⟩\n'
            'end Demo\n'
        )
        self._make_branch('feat-bad-lean', {lean_rel: bad_src}, 'bad lean gates')
        pf_bad = merge_train.preflight_branch('feat-bad-lean', here=self.root)
        self.assertFalse(pf_bad['clean'])
        gates = {v['gate'] for v in pf_bad['anti_drift_violations']}
        self.assertEqual(gates, {'gate2_unused_premise', 'gate3b_tuple_conjunction'})

        strict_fail = merge_train.enqueue('feat-bad-lean', here=self.root, row='BL1', strict_clean=True)
        self.assertFalse(strict_fail['enqueued'])
        self.assertEqual(strict_fail['status'], 'preflight_failed')

        good_src = (
            'namespace Demo\n'
            'theorem good_prem : True := trivial\n'
            'theorem good_conj (a b c d : Prop) (ha : a) (hb : b) (hc : c) (hd : d) :\n'
            '    a ∧ b ∧ c ∧ d := by\n'
            '  have h1 : a ∧ b := ⟨ha, hb⟩\n'
            '  exact ⟨h1.1, h1.2, hc, hd⟩\n'
            'end Demo\n'
        )
        self._make_branch('feat-good-lean', {lean_rel: good_src}, 'good lean gates')
        pf_good = merge_train.preflight_branch('feat-good-lean', here=self.root)
        self.assertTrue(pf_good['clean'])
        self.assertEqual(pf_good['anti_drift_violations'], [])
        strict_ok = merge_train.enqueue('feat-good-lean', here=self.root, row='GL1', strict_clean=True)
        self.assertTrue(strict_ok['enqueued'])


if __name__ == '__main__':
    unittest.main()
