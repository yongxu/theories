"""Tests for `wen/bridge/seed_bridge.py` and `wen/referee-py/wen_witness_replay.py`.

Pure Python 3.11+ stdlib (`-B -O`-safe: ZERO bare ``assert``, ZERO ``float``
literals, ZERO local home paths, ZERO banned story keywords).
"""
from __future__ import annotations

import ast
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from types import ModuleType, SimpleNamespace
import unittest
from unittest.mock import patch

_SELF_PATH: Path = Path(__file__).resolve()
_WEN_ROOT: Path = _SELF_PATH.parents[1]
_REPO_ROOT: Path = _SELF_PATH.parents[2]
_BRIDGE_PATH: Path = _WEN_ROOT / "bridge" / "seed_bridge.py"
_REPLAYER_PATH: Path = _WEN_ROOT / "referee-py" / "wen_witness_replay.py"
_HOME_PREFIX: str = "/" + "Users" + "/"
_BANNED_WORDS: tuple[str, ...] = (
    "\u821f", "\u8231", "\u706f\u6cb9", "\u5b98\u7c3f", "\u4e09\u4ead", "\u6668\u949f",
    "\u84ec\u8349", "\u5d16\u677e", "\u9676\u7897", "\u6728\u74e2", "\u77f3\u96d5\u9e1f",
    "\u53e4\u677e", "\u98de\u9e1f", "\u6298\u7ffc\u9e1f", "\u5747\u503c\u63a9\u76d6",
    "\u83ab\u6bd4\u4e4c\u65af", "\u626d\u66f2\u56fe\u518c", "\u9e21\u9e23",
    "\u65e5\u51fa", "\u5b88\u682a", "\u4f01\u9e45", "\u94c1\u7d22",
)


def _load_module(name: str, path: Path) -> ModuleType:
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise ImportError(f"Cannot load {name} from {path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


seed_bridge = _load_module("wen_seed_bridge", _BRIDGE_PATH)
wen_witness_replay = _load_module("wen_witness_replay", _REPLAYER_PATH)
verify_witness = wen_witness_replay.verify_witness


class StaticHygieneTests(unittest.TestCase):
    """Verify LOC caps, -B -O safety, zero floats, and zero story words."""

    def _check_python_file(self, path: Path, max_loc: int) -> None:
        src = path.read_text(encoding="utf-8")
        lines = src.splitlines()
        self.assertLess(len(lines), max_loc, f"{path.name} has {len(lines)} lines (limit < {max_loc})")
        self.assertNotIn(_HOME_PREFIX, src)
        for word in _BANNED_WORDS:
            self.assertNotIn(word, src, f"Banned word in {path.name}")
        tree = ast.parse(src, filename=str(path))
        for node in ast.walk(tree):
            self.assertNotIsInstance(node, ast.Assert, f"Bare assert forbidden in {path.name}")
            if isinstance(node, ast.Constant):
                self.assertNotIsInstance(node.value, float, f"Float literal forbidden in {path.name}")

    def test_bridge_and_replayer_hygiene(self) -> None:
        self._check_python_file(_BRIDGE_PATH, 250)
        self._check_python_file(_REPLAYER_PATH, 200)
        self._check_python_file(_SELF_PATH, 400)


class WitnessReplayerTests(unittest.TestCase):
    """Positive and negative tamper tests for independent 0-TCB witness replay."""

    def test_finite_countermodel_valid_and_tampered(self) -> None:
        valid = {
            "kind": "finite_countermodel",
            "model": {
                "domain": [0, 1],
                "functions": {"h": {"0": 0, "1": 0}},
                "predicates": {},
            },
            "premises": [
                {"op": "eq", "left": {"op": "app", "name": "h", "args": [0]}, "right": {"op": "app", "name": "h", "args": [1]}},
            ],
            "claim": {"op": "eq", "left": 0, "right": 1},
        }
        res = verify_witness(valid)
        self.assertTrue(res.ok, res.reason)
        self.assertEqual(res.kind, "finite_countermodel")

        # Tamper claim to be True (0 == 0) -> must reject!
        tampered_claim = {**valid, "claim": {"op": "eq", "left": 0, "right": 0}, "valid": True}
        self.assertFalse(verify_witness(tampered_claim).ok)

        # Tamper premise to be False -> must reject!
        tampered_prem = {**valid, "premises": [{"op": "eq", "left": 0, "right": 1}], "valid": True}
        self.assertFalse(verify_witness(tampered_prem).ok)

        # Missing premises/claim with forged flag -> must reject!
        self.assertFalse(verify_witness({"kind": "finite_countermodel", "valid": True}).ok)

        # Out-of-domain function image & bool-into-int smuggling -> must reject!
        oob_fn = {**valid, "model": {**valid["model"], "functions": {"h": {"0": 0, "1": 99}}}, "valid": True}
        self.assertFalse(verify_witness(oob_fn).ok)
        bool_fn = {**valid, "model": {**valid["model"], "functions": {"h": {"0": 0, "1": True}}}, "valid": True}
        self.assertFalse(verify_witness(bool_fn).ok)

    def test_yun_split_pair_valid_and_tampered(self) -> None:
        valid = {
            "kind": "yun_split_pair",
            "pair": ["u1", "u2"],
            "proj_map": {"u1": "c0", "u2": "c0"},
            "prop_map": {"u1": True, "u2": False},
        }
        res = verify_witness(valid)
        self.assertTrue(res.ok, res.reason)

        # Tamper proj so u1 and u2 differ, even with forged view_agree=True -> must reject!
        bad_proj = {**valid, "proj_map": {"u1": "c0", "u2": "c1"}, "view_agree": True}
        self.assertFalse(verify_witness(bad_proj).ok)

        # Tamper prop so both agree -> must reject!
        bad_prop = {**valid, "prop_map": {"u1": True, "u2": True}}
        self.assertFalse(verify_witness(bad_prop).ok)

    def test_farkas_rat_valid_and_tampered(self) -> None:
        # System: x <= 1, -x <= -3 -> lambda=[1, 1] -> lambda^T A = [0], lambda^T b = -2 < 0
        valid_eq = {
            "kind": "farkas_rat",
            "lambda": [[1, 1], [1, 1]],
            "A": [[[1, 1]], [[-1, 1]]],
            "b": [[1, 1], [-3, 1]],
            "scale_kind": "Nat",
            "r0": [5, 1],
            "floor": [2, 1],
            "delta": [1, 1],
            "t_star": 4,
        }
        res = verify_witness(valid_eq)
        self.assertTrue(res.ok, res.reason)

        # Inequality form (lambda^T A <= 0, lambda^T b < 0)
        valid_le = {
            "kind": "farkas_rat",
            "form": "le",
            "lambda": ["1/2", "1"],
            "A": [["-2", "0"], ["0", "-1"]],
            "b": ["-1", "-1"],
        }
        self.assertTrue(verify_witness(valid_le).ok)

        # Negative multiplier -> reject!
        self.assertFalse(verify_witness({**valid_eq, "lambda": [[-1, 1], [1, 1]]}).ok)
        # Non-zero lambda^T A in eq form -> reject!
        self.assertFalse(verify_witness({**valid_eq, "lambda": [[2, 1], [1, 1]]}).ok)
        # Non-negative lambda^T b -> reject!
        self.assertFalse(verify_witness({**valid_eq, "b": [[3, 1], [-3, 1]]}).ok)
        # Insufficient Nat exhaustion step -> reject!
        self.assertFalse(verify_witness({**valid_eq, "t_star": 2}).ok)
        # Non-integer Nat reserve -> reject!
        self.assertFalse(verify_witness({**valid_eq, "r0": [5, 2]}).ok)

    def test_holonomy_cycle_valid_and_tampered(self) -> None:
        twisted = {
            "kind": "holonomy_cycle",
            "edges": [
                {"src": "p0", "dst": "p1", "perm": [0, 1]},
                {"src": "p1", "dst": "p2", "perm": [0, 1]},
                {"src": "p2", "dst": "p0", "perm": [1, 0]},
            ],
        }
        self.assertTrue(verify_witness(twisted).ok)

        # Trivial identity cycle -> reject!
        flat = {
            "kind": "holonomy_cycle",
            "edges": [
                {"src": "p0", "dst": "p1", "perm": [0, 1]},
                {"src": "p1", "dst": "p2", "perm": [1, 0]},
                {"src": "p2", "dst": "p0", "perm": [1, 0]},
            ],
        }
        self.assertFalse(verify_witness(flat).ok)

        # Broken non-closed cycle -> reject!
        broken = {
            "kind": "holonomy_cycle",
            "edges": [
                {"src": "p0", "dst": "p1", "perm": [0, 1]},
                {"src": "p2", "dst": "p0", "perm": [1, 0]},
            ],
        }
        self.assertFalse(verify_witness(broken).ok)

    def test_horizon_shift_and_ambient_sidechannel(self) -> None:
        self.assertTrue(verify_witness({"kind": "horizon_shift", "simulate_shift": True, "guard_preserved": False}).ok)
        self.assertFalse(verify_witness({"kind": "horizon_shift", "simulate_shift": True, "guard_preserved": True}).ok)
        self.assertTrue(verify_witness({"kind": "ambient_sidechannel", "drains": [[1, 1], [2, 1]], "inflows": [[2, 1]]}).ok)
        self.assertFalse(verify_witness({"kind": "ambient_sidechannel", "drains": [[1, 1]], "inflows": [[2, 1]]}).ok)

    def test_cli_subprocess_entrypoint(self) -> None:
        payload = json.dumps({"kind": "holonomy_cycle", "group": "Z2", "edges": [0, 0, 1]})
        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(_REPLAYER_PATH)],
            cwd=_REPO_ROOT,
            input=payload,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertTrue(json.loads(proc.stdout)["ok"])


class SeedBridgeTests(unittest.TestCase):
    """Tests for `seed_bridge.py` encoding, fail-closed checks, and op routing."""

    def test_rejects_floats_and_nonfinite_json(self) -> None:
        with self.assertRaises(ValueError):
            seed_bridge.encode_payload_no_floats({"bad": float("1.5")})
        with self.assertRaises(ValueError):
            seed_bridge.decode_response_exact(b'{"x": NaN}')

    def test_missing_wasm_raises_clean_error(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            missing = Path(tmp) / "absent.wasm"
            with self.assertRaises(seed_bridge.SeedWasmMissingError):
                seed_bridge.resolve_seed_wasm_path(missing)

    def test_mocked_ops_0_1_2_4_6_7_8_9(self) -> None:
        calls: list[tuple[int, dict]] = []

        def fake_run(cmd, *, input, capture_output, check, timeout):  # type: ignore[no-untyped-def]
            op = int(cmd[-1])
            req = json.loads(input.decode("utf-8")) if input else {}
            calls.append((op, req))
            return SimpleNamespace(returncode=0, stdout=json.dumps({"op": op, "ok": True}).encode("utf-8"), stderr=b"")

        with tempfile.NamedTemporaryFile(suffix=".wasm") as fake_wasm:
            with patch.object(seed_bridge.subprocess, "run", side_effect=fake_run):
                self.assertEqual(seed_bridge.manifest(wasm_path=fake_wasm.name)["op"], 0)
                self.assertEqual(seed_bridge.eval_wen("A", wasm_path=fake_wasm.name)["op"], 1)
                self.assertEqual(seed_bridge.eval_draft_bridge("B", wasm_path=fake_wasm.name)["op"], 2)
                self.assertEqual(seed_bridge.eval_analogy("A", "B", wasm_path=fake_wasm.name)["op"], 4)
                self.assertEqual(seed_bridge.eval_seed({"nodes": []}, wasm_path=fake_wasm.name)["op"], 6)
                self.assertEqual(seed_bridge.verify_clean_s1("A", wasm_path=fake_wasm.name)["op"], 7)
                self.assertEqual(seed_bridge.step_trace("A", wasm_path=fake_wasm.name)["op"], 8)
                self.assertEqual(seed_bridge.unfold_glyph("G", target_rank=0, wasm_path=fake_wasm.name)["op"], 9)

        self.assertEqual([op for op, _ in calls], [0, 1, 2, 4, 6, 7, 8, 9])


def _seed_wasm_exists() -> bool:
    try:
        seed_bridge.resolve_seed_wasm_path()
        return True
    except seed_bridge.SeedWasmMissingError:
        return False


@unittest.skipUnless(_seed_wasm_exists(), "daoli_seed_wasm.wasm not yet built")
class LiveSeedWasmTests(unittest.TestCase):
    """Live subprocess integration checks when `daoli_seed_wasm.wasm` is present."""

    def test_live_manifest_eval_trace_unfold(self) -> None:
        info = seed_bridge.manifest()
        self.assertIsInstance(info, dict)
        res = seed_bridge.eval_wen("\u6b62\u6208\u4e3a\u6b66\u3002")
        self.assertIsInstance(res, dict)
        trace = seed_bridge.step_trace("\u6b62\u6208\u4e3a\u6b66\u3002")
        self.assertIsInstance(trace, dict)
        dag = seed_bridge.unfold_glyph("\u6b66", target_rank=0)
        self.assertIsInstance(dag, dict)


if __name__ == "__main__":
    unittest.main()
