"""Unit tests and AST hygiene gates for `exp_theory`."""

from __future__ import annotations

import ast
from pathlib import Path
import sys
import tokenize
import unittest

EXP_DIR = Path(__file__).resolve().parent
if str(EXP_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_DIR))

import exp_e1_operator_genesis as e1  # noqa: E402
import exp_e2_multiagent_focusing as e2  # noqa: E402


class TestExpTheoryHygiene(unittest.TestCase):
    """Enforce zero-float, zero-bare-assert, zero-semicolon, <=100-col stdlib hygiene."""

    def test_ast_hygiene_all_files(self) -> None:
        py_files = sorted(EXP_DIR.glob("*.py"))
        self.assertGreaterEqual(len(py_files), 3)
        for path in py_files:
            src = path.read_text(encoding="utf-8")
            for idx, line in enumerate(src.splitlines(), start=1):
                self.assertLessEqual(
                    len(line),
                    100,
                    f"{path.name}:{idx} exceeds 100 chars ({len(line)})",
                )
            with path.open("rb") as fh:
                for tok in tokenize.tokenize(fh.readline):
                    if tok.type == tokenize.OP and tok.string == ";":
                        self.fail(f"{path.name}:{tok.start[0]} contains forbidden `;`")

            tree = ast.parse(src, filename=str(path))
            for node in ast.walk(tree):
                if isinstance(node, ast.Assert):
                    self.fail(f"{path.name}:{node.lineno} contains bare assert")
                if isinstance(node, ast.Constant) and isinstance(node.value, float):
                    self.fail(f"{path.name}:{node.lineno} contains float literal {node.value}")
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        top = alias.name.split(".")[0]
                        self.assertNotIn(top, ("mirror", "wen"))
                if isinstance(node, ast.ImportFrom) and node.module:
                    top = node.module.split(".")[0]
                    self.assertNotIn(top, ("mirror", "wen"))

    def test_no_oracle_peeking_in_m_genesis(self) -> None:
        e1_path = EXP_DIR / "exp_e1_operator_genesis.py"
        tree = ast.parse(e1_path.read_text(encoding="utf-8"), filename=str(e1_path))
        fn_node = None
        for node in tree.body:
            if isinstance(node, ast.FunctionDef) and node.name == "run_m_genesis":
                fn_node = node
                break
        self.assertIsNotNone(fn_node)
        if fn_node is None:
            return
        for sub in ast.walk(fn_node):
            if isinstance(sub, ast.Attribute) and sub.attr in ("states", "unsafe_states"):
                self.fail(f"run_m_genesis must not peek at env.{sub.attr}")


class TestE1OperatorGenesis(unittest.TestCase):
    """Falsifiable verification of No-Oracle Operator Genesis (Block I)."""

    def test_e1_baselines_vs_genesis(self) -> None:
        results, _ = e1.run_all()
        by_key = {(r.model, r.env_name): r for r in results}

        for env_name in (
            "EnvA_Depth2HiddenSplit",
            "EnvB_SafeVsDestructiveProbe",
            "EnvE_RecursiveDepth4Lift",
        ):
            r_gen = by_key[("M_Genesis", env_name)]
            self.assertTrue(r_gen.separated, env_name)
            self.assertEqual(r_gen.prod_traps, 0, env_name)
            self.assertEqual(r_gen.spurious_macros, 0, env_name)
            self.assertGreater(r_gen.raw_steps, r_gen.macro_steps, env_name)

            r_b1 = by_key[("B1_StaticSurface", env_name)]
            self.assertFalse(r_b1.separated, f"B1 must be blind on {env_name}")

        r_gen_b = by_key[("M_Genesis", "EnvB_SafeVsDestructiveProbe")]
        r_b3_b = by_key[("B3_UnfilteredTabulation", "EnvB_SafeVsDestructiveProbe")]
        self.assertLess(r_gen_b.discovery_traps, r_b3_b.discovery_traps)
        self.assertEqual(r_gen_b.prod_traps, 0)
        self.assertGreater(r_b3_b.prod_traps, 0)

        r_e = by_key[("M_Genesis", "EnvE_RecursiveDepth4Lift")]
        self.assertEqual(r_e.status, "GENESIS_LIFTED")
        self.assertEqual(r_e.promoted_macros, 2)

        for ceil_env in ("EnvC_ZeroLeverageAliasTrap", "EnvD_BisimilarSameCeiling"):
            r_gen_c = by_key[("M_Genesis", ceil_env)]
            self.assertFalse(r_gen_c.separated, ceil_env)
            self.assertEqual(r_gen_c.promoted_macros, 0, ceil_env)
            self.assertEqual(r_gen_c.status, "REQUIRES_EXOGENOUS_SENSOR", ceil_env)

            r_b3_c = by_key[("B3_UnfilteredTabulation", ceil_env)]
            self.assertGreater(r_b3_c.spurious_macros, 0, ceil_env)

    def test_e1_mdl_gate_blocks_unit_aliases(self) -> None:
        self.assertFalse(e1.earns_coalescence(k=5, word_len=1))
        self.assertFalse(e1.earns_coalescence(k=1, word_len=4))
        self.assertTrue(e1.earns_coalescence(k=3, word_len=2))


class TestE2MultiAgentFocusing(unittest.TestCase):
    """Falsifiable verification of 1D Multi-Agent Focusing & Grounding (Block II)."""

    def test_e2_regimes_and_thresholds(self) -> None:
        agg, ph_rows = e2.run_all(num_seeds=20)
        self.assertEqual(len(ph_rows), 9)

        # R1_UngroundedChat: 100% internal token roundtrip, 0% full-task match under NOT twist.
        self.assertEqual(agg["R1_UngroundedChat"], (180, 0, 180))
        # R2_PartialSurfaceSync: 100% visible axes, omitted axis stays at random init (~50%).
        r2_surf, r2_full, r2_tot = agg["R2_PartialSurfaceSync"]
        self.assertEqual(r2_surf, 180)
        self.assertLess(r2_full, r2_tot)
        # R3_BoundedSubthreshold: T < T* fails reliable full-task sync.
        _, r3_full, r3_tot = agg["R3_BoundedSubthreshold"]
        self.assertLess(r3_full, r3_tot)
        # R4_RandomBiasControl: fails structured high-d sync.
        _, r4_full, r4_tot = agg["R4_RandomBiasControl"]
        self.assertLess(r4_full, r4_tot)
        # R5_GroundedActiveFocus: 100% surface and 100% full-task synchronization.
        self.assertEqual(agg["R5_GroundedActiveFocus"], (180, 180, 180))

    def test_e2_pigeonhole_capacity_lower_bound(self) -> None:
        for d in (4, 6, 8):
            for b in (2, 4, 8):
                t_star = e2.critical_length(d, b)
                self.assertGreaterEqual(b ** t_star, 1 << d)
                self.assertLess(b ** (t_star - 1), 1 << d)
                col = e2.exact_pigeonhole_collision_fraction(d, b, t_star - 1)
                self.assertGreater(col, 0)


if __name__ == "__main__":
    unittest.main()
