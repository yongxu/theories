"""Unit tests for 3-way SovereignGovernance parity & `mirror/sovereign_governance.py` API.

Pure Python 3 standard library only.
ZERO bare `assert`, ZERO float literals or `float`, ZERO semicolons, line width <= 100 chars.
"""
from __future__ import annotations

import ast
import io
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import tokenize
import unittest
from unittest.mock import patch

from mirror import lean_obligations as lo
from mirror import sovereign_governance as sg
from wen.scripts import verify_governance_parity as vgp
from mirror.tests.needs_lean import needs_lean

REPO_ROOT = Path(__file__).resolve().parents[2]


def _clean_state(
    *,
    valid_until: int = 1000,
    sunset_duration: int = 2,
    reinvoke_budget: int = 1,
    quorum: int = 1,
) -> sg.GovRuntimeState:
    return sg.GovRuntimeState(
        world_front=sg.WorldNode(availability=sg.Availability.free()),
        pending=(),
        audit_debts=(),
        exec_norm=sg.ExecNormState(suspended_by_brake=False, valid_until=valid_until),
        brake=sg.BrakeState(
            status=sg.BrakeStatus.inactive(),
            sunset_duration=sunset_duration,
            reinvoke_budget=reinvoke_budget,
            quorum=quorum,
        ),
        open_contestations=(),
        obligations=(
            sg.ObligationItem(obl_id=1, semantic_spec_digest=10, deadline=20, discharged=False),
        ),
        clock=0,
        seq=0,
        stage_epoch=0,
    )


class GovernanceParityAndCompatTests(unittest.TestCase):
    def test_lean_obligations_reexports_all_governance_symbols(self) -> None:
        exported = (
            "VALID_AVAILABILITY_KINDS",
            "VALID_ATTEMPT_STAGES",
            "VALID_BRAKE_KINDS",
            "Availability",
            "BrakeStatus",
            "WorldNode",
            "DepEntry",
            "ReceiptToken",
            "PendingAttempt",
            "ExecNormState",
            "BrakeState",
            "ObligationItem",
            "GovRuntimeState",
            "GovAction",
            "GovStepResult",
            "SovereignGovernanceGuard",
            "gov_step",
            "v5_fence_enabled",
            "dep_valid",
            "register_eligible",
            "confirm_eligible",
            "amend_obl_list",
        )
        for name in exported:
            self.assertIs(getattr(lo, name), getattr(sg, name), name)

    def test_backward_compat_dataclass_defaults(self) -> None:
        pa = sg.PendingAttempt(attempt_id=1, stage_epoch=0, stage="locallyQueued", deps=(1,))
        self.assertEqual(pa.fence_seq, 0)
        st = _clean_state()
        self.assertEqual(st.dep_registry, ())
        self.assertEqual(st.used_attempt_ids, ())
        self.assertEqual(st.consumed_receipts, ())

    def test_item_cd_decoupling_registry_and_receipt_replay(self) -> None:
        guard = sg.SovereignGovernanceGuard(_clean_state())
        self.assertTrue(
            guard.step(sg.GovAction("registerDep", dep_id=1, register_auth=True)).accepted
        )
        self.assertEqual(guard.state.clock, 0)
        self.assertEqual(guard.state.seq, 1)

        self.assertTrue(guard.step(sg.GovAction("fenceCommit", attempt_id=10, deps=(1,))).accepted)
        self.assertEqual(guard.state.clock, 0)
        self.assertEqual(guard.state.seq, 2)
        self.assertEqual(guard.state.pending[0].fence_seq, 1)

        self.assertTrue(guard.step(sg.GovAction("dispatchToHost", attempt_id=10)).accepted)
        rcpt = sg.ReceiptToken(
            token_attempt_id=10,
            token_epoch=0,
            token_deps=(1,),
            token_fence_seq=1,
            attested_ok=True,
        )
        self.assertTrue(
            guard.step(
                sg.GovAction("confirmAttempt", attempt_id=10, deps=(1,), receipt=rcpt)
            ).accepted
        )
        self.assertIn(rcpt, guard.state.consumed_receipts)

        # Duplicate attempt_id and receipt replay must reject without state mutation
        snap = guard.state
        r_dup = guard.step(sg.GovAction("fenceCommit", attempt_id=10, deps=(1,)))
        self.assertFalse(r_dup.accepted)
        self.assertEqual(guard.state, snap)

        r_rep = guard.step(
            sg.GovAction("confirmReject", attempt_id=10, deps=(1,), receipt=rcpt)
        )
        self.assertFalse(r_rep.accepted)
        self.assertTrue(r_rep.reject_witness)
        self.assertEqual(guard.state, snap)

        # ClockTick advances clock only
        self.assertTrue(guard.step(sg.GovAction("clockTick")).accepted)
        self.assertEqual(guard.state.clock, 1)
        self.assertEqual(guard.state.seq, 4)

    def test_partial_or_stale_core_build_cannot_mask_a_current_main_build(self) -> None:
        # Reproduce a rebuild with GovExec present but CoAlignment still missing.
        # Even if Lake reports success, never mix artifacts between projects.
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            formal = root / "formal"
            isolated = formal / "core-isolated"
            head = Path("Dao/Alignment/Governance/GovExec")
            dep = Path("Dao/Alignment/Theory/CoAlignment")
            for module in (head, dep):
                (formal / module).parent.mkdir(parents=True)
            (formal / "lean-toolchain").write_text("pinned")
            (formal / head.with_suffix(".lean")).write_text(
                "import Dao.Alignment.Theory.CoAlignment\n"
            )
            (formal / dep.with_suffix(".lean")).write_text("def ready := true\n")

            def build(project: Path) -> Path:
                output = project / ".lake/build"
                lib = output / "lib/lean"
                for module in (head, dep):
                    art = lib / module
                    art.parent.mkdir(parents=True)
                    art.with_suffix(".olean").write_bytes(b"object")
                    art.with_suffix(".olean.hash").write_text("abc")
                    art.with_suffix(".trace").write_text('{"outputs":{"o":["abc.olean"]}}')
                setup = output / "ir" / head.with_suffix(".setup.json")
                setup.parent.mkdir(parents=True)
                imports = {"Dao.Alignment.Theory.CoAlignment": [
                    str(lib / dep.with_suffix(".olean"))
                ]}
                setup.write_text(json.dumps({"name": vgp.GOV_EXEC, "importArts": imports}))
                return lib

            first = build(isolated)
            second = build(formal)
            missing = first / dep.with_suffix(".olean")
            missing.unlink()
            with patch.object(vgp, "ROOT", root), patch.object(vgp.subprocess, "run") as run:
                run.return_value.returncode = 0
                _, env = vgp._find_lean_cmd_and_env()
                self.assertEqual(env["LEAN_PATH"], str(second))
                self.assertEqual(env["ELAN_TOOLCHAIN"], "pinned")
                self.assertIn("--no-build", run.call_args.args[0])
                self.assertIn("--rehash", run.call_args.args[0])
                (second / head.with_suffix(".olean.hash")).write_text("def")
                with self.assertRaisesRegex(RuntimeError, "No current local"):
                    vgp._find_lean_cmd_and_env()
                missing.write_bytes(b"object")
                _, env = vgp._find_lean_cmd_and_env()
                self.assertEqual(env["LEAN_PATH"], str(first))

                # A stale binary must never take the place of missing source.
                (formal / dep.with_suffix(".lean")).unlink()
                with self.assertRaisesRegex(ValueError, "CoAlignment"):
                    vgp._find_lean_cmd_and_env()

    @needs_lean
    def test_three_way_lean_rust_python_differential_parity(self) -> None:
        ok, summary = vgp.run_parity_check()
        self.assertTrue(ok, summary.get("mismatches"))
        self.assertGreaterEqual(int(summary["scenario_count"]), 35)  # type: ignore[arg-type]
        self.assertEqual(summary["mismatch_count"], 0)
        self.assertIn("DE-30", str(summary["de30_note"]))

    def test_ast_hygiene_zero_asserts_zero_floats_zero_semis_and_width(self) -> None:
        float_id = "fl" + "oat"
        strict_targets = (
            REPO_ROOT / "mirror" / "sovereign_governance.py",
            REPO_ROOT / "mirror" / "lean_obligations.py",
            Path(__file__).resolve(),
        )
        for path in strict_targets:
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            bare_asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            float_lits = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and type(n.value).__name__ == float_id
            ]
            float_names = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Name) and n.id == float_id
            ]
            semis = [
                tok.start[0]
                for tok in tokenize.generate_tokens(io.StringIO(src).readline)
                if tok.type == tokenize.OP and tok.string == ";"
            ]
            long_lines = [
                (idx, len(line))
                for idx, line in enumerate(src.splitlines(), start=1)
                if len(line) > 100
            ]
            self.assertEqual(bare_asserts, [], path.name)
            self.assertEqual(float_lits, [], path.name)
            self.assertEqual(float_names, [], path.name)
            self.assertEqual(semis, [], path.name)
            self.assertEqual(long_lines, [], path.name)

        parity_script = REPO_ROOT / "wen" / "scripts" / "verify_governance_parity.py"
        p_src = parity_script.read_text(encoding="utf-8")
        p_tree = ast.parse(p_src, filename=str(parity_script))
        self.assertEqual([n.lineno for n in ast.walk(p_tree) if isinstance(n, ast.Assert)], [])
        self.assertEqual(
            [
                n.lineno
                for n in ast.walk(p_tree)
                if isinstance(n, ast.Constant) and type(n.value).__name__ == float_id
            ],
            [],
        )


if __name__ == "__main__":
    unittest.main()
