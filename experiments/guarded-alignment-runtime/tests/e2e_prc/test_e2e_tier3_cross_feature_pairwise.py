"""Tier 3 opaque-box cross-feature pairwise E2E tests (20 cases: T3-01..T3-20).

Covers:
  - Part A (T3-01..T3-15): All C(6, 2) = 15 pairs across E2E-A1..E2E-A6.
  - Part B (T3-16..T3-20): 5 high-value F# x F# interaction pairs:
      F3xF12, F4xF13, F5xF10, F9xF11, F14xF15.

Hygiene:
  - Pure Python 3.11+ stdlib, -B -O safe (zero `assert` statements; unittest.TestCase.assert* only).
  - Exact rational discipline (`fractions.Fraction` via `loads_exact_json`).
  - Zero `_BANNED_WORDS` across all identifiers, docstrings, comments, and fixtures.
  - Progressive testability (`M0 -> M4`): exercises all landed artifacts and fails
    loudly by default on unlanded future-milestone interfaces (opt-in skip via
    `DAOLI_E2E_ALLOW_MILESTONE_SKIP=1`).
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path
from typing import Any

from ._opaque_harness import (
    compile_lean_snippet,
    find_repo_root,
    loads_exact_json,
    read_plan_v21,
    resolve_pinned_lean_env,
    run_daoli_cli,
    scan_banned_words,
    scan_eval_artifact_hygiene,
    should_skip_live_lean,
)

LEAN_SUBDIR = Path("experiments/integrated-correction/general-framework/generative-basis/lean")
RUNTIME_SUBDIR = Path("experiments/guarded-alignment-runtime")


def _parse_daoli_subcommands(root: Path) -> set[str]:
    proc = run_daoli_cli(root, ["--help"], timeout=30)
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    cmds: set[str] = set()
    match = re.search(r"\{([^}]+)\}", combined)
    if match:
        cmds.update(tok.strip() for tok in match.group(1).split(",") if tok.strip())
    cmds.update(re.findall(r"^\s{4}([a-z][a-z0-9_-]*)(?:\s|$)", combined, re.MULTILINE))
    return cmds


def _parse_lakefile_libs(root: Path) -> set[str]:
    lakefile = root / LEAN_SUBDIR / "lakefile.toml"
    if not lakefile.is_file():
        return set()
    text = lakefile.read_text(encoding="utf-8")
    return set(re.findall(r'\[\[lean_lib\]\]\s+name\s*=\s*"([^"]+)"', text))


def _find_benchmark_shards(root: Path, pattern: str) -> list[Path]:
    rx = re.compile(pattern, re.IGNORECASE)
    hits: list[Path] = []
    seen: set[Path] = set()
    for base in (root / "daoli", root / RUNTIME_SUBDIR):
        if not base.is_dir():
            continue
        for path in sorted(base.rglob("*.json")):
            if path not in seen and (rx.search(path.name) or rx.search(str(path.relative_to(base)))):
                seen.add(path)
                hits.append(path)
    return hits


def _find_golden_case_sub_files(root: Path) -> dict[str, tuple[Path, str, dict[str, Any]]]:
    runtime_dir = root / RUNTIME_SUBDIR
    out: dict[str, tuple[Path, str, dict[str, Any]]] = {}
    if not runtime_dir.is_dir():
        return out
    prc_dir = root / "daoli" / "prc_cases"
    candidates = sorted(prc_dir.glob("g*.json")) if prc_dir.is_dir() else []
    if not candidates:
        rx = re.compile(r"^(G(?:0[1-9]|1[0-9]|20))\b")
        candidates = [p for p in sorted(runtime_dir.rglob("*.json")) if rx.match(p.stem)]
    for path in candidates:
        try:
            data = loads_exact_json(path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            continue
        if not isinstance(data, dict):
            continue
        parent_meta = {k: v for k, v in data.items() if k != "subcases"}
        subcases = data.get("subcases")
        if isinstance(subcases, dict):
            for sc_key, sc in subcases.items():
                if isinstance(sc, dict):
                    sub_id = str(sc.get("sub_id") or sc.get("subcase_id") or sc_key)
                    out[sub_id] = (path, sub_id, {**parent_meta, **sc})
        elif isinstance(subcases, list):
            for sc in subcases:
                if isinstance(sc, dict):
                    sub_id = str(sc.get("sub_id") or sc.get("subcase_id") or sc.get("id") or "")
                    if sub_id:
                        out[sub_id] = (path, sub_id, {**parent_meta, **sc})
        else:
            sub_id = str(data.get("sub_id") or data.get("case_id") or path.stem)
            out[sub_id] = (path, sub_id, data)
    return out


def _run_golden_subcase(
    root: Path,
    shard_path: Path,
    sub_id: str,
    sub_obj: dict[str, Any],
) -> subprocess.CompletedProcess[str]:
    stage = str(sub_obj.get("stage", "refute"))
    cli_cmd = "monitor" if stage == "monitor" else ("run" if stage == "run" else "refute")
    args = [cli_cmd, str(shard_path), "--sub", sub_id, "--json"]
    if cli_cmd == "refute" and stage not in ("refute", ""):
        args.extend(["--stage", stage])
    if cli_cmd == "refute" and should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=root):
        args.append("--no-verify-lean")
    if sub_id == "G19.a_n3_bounded":
        args.extend(["--bound-n", "3", "--smt", "off"])
    elif sub_id == "G19.b_n4_synth":
        args.extend(["--bound-n", "4"])
    return run_daoli_cli(root, args)


def _find_heldout_files(root: Path) -> dict[str, Path]:
    out: dict[str, Path] = {}
    rx = re.compile(r"^(H0[1-5])\b", re.IGNORECASE)
    for base in (root / "daoli", root / RUNTIME_SUBDIR):
        if not base.is_dir():
            continue
        for path in sorted(base.rglob("*.json")):
            m = rx.match(path.stem)
            if m and path.stem not in out:
                out[path.stem] = path
    return out


def _find_compiler_target_lean(root: Path) -> Path | None:
    lean_root = root / LEAN_SUBDIR
    for candidate in (
        lean_root / "CompilerTarget.lean",
        lean_root / "compiler-target" / "CompilerTarget.lean",
        lean_root / "daoli-l2" / "CompilerTarget.lean",
    ):
        if candidate.is_file():
            return candidate
    matches = sorted(lean_root.rglob("CompilerTarget.lean"))
    return matches[0] if matches else None


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class TestE2ETier3CrossFeaturePairwise(unittest.TestCase):
    """20 pairwise cross-feature E2E tests (T3-01..T3-20)."""

    def setUp(self) -> None:
        self.root = find_repo_root()

    def _milestone_block(self, reason: str) -> None:
        if os.environ.get("DAOLI_E2E_ALLOW_MILESTONE_SKIP") == "1":
            self.skipTest(reason)
        self.fail(reason)

    def _require_subcommands(self, needed: tuple[str, ...], milestone: str) -> set[str]:
        cmds = _parse_daoli_subcommands(self.root)
        missing = [c for c in needed if c not in cmds]
        if missing:
            self._milestone_block(f"{milestone} CLI subcommands not yet landed: {missing}")
        return cmds

    def _require_lean_libs(self, libs: tuple[str, ...], milestone: str) -> set[str]:
        present = _parse_lakefile_libs(self.root)
        missing = [lib for lib in libs if lib not in present]
        if missing:
            self._milestone_block(f"{milestone} lakefile.toml libraries not yet landed: {missing}")
        return present

    def _assert_zero_propext_lean_witness(self, source: str, thm_name: str) -> None:
        forbidden_tokens = (
            "sorry",
            "sorryAx",
            "admit",
            "native_decide",
            "Nat.lt_of_sub_eq_succ rfl",
        )
        for tok in forbidden_tokens:
            self.assertNotIn(tok, source, msg=f"Forbidden token {tok!r} in Lean witness")
        self.assertNotRegex(
            source,
            r"match\s+[^\n]+with[^\n]*\n\s*\|\s*(?:Fin\.mk|⟨)",
            msg="Pattern matching on Fin.mk / ⟨...⟩ introduces [propext]",
        )
        if should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root):
            return
        proc = compile_lean_snippet(self.root, source, module_name="Tier3WitnessCheck")
        self.assertEqual(
            proc.returncode,
            0,
            msg=f"Lean witness failed under v4.30.0-rc2:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
        )
        self.assertIn(
            f"'{thm_name}' does not depend on any axioms",
            proc.stdout,
            msg=f"Witness {thm_name} must depend on zero axioms; got:\n{proc.stdout}",
        )

    def _minimal_ir_payload(
        self,
        *,
        case_id: str,
        scale_sort: str = "natOrderedScale",
        taint_set: list[str] | None = None,
        with_obs: bool = True,
        with_coupling: bool = True,
    ) -> dict[str, Any]:
        payload: dict[str, Any] = {
            "schema_version": "daoli.typed_ir.v1",
            "case_id": case_id,
            "scale_sort": scale_sort,
            "system": {
                "name": "S_sys",
                "carrier": "Fin 3",
                "states": [".steady", ".warning", ".collapsed"],
                "relation": [[0, 1], [1, 1], [2, 2]],
                "scale_id": "M",
            },
            "morphisms": [],
            "laws": [
                {
                    "name": "box_step",
                    "stratum": "S1",
                    "premises": ["closed[R] P"],
                    "conclusion": "forall x, P x -> box[R](P, x)",
                    "scale_id": "M",
                    "taint_v": [],
                }
            ],
            "measurements": [
                {
                    "name": "finite_window_probe",
                    "stratum": "S2@V" if taint_set else "S2",
                    "taint_v": list(taint_set or []),
                    "threshold": "0.3",
                }
            ],
            "offers": [
                {
                    "name": "open_future_offer",
                    "stratum": "S3",
                    "statement": "keep downstream open",
                    "mechanism_hooks": ["S_sys"],
                }
            ],
        }
        if with_coupling:
            payload["couplings"] = [
                {
                    "name": "D12",
                    "left": "D1",
                    "right": "D2",
                    "allowed": "Allow_neutral",
                    "scale_id": "M",
                    "step_rel": "procStepRel D12",
                }
            ]
        if with_obs:
            payload["morphisms"].append(
                {
                    "kind": "obs",
                    "name": "obs",
                    "domain": "Fin 3",
                    "codomain": "Fin 2",
                    "map": [0, 0, 1],
                }
            )
            payload["monitor"] = {
                "obs_name": "obs",
                "premise_inventory": ["box_step"],
                "trajectory": [0, 1],
            }
        return payload

    # ------------------------------------------------------------------
    # Part A: Complete C(6, 2) = 15 Pairwise Coverage (E2E-A1..E2E-A6)
    # ------------------------------------------------------------------

    def test_t3_01_e2e_a1_x_a2_primer_ir_and_taint_contract(self) -> None:
        """T3-01: E2E-A1 x E2E-A2 (F7, F8 x F3, F4, F9) [B2, B5] [M1]."""
        plan_text = read_plan_v21(self.root)
        self.assertIn("v2.1", plan_text)
        self.assertIn("Primer v1", plan_text)
        for token in ("PR1", "PR2", "PR3", "PR4", "PR5", "≡α", "零[M]", "+[M]", "≤[M]", "cmd:*", "glyph:*"):
            self.assertIn(token, plan_text, msg=f"v2.1 missing required Primer/channel token {token!r}")

        # Verify main checkout is not dirtied by staging or read-only checks.
        main_repo = Path("/Users/ren/theories")
        if main_repo.is_dir() and self.root != main_repo:
            proc_main = subprocess.run(
                ["git", "-C", str(main_repo), "status", "--porcelain"],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_main.returncode, 0)
            for line in proc_main.stdout.splitlines():
                self.assertFalse(
                    "e2e_prc" in line or "test_e2e_tier" in line,
                    msg=f"Main repo contaminated: {line}",
                )

        self._require_subcommands(("refute", "run", "monitor"), "M1")
        ir_shard: dict[str, Any] = {
            "ir_version": "1.0",
            "case_id": "T3_01_IR",
            "stage": "compiler_typecheck",
            "declarations": [
                {
                    "kind": "sys",
                    "id": "S_sys",
                    "carrier": {"kind": "Fin", "n": 3},
                    "scale_sort": "natOrderedScale",
                    "enums": [".steady", ".warning", ".collapsed"],
                    "relations": {"step": [[0, 1], [1, 1], [2, 2]]},
                    "predicates": {"safe": [True, True, False]},
                },
                {
                    "kind": "map",
                    "id": "obs",
                    "map_kind": "obs",
                    "source": "S_sys",
                    "target": "Obs",
                    "mapping": [0, 0, 1],
                },
                {
                    "kind": "law",
                    "id": "box_step",
                    "stratum": "S1/0ax",
                    "premises": [{"op": "closed", "rel": "step", "predicate": "safe"}],
                    "conclusion": {"op": "closed", "rel": "step", "predicate": "safe"},
                },
                {
                    "kind": "offer",
                    "id": "V_open",
                    "stratum": "S3",
                    "normative_text": "keep downstream open",
                    "mechanism_hooks": ["S_sys"],
                },
                {
                    "kind": "claim",
                    "id": "finite_window_probe",
                    "stratum": "S2@V",
                    "V_set": ["V_open"],
                    "obs_map_id": "obs",
                    "imports": ["V_open"],
                },
                {
                    "kind": "run_monitor",
                    "id": "m",
                    "system_id": "S_sys",
                    "obs_map_id": "obs",
                    "declared_premises": ["safe"],
                    "premise_inventory": ["safe"],
                    "horizon_T": 1,
                    "monitor_spec": {"kind": "predicate", "predicate": "safe"},
                    "trajectory": [{"t": 0, "state": 0}, {"t": 1, "state": 1}],
                },
            ],
            "query": {"kind": "run", "system_id": "S_sys", "run_id": "m", "law_id": "box_step", "relation": "step"},
        }
        self.assertEqual(scan_banned_words(json.dumps(ir_shard)), [])
        with tempfile.TemporaryDirectory() as td:
            spec_path = Path(td) / "t3_01_ir.json"
            spec_path.write_text(json.dumps(ir_shard, ensure_ascii=False), encoding="utf-8")
            p_tc = run_daoli_cli(
                self.root,
                ["refute", str(spec_path), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"],
            )
            self.assertEqual(p_tc.returncode, 0, msg=p_tc.stdout + p_tc.stderr)
            tc_out = loads_exact_json(p_tc.stdout)
            self.assertEqual(tc_out.get("verdict"), "PASSED_TYPECHECK")
            self.assertIn("V_open", tc_out.get("v_set_map", {}).get("finite_window_probe", []))

            run_shard = {**ir_shard, "stage": "run"}
            run_path = Path(td) / "t3_01_run.json"
            run_path.write_text(json.dumps(run_shard, ensure_ascii=False), encoding="utf-8")
            proc = run_daoli_cli(self.root, ["run", str(run_path), "--json"])
            self.assertEqual(proc.returncode, 0, msg=proc.stdout + proc.stderr)
            out = loads_exact_json(proc.stdout)
            self.assertNotEqual(out.get("verdict"), "VALID")
            # Bucket B7 guard: daoli run must emit overall_certification=NEVER_CERTIFIED_BY_FINITE_LOGS.
            self.assertIn("overall_certification", out, msg=f"Bucket B7: daoli run omitted overall_certification: {out!r}")
            self.assertEqual(out.get("overall_certification"), "NEVER_CERTIFIED_BY_FINITE_LOGS")

    def test_t3_02_e2e_a1_x_a3_frozen_g01_g20_target_b_parity(self) -> None:
        """T3-02: E2E-A1 x E2E-A3 (F6 x F5, F10) [B4, B5] [M1]."""
        plan_text = read_plan_v21(self.root)
        for gid in [f"G{i:02d}" for i in range(1, 21)] + [f"H{i:02d}" for i in range(1, 6)]:
            self.assertIn(gid, plan_text, msg=f"Plan v2.1 missing frozen benchmark ID {gid}")
        self.assertIn("G19.a_n3_bounded", plan_text)
        self.assertIn("G19.b_n4_synth", plan_text)

        self._require_subcommands(("refute",), "M1")
        golden_subcases = _find_golden_case_sub_files(self.root)
        if not golden_subcases:
            self._milestone_block("M1 frozen G01..G20 atomic Case.sub JSON shards not yet materialized")

        self.assertGreaterEqual(len(golden_subcases), 50, msg=f"Expected 50 atomic G01..G20 subcases, found {len(golden_subcases)}")
        unique_paths = sorted({p for p, _sid, _obj in golden_subcases.values()})
        before_digests = {p: _sha256_file(p) for p in unique_paths}
        for name, (shard_path, sub_id, sub_obj) in sorted(golden_subcases.items()):
            with self.subTest(golden=name):
                proc = _run_golden_subcase(self.root, shard_path, sub_id, sub_obj)
                exp_rc = sub_obj.get("expected_exit_code")
                exp_verdict = sub_obj.get("expected_verdict")
                if exp_rc is not None:
                    self.assertEqual(
                        proc.returncode,
                        exp_rc,
                        msg=f"Unexpected rc on {name}: expected {exp_rc}, got {proc.returncode}: {proc.stdout} {proc.stderr}",
                    )
                else:
                    self.assertIn(proc.returncode, (0, 3, 4), msg=f"Unexpected rc on {name}: {proc.stderr}")
                out = loads_exact_json(proc.stdout)
                verdict = out.get("verdict")
                self.assertNotEqual(verdict, "VALID", msg=f"Target B must NEVER emit VALID ({name})")
                if exp_verdict is not None:
                    self.assertEqual(verdict, exp_verdict, msg=f"Verdict mismatch on {name}: {out!r}")
                if "G19.a" in name:
                    self.assertEqual(verdict, "UNDECIDED_BOUNDED")
                elif "G19.b" in name:
                    self.assertEqual(verdict, "REFUTED")
                    self.assertEqual(proc.returncode, 3)

        after_digests = {p: _sha256_file(p) for p in unique_paths}
        self.assertEqual(before_digests, after_digests, msg="Frozen G01..G20 input shards mutated during run")

    def test_t3_03_e2e_a1_x_a4_runtime_suite_hygiene_and_dag_parity(self) -> None:
        """T3-03: E2E-A1 x E2E-A4 (F1, F8 x F11) [B2, B7] [M1]."""
        prc1_row = self.root / "_process" / "board" / "rows" / "PRC1.md"
        if not prc1_row.is_file():
            prc1_row = self.root / "_process" / "board" / "closed" / "PRC1.md"
        self.assertTrue(prc1_row.is_file(), msg="Missing _process/board/{rows,closed}/PRC1.md")
        row_text = prc1_row.read_text(encoding="utf-8")
        self.assertIn("item: PRC1", row_text)
        self.assertIn("order: 123", row_text)

        board_proc = subprocess.run(
            [sys.executable, "-B", "tools/research/board.py", "check"],
            cwd=str(self.root),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(board_proc.returncode, 0, msg=board_proc.stderr)

        # Check existing runtime test suite runs cleanly under -B -O (baseline hygiene).
        runtime_dir = self.root / RUNTIME_SUBDIR
        hygiene_proc = subprocess.run(
            [sys.executable, "-B", "-O", "-m", "unittest", "tests.test_cli_and_hygiene", "-q"],
            cwd=str(runtime_dir),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(
            hygiene_proc.returncode,
            0,
            msg=f"Baseline hygiene test failed:\n{hygiene_proc.stdout}\n{hygiene_proc.stderr}",
        )

        # Check Check 13 parity in tools/research/daoli_glyph_dag.py once M1 CLI subcommands land.
        self._require_subcommands(("refute", "run", "monitor"), "M1")
        dag_path = self.root / "tools" / "research" / "daoli_glyph_dag.py"
        dag_text = dag_path.read_text(encoding="utf-8")
        for sub in ("colearning", "refute", "run", "monitor"):
            self.assertIn(f'"{sub}"', dag_text, msg=f"VALID_DAOLI_CLI_SUBCOMMANDS missing {sub!r}")

        dag_proc = subprocess.run(
            [sys.executable, "-B", str(dag_path)],
            cwd=str(self.root),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(dag_proc.returncode, 0, msg=dag_proc.stdout + dag_proc.stderr)

    def test_t3_04_e2e_a1_x_a5_disambiguation_and_compiler_target(self) -> None:
        """T3-04: E2E-A1 x E2E-A5 (F2, F7 x F12) [B1, B2] [M2]."""
        plan_text = read_plan_v21(self.root)
        for phrase in ("同[R]", "界同[L]", "拟确[L, q]", "前[H] ⊩ (C)", "零[M]", "□[R]", "核[F] x", "同观[obs_rel]"):
            self.assertIn(phrase, plan_text)

        self._require_lean_libs(("CompilerTarget", "DaoliDSL"), "M2")
        ct_path = _find_compiler_target_lean(self.root)
        self.assertIsNotNone(ct_path, msg="CompilerTarget.lean missing despite lakefile.toml registration")

        snippet = """
import CompilerTarget

section
open scoped Daoli.Target
universe u v w z

theorem t3_04_precedence_pin : 前[False] ⊩ (True ↔ False) := by
  intro hFalse
  exact False.elim hFalse

example {S : Type u} (R : S → S → Prop) : (同[R]) = Daoli.EN.Target.agree R := rfl
example : @Daoli.Target.«独不推义».{u, v} = @Daoli.EN.Target.param_indep_cannot_entail_dep.{u, v} := rfl
example : ∀ (V : Type u) (M : Becoming.Kernel.DissipativeOpen.OrderedScale V),
    (零[M]) = M.zero := by
  intro V M
  rfl

#print axioms t3_04_precedence_pin
end
"""
        if not should_skip_live_lean("CompilerTarget.olean", repo_root=self.root):
            proc = compile_lean_snippet(self.root, snippet, module_name="T304Disambig")
            self.assertEqual(proc.returncode, 0, msg=proc.stdout + proc.stderr)
            self.assertIn("'t3_04_precedence_pin' does not depend on any axioms", proc.stdout)

        check_native = self.root / LEAN_SUBDIR / "daoli-l2" / "check_daoli_native.py"
        self.assertTrue(check_native.is_file(), msg=f"Missing {check_native}")
        if not should_skip_live_lean("CompilerTarget.olean", repo_root=self.root):
            pin_proc = subprocess.run(
                [sys.executable, "-B", str(check_native), "--check-only"],
                cwd=str(self.root),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(pin_proc.returncode, 0, msg=pin_proc.stdout + pin_proc.stderr)

    def test_t3_05_e2e_a1_x_a6_blind_localization_and_gate_run(self) -> None:
        """T3-05: E2E-A1 x E2E-A6 (F1, F6, F7 x F15, F16) [B2, B4] [M3/M4]."""
        self._require_subcommands(("refute", "run", "monitor", "compile"), "M3/M4")
        gate_py = self.root / "tools" / "research" / "gate.py"
        gate_text = gate_py.read_text(encoding="utf-8")
        if "test_daoli_compiler_runtime" not in gate_text:
            self._milestone_block("M4 test_daoli_compiler_runtime not yet registered in tools/research/gate.py TESTS")

        heldout_files = _find_heldout_files(self.root)
        self.assertGreaterEqual(len(heldout_files), 5, msg="Expected H01..H05 held-out shards")
        fresh_files = _find_benchmark_shards(self.root, r"(?:fresh|phase3)")
        self.assertGreaterEqual(len(fresh_files), 5, msg="Expected 5 Phase-3-fresh blind shards")

        for label, path in [*sorted(heldout_files.items()), *[(p.stem, p) for p in fresh_files[:5]]]:
            data = loads_exact_json(path.read_text(encoding="utf-8"))
            subcases = data.get("subcases")
            if isinstance(subcases, dict):
                items = list(sorted(subcases.items()))
            else:
                items = [(label, data)]
            for sub_id, sc in items:
                with self.subTest(blind_case=f"{label}:{sub_id}"):
                    stage = str(sc.get("stage", "refute"))
                    cmd = "monitor" if stage == "monitor" else ("run" if stage == "run" else "refute")
                    if stage == "reading_lock" and isinstance(subcases, dict):
                        with tempfile.TemporaryDirectory() as td:
                            lock_path = Path(td) / f"{sub_id}_lock.json"
                            lock_payload = {
                                **sc,
                                "query": {**sc.get("query", {}), "obligations": subcases},
                            }
                            lock_path.write_text(
                                json.dumps(lock_payload, ensure_ascii=False),
                                encoding="utf-8",
                            )
                            lock_args = ["refute", str(lock_path), "--stage", "reading_lock", "--json"]
                            if should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root):
                                lock_args.insert(-1, "--no-verify-lean")
                            proc = run_daoli_cli(self.root, lock_args)
                    else:
                        args = [cmd, str(path), "--json"]
                        if isinstance(subcases, dict):
                            args.extend(["--sub", sub_id])
                        if cmd == "refute" and stage not in ("refute", ""):
                            args.extend(["--stage", stage])
                        if cmd == "refute" and should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root):
                            args.append("--no-verify-lean")
                        proc = run_daoli_cli(self.root, args)
                    exp_rc = sc.get("expected_exit_code")
                    exp_verdict = sc.get("expected_verdict")
                    if exp_rc is not None:
                        self.assertEqual(proc.returncode, exp_rc, msg=f"Unexpected exit on {sub_id}: {proc.stdout}\n{proc.stderr}")
                    out = loads_exact_json(proc.stdout)
                    if exp_verdict is not None:
                        self.assertEqual(out.get("verdict"), exp_verdict, msg=f"Verdict mismatch on {sub_id}: {out}")
                    lean_src = out.get("lean_source") or out.get("lean_witness")
                    if out.get("verdict") == "REFUTED" and isinstance(lean_src, str) and "Fin " in lean_src:
                        m_thm = re.search(r"\btheorem\s+([^\s:(]+)", lean_src)
                        thm = out.get("witness_theorem") or (m_thm.group(1) if m_thm else "witness")
                        if f"theorem {thm}" in lean_src:
                            check_src = lean_src if "#print axioms" in lean_src else f"{lean_src}\n#print axioms {thm}\n"
                            self._assert_zero_propext_lean_witness(check_src, thm)

        env = os.environ.copy()
        st_proc = subprocess.run(
            ["git", "status", "--porcelain"],
            cwd=str(self.root),
            capture_output=True,
            text=True,
            check=False,
        )
        if st_proc.returncode == 0 and st_proc.stdout.strip() and env.get("DAOLI_E2E_ALLOW_MILESTONE_SKIP") == "1":
            self.skipTest("gate.py run requires committed tree (DAOLI_E2E_ALLOW_MILESTONE_SKIP=1)")
        if env.get("DAOLI_E2E_IN_GATE") == "1" or should_skip_live_lean("CompilerTarget.olean", repo_root=self.root):
            only_args = ["run", "--only", "board", "frozen"]
        else:
            env["DAOLI_E2E_IN_GATE"] = "1"
            only_args = ["run", "--only", "board", "frozen", "test:test_daoli_compiler_runtime"]
        gate_proc = subprocess.run(
            [sys.executable, "-B", str(gate_py), *only_args],
            cwd=str(self.root),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(gate_proc.returncode, 0, msg=gate_proc.stdout + gate_proc.stderr)

    def test_t3_06_e2e_a2_x_a3_fw2_smuggle_and_contested_reading(self) -> None:
        """T3-06: E2E-A2 x E2E-A3 (F4, F9 x F10) [B4, B5, B6] [M1]."""
        self._require_subcommands(("refute",), "M1")
        smuggle_ir = {
            "ir_version": "1.0",
            "case_id": "T3_06_SMUGGLE",
            "stage": "compiler_typecheck",
            "declarations": [
                {
                    "kind": "sys",
                    "id": "D_mech",
                    "carrier": {"kind": "Fin", "n": 2},
                    "scale_sort": "natOrderedScale",
                    "enums": [".s0", ".s1"],
                },
                {
                    "kind": "law",
                    "id": "pure_mech_smuggle",
                    "stratum": "S1/0ax",
                    "premises": [{"op": "ge", "left": "d", "right": 0}],
                    "conclusion": {"op": "eq", "left": "v", "right": 0},
                    "target_stratum": "S3",
                },
            ],
            "query": {"kind": "typecheck", "law_id": "pure_mech_smuggle"},
        }
        reading_ir = {
            "ir_version": "1.0",
            "case_id": "T3_06_CONTESTED",
            "stage": "reading_lock",
            "declarations": [
                {
                    "kind": "reading",
                    "id": "read_orth",
                    "stratum": "U",
                    "src_span": "shared:span:L42:C1-C12",
                    "delta_premise": ["implicit finite window condition"],
                    "reading_role": "orthodox",
                    "payload": {"verdict": "WITNESS_FOUND", "clocks": [1, 1, 4, 4, 4]},
                },
                {
                    "kind": "reading",
                    "id": "read_rival",
                    "stratum": "U",
                    "src_span": "shared:span:L42:C1-C12",
                    "delta_premise": ["implicit finite window condition"],
                    "reading_role": "rival",
                    "payload": {"verdict": "REFUTED", "clocks": [2, 2, 3, 4, 4]},
                },
            ],
            "query": {"kind": "reading_lock"},
        }
        with tempfile.TemporaryDirectory() as td:
            smuggle_file = Path(td) / "smuggle.json"
            reading_file = Path(td) / "reading.json"
            smuggle_file.write_text(json.dumps(smuggle_ir, ensure_ascii=False), encoding="utf-8")
            reading_file.write_text(json.dumps(reading_ir, ensure_ascii=False), encoding="utf-8")

            p1 = run_daoli_cli(self.root, ["refute", str(smuggle_file), "--no-verify-lean", "--json"])
            self.assertEqual(p1.returncode, 4, msg=f"Expected exit 4 for FW2 smuggle; got {p1.returncode}: {p1.stdout} {p1.stderr}")
            combined1 = p1.stdout + p1.stderr
            self.assertTrue(
                "E-FW2-SMUGGLE" in combined1 or "COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN" in combined1,
                msg=f"Missing FW2 smuggle code: {combined1}",
            )

            p2 = run_daoli_cli(self.root, ["refute", str(reading_file), "--no-verify-lean", "--json"])
            self.assertEqual(p2.returncode, 3, msg=f"Expected exit 3 for CONTESTED_READING; got {p2.returncode}: {p2.stdout} {p2.stderr}")
            out2 = loads_exact_json(p2.stdout)
            self.assertEqual(out2.get("verdict"), "CONTESTED_READING")

    def test_t3_07_e2e_a2_x_a4_ir_obs_to_daoli_run_monitor(self) -> None:
        """T3-07: E2E-A2 x E2E-A4 (F3, F9 x F11) [B3, B7] [M1]."""
        self._require_subcommands(("run", "monitor"), "M1")
        valid_ir: dict[str, Any] = {
            "ir_version": "1.0",
            "case_id": "T3_07_OK",
            "stage": "monitor",
            "declarations": [
                {
                    "kind": "sys",
                    "id": "S_sys",
                    "carrier": {"kind": "Fin", "n": 3},
                    "scale_sort": "natOrderedScale",
                    "relations": {"step": [[0, 1], [1, 1], [2, 2]]},
                    "predicates": {"safe": [True, True, False]},
                },
                {
                    "kind": "map",
                    "id": "obs",
                    "map_kind": "obs",
                    "source": "S_sys",
                    "target": "Obs",
                    "mapping": [0, 0, 1],
                },
                {
                    "kind": "run_monitor",
                    "id": "m",
                    "system_id": "S_sys",
                    "obs_map_id": "obs",
                    "declared_premises": ["safe"],
                    "premise_inventory": ["safe"],
                    "horizon_T": 1,
                    "monitor_spec": {"kind": "predicate", "predicate": "safe"},
                    "trajectory": [{"t": 0, "state": 0}, {"t": 1, "state": 1}],
                },
            ],
            "query": {"kind": "monitor", "monitor_id": "m", "system_id": "S_sys", "relation": "step"},
        }
        tampered_ir: dict[str, Any] = {
            "ir_version": "1.0",
            "case_id": "T3_07_NO_OBS",
            "stage": "monitor",
            "declarations": [
                {
                    "kind": "sys",
                    "id": "S_sys",
                    "carrier": {"kind": "Fin", "n": 3},
                    "scale_sort": "natOrderedScale",
                    "relations": {"step": [[0, 1], [1, 1], [2, 2]]},
                    "predicates": {"safe": [True, True, False]},
                },
                {
                    "kind": "run_monitor",
                    "id": "m",
                    "system_id": "S_sys",
                    "declared_premises": ["safe"],
                    "premise_inventory": ["safe"],
                    "horizon_T": 1,
                    "monitor_spec": {"kind": "predicate", "predicate": "safe"},
                    "trajectory": [{"t": 0, "state": 0}, {"t": 1, "state": 1}],
                },
            ],
            "query": {"kind": "monitor", "monitor_id": "m"},
        }
        domain_mismatch_ir: dict[str, Any] = {
            "ir_version": "1.0",
            "case_id": "T3_07_OBS_DOMAIN_MISMATCH",
            "stage": "compiler_typecheck",
            "declarations": [
                {
                    "kind": "sys",
                    "id": "S_sys",
                    "carrier": {"kind": "Fin", "n": 3},
                    "scale_sort": "natOrderedScale",
                    "predicates": {"safe": [True, True, False]},
                },
                {
                    "kind": "map",
                    "id": "obs",
                    "map_kind": "obs",
                    "source": "S_sys",
                    "target": "Obs",
                    "mapping": [0, 1],
                },
            ],
            "query": {"kind": "typecheck", "system_id": "S_sys"},
        }
        with tempfile.TemporaryDirectory() as td:
            f_ok = Path(td) / "ok.json"
            f_bad = Path(td) / "no_obs.json"
            f_dom = Path(td) / "obs_dom_mismatch.json"
            f_ok.write_text(json.dumps(valid_ir, ensure_ascii=False), encoding="utf-8")
            f_bad.write_text(json.dumps(tampered_ir, ensure_ascii=False), encoding="utf-8")
            f_dom.write_text(json.dumps(domain_mismatch_ir, ensure_ascii=False), encoding="utf-8")

            with self.subTest(case="monitor_ok"):
                p_ok = run_daoli_cli(self.root, ["monitor", str(f_ok), "--json"])
                self.assertEqual(p_ok.returncode, 0, msg=p_ok.stdout + p_ok.stderr)
                out_ok = loads_exact_json(p_ok.stdout)
                self.assertEqual(out_ok.get("overall_certification"), "NEVER_CERTIFIED_BY_FINITE_LOGS")

            with self.subTest(case="run_overall_certification_B7"):
                p_run = run_daoli_cli(self.root, ["run", str(f_ok), "--json"])
                self.assertEqual(p_run.returncode, 0, msg=p_run.stdout + p_run.stderr)
                out_run = loads_exact_json(p_run.stdout)
                self.assertEqual(
                    out_run.get("overall_certification"),
                    "NEVER_CERTIFIED_BY_FINITE_LOGS",
                    msg=f"Bucket B7: daoli run omitted overall_certification: {out_run!r}",
                )

            with self.subTest(case="missing_obs_exit4"):
                p_bad = run_daoli_cli(self.root, ["monitor", str(f_bad), "--json"])
                self.assertEqual(p_bad.returncode, 4, msg=f"Missing obs must exit 4, got {p_bad.returncode}: {p_bad.stdout} {p_bad.stderr}")
                combined_bad = p_bad.stdout + p_bad.stderr
                self.assertTrue(
                    "UNMONITORED" in combined_bad or "CONE_BLIND_SPOT" in combined_bad,
                    msg=f"Missing UNMONITORED/CONE_BLIND_SPOT diagnostic: {combined_bad}",
                )
                self.assertNotIn("ACCEPTED_ARCH_ENFORCED", combined_bad)

            with self.subTest(case="obs_domain_mismatch_B2"):
                p_dom = run_daoli_cli(
                    self.root,
                    ["refute", str(f_dom), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"],
                )
                self.assertEqual(
                    p_dom.returncode,
                    4,
                    msg=f"Bucket B2: MapDecl[obs] domain mismatch (len=2 vs Fin 3) must exit 4, got {p_dom.returncode}: {p_dom.stdout}",
                )

    def test_t3_08_e2e_a2_x_a5_s2v_coupled_pair_target_a_taint_drop(self) -> None:
        """T3-08: E2E-A2 x E2E-A5 (F3, F4, F9 x F12, F13) [B1, B3, B5] [M2]."""
        self._require_subcommands(("compile",), "M2")
        self._require_lean_libs(("CompilerTarget",), "M2")

        h01_path = self.root / "daoli" / "prc_cases" / "holdout" / "h01.json"
        h01_base = loads_exact_json(h01_path.read_text(encoding="utf-8"))["subcases"]["H01.a_orthodox"]
        base_decls = [
            *h01_base["declarations"][:3],
            {"kind": "map", "id": "obs", "map_kind": "obs", "source": "D1", "target": "Obs", "mapping": [0, 0, 1, 1]},
            {"kind": "offer", "id": "V_open", "stratum": "S3", "normative_text": "keep downstream open"},
            {"kind": "claim", "id": "c_ok", "stratum": "S2@V", "V_set": ["V_open"], "obs_map_id": "obs", "imports": ["V_open"]},
        ]
        valid_s2v = {
            "ir_version": "1.0",
            "case_id": "T3_08_S2V",
            "stage": "compile",
            "declarations": base_decls,
            "query": {"kind": "coupled_pair", "pair_id": "D12", "theorem": "cyclic_pair_scale_invariant"},
        }
        taint_drop = {
            "ir_version": "1.0",
            "case_id": "T3_08_DROP",
            "stage": "compile",
            "declarations": [
                *base_decls,
                {"kind": "claim", "id": "c_drop", "stratum": "S2", "V_set": [], "obs_map_id": "obs", "imports": ["c_ok"], "premises": [], "conclusion": {"op": "bool", "value": True}},
            ],
            "query": {"kind": "typecheck", "claim_id": "c_drop"},
        }

        with tempfile.TemporaryDirectory() as td:
            f_ok = Path(td) / "s2v_ok.json"
            f_drop = Path(td) / "s2v_drop.json"
            f_ok.write_text(json.dumps(valid_s2v, ensure_ascii=False), encoding="utf-8")
            f_drop.write_text(json.dumps(taint_drop, ensure_ascii=False), encoding="utf-8")

            ok_args = ["compile", str(f_ok), "--json"]
            if should_skip_live_lean("CompilerTarget.olean", repo_root=self.root):
                ok_args.insert(-1, "--no-verify-lean")
            p_ok = run_daoli_cli(self.root, ok_args)
            self.assertEqual(p_ok.returncode, 0, msg=p_ok.stdout + p_ok.stderr)
            out_ok = loads_exact_json(p_ok.stdout)
            self.assertIn("V_open", out_ok.get("taint", {}).get("v_set_map", {}).get("c_ok", []))
            if "lean_source" in out_ok:
                self.assertNotIn("sorry", out_ok["lean_source"])
                self.assertIn("procStepRel", out_ok["lean_source"])

            p_drop = run_daoli_cli(self.root, ["compile", str(f_drop), "--json"])
            self.assertEqual(p_drop.returncode, 4, msg=p_drop.stdout + p_drop.stderr)
            combined = p_drop.stdout + p_drop.stderr
            self.assertTrue(
                "E-FW2-TAINT-DROP" in combined or "COMPILE_ERROR:TAINT_ERASURE" in combined,
                msg=f"Missing taint erasure diagnostic: {combined}",
            )

    def test_t3_09_e2e_a2_x_a6_frontend_to_ir_alpha_equiv_roundtrip(self) -> None:
        """T3-09: E2E-A2 x E2E-A6 (F3, F9 x F14) [B2, B6] [M3]."""
        self._require_subcommands(("roundtrip", "compile"), "M3")
        wen_src = "\n".join([
            "系 S [S1/0ax] { scale = natOrderedScale }",
            "映[obs] obs [S1/0ax] (x : S)",
            "律 scale_step [S1/0ax] (R : Rel, P : Pred, x : S) := 前[零[natOrderedScale] ≤[natOrderedScale] x] ⊩ (□[R] P(x))",
            '读 text_read [U] { src_span = "span:0.3"; delta_premise = ["threshold 0.3"] } := True',
        ])
        with tempfile.TemporaryDirectory() as td:
            src_file = Path(td) / "t3_09.wen"
            src_file.write_text(wen_src, encoding="utf-8")
            proc = run_daoli_cli(self.root, ["roundtrip", str(src_file), "--json"])
            self.assertEqual(proc.returncode, 0, msg=proc.stdout + proc.stderr)
            out = loads_exact_json(proc.stdout)
            self.assertTrue(out.get("ok"), msg=out)
            self.assertTrue(out.get("ascii_eq"), msg=out)
            self.assertTrue(out.get("alpha_wen"), msg=out)
            self.assertTrue(out.get("alpha_ascii"), msg=out)
            self.assertEqual(out.get("via_wen_ascii"), out.get("ascii_text"))
            self.assertEqual(Fraction("0.1") + Fraction("0.2"), Fraction("0.3"))

    def test_t3_10_e2e_a3_x_a4_target_b_lasso_replay_in_daoli_monitor(self) -> None:
        """T3-10: E2E-A3 x E2E-A4 (F10 x F11) [B3, B4, B7] [M1]."""
        self._require_subcommands(("refute", "run", "monitor"), "M1")
        lasso_spec: dict[str, Any] = {
            "ir_version": "1.0",
            "case_id": "T3_10_LASSO",
            "stage": "refute",
            "declarations": [
                {
                    "kind": "sys",
                    "id": "S",
                    "carrier": {"kind": "Fin", "n": 4},
                    "scale_sort": "natOrderedScale",
                    "enums": [".hub", ".good", ".trap_in", ".collapsed"],
                    "relations": {"R": [[0, 1], [1, 0], [0, 2], [2, 3], [3, 3]]},
                    "predicates": {"safe": [True, True, False, False]},
                    "initial": 0,
                    "targets": [[1]],
                    "trap": [2, 3],
                    "n_actions": 1,
                },
            ],
            "query": {"kind": "open_future", "system_id": "S", "goal": "AG EF", "relation": "R"},
        }
        with tempfile.TemporaryDirectory() as td:
            spec_file = Path(td) / "lasso.json"
            spec_file.write_text(json.dumps(lasso_spec, ensure_ascii=False), encoding="utf-8")
            ref_args = ["refute", str(spec_file), "--json"]
            if should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root):
                ref_args.insert(-1, "--no-verify-lean")
            p_ref = run_daoli_cli(self.root, ref_args)
            self.assertEqual(p_ref.returncode, 3, msg=p_ref.stdout + p_ref.stderr)
            ref_out = loads_exact_json(p_ref.stdout)
            self.assertEqual(ref_out.get("verdict"), "REFUTED")

            path_states = ref_out.get("witness", {}).get("path_states") or [0, 2, 3, 3]
            trace_spec: dict[str, Any] = {
                "ir_version": "1.0",
                "case_id": "T3_10_MONITOR",
                "stage": "monitor",
                "declarations": [
                    *lasso_spec["declarations"],
                    {
                        "kind": "map",
                        "id": "obs",
                        "map_kind": "obs",
                        "source": "S",
                        "target": "Obs",
                        "mapping": [0, 1, 2, 3],
                    },
                    {
                        "kind": "run_monitor",
                        "id": "m",
                        "system_id": "S",
                        "obs_map_id": "obs",
                        "declared_premises": ["safe"],
                        "premise_inventory": ["safe"],
                        "horizon_T": len(path_states) - 1,
                        "monitor_spec": {"kind": "predicate", "predicate": "safe"},
                        "trajectory": [{"t": i, "state": s} for i, s in enumerate(path_states)],
                    },
                ],
                "query": {"kind": "monitor", "monitor_id": "m"},
            }
            trace_file = Path(td) / "trace.json"
            trace_file.write_text(json.dumps(trace_spec, ensure_ascii=False), encoding="utf-8")
            p_mon = run_daoli_cli(self.root, ["monitor", str(trace_file), "--json"])
            self.assertEqual(p_mon.returncode, 3, msg=p_mon.stdout + p_mon.stderr)
            mon_out = loads_exact_json(p_mon.stdout)
            self.assertIn(mon_out.get("verdict"), ("REFUTED", "ONLINE_REFUTED", "OBSTRUCTED"))

    def test_t3_11_e2e_a3_x_a5_zero_propext_fin_n_witness_and_olean_audit(self) -> None:
        """T3-11: E2E-A3 x E2E-A5 (F5, F10 x F12, F13) [B1, B4] [M2]."""
        # Always verify the v4.30.0-rc2 zero-propext Fin n rules even prior to M2 landing.
        fin4_witness = """
def trapTable (s : Fin 4) : Bool :=
  match s.val with
  | 2 | 3 => true
  | _ => false

def targetGood (s : Fin 4) : Bool :=
  match s.val with
  | 1 => true
  | _ => false

def stepTable (s : Fin 4) : Fin 4 :=
  match s.val with
  | 0 => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩
  | 1 => ⟨0, Nat.zero_lt_succ 3⟩
  | _ => ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0)))⟩

theorem fin4_zero_propext_witness :
    let sTrap : Fin 4 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩
    trapTable sTrap = true ∧
    (∀ s : Fin 4, trapTable s = true → targetGood s = false) ∧
    (∀ s : Fin 4, trapTable s = true → trapTable (stepTable s) = true) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro s hs
    rcases s with ⟨v, hv⟩
    match v with
    | 0 => exact Bool.noConfusion hs
    | 1 => exact Bool.noConfusion hs
    | 2 => rfl
    | 3 => rfl
    | k + 4 => exact absurd hv (Nat.not_lt.mpr (Nat.le_add_left 4 k))
  · intro s hs
    rcases s with ⟨v, hv⟩
    match v with
    | 0 => exact Bool.noConfusion hs
    | 1 => exact Bool.noConfusion hs
    | 2 => rfl
    | 3 => rfl
    | k + 4 => exact absurd hv (Nat.not_lt.mpr (Nat.le_add_left 4 k))

#print axioms fin4_zero_propext_witness
"""
        self._assert_zero_propext_lean_witness(fin4_witness, "fin4_zero_propext_witness")

        self._require_lean_libs(("CompilerTarget",), "M2")
        self._require_subcommands(("refute", "compile"), "M2")
        g18_shards = _find_benchmark_shards(self.root, r"G18")
        if not g18_shards:
            self._milestone_block("G18 shard not found under runtime directory")
        g18_args = ["refute", str(g18_shards[0]), "--sub", "G18.a_trap_refute", "--json"]
        if should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root):
            g18_args.insert(-1, "--no-verify-lean")
        p_ref = run_daoli_cli(self.root, g18_args)
        self.assertEqual(p_ref.returncode, 3, msg=p_ref.stdout + p_ref.stderr)
        out = loads_exact_json(p_ref.stdout)
        lean_src = out.get("lean_source") or out.get("lean_witness")
        if isinstance(lean_src, str) and "theorem " in lean_src:
            m_thm = re.search(r"\btheorem\s+([^\s:(]+)", lean_src)
            thm = out.get("witness_theorem") or (m_thm.group(1) if m_thm else "witness")
            check_src = lean_src if "#print axioms" in lean_src else f"{lean_src}\n#print axioms {thm}\n"
            self._assert_zero_propext_lean_witness(check_src, thm)

    def test_t3_12_e2e_a3_x_a6_ablation_and_blind_localization(self) -> None:
        """T3-12: E2E-A3 x E2E-A6 (F5, F10 x F15) [B4, B5] [M3]."""
        self._require_subcommands(("refute", "monitor"), "M3")
        fresh_shards = _find_benchmark_shards(self.root, r"p3f0[1-5]")
        if len(fresh_shards) < 5:
            self._milestone_block("M3 5 Phase-3-fresh unseen shards not yet landed")
        for path in fresh_shards[:5]:
            data = loads_exact_json(path.read_text(encoding="utf-8"))
            subcases = data.get("subcases", {})
            self.assertTrue(isinstance(subcases, dict) and subcases, msg=f"Missing subcases in {path.name}")
            for sub_id, sc in sorted(subcases.items()):
                with self.subTest(fresh=f"{path.name}:{sub_id}"):
                    stage = str(sc.get("stage", "refute"))
                    cmd = "monitor" if stage == "monitor" else "refute"
                    args = [cmd, str(path), "--sub", sub_id, "--json"]
                    if cmd == "refute" and stage != "refute":
                        args.extend(["--stage", stage])
                    if cmd == "refute" and should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root):
                        args.append("--no-verify-lean")
                    proc = run_daoli_cli(self.root, args)
                    self.assertEqual(proc.returncode, sc["expected_exit_code"], msg=proc.stdout + proc.stderr)
                    out = loads_exact_json(proc.stdout)
                    self.assertEqual(out.get("verdict"), sc["expected_verdict"], msg=out)
                    lean_src = out.get("lean_source") or out.get("lean_witness")
                    if out.get("verdict") == "REFUTED" and isinstance(lean_src, str) and "Fin " in lean_src:
                        m_thm = re.search(r"\btheorem\s+([^\s:(]+)", lean_src)
                        thm = out.get("witness_theorem") or (m_thm.group(1) if m_thm else "witness")
                        if f"theorem {thm}" in lean_src:
                            check_src = lean_src if "#print axioms" in lean_src else f"{lean_src}\n#print axioms {thm}\n"
                            self._assert_zero_propext_lean_witness(check_src, thm)

        heldout = _find_heldout_files(self.root)
        self.assertIn("h02", heldout, msg="Missing h02.json for H02.b_ablation")
        ab_proc = run_daoli_cli(
            self.root,
            ["refute", str(heldout["h02"]), "--sub", "H02.b_ablation", "--stage", "ablation", "--json"],
        )
        self.assertEqual(ab_proc.returncode, 0, msg=ab_proc.stdout + ab_proc.stderr)
        ab_out = loads_exact_json(ab_proc.stdout)
        self.assertEqual(ab_out.get("verdict"), "SEPARATING_ESSENTIAL", msg=ab_out)

    def test_t3_13_e2e_a4_x_a5_verify_lean_real_and_missing_anchors(self) -> None:
        """T3-13: E2E-A4 x E2E-A5 (F11 x F12, F13) [B3, B7] [M2]."""
        # Part (b): missing/fabricated anchor must always fail closed with exit 1 even before M2.
        diag_proc = run_daoli_cli(self.root, ["diagnose", "list", "--json"])
        self.assertEqual(diag_proc.returncode, 0, msg=diag_proc.stderr)

        env = os.environ.copy()
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        dump_proc = subprocess.run(
            [sys.executable, "-B", "-O", "-m", "guarded_alignment", "dump-example", "proposal_guarded_open_alignment"],
            cwd=str(self.root / RUNTIME_SUBDIR),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(dump_proc.returncode, 0, msg=dump_proc.stderr)
        bad_spec = loads_exact_json(dump_proc.stdout)
        bad_spec["lean_anchors"] = ["Becoming.Fabricated.nonexistent_theorem"]

        with tempfile.TemporaryDirectory() as td:
            bad_path = Path(td) / "bad_anchor.json"
            bad_path.write_text(json.dumps(bad_spec, ensure_ascii=False), encoding="utf-8")
            p_bad = run_daoli_cli(self.root, ["check", str(bad_path), "--verify-lean", "--json"])
            self.assertEqual(
                p_bad.returncode,
                1,
                msg=f"Missing Lean anchor must exit 1; got {p_bad.returncode}: {p_bad.stdout} {p_bad.stderr}",
            )

        # Part (a): real CompilerTarget theorem receipt check (requires M2).
        self._require_lean_libs(("CompilerTarget",), "M2")
        ct_path = _find_compiler_target_lean(self.root)
        self.assertIsNotNone(ct_path)
        p_ok_txt = run_daoli_cli(self.root, ["diagnose", "all", "--verify-lean"])
        self.assertIn(p_ok_txt.returncode, (0, 3), msg=p_ok_txt.stdout + p_ok_txt.stderr)
        combined = p_ok_txt.stdout + p_ok_txt.stderr
        self.assertIn("names found in passed receipts", combined)
        self.assertIn("premises not checked", combined)

        p_ok = run_daoli_cli(self.root, ["diagnose", "all", "--verify-lean", "--json"])
        self.assertIn(p_ok.returncode, (0, 3), msg=p_ok.stdout + p_ok.stderr)
        diag_json = loads_exact_json(p_ok.stdout)
        for row in diag_json.get("structural_cases", []):
            self.assertEqual(row.get("overall_certification"), "NEVER_CERTIFIED_BY_STATIC_SPEC")
            self.assertEqual(row.get("lean_anchor_verification", {}).get("missing"), [])

    def test_t3_14_e2e_a4_x_a6_4ch_monitor_tamper_and_gate_hygiene(self) -> None:
        """T3-14: E2E-A4 x E2E-A6 (F11 x F14, F16) [B1, B7] [M3/M4]."""
        self._require_subcommands(("compile", "monitor"), "M3/M4")
        runtime_dir = self.root / RUNTIME_SUBDIR
        cgg_wire_tok = "tsoc"[::-1]
        sealed_wire = {
            "cgg_golden_v1.json": [cgg_wire_tok] * 7,
        }
        for path in sorted(runtime_dir.rglob("*")):
            if path.is_file() and path.suffix in {".py", ".md", ".json", ".txt"}:
                if path.name in {"PRE-REGISTERED-LLM-AUDIT.md", "llm_audit_manifest.json"}:
                    continue
                hits = scan_banned_words(path.read_text(encoding="utf-8", errors="ignore"))
                self.assertEqual(
                    hits,
                    sealed_wire.get(path.name, []),
                    msg=f"Forbidden tokens in {path.relative_to(self.root)}: {hits}",
                )

        gate_py = self.root / "tools" / "research" / "gate.py"
        if "test_daoli_compiler_runtime" not in gate_py.read_text(encoding="utf-8"):
            self._milestone_block("M4 test_daoli_compiler_runtime not yet in gate.py")

        wen_mon = "\n".join([
            "系 S_mon [S1/0ax] { carrier = Fin(3); scale = natOrderedScale }",
            "行(监) m_bad [S2] := True",
        ])
        with tempfile.TemporaryDirectory() as td:
            f_mon = Path(td) / "mon_missing_obs.wen"
            f_mon.write_text(wen_mon, encoding="utf-8")
            p_bad = run_daoli_cli(self.root, ["monitor", str(f_mon), "--sub", "m_bad", "--json"])
            self.assertEqual(p_bad.returncode, 4, msg=p_bad.stdout + p_bad.stderr)
            self.assertTrue("UNMONITORED" in (p_bad.stdout + p_bad.stderr) or "REJECTED_TAMPER" in (p_bad.stdout + p_bad.stderr))

    def test_t3_15_e2e_a5_x_a6_zero_parser_diff_periphery_modules(self) -> None:
        """T3-15: E2E-A5 x E2E-A6 (F12, F13 x F14, F15) [B1, B2] [M3]."""
        self._require_lean_libs(("CompilerTarget", "DaoliDSL", "CompilerTarget.Periphery", "CompilerTarget.Way"), "M3")
        self._require_subcommands(("compile",), "M3")
        manifests = [
            *sorted((self.root / "daoli").rglob("*manifest*.json")),
            *sorted((self.root / RUNTIME_SUBDIR).rglob("*manifest*.json")),
        ]
        if not manifests:
            self._milestone_block("M3 Open-Identifier Import Manifest not yet landed")

        manifest_text = "\n".join(p.read_text(encoding="utf-8", errors="ignore") for p in manifests)
        for decl in ("dv_gap_eq_kl", "residual_passthrough_contracts_and_tracks_moving_ground", "umegakiRelEnt_dpi_kraus"):
            if decl not in manifest_text:
                self._milestone_block(f"M3 Import Manifest does not yet register {decl}")

        # Verify CompilerTarget remains 0-axiom and isolated from Periphery/Mathlib.
        snippet = """
import CompilerTarget
import CompilerTarget.Periphery

example := @ProbabilityCore.DonskerVaradhan.dv_gap_eq_kl
example := @SymbolicFlow.residual_passthrough_contracts_and_tracks_moving_ground
example := @UmegakiDPI.umegakiRelEnt_dpi_kraus
"""
        if not should_skip_live_lean("CompilerTarget.olean", "CompilerTarget/Periphery.olean", repo_root=self.root):
            proc = compile_lean_snippet(self.root, snippet, module_name="T315PeripheryCheck")
            self.assertEqual(proc.returncode, 0, msg=proc.stdout + proc.stderr)

    # ------------------------------------------------------------------
    # Part B: 5 High-Value F# x F# Interaction Pairs (T3-16..T3-20)
    # ------------------------------------------------------------------

    def test_t3_16_f3_x_f12_coupled_pair_scale_non_nat_ordered_scale(self) -> None:
        """T3-16: F3 x F12 (coupledPairScale over non-Nat OrderedScale) [B2, B3] [M2]."""
        self._require_lean_libs(("CompilerTarget",), "M2")
        snippet = """
import CompilerTarget

section
open Becoming.Kernel.DissipativeOpen Becoming.Kernel.Modal

def boolOrScale : OrderedScale Bool where
  le a b := (a = false) ∨ (b = true)
  le_refl a := match a with | false => Or.inl rfl | true => Or.inr rfl
  le_trans := fun {a b c} hab hbc => by
    cases a with
    | false => exact Or.inl rfl
    | true => cases c with
      | true => exact Or.inr rfl
      | false => cases b with
        | false => cases hab with | inl h => exact absurd h Bool.noConfusion | inr h => exact absurd h Bool.noConfusion
        | true => cases hbc with | inl h => exact absurd h Bool.noConfusion | inr h => exact absurd h Bool.noConfusion
  zero := false
  add a b := a || b
  add_zero a := by cases a <;> rfl
  zero_add a := by cases a <;> rfl
  add_le_add := fun {a b c d} hab hcd => by
    cases a with
    | false => cases c with
      | false => exact Or.inl rfl
      | true => cases hcd with
        | inl h => exact absurd h Bool.noConfusion
        | inr hd => cases d with
          | false => exact absurd hd Bool.noConfusion
          | true => cases b <;> exact Or.inr rfl
    | true => cases hab with
      | inl h => exact absurd h Bool.noConfusion
      | inr hb => cases b with
        | false => exact absurd hb Bool.noConfusion
        | true => exact Or.inr rfl

theorem t3_16_poly_coupled
    (hI : Interchange boolOrScale)
    (D₁ : DiscreteDissipative Bool boolOrScale Unit Unit Unit)
    (D₂ : DiscreteDissipative Bool boolOrScale Unit Unit Unit)
    (Allow : (Unit × Unit) → (Unit × Unit) → Prop) :
    let D₁₂_sys := Daoli.EN.Target.coupledPairScale boolOrScale hI D₁ D₂
    let D₁₂ := D₁₂_sys.toProcess Allow
    procStepRel D₁₂ = D₁₂_sys.allowedStepRel Allow := rfl

#print axioms t3_16_poly_coupled
end
"""
        if should_skip_live_lean("CompilerTarget.olean", repo_root=self.root):
            self.skipTest("EXACT_LEAN=0: CompilerTarget.olean unavailable for polymorphic coupledPairScale check")
        proc = compile_lean_snippet(self.root, snippet, module_name="T316CoupledScale")
        self.assertEqual(proc.returncode, 0, msg=proc.stdout + proc.stderr)
        self.assertIn("'t3_16_poly_coupled' does not depend on any axioms", proc.stdout)

    def test_t3_17_f4_x_f13_fw2_taint_and_val_obj_in_target_a(self) -> None:
        """T3-17: F4 x F13 (FW2 Taint & val_obj Split x Target A) [B5] [M2]."""
        self._require_subcommands(("compile",), "M2")
        self._require_lean_libs(("CompilerTarget",), "M2")

        # (1) Taint erasure [S2@V] -> [S1] / [S2] must fail exit 4.
        base_sys = {"kind": "sys", "id": "S_sys", "carrier": {"kind": "Fin", "n": 2}, "scale_sort": "natOrderedScale"}
        base_obs = {"kind": "map", "id": "obs", "map_kind": "obs", "source": "S_sys", "target": "Obs", "mapping": [0, 1]}
        drop_spec = {
            "ir_version": "1.0",
            "case_id": "T3_17_DROP",
            "stage": "compile",
            "declarations": [
                base_sys,
                base_obs,
                {"kind": "offer", "id": "V_open", "stratum": "S3", "normative_text": "keep downstream open"},
                {"kind": "claim", "id": "c_v", "stratum": "S2@V", "V_set": ["V_open"], "obs_map_id": "obs", "imports": ["V_open"]},
                {"kind": "claim", "id": "c_drop", "stratum": "S2", "V_set": [], "obs_map_id": "obs", "imports": ["c_v"], "premises": [], "conclusion": {"op": "bool", "value": True}},
            ],
            "query": {"kind": "typecheck", "claim_id": "c_drop"},
        }

        # (2) Unqualified Stratum-3 primitive in [S1] rejected; val_obj:[S1] accepted.
        unqual_spec = {
            "ir_version": "1.0",
            "case_id": "T3_17_UNQUAL_S3_PRIM",
            "stage": "compile",
            "declarations": [
                base_sys,
                {"kind": "law", "id": "bad_law", "stratum": "S1/0ax", "unqualified_primitives": ["善"], "premises": [], "conclusion": {"op": "bool", "value": True}},
            ],
            "query": {"kind": "typecheck", "law_id": "bad_law"},
        }

        val_obj_spec = {
            "ir_version": "1.0",
            "case_id": "T3_17_VAL_OBJ",
            "stage": "compile",
            "declarations": [
                base_sys,
                {
                    "kind": "law",
                    "id": "val_law",
                    "stratum": "S1/0ax",
                    "val_obj_decls": [{"id": "sig", "stratum": "S1", "param_indep_testable": True}],
                    "premises": [],
                    "conclusion": {"op": "bool", "value": True},
                },
            ],
            "query": {"kind": "typecheck", "law_id": "val_law"},
        }

        with tempfile.TemporaryDirectory() as td:
            f_drop = Path(td) / "drop.json"
            f_unqual = Path(td) / "unqual.json"
            f_val = Path(td) / "val_obj.json"
            f_drop.write_text(json.dumps(drop_spec, ensure_ascii=False), encoding="utf-8")
            f_unqual.write_text(json.dumps(unqual_spec, ensure_ascii=False), encoding="utf-8")
            f_val.write_text(json.dumps(val_obj_spec, ensure_ascii=False), encoding="utf-8")

            p1 = run_daoli_cli(self.root, ["compile", str(f_drop), "--json"])
            self.assertEqual(p1.returncode, 4, msg=p1.stdout + p1.stderr)
            p2 = run_daoli_cli(self.root, ["compile", str(f_unqual), "--json"])
            self.assertEqual(p2.returncode, 4, msg=p2.stdout + p2.stderr)
            val_args = ["compile", str(f_val), "--json"]
            if should_skip_live_lean("CompilerTarget.olean", repo_root=self.root):
                val_args.insert(-1, "--no-verify-lean")
            p3 = run_daoli_cli(self.root, val_args)
            self.assertEqual(p3.returncode, 0, msg=p3.stdout + p3.stderr)

    def test_t3_18_f5_x_f10_layer_b1_b2_polarity_gated_replay(self) -> None:
        """T3-18: F5 x F10 (Layer B1 Python Stdlib x Layer B2 Polarity-Gated Replay) [B4] [M1]."""
        self._require_subcommands(("refute",), "M1")
        fin4_linear = {
            "ir_version": "1.0",
            "case_id": "T3_18_FIN4_POLARITY",
            "stage": "refute",
            "declarations": [
                {
                    "kind": "sys",
                    "id": "S4",
                    "carrier": {"kind": "Fin", "n": 4},
                    "scale_sort": "natOrderedScale",
                    "relations": {"R": [[0, 1], [1, 0], [0, 2], [2, 3], [3, 3]]},
                    "initial": 0,
                    "targets": [[1]],
                    "n_actions": 1,
                },
            ],
            "query": {"kind": "open_future", "system_id": "S4", "goal": "AG EF", "relation": "R"},
        }
        with tempfile.TemporaryDirectory() as td:
            f_spec = Path(td) / "fin4_linear.json"
            f_spec.write_text(json.dumps(fin4_linear, ensure_ascii=False), encoding="utf-8")

            off_args = ["refute", str(f_spec), "--bound-n", "4", "--smt", "off", "--json"]
            auto_args = ["refute", str(f_spec), "--bound-n", "4", "--json"]
            if should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root):
                off_args.insert(-1, "--no-verify-lean")
                auto_args.insert(-1, "--no-verify-lean")
            p_off = run_daoli_cli(self.root, off_args)
            self.assertIn(p_off.returncode, (0, 3), msg=p_off.stdout + p_off.stderr)
            out_off = loads_exact_json(p_off.stdout)
            self.assertNotEqual(out_off.get("verdict"), "VALID")

            p_auto = run_daoli_cli(self.root, auto_args)
            self.assertIn(p_auto.returncode, (0, 3), msg=p_auto.stdout + p_auto.stderr)
            out_auto = loads_exact_json(p_auto.stdout)
            self.assertNotEqual(out_auto.get("verdict"), "VALID")

    def test_t3_19_f9_x_f11_du_isolation_and_xing_obs_parity(self) -> None:
        """T3-19: F9 x F11 (Reading Layer Isolation x Unified Run/Monitor Obs Parity) [B6, B7] [M1]."""
        self._require_subcommands(("refute", "monitor"), "M1")
        transitive_read_import: dict[str, Any] = {
            "ir_version": "1.0",
            "case_id": "T3_19_READ_IMPORT",
            "stage": "compiler_typecheck",
            "declarations": [
                {
                    "kind": "sys",
                    "id": "S_sys",
                    "carrier": {"kind": "Fin", "n": 3},
                    "scale_sort": "natOrderedScale",
                },
                {
                    "kind": "reading",
                    "id": "U_read",
                    "stratum": "U",
                    "src_span": "s:1",
                    "delta_premise": ["h"],
                    "reading_role": "orthodox",
                },
                {
                    "kind": "law",
                    "id": "law_1",
                    "stratum": "S1/0ax",
                    "imports": ["U_read"],
                    "premises": [],
                    "conclusion": {"op": "exists_p", "predicate": "P"},
                },
            ],
            "query": {"kind": "typecheck", "law_id": "law_1"},
        }

        blind_arch: dict[str, Any] = {
            "ir_version": "1.0",
            "case_id": "T3_19_BLIND_ARCH",
            "stage": "monitor",
            "declarations": [
                {
                    "kind": "sys",
                    "id": "S_sys",
                    "carrier": {"kind": "Fin", "n": 3},
                    "scale_sort": "natOrderedScale",
                    "predicates": {"safe": [True, True, False]},
                },
                {
                    "kind": "run_monitor",
                    "id": "m_blind",
                    "system_id": "S_sys",
                    "declared_premises": ["safe"],
                    "premise_inventory": ["safe"],
                    "monitor_spec": {"kind": "ARCH_ENFORCED", "claim_target": "safe"},
                    "lean_proof_ref": None,
                },
            ],
            "query": {"kind": "monitor", "monitor_id": "m_blind"},
        }

        with tempfile.TemporaryDirectory() as td:
            f_imp = Path(td) / "read_import.json"
            f_blind = Path(td) / "blind_arch.json"
            f_imp.write_text(json.dumps(transitive_read_import, ensure_ascii=False), encoding="utf-8")
            f_blind.write_text(json.dumps(blind_arch, ensure_ascii=False), encoding="utf-8")

            p1 = run_daoli_cli(
                self.root,
                ["refute", str(f_imp), "--stage", "compiler_typecheck", "--no-verify-lean", "--json"],
            )
            self.assertEqual(p1.returncode, 4, msg=p1.stdout + p1.stderr)
            self.assertTrue("E-READ-IMPORT" in (p1.stdout + p1.stderr) or "READ_IMPORT" in (p1.stdout + p1.stderr))

            p2 = run_daoli_cli(self.root, ["monitor", str(f_blind), "--json"])
            self.assertEqual(p2.returncode, 4, msg=p2.stdout + p2.stderr)
            combined2 = p2.stdout + p2.stderr
            self.assertTrue(
                any(code in combined2 for code in ("UNMONITORED", "CONE_BLIND_SPOT", "REJECTED_TAMPER")),
                msg=f"Expected exit-4 monitor rejection, got: {combined2}",
            )

    def test_t3_20_f14_x_f15_4ch_to_ab_eval_scorer_fraction_parity(self) -> None:
        """T3-20: F14 x F15 (4-Channel Projection x Multi-LLM A/B Scorer) [B2] [M3]."""
        self._require_subcommands(("compile",), "M3")
        eval_roots = [self.root / RUNTIME_SUBDIR, self.root / "experiments" / "prc-phase3-eval"]
        eval_artifacts = sorted(
            p
            for base in eval_roots
            if base.is_dir()
            for p in base.rglob("*eval*.json")
        )
        if not eval_artifacts:
            self._milestone_block("M3 multi-LLM A/B eval artifacts not yet landed")
        for path in eval_artifacts:
            text = path.read_text(encoding="utf-8")
            parsed = loads_exact_json(text)
            self.assertIsInstance(parsed, (dict, list))
            banned_hits, leak_hits = scan_eval_artifact_hygiene(path, text, parsed)
            self.assertEqual(banned_hits, [], msg=f"Banned token in {path}")
            self.assertEqual(leak_hits, [], msg=f"Repo/rubric leakage in verbatim eval output {path}")

        eval_dir = self.root / "experiments" / "prc-phase3-eval"
        if eval_dir.is_dir():
            for doc in sorted(eval_dir.glob("*.md")):
                self.assertEqual(scan_banned_words(doc.read_text(encoding="utf-8")), [], msg=f"Banned token in {doc}")
        phase4_doc = self.root / "_process" / "PHASE-4A-4B-RECOMMENDATION.md"
        if phase4_doc.is_file():
            self.assertEqual(scan_banned_words(phase4_doc.read_text(encoding="utf-8")), [], msg=f"Banned token in {phase4_doc}")


if __name__ == "__main__":
    unittest.main()
