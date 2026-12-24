#!/usr/bin/env python3
"""Focused unit tests for the 6 permanent guardrails in wen/scripts/cutover_verify.py
and non-vacuous nanoda-receipts-v3 verification.

Pure Python 3.11+ stdlib only; safe under `python3 -B -O` (zero bare asserts, zero floats).
"""
from __future__ import annotations

import ast
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))


def _load_module(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Cannot load {path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


CV = _load_module("cutover_verify_under_test", REPO_ROOT / "wen" / "scripts" / "cutover_verify.py")
NANODA = _load_module(
    "nanoda_generate_receipts_under_test",
    REPO_ROOT / "empirical" / "mirror" / "nanoda-receipts-v3" / "generate_receipts.py",
)


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _init_temp_git_repo(tmp: Path) -> str:
    """Create a tiny git repo with one committed live file mirror/mirror_core.py and return commit SHA."""
    subprocess.run(["git", "init", "-q"], cwd=tmp, check=True)
    subprocess.run(["git", "config", "user.email", "test@example.invalid"], cwd=tmp, check=True)
    subprocess.run(["git", "config", "user.name", "Test"], cwd=tmp, check=True)
    mf = tmp / "mirror" / "mirror_core.py"
    mf.parent.mkdir(parents=True, exist_ok=True)
    mf.write_text("VALUE = 1\n", encoding="utf-8")
    subprocess.run(["git", "add", "mirror/mirror_core.py"], cwd=tmp, check=True)
    subprocess.run(["git", "commit", "-q", "-m", "init"], cwd=tmp, check=True)
    cp = subprocess.run(
        ["git", "rev-parse", "HEAD"], cwd=tmp, capture_output=True, text=True, check=True
    )
    return cp.stdout.strip()


def _minimal_tests_en(
    *,
    lead_total: int = 2,
    lead_failed: int = 1,
    lead_mixed: int = 1,
    duplicate_anchor: bool = False,
    duplicate_trial: bool = False,
) -> str:
    second_anchor = "trial-alpha" if duplicate_anchor else "trial-beta"
    second_name = "ALPHA" if duplicate_trial else "BETA"
    return (
        "# Tests\n\n"
        f"There are {lead_total} entries ({lead_failed} failed; {lead_mixed} mixed; "
        "0 refused before scoring; 0 decided nothing; 0 partly passed; 0 not rejected; "
        "0 passed; 0 decided by a registered rule; 0 reported without a verdict; "
        "0 frozen, not run; 0 held; 0 dropped; 0 no prediction of the account), as of 23 December 2026.\n\n"
        "## Failed\n\n"
        "| Test | Thesis | Frozen | Run | Plain-language interpretation | In its folder's words |\n"
        "|---|---|---|---|---|---|\n"
        '| [**ALPHA**](a/RESULTS.md)<a id="trial-alpha"></a> | — | 2026-12-22 | 2026-12-22 | fail | "fail" |\n\n'
        "## Mixed\n\n"
        "| Test | Thesis | Frozen | Run | Plain-language interpretation | In its folder's words |\n"
        "|---|---|---|---|---|---|\n"
        f'| [**{second_name}**](b/RESULTS.md)<a id="{second_anchor}"></a> | — | 2026-12-22 | 2026-12-22 | mix | "mix" |\n'
    )


def _minimal_tests_zh(*, lead_scored: int = 2, lead_total: int = 2) -> str:
    return (
        "# 检验\n\n"
        f"这里按结局列出已经评分的 {lead_scored} 项，未通过的在前"
        f"（全部 {lead_total} 项中：「未通过」1，「有通过，有未通过」1，「评分之前被拒绝」0，"
        "「什么也没有判定」0，「部分通过」0，「未被拒绝」0，「通过」0，「由登记的规则判定」0；"
        "此外「只作报告、没有判定」0，「已冻结、尚未运行」0，「暂缓、未冻结」0，「运行之前放弃」0，「并非本论的预测」0）。\n\n"
        "## 未通过\n\n"
        "| 检验 | 论题 | 冻结 | 运行 | 结果解读 |\n"
        "|---|---|---|---|---|\n"
        '| [**ALPHA**](a/RESULTS.md)<a id="trial-alpha"></a> | — | 2026-12-22 | 2026-12-22 | fail |\n\n'
        "## 有通过，有未通过\n\n"
        "| 检验 | 论题 | 冻结 | 运行 | 结果解读 |\n"
        "|---|---|---|---|---|\n"
        '| [**BETA**](b/RESULTS.md)<a id="trial-beta"></a> | — | 2026-12-22 | 2026-12-22 | mix |\n'
    )


def _make_nanoda_fixture(tmp: Path, *, stale_source: bool = False, zero_current: bool = False) -> Path:
    """Create a self-contained temp repo with one strict Lean module + nanoda-v3 receipt."""
    formal = tmp / "formal"
    (formal / "Dao" / "Core").mkdir(parents=True, exist_ok=True)
    (formal / "lean-toolchain").write_text("leanprover/lean4:v4.30.0-rc2\n", encoding="utf-8")
    (formal / "lakefile.toml").write_text('name = "dao"\n', encoding="utf-8")
    (formal / "lake-manifest.json").write_text("{}\n", encoding="utf-8")
    (formal / "layers.toml").write_text(
        '[policy]\nzero_axiom_prefixes = ["Dao.Core"]\n[policy.prefix_tiers]\n"Dao.Core.Sample" = "spine"\n',
        encoding="utf-8",
    )
    mod_file = formal / "Dao" / "Core" / "Sample.lean"
    mod_file.write_text("theorem sample_ok : True := trivial\n", encoding="utf-8")
    (formal / "INDEX.md").write_text(
        "# Formal Module Index\n\n"
        "## All Modules\n\n"
        "| Module | Rank | Sub-namespace | Axiom Tier | Contracts | Lifecycle | Pin Tags |\n"
        "|---|---|---|---|---|---|---|\n"
        "| [`Dao.Core.Sample`](Dao/Core/Sample.lean) | R0 Core | (flat) | 0-ax strict `#[]` | — | spine | `nanoda-v3` |\n",
        encoding="utf-8",
    )

    tree = NANODA.Tree(tmp)
    binding = tree.binding("Dao.Core.Sample")
    tools = {
        "nanoda_bin": "nanoda_bin 0.4.33",
        "nanoda_bin_sha256": "a" * 64,
        "lean4export_sha256": "b" * 64,
        "lean_toolchain": "leanprover/lean4:v4.30.0-rc2",
    }
    entries = {}
    if not zero_current:
        entries["Dao.Core.Sample"] = {
            "module": "Dao.Core.Sample",
            **binding,
            "status": NANODA.VERIFIED,
            "named_declarations": 1,
            "named_declarations_sha256": "c" * 64,
            "export_sha256": "d" * 64,
            "checked_declarations": 1,
            "axioms": [],
            "checker_output": "Checked 1 declarations with no errors",
        }
    bundle = NANODA.make_bundle(tmp, tools, entries)
    receipt_path = tmp / "empirical" / "mirror" / "nanoda-receipts-v3" / "strict_module_receipts.json"
    NANODA.write_bundle(receipt_path, bundle)
    if stale_source:
        mod_file.write_text("theorem sample_ok : True := trivial\n-- edited\n", encoding="utf-8")
    return receipt_path


class TestCutoverVerifyGuards(unittest.TestCase):
    # ---- Guard 1: freeze_spec_live_code_guard (Disease 1) ----

    def test_guard1_rejects_working_tree_live_code_pin(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            spec = root / "empirical" / "mirror" / "bad-exp" / "FREEZE-SPEC.json"
            spec.parent.mkdir(parents=True, exist_ok=True)
            spec.write_text(
                json.dumps(
                    {
                        "locked_sha256": {
                            "mirror/mirror_core.py": "a" * 64,
                            "empirical/mirror/bad-exp/corpus.json": "b" * 64,
                        }
                    }
                ),
                encoding="utf-8",
            )
            res = CV.check_freeze_spec_live_code_guard(root)
            self.assertFalse(res["ok"])
            self.assertEqual(res["working_tree_live_pin_violations_count"], 1)
            self.assertEqual(res["working_tree_live_pin_violations"][0]["path"], "mirror/mirror_core.py")

    def test_guard1_accepts_verified_git_show_code_snapshot_pins(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            commit = _init_temp_git_repo(root)
            expected_sha = _sha256_bytes(b"VALUE = 1\n")
            # Live working tree can evolve freely without breaking historical snapshot pin!
            (root / "mirror" / "mirror_core.py").write_text("VALUE = 2\n", encoding="utf-8")
            spec = root / "empirical" / "mirror" / "good-exp" / "FREEZE-SPEC.json"
            spec.parent.mkdir(parents=True, exist_ok=True)
            spec.write_text(
                json.dumps(
                    {
                        "locked_sha256": {
                            "empirical/mirror/good-exp/corpus.json": "b" * 64,
                        },
                        "code_snapshot_pins": {
                            "git_commit": commit,
                            "verification_method": "git_show_sha256",
                            "files": {"mirror/mirror_core.py": expected_sha},
                        },
                    }
                ),
                encoding="utf-8",
            )
            res = CV.check_freeze_spec_live_code_guard(root)
            self.assertTrue(res["ok"], res)
            self.assertEqual(res["code_snapshot_pins_verified"], 1)

    def test_guard1_rejects_mismatched_code_snapshot_pin_sha(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            commit = _init_temp_git_repo(root)
            spec = root / "empirical" / "mirror" / "bad-snap" / "FREEZE-SPEC.json"
            spec.parent.mkdir(parents=True, exist_ok=True)
            spec.write_text(
                json.dumps(
                    {
                        "code_snapshot_pins": {
                            "git_commit": commit,
                            "verification_method": "git_show_sha256",
                            "files": {"mirror/mirror_core.py": "0" * 64},
                        }
                    }
                ),
                encoding="utf-8",
            )
            res = CV.check_freeze_spec_live_code_guard(root)
            self.assertFalse(res["ok"])
            self.assertTrue(any("SHA-256 mismatch" in e for e in res["snapshot_errors"]))

    def test_guard1_rejects_nested_code_snapshot_pins_and_non_git_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            # Nested code_snapshot_pins must NOT bypass working-tree live-code pin scan
            spec = root / "empirical" / "mirror" / "nested-bypass" / "FREEZE-SPEC.json"
            spec.parent.mkdir(parents=True, exist_ok=True)
            spec.write_text(
                json.dumps(
                    {
                        "files": {
                            "code_snapshot_pins": {
                                "mirror/cli.py": "a" * 64,
                            }
                        }
                    }
                ),
                encoding="utf-8",
            )
            res = CV.check_freeze_spec_live_code_guard(root)
            self.assertFalse(res["ok"])
            self.assertEqual(res["working_tree_live_pin_violations_count"], 1)
            self.assertEqual(res["working_tree_live_pin_violations"][0]["path"], "mirror/cli.py")

        with tempfile.TemporaryDirectory() as td:
            # Top-level code_snapshot_pins without .git must fail closed (never vacuously verify)
            root = Path(td)
            spec = root / "empirical" / "mirror" / "no-git" / "FREEZE-SPEC.json"
            spec.parent.mkdir(parents=True, exist_ok=True)
            spec.write_text(
                json.dumps(
                    {
                        "code_snapshot_pins": {
                            "git_commit": "0123456789abcdef",
                            "verification_method": "git_show_sha256",
                            "files": {"mirror/mirror_core.py": "a" * 64},
                        }
                    }
                ),
                encoding="utf-8",
            )
            res_nogit = CV.check_freeze_spec_live_code_guard(root)
            self.assertFalse(res_nogit["ok"])
            self.assertEqual(res_nogit["code_snapshot_pins_verified"], 0)
            self.assertTrue(any("without .git" in e for e in res_nogit["snapshot_errors"]))

    # ---- Guard 2: doc_ssot_sync (Disease 2) ----

    def test_guard2_doc_ssot_sync_fails_on_nonzero_and_passes_on_zero(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            script = root / "formal" / "scripts" / "sync_formal_docs.py"
            script.parent.mkdir(parents=True, exist_ok=True)
            script.write_text("import sys; sys.exit(1)\n", encoding="utf-8")
            res_fail = CV.check_doc_ssot_sync(root)
            self.assertFalse(res_fail["ok"])
            self.assertEqual(res_fail["rc"], 1)

            script.write_text("import sys; sys.exit(0)\n", encoding="utf-8")
            res_ok = CV.check_doc_ssot_sync(root)
            self.assertTrue(res_ok["ok"])
            self.assertEqual(res_ok["rc"], 0)

    # ---- Guard 3: tests_ledger_integrity (Disease 3) ----

    def test_guard3_passes_on_real_repo_tests_ledgers(self) -> None:
        res = CV.check_tests_ledger_integrity(REPO_ROOT)
        self.assertTrue(res["ok"], res)
        # The check itself compares each total with the parsed rows, so no count is fixed here:
        # a fixed one goes stale with every new trial.
        self.assertGreater(res["en_lead_total"], 0)
        self.assertEqual(res["zh_lead_total"], res["en_lead_total"])
        self.assertGreater(res["zh_scored_rows"], 0)

    def test_guard3_rejects_duplicate_anchor_and_wrong_count(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            emp = root / "empirical"
            emp.mkdir(parents=True, exist_ok=True)
            # Valid fixture passes
            (emp / "TESTS.md").write_text(_minimal_tests_en(), encoding="utf-8")
            (emp / "TESTS.zh.md").write_text(_minimal_tests_zh(), encoding="utf-8")
            self.assertTrue(CV.check_tests_ledger_integrity(root)["ok"])

            # Duplicate anchor fails
            (emp / "TESTS.md").write_text(_minimal_tests_en(duplicate_anchor=True), encoding="utf-8")
            res_dup = CV.check_tests_ledger_integrity(root)
            self.assertFalse(res_dup["ok"])
            self.assertTrue(any("duplicate anchor" in e for e in res_dup["errors"]))

            # Duplicate trial ID fails
            (emp / "TESTS.md").write_text(_minimal_tests_en(duplicate_trial=True), encoding="utf-8")
            res_tid = CV.check_tests_ledger_integrity(root)
            self.assertFalse(res_tid["ok"])
            self.assertTrue(any("duplicate trial" in e for e in res_tid["errors"]))

            # Wrong lead count fails
            (emp / "TESTS.md").write_text(_minimal_tests_en(lead_total=3, lead_failed=2), encoding="utf-8")
            res_cnt = CV.check_tests_ledger_integrity(root)
            self.assertFalse(res_cnt["ok"])
            self.assertTrue(any("lead claims 2" in e for e in res_cnt["errors"]))

    # ---- Guard 4: nanoda_receipts non-vacuous (Disease 3) ----

    def test_guard4_nanoda_fails_on_zero_current_and_stale_indexed_module(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            rp = _make_nanoda_fixture(root, zero_current=True)
            self.assertEqual(NANODA.report(root, rp), 1)
            wrong, _ = NANODA.check_receipts(root, rp)
            self.assertTrue(any("0 modules verified and current" in w for w in wrong), wrong)
            self.assertTrue(any("Dao.Core.Sample" in w and "missing" in w for w in wrong), wrong)

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            rp = _make_nanoda_fixture(root, stale_source=True)
            self.assertEqual(NANODA.report(root, rp), 1)
            wrong, _ = NANODA.check_receipts(root, rp)
            self.assertTrue(any("Dao.Core.Sample" in w and "stale" in w for w in wrong), wrong)

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            rp = _make_nanoda_fixture(root, stale_source=False, zero_current=False)
            self.assertEqual(NANODA.report(root, rp), 0)

    def test_guard4_stale_spine_receipt_stays_red_after_the_index_is_regenerated(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            rp = _make_nanoda_fixture(root, stale_source=True)
            index = root / "formal" / "INDEX.md"
            # What sync_formal_docs.py writes for a stale receipt. A second, current module keeps
            # the count above zero, so only the spine list can notice.
            index.write_text(index.read_text(encoding="utf-8").replace("`nanoda-v3`", "`nanoda-v3-stale`"),
                             encoding="utf-8")
            self.assertEqual(NANODA.index_nanoda_v3_modules(root), [])
            current = {"Dao.Core.Other"}
            gaps = NANODA.spine_gaps(root, current, {})
            self.assertEqual(len(gaps), 1, gaps)
            self.assertIn("Dao.Core.Sample: spine module without a current receipt", gaps[0])
            wrong, _ = NANODA.check_receipts(root, rp)
            self.assertIn(gaps[0], wrong)

            # A stated lapse is accepted, but not an empty one, an unknown one, or one that has ended.
            self.assertEqual(NANODA.spine_gaps(root, current, {"Dao.Core.Sample": "24 Dec: recheck owed"}), [])
            self.assertTrue(NANODA.spine_gaps(root, current, {"Dao.Core.Sample": " "}))
            self.assertTrue(NANODA.spine_gaps(root, {"Dao.Core.Sample"}, {"Dao.Core.Ghost": "x"}))
            self.assertTrue(NANODA.spine_gaps(root, {"Dao.Core.Sample"}, {"Dao.Core.Sample": "x"}))

            (root / "formal" / "layers.toml").write_text('[policy]\nzero_axiom_prefixes = ["Dao.Core"]\n', encoding="utf-8")
            self.assertTrue(NANODA.spine_gaps(root, {"Dao.Core.Sample"}, {}))

    # ---- Guard 5: general_bridges_ledger + verified_verdict_wasm (Disease 3) ----

    def test_guard5_general_bridges_ledger_real_and_tampered(self) -> None:
        res_real = CV.check_general_bridges_ledger(REPO_ROOT)
        self.assertTrue(res_real["ok"], res_real)
        self.assertGreaterEqual(res_real["bridges"], 63)
        self.assertGreaterEqual(res_real["bridge_files"], 18)
        self.assertGreaterEqual(res_real["dao_sources_checked"], 48)

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            lp = root / "wen" / "bridges" / "general" / "general_bridges_ledger.json"
            lp.parent.mkdir(parents=True, exist_ok=True)
            lp.write_text(json.dumps({"bridges": [], "export": {}, "dao_sources_sha256": {}}), encoding="utf-8")
            res_bad = CV.check_general_bridges_ledger(root)
            self.assertFalse(res_bad["ok"])

    def test_guard5_verified_verdict_wasm_non_silent_and_require_flag(self) -> None:
        # Static manifest check passes with explicit warning when binary is absent locally
        res_local = CV.check_verified_verdict_wasm(REPO_ROOT, require_built_wasm=False)
        self.assertTrue(res_local["ok"], res_local)
        self.assertTrue(res_local["manifest_valid"])
        if not res_local["binary_present"]:
            self.assertEqual(res_local["warning"], "binary_not_built_locally")
            res_req = CV.check_verified_verdict_wasm(REPO_ROOT, require_built_wasm=True)
            self.assertFalse(res_req["ok"])
            self.assertTrue(any("binary_not_built_locally" in e for e in res_req["errors"]))

        # Even when wasm is absent, missing Lean source or broken manifest MUST fail (never silent no-op)
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            mp = root / "wen" / "spec" / "verified_verdict_wasm_manifest.json"
            mp.parent.mkdir(parents=True, exist_ok=True)
            manifest = {
                "schema": "daoli-verified-verdict-wasm-manifest/v1",
                "module_name": "daoli_verified_verdict",
                "lean_module": "Dao.Alignment.Runtime.VerdictWasmModule",
                "lean_export": "verifiedVerdictWasmBytes",
                "dist_relpath": "wen/web/dist/daoli_verified_verdict.wasm",
                "bytes": 8,
                "sha256": _sha256_bytes(b"\x00asm\x01\x00\x00\x00"),
                "zero_imports": True,
                "zero_floats": True,
                "webassembly_validate": True,
                "exports": [{"name": "memory", "kind": "memory"}],
                "abi": {"version": "1"},
                "theorem_anchors": ["Dao.Alignment.Runtime.VerdictWasmModule.verifiedVerdictWasmBytes"],
            }
            mp.write_text(json.dumps(manifest), encoding="utf-8")
            res_missing_lean = CV.check_verified_verdict_wasm(root, require_built_wasm=False)
            self.assertFalse(res_missing_lean["ok"])
            self.assertTrue(any("Lean module source missing" in e for e in res_missing_lean["errors"]))

            # Adding Lean source makes static check pass (with warning), and adding exact wasm passes --require-built-wasm
            lean_file = root / "formal" / "Dao" / "Alignment" / "Runtime" / "VerdictWasmModule.lean"
            lean_file.parent.mkdir(parents=True, exist_ok=True)
            lean_file.write_text("def verifiedVerdictWasmBytes := []\n", encoding="utf-8")
            self.assertTrue(CV.check_verified_verdict_wasm(root, require_built_wasm=False)["ok"])
            self.assertFalse(CV.check_verified_verdict_wasm(root, require_built_wasm=True)["ok"])

            wasm_file = root / "wen" / "web" / "dist" / "daoli_verified_verdict.wasm"
            wasm_file.parent.mkdir(parents=True, exist_ok=True)
            wasm_file.write_bytes(b"\x00asm\x01\x00\x00\x00")
            self.assertTrue(CV.check_verified_verdict_wasm(root, require_built_wasm=True)["ok"])

            # Tampered wasm fails
            wasm_file.write_bytes(b"\x00asm\x01\x00\x00\x01")
            self.assertFalse(CV.check_verified_verdict_wasm(root, require_built_wasm=True)["ok"])

    def test_guard5_verified_gov_exec_wasm_non_silent_and_require_flag(self) -> None:
        # Static manifest check passes (and matches built binary if present on disk)
        res_local = CV.check_verified_gov_exec_wasm(REPO_ROOT, require_built_wasm=False)
        self.assertTrue(res_local["ok"], res_local)
        self.assertTrue(res_local["manifest_valid"])
        if not res_local["binary_present"]:
            self.assertEqual(res_local["warning"], "binary_not_built_locally")
            res_req = CV.check_verified_gov_exec_wasm(REPO_ROOT, require_built_wasm=True)
            self.assertFalse(res_req["ok"])
            self.assertTrue(any("binary_not_built_locally" in e for e in res_req["errors"]))
        else:
            res_req = CV.check_verified_gov_exec_wasm(REPO_ROOT, require_built_wasm=True)
            self.assertTrue(res_req["ok"], res_req)
            self.assertEqual(
                res_req["sha256"],
                "dd4411ea6e7faee33e1943b2bdca305a1e578c9c84092b4c764ef9c2c4f4a3e2",
            )

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            mp = root / "wen" / "spec" / "verified_gov_exec_wasm_manifest.json"
            mp.parent.mkdir(parents=True, exist_ok=True)
            manifest = {
                "schema": "daoli-verified-gov-exec-wasm-manifest/v1",
                "module_name": "daoli_verified_gov_exec",
                "lean_module": "Dao.Alignment.Runtime.GovExecWasmModule",
                "lean_export": "verifiedGovExecWasmBytes",
                "dist_relpath": "wen/web/dist/daoli_verified_gov_exec.wasm",
                "bytes": 8,
                "sha256": _sha256_bytes(b"\x00asm\x01\x00\x00\x00"),
                "zero_imports": True,
                "zero_floats": True,
                "webassembly_validate": True,
                "exports": [{"name": "memory", "kind": "memory"}],
                "abi": {"version": "1"},
                "theorem_anchors": ["Dao.Alignment.Runtime.GovExecWasmModule.verifiedGovExecWasmBytes"],
            }
            mp.write_text(json.dumps(manifest), encoding="utf-8")
            self.assertFalse(CV.check_verified_gov_exec_wasm(root, require_built_wasm=False)["ok"])

            lean_file = root / "formal" / "Dao" / "Alignment" / "Runtime" / "GovExecWasmModule.lean"
            lean_file.parent.mkdir(parents=True, exist_ok=True)
            lean_file.write_text("def verifiedGovExecWasmBytes := []\n", encoding="utf-8")
            self.assertTrue(CV.check_verified_gov_exec_wasm(root, require_built_wasm=False)["ok"])
            self.assertFalse(CV.check_verified_gov_exec_wasm(root, require_built_wasm=True)["ok"])

            wasm_file = root / "wen" / "web" / "dist" / "daoli_verified_gov_exec.wasm"
            wasm_file.parent.mkdir(parents=True, exist_ok=True)
            wasm_file.write_bytes(b"\x00asm\x01\x00\x00\x00")
            self.assertTrue(CV.check_verified_gov_exec_wasm(root, require_built_wasm=True)["ok"])

            wasm_file.write_bytes(b"\x00asm\x01\x00\x00\x01")
            self.assertFalse(CV.check_verified_gov_exec_wasm(root, require_built_wasm=True)["ok"])

    # ---- Guard 6: host_path_privacy_guard (Disease 3) ----

    def test_guard6_host_path_privacy_passes_real_repo_and_fails_on_leak(self) -> None:
        res_real = CV.check_host_path_privacy(REPO_ROOT)
        self.assertTrue(res_real["ok"], res_real)

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            ok_doc = root / "docs" / "note.md"
            ok_doc.parent.mkdir(parents=True, exist_ok=True)
            ok_doc.write_text("See https://www.cs.cornell.edu/home/halpern/paper.pdf\n", encoding="utf-8")
            self.assertTrue(CV.check_host_path_privacy(root)["ok"])

            leak = root / "wen" / "scripts" / "leaked.py"
            leak.parent.mkdir(parents=True, exist_ok=True)
            leak.write_text('BIN = "/Users/someone/secret/bin"\n', encoding="utf-8")
            res_leak = CV.check_host_path_privacy(root)
            self.assertFalse(res_leak["ok"])
            self.assertEqual(res_leak["findings"][0]["file"], "wen/scripts/leaked.py")

    # ---- AST hygiene: 0 bare asserts, 0 float literals ----

    def test_zero_bare_asserts_and_zero_floats_in_guards(self) -> None:
        for rel in (
            "wen/scripts/cutover_verify.py",
            "empirical/mirror/nanoda-receipts-v3/generate_receipts.py",
            "wen/tests/test_cutover_verify_guards.py",
        ):
            src = (REPO_ROOT / rel).read_text(encoding="utf-8")
            tree = ast.parse(src, filename=rel)
            asserts = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert))
            floats = sum(
                1 for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)
            )
            self.assertEqual(asserts, 0, f"{rel} has bare assert(s)")
            self.assertEqual(floats, 0, f"{rel} has float literal(s)")


if __name__ == "__main__":
    unittest.main()
