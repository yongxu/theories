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
import os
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
        self.assertGreaterEqual(res_real["bridges"], 59)
        self.assertGreaterEqual(res_real["distinct_dao_theorems"], 59)
        self.assertGreaterEqual(res_real["bridge_files"], 18)
        self.assertGreaterEqual(res_real["dao_sources_checked"], 48)

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            lp = root / "wen" / "bridges" / "general" / "general_bridges_ledger.json"
            lp.parent.mkdir(parents=True, exist_ok=True)
            lp.write_text(json.dumps({"bridges": [], "export": {}, "dao_sources_sha256": {}}), encoding="utf-8")
            res_bad = CV.check_general_bridges_ledger(root)
            self.assertFalse(res_bad["ok"])

            # Duplicate Dao theorem padding (>= 59 entries, < 59 distinct Dao theorems) MUST fail.
            exp_path = root / "wen" / "bridges" / "general" / "export" / "GeneralCorpus.lean"
            exp_path.parent.mkdir(parents=True, exist_ok=True)
            exp_bytes = b"import Init\n"
            exp_path.write_bytes(exp_bytes)
            exp_sha = _sha256_bytes(exp_bytes)
            gwen_path = root / "wen" / "examples" / "general" / "sample.gwen"
            gwen_path.parent.mkdir(parents=True, exist_ok=True)
            gwen_path.write_text("-- sample\n", encoding="utf-8")
            dao_map: dict[str, str] = {}
            for i in range(48):
                dp = root / "formal" / "Dao" / f"M{i}.lean"
                dp.parent.mkdir(parents=True, exist_ok=True)
                raw = f"-- M{i}\n".encode("utf-8")
                dp.write_bytes(raw)
                dao_map[f"formal/Dao/M{i}.lean"] = _sha256_bytes(raw)
            bridges = []
            for i in range(59):
                sp = root / "wen" / "bridges" / "general" / f"B{i % 18}.lean"
                sp.write_text("-- bridge\n", encoding="utf-8")
                bridges.append({
                    "id": f"dup_{i}",
                    "source": f"wen/bridges/general/B{i % 18}.lean",
                    "export_sha256": exp_sha,
                    "wen": {"file": "wen/examples/general/sample.gwen"},
                    "dao": {
                        "name": "Dao.M0.sameTheorem" if i < 2 else f"Dao.M{i % 48}.thm{i}",
                        "file": f"formal/Dao/M{i % 48}.lean",
                        "source_sha256": dao_map[f"formal/Dao/M{i % 48}.lean"],
                    },
                    "axioms": [{"theorem": f"B{i}.wenFromDao", "axioms": []}],
                })
            lp.write_text(
                json.dumps({
                    "bridges": bridges,
                    "export": {"path": "wen/bridges/general/export/GeneralCorpus.lean", "sha256": exp_sha},
                    "dao_sources_sha256": dao_map,
                }),
                encoding="utf-8",
            )
            res_dup = CV.check_general_bridges_ledger(root)
            self.assertFalse(res_dup["ok"])
            self.assertEqual(res_dup["bridges"], 59)
            self.assertEqual(res_dup["distinct_dao_theorems"], 58)
            self.assertTrue(any("distinct Dao theorems" in f for f in res_dup["failures"]))

            # Duplicate bridge id and whitespace-only dao.name MUST also fail.
            bridges_bad = [dict(b, dao=dict(b["dao"])) for b in bridges]
            bridges_bad[0]["dao"]["name"] = "Dao.M0.thm0"
            bridges_bad[1]["id"] = bridges_bad[0]["id"]
            bridges_bad[2]["dao"]["name"] = "   "
            lp.write_text(
                json.dumps({
                    "bridges": bridges_bad,
                    "export": {"path": "wen/bridges/general/export/GeneralCorpus.lean", "sha256": exp_sha},
                    "dao_sources_sha256": dao_map,
                }),
                encoding="utf-8",
            )
            res_malformed = CV.check_general_bridges_ledger(root)
            self.assertFalse(res_malformed["ok"])
            self.assertTrue(any("duplicate bridge id" in f for f in res_malformed["failures"]))
            self.assertTrue(any("missing dao.name" in f for f in res_malformed["failures"]))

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
            lean_src_text = "def verifiedVerdictWasmBytes := []\n"
            manifest = {
                "schema": "daoli-verified-verdict-wasm-manifest/v1",
                "module_name": "daoli_verified_verdict",
                "lean_module": "Dao.Alignment.Runtime.VerdictWasmModule",
                "lean_source_sha256": _sha256_bytes(lean_src_text.encode("utf-8")),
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
            lean_file.write_text(lean_src_text, encoding="utf-8")
            self.assertTrue(CV.check_verified_verdict_wasm(root, require_built_wasm=False)["ok"])
            self.assertFalse(CV.check_verified_verdict_wasm(root, require_built_wasm=True)["ok"])

            # Comment-only mention of theorem anchor must fail
            comment_only = "-- def verifiedVerdictWasmBytes := []\n"
            manifest_comment = dict(manifest)
            manifest_comment["lean_source_sha256"] = _sha256_bytes(comment_only.encode("utf-8"))
            lean_file.write_text(comment_only, encoding="utf-8")
            mp.write_text(json.dumps(manifest_comment), encoding="utf-8")
            res_comment = CV.check_verified_verdict_wasm(root, require_built_wasm=False)
            self.assertFalse(res_comment["ok"])
            self.assertTrue(any("declaration line not found" in e for e in res_comment["errors"]))

            # Missing lean_source_sha256 must fail
            lean_file.write_text(lean_src_text, encoding="utf-8")
            manifest_no_sha = {k: v for k, v in manifest.items() if k != "lean_source_sha256"}
            mp.write_text(json.dumps(manifest_no_sha), encoding="utf-8")
            res_no_sha = CV.check_verified_verdict_wasm(root, require_built_wasm=False)
            self.assertFalse(res_no_sha["ok"])
            self.assertTrue(any("lean_source_sha256" in e for e in res_no_sha["errors"]))

            # Restore valid manifest & check mismatched lean_source_sha256
            mp.write_text(json.dumps(manifest), encoding="utf-8")
            lean_file.write_text(lean_src_text + "-- drifted\n", encoding="utf-8")
            res_drift_sha = CV.check_verified_verdict_wasm(root, require_built_wasm=False)
            self.assertFalse(res_drift_sha["ok"])
            self.assertTrue(any("lean_source_sha256 mismatch" in e for e in res_drift_sha["errors"]))
            lean_file.write_text(lean_src_text, encoding="utf-8")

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
            lean_src_text = "def verifiedGovExecWasmBytes := []\n"
            manifest = {
                "schema": "daoli-verified-gov-exec-wasm-manifest/v1",
                "module_name": "daoli_verified_gov_exec",
                "lean_module": "Dao.Alignment.Runtime.GovExecWasmModule",
                "lean_source_sha256": _sha256_bytes(lean_src_text.encode("utf-8")),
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
            lean_file.write_text(lean_src_text, encoding="utf-8")
            self.assertTrue(CV.check_verified_gov_exec_wasm(root, require_built_wasm=False)["ok"])
            self.assertFalse(CV.check_verified_gov_exec_wasm(root, require_built_wasm=True)["ok"])

            wasm_file = root / "wen" / "web" / "dist" / "daoli_verified_gov_exec.wasm"
            wasm_file.parent.mkdir(parents=True, exist_ok=True)
            wasm_file.write_bytes(b"\x00asm\x01\x00\x00\x00")
            self.assertTrue(CV.check_verified_gov_exec_wasm(root, require_built_wasm=True)["ok"])

            wasm_file.write_bytes(b"\x00asm\x01\x00\x00\x01")
            self.assertFalse(CV.check_verified_gov_exec_wasm(root, require_built_wasm=True)["ok"])

    def test_doc_contract_anti_drift_passes_on_clean_and_fails_on_drift(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "formal").mkdir(parents=True)
            (root / "docs" / "design").mkdir(parents=True)
            (root / "empirical" / "trial-a").mkdir(parents=True)
            (root / "formal" / "layers.toml").write_text(
                "[[declaration_contracts]]\nname = 'a'\n[[declaration_contracts]]\nname = 'b'\n",
                encoding="utf-8",
            )
            (root / "formal" / "INDEX.md").write_text(
                "- Total `.lean` files under `formal/Dao/`: `10`\n",
                encoding="utf-8",
            )
            (root / "docs" / "LOOP-NOTES.md").write_text(
                "Axioms.lean (2 contracts); `2` `[[declaration_contracts]]`.\n",
                encoding="utf-8",
            )
            (root / "docs" / "TCB-ASSUMPTIONS.zh.md").write_text(
                "formal/Dao/ 共 **`10`** 个 `.lean` 模块（含 `2` 条 `[[declaration_contracts]]`）。\n",
                encoding="utf-8",
            )
            (root / "docs" / "design" / "TCB-THREAT-MODEL.zh.md").write_text(
                "formal/Dao/T.lean（`2` 条声明契约），formal/Dao/ 共 `10` 个 `.lean`。\n",
                encoding="utf-8",
            )
            (root / "empirical" / "trial-a" / "status.json").write_text(
                json.dumps({"overall_verdict": "PASS"}),
                encoding="utf-8",
            )
            (root / "empirical" / "TESTS.md").write_text(
                "## Passed\n| [**A**](trial-a/RESULTS.md) | ok |\n",
                encoding="utf-8",
            )
            (root / "empirical" / "TESTS.zh.md").write_text(
                "## 通过\n| [**A**](trial-a/RESULTS.md) | ok |\n",
                encoding="utf-8",
            )
            ok_res = CV.check_doc_contract_anti_drift(root)
            self.assertTrue(ok_res["ok"], ok_res)

            # Inject stale 92 contracts, wrong .lean count, and PARTIAL under ## Passed
            (root / "docs" / "LOOP-NOTES.md").write_text("Axioms.lean (92 contracts)\n", encoding="utf-8")
            (root / "docs" / "TCB-ASSUMPTIONS.zh.md").write_text(
                "formal/Dao/ 共 **`9`** 个 `.lean` 模块（含 `92` 条 `[[declaration_contracts]]`）。\n",
                encoding="utf-8",
            )
            (root / "empirical" / "trial-a" / "status.json").write_text(
                json.dumps({"overall_verdict": "PARTIAL"}),
                encoding="utf-8",
            )
            bad_res = CV.check_doc_contract_anti_drift(root)
            self.assertFalse(bad_res["ok"])
            joined = "\n".join(bad_res["errors"])
            self.assertIn("92 contracts", joined)
            self.assertIn("contract count 92 != formal/layers.toml 2", joined)
            self.assertIn(".lean count 9 != formal/INDEX.md 10", joined)
            self.assertIn("overall_verdict='PARTIAL'", joined)

    def test_doc_contract_anti_drift_strips_auto_markers(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "formal").mkdir(parents=True)
            (root / "docs" / "design").mkdir(parents=True)
            (root / "empirical" / "trial-a").mkdir(parents=True)
            (root / "formal" / "layers.toml").write_text(
                "[[declaration_contracts]]\nname = 'a'\n[[declaration_contracts]]\nname = 'b'\n",
                encoding="utf-8",
            )
            (root / "formal" / "INDEX.md").write_text(
                "- Total `.lean` files under `formal/Dao/`: `10`\n",
                encoding="utf-8",
            )
            (root / "docs" / "LOOP-NOTES.md").write_text(
                "Axioms.lean (<!-- auto:contracts_count -->2<!-- /auto:contracts_count --> contracts); "
                "<!-- auto:contracts_count -->2<!-- /auto:contracts_count --> `[[declaration_contracts]]`.\n",
                encoding="utf-8",
            )
            (root / "docs" / "TCB-ASSUMPTIONS.zh.md").write_text(
                "formal/Dao/ 共 **<!-- auto:lean_total -->10<!-- /auto:lean_total -->** 个 `.lean` 模块"
                "（含 **<!-- auto:contracts_count -->2<!-- /auto:contracts_count -->** 条 `[[declaration_contracts]]`）。\n",
                encoding="utf-8",
            )
            (root / "docs" / "design" / "TCB-THREAT-MODEL.zh.md").write_text(
                "formal/Dao/T.lean（<!-- auto:contracts_count -->2<!-- /auto:contracts_count --> 条声明契约），"
                "formal/Dao/ 共 <!-- auto:lean_total -->10<!-- /auto:lean_total --> 个 `.lean`。\n",
                encoding="utf-8",
            )
            (root / "empirical" / "trial-a" / "status.json").write_text(
                json.dumps({"overall_verdict": "PASS"}),
                encoding="utf-8",
            )
            (root / "empirical" / "TESTS.md").write_text(
                "## Passed\n| [**A**](trial-a/RESULTS.md) | ok |\n",
                encoding="utf-8",
            )
            (root / "empirical" / "TESTS.zh.md").write_text(
                "## 通过\n| [**A**](trial-a/RESULTS.md) | ok |\n",
                encoding="utf-8",
            )
            ok_res = CV.check_doc_contract_anti_drift(root)
            self.assertTrue(ok_res["ok"], ok_res)

            # Drifted values inside auto markers must still fail exact agreement.
            (root / "docs" / "LOOP-NOTES.md").write_text(
                "Axioms.lean (<!-- auto:contracts_count -->92<!-- /auto:contracts_count --> contracts)\n",
                encoding="utf-8",
            )
            (root / "docs" / "TCB-ASSUMPTIONS.zh.md").write_text(
                "formal/Dao/ 共 **<!-- auto:lean_total -->9<!-- /auto:lean_total -->** 个 `.lean` 模块"
                "（含 **<!-- auto:contracts_count -->92<!-- /auto:contracts_count -->** 条 `[[declaration_contracts]]`）。\n",
                encoding="utf-8",
            )
            (root / "docs" / "design" / "TCB-THREAT-MODEL.zh.md").write_text(
                "formal/Dao/T.lean（<!-- auto:contracts_count -->92<!-- /auto:contracts_count --> 条声明契约），"
                "formal/Dao/ 共 <!-- auto:lean_total -->9<!-- /auto:lean_total --> 个 `.lean`。\n",
                encoding="utf-8",
            )
            bad_res = CV.check_doc_contract_anti_drift(root)
            self.assertFalse(bad_res["ok"])
            joined = "\n".join(bad_res["errors"])
            self.assertIn("docs/LOOP-NOTES.md contains stale '92 contracts'", joined)
            self.assertIn("docs/TCB-ASSUMPTIONS.zh.md contract count 92 != formal/layers.toml 2", joined)
            self.assertIn("docs/TCB-ASSUMPTIONS.zh.md .lean count 9 != formal/INDEX.md 10", joined)
            self.assertIn("docs/design/TCB-THREAT-MODEL.zh.md contract count 92 != formal/layers.toml 2", joined)
            self.assertIn("docs/design/TCB-THREAT-MODEL.zh.md .lean count 9 != formal/INDEX.md 10", joined)

    def test_doc_contract_anti_drift_guards_tests_zh_passed_section(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "formal").mkdir(parents=True)
            (root / "docs" / "design").mkdir(parents=True)
            (root / "formal" / "layers.toml").write_text(
                "[[declaration_contracts]]\nname = 'a'\n",
                encoding="utf-8",
            )
            (root / "formal" / "INDEX.md").write_text(
                "- Total `.lean` files under `formal/Dao/`: `1`\n",
                encoding="utf-8",
            )
            (root / "docs" / "LOOP-NOTES.md").write_text(
                "Axioms.lean (1 contracts); `1` `[[declaration_contracts]]`.\n",
                encoding="utf-8",
            )
            (root / "docs" / "TCB-ASSUMPTIONS.zh.md").write_text(
                "formal/Dao/ 共 **`1`** 个 `.lean` 模块（含 `1` 条 `[[declaration_contracts]]`）。\n",
                encoding="utf-8",
            )
            (root / "docs" / "design" / "TCB-THREAT-MODEL.zh.md").write_text(
                "formal/Dao/T.lean（`1` 条声明契约），formal/Dao/ 共 `1` 个 `.lean`。\n",
                encoding="utf-8",
            )
            for name, status_verdict, add_erratum in (
                ("good", "PASS", False),
                ("err", "PASS", True),
                ("withdraw", "WITHDRAW", False),
                ("mixed", "MIXED", False),
                ("nostatus", None, False),
            ):
                d = root / "empirical" / name
                d.mkdir(parents=True)
                (d / "RESULTS.md").write_text("# res\n", encoding="utf-8")
                if status_verdict is not None:
                    (d / "status.json").write_text(
                        json.dumps({"overall_verdict": status_verdict}),
                        encoding="utf-8",
                    )
                if add_erratum:
                    (d / "ERRATUM.md").write_text("# err\n", encoding="utf-8")

            (root / "empirical" / "TESTS.md").write_text(
                "## Passed\n"
                "| Test | Note |\n"
                "|---|---|\n"
                "| [**GOOD**](good/RESULTS.md) | ok |\n",
                encoding="utf-8",
            )
            # All qualified entries under ### 收窄 / 附勘误 / 作者自建合成检验 must pass.
            (root / "empirical" / "TESTS.zh.md").write_text(
                "## 通过\n"
                "| 检验 | 论题 | 冻结 | 运行 | 结果解读 |\n"
                "|---|---|---|---|---|\n"
                "| [**GOOD**](good/RESULTS.md) | — | — | — | ok |\n\n"
                "### 收窄 / 附勘误 / 作者自建合成检验\n"
                "| 检验 | 论题 | 冻结 | 运行 | 结果解读 |\n"
                "|---|---|---|---|---|\n"
                "| [**ERR**](err/RESULTS.md) | — | — | — | err |\n"
                "| [**WD**](withdraw/RESULTS.md) | — | — | — | wd |\n"
                "| [**MX**](mixed/RESULTS.md) | — | — | — | mx |\n"
                "| [**NS**](nostatus/RESULTS.md) | — | — | — | ns |\n",
                encoding="utf-8",
            )
            ok_res = CV.check_doc_contract_anti_drift(root)
            self.assertTrue(ok_res["ok"], ok_res)

            # Placing ERRATUM.md, WITHDRAW, MIXED, or missing status.json under unqualified ## 通过 must fail.
            (root / "empirical" / "TESTS.zh.md").write_text(
                "## 通过\n"
                "| 检验 | 论题 | 冻结 | 运行 | 结果解读 |\n"
                "|---|---|---|---|---|\n"
                "| [**GOOD**](good/RESULTS.md) | — | — | — | ok |\n"
                "| [**ERR**](err/RESULTS.md) | — | — | — | err |\n"
                "| [**WD**](withdraw/RESULTS.md) | — | — | — | wd |\n"
                "| [**MX**](mixed/RESULTS.md) | — | — | — | mx |\n"
                "| [**NS**](nostatus/RESULTS.md) | — | — | — | ns |\n",
                encoding="utf-8",
            )
            bad_res = CV.check_doc_contract_anti_drift(root)
            self.assertFalse(bad_res["ok"])
            joined = "\n".join(bad_res["errors"])
            self.assertIn("empirical/TESTS.zh.md:5: entry under unqualified '## 通过' links to directory with ERRATUM.md (empirical/err)", joined)
            self.assertIn("empirical/TESTS.zh.md:6: entry under unqualified '## 通过' has status.json overall_verdict='WITHDRAW' (withdraw/RESULTS.md)", joined)
            self.assertIn("empirical/TESTS.zh.md:7: entry under unqualified '## 通过' has status.json overall_verdict='MIXED' (mixed/RESULTS.md)", joined)
            self.assertIn("empirical/TESTS.zh.md:8: entry under unqualified '## 通过' is missing status.json (empirical/nostatus)", joined)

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


class TestPushRangeAndFreezeGates(unittest.TestCase):
    """Planted faults for the gates that read Git history or hash frozen files."""

    STUDY = "empirical/mirror/new-study"

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name).resolve()
        self.root = self.tmp / "repo"
        self.root.mkdir()
        self.first = _init_temp_git_repo(self.root)

    def write(self, rel: str, text: str) -> None:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def git(self, *args: str, cwd: Path | None = None) -> str:
        return subprocess.run(
            ["git", "-c", "commit.gpgSign=false", *args],
            cwd=cwd or self.root, capture_output=True, text=True, check=True,
        ).stdout.strip()

    def commit(self, message: str = "c") -> str:
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", message)
        return self.git("rev-parse", "HEAD")

    def ci(self, event: str, payload: dict) -> dict[str, str]:
        path = self.tmp / "event.json"
        path.write_text(json.dumps(payload), encoding="utf-8")
        return {"GITHUB_ACTIONS": "true", "GITHUB_EVENT_NAME": event, "GITHUB_EVENT_PATH": str(path)}

    def baseline(self, specs: dict) -> None:
        for rel, entry in specs.items():
            entry.setdefault("sha256", _sha256_bytes((self.root / rel).read_bytes()))
        self.write(CV.FREEZE_BASELINE_REL, json.dumps({"specs": specs}))

    def frozen_study(self) -> str:
        """A committed study with one locked file and an erratum. Returns the commit."""
        self.write("empirical/old/data.txt", "one\n")
        self.write("empirical/old/ERRATUM.md", "retracted\n")
        self.write("empirical/old/FREEZE-SPEC.json",
                   json.dumps({"locked_sha256": {"empirical/old/data.txt": _sha256_bytes(b"one\n")}}))
        self.baseline({"empirical/old/FREEZE-SPEC.json": {}})
        return self.commit("freeze")

    # ---- the pushed range ----

    def test_committed_edit_of_a_frozen_file_is_red_in_ci_and_was_invisible_before(self) -> None:
        before = self.frozen_study()
        self.write("empirical/old/data.txt", "two\n")
        middle = self.commit("edit")
        (self.root / "empirical/old/ERRATUM.md").unlink()
        after = self.commit("drop the erratum")

        # The working tree equals HEAD, as in every CI checkout: the old call saw nothing.
        self.assertTrue(CV.check_collab_lighthouse_hard_floors(self.root, env={})["ok"])

        res = CV.check_collab_lighthouse_hard_floors(
            self.root, env=self.ci("push", {"before": before, "after": after}))
        self.assertFalse(res["ok"], res)
        self.assertEqual({b["code"] for b in res["hard_floor_breaches"]},
                         {"FROZEN_SPEC_FILE_MUTATED", "RETRACTION_OR_RED_CARD_ERASED"})
        self.assertEqual(res["commits"], 2)

        res = CV.check_collab_lighthouse_hard_floors(self.root, env={}, diff_range=f"{before}..{middle}")
        self.assertEqual([b["code"] for b in res["hard_floor_breaches"]], ["FROZEN_SPEC_FILE_MUTATED"])

    def test_retained_formal_module_erased_fails_hard_floor_gate(self) -> None:
        self.assertIn("RETAINED_FORMAL_MODULE_ERASED", CV.COLLAB_HARD_FLOOR_CODES)
        mod_rel = "formal/Dao/Alignment/Theory/RetainedProbe.lean"
        self.write(
            "formal/layers.toml",
            '[policy]\nretained_audited_modules = ["Dao.Alignment.Theory.RetainedProbe"]\n',
        )
        self.write(mod_rel, "-- retained module\n")
        before = self.commit("add retained module")

        # Working-tree deletion must fail the hard-floor gate.
        (self.root / mod_rel).unlink()
        wt_res = CV.check_collab_lighthouse_hard_floors(self.root, env={})
        self.assertFalse(wt_res["ok"], wt_res)
        self.assertEqual(
            [b["code"] for b in wt_res["hard_floor_breaches"]],
            ["RETAINED_FORMAL_MODULE_ERASED"],
        )

        # Committed deletion must also fail in range mode.
        after = self.commit("delete retained module")
        range_res = CV.check_collab_lighthouse_hard_floors(
            self.root, env={}, diff_range=f"{before}..{after}"
        )
        self.assertFalse(range_res["ok"], range_res)
        self.assertEqual(
            [b["code"] for b in range_res["hard_floor_breaches"]],
            ["RETAINED_FORMAL_MODULE_ERASED"],
        )

    def test_clean_push_and_pull_request_pass(self) -> None:
        before = self.frozen_study()
        self.git("checkout", "-q", "-b", "topic")
        self.write("note.txt", "x\n")
        head = self.commit("topic")
        self.git("checkout", "-q", "-")
        self.write("other.txt", "y\n")
        base = self.commit("main moved on")
        self.git("merge", "-q", "--no-ff", "-m", "merge", "topic")
        pull = {"pull_request": {"base": {"sha": base}, "head": {"sha": head}}}
        self.assertEqual(CV.resolve_frozen_range(self.root, self.ci("pull_request", pull)),
                         (f"{before}..{head}", None))
        after = self.git("rev-parse", "HEAD")
        res = CV.check_collab_lighthouse_hard_floors(
            self.root, env=self.ci("push", {"before": base, "after": after}))
        self.assertTrue(res["ok"], res)
        self.assertEqual(res["mode"], "range")

    def test_a_range_that_cannot_be_established_fails(self) -> None:
        after = self.frozen_study()
        self.git("checkout", "-q", "--orphan", "rewritten")
        orphan = self.commit("rewritten")
        self.git("checkout", "-q", "-f", "-B", "main", after)
        for event, payload, said in (
            ("push", {"before": "0" * 40, "after": after}, "first push"),
            ("push", {"before": "1" * 40, "after": after}, "not in this clone"),
            ("push", {"before": orphan, "after": after}, "history was rewritten"),
            ("push", {"before": after, "after": after}, "empty"),
            ("push", {"before": self.first, "after": orphan}, "does not contain"),
            ("push", {"after": after}, "KeyError"),
            ("workflow_dispatch", {"inputs": {"frozen_base": ""}}, "frozen_base"),
            ("workflow_dispatch", {"inputs": None}, "frozen_base"),
            ("schedule", {}, "no range is defined"),
        ):
            with self.subTest(event=event, said=said):
                res = CV.check_collab_lighthouse_hard_floors(self.root, env=self.ci(event, payload))
                self.assertFalse(res["ok"], res)
                self.assertIn(said, res["error"])
        res = CV.check_collab_lighthouse_hard_floors(self.root, env={"GITHUB_ACTIONS": "true"})
        self.assertFalse(res["ok"], res)
        good = self.ci("workflow_dispatch", {"inputs": {"frozen_base": self.first}})
        self.assertEqual(CV.resolve_frozen_range(self.root, good), (f"{self.first}..{after}", None))

    def test_a_shallow_clone_fails(self) -> None:
        before = self.frozen_study()
        self.write("note.txt", "x\n")
        after = self.commit()
        shallow = self.tmp / "shallow"
        self.git("clone", "-q", "--depth", "1", self.root.as_uri(), str(shallow), cwd=self.tmp)
        env = self.ci("push", {"before": before, "after": after})
        self.assertIn("shallow", CV.resolve_frozen_range(shallow, env)[1])
        self.assertIsNone(CV.resolve_frozen_range(self.root, env)[1])

    # ---- frozen files, by hash ----

    def test_frozen_files_are_hashed_without_any_range(self) -> None:
        self.frozen_study()
        self.assertTrue(CV.check_frozen_spec_files(self.root)["ok"])
        self.write("empirical/old/data.txt", "two\n")
        self.commit("edit")
        self.write("note.txt", "a later, harmless commit\n")
        self.commit()
        res = CV.check_frozen_spec_files(self.root)
        self.assertFalse(res["ok"])
        self.assertIn("does not match", res["errors"][0])

        (self.root / "empirical/old/data.txt").unlink()
        self.assertIn("absent", CV.check_frozen_spec_files(self.root)["errors"][0])
        (self.root / "empirical/old/FREEZE-SPEC.json").unlink()
        self.assertIn("this freeze was removed", CV.check_frozen_spec_files(self.root)["errors"][0])

    def test_rehashing_an_old_freeze_is_red_until_it_is_declared(self) -> None:
        self.frozen_study()
        self.write("empirical/old/data.txt", "two\n")
        self.write("empirical/old/FREEZE-SPEC.json",
                   json.dumps({"locked_sha256": {"empirical/old/data.txt": _sha256_bytes(b"two\n")}}))
        self.commit("edit the file and its lock together")
        self.assertIn("the freeze itself changed", CV.check_frozen_spec_files(self.root)["errors"][0])
        self.baseline({"empirical/old/FREEZE-SPEC.json": {}})
        self.assertTrue(CV.check_frozen_spec_files(self.root)["ok"])

    def test_a_spec_that_locks_nothing_needs_a_baseline_entry(self) -> None:
        self.frozen_study()
        self.write("empirical/empty/FREEZE-SPEC.json", "{}")
        self.assertFalse(CV.check_frozen_spec_files(self.root)["ok"])
        self.baseline({"empirical/old/FREEZE-SPEC.json": {},
                       "empirical/empty/FREEZE-SPEC.json": {"no_file_hashes": True}})
        self.assertTrue(CV.check_frozen_spec_files(self.root)["ok"])
        (self.root / CV.FREEZE_BASELINE_REL).unlink()
        self.assertFalse(CV.check_frozen_spec_files(self.root)["ok"])

    # ---- freeze before results ----

    def new_spec(self, **changes: object) -> None:
        spec: dict = {"code_snapshot_pins": {
            "git_commit": self.first, "verification_method": "git_show_sha256",
            "files": {"mirror/mirror_core.py": _sha256_bytes(b"VALUE = 1\n")}}}
        spec.update(changes)
        self.write(f"{self.STUDY}/FREEZE-SPEC.json", json.dumps({k: v for k, v in spec.items() if v is not None}))

    def order(self) -> list[str]:
        return CV.check_new_study_freeze_order(self.root)["errors"]

    def test_new_study_passes_when_the_freeze_came_first(self) -> None:
        self.frozen_study()
        self.new_spec()
        self.assertEqual(self.order(), [])
        self.commit("freeze")
        self.write(f"{self.STUDY}/RESULTS.md", "done\n")
        self.assertEqual(self.order(), [])
        self.commit("results")
        self.assertEqual(self.order(), [])
        self.assertEqual(CV.check_new_study_freeze_order(self.root)["new_specs"], [f"{self.STUDY}/FREEZE-SPEC.json"])

    def test_new_study_fails_when_results_share_the_freeze_commit(self) -> None:
        self.frozen_study()
        self.new_spec()
        self.write(f"{self.STUDY}/results/report.json", "{}")
        self.assertIn("not committed", self.order()[0])
        self.commit("freeze and results together")
        self.assertIn("in the same commit", self.order()[0])

    def test_declaring_a_withheld_file_keeps_the_order_check(self) -> None:
        self.frozen_study()
        rel = f"{self.STUDY}/FREEZE-SPEC.json"
        old = {"empirical/old/FREEZE-SPEC.json": {}}
        self.new_spec(locked_sha256={"private/notes.txt": _sha256_bytes(b"withheld\n")})
        self.baseline({**old, rel: {"not_in_tree": ["private/notes.txt"], "check_order": True}})
        self.commit("freeze")
        self.write(f"{self.STUDY}/RESULTS.md", "done\n")
        self.commit("results")
        self.assertEqual(CV.check_frozen_spec_files(self.root)["errors"], [])
        res = CV.check_new_study_freeze_order(self.root)
        self.assertEqual((res["errors"], res["new_specs"], res.get("exempt_specs")), ([], [rel], 1))

        self.git("reset", "-q", "--soft", "HEAD~2")
        self.commit("freeze and results together")
        self.assertIn("in the same commit", "\n".join(self.order()))
        self.baseline({**old, rel: {"not_in_tree": ["private/notes.txt"]}})
        self.assertEqual(CV.check_new_study_freeze_order(self.root).get("exempt_specs"), 2)

    def test_a_list_of_code_pins_is_refused_with_its_reason(self) -> None:
        self.frozen_study()
        self.new_spec(code_snapshot_pins=[{"git_commit": self.first}])
        self.assertIn("code_snapshot_pins_not_dict", "\n".join(CV.check_frozen_spec_files(self.root)["errors"]))

    def test_results_are_seen_under_the_names_studies_use(self) -> None:
        for name in ("results/a.json", "RESULTS.md", "results.json", "report_v3.json", "DEV_RESULTS.json",
                     "runs/legB_results.json", "status.json", "phase2/results/b.json"):
            self.assertTrue(CV._is_result_path(name), name)
        for name in ("PROTOCOL.md", "make_report.py", "corpus.json", "FREEZE-SPEC.json", "results/.gitkeep"):
            self.assertFalse(CV._is_result_path(name), name)

    def test_merging_a_well_ordered_study_passes_and_a_result_added_by_a_merge_is_red(self) -> None:
        self.frozen_study()
        trunk = self.git("rev-parse", "--abbrev-ref", "HEAD")
        self.git("checkout", "-q", "-b", "study")
        self.new_spec()
        self.commit("freeze")
        self.write(f"{self.STUDY}/RESULTS.md", "done\n")
        self.commit("results")
        self.git("checkout", "-q", trunk)
        self.write("note.txt", "meanwhile\n")
        self.commit()
        self.git("merge", "-q", "--no-ff", "--no-commit", "study")
        self.commit("merge")
        self.assertEqual(self.order(), [])

        self.git("reset", "-q", "--hard", "HEAD~1")
        self.git("checkout", "-q", "-B", "study", trunk)
        self.write("other.txt", "x\n")
        self.commit()
        self.git("checkout", "-q", trunk)
        self.write("note.txt", "again\n")
        self.commit()
        self.git("merge", "-q", "--no-ff", "--no-commit", "study")
        self.new_spec()
        self.write(f"{self.STUDY}/RESULTS.md", "done\n")
        self.commit("merge that also brings freeze and results")
        self.assertIn("in the same commit", self.order()[0])

    def test_new_study_fails_when_the_freeze_is_edited_after_results(self) -> None:
        self.frozen_study()
        self.new_spec()
        self.commit("freeze")
        self.write(f"{self.STUDY}/RESULTS.md", "done\n")
        self.commit("results")
        self.new_spec(threshold="lower")
        self.assertIn("edited after it was committed", self.order()[0])
        self.commit("move the bar")
        self.assertIn("the freeze changed later", self.order()[0])

    def test_new_study_must_name_the_live_code_it_tests(self) -> None:
        self.frozen_study()
        self.new_spec(code_snapshot_pins=None)
        self.assertIn("record the commit", self.order()[0])
        self.new_spec(code_snapshot_pins=None, no_live_code_reason="public data only")
        self.assertEqual(self.order(), [])
        self.write(f"{self.STUDY}/run.py", "from mirror import mirror_core\n")
        self.assertIn("imports it", self.order()[0])
        self.new_spec(code_snapshot_pins={"git_commit": "1" * 40})
        self.assertIn("not in the history of HEAD", self.order()[0])

    def test_code_pin_addendum_snapshot_pins_enforces_hashes_commit_order_and_immutability(self) -> None:
        self.frozen_study()
        rel = f"{self.STUDY}/FREEZE-SPEC.json"
        old = {"empirical/old/FREEZE-SPEC.json": {}}
        good_sha = _sha256_bytes(b"VALUE = 1\n")
        good_pins = {
            "git_commit": self.first,
            "verification_method": "git_show_sha256",
            "files": {"mirror/mirror_core.py": good_sha},
        }
        self.new_spec(code_snapshot_pins=None, locked_sha256={})
        self.baseline({
            **old,
            rel: {
                "check_order": True,
                "code_pin_addendum": {"code_snapshot_pins": good_pins},
                "no_file_hashes": True,
            },
        })
        self.commit("freeze")
        self.write(f"{self.STUDY}/RESULTS.md", "done\n")
        self.commit("results")
        self.assertEqual(CV.check_frozen_spec_files(self.root)["errors"], [])
        res = CV.check_new_study_freeze_order(self.root)
        self.assertEqual((res["ok"], res["errors"], res["new_specs"]), (True, [], [rel]))

        # Wrong SHA fails
        bad_sha_pins = {**good_pins, "files": {"mirror/mirror_core.py": "0" * 64}}
        self.baseline({**old, rel: {"check_order": True, "code_pin_addendum": {"code_snapshot_pins": bad_sha_pins}, "no_file_hashes": True}})
        self.assertIn("SHA-256 mismatch", "\n".join(self.order()))

        # Non-40-hex commit fails
        short_pins = {**good_pins, "git_commit": self.first[:12]}
        self.baseline({**old, rel: {"check_order": True, "code_pin_addendum": {"code_snapshot_pins": short_pins}, "no_file_hashes": True}})
        self.assertIn("40-hex", "\n".join(self.order()))

        # Non-ancestor 40-hex commit fails
        non_anc_pins = {**good_pins, "git_commit": "1" * 40}
        self.baseline({**old, rel: {"check_order": True, "code_pin_addendum": {"code_snapshot_pins": non_anc_pins}, "no_file_hashes": True}})
        self.assertIn("not in the history of HEAD", "\n".join(self.order()))

        # Bad verification_method fails
        bad_method_pins = {**good_pins, "verification_method": "working_tree"}
        self.baseline({**old, rel: {"check_order": True, "code_pin_addendum": {"code_snapshot_pins": bad_method_pins}, "no_file_hashes": True}})
        self.assertIn("verification_method", "\n".join(self.order()))

        # Empty files dict fails
        empty_files_pins = {**good_pins, "files": {}}
        self.baseline({**old, rel: {"check_order": True, "code_pin_addendum": {"code_snapshot_pins": empty_files_pins}, "no_file_hashes": True}})
        self.assertIn("non-empty object", "\n".join(self.order()))

        # Invalid 64-hex digest fails
        bad_hex_pins = {**good_pins, "files": {"mirror/mirror_core.py": "not-a-sha"}}
        self.baseline({**old, rel: {"check_order": True, "code_pin_addendum": {"code_snapshot_pins": bad_hex_pins}, "no_file_hashes": True}})
        self.assertIn("invalid sha256", "\n".join(self.order()))

        # Restore valid addendum, then verify freeze edit later fails both order and frozen_spec_files
        self.baseline({**old, rel: {"check_order": True, "code_pin_addendum": {"code_snapshot_pins": good_pins}, "no_file_hashes": True}})
        self.assertEqual(self.order(), [])
        self.new_spec(code_snapshot_pins=None, threshold="lower")
        self.assertIn("edited after it was committed", "\n".join(self.order()))
        self.assertIn("the freeze itself changed", "\n".join(CV.check_frozen_spec_files(self.root)["errors"]))

        # Results sharing the freeze commit still fail
        self.git("checkout", "-q", "--", rel)
        self.git("reset", "-q", "--soft", "HEAD~2")
        self.commit("freeze and results together")
        self.assertIn("in the same commit", "\n".join(self.order()))

    def test_code_pin_addendum_no_live_code_reason_still_scans_imports(self) -> None:
        self.frozen_study()
        rel = f"{self.STUDY}/FREEZE-SPEC.json"
        old = {"empirical/old/FREEZE-SPEC.json": {}}
        self.new_spec(code_snapshot_pins=None, locked_sha256={})
        self.write(f"{self.STUDY}/runner.py", "import json\n")
        self.baseline({
            **old,
            rel: {
                "check_order": True,
                "code_pin_addendum": {"no_live_code_reason": "standalone study"},
                "no_file_hashes": True,
            },
        })
        self.commit("freeze")
        self.write(f"{self.STUDY}/RESULTS.md", "done\n")
        self.commit("results")
        self.assertEqual(self.order(), [])

        for bad_import in (
            "from mirror import mirror_core\n",
            "import formal\n",
            "from wen.scripts import cutover_verify\n",
        ):
            with self.subTest(bad_import=bad_import.strip()):
                self.write(f"{self.STUDY}/runner.py", bad_import)
                self.assertIn("imports it", "\n".join(self.order()))

    def test_code_pin_addendum_without_check_order_is_rejected_and_ignored(self) -> None:
        self.frozen_study()
        rel = f"{self.STUDY}/FREEZE-SPEC.json"
        old = {"empirical/old/FREEZE-SPEC.json": {}}
        addendum = {
            "code_snapshot_pins": {
                "git_commit": self.first,
                "verification_method": "git_show_sha256",
                "files": {"mirror/mirror_core.py": _sha256_bytes(b"VALUE = 1\n")},
            }
        }
        self.new_spec(code_snapshot_pins=None, locked_sha256={})
        self.baseline({**old, rel: {"code_pin_addendum": addendum, "no_file_hashes": True}})
        self.commit("freeze")

        # Direct _new_study_errors call ignores addendum when check_order is not True
        direct_errs = CV._new_study_errors(
            self.root,
            rel,
            baseline_entry={"code_pin_addendum": addendum},
        )
        self.assertIn("record the commit", "\n".join(direct_errs))

        # Top-level gate rejects code_pin_addendum without check_order: True
        res = CV.check_new_study_freeze_order(self.root)
        self.assertFalse(res["ok"])
        self.assertIn("requires \"check_order\": true", "\n".join(res["errors"]))
        self.assertNotIn(rel, res["new_specs"])

    def test_new_study_cannot_be_judged_in_a_shallow_clone(self) -> None:
        self.frozen_study()
        self.new_spec()
        self.commit("freeze")
        shallow = self.tmp / "shallow"
        self.git("clone", "-q", "--depth", "1", self.root.as_uri(), str(shallow), cwd=self.tmp)
        self.assertIn("full Git history", CV.check_new_study_freeze_order(shallow)["errors"][0])

    # ---- frozen archive ----

    def test_edited_archive_file_is_named_even_after_it_is_committed(self) -> None:
        self.write("history/explorations/a/note.md", "old\n")
        self.write("history/explorations/a.md", "x\n")
        self.write("history/explorations/run.sh", "true\n")
        (self.root / "history/explorations/run.sh").chmod(0o755)
        self.commit("archive")
        tree = self.git("rev-parse", "HEAD:history/explorations")
        self.assertEqual(CV.check_exploration_content(self.root, tree), [])
        self.write("history/explorations/a/note.md", "new\n")
        self.commit("edit")
        errors = CV.check_exploration_content(self.root, tree)
        self.assertEqual(errors[1:], ["changed: history/explorations/a/note.md"])
        self.git("checkout", "-q", "HEAD~1", "--", "history")
        (self.root / "history/explorations/run.sh").chmod(0o644)
        self.assertEqual(CV.check_exploration_content(self.root, tree)[1:], ["only file modes changed"])
        self.assertIn("cannot be named", CV.check_exploration_content(self.root, "2" * 40)[1])



class TestRootEntries(unittest.TestCase):
    def test_license_is_optional_and_any_other_new_root_file_is_red(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in CV.REQUIRED_ROOT_ENTRIES:
                (root / name).mkdir()
            self.assertTrue(CV.check_root_entries(root)["ok"])
            (root / "LICENSE").write_text("CC0\n", encoding="utf-8")
            self.assertTrue(CV.check_root_entries(root)["ok"])
            (root / "NOTES").write_text("x\n", encoding="utf-8")
            self.assertEqual(CV.check_root_entries(root)["unexpected"], ["NOTES"])


class TestReleaseRunnerSkips(unittest.TestCase):
    """run_wen4_all.mjs must not report a gate whose tests were skipped as passed."""

    def run_gate(self, said: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory() as tmp:
            fake = Path(tmp) / "python"
            fake.write_text(f"#!/bin/sh\ncat <<'END'\n{said}\nEND\n", encoding="utf-8")
            fake.chmod(0o755)
            return subprocess.run(
                ["node", "--no-maglev", str(REPO_ROOT / "wen/tests/run_wen4_all.mjs"), "--only", "use-review-sources"],
                env={**os.environ, "PYTHON": str(fake)}, capture_output=True, text=True, check=False,
            )

    def test_skipped_tests_fail_the_gate(self) -> None:
        self.assertEqual(self.run_gate("Ran 4 tests in 0.1s\n\nOK").returncode, 0)
        for said in ("OK (skipped=2)", "# skipped 2", "\u2139 skipped 2"):
            with self.subTest(said=said):
                run = self.run_gate(said)
                self.assertEqual(run.returncode, 1, run.stdout)
                self.assertIn("2 skipped test(s)", run.stderr)


class TestOptimizationEquivalenceAndPlantedFaults(unittest.TestCase):
    """Equivalence and planted-fault regression tests for accelerated static guards."""

    def test_secrets_catches_all_six_patterns_invalid_utf8_and_symlinks(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            samples = {
                "a_priv.txt": ("private_key_block", ("-----BEGIN " + "RSA PRIVATE KEY-----\n").encode("utf-8")),
                "b_aws.txt": ("aws_access_key", ("AK" + "IA" + "0123456789ABCDEF\n").encode("utf-8")),
                "c_ghp.txt": ("github_pat", ("gh" + "p_" + "A" * 32 + "\n").encode("utf-8")),
                "d_gho.txt": ("github_pat", ("gh" + "o_" + "B" * 32 + "\n").encode("utf-8")),
                "e_ghu.txt": ("github_pat", ("gh" + "u_" + "C" * 32 + "\n").encode("utf-8")),
                "f_ghs.txt": ("github_pat", ("gh" + "s_" + "D" * 32 + "\n").encode("utf-8")),
                "g_ghr.txt": ("github_pat", ("gh" + "r_" + "E" * 32 + "\n").encode("utf-8")),
                "h_openai.txt": ("openai_sk", ("sk" + "-proj-" + "X" * 24 + "\n").encode("utf-8")),
                "i_anth.txt": ("anthropic_key", ("sk" + "-ant-" + "Y" * 22 + "\n").encode("utf-8")),
                "j_goog.txt": ("google_api_key", ("AI" + "za" + "Z" * 35 + "\n").encode("utf-8")),
                # Invalid UTF-8 byte dropped by errors="ignore" must still be caught!
                "k_badutf8.txt": ("openai_sk", b"sk\xff-proj-" + b"Q" * 24 + b"\n"),
            }
            for fname, (_kind, payload) in samples.items():
                (root / fname).write_bytes(payload)
            (root / "clean.txt").write_text("nothing secret here\n", encoding="utf-8")

            res = CV.check_secrets(root)
            self.assertFalse(res["ok"])
            self.assertEqual(res["files_scanned"], len(samples) + 1)
            found_pairs = {(f["file"], f["kind"]) for f in res["findings"]}
            for fname, (kind, _payload) in samples.items():
                self.assertIn((fname, kind), found_pairs, f"missed {fname} ({kind})")

            # Reuse of precomputed tracked_files matches standalone scan exactly
            res_tracked = CV.check_secrets(root, tracked_files=tuple(sorted([*samples.keys(), "clean.txt"])))
            self.assertEqual(res_tracked, res)

        # Symlink named .png must still be caught as a symlink before extension skip
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "history").mkdir()
            target = root / "real.txt"
            target.write_text("ok\n", encoding="utf-8")
            (root / "history" / "sneaky.png").symlink_to(target)
            res_sym = CV.check_secrets(root)
            self.assertFalse(res_sym["ok"])
            self.assertIn("history/sneaky.png", res_sym["history_symlinks"])

    def test_host_path_privacy_catches_users_home_and_mixed_url_lines(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "docs").mkdir()
            (root / "wen" / "scripts").mkdir(parents=True)
            (root / "docs" / "ok.md").write_text(
                "https://example.invalid/home/alice/x and https://example.invalid/Users/bob/y\n",
                encoding="utf-8",
            )
            (root / "docs" / "home_leak.md").write_text(
                "url https://example.invalid/home/ok/p and local /home/carol/src\n",
                encoding="utf-8",
            )
            (root / "wen" / "scripts" / "badutf8.py").write_bytes(
                b'P = "/Us\xffers/dave/bin"\n'
            )
            res = CV.check_host_path_privacy(root)
            self.assertFalse(res["ok"])
            by_file = {f["file"]: f["users"] for f in res["findings"]}
            self.assertEqual(by_file, {
                "docs/home_leak.md": "carol",
                "wen/scripts/badutf8.py": "dave",
            })
            tracked = ("docs/ok.md", "docs/home_leak.md", "wen/scripts/badutf8.py")
            self.assertEqual(CV.check_host_path_privacy(root, tracked_files=tracked), res)

    def test_check_architecture_fast_scanners_edge_cases(self) -> None:
        arch = _load_module("check_architecture_under_test", REPO_ROOT / "formal" / "scripts" / "check_architecture.py")
        # strip_lean_attributes: nested brackets, multiline, unclosed
        src_attr = "a @[foo [bar]\nbaz] b @[unclosed\nx"
        stripped = arch.strip_lean_attributes(src_attr)
        self.assertEqual(len(stripped), len(src_attr))
        self.assertEqual(stripped.count("\n"), src_attr.count("\n"))
        self.assertTrue(stripped.startswith("a   "))
        self.assertIn(" b ", stripped)
        self.assertNotIn("foo", stripped)
        self.assertNotIn("unclosed", stripped)

        # scan_declarations edge cases: digits before keyword, primes, guillemets, dots, instance where/by
        src_decl = (
            "1def afterDigit : Nat := 0\n"
            "foo'def notADecl := 0\n"
            "def' alsoNot := 0\n"
            "foo . def dottedSkip := 0\n"
            "«def» guilDecl : Nat := 0\n"
            "«my def» ignoredGuil := 0\n"
            "instance where\n"
            "instance by exact trivial\n"
            "instance instOk : True := trivial\n"
            "def theorem := 1\n"
            "theorem a.b.c : True := trivial\n"
        )
        self.assertEqual(
            arch.scan_declarations(src_decl),
            [
                (1, "afterDigit"),
                (5, "guilDecl"),
                (9, "instOk"),
                (10, "theorem"),
                (11, "a.b.c"),
            ],
        )

        # _fast_import_lines matches lean_source.import_lines on multiline & guillemet imports
        for src_imp in (
            "module prelude\nimport Dao.Core.A\nmeta import all\n  Dao.Core.«B»\ndef x := 1\n",
            "def «an import Foo Bar» := 1\n",
            "import Dao.Core.«import a b»\n",
            "def noImports := 0\n",
        ):
            self.assertEqual(arch._fast_import_lines(src_imp), arch.import_lines(src_imp), src_imp)

        # check_headers._index_scrubbed_file handles section:/mutual: identically to LeanIndex.parse_file
        ch = _load_module("check_headers_under_test", REPO_ROOT / "formal" / "scripts" / "check_headers.py")
        idx = ch.LeanIndex()
        ch._index_scrubbed_file(
            idx,
            "formal/Dao/Core/Sample.lean",
            "Dao.Core.Sample",
            "namespace Dao.Core.Sample\nsection:\ntheorem t1 : True := trivial\nend\nmutual:\ndef f : Nat := 0\nend\ntheorem t2 : True := trivial\nend Dao.Core.Sample\n",
        )
        self.assertIn("Dao.Core.Sample.t1", idx.decls)
        self.assertIn("Dao.Core.Sample.f", idx.decls)
        self.assertIn("Dao.Core.Sample.t2", idx.decls)


class TestLoopLedger10ColGuards(unittest.TestCase):
    """Focused tests for 10-column LOOP.md Outcome column, erratum propagation,
    and ## Answers cross-table consistency."""

    def _build_loop_doc(
        self,
        *,
        l10_outcome: str = "`mixed` (templates supported; run defeated)",
        l10_overall: str = "`open` (four sub-claims)",
        l10_anchors: str = "[report](../empirical/demo/RESULTS.md) (defeated)",
        l10_answers_cell: str = "**Mixed**: **supported** on templates, **defeated** externally",
        omit_l10_from_answers: bool = False,
        l10_answer_order_swap: bool = False,
        use_9_cols: bool = False,
    ) -> str:
        answer_rows = []
        for i in range(1, 11):
            if i == 10 and omit_l10_from_answers:
                continue
            ans = l10_answers_cell if i == 10 else ("**Proved**" if i != 7 else "**Defeated**")
            answer_rows.append(f"| [L{i}](LOOP-NOTES.md#l{i}) | Q{i}? | {ans} | Done | Note {i} |")
        if l10_answer_order_swap and len(answer_rows) >= 2:
            answer_rows[-2], answer_rows[-1] = answer_rows[-1], answer_rows[-2]

        if use_9_cols:
            header = (
                "| Row | Alignment Question / Claim | Evidential | Formal | Empirical | Runnable | Fidelity | Overall | Anchors |\n"
                "|---|---|---|---|---|---|---|---|---|\n"
            )
            active_rows = [
                f"| **L{i}** | Claim {i} | `evidential` | `pass` | `n/a` | `n/a` | `pass` | `closed` | [a](../README.md) |"
                for i in range(1, 11)
            ]
        else:
            header = (
                "| Row | Alignment Question / Claim | Evidential | Formal | Empirical | Runnable | Fidelity | Outcome | Overall | Anchors |\n"
                "|---|---|---|---|---|---|---|---|---|---|\n"
            )
            active_rows = []
            for i in range(1, 11):
                if i == 10:
                    active_rows.append(
                        f"| **L10** | Claim 10 | `evidential` | `pass` | `contested` | `pass` | `pass` | {l10_outcome} | {l10_overall} | {l10_anchors} |"
                    )
                elif i == 7:
                    active_rows.append(
                        "| **L7** | Claim 7 | `evidential` | `n/a` | `pass` | `n/a` | `pass` | `defeated` | `closed` (defeated) | [a](../README.md) |"
                    )
                else:
                    active_rows.append(
                        f"| **L{i}** | Claim {i} | `evidential` | `pass` | `n/a` | `n/a` | `pass` | `proved` | `closed` (proved) | [a](../README.md) |"
                    )

        return (
            "# Alignment ledger\n\n"
            "## Answers\n\n"
            "| Row | Question | Answer | Work | What to keep in mind |\n"
            "|---|---|---|---|---|\n"
            + "\n".join(answer_rows)
            + "\n\n## Active Alignment Loop (10 rows)\n\n"
            + header
            + "\n".join(active_rows)
            + "\n"
        )

    def _setup_repo(self, td: str, loop_text: str) -> Path:
        root = Path(td)
        (root / "docs").mkdir(parents=True, exist_ok=True)
        (root / "empirical" / "demo").mkdir(parents=True, exist_ok=True)
        (root / "README.md").write_text("[loop](docs/LOOP.md)\n", encoding="utf-8")
        (root / "docs" / "README.md").write_text("[loop](LOOP.md)\n", encoding="utf-8")
        (root / "docs" / "LOOP-NOTES.md").write_text("# Notes\n", encoding="utf-8")
        (root / "docs" / "LOOP.md").write_text(loop_text, encoding="utf-8")
        (root / "empirical" / "demo" / "RESULTS.md").write_text(
            "# Demo\n\nOverall verdict: DEFEATED\n", encoding="utf-8"
        )
        return root

    def test_valid_10_column_loop_passes(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = self._setup_repo(td, self._build_loop_doc())
            res = CV.check_loop_ledger(root)
            self.assertTrue(res["ok"], res)
            self.assertEqual(res["rows_parsed"], 10)
            self.assertEqual(res["answers_rows_parsed"], 10)

    def test_open_or_partial_overall_cannot_mask_unqualified_defeated_report(self) -> None:
        for overall in ("`open` (still looking)", "`partial` (stopped)"):
            with self.subTest(overall=overall):
                with tempfile.TemporaryDirectory() as td:
                    doc = self._build_loop_doc(
                        l10_outcome="`mixed` (still under review)",
                        l10_overall=overall,
                        l10_anchors="[demo](../empirical/demo/RESULTS.md)",
                        l10_answers_cell="**Undecided**",
                    )
                    root = self._setup_repo(td, doc)
                    res = CV.check_loop_ledger(root)
                    self.assertFalse(res["ok"], res)
                    self.assertTrue(res["propagation_errors"], res)
                    self.assertTrue(
                        any("Outcome/Anchors" in e for e in res["propagation_errors"]),
                        res["propagation_errors"],
                    )

    def test_answers_missing_row_swapped_order_and_defeated_contradiction_fail(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = self._setup_repo(td, self._build_loop_doc(omit_l10_from_answers=True))
            res = CV.check_loop_ledger(root)
            self.assertFalse(res["ok"], res)
            self.assertTrue(any("missing row(s)" in e for e in res["answers_errors"]), res["answers_errors"])

        with tempfile.TemporaryDirectory() as td:
            root = self._setup_repo(td, self._build_loop_doc(l10_answer_order_swap=True))
            res = CV.check_loop_ledger(root)
            self.assertFalse(res["ok"], res)
            self.assertTrue(any("row order" in e for e in res["answers_errors"]), res["answers_errors"])

        with tempfile.TemporaryDirectory() as td:
            doc = self._build_loop_doc(
                l10_outcome="`defeated`",
                l10_overall="`open`",
                l10_anchors="[demo](../empirical/demo/RESULTS.md) (defeated)",
                l10_answers_cell="**Supported** on benchmarks",
            )
            root = self._setup_repo(td, doc)
            res = CV.check_loop_ledger(root)
            self.assertFalse(res["ok"], res)
            self.assertTrue(any("does not mention defeated" in e for e in res["answers_errors"]), res["answers_errors"])
            self.assertTrue(any("claims proved/supported" in e for e in res["answers_errors"]), res["answers_errors"])

    def test_defeated_outcome_vs_overall_and_invalid_outcome_and_9_col_fail(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            doc = self._build_loop_doc(l10_outcome="`defeated`", l10_overall="`open` (supported)")
            root = self._setup_repo(td, doc)
            res = CV.check_loop_ledger(root)
            self.assertFalse(res["ok"], res)
            self.assertTrue(any("Outcome is defeated" in e for e in res["errors"]), res["errors"])

        with tempfile.TemporaryDirectory() as td:
            doc = self._build_loop_doc(l10_outcome="`bogus`")
            root = self._setup_repo(td, doc)
            res = CV.check_loop_ledger(root)
            self.assertFalse(res["ok"], res)
            self.assertTrue(any("invalid Outcome token" in e for e in res["errors"]), res["errors"])

        with tempfile.TemporaryDirectory() as td:
            root = self._setup_repo(td, self._build_loop_doc(use_9_cols=True))
            res = CV.check_loop_ledger(root)
            self.assertFalse(res["ok"], res)
            self.assertTrue(any("expected 10" in e for e in res["errors"]), res["errors"])


class TestS5GovernanceChecks(unittest.TestCase):
    """Focused negative & positive tests for the hardened 5 minimal DE/RL/B-* governance checks."""

    def _base_dead_ends(self, commit: str = "218a66b2d4") -> dict:
        return {
            "status_as_of": commit,
            "summary": {
                "total_items": 1,
                "by_grade": {"D": 1},
                "by_action": {"freeze_retire": 1},
                "by_status": {"standing": 1},
                "by_archetype": {"baked_in_premises_and_vacuity": 1},
            },
            "items": [
                {
                    "id": "DE-01",
                    "title": "Sample",
                    "era": "E6",
                    "date": "2026-12-09",
                    "domain": "alignment",
                    "kind": "dead-end",
                    "grade": "D",
                    "action": "freeze_retire",
                    "location": "HEAD:docs/RED-LINES.zh.md",
                    "metrics": "m",
                    "what_it_did": "w",
                    "value_verdict": "v",
                    "lenses": ["truth"],
                    "evidence": ["HEAD:docs/RED-LINES.zh.md"],
                    "status": "standing",
                    "status_as_of": commit,
                    "archetype": "baked_in_premises_and_vacuity",
                    "failure_class": "A",
                    "rules": ["RL-01"],
                    "log": [
                        {
                            "date": "2026-12-27",
                            "commit": commit,
                            "kind": "correction",
                            "ref": "docs/RED-LINES.zh.md",
                            "note": "fix",
                            "residual_defect": "remaining empirical defect",
                        }
                    ],
                }
            ],
        }

    def test_check1_prefix_freeze_and_md_table_fences(self) -> None:
        live_md = REPO_ROOT / "history" / "archaeology" / "ledgers" / "dead-ends-and-retractions.zh.md"
        self.assertEqual(CV.check_dead_ends_prefix_freeze(live_md), [])
        with tempfile.TemporaryDirectory() as td:
            tampered = Path(td) / "dead-ends-and-retractions.zh.md"
            raw = bytearray(live_md.read_bytes())
            raw[2] = ord("X") if raw[2] != ord("X") else ord("Y")
            tampered.write_bytes(bytes(raw))
            errs = CV.check_dead_ends_prefix_freeze(tampered)
            self.assertTrue(errs)
            self.assertIn("SHA-256 mismatch", errs[0])

        # Fenced-code row (incl. mismatched closing fence char), ### 5.10, and section 5.2 rows
        # must not be parsed as DE cards; malformed DE-4X in 5.1 caught
        pad = "\n" * 184
        sample_md = (
            pad
            + "### 5.1 增补\n"
            + "```markdown\n~~~\n| **DE-99** | fake inside mismatched fence |\n```\n"
            + "| **DE-45** | real |\n"
            + "| **DE-4X** | bad |\n"
            + "### 5.10 附注表\n"
            + "| **DE-02** | must not match 5.1 |\n"
            + "### 5.2 勘误索引\n"
            + "| **DE-01** | errata reference |\n"
        )
        ids, errs = CV.extract_ledger_md_ids(sample_md)
        self.assertEqual(ids, ["DE-45"])
        self.assertTrue(any("DE-4X" in e for e in errs), errs)

    def test_check1b_append_only_ci_fallback_and_immutability_vs_base(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            sha = _init_temp_git_repo(root)
            de_path = root / "history" / "archaeology" / "data" / "dead_ends.json"
            de_path.parent.mkdir(parents=True, exist_ok=True)
            base_de = self._base_dead_ends(sha[:10])
            de_path.write_text(json.dumps(base_de), encoding="utf-8")
            subprocess.run(["git", "add", "history/archaeology/data/dead_ends.json"], cwd=root, check=True)
            subprocess.run(["git", "commit", "-q", "-m", "base dead_ends"], cwd=root, check=True)
            # Second commit so HEAD~1..HEAD is a valid non-empty diff range
            (root / "mirror" / "mirror_core.py").write_text("VALUE = 2\n", encoding="utf-8")
            subprocess.run(["git", "add", "mirror/mirror_core.py"], cwd=root, check=True)
            subprocess.run(["git", "commit", "-q", "-m", "second"], cwd=root, check=True)

            # CI without --diff-range must fail closed instead of silently skipping
            ci_errs = CV.check_dead_ends_append_only_vs_base(
                root,
                base_de,
                None,
                env={"GITHUB_ACTIONS": "true", "GITHUB_EVENT_NAME": "push"},
            )
            self.assertTrue(any("failed to resolve diff range" in e for e in ci_errs), ci_errs)

            # Rewriting historical field fails
            mut_field = self._base_dead_ends(sha[:10])
            mut_field["items"][0]["value_verdict"] = "tampered"
            errs = CV.check_dead_ends_append_only_vs_base(root, mut_field, "HEAD~1..HEAD", env={})
            self.assertTrue(any("value_verdict mutated" in e for e in errs), errs)

            # Deleting log entry fails
            del_log = self._base_dead_ends(sha[:10])
            del_log["items"][0]["log"] = []
            errs_log = CV.check_dead_ends_append_only_vs_base(root, del_log, "HEAD~1..HEAD", env={})
            self.assertTrue(any("append-only prefix" in e for e in errs_log), errs_log)

            # Dropping base item fails
            drop_item = self._base_dead_ends(sha[:10])
            drop_item["items"] = []
            errs_drop = CV.check_dead_ends_append_only_vs_base(root, drop_item, "HEAD~1..HEAD", env={})
            self.assertTrue(any("append-only order/no-deletion" in e for e in errs_drop), errs_drop)

            # Changing status without kind='status' log entry fails
            chg_st = self._base_dead_ends(sha[:10])
            chg_st["items"][0]["status"] = "resolved"
            errs_st = CV.check_dead_ends_append_only_vs_base(root, chg_st, "HEAD~1..HEAD", env={})
            self.assertTrue(any("without appending a kind='status'" in e for e in errs_st), errs_st)

            # Initial pin adoption allowed; changing or removing an established evidence_commit pin without log fails
            pinned_base = self._base_dead_ends(sha[:10])
            pinned_base["items"][0]["evidence_commit"] = sha[:10]
            (root / "history" / "archaeology" / "data" / "dead_ends.json").write_text(
                json.dumps(pinned_base), encoding="utf-8"
            )
            subprocess.run(["git", "add", "history/archaeology/data/dead_ends.json"], cwd=root, check=True)
            subprocess.run(["git", "commit", "-q", "-m", "pin evidence_commit"], cwd=root, check=True)
            sha_pin = subprocess.run(
                ["git", "rev-parse", "HEAD"], cwd=root, capture_output=True, text=True, check=True
            ).stdout.strip()
            # Extra commit so HEAD~1..HEAD is non-empty with HEAD~1 == pinned_base
            (root / "mirror" / "mirror_core.py").write_text("VALUE = 3\n", encoding="utf-8")
            subprocess.run(["git", "add", "mirror/mirror_core.py"], cwd=root, check=True)
            subprocess.run(["git", "commit", "-q", "-m", "after pin"], cwd=root, check=True)

            chg_pin = json.loads(json.dumps(pinned_base))
            chg_pin["items"][0]["evidence_commit"] = sha_pin[:10]
            errs_chg_pin = CV.check_dead_ends_append_only_vs_base(root, chg_pin, "HEAD~1..HEAD", env={})
            self.assertTrue(any("changed or removed pinned evidence_commit" in e for e in errs_chg_pin), errs_chg_pin)

            del_pin = json.loads(json.dumps(pinned_base))
            del del_pin["items"][0]["evidence_commit"]
            errs_del_pin = CV.check_dead_ends_append_only_vs_base(root, del_pin, "HEAD~1..HEAD", env={})
            self.assertTrue(any("changed or removed pinned evidence_commit" in e for e in errs_del_pin), errs_del_pin)

            # Changing with appended correction log passes
            chg_pin_ok = json.loads(json.dumps(chg_pin))
            chg_pin_ok["items"][0]["log"].append(
                {"date": "2026-12-27", "commit": sha_pin[:10], "kind": "correction", "note": "re-pin", "residual_defect": "pin drift"}
            )
            self.assertEqual(CV.check_dead_ends_append_only_vs_base(root, chg_pin_ok, "HEAD~1..HEAD", env={}), [])

    def test_check1c_atlas_full_parity_and_canonical_de_ids(self) -> None:
        de = self._base_dead_ends()
        atlas = json.loads(json.dumps(de))
        atlas["source_summaries"] = {"dead_ends": json.loads(json.dumps(de["summary"]))}
        self.assertEqual(CV.check_dead_ends_atlas_parity(de, atlas), [])

        atlas["items"][0]["log"] = []
        atlas["items"][0]["status"] = "resolved"
        atlas["items"][0]["value_verdict"] = "rewritten"
        atlas["items"][0]["archetype"] = "real_world_empirical_defeats"
        atlas["items"][0]["evidence_commit"] = "deadbeef00"
        atlas["source_summaries"]["dead_ends"]["by_archetype"] = {"real_world_empirical_defeats": 1}
        atlas["source_summaries"]["dead_ends"]["status_note"] = "stale note"
        errs = CV.check_dead_ends_atlas_parity(de, atlas)
        self.assertTrue(any("DE-01.log drifted" in e for e in errs), errs)
        self.assertTrue(any("DE-01.status drifted" in e for e in errs), errs)
        self.assertTrue(any("DE-01.value_verdict drifted" in e for e in errs), errs)
        self.assertTrue(any("DE-01.archetype drifted" in e for e in errs), errs)
        self.assertTrue(any("DE-01.evidence_commit presence drifted" in e for e in errs), errs)
        self.assertTrue(any("source_summaries.dead_ends.by_archetype drifted" in e for e in errs), errs)
        self.assertTrue(any("source_summaries.dead_ends.status_note drifted" in e for e in errs), errs)

        # Missing vs null presence mismatch must fail
        de_null = self._base_dead_ends()
        de_null["items"][0]["rules_note"] = None
        atlas_missing = json.loads(json.dumps(self._base_dead_ends()))
        atlas_missing["source_summaries"] = {"dead_ends": json.loads(json.dumps(de_null["summary"]))}
        errs_pres = CV.check_dead_ends_atlas_parity(de_null, atlas_missing)
        self.assertTrue(any("DE-01.rules_note presence drifted" in e for e in errs_pres), errs_pres)

        # Each bad ID must emit its exact specific diagnostic
        for bad_id, expected_frag in (
            ("DE-048", "non-canonical DE card id"),
            ("DX-48", "non-canonical DE card id"),
            (" DE-48 ", "surrounding whitespace"),
        ):
            bad_items = [{"id": bad_id, "status": "standing", "status_as_of": "218a66b2d4"}]
            errs_id = CV.validate_red_card_statuses(
                bad_items, "dead_ends.json", require_all_canonical_ids=True
            )
            self.assertTrue(any(expected_frag in e for e in errs_id), (bad_id, errs_id))

    def test_check2_immutable_commits_rejects_main_short_and_unknown_hex(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            real_sha = _init_temp_git_repo(root)
            good = self._base_dead_ends(real_sha[:10])
            self.assertEqual(
                CV.check_dead_ends_immutable_commits(root, good, verify_git=True, require_ancestor=True),
                [],
            )

            bad_main = self._base_dead_ends("main")
            errs_main = CV.check_dead_ends_immutable_commits(root, bad_main, verify_git=False)
            self.assertTrue(any("top-level status_as_of" in e for e in errs_main), errs_main)
            self.assertTrue(any("DE-01 status_as_of" in e for e in errs_main), errs_main)
            self.assertTrue(any("DE-01.log[0].commit" in e for e in errs_main), errs_main)

            bad_short = self._base_dead_ends(real_sha[:7])
            errs_short = CV.check_dead_ends_immutable_commits(root, bad_short, verify_git=False)
            self.assertTrue(any("10-40 char commit hex" in e for e in errs_short), errs_short)

            bad_hex = self._base_dead_ends("deadbeef00")
            errs_hex = CV.check_dead_ends_immutable_commits(root, bad_hex, verify_git=True)
            self.assertTrue(any("does not resolve locally" in e for e in errs_hex), errs_hex)

            # evidence_commit validation (accepts valid ancestor, rejects non-hex and non-resolving SHA)
            good_evc = self._base_dead_ends(real_sha[:10])
            good_evc["items"][0]["evidence_commit"] = real_sha[:10]
            self.assertEqual(
                CV.check_dead_ends_immutable_commits(root, good_evc, verify_git=True, require_ancestor=True),
                [],
            )
            bad_evc_fmt = self._base_dead_ends(real_sha[:10])
            bad_evc_fmt["items"][0]["evidence_commit"] = "main"
            errs_evc_fmt = CV.check_dead_ends_immutable_commits(root, bad_evc_fmt, verify_git=False)
            self.assertTrue(any("DE-01.evidence_commit" in e for e in errs_evc_fmt), errs_evc_fmt)
            bad_evc_pad = self._base_dead_ends(real_sha[:10])
            bad_evc_pad["items"][0]["evidence_commit"] = f" {real_sha[:10]} "
            errs_evc_pad = CV.check_dead_ends_immutable_commits(root, bad_evc_pad, verify_git=False)
            self.assertTrue(any("DE-01.evidence_commit" in e and "without padding" in e for e in errs_evc_pad), errs_evc_pad)
            bad_evc_missing = self._base_dead_ends(real_sha[:10])
            bad_evc_missing["items"][0]["evidence_commit"] = "deadbeef00"
            errs_evc_missing = CV.check_dead_ends_immutable_commits(root, bad_evc_missing, verify_git=True)
            self.assertTrue(any("DE-01.evidence_commit" in e and "does not resolve locally" in e for e in errs_evc_missing), errs_evc_missing)

            # Non-ancestor evidence_commit (on side branch) must fail require_ancestor=True
            subprocess.run(["git", "checkout", "-q", "-b", "side"], cwd=root, check=True)
            (root / "side.txt").write_text("side\n", encoding="utf-8")
            subprocess.run(["git", "add", "side.txt"], cwd=root, check=True)
            subprocess.run(["git", "commit", "-q", "-m", "side commit"], cwd=root, check=True)
            side_sha = subprocess.run(
                ["git", "rev-parse", "HEAD"], cwd=root, capture_output=True, text=True, check=True
            ).stdout.strip()
            subprocess.run(["git", "checkout", "-q", "-"], cwd=root, check=True)
            bad_evc_anc = self._base_dead_ends(real_sha[:10])
            bad_evc_anc["items"][0]["evidence_commit"] = side_sha[:10]
            errs_evc_anc = CV.check_dead_ends_immutable_commits(
                root, bad_evc_anc, verify_git=True, require_ancestor=True
            )
            self.assertTrue(
                any("DE-01.evidence_commit" in e and "not an ancestor of HEAD" in e for e in errs_evc_anc),
                errs_evc_anc,
            )

    def test_check3_rl_parser_evidence_containment_and_entry_commit(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            sha1 = _init_temp_git_repo(root)
            (root / "docs").mkdir(parents=True, exist_ok=True)
            (root / "docs" / "RED-LINES.zh.md").write_text(
                "## 快速扫描索引\n"
                "| [`RL-01`](#rl-01) | q | `A` | `尺1` | `active` | `DE-01` |\n\n"
                "### `RL-01` · Test\n- **basis:** `[DE-01]`\n",
                encoding="utf-8",
            )
            good = self._base_dead_ends(sha1[:10])
            self.assertEqual(CV.check_rl_de_bidirectional_and_evidence(root, good), [])

            # Quick-index 依据 vs card basis mismatch must fail
            (root / "docs" / "RED-LINES.zh.md").write_text(
                "## 快速扫描索引\n"
                "| [`RL-01`](#rl-01) | q | `A` | `尺1` | `active` | `DE-01, DE-02` |\n\n"
                "### `RL-01` · Test\n- **basis:** `[DE-01]`\n",
                encoding="utf-8",
            )
            errs_qi = CV.check_rl_de_bidirectional_and_evidence(root, good)
            self.assertTrue(any("quick-index vs card basis mismatch for RL-01" in e for e in errs_qi), errs_qi)
            self.assertTrue(any("only_in_index=['DE-02']" in e for e in errs_qi), errs_qi)

            # Missing quick-index heading/table must fail (never fall back to preamble)
            (root / "docs" / "RED-LINES.zh.md").write_text(
                "| [`RL-01`](#rl-01) | q | `A` | `尺1` | `active` | `DE-01` |\n\n"
                "### `RL-01` · Test\n- **basis:** `[DE-01]`\n",
                encoding="utf-8",
            )
            errs_no_qi = CV.check_rl_de_bidirectional_and_evidence(root, good)
            self.assertTrue(any("missing required '## 快速扫描索引' section heading" in e for e in errs_no_qi), errs_no_qi)

            # Missing-pipe table row and indented duplicate basis must fail
            bad_qi_nopipe = (
                "## 快速扫描索引\n"
                "[`RL-01`](#rl-01) | q | `A` | `尺1` | `active` | `DE-99` |\n\n"
                "### `RL-01` · Test\n- **basis:** `[DE-01]`\n"
            )
            _, qi_np_errs = CV._parse_red_lines_quick_index(bad_qi_nopipe)
            self.assertTrue(any("malformed quick-index row" in e for e in qi_np_errs), qi_np_errs)

            bad_indented_basis = (
                "### `RL-01` · Test\n"
                "- **basis:** `[DE-01]`\n"
                "  - **basis:** `[DE-99]`\n"
            )
            _, ib_errs = CV._parse_red_lines_md(bad_indented_basis)
            self.assertTrue(any("RL-01 expected exactly 1 parseable" in e and "2 basis-like" in e for e in ib_errs), ib_errs)

            bad_alt_bullet_basis = (
                "### `RL-01` · Test\n"
                "- **basis:** `[DE-01]`\n"
                "* **basis:** `[DE-99]`\n"
            )
            _, ab_errs = CV._parse_red_lines_md(bad_alt_bullet_basis)
            self.assertTrue(any("RL-01 expected exactly 1 parseable" in e and "2 basis-like" in e for e in ab_errs), ab_errs)

            # 7-column quick-index row, duplicate row, and orphan row must all fail
            bad_qi_7col = (
                "## 快速扫描索引\n"
                "| [`RL-01`](#rl-01) | q | `A` | `尺1` | `active` | `DE-99` | `DE-01` |\n\n"
                "### `RL-01` · Test\n- **basis:** `[DE-01]`\n"
            )
            _, qi_7_errs = CV._parse_red_lines_quick_index(bad_qi_7col)
            self.assertTrue(any("has 7 columns (expected exactly 6)" in e for e in qi_7_errs), qi_7_errs)

            bad_qi_dup = (
                "## 快速扫描索引\n"
                "| [`RL-01`](#rl-01) | q | `A` | `尺1` | `active` | `DE-01` |\n"
                "| [`RL-01`](#rl-01) | q2 | `A` | `尺1` | `active` | `DE-01` |\n\n"
                "### `RL-01` · Test\n- **basis:** `[DE-01]`\n"
            )
            _, qi_dup_errs = CV._parse_red_lines_quick_index(bad_qi_dup)
            self.assertTrue(any("duplicate quick-index row for RL-01" in e for e in qi_dup_errs), qi_dup_errs)

            (root / "docs" / "RED-LINES.zh.md").write_text(
                "## 快速扫描索引\n"
                "| [`RL-01`](#rl-01) | q | `A` | `尺1` | `active` | `DE-01` |\n"
                "| [`RL-02`](#rl-02) | q | `A` | `尺1` | `active` | `DE-01` |\n\n"
                "### `RL-01` · Test\n- **basis:** `[DE-01]`\n",
                encoding="utf-8",
            )
            errs_orphan_qi = CV.check_rl_de_bidirectional_and_evidence(root, good)
            self.assertTrue(any("orphan row for RL-02" in e for e in errs_orphan_qi), errs_orphan_qi)

            # Empty evidence list on DE card must fail
            empty_ev = self._base_dead_ends(sha1[:10])
            empty_ev["items"][0]["evidence"] = []
            (root / "docs" / "RED-LINES.zh.md").write_text(
                "## 快速扫描索引\n"
                "| [`RL-01`](#rl-01) | q | `A` | `尺1` | `active` | `DE-01` |\n\n"
                "### `RL-01` · Test\n- **basis:** `[DE-01]`\n",
                encoding="utf-8",
            )
            errs_empty_ev = CV.check_rl_de_bidirectional_and_evidence(root, empty_ev)
            self.assertTrue(any("DE-01.evidence must be a non-empty list" in e for e in errs_empty_ev), errs_empty_ev)

            # Restore matching quick-index
            (root / "docs" / "RED-LINES.zh.md").write_text(
                "## 快速扫描索引\n"
                "| [`RL-01`](#rl-01) | q | `A` | `尺1` | `active` | `DE-01` |\n\n"
                "### `RL-01` · Test\n- **basis:** `[DE-01]`\n",
                encoding="utf-8",
            )

            # Restored negative assertions: dangling RL-99 & RL<->DE asymmetry & missing DE-45 evidence
            bad_rl = self._base_dead_ends(sha1[:10])
            bad_rl["items"][0]["rules"] = ["RL-99"]
            errs_rl = CV.check_rl_de_bidirectional_and_evidence(root, bad_rl)
            self.assertTrue(any("unknown rule RL-99" in e for e in errs_rl), errs_rl)
            self.assertTrue(any("asymmetry for RL-01" in e for e in errs_rl), errs_rl)

            bad_ev = self._base_dead_ends(sha1[:10])
            (root / "docs" / "RED-LINES.zh.md").write_text(
                "## 快速扫描索引\n"
                "| [`RL-01`](#rl-01) | q | `A` | `尺1` | `active` | `DE-01, DE-45` |\n\n"
                "### `RL-01` · Test\n- **basis:** `[DE-01, DE-45]`\n",
                encoding="utf-8",
            )
            bad_ev["items"].append(
                {
                    "id": "DE-45",
                    "grade": "D",
                    "action": "freeze_retire",
                    "status": "standing",
                    "status_as_of": sha1[:10],
                    "archetype": "real_world_empirical_defeats",
                    "rules": ["RL-01"],
                    "evidence": ["HEAD:empirical/does-not-exist/RESULTS.md"],
                }
            )
            errs_ev = CV.check_rl_de_bidirectional_and_evidence(root, bad_ev)
            self.assertTrue(any("missing at entry commit" in e for e in errs_ev), errs_ev)

            # Duplicate RL heading & missing basis (no silent DOTALL bleed!)
            bad_rl_text = (
                "### `RL-01` · One\nno basis here\n"
                "### `RL-01` · Dup\n- **basis:** `[DE-01]`\n"
                "### `RL-11` · Trailing missing basis\nno basis\n"
            )
            _, parse_errs = CV._parse_red_lines_md(bad_rl_text)
            self.assertTrue(any("RL-01 expected exactly 1 parseable" in e for e in parse_errs), parse_errs)
            self.assertTrue(any("duplicate rule heading RL-01" in e for e in parse_errs), parse_errs)
            self.assertTrue(any("RL-11 expected exactly 1 parseable" in e for e in parse_errs), parse_errs)

            # Unsafe refs rejected (incl. embedded HEAD: even after archive prefix), plain archive ref allowed
            for bad_ref in (
                "HEAD:../x",
                "HEAD:/tmp/foo",
                "HEAD:#L10",
                "HEAD:mirror/mirror_core.py#L12-34",
                "HEAD:mirror/mirror_core.py#L20-L10",
                "HEAD:mirror/mirror_core.py#L0",
                "prefix HEAD:mirror/mirror_core.py",
                "archive/v1-final:foo HEAD:bar",
            ):
                self.assertTrue(CV._validate_evidence_ref(root, bad_ref, "test"), f"should reject {bad_ref}")
            self.assertEqual(
                CV._validate_evidence_ref(root, "archive/v1-final:old/file.md", "test"),
                [],
            )

            # Historical path absent at entry.commit MUST fail even if file exists on disk today
            (root / "docs" / "only_today.md").write_text("new\n", encoding="utf-8")
            errs_hist = CV._validate_evidence_ref(
                root,
                "HEAD:docs/only_today.md",
                "test",
                entry_commit=sha1[:10],
            )
            self.assertTrue(any("missing at entry commit" in e for e in errs_hist), errs_hist)

            # Tree dir and symlink (mode 120000) at pinned commit must be rejected as non-regular blobs
            errs_tree = CV._validate_evidence_ref(
                root,
                "HEAD:mirror",
                "test",
                entry_commit=sha1[:10],
            )
            self.assertTrue(any("must be regular-file blob" in e and "type=tree" in e for e in errs_tree), errs_tree)

            # Move mirror_core.py, create only_today.md + symlink sym_link.md, and COMMIT them as sha2!
            (root / "mirror" / "moved.py").write_text("X = 1\n", encoding="utf-8")
            (root / "mirror" / "mirror_core.py").unlink()
            (root / "docs" / "sym_link.md").symlink_to("only_today.md")
            self.assertEqual(
                CV._validate_evidence_ref(
                    root,
                    "HEAD:mirror/mirror_core.py",
                    "test",
                    entry_commit=sha1[:10],
                ),
                [],
            )

            # Valid DE-48 + RL-11 addition passes, AND DE-45+ evidence_commit pinning:
            # passes when file is moved/deleted in sha2 after evidence_commit=sha1 while status_as_of=sha2,
            # fails when file was created in sha2 (absent at evidence_commit=sha1) even though present today.
            (root / "docs" / "RED-LINES.zh.md").write_text(
                "## 快速扫描索引\n"
                "| [`RL-01`](#rl-01) | q | `A` | `尺1` | `active` | `DE-01` |\n"
                "| [`RL-11`](#rl-11) | q | `A` | `尺1` | `active` | `DE-48` |\n\n"
                "### `RL-01` · One\n- **basis:** `[DE-01]`\n\n"
                "### `RL-11` · New\n- **basis:** `[DE-48]`\n",
                encoding="utf-8",
            )
            subprocess.run(["git", "add", "-A"], cwd=root, check=True)
            subprocess.run(["git", "commit", "-q", "-m", "move mirror_core, add only_today & symlink & RED-LINES"], cwd=root, check=True)
            sha2 = subprocess.run(
                ["git", "rev-parse", "HEAD"], cwd=root, capture_output=True, text=True, check=True
            ).stdout.strip()

            errs_sym = CV._validate_evidence_ref(
                root,
                "HEAD:docs/sym_link.md",
                "test",
                entry_commit=sha2[:10],
            )
            self.assertTrue(any("must be regular-file blob" in e and "mode=120000" in e for e in errs_sym), errs_sym)

            ext = self._base_dead_ends(sha2[:10])
            ext["items"].append(
                {
                    "id": "DE-48",
                    "grade": "D",
                    "action": "freeze_retire",
                    "status": "standing",
                    "status_as_of": sha2[:10],
                    "evidence_commit": sha2[:10],
                    "archetype": "real_world_empirical_defeats",
                    "rules": ["RL-11"],
                    "evidence": ["HEAD:docs/RED-LINES.zh.md"],
                }
            )
            self.assertEqual(CV.check_rl_de_bidirectional_and_evidence(root, ext), [])

            # File moved/deleted after evidence_commit (sha1) while status_as_of points to sha2:
            # passes because mirror/mirror_core.py existed at evidence_commit=sha1!
            ext_pinned = self._base_dead_ends(sha2[:10])
            ext_pinned["items"].append(
                {
                    "id": "DE-48",
                    "grade": "D",
                    "action": "freeze_retire",
                    "status": "standing",
                    "status_as_of": sha2[:10],
                    "evidence_commit": sha1[:10],
                    "archetype": "real_world_empirical_defeats",
                    "rules": ["RL-11"],
                    "evidence": ["HEAD:mirror/mirror_core.py"],
                }
            )
            self.assertEqual(CV.check_rl_de_bidirectional_and_evidence(root, ext_pinned), [])

            # File exists today (sha2) but was absent at evidence_commit=sha1: must fail!
            ext_absent = self._base_dead_ends(sha2[:10])
            ext_absent["items"].append(
                {
                    "id": "DE-48",
                    "grade": "D",
                    "action": "freeze_retire",
                    "status": "standing",
                    "status_as_of": sha2[:10],
                    "evidence_commit": sha1[:10],
                    "archetype": "real_world_empirical_defeats",
                    "rules": ["RL-11"],
                    "evidence": ["HEAD:docs/only_today.md"],
                }
            )
            errs_absent = CV.check_rl_de_bidirectional_and_evidence(root, ext_absent)
            self.assertTrue(any(f"missing at entry commit {sha1[:10]}: docs/only_today.md" in e for e in errs_absent), errs_absent)

    def test_check4_anti_immunization_strict_ints_and_archetype_keys(self) -> None:
        good = self._base_dead_ends()
        self.assertEqual(CV.check_dead_ends_anti_immunization_and_summary(good), [])

        # Same total sum (2 == 2) but per-key mismatch MUST fail!
        same_sum = self._base_dead_ends()
        same_sum["items"].append(
            {
                **same_sum["items"][0],
                "id": "DE-02",
                "archetype": "real_world_empirical_defeats",
            }
        )
        same_sum["summary"]["total_items"] = 2
        same_sum["summary"]["by_grade"] = {"D": 2}
        same_sum["summary"]["by_action"] = {"freeze_retire": 2}
        same_sum["summary"]["by_status"] = {"standing": 2}
        same_sum["summary"]["by_archetype"] = {"baked_in_premises_and_vacuity": 2}
        errs_same_sum = CV.check_dead_ends_anti_immunization_and_summary(same_sum)
        self.assertTrue(
            any("summary.by_archetype=" in e and "!= derived" in e for e in errs_same_sum),
            errs_same_sum,
        )

        # Missing archetype on numbered DE card must fail
        missing_arch = self._base_dead_ends()
        del missing_arch["items"][0]["archetype"]
        errs_missing_arch = CV.check_dead_ends_anti_immunization_and_summary(missing_arch)
        self.assertTrue(any("missing non-empty 'archetype'" in e for e in errs_missing_arch), errs_missing_arch)

        bad = self._base_dead_ends()
        bad["items"][0]["log"][0]["residual_defect"] = "   "
        bad["summary"]["by_grade"] = {"D": True}
        bad["summary"]["by_archetype"] = {"invented": 1, "baked_in_premises_and_vacuity": 99}
        errs = CV.check_dead_ends_anti_immunization_and_summary(bad)
        self.assertTrue(any("missing non-empty residual_defect" in e for e in errs), errs)
        self.assertTrue(any("by_grade must be a dict of strict non-negative ints" in e for e in errs), errs)
        self.assertTrue(any("unknown key(s): ['invented']" in e for e in errs), errs)
        self.assertTrue(any("by_archetype sum=100" in e for e in errs), errs)

    def test_check5_runtime_de30_cjk_adjacent_missing_target_and_unmatched_markers(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            gdir = root / "mirror" / "guards"
            gdir.mkdir(parents=True, exist_ok=True)
            (gdir / "clean_guard.py").write_text(
                'DE30_BOUNDARY_NOTE = "B-TCB"\ndef f():\n    return {"de30_note": "ok"}\n',
                encoding="utf-8",
            )
            errs_missing = CV.check_runtime_de30_boundary_lint(root, require_all_targets=True)
            self.assertTrue(any("target missing" in e for e in errs_missing), errs_missing)

            self.assertEqual(CV.check_runtime_de30_boundary_lint(root, require_all_targets=False), [])

            (gdir / "bad_guard.py").write_text("# DE-30边界\n", encoding="utf-8")
            errs = CV.check_runtime_de30_boundary_lint(root, require_all_targets=False)
            self.assertEqual(len(errs), 1, errs)
            self.assertIn("mirror/guards/bad_guard.py:1", errs[0])
            self.assertIn("B-TCB / B-INPUT / B-ORACLE", errs[0])

            # Unmatched, nested, or malformed S5_DE30_LINT_* markers in cutover_verify.py must fail
            wdir = root / "wen" / "scripts"
            wdir.mkdir(parents=True, exist_ok=True)
            (wdir / "cutover_verify.py").write_text("# S5_DE30_LINT_BEGIN\n# DE-30\n", encoding="utf-8")
            errs_m = CV.check_runtime_de30_boundary_lint(root, require_all_targets=False)
            self.assertTrue(any("1 or 2 non-nested" in e for e in errs_m), errs_m)

            (wdir / "cutover_verify.py").write_text(
                "# S5_DE30_LINT_BEGIN\n# S5_DE30_LINT_BEGIN\n# DE-30\n# S5_DE30_LINT_END\n# S5_DE30_LINT_END\n",
                encoding="utf-8",
            )
            errs_n = CV.check_runtime_de30_boundary_lint(root, require_all_targets=False)
            self.assertTrue(any("1 or 2 non-nested" in e for e in errs_n), errs_n)

            (wdir / "cutover_verify.py").write_text(
                "# S5_DE30_LINT_BEGIN\n# S5_DE30_LINT_END\n# S5_DE30_LINT_TYPO\n",
                encoding="utf-8",
            )
            errs_typo = CV.check_runtime_de30_boundary_lint(root, require_all_targets=False)
            self.assertTrue(any("malformed S5_DE30_LINT_* marker" in e for e in errs_typo), errs_typo)

            # Documented historical ONTOLOGY-100 context adjacent to DE-30 is allowed; far away fails
            (wdir / "cutover_verify.py").write_text(
                "# S5_DE30_LINT_BEGIN\n# S5_DE30_LINT_END\n",
                encoding="utf-8",
            )
            (wdir / "README.md").write_text(
                "Historical DE-30: ONTOLOGY-100 inflation.\n"
                "ONTOLOGY-100 is unrelated here; " + ("x" * 40) + " DE-30 runtime bug.\n",
                encoding="utf-8",
            )
            errs_hist_md = CV.check_runtime_de30_boundary_lint(root, require_all_targets=False)
            readme_errs = [e for e in errs_hist_md if "README.md" in e]
            self.assertEqual(len(readme_errs), 1, readme_errs)
            self.assertIn("README.md:2", readme_errs[0])

    def test_check_history_integrity_live_wiring_and_tamper_detection(self) -> None:
        dr: str | None = None
        has_main = subprocess.run(
            ["git", "-C", str(REPO_ROOT), "rev-parse", "--verify", "--quiet", "refs/heads/main"],
            capture_output=True,
            text=True,
            check=False,
        )
        if has_main.returncode == 0:
            mb_cp = subprocess.run(
                ["git", "-C", str(REPO_ROOT), "merge-base", "main", "HEAD"],
                capture_output=True,
                text=True,
                check=False,
            )
            head_cp = subprocess.run(
                ["git", "-C", str(REPO_ROOT), "rev-parse", "HEAD"],
                capture_output=True,
                text=True,
                check=False,
            )
            if mb_cp.returncode == 0 and head_cp.returncode == 0:
                mb = mb_cp.stdout.strip()
                head = head_cp.stdout.strip()
                if mb and head and mb != head:
                    dr = f"{mb}..HEAD"
        res = CV.check_history_integrity(REPO_ROOT, diff_range=dr)
        self.assertTrue(res["ok"], res.get("errors"))

        # Non-trivial wiring check: tampered prefix & bare DE-30 in temp repo must fail check_history_integrity
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            sha = _init_temp_git_repo(root)
            (root / "docs").mkdir(parents=True, exist_ok=True)
            (root / "docs" / "RED-LINES.zh.md").write_text(
                "## 快速扫描索引\n"
                "| [`RL-01`](#rl-01) | q | `A` | `尺1` | `active` | `DE-01` |\n\n"
                "### `RL-01` · One\n- **basis:** `[DE-01]`\n",
                encoding="utf-8",
            )
            hist_data = root / "history" / "archaeology" / "data"
            hist_ledgers = root / "history" / "archaeology" / "ledgers"
            hist_data.mkdir(parents=True, exist_ok=True)
            hist_ledgers.mkdir(parents=True, exist_ok=True)
            (hist_data / "dead_ends.json").write_text(
                json.dumps(self._base_dead_ends(sha[:10])),
                encoding="utf-8",
            )
            (hist_ledgers / "dead-ends-and-retractions.zh.md").write_text(
                "tampered ledger\n",
                encoding="utf-8",
            )
            gdir = root / "mirror" / "guards"
            gdir.mkdir(parents=True, exist_ok=True)
            (gdir / "bad.py").write_text("# DE-30边界\n", encoding="utf-8")
            bad_res = CV.check_history_integrity(root)
            self.assertFalse(bad_res["ok"])
            joined = "\n".join(bad_res["errors"])
            self.assertIn("frozen prefix requires", joined)
            self.assertIn("mirror/guards/bad.py:1: bare 'DE-30' token", joined)


if __name__ == "__main__":
    unittest.main()
