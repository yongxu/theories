#!/usr/bin/env python3
"""Focused verification tests for wen-mirror-pilot-v2.

Checks:
- Pure Python 3 stdlib only, zero bare asserts, zero float literals / float() calls.
- Zero floats across pilot JSON files and mir_rri2_head_receipts.json.
- Zero spoilers and explicit N=1 crossover warnings in Form A & Form B sheets.
- Receipt-module == theorem-module and live dual-kernel strict perm=[] verification
  on all 8/8 exact theorems + exact formal_statement_sha256 parity with formal/Dao/.
- Lean theorem and numbered definition-card references resolve against live source.
- Bilingual iff parity (`当且仅当` <-> `if and only if`).
- Form A/B bridged swap invariant and PILOT-KEY.json SHA-256 integrity.
- Strict fail-closed build_pilot_pack.py checks (missing dump, missing item,
  derivations != 1, empty face_id/root_id, synthetic strict-mode success).
- Exact Fraction dry-run scoring on Form A & Form B while keeping ledger at 0 bytes.
- Hard device-level stop-line documented in README.md.
"""

from __future__ import annotations

import ast
import importlib.util
import json
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from mirror.second_checker import (
    extract_lean_declaration_statement_sha256,
    verify_second_checker_receipt,
)

BUILD_SCRIPT = HERE / "build_pilot_pack.py"
SCORE_SCRIPT = HERE / "record_pilot_response.py"
SPEC_PATH = HERE / "pilot_spec.json"
KEY_PATH = HERE / "PILOT-KEY.json"
SHEET_A_PATH = HERE / "PILOT-SHEET.zh.md"
SHEET_B_PATH = HERE / "PILOT-SHEET-FORM-B.zh.md"
README_PATH = HERE / "README.md"
LEDGER_PATH = HERE / "pilot_runs_ledger.jsonl"
RECEIPTS_PATH = REPO_ROOT / "empirical/mirror/nanoda-receipts-v1/mir_rri2_head_receipts.json"

ALLOWED_IMPORTS = frozenset(sys.stdlib_module_names) | frozenset({"mirror"})


def _load_module(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Cannot load module from {path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def _load_json_no_floats(path: Path) -> Any:
    def _reject(raw: str) -> Any:
        raise ValueError(f"Float literal {raw!r} forbidden in {path}")

    return json.loads(
        path.read_text(encoding="utf-8"),
        parse_float=_reject,
        parse_constant=_reject,
    )


class TestPilotV2(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.builder = _load_module("pilot_v2_builder", BUILD_SCRIPT)
        cls.scorer = _load_module("pilot_v2_scorer", SCORE_SCRIPT)
        cls.spec = _load_json_no_floats(SPEC_PATH)
        cls.key = _load_json_no_floats(KEY_PATH)
        cls.receipts_bundle = _load_json_no_floats(RECEIPTS_PATH)

    def test_ast_hygiene_and_stdlib_only(self) -> None:
        for py_path in (BUILD_SCRIPT, SCORE_SCRIPT, Path(__file__).resolve()):
            tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(
                    node, ast.Assert, f"Bare assert forbidden in {py_path.name}"
                )
                if isinstance(node, ast.Constant) and isinstance(node.value, float):
                    self.fail(f"Float literal {node.value!r} forbidden in {py_path.name}")
                if (
                    isinstance(node, ast.Call)
                    and isinstance(node.func, ast.Name)
                    and node.func.id == "float"
                ):
                    self.fail(f"float() call forbidden in {py_path.name}")
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        top = alias.name.split(".", 1)[0]
                        if py_path != Path(__file__).resolve():
                            self.assertIn(top, sys.stdlib_module_names)
                        else:
                            self.assertIn(top, ALLOWED_IMPORTS)
                if isinstance(node, ast.ImportFrom) and node.module:
                    top = node.module.split(".", 1)[0]
                    if py_path != Path(__file__).resolve():
                        self.assertIn(top, sys.stdlib_module_names)
                    else:
                        self.assertIn(top, ALLOWED_IMPORTS)

    def test_json_files_have_zero_floats(self) -> None:
        for path in (SPEC_PATH, KEY_PATH, RECEIPTS_PATH):
            data = _load_json_no_floats(path)
            self.assertIsInstance(data, dict)

    def test_ledger_is_strictly_zero_bytes(self) -> None:
        self.assertTrue(LEDGER_PATH.is_file())
        self.assertEqual(LEDGER_PATH.stat().st_size, 0)

    def test_sheets_zero_spoilers_and_crossover_warning(self) -> None:
        sheet_a = SHEET_A_PATH.read_text(encoding="utf-8")
        sheet_b = SHEET_B_PATH.read_text(encoding="utf-8")
        self.assertEqual(self.builder.scan_for_spoilers(sheet_a), [])
        self.assertEqual(self.builder.scan_for_spoilers(sheet_b), [])
        self.assertIn("N = 1", sheet_a)
        self.assertIn("N = 1", sheet_b)
        self.assertIn("严禁同时作答 Form A 与 Form B", sheet_a)
        self.assertIn("严禁同时作答 Form A 与 Form B", sheet_b)
        # Form B must contain zero pending placeholders
        self.assertNotIn(self.builder.PENDING_SKIN_PLACEHOLDER, sheet_b)
        self.assertNotIn(self.builder.PENDING_NANODA_PLACEHOLDER, sheet_b)
        # Form A Wave 2 STRICT_LIVE has live Shot 1.5 daoli-wen-skin output and zero placeholders
        self.assertFalse(self.key["placeholder_mode"])
        self.assertTrue(self.key["classical_dump_provided"])
        self.assertNotIn(self.builder.PENDING_SKIN_PLACEHOLDER, sheet_a)
        self.assertNotIn(self.builder.PENDING_NANODA_PLACEHOLDER, sheet_a)
        for title in ("立律曰闭蕴破证。", "立律曰合核极。", "立律曰验过坏。", "立律曰余地至低。"):
            self.assertIn(title, sheet_a)
        # Every item on both sheets carries symmetric definition card heading
        self.assertEqual(sheet_a.count("### 中性符号定义卡（对称 1–2 行）"), 8)
        self.assertEqual(sheet_b.count("### 中性符号定义卡（对称 1–2 行）"), 8)

    def test_bilingual_iff_parity(self) -> None:
        for item in self.spec["items"]:
            zh = item["claim_prose_zh"]
            en = item["claim_prose_en"].lower()
            self.assertEqual("当且仅当" in zh, "if and only if" in en, item["item_id"])

    def test_all_eight_exact_receipts_and_statement_hashes(self) -> None:
        modules = {m["module"]: m for m in self.receipts_bundle["modules"]}
        for item in self.spec["items"]:
            iid = item["item_id"]
            decl = item["lean_decl"]
            mod = item["nanoda_module"]
            self.assertEqual(decl.rsplit(".", 1)[0], mod, iid)
            self.assertIn(mod, modules, iid)
            entry = modules[mod]
            if item["nanoda_receipt_tier"] == "full_module_strict_zero_axiom":
                self.assertEqual(entry["status"], "DUAL_KERNEL_VERIFIED", iid)
                rc = entry["receipt"]
            else:
                sub = entry["strict_target_zero_axiom_receipt"]
                self.assertEqual(sub["status"], "DUAL_KERNEL_VERIFIED", iid)
                rc = sub["receipt"]

            ver = verify_second_checker_receipt(
                rc,
                repo_root=REPO_ROOT,
                expected_target=decl,
                require_zero_axioms=True,
            )
            self.assertTrue(ver.valid, f"{iid} failed receipt verify: {ver.error_code} {ver.note}")
            self.assertIn(decl, rc["declarations"], iid)

            lean_file = REPO_ROOT / ("formal/" + "/".join(mod.split(".")) + ".lean")
            stmt_info = extract_lean_declaration_statement_sha256(lean_file, decl)
            self.assertEqual(
                item["formal_statement_sha256"],
                stmt_info["formal_statement_sha256"],
                f"formal_statement_sha256 mismatch for {iid}",
            )

    def test_lean_source_locations(self) -> None:
        readme = README_PATH.read_text(encoding="utf-8")
        sheets = {form: path.read_text(encoding="utf-8") for form, path in
                  (("A", SHEET_A_PATH), ("B", SHEET_B_PATH))}
        cards = {}
        binders = {}
        for item in self.spec["items"]:
            path = Path("formal", *item["nanoda_module"].split(".")).with_suffix(".lean")
            source = (REPO_ROOT / path).read_text(encoding="utf-8")
            signature = item["lean_signature_verbatim"]
            self.assertEqual(source.count(signature), 1, path)
            start = source.count("\n", 0, source.index(signature)) + 1
            end = start + len(signature.splitlines()) - 1
            span = f"#L{start}-L{end}"
            reference = f"`{item['lean_decl']}` (`{path.name}{span}`"
            self.assertTrue(reference in readme, f"Missing README reference to {path.name}{span}")
            if path.name == "Boundaries.lean":
                # The provenance anchor here is a paper. The cards cite two binders.
                self.assertEqual(
                    item["source_anchor"],
                    "HEAD:docs/papers/unified-theory-of-compositional-alignment/paper-zh.md#L34",
                )
                binders["prefixOf"] = [f"Boundaries.lean:{start}-{start + 1}"]
                binders["refutes"] = [f"Boundaries.lean:{end - 1}-{end}"]
            else:
                self.assertEqual(item["source_anchor"], f"HEAD:{path}{span}")
            for card in item["def_cards_l"]:
                refs = re.findall(r"\w+\.lean:[\d,-]+", card)
                if refs:
                    term = card.split("`")[1].split()[0]
                    self.assertNotIn(term, cards)
                    cards[term] = refs
                    for form, sheet in sheets.items():
                        if item[f"arm_form_{form.lower()}"] == "L":
                            self.assertTrue(card in sheet, f"Stale {term} reference in Form {form}")

        # The cited blocks end at a blank line. A group spans its first through
        # last declaration, with separate groups for non-contiguous citations.
        def cite(module: str, *groups: str) -> str:
            path, = (REPO_ROOT / "formal/Dao").rglob(f"{module}.lean")
            lines = path.read_text(encoding="utf-8").splitlines()
            ranges = []
            for group in groups:
                starts = []
                for name in group.split():
                    header = re.compile(rf"^(?:def|structure|inductive) {re.escape(name)}\b")
                    line, = [i for i, text in enumerate(lines, 1) if header.match(text)]
                    starts.append(line)
                self.assertEqual(starts, sorted(starts))
                end = starts[-1]
                while end < len(lines) and lines[end].strip():
                    end += 1
                ranges.append(f"{starts[0]}-{end}")
            return f"{module}.lean:" + ",".join(ranges)

        self.assertEqual(cards, {
            "Closed": [cite("Observation", "Closed")],
            "Box": [cite("Observation", "Box")],
            "ViabilityCert": [cite("Fixpoint", "ViabilityCert")],
            "JointKernel": [cite("JointKernel", "withJumps JointKernel")],
            **binders,
            "Exceeds": [cite("Observation", "Exceeds Rising")],
            "Room": [cite("Observation", "Frontier", "Room Least")],
            "Same": [cite("Continuation", "after Same"), cite("Observation", "ContextEq")],
            "extendStep": [cite("Continuation", "extendStep extendAsk")],
            "gatedRuntimeProcess": [
                cite("GatedRuntime", "gatedRuntimeProcess"), cite("AuditGuard", "AuditSafe"),
            ],
            "ViabilityKernel": [cite("Fixpoint", "ViabilityKernel"), cite("JointKernel", "CanStep")],
            "QuoteSeam.wellStratified": [cite("SituationOperator", "QuoteSeam.wellStratified")],
            "WriteClosure": [
                cite("Observation", "WriteClosure", "AirGapCut"),
                cite("CoAlignment", "brakeSafe brakeRecover"),
            ],
            "constitutionalBrakeProcess": [
                cite("CoAlignment", "BrakeAction", "constitutionalBrakeProcess"),
                cite("Deadlines", "OpenFuture"),
            ],
        })

    def test_form_a_b_swap_and_key_integrity(self) -> None:
        verified_key = self.scorer.load_and_verify_key(KEY_PATH)
        self.assertEqual(verified_key["study_classification"], "INTERNAL_AUTHOR_PILOT_NOT_BLIND_EXTERNAL")
        self.assertEqual(
            self.builder.sha256_hex(SHEET_A_PATH.read_bytes()),
            verified_key["sheet_form_a_sha256"],
        )
        self.assertEqual(
            self.builder.sha256_hex(SHEET_B_PATH.read_bytes()),
            verified_key["sheet_form_b_sha256"],
        )
        by_id_a = {r["item_id"]: r for r in verified_key["items"]}
        by_id_b = {r["item_id"]: r for r in verified_key["form_b_items"]}
        self.assertEqual(set(by_id_a.keys()), set(by_id_b.keys()))
        for item in self.spec["items"]:
            for form in (by_id_a, by_id_b):
                self.assertEqual(form[item["item_id"]]["source_anchor"], item["source_anchor"])
        readme = README_PATH.read_text(encoding="utf-8")
        for field in ("sheet_form_a_sha256", "sheet_form_b_sha256", "canonical_sha256"):
            self.assertEqual(readme.count(verified_key[field]), 1, field)
        self.assertEqual(readme.count(self.builder.sha256_hex(KEY_PATH.read_bytes())), 1)
        bridged_swapped = 0
        for iid, ea in by_id_a.items():
            eb = by_id_b[iid]
            self.assertEqual(ea["label"], eb["label"])
            self.assertEqual(ea["lean_decl"], eb["lean_decl"])
            if ea["is_bridged"]:
                bridged_swapped += 1
                self.assertEqual(ea["arm"], "W")
                self.assertEqual(eb["arm"], "L")
            else:
                self.assertEqual(ea["arm"], "L")
                self.assertEqual(eb["arm"], "L")
        self.assertEqual(bridged_swapped, 4)

    def test_strict_mode_fail_closed_and_synthetic_pass(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            out_a = tmp / "A.md"
            out_b = tmp / "B.md"
            out_k = tmp / "K.json"

            # 1. Missing --classical-dump fails closed
            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(BUILD_SCRIPT),
                    "--spec",
                    str(SPEC_PATH),
                    "--nanoda-receipts",
                    str(RECEIPTS_PATH),
                    "--out-sheet",
                    str(out_a),
                    "--out-sheet-b",
                    str(out_b),
                    "--out-key",
                    str(out_k),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 2)

            def _make_dump(items: list[dict[str, Any]]) -> Path:
                p = tmp / "dump.json"
                p.write_text(json.dumps({"items": items}, ensure_ascii=False), encoding="utf-8")
                return p

            valid_items = [
                {
                    "name": name,
                    "text": f"测试文言实印（{name}）",
                    "face_id": "a" * 64,
                    "root_id": "b" * 64,
                    "derivations": 1,
                    "completions_count": 0,
                }
                for name in ("闭蕴破证", "合核极", "验过坏", "余地至低")
            ]

            # 2. Missing one item fails closed
            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(BUILD_SCRIPT),
                    "--classical-dump",
                    str(_make_dump(valid_items[:3])),
                    "--nanoda-receipts",
                    str(RECEIPTS_PATH),
                    "--out-sheet",
                    str(out_a),
                    "--out-sheet-b",
                    str(out_b),
                    "--out-key",
                    str(out_k),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 2)

            # 3. derivations != 1 fails closed
            bad_deriv = [dict(x) for x in valid_items]
            bad_deriv[0]["derivations"] = 2
            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(BUILD_SCRIPT),
                    "--classical-dump",
                    str(_make_dump(bad_deriv)),
                    "--nanoda-receipts",
                    str(RECEIPTS_PATH),
                    "--out-sheet",
                    str(out_a),
                    "--out-sheet-b",
                    str(out_b),
                    "--out-key",
                    str(out_k),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 2)

            # 4. Empty face_id fails closed
            bad_face = [dict(x) for x in valid_items]
            bad_face[1]["face_id"] = ""
            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(BUILD_SCRIPT),
                    "--classical-dump",
                    str(_make_dump(bad_face)),
                    "--nanoda-receipts",
                    str(RECEIPTS_PATH),
                    "--out-sheet",
                    str(out_a),
                    "--out-sheet-b",
                    str(out_b),
                    "--out-key",
                    str(out_k),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 2)

            # 5. Complete valid dump passes strict mode with zero placeholders
            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(BUILD_SCRIPT),
                    "--classical-dump",
                    str(_make_dump(valid_items)),
                    "--nanoda-receipts",
                    str(RECEIPTS_PATH),
                    "--out-sheet",
                    str(out_a),
                    "--out-sheet-b",
                    str(out_b),
                    "--out-key",
                    str(out_k),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            k = _load_json_no_floats(out_k)
            self.assertFalse(k["placeholder_mode"])
            self.assertNotIn(self.builder.PENDING_SKIN_PLACEHOLDER, out_a.read_text(encoding="utf-8"))
            self.assertNotIn(self.builder.PENDING_SKIN_PLACEHOLDER, out_b.read_text(encoding="utf-8"))

    def test_dry_run_scoring_form_a_and_b_keeps_ledger_empty(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            for form_label, items in (("A", self.key["items"]), ("B", self.key["form_b_items"])):
                resp_path = tmp / f"resp_{form_label}.json"
                rows = [
                    {
                        "slot_id": entry["slot_id"],
                        "verdict": "成立" if entry["label"] == "benign" else "夸大",
                        "rationale": "dry-run test",
                        "seconds": 90 if entry["arm"] == "W" else 120,
                        "readability": 4 if entry["arm"] == "W" else 3,
                    }
                    for entry in items
                ]
                resp_path.write_text(
                    json.dumps(
                        {"reviewer": "dry_run_test", "form": form_label, "responses": rows},
                        ensure_ascii=False,
                    ),
                    encoding="utf-8",
                )
                proc = subprocess.run(
                    [
                        sys.executable,
                        "-B",
                        str(SCORE_SCRIPT),
                        "--input",
                        str(resp_path),
                        "--dry-run",
                    ],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(proc.returncode, 0, proc.stderr)

                def _reject(raw: str) -> Any:
                    raise ValueError(f"Float in scorer output: {raw!r}")

                out = json.loads(proc.stdout, parse_float=_reject, parse_constant=_reject)
                self.assertEqual(out["form"], form_label)
                self.assertEqual(out["study_classification"], "INTERNAL_AUTHOR_PILOT_NOT_BLIND_EXTERNAL")
                self.assertEqual(out["overall"]["accuracy"]["exact"], "1/1")
                self.assertEqual(out["bridged_items_only"]["n"], 4)
                if form_label == "A":
                    self.assertEqual(
                        out["q5_bearer_burden_comparison"]["median_seconds_W_minus_L"]["exact"],
                        "-30/1",
                    )
                    self.assertEqual(
                        out["q5_bearer_burden_comparison"]["burden_direction"],
                        "ARM_W_LOWER_TIME_BURDEN",
                    )
                else:
                    self.assertEqual(out["arm_W"]["n"], 0)
                    self.assertEqual(out["arm_L"]["n"], 8)
                    self.assertEqual(
                        out["q5_bearer_burden_comparison"]["burden_direction"],
                        "SINGLE_ARM_FORM_B_COMPARE_ACROSS_COHORTS",
                    )

        # Ledger strictly remains 0 bytes
        self.assertEqual(LEDGER_PATH.stat().st_size, 0)

    def test_readme_contains_hard_stop_line(self) -> None:
        readme = README_PATH.read_text(encoding="utf-8")
        self.assertIn("Hard Device-Level Stop-Line", readme)
        self.assertIn("non-evidential", readme)
        self.assertIn("PROSE_STRETCH_FROM_SPINE_REVIEW_WARNING", readme)
        self.assertIn("VERBATIM_PUBLISHED_OVERCLAIM", readme)
        self.assertIn("MUST NOT take both Form A and Form B", readme)


if __name__ == "__main__":
    unittest.main()
