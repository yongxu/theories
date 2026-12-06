#!/usr/bin/env python3
"""-O-safe citation, Lean-receipt, and empirical-probe verifier for OrderCondensation (`OC1`).

Zero bare `assert` statements; every invariant uses `require(...)`.
Verifies:
1. All formal Lean theorem anchors in `citations.json` against
   `order-condensation-verification.json` (`[]` zero axioms, `schema_version == 3`,
   `status == "passed"`, `python_optimize == True`, `tampers_checked == True`),
   live `.lean` source SHA-256 and declaration line numbers, and presence in both
   `paper-zh.md` and `paper-en.md`.
2. All empirical metric bindings in `citations.json` against
   `experiments/seeing-to-counting-probe/results/probe_report.json` (SHA-256 parity,
   exact JSON key-path resolution, expected value/format match, and presence in both
   `paper-zh.md` and `paper-en.md`).
3. Epistemic discipline & hygiene: four registers (`理 ⊢`, `用 ▷`, `验 ⊭`, `独 ⊭`),
   explicit `SYNTHETIC_REFERENCE_ADAPTER_ONLY` Probe 2 disclosure, and zero literal
   home directory paths across manuscripts and manifest.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Any

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
LEAN_DIR = (
    REPO_ROOT
    / "experiments/integrated-correction/general-framework/generative-basis/lean/order-condensation"
)
RECEIPT_PATH = LEAN_DIR / "order-condensation-verification.json"
PROBE_DIR = REPO_ROOT / "experiments/seeing-to-counting-probe"
PROBE_REPORT_PATH = PROBE_DIR / "results/probe_report.json"
PAPER_ZH = HERE / "paper-zh.md"
PAPER_EN = HERE / "paper-en.md"
CITATIONS_PATH = HERE / "citations.json"
FORBIDDEN_HOME_PREFIX = "/" + "Users" + "/"


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"OC1 PAPER VERIFICATION FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def resolve_key_path(doc: Any, key_path: str) -> Any:
    """Resolve a dot-separated JSON key path (supporting list integer indices)."""
    cur = doc
    for part in key_path.split("."):
        if isinstance(cur, dict):
            require(part in cur, f"Key {part!r} missing while resolving {key_path!r}")
            cur = cur[part]
        elif isinstance(cur, list):
            require(part.isdigit(), f"Non-integer index {part!r} for list in {key_path!r}")
            idx = int(part)
            require(0 <= idx < len(cur), f"Index {idx} out of range in {key_path!r}")
            cur = cur[idx]
        else:
            raise RuntimeError(
                f"OC1 PAPER VERIFICATION FAILURE: Cannot traverse {part!r} in non-container at {key_path!r}"
            )
    return cur


def values_match(actual: Any, expected: Any, tol: float | None = None) -> bool:
    if isinstance(expected, bool) or isinstance(actual, bool):
        return isinstance(actual, bool) and isinstance(expected, bool) and actual is expected
    if isinstance(expected, (int, float)) and isinstance(actual, (int, float)):
        if tol is not None:
            return abs(float(actual) - float(expected)) <= float(tol)
        if isinstance(expected, int) and isinstance(actual, int):
            return actual == expected
        return abs(float(actual) - float(expected)) <= 1e-9
    return actual == expected


def check_no_home_paths(path: Path, text: str) -> None:
    require(
        FORBIDDEN_HOME_PREFIX not in text,
        f"Literal home directory prefix found in {path.name}",
    )


def verify_citations(strict_lines: bool = True) -> dict[str, Any]:
    require(RECEIPT_PATH.is_file(), f"Missing Lean receipt {RECEIPT_PATH}")
    require(PROBE_REPORT_PATH.is_file(), f"Missing probe report {PROBE_REPORT_PATH}")
    require(CITATIONS_PATH.is_file(), f"Missing {CITATIONS_PATH}")
    require(PAPER_ZH.is_file() and PAPER_EN.is_file(), "Missing paper-zh.md or paper-en.md")

    cit_raw = CITATIONS_PATH.read_text(encoding="utf-8")
    zh_text = PAPER_ZH.read_text(encoding="utf-8")
    en_text = PAPER_EN.read_text(encoding="utf-8")

    check_no_home_paths(CITATIONS_PATH, cit_raw)
    check_no_home_paths(PAPER_ZH, zh_text)
    check_no_home_paths(PAPER_EN, en_text)

    for marker in ("理 ⊢", "用 ▷", "验 ⊭", "独 ⊭", "SYNTHETIC_REFERENCE_ADAPTER_ONLY"):
        require(marker in zh_text, f"Required epistemic/scope marker {marker!r} missing in paper-zh.md")
        require(marker in en_text, f"Required epistemic/scope marker {marker!r} missing in paper-en.md")

    receipt = json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))
    require(receipt.get("status") == "passed", "Lean receipt status != passed")
    require(receipt.get("python_optimize") is True, "Lean receipt python_optimize != True")
    require(receipt.get("tampers_checked") is True, "Lean receipt tampers_checked != True")
    require(receipt.get("schema_version") == 3, "Expected schema_version == 3 Lean receipt")

    actual_receipt_sha = sha256_file(RECEIPT_PATH)
    cits = json.loads(cit_raw)
    require(cits.get("receipt_sha256") == actual_receipt_sha, "citations.json receipt_sha256 mismatch")

    actual_probe_sha = sha256_file(PROBE_REPORT_PATH)
    require(
        cits.get("probe_report_sha256") == actual_probe_sha,
        "citations.json probe_report_sha256 mismatch",
    )
    probe_report = json.loads(PROBE_REPORT_PATH.read_text(encoding="utf-8"))

    anchors = cits.get("anchors", [])
    require(len(anchors) > 0, "No Lean theorem anchors found in citations.json")

    raw_modules = receipt.get("modules", [])
    if isinstance(raw_modules, list):
        modules = {m["module"]: m for m in raw_modules if isinstance(m, dict) and "module" in m}
    elif isinstance(raw_modules, dict):
        modules = raw_modules
    else:
        modules = {}

    for a in anchors:
        mod_short = a["module"]
        mod_rec = modules.get(mod_short) or modules.get(f"OrderCondensation.{mod_short}")
        require(mod_rec is not None, f"Module {mod_short} missing in receipt")
        fpath = LEAN_DIR.parent / a["file"]
        require(fpath.is_file(), f"Missing Lean source file {fpath}")
        require(sha256_file(fpath) == mod_rec.get("sha256"), f"Source SHA mismatch for {a['file']}")
        short_thm = a["full_name"].split(".")[-1]
        require(short_thm in zh_text, f"Theorem {short_thm} missing from paper-zh.md")
        require(short_thm in en_text, f"Theorem {short_thm} missing from paper-en.md")
        src_lines = fpath.read_text(encoding="utf-8").splitlines()
        if strict_lines:
            ln = int(a["line"])
            require(1 <= ln <= len(src_lines), f"Line out of range for {a['full_name']}")
            require(
                re.search(rf"\btheorem\s+{re.escape(short_thm)}\b", src_lines[ln - 1]) is not None,
                f"Line {ln} in {a['file']} does not declare {short_thm}",
            )
        axs = mod_rec.get("authored_theorems", {}).get(a["full_name"])
        require(axs is not None, f"{a['full_name']} missing from receipt authored_theorems")
        require(axs == [], f"L1 theorem {a['full_name']} has non-empty axioms {axs}")

    emp_metrics = cits.get("empirical_metrics", [])
    require(len(emp_metrics) > 0, "No empirical_metrics found in citations.json")
    for m in emp_metrics:
        key_path = m["key_path"]
        expected = m["expected"]
        tol = m.get("tolerance")
        actual = resolve_key_path(probe_report, key_path)
        require(
            values_match(actual, expected, tol=tol),
            f"Empirical metric {m['id']} ({key_path}) mismatch: actual={actual!r} expected={expected!r}",
        )
        for token in m.get("paper_tokens", []):
            require(token in zh_text, f"Empirical token {token!r} ({m['id']}) missing from paper-zh.md")
            require(token in en_text, f"Empirical token {token!r} ({m['id']}) missing from paper-en.md")

    total_verified = len(anchors) + len(emp_metrics)
    return {
        "status": "passed",
        "citations_verified": total_verified,
        "lean_anchors_verified": len(anchors),
        "empirical_metrics_verified": len(emp_metrics),
        "receipt_sha256": actual_receipt_sha,
        "probe_report_sha256": actual_probe_sha,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Verify OC1 paper Lean & empirical citations.")
    ap.add_argument("--no-strict-lines", action="store_true")
    ap.add_argument("--strict-lines", action="store_true")
    ap.add_argument("--gate", action="store_true", help="Collection gate mode")
    args = ap.parse_args()
    strict_lines = not args.no_strict_lines
    res = verify_citations(strict_lines=strict_lines)
    print(json.dumps(res, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
