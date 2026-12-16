#!/usr/bin/env python3
"""-O-safe citation & Lean-receipt verifier for AestheticCognitionMirror (`HA2`).

Zero bare `assert` statements; every invariant uses `require(...)`.
Verifies all anchored theorems in `citations.json` against
`aesthetic-cognition-mirror-verification.json`, live `.lean` sources, and
`paper-zh.md` / `paper-en.md`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
LEAN_DIR = REPO_ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean/aesthetic-cognition-mirror"
RECEIPT_PATH = LEAN_DIR / "aesthetic-cognition-mirror-verification.json"
PAPER_ZH = HERE / "paper-zh.md"
PAPER_EN = HERE / "paper-en.md"
CITATIONS_PATH = HERE / "citations.json"

STANDARD_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"HA2 PAPER VERIFICATION FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_citations(strict_lines: bool = True) -> dict:
    require(RECEIPT_PATH.exists(), f"Missing Lean receipt {RECEIPT_PATH} (awaiting Slot 10 build)")
    require(CITATIONS_PATH.exists(), f"Missing {CITATIONS_PATH}")
    require(PAPER_ZH.exists() and PAPER_EN.exists(), "Missing paper-zh.md or paper-en.md")

    receipt = json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))
    require(receipt.get("status") == "passed", "Lean receipt status != passed")
    require(receipt.get("python_optimize") is True, "Lean receipt python_optimize != True")
    require(receipt.get("tampers_checked") is True, "Lean receipt tampers_checked != True")
    require(receipt.get("schema_version") == 3, "Expected schema_version == 3 Lean receipt")

    actual_receipt_sha = sha256_file(RECEIPT_PATH)
    cits = json.loads(CITATIONS_PATH.read_text(encoding="utf-8"))
    require(cits.get("receipt_sha256") == actual_receipt_sha, "citations.json receipt_sha256 mismatch")

    zh_text = PAPER_ZH.read_text(encoding="utf-8")
    en_text = PAPER_EN.read_text(encoding="utf-8")
    anchors = cits.get("anchors", [])
    require(len(anchors) > 0, "No citation anchors found")

    raw_modules = receipt.get("modules", [])
    if isinstance(raw_modules, list):
        modules = {m["module"]: m for m in raw_modules if isinstance(m, dict) and "module" in m}
    elif isinstance(raw_modules, dict):
        modules = raw_modules
    else:
        modules = {}

    for a in anchors:
        mod_short = a["module"]
        mod_rec = (
            modules.get(mod_short)
            or modules.get(f"AestheticCognitionMirror.{mod_short}")
            or modules.get(f"AestheticCognitionMirrorDynamics.{mod_short}")
        )
        require(mod_rec is not None, f"Module {mod_short} missing in receipt")
        fpath = LEAN_DIR.parent / a["file"]
        require(fpath.exists(), f"Missing source file {fpath}")
        require(sha256_file(fpath) == mod_rec.get("sha256"), f"Source SHA mismatch for {a['file']}")
        short_thm = a["full_name"].split(".")[-1]
        require(short_thm in zh_text, f"Theorem {short_thm} missing from paper-zh.md")
        require(short_thm in en_text, f"Theorem {short_thm} missing from paper-en.md")
        src_lines = fpath.read_text(encoding="utf-8").splitlines()
        if strict_lines:
            ln = int(a["line"])
            require(1 <= ln <= len(src_lines), f"Line out of range for {a['full_name']}")
            require(
                re.search(rf"\b(theorem|def|abbrev)\s+{re.escape(short_thm)}\b", src_lines[ln - 1]) is not None,
                f"Line {ln} in {a['file']} does not declare {short_thm}",
            )
        axs = mod_rec.get("authored_theorems", {}).get(a["full_name"])
        require(axs is not None, f"{a['full_name']} missing from receipt authored_theorems")
        if mod_rec.get("layer") == "L1":
            require(axs == [], f"L1 theorem {a['full_name']} has non-empty axioms {axs}")
        else:
            require(set(axs) <= STANDARD_AXIOMS, f"L2 theorem {a['full_name']} has custom axioms {axs}")

    return {"status": "passed", "citations_verified": len(anchors), "receipt_sha256": actual_receipt_sha}


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--gate", action="store_true")
    ap.add_argument("--strict-lines", action="store_true", default=True)
    args = ap.parse_args()
    res = verify_citations(strict_lines=args.strict_lines)
    print(json.dumps(res, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
