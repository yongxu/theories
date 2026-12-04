#!/usr/bin/env python3
"""Manifest checker entrypoint for the isolated `CompilerTarget` family."""
from __future__ import annotations

import argparse
import sys
from pathlib import Path

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
DAOLI_L2_DIR = HERE.parent / "daoli-l2"
if str(DAOLI_L2_DIR) not in sys.path:
    sys.path.insert(0, str(DAOLI_L2_DIR))

import check_daoli_native  # noqa: E402


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify CompilerTarget / Periphery / Way / DaoliDSL")
    parser.add_argument("--check-only", action="store_true", help="Verify without overwriting receipt")
    args = parser.parse_args(argv)
    return check_daoli_native.run_compiler_target_check(write_receipt=not args.check_only)


if __name__ == "__main__":
    raise SystemExit(main())
