"""Unified stdlib-only, `-B -O`-safe citation, Lean, receipt, and Markdown verification toolkit for `papers/`."""
from __future__ import annotations

import sys

sys.dont_write_bytecode = True

from . import citations, lean, markdown, receipts

__all__ = ["citations", "lean", "markdown", "receipts"]
