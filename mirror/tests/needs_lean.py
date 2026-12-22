"""Skip marker for the tests that run Lean, so a machine without Lean says so instead of failing."""

from pathlib import Path
import shutil
import unittest

_HAS_LEAN = bool(shutil.which("lake")) or (Path.home() / ".elan" / "bin" / "lake").is_file()
needs_lean = unittest.skipUnless(_HAS_LEAN, "needs a Lean toolchain: no `lake` on PATH or in ~/.elan/bin")
