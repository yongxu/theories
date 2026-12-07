#!/usr/bin/env python3
"""Hardened negative tamper tests for `SeeingTheWay` (`«见道»`) verifier (-O-safe).

AI-written (Row JD1 tamper suite v2, 3 December 2026).
Every negative case requires `(RuntimeError, ValueError)` with its EXACT intended diagnostic substring.
"""
from __future__ import annotations

import os
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
BECOMING_DIR = LEAN_ROOT / "becoming"
if str(BECOMING_DIR) not in sys.path:
    sys.path.insert(0, str(BECOMING_DIR))
import check_becoming as core  # noqa: E402
import check_seeing_the_way as chk  # noqa: E402
import module_checker as mc  # noqa: E402


def expect_fail(label: str, expected_substr: str, fn) -> None:
    try:
        fn()
    except (RuntimeError, ValueError) as exc:
        msg = str(exc)
        chk.require(
            expected_substr in msg,
            f"TAMPER DIAGNOSTIC MISMATCH ({label}): expected {expected_substr!r} in {msg!r}",
        )
        return
    raise RuntimeError(f"TAMPER TEST FAILED TO REJECT: {label}")


def main() -> None:
    # 1. Core escape & metaprogramming tokens
    expect_fail(
        "sorry token",
        "Disallowed token or declaration keyword",
        lambda: chk.scan_stw_module("SeeingTheWay.Glyphs", b"theorem t : True := by sorry\n"),
    )
    expect_fail(
        "axiom token",
        "Disallowed token or declaration keyword",
        lambda: chk.scan_stw_module("SeeingTheWay.Glyphs", b"axiom a : True\n"),
    )
    expect_fail(
        "private token",
        "Unaudited private or unnamed-instance declarations",
        lambda: chk.scan_stw_module("SeeingTheWay.Glyphs", b"def ok : Nat := 0\nprivate def p : Nat := 0\n"),
    )
    expect_fail(
        "partial token",
        "Disallowed metaprogramming/partial token",
        lambda: chk.scan_stw_module("SeeingTheWay.Glyphs", b"partial def loop : Nat := loop\n"),
    )
    expect_fail(
        "macro token",
        "Disallowed metaprogramming/partial token",
        lambda: chk.scan_stw_module("SeeingTheWay.Glyphs", b"macro \"x\" : term => `(1)\n"),
    )
    expect_fail(
        "elab token",
        "Disallowed metaprogramming/partial token",
        lambda: chk.scan_stw_module("SeeingTheWay.Glyphs", b"elab \"x\" : term => pure default\n"),
    )
    expect_fail(
        "app_unexpander token",
        "Disallowed metaprogramming/partial token",
        lambda: chk.scan_stw_module("SeeingTheWay.Glyphs", b"@[app_unexpander Nat] def u := 1\n"),
    )
    expect_fail(
        "unscoped notation",
        "Unscoped notation declaration disallowed",
        lambda: chk.scan_stw_module("SeeingTheWay.Glyphs", b"notation \"ZZ\" => Nat\n"),
    )
    expect_fail(
        "non-import in root",
        "Root umbrella must hold imports only",
        lambda: chk.scan_stw_module("SeeingTheWay", b"import SeeingTheWay.Glyphs\ndef x := 1\n"),
    )

    # 2. Strict import allowlist (including direct imports on SeeingTheWay root & submodules)
    expect_fail(
        "direct import Lean in root",
        "Disallowed direct import in SeeingTheWay module",
        lambda: chk.scan_stw_module("SeeingTheWay", b"import Lean\nimport SeeingTheWay.Glyphs\n"),
    )
    expect_fail(
        "direct import Std in submodule",
        "Disallowed direct import in SeeingTheWay module",
        lambda: chk.scan_stw_module("SeeingTheWay.Glyphs", b"import Std\ndef x : Nat := 0\n"),
    )
    expect_fail(
        "direct import Mathlib in submodule",
        "Disallowed direct import in SeeingTheWay module",
        lambda: chk.scan_stw_module("SeeingTheWay.Glyphs", b"import Mathlib.Data.Real.Basic\ndef x : Nat := 0\n"),
    )
    expect_fail(
        "transitive import Lean in inherited",
        "Disallowed transitive import in inherited module",
        lambda: chk.validate_module_raw_imports("Becoming.Fake", ["Lean"], is_stw=False),
    )
    expect_fail(
        "transitive import Std outside GenerativeCore",
        "Disallowed transitive import in inherited module",
        lambda: chk.validate_module_raw_imports("Becoming.Fake", ["Std"], is_stw=False),
    )
    expect_fail(
        "leading-space import Lean in root",
        "Disallowed direct import in SeeingTheWay module",
        lambda: chk.scan_stw_module("SeeingTheWay", b"  import Lean\nimport SeeingTheWay.Glyphs\n"),
    )
    expect_fail(
        "inline-comment import Lean in submodule",
        "Disallowed direct import in SeeingTheWay module",
        lambda: chk.scan_stw_module("SeeingTheWay.Glyphs", b"/- hi -/ import Lean\ndef x : Nat := 0\n"),
    )
    expect_fail(
        "import all syntax rejected",
        "Unsupported or malformed import syntax",
        lambda: chk.scan_stw_module("SeeingTheWay.Glyphs", b"import all SeeingTheWay.Glyphs\ndef x : Nat := 0\n"),
    )

    # 3. Environment audit: kernel imports, axiom leak, syntax sugar inventory, unsafe constant, missing/extra decls
    bad_kernel_imp_env = (
        "ENV_IMPORT\tInit\n"
        "ENV_IMPORT\tLean\n"
        "ENV_CONST\t«见道».foo\t[]\tfalse\ttrue\tfalse\tfalse\tfalse\n"
        "ENV_AUDIT_DONE COUNT=1\n"
    )
    expect_fail(
        "forged kernel ENV_IMPORT Lean",
        "Disallowed direct import in SeeingTheWay module",
        lambda: chk.audit_module_environment(
            bad_kernel_imp_env,
            [{"kind": "theorem", "name": "«见道».foo"}],
            target="SeeingTheWay.SelectionAndShift",
            allowed_axioms=frozenset(),
            expected_imports=[],
        ),
    )

    mismatched_kernel_imp_env = (
        "ENV_IMPORT\tInit\n"
        "ENV_IMPORT\tSeeingTheWay.Glyphs\n"
        "ENV_CONST\t«见道».foo\t[]\tfalse\ttrue\tfalse\tfalse\tfalse\n"
        "ENV_AUDIT_DONE COUNT=1\n"
    )
    expect_fail(
        "kernel import set disagrees with source imports",
        "Kernel `.olean` import set disagrees with source imports",
        lambda: chk.audit_module_environment(
            mismatched_kernel_imp_env,
            [{"kind": "theorem", "name": "«见道».foo"}],
            target="SeeingTheWay.SelectionAndShift",
            allowed_axioms=frozenset(),
            expected_imports=[],
        ),
    )

    fake_env = "ENV_CONST\t«见道».foo\t[propext]\tfalse\ttrue\tfalse\tfalse\tfalse\nENV_AUDIT_DONE COUNT=1\n"
    expect_fail(
        "propext in 0-axiom env",
        "Disallowed axiom in environment constant",
        lambda: chk.audit_module_environment(
            fake_env,
            [{"kind": "theorem", "name": "«见道».foo"}],
            target="SeeingTheWay.SelectionAndShift",
            allowed_axioms=frozenset(),
        ),
    )

    unapproved_zero_ax_sugar = (
        "ENV_CONST\t«见道».foo\t[]\tfalse\ttrue\tfalse\tfalse\tfalse\n"
        "ENV_CONST\t«见道».rogueUnexpander\t[]\tfalse\ttrue\tfalse\ttrue\tfalse\n"
        "ENV_AUDIT_DONE COUNT=2\n"
    )
    expect_fail(
        "unapproved 0-axiom syntax sugar",
        "Unapproved syntax-sugar constant",
        lambda: chk.audit_module_environment(
            unapproved_zero_ax_sugar,
            [{"kind": "theorem", "name": "«见道».foo"}],
            target="SeeingTheWay.Glyphs",
            allowed_axioms=frozenset(),
        ),
    )

    incomplete_sugar_env = (
        "ENV_CONST\t«见道».«道»\t[]\tfalse\ttrue\tfalse\tfalse\tfalse\n"
        "ENV_CONST\t«见道».«term闭[_]_»\t[]\tfalse\ttrue\tfalse\ttrue\tfalse\n"
        "ENV_AUDIT_DONE COUNT=2\n"
    )
    expect_fail(
        "incomplete syntax-sugar inventory",
        "Notation syntax-sugar inventory mismatch",
        lambda: chk.audit_module_environment(
            incomplete_sugar_env,
            [{"kind": "def", "name": "«见道».«道»"}],
            target="SeeingTheWay.Glyphs",
            allowed_axioms=frozenset(),
        ),
    )

    unsafe_env = "ENV_CONST\t«见道».foo\t[]\tfalse\ttrue\tfalse\tfalse\ttrue\nENV_AUDIT_DONE COUNT=1\n"
    expect_fail(
        "unsafe user constant",
        "Unsafe non-compiler constant",
        lambda: chk.audit_module_environment(
            unsafe_env,
            [{"kind": "def", "name": "«见道».foo"}],
            target="SeeingTheWay.SelectionAndShift",
            allowed_axioms=frozenset(),
        ),
    )

    empty_env = "ENV_AUDIT_DONE COUNT=0\n"
    expect_fail(
        "environment count below registry",
        "Environment constant count mismatch",
        lambda: chk.audit_module_environment(
            empty_env,
            [{"kind": "theorem", "name": "«见道».foo"}],
            target="SeeingTheWay.SelectionAndShift",
            allowed_axioms=frozenset(),
        ),
    )

    wrong_decl_env = "ENV_CONST\t«见道».other\t[]\tfalse\ttrue\tfalse\tfalse\tfalse\nENV_AUDIT_DONE COUNT=1\n"
    expect_fail(
        "missing declaration",
        "Scanned declarations missing from environment",
        lambda: chk.audit_module_environment(
            wrong_decl_env,
            [{"kind": "theorem", "name": "«见道».foo"}],
            target="SeeingTheWay.SelectionAndShift",
            allowed_axioms=frozenset(),
        ),
    )

    extra_env = (
        "ENV_CONST\t«见道».foo\t[]\tfalse\ttrue\tfalse\tfalse\tfalse\n"
        "ENV_CONST\t«见道».sneaky\t[]\tfalse\ttrue\tfalse\tfalse\tfalse\n"
        "ENV_AUDIT_DONE COUNT=2\n"
    )
    expect_fail(
        "unaccounted constant",
        "Source-authored declaration missing from registry",
        lambda: chk.audit_module_environment(
            extra_env,
            [{"kind": "theorem", "name": "«见道».foo"}],
            target="SeeingTheWay.SelectionAndShift",
            allowed_axioms=frozenset(),
        ),
    )

    expect_fail(
        "closure compiled header import mismatch on inherited module",
        "Disallowed transitive import in inherited module",
        lambda: chk.audit_closure_imports(
            "CLOSURE_IMPORT\tBecoming.Fake\tInit\nCLOSURE_IMPORT\tBecoming.Fake\tStd\nCLOSURE_IMPORTS_DONE COUNT=1\n",
            ["Becoming.Fake"],
            {"Becoming.Fake": b""},
        ),
    )

    # 4. Positive test: registered 0-axiom CJK constant + exact syntax-sugar inventory + matching kernel imports
    glyph_sugar_lines = "".join(
        f"ENV_CONST\t{name}\t[]\tfalse\ttrue\tfalse\ttrue\tfalse\n"
        for name in sorted(chk.ALLOWED_SYNTAX_SUGAR["SeeingTheWay.Glyphs"])
    )
    expected_count = 1 + len(chk.ALLOWED_SYNTAX_SUGAR["SeeingTheWay.Glyphs"])
    good_env = (
        "ENV_IMPORT\tInit\n"
        "ENV_IMPORT\tBecoming.Grammar\n"
        "ENV_CONST\t«见道».«道»\t[]\tfalse\ttrue\tfalse\tfalse\tfalse\n"
        + glyph_sugar_lines
        + f"ENV_AUDIT_DONE COUNT={expected_count}\n"
    )
    summary = chk.audit_module_environment(
        good_env,
        [{"kind": "def", "name": "«见道».«道»"}],
        target="SeeingTheWay.Glyphs",
        allowed_axioms=frozenset(),
        expected_imports=["Becoming.Grammar"],
    )
    chk.require(summary["axioms"] == [], ("Expected empty axioms", summary))
    chk.require(
        summary["notation_syntax_constants"] == len(chk.ALLOWED_SYNTAX_SUGAR["SeeingTheWay.Glyphs"]),
        ("Expected exact Glyphs syntax-sugar count", summary),
    )

    # 5. Real Lean negative kernel tamper (only when compiled .olean root is provided or .lake exists)
    olean_root = (
        Path(os.environ["BECOMING_OLEAN_ROOT"])
        if os.environ.get("BECOMING_OLEAN_ROOT")
        else (LEAN_ROOT / ".lake" / "build" / "lib" / "lean")
    )
    if olean_root.is_dir():
        command, _, _ = core.resolve_lean(HERE, chk.TOOLCHAIN, chk.DEFAULT_LEAN)
        env = {**os.environ, "LEAN_PATH": str(olean_root)}
        with tempfile.TemporaryDirectory(prefix="stw-lean-tamper-") as td:
            tdir = Path(td)
            pos = tdir / "Pos.lean"
            pos.write_text(
                "import SeeingTheWay\nopen Becoming «见道»\n"
                "example : Unrestricted «人机共见构».sig := «人机正见证».2.2.2.2.2.2.2.2.1\n",
                encoding="utf-8",
            )
            p_pos = subprocess.run([*command, str(pos)], cwd=str(tdir), env=env, text=True, capture_output=True, timeout=120)
            chk.require(p_pos.returncode == 0, ("SeeingTheWay positive control failed", p_pos.stdout + p_pos.stderr))

            neg = tdir / "Neg.lean"
            neg.write_text(
                "import SeeingTheWay\nopen Becoming «见道»\n"
                "#check @«去无偏则失普遍关切»\n"
                "example : Unrestricted «偏私关切» := «人机正见证».2.2.2.2.2.2.2.2.1\n",
                encoding="utf-8",
            )
            p_neg = subprocess.run([*command, str(neg)], cwd=str(tdir), env=env, text=True, capture_output=True, timeout=120)
            chk.require(p_neg.returncode != 0, "SeeingTheWay negative tamper unexpectedly compiled!")
            low = (p_neg.stdout + p_neg.stderr).lower()
            chk.require("unknown identifier" not in low and "unknown constant" not in low, ("Missing symbol in negative tamper", p_neg.stdout + p_neg.stderr))
            print("test_seeing_the_way_tampers: PASS (27/27 negative + 1 positive + Lean negative tamper)")
    else:
        print("test_seeing_the_way_tampers: PASS (27/27 negative + 1 positive)")


if __name__ == "__main__":
    main()
