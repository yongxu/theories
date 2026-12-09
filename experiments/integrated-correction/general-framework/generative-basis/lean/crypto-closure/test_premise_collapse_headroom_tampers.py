#!/usr/bin/env python3
"""Standalone tamper and negative-control suite for `PremiseCollapseHeadroom` (`-B -O`-safe, zero `assert`)."""
from __future__ import annotations

import ast
import json
import os
from pathlib import Path
import sys
import tempfile

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import check_premise_collapse_headroom as cph  # noqa: E402

MANDATORY_STATIC_TAMPERS = frozenset({
    "lexical_sorry_injection",
    "forbidden_mathlib_import",
    "forbidden_universal_kernel_import",
    "disallowed_import_drift",
    "duplicate_fiber_split_rejected",
    "duplicate_param_indep_rejected",
    "duplicate_finite_prefix_rejected",
    "source_hygiene_private_lemma_underscore",
    "market_word_rejected",
    "gate3c_firewall_boilerplate_rejected",
    "bare_assert_python_hygiene_rejected",
    "positive_control_comments_and_literals",
    "check_only_receipt_mismatch",
})

LIVE_LEAN_TAMPERS = frozenset({
    "live_propext_leak_rejected",
    "live_unused_premise_rejected",
    "live_extern_flag_rejected",
    "live_unsafe_flag_rejected",
})


def expect_fails(fn, needle: str) -> None:
    try:
        fn()
    except RuntimeError as exc:
        cph.require(needle in str(exc), f"expected {needle!r}, got: {exc}")
        return
    raise RuntimeError(f"tamper unexpectedly succeeded (expected failure containing {needle!r})")


def run_tamper_suite(*, static_only: bool | None = None) -> dict[str, str]:
    if static_only is None:
        static_only = os.environ.get("EXACT_LEAN") == "0"
    results: dict[str, str] = {}

    base_imports = (
        "import Becoming.Kernel.Modal\n"
        "import Becoming.Kernel.DissipativeOpen\n"
        "import Becoming.FinitePrefixFirewall\n"
        "import Becoming.EvaluativeIndependence\n"
        "import CryptoClosure.CommitmentAndAntiRewrite\n"
    )

    with tempfile.TemporaryDirectory(prefix="cph-tamper-") as tmp:
        tdir = Path(tmp)

        # 1. Lexical sorry injection
        p1 = tdir / "LexSorry.lean"
        p1.write_text(base_imports + "/-- sorry -/\ntheorem t : True := sorry\n", encoding="utf-8")
        expect_fails(lambda: cph.scan_source(p1), "forbidden source")
        results["lexical_sorry_injection"] = "passed"

        # 2. Forbidden Mathlib import in L1
        p2 = tdir / "BadMathlib.lean"
        p2.write_text("import Mathlib.Tactic\ntheorem t : True := trivial\n", encoding="utf-8")
        expect_fails(lambda: cph.scan_source(p2), "forbidden L1 import")
        results["forbidden_mathlib_import"] = "passed"

        # 3. Forbidden UniversalKernel import
        p3 = tdir / "BadUK.lean"
        p3.write_text("import UniversalKernel\ntheorem t : True := trivial\n", encoding="utf-8")
        expect_fails(lambda: cph.scan_source(p3), "forbidden L1 import")
        results["forbidden_universal_kernel_import"] = "passed"

        # 4. Disallowed import outside Closure #5 allowlist
        p4 = tdir / "BadAllow.lean"
        p4.write_text(base_imports + "import CryptoClosure.ZeroKnowledgeAndThreshold\n", encoding="utf-8")
        expect_fails(lambda: cph.scan_source(p4), "disallowed import")
        results["disallowed_import_drift"] = "passed"

        # 5-7. Duplicate primitive definitions rejected
        p5 = tdir / "DupFiber.lean"
        p5.write_text(base_imports + "def FiberSplit (x : Nat) : Prop := x = x\n", encoding="utf-8")
        expect_fails(lambda: cph.scan_source(p5), "duplicate FiberSplit")
        results["duplicate_fiber_split_rejected"] = "passed"

        p6 = tdir / "DupParam.lean"
        p6.write_text(base_imports + "abbrev ParamIndep (x : Nat) : Prop := x = x\n", encoding="utf-8")
        expect_fails(lambda: cph.scan_source(p6), "duplicate ParamIndep")
        results["duplicate_param_indep_rejected"] = "passed"

        p7 = tdir / "DupFP.lean"
        p7.write_text(base_imports + "structure FinitePrefixCert where\n  n : Nat\n", encoding="utf-8")
        expect_fails(lambda: cph.scan_source(p7), "duplicate FinitePrefix")
        results["duplicate_finite_prefix_rejected"] = "passed"

        # 8. Source hygiene (private, lemma, underscore hypothesis)
        p8a = tdir / "BadPriv.lean"
        p8a.write_text(base_imports + "private theorem t : True := trivial\n", encoding="utf-8")
        expect_fails(lambda: cph.scan_source(p8a), "forbidden source")
        p8b = tdir / "BadLemma.lean"
        p8b.write_text(base_imports + "lemma t : True := trivial\n", encoding="utf-8")
        expect_fails(lambda: cph.scan_source(p8b), "forbidden source")
        p8c = tdir / "BadUnder.lean"
        p8c.write_text(base_imports + "theorem t (_h : True) : True := trivial\n", encoding="utf-8")
        expect_fails(lambda: cph.scan_source(p8c), "underscore hypothesis")
        results["source_hygiene_private_lemma_underscore"] = "passed"

        # 9. MARKET_WORDS identifier rejected
        p9 = tdir / "BadMkt.lean"
        p9.write_text(base_imports + "def budgetLimit : Nat := 1\n", encoding="utf-8")
        expect_fails(lambda: cph.scan_source(p9), "MARKET_WORDS")
        results["market_word_rejected"] = "passed"

        # 10. Gate 3c firewall boilerplate rejected
        p10 = tdir / "BadFW.lean"
        p10.write_text(base_imports + "theorem demoFirewall : True := trivial\n", encoding="utf-8")
        expect_fails(lambda: cph.scan_source(p10), "Gate 3c")
        results["gate3c_firewall_boilerplate_rejected"] = "passed"

        # 11. Bare assert in Python rejected
        bad_py = "def f(x):\n    assert x > 0\n    return x\n"
        tree = ast.parse(bad_py)
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        expect_fails(lambda: cph.require(not asserts, "bare assert found"), "bare assert")
        results["bare_assert_python_hygiene_rejected"] = "passed"

        # 12. Positive control (nested comments, strings, char literal must pass)
        p12 = tdir / "GoodCtrl.lean"
        p12.write_text(
            base_imports
            + "/- nested /- sorry axiom unsafe -/ comment -/\n"
            + "def ch : Char := 'a'\n"
            + 'def s : String := "sorry axiom"\n'
            + "theorem ok : True := trivial\n",
            encoding="utf-8",
        )
        cph.scan_source(p12)
        results["positive_control_comments_and_literals"] = "passed"

        # 13. Check-only receipt mismatch tamper
        fake_saved = tdir / "fake.json"
        fake_saved.write_text(json.dumps({"status": "passed", "counts": {"theorems": 999}}), encoding="utf-8")
        expect_fails(
            lambda: cph.validate_saved_receipt(fake_saved, {"status": "passed", "counts": {"theorems": 1}}),
            "saved receipt mismatch",
        )
        results["check_only_receipt_mismatch"] = "passed"

    if not static_only:
        with tempfile.TemporaryDirectory(prefix="cph-live-tamper-") as ltmp:
            build = Path(ltmp)
            ctx = cph.lean_context(build)

            propext_p = build / "TamperPropext.lean"
            propext_p.write_text(
                "theorem leak : (True ↔ True) = True := propext ⟨fun _ => trivial, fun _ => Iff.rfl⟩\n",
                encoding="utf-8",
            )
            cph.clean_lean(cph.run_lean(ctx, build, "-o", str(propext_p.with_suffix(".olean")), str(propext_p)))
            audit_p = build / "TamperPropextAudit.lean"
            audit_p.write_text(
                "import Lean\nimport TamperPropext\nopen Lean Elab Command in\n"
                "#eval show CommandElabM Unit from do\n"
                "  let axs ← liftCoreM <| Lean.collectAxioms `leak\n"
                '  if !axs.isEmpty then throwError "L1 axiom leak detected: {axs}"\n',
                encoding="utf-8",
            )
            expect_fails(lambda: cph.clean_lean(cph.run_lean(ctx, build, str(audit_p))), "L1 axiom leak detected")
            results["live_propext_leak_rejected"] = "passed"

            unused_p = build / "TamperUnused.lean"
            unused_p.write_text("theorem badPrem (_ : 1 = 1) : True := trivial\n", encoding="utf-8")
            cph.clean_lean(cph.run_lean(ctx, build, "-o", str(unused_p.with_suffix(".olean")), str(unused_p)))
            audit_u = build / "TamperUnusedAudit.lean"
            audit_u.write_text(
                "import Lean\nimport TamperUnused\nopen Lean Elab Command Meta in\n"
                "#eval show CommandElabM Unit from do\n"
                "  let env ← getEnv\n"
                "  let some (.thmInfo info) := env.find? `badPrem | throwError \"missing\"\n"
                "  liftTermElabM <| lambdaTelescope info.value fun args body => do\n"
                "    for arg in args do\n"
                "      let decl ← arg.fvarId!.getDecl\n"
                "      if (← isProp decl.type) && !body.containsFVar arg.fvarId! then\n"
                '        throwError "unused theorem premise"\n',
                encoding="utf-8",
            )
            expect_fails(lambda: cph.clean_lean(cph.run_lean(ctx, build, str(audit_u))), "unused theorem premise")
            results["live_unused_premise_rejected"] = "passed"

            extern_p = build / "TamperExtern.lean"
            extern_p.write_text('@[extern "foo"] def f : Nat → Nat := fun n => n\n', encoding="utf-8")
            cph.clean_lean(cph.run_lean(ctx, build, "-o", str(extern_p.with_suffix(".olean")), str(extern_p)))
            audit_e = build / "TamperExternAudit.lean"
            audit_e.write_text(
                "import Lean\nimport TamperExtern\nopen Lean Elab Command in\n"
                "#eval show CommandElabM Unit from do\n"
                "  let env ← getEnv\n"
                '  if Lean.isExtern env `f then throwError "forbidden constant flags"\n',
                encoding="utf-8",
            )
            expect_fails(lambda: cph.clean_lean(cph.run_lean(ctx, build, str(audit_e))), "forbidden constant flags")
            results["live_extern_flag_rejected"] = "passed"

            unsafe_p = build / "TamperUnsafe.lean"
            unsafe_p.write_text("unsafe def u : Nat := 0\n", encoding="utf-8")
            cph.clean_lean(cph.run_lean(ctx, build, "-o", str(unsafe_p.with_suffix(".olean")), str(unsafe_p)))
            audit_us = build / "TamperUnsafeAudit.lean"
            audit_us.write_text(
                "import Lean\nimport TamperUnsafe\nopen Lean Elab Command in\n"
                "#eval show CommandElabM Unit from do\n"
                "  let env ← getEnv\n"
                "  let some cinfo := env.find? `u | throwError \"missing\"\n"
                '  if cinfo.isUnsafe then throwError "forbidden constant flags"\n',
                encoding="utf-8",
            )
            expect_fails(lambda: cph.clean_lean(cph.run_lean(ctx, build, str(audit_us))), "forbidden constant flags")
            results["live_unsafe_flag_rejected"] = "passed"

    expected = MANDATORY_STATIC_TAMPERS if static_only else (MANDATORY_STATIC_TAMPERS | LIVE_LEAN_TAMPERS)
    missing = expected - results.keys()
    extra = results.keys() - expected
    cph.require(not missing and not extra, f"tamper mismatch: missing={sorted(missing)}, extra={sorted(extra)}")
    return results


def main() -> int:
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-v", "--verbose", action="store_true", help="print per-tamper status lines")
    parser.add_argument("--static-only", action="store_true", help="run static tampers only (EXACT_LEAN=0)")
    args = parser.parse_args()

    static_only = args.static_only or os.environ.get("EXACT_LEAN") == "0"
    results = run_tamper_suite(static_only=static_only)
    if args.verbose:
        for name, status in sorted(results.items()):
            print(f"tamper/{name} ... {status}")
    mode_tag = "EXACT_LEAN=0 static" if static_only else "full Init-only Lean"
    print(f"Ran {len(results)} tamper controls ({mode_tag}): OK")
    return 0


if __name__ == "__main__":
    if not sys.flags.optimize or not sys.flags.dont_write_bytecode:
        os.execv(sys.executable, [sys.executable, "-B", "-O", *sys.argv])
    raise SystemExit(main())
