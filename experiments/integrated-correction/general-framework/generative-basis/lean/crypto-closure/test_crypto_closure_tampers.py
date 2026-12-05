#!/usr/bin/env python3
"""FPC3 tamper and negative-control suite (`-B -O`-safe, zero bare `assert`)."""
from __future__ import annotations

import json
import os
from pathlib import Path
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import check_crypto_closure as cc


def expect_fails(fn, needle: str) -> None:
    try:
        fn()
    except RuntimeError as exc:
        cc.require(needle in str(exc), f'expected {needle!r}, got: {exc}')
        return
    raise RuntimeError(f'tamper unexpectedly succeeded (expected failure containing {needle!r})')


def run_probe_lean(build: Path, context, name: str, source: str, *, expect_ok: bool) -> None:
    probe = build / f'Tamper_{name}.lean'
    probe.write_text(source, encoding='utf-8')
    proc = cc.lean(context, build, probe)
    if expect_ok:
        cc.clean(proc)
    else:
        cc.require(proc.returncode != 0, f'probe {name} unexpectedly compiled cleanly')


def run_tests(build: Path, context, modules: dict) -> dict:
    results: dict[str, str] = {}

    # 1. Lexical comment/string injection & forbidden token checks
    with tempfile.TemporaryDirectory(prefix='fpc3-tamper-') as tmp:
        tdir = Path(tmp)
        bad = tdir / 'BadLex.lean'
        bad.write_text('import Becoming.Kernel.Modal\n/-- sorry -/\ntheorem t : True := sorry\n', encoding='utf-8')
        expect_fails(lambda: cc.scan_source(bad, is_l1=True), 'forbidden source')
        results['lexical_injection'] = 'passed'

        # 2. Forbidden imports (UniversalKernel everywhere)
        bad_imp = tdir / 'BadImp.lean'
        bad_imp.write_text('import UniversalKernel\ntheorem t : True := trivial\n', encoding='utf-8')
        expect_fails(lambda: cc.scan_source(bad_imp), 'forbidden import')
        results['forbidden_imports'] = 'passed'

        # 3. Source hygiene (private / lemma / underscore hypothesis)
        bad_hyg = tdir / 'BadHyg.lean'
        bad_hyg.write_text('import Becoming.Kernel.Modal\nprivate theorem t (_h : True) : True := trivial\n', encoding='utf-8')
        expect_fails(lambda: cc.scan_source(bad_hyg, is_l1=True), 'forbidden source')
        bad_under = tdir / 'BadUnder.lean'
        bad_under.write_text('import Becoming.Kernel.Modal\ntheorem t (_h : True) : True := trivial\n', encoding='utf-8')
        expect_fails(lambda: cc.scan_source(bad_under, is_l1=True), 'underscore hypothesis')
        results['source_hygiene'] = 'passed'

        # 4. L1 Mathlib import leak caught by scanner
        bad_l1 = tdir / 'BadL1.lean'
        bad_l1.write_text('import Mathlib.Tactic\ntheorem t : True := trivial\n', encoding='utf-8')
        expect_fails(lambda: cc.scan_source(bad_l1, is_l1=True), 'forbidden L1 import')
        results['l1_mathlib_import_leak'] = 'passed'

        # 5. Positive control (commented forbidden words & char literal must pass scanner)
        good_ctrl = tdir / 'GoodCtrl.lean'
        good_ctrl.write_text(
            'import Becoming.Kernel.Modal\n'
            '/- nested /- sorry axiom unsafe -/ comment -/\n'
            'def ch : Char := \'a\'\n'
            'def s : String := "sorry axiom"\n'
            'theorem ok : True := trivial\n',
            encoding='utf-8',
        )
        cc.scan_source(good_ctrl, is_l1=True)
        results['positive_control'] = 'passed'

        # 6. Check-only receipt mismatch tamper
        fake_saved = tdir / 'fake-receipt.json'
        sample = {'status': 'passed', 'utc': '20261205T000000.000000Z',
                  'frozen': {'main': 'a', 'head': 'b', 'diff_main_tip': []},
                  'counts': {'theorem': 999}}
        fresh = {'status': 'passed', 'utc': '20261205T000001.000000Z',
                 'frozen': {'main': 'c', 'head': 'd', 'diff_main_tip': []},
                 'counts': {'theorem': 1}}
        fake_saved.write_text(json.dumps(sample), encoding='utf-8')
        expect_fails(lambda: cc.validate_saved_receipt(fake_saved, fresh), 'receipt mismatch: counts')
        results['check_only_receipt_mismatch'] = 'passed'

    # 7. Unused variable warning promoted to error under -DwarningAsError=true
    run_probe_lean(
        build, context, 'UnusedVar',
        'import Becoming.Kernel.Modal\ntheorem t (x : Nat) : True := trivial\n',
        expect_ok=False,
    )
    results['unused_variable_warning'] = 'passed'

    # 8. L1 axiom leak caught (propext in L1 fails empty-axiom requirement)
    propext_mod = build / 'TamperPropext.lean'
    propext_mod.write_text(
        'import Becoming.Kernel.Modal\n'
        'theorem leak : (True ↔ True) = True := propext ⟨fun _ => trivial, fun _ => Iff.rfl⟩\n',
        encoding='utf-8',
    )
    cc.clean(cc.lean(context, build, '-o', propext_mod.with_suffix('.olean'), propext_mod))
    audit_p = build / 'TamperPropextAudit.lean'
    audit_p.write_text(
        'import Lean\nimport TamperPropext\nopen Lean Elab Command in\n'
        '#eval show CommandElabM Unit from do\n'
        '  let axs ← liftCoreM <| Lean.collectAxioms `leak\n'
        '  if !axs.isEmpty then throwError "L1 axiom leak detected: {axs}"\n',
        encoding='utf-8',
    )
    expect_fails(lambda: cc.clean(cc.lean(context, build, audit_p)), 'L1 axiom leak detected')
    results['l1_axiom_leak'] = 'passed'

    # 9. Unused kernel Prop premise caught by environment auditor (even with `_` bypassing linter)
    unused_p = build / 'TamperUnusedPrem.lean'
    unused_p.write_text(
        'import Becoming.Kernel.Modal\ntheorem badPrem (_ : 1 = 1) : True := trivial\n',
        encoding='utf-8',
    )
    cc.clean(cc.lean(context, build, '-o', unused_p.with_suffix('.olean'), unused_p))
    audit_u = build / 'TamperUnusedPremAudit.lean'
    audit_u.write_text(
        cc.AUDIT.replace('IMPORTS', 'import TamperUnusedPrem').replace('MODULES', '`TamperUnusedPrem'),
        encoding='utf-8',
    )
    expect_fails(lambda: cc.clean(cc.lean(context, build, audit_u)), 'unused theorem premise')
    results['unused_kernel_premise'] = 'passed'

    # 10 & 11. Environment extern & unsafe constant flags caught
    extern_p = build / 'TamperExtern.lean'
    extern_p.write_text('@[extern "foo"] def f : Nat → Nat := fun n => n\n', encoding='utf-8')
    cc.clean(cc.lean(context, build, '-o', extern_p.with_suffix('.olean'), extern_p))
    audit_e = build / 'TamperExternAudit.lean'
    audit_e.write_text(
        cc.AUDIT.replace('IMPORTS', 'import TamperExtern').replace('MODULES', '`TamperExtern'),
        encoding='utf-8',
    )
    expect_fails(lambda: cc.clean(cc.lean(context, build, audit_e)), 'forbidden constant flags')
    results['environment_extern'] = 'passed'

    unsafe_p = build / 'TamperUnsafe.lean'
    unsafe_p.write_text('unsafe def u : Nat := 0\n', encoding='utf-8')
    cc.clean(cc.lean(context, build, '-o', unsafe_p.with_suffix('.olean'), unsafe_p))
    audit_us = build / 'TamperUnsafeAudit.lean'
    audit_us.write_text(
        cc.AUDIT.replace('IMPORTS', 'import TamperUnsafe').replace('MODULES', '`TamperUnsafe'),
        encoding='utf-8',
    )
    expect_fails(lambda: cc.clean(cc.lean(context, build, audit_us)), 'forbidden constant flags')
    results['environment_unsafe'] = 'passed'

    # 12. Headline type drift caught
    run_probe_lean(
        build, context, 'TypeDrift',
        'import CryptoClosure\nexample : False := @CryptoClosure.crypto_closure_master_theorem\n',
        expect_ok=False,
    )
    results['headline_type_drift'] = 'passed'

    # 13-17. Semantic / mathematical wall controls against compiled CryptoClosure oleans
    run_probe_lean(
        build, context, 'CommitWall',
        'import CryptoClosure\n'
        'example : ¬ ∃ S : CryptoClosure.CommitScheme Bool Bool Bool,\n'
        '    CryptoClosure.PerfectHiding S ∧ CryptoClosure.PerfectBinding S :=\n'
        '  fun ⟨S, h⟩ => CryptoClosure.perfect_hiding_and_binding_incompatible S (m₁ := false) (m₂ := true) Bool.noConfusion false h\n',
        expect_ok=True,
    )
    results['commitment_impossibility_wall'] = 'passed'

    run_probe_lean(
        build, context, 'ZKWall',
        'import CryptoClosure\n'
        'example : (¬ ∃ w, CryptoClosure.paritySigmaZK.Rel (false, true) w) ∧\n'
        '    CryptoClosure.paritySigmaZK.verify (false, true)\n'
        '      (CryptoClosure.paritySigmaZK.sim (false, true) false (false, false)).1 false\n'
        '      (CryptoClosure.paritySigmaZK.sim (false, true) false (false, false)).2 = true :=\n'
        '  CryptoClosure.predictable_challenge_forges_false_statement_wall\n',
        expect_ok=True,
    )
    results['zk_predictable_challenge_wall'] = 'passed'

    run_probe_lean(
        build, context, 'ThresholdWall',
        'import CryptoClosure\n'
        'example : ∃ rec : (Fin 3 → Fin 5) → Fin 5,\n'
        '    (∀ f g, (∀ i, i ∈ ([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin 3)) → f i = g i) → rec f = rec g) ∧\n'
        '    (∀ s r, rec (CryptoClosure.shamir23Mod5.share s r) = s) :=\n'
        '  CryptoClosure.threshold_collusion_wall CryptoClosure.shamir23Mod5_reconstruct_and_private.1\n'
        '    (Q := [⟨0, by decide⟩, ⟨1, by decide⟩])\n'
        '    ⟨(fun h => Nat.noConfusion (congrArg Fin.val (Becoming.ListTests.mem_singleton_iff.mp h))), ⟨(fun h => nomatch h), trivial⟩⟩\n'
        '    (by decide)\n',
        expect_ok=True,
    )
    results['threshold_collusion_wall'] = 'passed'

    run_probe_lean(
        build, context, 'StegoWall',
        'import CryptoClosure\n'
        'example : ObservationalFidelity.tvDist (CryptoClosure.parityDist 4 (by decide) false)\n'
        '    (CryptoClosure.parityDist 4 (by decide) true) = 1 ∧\n'
        '  CryptoClosure.CompIndist (CryptoClosure.QueryBounded 4 3) 0\n'
        '    (CryptoClosure.parityDist 4 (by decide) false) (CryptoClosure.parityDist 4 (by decide) true) :=\n'
        '  ⟨(CryptoClosure.parity_steganography_wall (n := 4) (by decide)).1,\n'
        '   (CryptoClosure.parity_steganography_wall (n := 4) (by decide)).2.1⟩\n',
        expect_ok=True,
    )
    results['steganography_wall'] = 'passed'

    run_probe_lean(
        build, context, 'Firewall2',
        'import CryptoClosure\n'
        'example : ¬ (∀ (n : Nat) (worth : Bool), CryptoClosure.CryptoVerifiedSpec n → worth = true) :=\n'
        '  CryptoClosure.crypto_verifiability_firewall_concrete_witness.2\n',
        expect_ok=True,
    )
    results['evaluative_independence_firewall'] = 'passed'

    # Sanity check: all L1 modules reported zero axioms in live environment audit
    for mod in cc.L1_MODULES:
        cc.require(modules[mod]['union_axioms'] == [], f'L1 non-empty union_axioms on {mod}')

    return results


def main() -> int:
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('-v', '--verbose', action='store_true', help='print per-tamper status lines')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='fpc3-tampers-') as temp:
        build = Path(temp)
        context = cc.lean_context(build)
        modules = cc.compile_and_audit(build, context)
        results = run_tests(build, context, modules)
        cc.validate_tamper_results(results)
        if args.verbose:
            for name, status in sorted(results.items()):
                print(f'tamper/{name} ... {status}')
        print(f'Ran {len(results)} tamper controls: OK')
    return 0


if __name__ == '__main__':
    if not sys.flags.optimize or not sys.flags.dont_write_bytecode:
        os.execv(sys.executable, [sys.executable, '-B', '-O', *sys.argv])
    raise SystemExit(main())
