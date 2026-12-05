#!/usr/bin/env python3
"""Run the mandatory controls on fresh CB2 artifacts; reject unrelated Lean failures."""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from contextlib import redirect_stdout
from io import StringIO
from unittest.mock import patch

sys.dont_write_bytecode = True
import check_computational_arrow as check

PRELUDE = '''import ComputationalArrow
open ComputationalArrow
open ComputationalArrow.CausalAsymmetry
open ComputationalArrow.CompositionalScaffolding
open CausalFlowPhysics QuantumOperatorLayer Becoming.FinitePrefixFirewall
'''

WALLS = {
    'wall_erasure_unique_recovery': (
        '∃ inv : List Bool → List Bool, ∀ x, inv (dropHead x) = x',
        'exact erasure_not_uniquely_recoverable.2.2',
        '''refine ⟨fun x => x, fun x => ?_⟩
  cases x <;> rfl''',
        r'not definitionally equal',
    ),
    'wall_local_trap_funnel': (
        '''∃ L : FunnelLandscape (List Bool),
          L.rank = augmentedEnergy trapSystem3.rhs ∧
          ∀ s, L.rank s ≠ 0 → ∃ i : Fin 3, L.step s = flipBit i.val s''',
        'exact local_trap_does_not_imply_global_hardness.1',
        '''have hDesc : augmentedEnergy trapSystem3.rhs (flipBit 0 trapState3) <
            augmentedEnergy trapSystem3.rhs trapState3 := by
    decide
  exact False.elim (Nat.lt_irrefl _ (Nat.lt_trans hDesc
    (whitebox_shortcut_beats_strict_local_trap.2.1 ⟨0, by decide⟩)))''',
        r'proved that the proposition.*is false',
    ),
    'wall_cptp_amplifies_sat': (
        '''∃ Φ : KrausChannel Unit (Fin 2) (Fin 2),
          Φ.applyDensity (flagState 0 le_rfl zero_le_one) = flagState 0 le_rfl zero_le_one ∧
          Φ.applyDensity (flagState (1 / 4 : ℝ) (by norm_num) (by norm_num)) =
            flagState (Nat.iterate nonlinearAmp 3 (1 / 4 : ℝ))
              (nonlinearAmp_iterate_mem_unit 3 (by norm_num) (by norm_num)).1
              (nonlinearAmp_iterate_mem_unit 3 (by norm_num) (by norm_num)).2''',
        '''rintro ⟨Φ, h0, h1⟩
  apply nonlinearAmp_violates_cptp_dpi Φ 2 (by omega)
  refine ⟨h0, ?_⟩
  convert h1 using 2 <;> norm_num''',
        '''have hGap : Nat.iterate nonlinearAmp 3 (1 / 4 : ℝ) ≤ 1 / 4 := by
    norm_num [nonlinearAmp, Function.iterate_succ_apply]
  exact False.elim (by
    linarith [hGap, (nonlinearAmp_amplifies_sat_in_linear_steps 2 (p := 1 / 4)
      (by norm_num) (by norm_num)).2.1])''',
        r'unsolved goals.*False',
    ),
    'wall_finite_prefix_certifies_hardness': (
        '''∃ cert : BenchmarkTrace → Prop,
          Becoming.Kernel.Modal.Closed (fun a b => prefixOf 5 a = prefixOf 5 b) cert ∧
          ((∀ tr, SuperPolyTrace tr → cert tr) ∧ (∀ tr, cert tr → SuperPolyTrace tr))''',
        '''rintro ⟨cert, hClosed, hExact⟩
  exact finite_benchmark_prefix_cannot_certify_superpoly_hardness 5 cert hClosed hExact''',
        '''have hBad : SuperPolyTrace (switchToPoly 5) := by
    simp [switchToPoly_not_superPoly]
  exact absurd hBad (switchToPoly_not_superPoly 5)''',
        r'unsolved goals.*False',
    ),
    'wall_evaluative_independence': (
        '∀ d (sig : Unit → Nat → Unit → Prop), TwoArrowLaw d → Becoming.Unrestricted sig',
        'exact (computational_arrow_firewall_not_entails () ()).1',
        '''intro d sig law
  exact law''',
        r'type mismatch.*Unrestricted',
    ),
}


def rejects(action, fragment: str) -> None:
    try:
        action()
    except RuntimeError as error:
        check.require(fragment in str(error), f'wrong rejection (expected {fragment!r}): {error}')
        return
    check.require(False, f'accepted tamper (expected {fragment!r})')


def lean_rejects(context, build: Path, path: Path, first_line: int, pattern: str) -> None:
    proc = check.lean(context, build, '--json', path)
    check.require(proc.returncode == 1 and not proc.stderr, f'unexpected Lean exit: {proc.returncode}: {proc.stderr}')
    diagnostics = [json.loads(line) for line in proc.stdout.splitlines()]
    errors = [msg for msg in diagnostics if msg['severity'] == 'error']
    check.require(
        errors and all(msg['pos']['line'] >= first_line and Path(msg['fileName']).name == path.name for msg in errors),
        f'unrelated error: {diagnostics}',
    )
    check.require(all(re.search(pattern, msg['data'], re.I | re.S) for msg in errors), f'wrong error: {errors}')


def semantic_wall(context, build: Path, fixture) -> None:
    claim, counterproof, attempt, diagnostic = fixture
    path = build / 'WallTest.lean'
    control = f'{PRELUDE}\ndef BadClaim : Prop := {claim}\nexample : ¬ BadClaim := by\n  {counterproof}\n'
    path.write_text(control, encoding='utf-8')
    check.clean(check.lean(context, build, path))
    path.write_text(control + f'example : BadClaim := by\n  {attempt}\n', encoding='utf-8')
    lean_rejects(context, build, path, control.count('\n') + 1, diagnostic)


def run_tests(build: Path, context, modules: dict, l1_closure: list[str]) -> dict[str, str]:
    base = (build / 'ComputationalArrow.lean').read_text(encoding='utf-8')
    mutation = build / 'Mutation.lean'

    def scan(prefix='', suffix='', is_l1=False):
        mutation.write_text(prefix + base + suffix, encoding='utf-8')
        return check.scan_source(mutation, is_l1=is_l1)

    def lexical():
        scan(suffix='\n/- outer /- nested -/ axiom -/\ndef quiet := "sorry -- /- \\""\n')
        for token in ('sorry', 'axiom'):
            rejects(lambda: scan(suffix=f'\n-- /-\n{token} /- -/\n-- -/\n'), f'forbidden source: {token}')

    def imports():
        for injected in ('import UniversalKernel', 'public\nimport /- x -/ all\nUniversalKernel.X',
                         'meta import «UniversalKernel»'):
            rejects(lambda: scan(prefix=injected + '\n'), 'forbidden import: UniversalKernel')

    def l1_mathlib_leak():
        l1_src = (build / check.relative('ComputationalArrow.CausalAsymmetry')).read_text(encoding='utf-8')
        l1_mut = build / 'L1Mutation.lean'
        l1_mut.write_text('import Mathlib.Data.Nat.Basic\n' + l1_src, encoding='utf-8')
        rejects(lambda: check.scan_source(l1_mut, is_l1=True), 'forbidden L1 Mathlib import: Mathlib.Data.Nat.Basic')

        probe = build / 'L1MathlibProbe.lean'
        probe.write_text('import Mathlib.Data.Nat.Basic\ntheorem mathlibProbe : True := trivial\n', encoding='utf-8')
        check.clean(check.lean(context, build, '-o', probe.with_suffix('.olean'), probe))
        rejects(
            lambda: check.audit_l1_import_closure(build, context, ['L1MathlibProbe']),
            'forbidden import in L1 closure: Mathlib',
        )

    def hygiene():
        for term in ('admit', 'unsafe', '@[inline, implemented_by bad]', '@[ extern "f" ]', 'native_decide',
                     'skipKernelTC', 'opaque', 'partial', 'lemma', 'private', 'class', 'instance',
                     'noncomputable instance', '@[simp] private', 'set_option warningAsError false',
                     'set_option linter.unusedVariables false'):
            rejects(lambda: scan(suffix='\n' + term + '\n'), 'forbidden source')
        rejects(lambda: scan(suffix='\ntheorem surplus (n : Nat) (_h : n = n) : True := trivial\n'),
                'underscore hypothesis')
        rejects(lambda: scan(suffix='\ndef profitLeak : Nat := 0\n'), 'MARKET_WORDS')

    def warning():
        mutation.write_text(base + '\ndef warnProbe (unusedArgument : Nat) : Nat := 0\n', encoding='utf-8')
        lean_rejects(context, build, mutation, base.count('\n') + 1, r'unused variable.*unusedArgument')

    def audit_probe(source: str, expected: str, l1_modules=frozenset()):
        module = 'AuditProbe'
        path = build / (module + '.lean')
        path.write_text(source, encoding='utf-8')
        check.clean(check.lean(context, build, '-o', path.with_suffix('.olean'), path))
        entry = {'header_imports': [], 'authored': {}, 'other_constants': {}, 'expected_theorems': []}
        rejects(
            lambda: check.audit_environment(build, context, {module: entry}, {module: {}}, l1_modules=l1_modules),
            expected,
        )

    def axiom_leak():
        path = build / 'Foreign.lean'
        path.write_text('axiom foreignFact : False\n', encoding='utf-8')
        check.clean(check.lean(context, build, '-o', path.with_suffix('.olean'), path))
        audit_probe('import Foreign\ntheorem fake.proof_1 : False := foreignFact\n', 'disallowed axioms: fake.proof_1')

    def l1_zero_axiom_leak():
        audit_probe(
            'theorem propextLeak (p q : Prop) (h : p ↔ q) : p = q := propext h\n',
            'L1 non-zero axioms: propextLeak',
            l1_modules={'AuditProbe'},
        )

    def char_literals():
        source = r'''def quoteChar : Char := '"'
def escapedChar : Char := '\''
def slashChar : Char := '\\'
def letter' : Char := 'a'
'''
        mutation.write_text(source, encoding='utf-8')
        check.scan_source(mutation)
        check.clean(check.lean(context, build, mutation))
        rejects(lambda: scan(suffix=source + 'axiom concealed : False\n'), 'forbidden source: axiom')

    def headline_drift():
        subject = build / 'ContractFixture.lean'
        contract = build / 'ContractTest.lean'
        name = 'ContractFixture.headline'
        contract.write_text(f'import ContractFixture\nexample : False → False := @{name}\n', encoding='utf-8')

        def compile_subject(statement: str) -> None:
            subject.write_text(f'theorem {name} : {statement}\n', encoding='utf-8')
            check.clean(check.lean(context, build, '-o', subject.with_suffix('.olean'), subject))

        compile_subject('False → False := id')
        check.verify_contracts(build, context, contract, [name])
        compile_subject('True := trivial')
        rejects(lambda: check.verify_contracts(build, context, contract, [name]), 'Type mismatch')

    def receipt_names():
        passed = dict.fromkeys(check.MANDATORY_TAMPERS, 'passed')
        check.validate_tamper_results(passed)
        passed.pop('wall_erasure_unique_recovery')
        rejects(lambda: check.validate_tamper_results(passed), 'tamper name mismatch')
        rejects(lambda: check.validate_tamper_results({**passed, 'renamed': 'passed'}), 'tamper name mismatch')
        rejects(lambda: check.validate_tamper_results({**passed, 'wall_erasure_unique_recovery': 'skipped'}),
                'failed tamper controls')

    def skip_tampers_status():
        dest = build / 'partial-receipt.json'
        with patch.object(check, 'RECEIPT_NAME', str(dest)), patch.object(sys, 'argv', ['check', '--skip-tampers']), \
                patch.object(check, 'compile_and_audit', return_value=(modules, l1_closure)), \
                patch.object(check, 'lean_context'), patch.object(check, 'verify_contracts'), redirect_stdout(StringIO()):
            check.require(check.main() != 0, 'skip-tampers returned success')
        receipt = json.loads(dest.read_text())
        check.require(receipt['status'] == 'partial_unverified_tampers' and receipt['tampers_checked'] is False,
                      'partial receipt not distinguished')
        return receipt

    def control_receipt():
        receipt = skip_tampers_status()
        receipt.update(status='passed', tampers_checked=True, tests=dict.fromkeys(check.MANDATORY_TAMPERS, 'passed'))
        return receipt

    def check_only_rejects_skip_tampers_combo():
        result = subprocess.run([sys.executable, '-B', '-O', str(check.HERE / 'check_computational_arrow.py'),
                                 '--check-only', '--skip-tampers'], capture_output=True, text=True)
        check.require(result.returncode != 0 and '--check-only cannot be combined with --skip-tampers' in result.stdout,
                      'incompatible flags did not produce the expected rejection')

    def check_only_rejects_l1_header_mathlib():
        receipt = control_receipt()
        receipt['modules'][sorted(check.L1_MODULES)[0]]['header_imports'].append('Mathlib.Data.Nat.Basic')
        rejects(lambda: check.verify_receipt_only(receipt), 'forbidden L1 Mathlib import')

    def check_only_rejects_zero_l1_closure():
        receipt = control_receipt()
        receipt['l1_import_closure_count'] = 0
        rejects(lambda: check.verify_receipt_only(receipt), 'L1 closure count mismatch')

    def check_only_rejects_bad_allowed_axioms():
        receipt = control_receipt()
        receipt['allowed_axioms'] = ['sorryAx']
        rejects(lambda: check.verify_receipt_only(receipt), 'allowed_axioms mismatch')

    def check_only_rejects_deleted_generated_constant():
        receipt = control_receipt()
        mod = sorted(check.L1_MODULES)[0]
        entry = receipt['modules'][mod]
        entry['other_constants'].popitem()
        entry['total_constant_count'] -= 1
        receipt['counts']['kernel_constants'] -= 1
        rejects(lambda: check.verify_receipt_only(receipt), f'kernel inventory drift: {mod}')

    def receipt_counts_status():
        receipt = control_receipt()
        dest = build / 'counts-control.json'

        def check_cli(expected, fragment):
            dest.write_text(json.dumps(receipt))
            output = StringIO()
            with patch.object(check, 'RECEIPT_NAME', str(dest)), patch.object(sys, 'argv', ['check', '--check-only']), \
                    redirect_stdout(output):
                check.require(check.main() == expected, 'unexpected receipt validation result')
            check.require(fragment in output.getvalue(), 'unexpected receipt diagnostic: ' + output.getvalue())

        check_cli(0, '"passed"')
        receipt['counts']['kernel_constants'] += 1
        check_cli(1, 'aggregate count mismatch')
        receipt['counts']['kernel_constants'] -= 1
        receipt['status'] = 'partial_unverified_tampers'
        check_cli(1, 'receipt status not passed')

    def repo_root_gate():
        for source in ('diff_merge_base', 'status'):
            evidence = {'diff_merge_base': [], 'status': []}
            evidence[source] = ['papers/CATALOG.json', '_process/board/rows/CB2.md.bak']
            rejects(lambda: check.check_frozen(evidence), 'unauthorized path')
        rejects(lambda: check.check_import('Lean.Meta', True), 'forbidden L1')
        rejects(lambda: check.check_import('Unknown.Dependency', True), 'forbidden L1')

    def positive():
        check.require(set(modules) == set(check.EXPECTED), 'missing audited module')
        for mod, entry in modules.items():
            check.require(entry['sha256'] == check.digest(check.HERE / check.relative(mod)), f'stale snapshot: {mod}')
            if mod in check.L1_MODULES:
                check.require(entry['union_axioms'] == [], f'L1 axioms non-empty: {mod}')
        check.check_frozen(check.frozen_evidence())

    cases = {
        'check_only_rejects_skip_tampers_combo': check_only_rejects_skip_tampers_combo,
        'check_only_rejects_l1_header_mathlib': check_only_rejects_l1_header_mathlib,
        'check_only_rejects_zero_l1_closure': check_only_rejects_zero_l1_closure,
        'check_only_rejects_bad_allowed_axioms': check_only_rejects_bad_allowed_axioms,
        'check_only_rejects_deleted_generated_constant': check_only_rejects_deleted_generated_constant,
        'skip_tampers_status': skip_tampers_status,
        'receipt_counts_status': receipt_counts_status,
        'repo_root_gate': repo_root_gate,
        'lexical_injection': lexical,
        'forbidden_imports': imports,
        'l1_mathlib_import_leak': l1_mathlib_leak,
        'source_hygiene': hygiene,
        'unused_variable_warning': warning,
        'unreferenced_axiom_leak': axiom_leak,
        'l1_zero_axiom_leak': l1_zero_axiom_leak,
        'unused_kernel_premise': lambda: audit_probe(
            'theorem ignored (_h : False) : True := trivial\n',
            'unused theorem premise: ignored',
        ),
        'environment_extern': lambda: audit_probe(
            'def lateFlag : Nat := 0\nattribute [extern "f"] lateFlag\n',
            'forbidden constant flags: lateFlag',
        ),
        'environment_implemented_by': lambda: audit_probe(
            'def fast : Nat := 1\n@[implemented_by fast] def slow : Nat := 0\n',
            'forbidden constant flags: slow',
        ),
        'environment_unsafe': lambda: audit_probe(
            'unsafe def risky : Nat := 0\n',
            'forbidden constant flags: risky',
        ),
        'char_literal_positive_control': char_literals,
        'headline_type_drift': headline_drift,
        'missing_or_renamed_tamper_receipt': receipt_names,
        'positive_control': positive,
        **{name: lambda fixture=fixture: semantic_wall(context, build, fixture) for name, fixture in WALLS.items()},
    }
    results = {}
    for name, case in cases.items():
        try:
            case()
            results[name] = 'passed'
        except (RuntimeError, ValueError, OSError) as error:
            results[name] = str(error)
        print(f'{name}: {results[name]}', file=sys.stderr, flush=True)
    return results


if __name__ == '__main__':
    if not sys.flags.optimize:
        os.execv(sys.executable, [sys.executable, '-B', '-O', *sys.argv])
    with tempfile.TemporaryDirectory(prefix='cb2-controls-') as directory:
        build = Path(directory)
        context = check.lean_context(build)
        modules, l1_closure = check.compile_and_audit(build, context)
        results = run_tests(build, context, modules, l1_closure)
    check.validate_tamper_results(results)
    print(json.dumps({'status': 'passed', 'tests': results}, indent=2, sort_keys=True))
