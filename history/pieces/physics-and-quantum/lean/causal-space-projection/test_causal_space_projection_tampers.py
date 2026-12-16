#!/usr/bin/env python3
"""Run controls on fresh CFP2 artifacts. An unrelated Lean failure is not a passing control."""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import sys
import tempfile

sys.dont_write_bytecode = True
import check_causal_space_projection as check

PRELUDE = '''import CausalSpaceProjection
open CausalSpaceProjection OperationalSpace OperationalSpace.Models.ClassicalL2
open OperationalSpace.Models.QuantumL3 QuantumOperatorLayer QuantumMultiBody CausalFlowPhysics UmegakiDPI LayerJoins
open scoped Matrix Kronecker BigOperators
'''
WALLS = {
    'real_local_tomography_wall': (
        '''∀ X Y : State (realQuantumBaseNormSpace (Fin 2 × Fin 2)),
          (∀ A B : RealSymMat (Fin 2), ((A.val ⊗ₖ B.val) * X.val.val).trace =
            ((A.val ⊗ₖ B.val) * Y.val.val).trace) → X = Y''',
        '''intro tomography
  have eq := tomography realBlindStatePlusState realBlindStateMinusState
    (fun A B => realBlindStates_product_blind A.val B.val A.property B.property)
  exact realBlindStates_ne (congrArg (fun s => s.val.val) eq)''',
        '''intro X Y localTests
  exact complex_local_tomography_holds X Y localTests''',
        r'type mismatch.*(?:HermMat|ℂ|State)'),
    'renou_real_ceiling_wall': (
        '''∃ m : RealNetworkModel (Fin 2) (Fin 2) (Fin 2) (Fin 2),
          renouRealScore m = 6 * Real.sqrt 2''',
        '''have hInhab : ∃ m : RealNetworkModel (Fin 1) (Fin 1) (Fin 1) (Fin 1),
      renouRealScore m < 6 * Real.sqrt 2 := by
    let m0 : RealNetworkModel (Fin 1) (Fin 1) (Fin 1) (Fin 1) := {
      ρAB₁ := 1, ρB₂C := 1,
      leftPSD := Matrix.PosSemidef.one, rightPSD := Matrix.PosSemidef.one,
      leftTrace := by simp [Matrix.trace], rightTrace := by simp [Matrix.trace],
      N := fun b => if b = 0 then 1 else 0,
      effectPSD := fun b => by split_ifs; exact Matrix.PosSemidef.one; exact Matrix.PosSemidef.zero,
      complete := by simp,
      A := fun _ => 0, C := fun _ => 0,
      hermA := fun _ => Matrix.isHermitian_zero, hermC := fun _ => Matrix.isHermitian_zero,
      boundA := fun _ => by simp [Matrix.PosSemidef.one],
      boundC := fun _ => by simp [Matrix.PosSemidef.one] }
    exact ⟨m0, renou_real_network_lt_six_sqrt_two m0⟩
  have _ := hInhab
  rintro ⟨m, reaches⟩
  exact renou_real_network_strictly_below_six_sqrt_two m reaches''',
        'exact ⟨renouComplexWitness, renou_complex_network_attains_six_sqrt_two⟩',
        r'type mismatch.*(?:renouComplexWitness|ComplexNetworkModel|RealNetworkModel|NetworkModel)'),
    'classical_purification_wall': (
        '''∃ joint : State (classicalBaseNormSpace (Fin 2 × Fin 2)), IsExtremeOpState _ joint ∧
          (classicalBipartiteComposite (Fin 2) (Fin 2)).margLeft.applyState joint = classicalFairCoin''',
        'exact classical_fair_coin_no_purification (Fin 2)',
        'exact quantum_purification_exists (DensityState.maxMixed (Fin 2))',
        r'type mismatch.*(?:BadClaim|pureKetDensity|classicalBaseNormSpace)'),
    'partial_decoherence_idempotence_wall': (
        '''let ω := biasedQubitDiag (3 / 4) (by norm_num) (by norm_num)
          let Φ := (stinespringLocalChannel czUnitary czUnitary_isUnitary.1 ω).applyDensity
          Φ (Φ ketPlusState) = Φ ketPlusState''',
        'exact stage3_biased_records_not_idempotent.2.2',
        'exact stage3_pinching_idempotent_and_classical.1 ketPlusState',
        r'type mismatch.*(?:BadClaim|pinch|stinespringLocalChannel)'),
    'measurement_interpretation_firewall_wall': (
        '''∀ d interp, OperationalMeasurementLaw d interp → interp = MeasurementInterpretation.collapse''',
        'exact stage4_measurement_interpretation_firewall.2 MeasurementInterpretation.collapse',
        '''intro d interp law
  exact law''', r'type mismatch.*(?:OperationalMeasurementLaw|interp)'),
    'evaluative_independence_wall': (
        '''∀ d (sig : Unit → Nat → Unit → Prop), CausalSpaceProjectionLaw d → Becoming.Unrestricted sig''',
        'exact (causal_space_projection_firewall2_not_entails () ()).1',
        '''intro d sig law
  exact law''', r'type mismatch.*Unrestricted'),
}


def rejects(action, fragment):
    try:
        action()
    except RuntimeError as error:
        check.require(fragment in str(error), f'wrong rejection (expected {fragment!r}): {error}')
        return
    check.require(False, f'accepted tamper (expected {fragment!r})')


def lean_rejects(context, build, path, first_line, pattern):
    proc = check.lean(context, build, '--json', path)
    check.require(proc.returncode == 1 and not proc.stderr, f'unexpected Lean exit: {proc.returncode}: {proc.stderr}')
    diagnostics = [json.loads(line) for line in proc.stdout.splitlines()]
    errors = [msg for msg in diagnostics if msg['severity'] == 'error']
    check.require(errors and all(msg['pos']['line'] >= first_line and
                  Path(msg['fileName']).name == path.name for msg in errors), f'unrelated error: {diagnostics}')
    check.require(all(re.search(pattern, msg['data'], re.I | re.S) for msg in errors), f'wrong error: {errors}')


def semantic_wall(context, build, fixture):
    claim, counterproof, attempt, diagnostic = fixture
    path = build / 'WallTest.lean'
    control = f'{PRELUDE}\ndef BadClaim : Prop := {claim}\nexample : ¬ BadClaim := by\n  {counterproof}\n'
    path.write_text(control, encoding='utf-8')
    check.clean(check.lean(context, build, path))
    path.write_text(control + f'example : BadClaim := by\n  {attempt}\n', encoding='utf-8')
    lean_rejects(context, build, path, control.count('\n') + 1, diagnostic)


def run_tests(build, context, modules):
    base = (build / 'CausalSpaceProjection.lean').read_text(encoding='utf-8')
    mutation = build / 'Mutation.lean'

    def scan(prefix='', suffix=''):
        mutation.write_text(prefix + base + suffix, encoding='utf-8')
        return check.scan_source(mutation)

    def lexical():
        scan(suffix='\n/- outer /- nested -/ axiom -/\ndef quiet := "sorry -- /- \\""\n')
        for token in ('sorry', 'axiom'):
            rejects(lambda: scan(suffix=f'\n-- /-\n{token} /- -/\n-- -/\n'), f'forbidden source: {token}')

    def imports():
        for injected in ('import UniversalKernel', 'public\nimport /- x -/ all\nUniversalKernel.X',
                         'meta import «UniversalKernel»'):
            rejects(lambda: scan(prefix=injected + '\n'), 'forbidden import: UniversalKernel')

    def hygiene():
        for term in ('admit', 'unsafe', '@[inline, implemented_by bad]', '@[ extern "f" ]', 'native_decide',
                     'skipKernelTC', 'opaque', 'partial', 'lemma', 'private', 'class', 'instance',
                     'noncomputable instance', '@[simp] private'):
            rejects(lambda: scan(suffix='\n' + term + '\n'), 'forbidden source')
        rejects(lambda: scan(suffix='\ntheorem surplus (n : Nat) (_h : n = n) : True := trivial\n'),
                'underscore hypothesis')

    def warning():
        mutation.write_text(base + '\ndef warnProbe (unusedArgument : Nat) : Nat := 0\n', encoding='utf-8')
        lean_rejects(context, build, mutation, base.count('\n') + 1, r'unused variable.*unusedArgument')

    def audit_probe(source, expected):
        module = 'AuditProbe'
        path = build / (module + '.lean')
        path.write_text(source, encoding='utf-8')
        check.clean(check.lean(context, build, '-o', path.with_suffix('.olean'), path))
        entry = {'header_imports': [], 'authored': {}, 'other_constants': {}, 'expected_theorems': []}
        rejects(lambda: check.audit_environment(build, context, {module: entry}, {module: {}}), expected)

    def axiom_leak():
        path = build / 'Foreign.lean'
        path.write_text('axiom foreignFact : False\n', encoding='utf-8')
        check.clean(check.lean(context, build, '-o', path.with_suffix('.olean'), path))
        audit_probe('import Foreign\ntheorem fake.proof_1 : False := foreignFact\n', 'disallowed axioms: fake.proof_1')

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
        def compile_subject(statement):
            subject.write_text(f'theorem {name} : {statement}\n', encoding='utf-8')
            check.clean(check.lean(context, build, '-o', subject.with_suffix('.olean'), subject))
        compile_subject('False → False := id')
        check.verify_contracts(build, context, contract, [name])
        compile_subject('True := trivial')
        rejects(lambda: check.verify_contracts(build, context, contract, [name]), 'Type mismatch')

    def receipt_names():
        passed = dict.fromkeys(check.MANDATORY_TAMPERS, 'passed')
        check.validate_tamper_results(passed)
        passed.pop('real_local_tomography_wall')
        rejects(lambda: check.validate_tamper_results(passed), 'tamper name mismatch')
        rejects(lambda: check.validate_tamper_results({**passed, 'renamed': 'passed'}), 'tamper name mismatch')
        rejects(lambda: check.validate_tamper_results({**passed, 'real_local_tomography_wall': 'skipped'}),
                'failed tamper controls')

    def check_only_mismatch():
        sample = {
            'row': 'CFP2', 'package': check.PACKAGE, 'bridge_module': check.PACKAGE,
            'status': 'passed', 'toolchain': 'leanprover/lean4:v4.30.0-rc2',
            'allowed_axioms': sorted(check.STANDARD), 'headline_contracts_verified': True,
            'frozen_paths_checked_untouched': True, 'tampers_checked': True,
            'checker_files': {name: check.digest(check.HERE / name) for name in check.CHECKER_FILES},
            'source_paths': {mod: (check.HERE / check.relative(mod)).relative_to(check.LEAN_ROOT).as_posix()
                             for mod in modules},
            'source_sha256': {mod: entry['sha256'] for mod, entry in modules.items()},
            'counts': {'theorem': 151, 'def': 92, 'type': 7},
            'modules': modules,
            'tests': dict.fromkeys(check.MANDATORY_TAMPERS, 'passed'),
        }
        probe = build / 'check-only-receipt.json'
        probe.write_text(json.dumps(sample), encoding='utf-8')
        check.verify_existing_receipt(probe, sample, skip_tampers=False)
        drifted = {**sample, 'counts': {**sample['counts'], 'theorem': 0}}
        probe.write_text(json.dumps(drifted), encoding='utf-8')
        rejects(lambda: check.verify_existing_receipt(probe, sample, skip_tampers=False),
                '--check-only receipt drift on counts')
        probe.write_text('{not-json', encoding='utf-8')
        bad_json = False
        try:
            check.verify_existing_receipt(probe, sample, skip_tampers=False)
        except ValueError:
            bad_json = True
        check.require(bad_json, 'accepted malformed receipt JSON in --check-only')
        probe.unlink()
        rejects(lambda: check.verify_existing_receipt(probe, sample, skip_tampers=False),
                'missing receipt for --check-only')

    def positive():
        check.require(set(modules) == set(check.EXPECTED), 'missing audited module')
        for mod, entry in modules.items():
            check.require(entry['sha256'] == check.digest(check.HERE / check.relative(mod)), f'stale snapshot: {mod}')
        check.check_frozen(check.frozen_evidence())

    cases = {'lexical_injection': lexical, 'forbidden_imports': imports, 'source_hygiene': hygiene,
             **{name: lambda fixture=fixture: semantic_wall(context, build, fixture) for name, fixture in WALLS.items()},
             'unused_variable_warning': warning, 'unreferenced_axiom_leak': axiom_leak,
             'unused_kernel_premise': lambda: audit_probe('theorem ignored (_h : False) : True := trivial\n',
                                                          'unused theorem premise: ignored'),
             'environment_attribute': lambda: audit_probe('@[extern "untrusted"] def badFlag : Nat := 0\n',
                                                         'forbidden constant flags: badFlag'),
             'environment_extern': lambda: audit_probe('def lateFlag : Nat := 0\nattribute [extern "f"] lateFlag\n',
                                                      'forbidden constant flags: lateFlag'),
             'environment_implemented_by': lambda: audit_probe('def fast : Nat := 1\n@[implemented_by fast] def slow : Nat := 0\n',
                                                               'forbidden constant flags: slow'),
             'environment_unsafe': lambda: audit_probe('unsafe def risky : Nat := 0\n', 'forbidden constant flags: risky'),
             'char_literal_positive_control': char_literals, 'headline_type_drift': headline_drift,
             'missing_or_renamed_tamper_receipt': receipt_names,
             'check_only_receipt_mismatch': check_only_mismatch,
             'positive_control': positive}
    check.require(set(cases) == check.MANDATORY_TAMPERS, 'registered tamper coverage mismatch')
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
    with tempfile.TemporaryDirectory(prefix='cfp2-controls-') as directory:
        build = Path(directory)
        context = check.lean_context(build)
        results = run_tests(build, context, check.compile_and_audit(build, context))
    print(json.dumps(results))
    check.validate_tamper_results(results)
