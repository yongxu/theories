#!/usr/bin/env python3
"""Run controls on fresh CFP1 artifacts. An unrelated Lean failure is not a passing control."""
from __future__ import annotations

import json
from pathlib import Path
import re
import sys
import tempfile

sys.dont_write_bytecode = True
import check_causal_flow_physics as check

PRELUDE = '''import CausalFlowPhysics
open CausalFlowPhysics QuantumOperatorLayer QuantumMultiBody LayerJoins
'''
WALLS = {
    'singular_bath_support': (
        '''let mixed := DensityState.maxMixed (Fin 2)
          let out := (unitaryKrausChannel swapU swapU_isUnitary.1).applyDensity
            (DensityState.kronecker mixed CausalFlowPhysics.ket0State)
          0 ≤ localEntropyProduction mixed (partialTraceB_density out) (partialTraceA_density out) CausalFlowPhysics.ket0State''',
        'exact not_le_of_gt singular_bath_support_necessary_swap_countermodel.2.2.2.2.2',
        '''apply (exact_quantum_entropy_production swapU swapU_isUnitary _ CausalFlowPhysics.ket0State ?_).2.2
  assumption''', r'SupportLe'),
    'product_preparation': (
        '''∀ (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hU : IsUnitary U)
          (ρ : DensityState (Fin 2 × Fin 2)),
          let out := (unitaryKrausChannel U hU.1).applyDensity ρ
          0 ≤ localEntropyProduction (partialTraceB_density ρ) (partialTraceB_density out)
            (partialTraceA_density out) (DensityState.maxMixed (Fin 2))''',
        '''intro allStates
  exact (not_lt_of_ge (allStates bellDisentangleU bellDisentangleU_isUnitary bellPhiPlus))
    past_hypothesis_necessary_bell_countermodel.2''',
        '''intro U hU ρ
  dsimp only
  positivity''', r'failed to prove (?:nonnegativity|positivity)'),
    'orthogonal_records': (
        '''∀ ω : DensityState (Fin 2), (stinespringLocalChannel czUnitary czUnitary_isUnitary.1 ω).applyDensity
          ketPlusState = pinch.applyDensity ketPlusState''',
        '''intro allBaths
  exact cz_partial_decoherence_wall.2.2 (allBaths _)''',
        '''intro ω
  apply (orthogonal_records_eq_pinch czFamily czFamily_isUnitary ω ?_ ketPlusState).1
  assumption''',
        r'OrthogonalEnvRecords'),
    'finite_zero_field': (
        '∀ N : ℕ, 0 < cwExpectedMag N 1 (1/2) 0',
        '''intro positive
  simpa only [cwExpectedMag_zero_field_eq_zero, lt_self_iff_false] using positive 1''',
        '''intro N
  simp [cwExpectedMag_zero_field_eq_zero]''', r'unsolved goals.*False'),
    'evaluative_independence': (
        '''∀ d (sig : Unit → Nat → Unit → Prop), PhysicsLaw d → Becoming.Unrestricted sig''',
        'exact (causal_flow_physics_firewall_not_entails () ()).1',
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
    base = (build / 'CausalFlowPhysics.lean').read_text(encoding='utf-8')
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
        passed.pop('singular_bath_support')
        rejects(lambda: check.validate_tamper_results(passed), 'tamper name mismatch')
        rejects(lambda: check.validate_tamper_results({**passed, 'renamed': 'passed'}), 'tamper name mismatch')
        rejects(lambda: check.validate_tamper_results({**passed, 'singular_bath_support': 'skipped'}),
                'failed tamper controls')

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
             'positive_control': positive}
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
    with tempfile.TemporaryDirectory(prefix='cfp1-controls-') as directory:
        build = Path(directory)
        context = check.lean_context(build)
        results = run_tests(build, context, check.compile_and_audit(build, context))
    print(json.dumps(results))
    check.validate_tamper_results(results)
