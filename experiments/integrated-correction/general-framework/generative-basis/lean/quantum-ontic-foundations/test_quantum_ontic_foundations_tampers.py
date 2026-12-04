#!/usr/bin/env python3
"""Run lexical, audit, receipt, and semantic-wall tamper controls on fresh CFP6 artifacts."""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import sys
import tempfile

sys.dont_write_bytecode = True
import check_quantum_ontic_foundations as check

PRELUDE = '''import QuantumOnticFoundations
open QuantumOnticFoundations QuantumOperatorLayer OperationalSpace
open OperationalSpace.Models.QuantumL3 CausalFlowPhysics CausalSpaceProjection Becoming.Kernel.Modal
open scoped Matrix Kronecker BigOperators
'''

WALLS = {
    'pbr_single_copy_epistemic_wall': (
        '''¬ OnticOverlapWitness singleCopyZModel''',
        '''intro hno
  exact hno single_copy_epistemic_overlap_possible.1''',
        '''exact pbr_two_copy_no_epistemic_overlap singleCopyZModel''',
        r'Application type mismatch.*OnticProductModel\s*\(Fin 3\)\s*1',
    ),
    'ks_five_contexts_satisfiable_wall': (
        '''¬ ∃ v : Becoming.Square.Cell → Int, IsSignAssignment v ∧
          (∀ l : Becoming.Square.Line, l ≠ (.row ⟨0, by decide⟩) →
            msLineSign l * (classicalLineProd v l : ℝ) = 1)''',
        '''intro hno
  have h5 := peres_mermin_five_contexts_satisfiable (.row ⟨0, by decide⟩)
  exact hno ⟨fiveContextAssignment (.row ⟨0, by decide⟩), h5.1, h5.2.1⟩''',
        '''intro ⟨v, hv, hall⟩
  exact peres_mermin_no_noncontextual_assignment.1 ⟨v, hv, hall⟩''',
        r'type mismatch|unsolved goals',
    ),
    'qubit_projective_nonborn_wall': (
        '''∀ v : OrthogonalProjectorValuation (Fin 2),
          ∃ ρ : DensityState (Fin 2), ∀ P : Matrix (Fin 2) (Fin 2) ℂ,
            IsStarProjection P → v.eval P = (ρ.mat * P).trace.re''',
        '''intro hborn
  obtain ⟨v, hv⟩ := qubit_projective_nonborn_valuation_exists
  exact hv (hborn v)''',
        '''intro v
  exact busch_born_rule_exists_unique v''',
        r'type mismatch.*(?:EffectProbabilityMeasure|OrthogonalProjectorValuation)',
    ),
    'collapse_pointer_only_blindness_wall': (
        '''(pauliZProj true * (collapseApply ketPlusState 1 1 (by norm_num) (by norm_num)).mat).trace.re ≠
          (pauliZProj true * ketPlusState.mat).trace.re''',
        '''intro hne
  have h1 := (collapse_blind_on_pointer_only_or_zero_time 1 (by norm_num)).1 1 (by norm_num) true
  have h2 := (collapse_blind_on_pointer_only_or_zero_time 0 (by norm_num)).1 1 (by norm_num) true
  have h0 : collapseApply ketPlusState 0 1 (by norm_num) (by norm_num) = ketPlusState :=
    collapseChannel_zero_eq_id 0 1 (by norm_num) (by norm_num) (Or.inl rfl) ketPlusState
  rw [h0] at h2
  exact hne (h1.trans h2.symm)''',
        '''exact (pure_label_vs_falsifiable_collapse_dichotomy 1 1 (by norm_num) (by norm_num) (fun _ => True)).2.2.ne''',
        r'type mismatch.*(?:projXPlusEffect|pauliZProj)',
    ),
    'collapse_undetectability_window_wall': (
        '''∃ ε : ℝ, 0 < ε ∧ ∀ (Γ : ℝ) (hΓ : 0 < Γ),
          ε ≤ traceDist (collapseApply ketPlusState Γ 1 hΓ.le zero_le_one) ketPlusState''',
        '''rintro ⟨ε, hε, hmin⟩
  obtain ⟨Γ, hΓ, hlt, _⟩ := quantum_ontic_collapse_undetectability_window ε 1 hε one_pos
  exact hlt.not_ge (hmin Γ hΓ)''',
        '''refine ⟨(1 - Real.exp (-1)) / 2, by have h := Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0); linarith, fun Γ hΓ => ?_⟩
  exact (collapse_traceDist_from_unitary Γ 1 hΓ.le zero_le_one).1.symm.le''',
        r'type mismatch|unsolved goals|linarith failed',
    ),
    'evaluative_independence_wall': (
        '''∀ cfg (sig : Unit → Nat → Unit → Prop), QuantumOnticLaw cfg → Becoming.Unrestricted sig''',
        '''exact (quantum_ontic_firewall2_not_entails () ()).1''',
        '''intro cfg sig law
  exact law''',
        r'type mismatch.*Unrestricted',
    ),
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
    base = (build / 'QuantumOnticFoundations.lean').read_text(encoding='utf-8')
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
        rejects(lambda: scan(suffix='\ntheorem dummyBind (n : Nat) (h : n = n) : True := by\n  have _ := h\n  trivial\n'),
                'forbidden source')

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
        passed.pop('pbr_single_copy_epistemic_wall')
        rejects(lambda: check.validate_tamper_results(passed), 'tamper name mismatch')
        rejects(lambda: check.validate_tamper_results({**passed, 'renamed': 'passed'}), 'tamper name mismatch')
        rejects(lambda: check.validate_tamper_results({**passed, 'pbr_single_copy_epistemic_wall': 'skipped'}),
                'failed tamper controls')

    def check_only_mismatch():
        sample = {
            'row': 'CFP6', 'package': check.PACKAGE, 'bridge_module': check.PACKAGE,
            'scope': check.SCOPE,
            'status': 'passed', 'toolchain': 'leanprover/lean4:v4.30.0-rc2',
            'allowed_axioms': sorted(check.STANDARD), 'headline_contracts_verified': True,
            'headline_contract_count': sum(len(v) for v in check.EXPECTED.values()),
            'frozen_paths_checked_untouched': True, 'tampers_checked': True,
            'upstream_cache': {'mode': 'probe'}, 'frozen': {'diff_merge_base': [], 'status': []},
            'checker_files': {name: check.digest(check.HERE / name) for name in check.CHECKER_FILES},
            'source_paths': {mod: (check.HERE / check.relative(mod)).relative_to(check.LEAN_ROOT).as_posix()
                             for mod in modules},
            'source_sha256': {mod: entry['sha256'] for mod, entry in modules.items()},
            'counts': {'theorem': 100, 'def': 40, 'type': 5},
            'modules': modules,
            'tests': dict.fromkeys(check.MANDATORY_TAMPERS, 'passed'),
        }
        probe = build / 'check-only-receipt.json'
        probe.write_text(json.dumps(sample), encoding='utf-8')
        check.verify_existing_receipt(probe, sample, skip_tampers=False)
        for drift_key, drift_val in (('counts', {**sample['counts'], 'theorem': 0}),
                                     ('headline_contract_count', 0),
                                     ('upstream_cache', {'mode': 'drifted'})):
            drifted = {**sample, drift_key: drift_val}
            probe.write_text(json.dumps(drifted), encoding='utf-8')
            rejects(lambda dkey=drift_key: check.verify_existing_receipt(probe, sample, skip_tampers=False),
                    f'--check-only receipt drift on {drift_key}')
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

    cases = {
        'lexical_injection': lexical,
        'forbidden_imports': imports,
        'source_hygiene': hygiene,
        **{name: lambda fixture=fixture: semantic_wall(context, build, fixture) for name, fixture in WALLS.items()},
        'unused_variable_warning': warning,
        'unreferenced_axiom_leak': axiom_leak,
        'unused_kernel_premise': lambda: audit_probe('theorem ignored (_h : False) : True := trivial\n',
                                                     'unused theorem premise: ignored'),
        'environment_attribute': lambda: audit_probe('@[extern "untrusted"] def badFlag : Nat := 0\n',
                                                     'forbidden constant flags: badFlag'),
        'environment_extern': lambda: audit_probe('def lateFlag : Nat := 0\nattribute [extern "f"] lateFlag\n',
                                                  'forbidden constant flags: lateFlag'),
        'environment_implemented_by': lambda: audit_probe('def fast : Nat := 1\n@[implemented_by fast] def slow : Nat := 0\n',
                                                          'forbidden constant flags: slow'),
        'environment_unsafe': lambda: audit_probe('unsafe def risky : Nat := 0\n', 'forbidden constant flags: risky'),
        'char_literal_positive_control': char_literals,
        'headline_type_drift': headline_drift,
        'missing_or_renamed_tamper_receipt': receipt_names,
        'check_only_receipt_mismatch': check_only_mismatch,
        'positive_control': positive,
    }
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
    with tempfile.TemporaryDirectory(prefix='cfp6-controls-') as directory:
        build = Path(directory)
        _, context, _ = None, None, None
        ctx = check.lean_context(build)
        modules, ctx, _ = check.compile_and_audit(build, ctx)
        results = run_tests(build, ctx, modules)
    print(json.dumps(results))
    check.validate_tamper_results(results)
