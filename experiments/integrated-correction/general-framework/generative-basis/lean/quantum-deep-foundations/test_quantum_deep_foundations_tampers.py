#!/usr/bin/env python3
"""Run static lexical/anti-drift controls (Phase 1 `--static-only`) and full Lean audit +
semantic-wall tamper controls (Phase 2) on QuantumDeepFoundations (`CFP7`).
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import sys
import tempfile

sys.dont_write_bytecode = True
import check_quantum_deep_foundations as check

PRELUDE = '''import QuantumDeepFoundations
open QuantumDeepFoundations MeasureTheory InfiniteDimOperational
open QuantumOperatorLayer OperationalSpace OperationalSpace.Models.QuantumL3
open CausalSpaceProjection QuantumOnticFoundations Becoming.Kernel.Modal
open scoped Matrix Kronecker BigOperators ENNReal
'''

WALLS: dict[str, tuple[str, str, str, str]] = {
    'measure_pbr_single_copy_lebesgue_wall': (
        '''epistemicMu0 ⟂ₘ epistemicMu1''',
        '''exact single_copy_continuous_epistemic_overlap_possible.1.1''',
        '''exact pbr_general_angle_measure_mutuallySingular 1 one_pos (le_refl 1)''',
        r'type mismatch',
    ),
    'real_local_tomography_blindness_wall': (
        '''∀ ρ₁ ρ₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ,
          (∀ A B : RealSymMat (Fin 2), ((A.val ⊗ₖ B.val) * ρ₁).trace = ((A.val ⊗ₖ B.val) * ρ₂).trace) →
          ρ₁ = ρ₂''',
        '''intro hall
  exact real_two_qubit_y_tensor_y_blind_witness.1
    (hall realBlindStatePlus realBlindStateMinus real_two_qubit_y_tensor_y_blind_witness.2.1)''',
        '''intro ρ₁ ρ₂ _
  rfl''',
        r'type mismatch|rfl',
    ),
    'csl_undetectability_window_wall': (
        '''∃ ε_v ε_P : ℝ, 0 < ε_v ∧ 0 < ε_P ∧
          ∀ (lam rC : ℝ) (hlam : 0 < lam) (hrC : 0 < rC),
            let p : SpatialCSLParams := ⟨lam, hlam, rC, hrC, 1, one_pos, 1, one_pos, 1⟩
            ε_v ≤ 1 - Real.exp (-(spatialCollapseRate p * 1)) ∨ ε_P ≤ spatialHeatingPower p''',
        '''rintro ⟨ε_v, ε_P, hεv, hεP, hmin⟩
  obtain ⟨lam, rC, hlam, hrC, hvis, hheat⟩ :=
    spatial_csl_undetectability_window 1 one_pos 1 one_pos 1 one_pos 1 ε_v hεv ε_P hεP
  rcases hmin lam rC hlam hrC with h1 | h2
  · exact h1.not_gt hvis
  · exact h2.not_gt hheat''',
        '''exact ⟨1, 1, one_pos, one_pos, fun _ _ _ _ => Or.inl (le_refl 1)⟩''',
        r'type mismatch|linarith|unsolved goals',
    ),
    'microcausality_entanglement_vs_signaling_wall': (
        '''(bellPhiPlus.mat * bellChshOp).trace.re ≤ 2''',
        '''exact microcausality_entangled_bell_no_signaling_wall.2.1.not_ge''',
        '''exact (microcausality_entangled_bell_no_signaling_wall).2.2''',
        r'type mismatch',
    ),
    'evaluative_independence_wall': (
        '''∀ cfg (sig : Unit → Nat → Unit → Prop), QuantumDeepLaw cfg → Becoming.Unrestricted sig''',
        '''exact (quantum_deep_evaluative_non_entails () ()).1''',
        '''intro cfg sig law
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


def semantic_wall(context, build: Path, fixture: tuple[str, str, str, str]) -> None:
    claim, counterproof, attempt, diagnostic = fixture
    path = build / 'WallTest.lean'
    control = f'{PRELUDE}\ndef BadClaim : Prop := {claim}\nexample : ¬ BadClaim := by\n  {counterproof}\n'
    path.write_text(control, encoding='utf-8')
    check.clean(check.lean(context, build, path))
    path.write_text(control + f'example : BadClaim := by\n  {attempt}\n', encoding='utf-8')
    lean_rejects(context, build, path, control.count('\n') + 1, diagnostic)


def run_static_controls(build: Path, base: str) -> dict[str, str]:
    mutation = build / 'Mutation.lean'

    def scan(prefix: str = '', suffix: str = '') -> str:
        mutation.write_text(prefix + base + suffix, encoding='utf-8')
        return check.scan_source(mutation)

    def lexical() -> None:
        scan(suffix='\n/- outer /- nested -/ axiom -/\ndef quiet := "sorry -- /- \\""\n')
        for token in ('sorry', 'axiom'):
            rejects(lambda: scan(suffix=f'\n-- /-\n{token} /- -/\n-- -/\n'), f'forbidden source: {token}')

    def imports() -> None:
        for injected in (
            'import UniversalKernel',
            'public\nimport /- x -/ all\nUniversalKernel.X',
            'meta import «UniversalKernel»',
        ):
            rejects(lambda: scan(prefix=injected + '\n'), 'forbidden import: UniversalKernel')

    def hygiene() -> None:
        for term in (
            'admit', 'unsafe', '@[inline, implemented_by bad]', '@[ extern "f" ]', 'native_decide',
            'skipKernelTC', 'opaque', 'partial', 'lemma', 'private', 'class', 'instance',
            'noncomputable instance', '@[simp] private', '#eval 1', 'run_cmd pure ()',
            'elab "x" : term => sorry', 'macro "m" : term => `(0)', 'initialize x : IO.Ref Nat ← IO.mkRef 0',
        ):
            rejects(lambda: scan(suffix='\n' + term + '\n'), 'forbidden source')
        rejects(lambda: scan(suffix='\ntheorem surplus (n : Nat) (_h : n = n) : True := trivial\n'),
                'underscore hypothesis')
        rejects(lambda: scan(suffix='\ntheorem dummyBind (n : Nat) (h : n = n) : True := by\n  have _ := h\n  trivial\n'),
                'forbidden source')
        rejects(lambda: scan(suffix='\ntheorem dummyLet (n : Nat) : True := by\n  let _ := n\n  trivial\n'),
                'forbidden source')

    def anti_drift_controls() -> None:
        gates = check.load_anti_drift_gates()
        planted = [(
            'planted/GateProbe.lean',
            'namespace QuantumDeepFoundations\n'
            'theorem g2 (n : Nat) (_h : n = n) : True := trivial\n'
            'theorem g3a_not_entails (b : Bool) : True := trivial\n'
            'theorem g3b (a : Nat) : a = a ∧ a = a ∧ a = a ∧ a = a := ⟨rfl, rfl, rfl, rfl⟩\n'
            'def g3cFirewall : Nat := 0\n'
            'end QuantumDeepFoundations\n',
        )]
        thms = gates.scan_theorems(planted)
        decls = gates.scan_declarations(planted)
        check.require(bool(gates.find_underscore_premises(thms)), 'Gate 2 failed to fire')
        check.require(bool(gates.find_empty_firewall2(thms)), 'Gate 3a failed to fire')
        check.require(bool(gates.find_tuple_conjunctions(thms)), 'Gate 3b failed to fire')
        check.require(bool(gates.find_new_firewall_boilerplate(decls)), 'Gate 3c failed to fire')
        check.require(not gates.LIMITATION_RE.search('L3-operator (short)'), 'Gate 4 negative probe failed')

    def char_literals() -> None:
        source = r'''def quoteChar : Char := '"'
def escapedChar : Char := '\''
def slashChar : Char := '\\'
def letter' : Char := 'a'
'''
        mutation.write_text(source, encoding='utf-8')
        check.scan_source(mutation)
        rejects(lambda: scan(suffix=source + 'axiom concealed : False\n'), 'forbidden source: axiom')

    def receipt_names() -> None:
        passed = dict.fromkeys(check.MANDATORY_TAMPERS, 'passed')
        check.validate_tamper_results(passed)
        first = next(iter(check.MANDATORY_TAMPERS))
        passed.pop(first)
        rejects(lambda: check.validate_tamper_results(passed), 'tamper name mismatch')
        rejects(lambda: check.validate_tamper_results({**passed, 'renamed': 'passed'}), 'tamper name mismatch')
        rejects(lambda: check.validate_tamper_results({**passed, first: 'skipped'}), 'failed tamper controls')

    def check_only_mismatch() -> None:
        fake_modules = {mod: {'sha256': '0' * 64} for mod in check.EXPECTED}
        sample = {
            'row': 'CFP7', 'package': check.PACKAGE, 'bridge_module': check.PACKAGE,
            'scope': check.SCOPE,
            'status': 'passed', 'toolchain': 'leanprover/lean4:v4.30.0-rc2',
            'allowed_axioms': sorted(check.STANDARD), 'headline_contracts_verified': True,
            'headline_contract_count': sum(len(v) for v in check.EXPECTED.values()),
            'frozen_paths_checked_untouched': True, 'tampers_checked': True,
            'upstream_cache': {'mode': 'probe'}, 'frozen': {'diff_merge_base': [], 'status': []},
            'checker_files': {name: check.digest(check.HERE / name) for name in check.CHECKER_FILES},
            'source_paths': {mod: (check.HERE / check.relative(mod)).relative_to(check.LEAN_ROOT).as_posix()
                             for mod in fake_modules},
            'source_sha256': {mod: entry['sha256'] for mod, entry in fake_modules.items()},
            'counts': {'theorem': 100, 'def': 40, 'type': 5},
            'modules': fake_modules,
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

    def abs_path_leak() -> None:
        rejects(lambda: scan(suffix=f'\n-- {check.PATH_LEAK}someone/secret\n'), 'absolute machine path leak')

    cases = {
        'lexical_injection': lexical,
        'forbidden_imports': imports,
        'source_hygiene': hygiene,
        'anti_drift_gate_positive_controls': anti_drift_controls,
        'char_literal_positive_control': char_literals,
        'missing_or_renamed_tamper_receipt': receipt_names,
        'check_only_receipt_mismatch': check_only_mismatch,
        'absolute_path_leak': abs_path_leak,
    }
    check.require(set(cases) == check.STATIC_TAMPERS, 'registered static tamper coverage mismatch')
    results: dict[str, str] = {}
    for name, case in cases.items():
        try:
            case()
            results[name] = 'passed'
        except (RuntimeError, ValueError, OSError, ImportError) as error:
            results[name] = str(error)
        print(f'{name}: {results[name]}', file=sys.stderr, flush=True)
    return results


def run_tests(build: Path, context, modules: dict) -> dict[str, str]:
    base = (build / 'QuantumDeepFoundations.lean').read_text(encoding='utf-8')
    results = run_static_controls(build, base)
    mutation = build / 'Mutation.lean'

    def warning() -> None:
        mutation.write_text(base + '\ndef warnProbe (unusedArgument : Nat) : Nat := 0\n', encoding='utf-8')
        lean_rejects(context, build, mutation, base.count('\n') + 1, r'unused variable.*unusedArgument')

    def audit_probe(source: str, expected: str) -> None:
        module = 'AuditProbe'
        path = build / (module + '.lean')
        path.write_text(source, encoding='utf-8')
        check.clean(check.lean(context, build, '-o', path.with_suffix('.olean'), path))
        entry = {'header_imports': [], 'authored': {}, 'other_constants': {}, 'expected_theorems': []}
        rejects(lambda: check.audit_environment(build, context, {module: entry}, {module: {}}), expected)

    def axiom_leak() -> None:
        path = build / 'Foreign.lean'
        path.write_text('axiom foreignFact : False\n', encoding='utf-8')
        check.clean(check.lean(context, build, '-o', path.with_suffix('.olean'), path))
        audit_probe('import Foreign\ntheorem fake.proof_1 : False := foreignFact\n', 'disallowed axioms: fake.proof_1')

    def headline_drift() -> None:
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

    def positive() -> None:
        check.require(set(modules) == set(check.EXPECTED), 'missing audited module')
        for mod, entry in modules.items():
            check.require(entry['sha256'] == check.digest(check.HERE / check.relative(mod)), f'stale snapshot: {mod}')
        check.check_frozen(check.frozen_evidence())

    phase2_cases = {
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
        'headline_type_drift': headline_drift,
        'positive_control': positive,
    }
    for name, case in phase2_cases.items():
        try:
            case()
            results[name] = 'passed'
        except (RuntimeError, ValueError, OSError) as error:
            results[name] = str(error)
        print(f'{name}: {results[name]}', file=sys.stderr, flush=True)
    check.require(set(results) == check.MANDATORY_TAMPERS, 'registered tamper coverage mismatch')
    return results


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--static-only', action='store_true',
                        help='Phase-1 zero-Lean static tamper controls only.')
    args = parser.parse_args()
    if args.static_only:
        with tempfile.TemporaryDirectory(prefix='cfp7-static-controls-') as directory:
            root_file = check.HERE / check.relative(check.PACKAGE)
            base = root_file.read_text(encoding='utf-8') if root_file.is_file() else ''
            results = run_static_controls(Path(directory), base)
        print(json.dumps(results, indent=2))
        check.validate_tamper_results(results, check.STATIC_TAMPERS)
        return 0

    with tempfile.TemporaryDirectory(prefix='cfp7-controls-') as directory:
        build = Path(directory)
        ctx = check.lean_context(build)
        modules, ctx, _ = check.compile_and_audit(build, ctx)
        results = run_tests(build, ctx, modules)
    print(json.dumps(results, indent=2))
    check.validate_tamper_results(results, check.MANDATORY_TAMPERS)
    return 0


if __name__ == '__main__':
    if not sys.flags.optimize or not sys.flags.dont_write_bytecode:
        os.execv(sys.executable, [sys.executable, '-B', '-O', *sys.argv])
    raise SystemExit(main())
