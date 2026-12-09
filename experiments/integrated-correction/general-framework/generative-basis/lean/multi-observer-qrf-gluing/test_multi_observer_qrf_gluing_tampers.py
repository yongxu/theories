#!/usr/bin/env python3
"""Run static lexical/anti-drift controls (Phase 1 `--static-only`) and full Lean audit +
semantic-wall tamper controls (Phase 2) on MultiObserverQRFGluing (`Route 3A`).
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
import check_multi_observer_qrf_gluing as check

PRELUDE = '''import MultiObserverQRFGluing
open MultiObserverQRFGluing Becoming.Kernel.Modal Becoming.Kernel.Enriched OperationalSpace
open QuantumFrontierFoundations TypeIIIQNEC CFP9AnalyticFrontiers QuantumOperatorLayer
'''

# Phase-2 semantic-wall probes anchored to committed MultiObserverQRFGluing theorem signatures.
WALLS: dict[str, tuple[str, str, str, str]] = {
    'curved_holonomy_gluing_wall': (
        '''∀ (cfg : MultiObserverCLPWConfig),
          0 < cfg.G → cfg.triangleFlux ≠ 0 → cfg.sAB + cfg.sBC + cfg.sCA = 0 →
          cfg.gluingDefect = 0''',
        '''intro h
  let cfg : MultiObserverCLPWConfig :=
    { G := 1, hG := zero_le_one, sAB := 0, sBC := 0, sCA := 0,
      aAB := 1, aBC := 0, aCA := 0, eps_QRF := 0, heps := le_rfl,
      loopResidual := 0, hRes := le_rfl,
      alg := canonicalObserverClockAlgebra,
      crossedData := canonicalCrossedProductData, cShift := 0 }
  have hNoGo := curved_gravitational_dressing_gluing_nogo cfg one_pos
    (by unfold MultiObserverCLPWConfig.triangleFlux; norm_num) (by ring)
  have hZero := h cfg one_pos (by unfold MultiObserverCLPWConfig.triangleFlux; norm_num) (by ring)
  linarith [hNoGo.1.1, hNoGo.1.2.2, hZero]''',
        '''intro cfg _ _ _
  exact (zero_le_one : (0 : ℝ) ≤ 1)''',
        r'type mismatch',
    ),
    'crossed_branch_scalar_order_wall': (
        '''∃ (P : TotalPreorder CausalOrderBranch), SafeOrder causalBranchLive P.le''',
        '''intro ⟨P, hSafe⟩
  exact superposed_causal_branches_anti_scalarity.1 P hSafe''',
        '''exact (zero_le_one : (0 : ℝ) ≤ 1)''',
        r'type mismatch',
    ),
    'nonabelian_abelianization_fiber_wall': (
        '''∃ d : Bool → Prop, ∀ st, nonAbelianTriGlues d3QRFGroup st ↔ d (abelianFluxSum d3AbelianHom st)''',
        '''exact d3_abelianization_blind_to_commutator_holonomy.2.1''',
        '''exact (zero_le_one : (0 : ℝ) ≤ 1)''',
        r'type mismatch',
    ),
    'nonabelian_zero_flux_pauli_gluing_wall': (
        '''∀ G : ℝ, 0 < G → G < 1 →
          su2PauliTriangleLoop 1 1 1 G (4 / 5) (3 / 5) (-7 / 5) = 1''',
        '''intro h
  exact (pqrf6_concrete_balanced_flux_defeat 1 1 1
    isUnitary_one isUnitary_one isUnitary_one).2.2.1
    (h (1 / 2) (by norm_num) (by norm_num))''',
        '''intro G _ _
  exact (zero_le_one : (0 : ℝ) ≤ 1)''',
        r'type mismatch',
    ),
    'wall1_continuum_qft_non_entailment_wall': (
        '''∀ cfg s, MultiObserverLawWith4DContinuum cfg s → QRFContinuumCertified s''',
        '''exact (multi_observer_qrf_cannot_entail_4d_continuum_qft unprovedQRFContinuumQFT).2''',
        '''intro cfg s h
  exact h''',
        r'type mismatch',
    ),
    'strong_wall2_qg_non_entailment_wall': (
        '''∀ cfg s, MultiObserverLawWithStrongQG cfg s → QRFStrongQGCertified s''',
        '''exact (multi_observer_qrf_cannot_entail_nonperturbative_strong_qg unprovedQRFStrongQG).2''',
        '''intro cfg s h
  exact h''',
        r'type mismatch',
    ),
    'evaluative_independence_wall': (
        '''∀ cfg (sig : Unit → Nat → Unit → Prop),
          MultiObserverQRFGluingLaw cfg → Becoming.Unrestricted sig''',
        '''exact (multi_observer_qrf_evaluative_non_entails () ()).1''',
        '''intro cfg sig law
  exact law''',
        r'type mismatch.*Unrestricted',
    ),
    'sw2_strong_wall2_non_entailment_wall': (
        '''∀ cfg s, StrongWall2LawWithStrongQG cfg s → QRFStrongQGCertified s''',
        '''exact (sw2_cannot_entail_nonperturbative_strong_qg unprovedQRFStrongQG).2''',
        '''intro cfg s h
  exact h''',
        r'type mismatch',
    ),
    'sw2_quantum_switch_scalar_order_wall': (
        '''∃ (P : TotalPreorder CausalOrderBranch), SafeOrder sw2CausalOrderLive P.le''',
        '''intro ⟨P, hSafe⟩
  exact (sw2_quantum_switch_unitary_without_scalar_order
    (H := Fin 2) isUnitary_one isUnitary_one).2.2.2.1 P hSafe''',
        '''exact (zero_le_one : (0 : ℝ) ≤ 1)''',
        r'type mismatch',
    ),
    'sw2_uv_caustic_wall': (
        '''∀ (s : SW2ConjugateAreaState sw2CanonicalUVParams), s.dA = 0''',
        '''intro h
  let s : SW2ConjugateAreaState sw2CanonicalUVParams :=
    { A_mean := 1, dA := 1, dtheta := 1 / 4, hA := zero_le_one, hdA := zero_le_one,
      hdTheta := by norm_num, hUncert := by norm_num [sw2CanonicalUVParams,
        SW2FiniteCapacityParams.newtonG] }
  have hPos := (sw2_uv_capacity_floor_forbids_sharp_caustic sw2CanonicalUVParams s).2.1.1
  linarith [hPos, h s]''',
        '''intro s
  exact (zero_le_one : (0 : ℝ) ≤ 1)''',
        r'type mismatch',
    ),
    'sw3_bms_balanced_supertranslation_wall': (
        '''∀ (h : Bool) (α : BMSSignFlipTriad),
          nonAbelianTriGlues bmsSignFlipGroup.toNonAbelianQRFGroup
            (bmsBalancedTriPatch bmsSignFlipGroup h α)''',
        '''intro h
  exact sw3_bms_sign_flip_concrete_witness.1.failsToGlue (h true BMSSignFlipTriad.z1)''',
        '''intro h α
  exact (zero_le_one : (0 : ℝ) ≤ 1)''',
        r'type mismatch',
    ),
    'sw3_fixed_width_caustic_wall': (
        '''Filter.Tendsto (fun G : ℝ => sw3BounceMean 1 G 1 1)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)''',
        '''exact (sw3_fixed_width_prevents_zero_caustic_limit 1 1 1
    zero_lt_one zero_lt_one zero_lt_one).cannotTendToZero''',
        '''exact (zero_le_one : (0 : ℝ) ≤ 1)''',
        r'type mismatch',
    ),
    'sw3_self_consistent_switch_scalar_order_wall': (
        '''∃ (P : TotalPreorder CausalOrderBranch),
          SafeOrder (sw3DynamicalOrderLive
            (sw3BranchEvoPlus pauliX pauliZ 1 2 (Real.pi / (2 * Real.sqrt 5)))
            (sw3BranchEvoMinus pauliX pauliZ 1 2 (Real.pi / (2 * Real.sqrt 5)))) P.le''',
        '''intro ⟨P, hSafe⟩
  exact sw3_pauli_coupled_switch_witness.2.2.2 ((total_safe_iff_nested _).mp ⟨P, hSafe⟩)''',
        '''exact (zero_le_one : (0 : ℝ) ≤ 1)''',
        r'type mismatch',
    ),
    'sw3_strong_wall2_non_entailment_wall': (
        '''∀ cfg s, StrongWall2Wave3LawWithStrongQG cfg s → QRFStrongQGCertified s''',
        '''exact (sw3_wave3_cannot_entail_nonperturbative_strong_qg unprovedQRFStrongQG).2''',
        '''intro cfg s h
  exact h''',
        r'type mismatch',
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
            rejects(lambda t=token: scan(suffix=f'\n-- /-\n{t} /- -/\n-- -/\n'), f'forbidden source: {token}')

    def imports() -> None:
        for injected, bad_root in (
            ('import UniversalKernel', 'UniversalKernel'),
            ('public\nimport /- x -/ all\nUniversalKernel.X', 'UniversalKernel'),
            ('meta import «UniversalKernel»', 'UniversalKernel'),
            ('import CausalMetricEquivalence', 'CausalMetricEquivalence'),
        ):
            rejects(lambda inj=injected: scan(prefix=inj + '\n'), f'forbidden import: {bad_root}')
        rejects(lambda: scan(prefix='import ApproxHSMIAndFiniteCapacityQNEC\n'),
                'non-allowlisted direct import')

    def hygiene() -> None:
        for term in (
            'admit', 'unsafe', '@[inline, implemented_by bad]', '@[ extern "f" ]', 'native_decide',
            'skipKernelTC', 'opaque', 'partial', 'lemma', 'private', 'class', 'instance',
            'noncomputable instance', '@[simp] private', '#eval 1', 'run_cmd pure ()',
            'elab "x" : term => sorry', 'macro "m" : term => `(0)', 'initialize x : IO.Ref Nat ← IO.mkRef 0',
            'def FiberSplit : Nat := 0', 'def ParamIndep : Nat := 0', 'structure FinitePrefixCustom where\n  n : Nat',
        ):
            rejects(lambda t=term: scan(suffix='\n' + t + '\n'), 'forbidden source')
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
            f'namespace {check.PACKAGE}\n'
            'theorem g2 (n : Nat) (_h : n = n) : True := trivial\n'
            'theorem g3a_not_entails (b : Bool) : True := trivial\n'
            'theorem g3b (a : Nat) : a = a ∧ a = a ∧ a = a ∧ a = a := ⟨rfl, rfl, rfl, rfl⟩\n'
            'def g3cFirewall : Nat := 0\n'
            f'end {check.PACKAGE}\n',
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
        checker_present = {
            name: check.digest(check.HERE / name)
            for name in check.CHECKER_FILES
            if (check.HERE / name).is_file()
        }
        sample = {
            'row': 'PF1-3A', 'package': check.PACKAGE, 'bridge_module': check.PACKAGE,
            'scope': check.SCOPE,
            'status': 'passed', 'toolchain': 'leanprover/lean4:v4.30.0-rc2',
            'allowed_axioms': sorted(check.STANDARD), 'headline_contracts_verified': True,
            'headline_contract_count': sum(len(v) for v in check.EXPECTED.values()),
            'frozen_paths_checked_untouched': True, 'tampers_checked': True,
            'upstream_cache': {'mode': 'probe'},
            'frozen': {'main': '0' * 40, 'head': '1' * 40, 'diff_merge_base': [], 'status': []},
            'checker_files': checker_present,
            'source_paths': {mod: (check.HERE / check.relative(mod)).relative_to(check.LEAN_ROOT).as_posix()
                             for mod in fake_modules},
            'source_sha256': {mod: entry['sha256'] for mod, entry in fake_modules.items()},
            'counts': {'theorem': 27, 'def': 18, 'type': 10},
            'modules': fake_modules,
            'tests': dict.fromkeys(check.MANDATORY_TAMPERS, 'passed'),
        }
        probe = build / 'check-only-receipt.json'
        probe.write_text(json.dumps(sample), encoding='utf-8')
        shifted_git = {**sample, 'frozen': {'main': '2' * 40, 'head': '3' * 40,
                                            'diff_main_tip': ['papers/CATALOG.json'],
                                            'diff_merge_base': [], 'status': []}}
        check.verify_existing_receipt(probe, shifted_git, skip_tampers=False)
        for drift_key, drift_val in (('counts', {**sample['counts'], 'theorem': 0}),
                                     ('headline_contract_count', -1),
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
    base = (build / 'MultiObserverQRFGluing.lean').read_text(encoding='utf-8')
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
        subject = build / 'MultiObserverQRFGluing' / 'ContractFixture.lean'
        subject.parent.mkdir(parents=True, exist_ok=True)
        contract = build / 'ContractTest.lean'
        name = 'MultiObserverQRFGluing.ContractFixture.headline'
        contract.write_text(
            f'import MultiObserverQRFGluing.ContractFixture\nexample : False → False := @{name}\n',
            encoding='utf-8',
        )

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
    parser.add_argument('--static-only', '--scan-only', action='store_true', dest='static_only',
                        help='Phase-1 zero-Lean static tamper controls only.')
    args = parser.parse_args()
    if args.static_only:
        with tempfile.TemporaryDirectory(prefix='route3a-static-controls-') as directory:
            root_file = check.HERE / check.relative(check.PACKAGE)
            base = root_file.read_text(encoding='utf-8') if root_file.is_file() else ''
            results = run_static_controls(Path(directory), base)
        print(json.dumps(results, indent=2))
        check.validate_tamper_results(results, check.STATIC_TAMPERS)
        return 0

    with tempfile.TemporaryDirectory(prefix='route3a-controls-') as directory:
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
