#!/usr/bin/env python3
"""Run static lexical/anti-drift controls (Phase 1 `--static-only`) and full Lean audit +
semantic-wall tamper controls (Phase 2) on ApproxHSMIAndEffectiveQNEC (`CFP15`).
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
import check_approx_hsmi_effective_qnec as check

PRELUDE = '''import ApproxHSMIAndEffectiveQNEC
open ApproxHSMIAndEffectiveQNEC Becoming.Kernel.Modal Becoming.FinitePrefixFirewall
open OperationalSpace InevitableLaws LorentzianSpacetimeGravity QuantumFrontierFoundations
'''

# Phase-2 semantic-wall probes anchored to the committed CFP15 theorem signatures.
WALLS: dict[str, tuple[str, str, str, str]] = {
    'strong_curvature_qfc_wall': (
        '''∀ (A₀ G σSq ε_IR : ℝ),
          0 < G → σSq * A₀ / (4 * G) < ε_IR →
          HasDerivAt (fun x => -(σSq * A₀ / (4 * G)) * x + ε_IR * x) (ε_IR - σSq * A₀ / (4 * G)) 0 →
          ε_IR - σSq * A₀ / (4 * G) ≤ 0''',
        '''intro h
  have hS := strong_curvature_breaks_approx_qfc_window 1 1 1 1 0 0 one_pos (by norm_num)
  dsimp only at hS
  have hLe := h 1 1 1 1 one_pos (by norm_num) hS.2.2.1
  linarith [hS.2.2.2]''',
        '''intro _ _ _ _ _ _ _
  exact (le_refl (0 : ℝ))''',
        r'type mismatch',
    ),
    'strong_expansion_qfc_wall': (
        '''∀ (A G θ T_kk sOut'' : ℝ) (hA : 0 < A) (hG : 0 < G) (hθ : θ ≠ 0)
            (hSat : sOut'' = 2 * Real.pi * A * T_kk),
          let c : PerturbativeNullCut :=
            { A := A, G := G, θ := θ, σSq := 0, Rkk := 8 * Real.pi * G * T_kk, R_tidal := 0,
              T_kk := T_kk, sOut'' := sOut'', K_exp'' := 2 * Real.pi * A * T_kk, hsmiDefect := 0,
              hA := hA, hG := hG, hσ := le_rfl, hRtidal := le_rfl, hDefect := le_rfl,
              hEin := rfl, hModDefect := by simp }
          cutSGenDD c ≤ 0''',
        '''intro h
  have hBreak := strong_expansion_tidal_defect_breaks_perturbative_qfc 1 1 1 0 0
    one_pos one_pos one_ne_zero (by ring)
  have hLe := h 1 1 1 0 0 one_pos one_pos one_ne_zero (by ring)
  dsimp only at hBreak hLe
  linarith [hBreak.2]''',
        '''intro A G θ T_kk sOut'' hA hG _ hSat
  exact (zero_le_one : (0 : ℝ) ≤ 1)''',
        r'type mismatch',
    ),
    'uv_aliasing_discrete_qnec_wall': (
        '''∀ (a : ℝ), 0 < a →
          0 ≤ discreteSecondDiff (fun x => x ^ 2 - (2 / a ^ 2) * x ^ 4) 0 a''',
        '''intro h
  have hNeg := (sub_planck_aliasing_breaks_discrete_qnec 1 one_pos).2.2
  linarith [h 1 one_pos]''',
        '''intro a _
  exact (zero_le_one : (0 : ℝ) ≤ 1)''',
        r'type mismatch',
    ),
    'sub_planck_uv_window_wall': (
        '''∀ (hbar η_S c Δx E c_UV c_KR γ : ℝ),
          0 < hbar → 0 < η_S → 0 < c → 0 < Δx → 0 < c_UV → 0 ≤ c_KR →
          locEnergyMin hbar c Δx ≤ E →
          Δx < planckLength hbar (horizonNewtonConstant hbar η_S) c →
          uvDefect c_UV c_KR γ (planckLength hbar (horizonNewtonConstant hbar η_S) c) Δx ≤ c_UV''',
        '''intro h
  have hℓ : 0 < planckLength 1 (horizonNewtonConstant 1 1) 1 :=
    ((planck_length_from_finite_entropy_capacity 1 1 one_pos one_pos).1 1 one_pos).2
  have hSub : (planckLength 1 (horizonNewtonConstant 1 1) 1 / 2) <
      planckLength 1 (horizonNewtonConstant 1 1) 1 := by linarith
  have hW := sub_planck_uv_window_breaks_effective_qnec 1 1 1
    (planckLength 1 (horizonNewtonConstant 1 1) 1 / 2)
    (locEnergyMin 1 1 (planckLength 1 (horizonNewtonConstant 1 1) 1 / 2))
    1 0 1 one_pos one_pos one_pos (by linarith) one_pos le_rfl le_rfl hSub
  dsimp only at hW
  have hLe := h 1 1 1 (planckLength 1 (horizonNewtonConstant 1 1) 1 / 2)
    (locEnergyMin 1 1 (planckLength 1 (horizonNewtonConstant 1 1) 1 / 2))
    1 0 1 one_pos one_pos one_pos (by linarith) one_pos le_rfl le_rfl hSub
  linarith [hW.2.1]''',
        '''intro hbar η_S c Δx E c_UV c_KR γ _ _ _ _ _ _ _ _
  exact (le_refl c_UV)''',
        r'type mismatch',
    ),
    'subcritical_kr_phase_wall': (
        '''∀ (β c_act C_kr c_m0 C_m c_KR τ : ℝ),
          0 < c_act → β < criticalBetaKR c_act → 0 < c_KR →
          ∀ n : ℕ, c_KR * krToManifoldRatio β c_act C_kr c_m0 C_m n ≤ τ''',
        '''intro h
  have hBeta : (0 : ℝ) < criticalBetaKR 1 := criticalBetaKR_pos one_pos
  obtain ⟨_, ⟨N, hN⟩⟩ := subcritical_kr_phase_destroys_coarse_window 0 1 0 0 0 1 1 one_pos hBeta one_pos
  have hGt := hN N le_rfl
  have hLe := h 0 1 0 0 0 1 1 one_pos hBeta one_pos N
  linarith''',
        '''intro β c_act C_kr c_m0 C_m c_KR τ _ _ _ n
  exact (le_refl τ)''',
        r'type mismatch',
    ),
    'finite_window_certification_wall': (
        '''∃ cert : (ℕ → ℝ) → Prop,
          Closed (WindowDefectLogAgree 0) cert ∧
          ((∀ s, EternalEffectiveWindowLog 1 s → cert s) ∧
           (∀ s, cert s → EternalEffectiveWindowLog 1 s))''',
        '''rintro ⟨cert, hClosed, hBoth⟩
  exact finite_window_defect_logs_never_certify_eternal_effective_law 0 1 zero_le_one cert hClosed hBoth''',
        '''refine ⟨EternalEffectiveWindowLog 1, ?_, ?_⟩
  · intro x hx y _; exact hx
  · exact ⟨fun _ h => h, fun _ h => h⟩''',
        r'type mismatch',
    ),
    'evaluative_independence_wall': (
        '''∀ cfg (sig : Unit → Nat → Unit → Prop),
          ApproxHSMIEffectiveQNECLaw cfg → Becoming.Unrestricted sig''',
        '''exact (approx_hsmi_evaluative_non_entails () ()).1''',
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
            rejects(lambda t=token: scan(suffix=f'\n-- /-\n{t} /- -/\n-- -/\n'), f'forbidden source: {token}')

    def imports() -> None:
        for injected, bad_root in (
            ('import UniversalKernel', 'UniversalKernel'),
            ('public\nimport /- x -/ all\nUniversalKernel.X', 'UniversalKernel'),
            ('meta import «UniversalKernel»', 'UniversalKernel'),
            ('import CausalMetricEquivalence', 'CausalMetricEquivalence'),
            ('import CFP9DiscreteGaugeGravity', 'CFP9DiscreteGaugeGravity'),
        ):
            rejects(lambda inj=injected: scan(prefix=inj + '\n'), f'forbidden import: {bad_root}')
        rejects(lambda: scan(prefix='import ScaleRenormalization\n'),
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
            'row': 'CFP15', 'package': check.PACKAGE, 'bridge_module': check.PACKAGE,
            'scope': check.SCOPE,
            'status': 'passed', 'toolchain': 'leanprover/lean4:v4.30.0-rc2',
            'allowed_axioms': sorted(check.STANDARD), 'headline_contracts_verified': True,
            'headline_contract_count': sum(len(v) for v in check.EXPECTED.values()),
            'frozen_paths_checked_untouched': True, 'tampers_checked': True,
            'upstream_cache': {'mode': 'probe'},
            'frozen': {'main': 'abc123', 'head': 'def456', 'diff_merge_base': [], 'status': []},
            'checker_files': checker_present,
            'source_paths': {mod: (check.HERE / check.relative(mod)).relative_to(check.LEAN_ROOT).as_posix()
                             for mod in fake_modules},
            'source_sha256': {mod: entry['sha256'] for mod, entry in fake_modules.items()},
            'counts': {'theorem': 30, 'def': 20, 'type': 8},
            'modules': fake_modules,
            'tests': dict.fromkeys(check.MANDATORY_TAMPERS, 'passed'),
        }
        probe = build / 'check-only-receipt.json'
        probe.write_text(json.dumps(sample), encoding='utf-8')
        check.verify_existing_receipt(probe, sample, skip_tampers=False)
        # Moving main/head post-commit must NOT trigger drift in --check-only.
        moved_refs = {**sample, 'frozen': {**sample['frozen'], 'main': 'newmain', 'head': 'newhead'}}
        probe.write_text(json.dumps(moved_refs), encoding='utf-8')
        check.verify_existing_receipt(probe, sample, skip_tampers=False)
        for drift_key, drift_val in (('counts', {**sample['counts'], 'theorem': 0}),
                                     ('headline_contract_count', -1),
                                     ('upstream_cache', {'mode': 'drifted'}),
                                     ('frozen', {**sample['frozen'], 'status': ['M dirty']})):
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
    return results


def run_tests(build: Path, context, modules: dict) -> dict[str, str]:
    base = (check.HERE / check.relative(check.PACKAGE)).read_text(encoding='utf-8')
    results = run_static_controls(build, base)

    def write_driver(name: str, body: str) -> Path:
        driver = build / name
        driver.write_text(body, encoding='utf-8')
        return driver

    def audit_probe(source: str, expected: str) -> None:
        module = 'AuditProbe'
        path = write_driver(f'{module}.lean', source)
        check.clean(check.lean(context, build, '-o', path.with_suffix('.olean'), path))
        entry = {'header_imports': [], 'authored': {}, 'other_constants': {}, 'expected_theorems': []}
        rejects(lambda: check.audit_environment(build, context, {module: entry}, {module: {}}), expected)

    def unused_warning() -> None:
        probe = write_driver('Unused.lean', 'theorem unusedProbe (n : Nat) : True := trivial\n')
        rejects(lambda: check.clean(check.lean(context, build, probe)), 'unused variable')

    def unreferenced_axiom() -> None:
        probe = write_driver('UnrefAx.lean', 'axiom unref : False\ntheorem ok : True := trivial\n')
        audit = write_driver('UnrefAudit.lean',
                             'import Lean\nimport UnrefAx\nopen Lean Elab Command in\n'
                             '#eval show CommandElabM Unit from do\n'
                             '  let env ← getEnv\n'
                             '  let some idx := env.getModuleIdx? `UnrefAx | throwError "missing"\n'
                             '  let some data := env.header.moduleData[idx.toNat]? | throwError "missing"\n'
                             '  for name in data.constNames do\n'
                             '    if (env.find? name).map (· matches .axiomInfo _) |>.getD false then\n'
                             '      throwError "forbidden constant kind: {name}"\n')
        check.clean(check.lean(context, build, '-o', build / 'UnrefAx.olean', probe))
        rejects(lambda: check.clean(check.lean(context, build, audit)), 'forbidden constant kind')

    def unused_premise() -> None:
        audit_probe('theorem ignored (_h : False) : True := trivial\n', 'unused theorem premise: ignored')

    def attribute_check() -> None:
        audit_probe('@[extern "untrusted"] def badFlag : Nat := 0\n', 'forbidden constant flags: badFlag')

    def extern_check() -> None:
        audit_probe('def lateFlag : Nat := 0\nattribute [extern "f"] lateFlag\n',
                    'forbidden constant flags: lateFlag')

    def implemented_by_check() -> None:
        audit_probe('def fast : Nat := 1\n@[implemented_by fast] def slow : Nat := 0\n',
                    'forbidden constant flags: slow')

    def unsafe_check() -> None:
        audit_probe('unsafe def risky : Nat := 0\n', 'forbidden constant flags: risky')

    def headline_drift() -> None:
        contracts = write_driver('BadContracts.lean', 'import ApproxHSMIAndEffectiveQNEC\nexample : True := trivial\n')
        rejects(lambda: check.verify_contracts(build, context, contracts, ['ApproxHSMIAndEffectiveQNEC.approxHSMIEffectiveQNECLaw_holds']),
                'direct theorem reference')

    def positive_control() -> None:
        check.require(set(modules) == set(check.EXPECTED), 'missing audited module')
        for mod, entry in modules.items():
            check.require(entry['sha256'] == check.digest(check.HERE / check.relative(mod)),
                          f'stale snapshot: {mod}')
        check.check_frozen(check.frozen_evidence())

    extra_cases = {
        'unused_variable_warning': unused_warning,
        'unreferenced_axiom_leak': unreferenced_axiom,
        'unused_kernel_premise': unused_premise,
        'environment_attribute': attribute_check,
        'environment_extern': extern_check,
        'environment_implemented_by': implemented_by_check,
        'environment_unsafe': unsafe_check,
        'headline_type_drift': headline_drift,
        'positive_control': positive_control,
    }
    for name, fixture in WALLS.items():
        extra_cases[name] = lambda fx=fixture: semantic_wall(context, build, fx)

    check.require(set(extra_cases) == check.PHASE2_EXTRA_TAMPERS | check.SEMANTIC_WALL_TAMPERS,
                  'Phase-2 tamper coverage mismatch')
    for name, case in extra_cases.items():
        try:
            case()
            results[name] = 'passed'
        except (RuntimeError, ValueError, OSError) as error:
            results[name] = str(error)
    return results


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--static-only', action='store_true',
                        help='Phase-1 zero-Lean static tamper suite only.')
    args = parser.parse_args()
    if args.static_only:
        base = (check.HERE / check.relative(check.PACKAGE)).read_text(encoding='utf-8')
        with tempfile.TemporaryDirectory(prefix='cfp14-tamper-static-') as temp:
            results = run_static_controls(Path(temp), base)
        check.validate_tamper_results(results, check.STATIC_TAMPERS)
        print(json.dumps(results, indent=2))
        return 0

    with tempfile.TemporaryDirectory(prefix='cfp14-tamper-') as temp:
        build = Path(temp)
        context = check.lean_context(build, jobs=1)
        modules, context, _ = check.compile_and_audit(build, context)
        results = run_tests(build, context, modules)
    check.validate_tamper_results(results, check.MANDATORY_TAMPERS)
    print(json.dumps(results, indent=2))
    return 0


if __name__ == '__main__':
    if not sys.flags.optimize or not sys.flags.dont_write_bytecode:
        os.execv(sys.executable, [sys.executable, '-B', '-O', *sys.argv])
    raise SystemExit(main())
