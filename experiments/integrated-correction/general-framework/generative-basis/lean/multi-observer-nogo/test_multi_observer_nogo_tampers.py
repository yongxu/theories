#!/usr/bin/env python3
"""Run controls on fresh CFP4 artifacts. An unrelated Lean failure is not a passing control."""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import sys
import tempfile

sys.dont_write_bytecode = True
import check_multi_observer_nogo as check

PRELUDE = '''import MultiObserverNoGo
open MultiObserverNoGo OperationalSpace OperationalSpace.Models.QuantumL3
open QuantumOperatorLayer QuantumMultiBody CausalFlowPhysics CausalSpaceProjection InevitableLaws
open scoped Matrix Kronecker BigOperators
'''
WALLS = {
    'lf_strictly_weaker_than_bell_wall': (
        '''∀ m : ThreeSettingOneFriendModel,
          m.corr 1 1 + m.corr 1 2 + m.corr 2 1 - m.corr 2 2 ≤ 2''',
        '''intro hle
  have h4 := lf_strictly_weaker_than_bell.1
  have h2 := hle prBoxThreeSettingLF
  linarith''',
        '''intro m
  linarith [lf_strictly_weaker_than_bell.2]''',
        r'(?:type mismatch|unsolved goals|linarith failed)'),
    'one_sided_decoherence_wall': (
        '''2 < twoFriendQuantumCHSH czFamily (DensityState.maxMixed (Fin 2))
          isolatedBathFamily isolatedBathState''',
        '''have h0 : decoherenceFactor czFamily (DensityState.maxMixed (Fin 2)) 0 1 = 0 :=
    czFamily_orthogonal_on_maxMixed 0 1 (by decide)
  have hkill := (twoFriend_one_sided_full_decoherence_kills_lf
    czFamily czFamily_isUnitary (DensityState.maxMixed (Fin 2))
    isolatedBathFamily isolatedBathFamily_isUnitary isolatedBathState h0).2
  intro hgt
  have habs := lt_of_lt_of_le hgt (le_abs_self _)
  linarith''',
        '''unfold BadClaim
  linarith [twoFriend_isolated_violates_lf.2]''',
        r'linarith failed'),
    'biased_bath_1f_2f_split_wall': (
        '''let ω := UmegakiDPI.biasedQubitDiag (3 / 4) (by norm_num) (by norm_num)
          2 < twoFriendQuantumCHSH czFamily ω czFamily ω''',
        '''intro hgt
  unfold BadClaim at hgt
  dsimp only at hgt
  have hlt := biased_bath_separates_oneFriend_and_twoFriend.2.2.2
  linarith''',
        '''unfold BadClaim
  dsimp only
  linarith [biased_bath_separates_oneFriend_and_twoFriend.2.1]''',
        r'linarith failed'),
    'fr_consistency_escape_wall': (
        '''∀ (certain : FRAgent → FRClaim → Prop),
          FRQuantumSoundness certain → FRSingleOutcome certain → FRConsistency certain''',
        '''intro hcons
  exact fr_perspectival_model_satisfies_Q_and_S.2.2.2.2
    (hcons perspectivalCertain fr_perspectival_model_satisfies_Q_and_S.2.2.1
      fr_perspectival_model_satisfies_Q_and_S.2.2.2.1)''',
        '''intro certain hQ hS
  exact ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩''',
        r'type mismatch.*(?:certain|FRConsistency)'),
    'macroscopic_collapse_firewall1_wall': (
        '''∀ (eta : Nat → ℝ) (N : Nat),
          MicroscopicFriendViolationLaw eta N → (2 ≤ N → MacroscopicCoherencePreserved eta N)''',
        'exact multi_observer_firewall1_macroscopic_wall.2',
        '''intro eta N hMicro _
  exact hMicro''',
        r'type mismatch.*(?:MacroscopicCoherencePreserved|MicroscopicFriendViolationLaw)'),
    'evaluative_independence_wall': (
        '''∀ d (sig : Unit → Nat → Unit → Prop), MultiObserverLaw d → Becoming.Unrestricted sig''',
        'exact (multi_observer_firewall2_not_entails () ()).1',
        '''intro d sig law
  exact law.isolatedOneFriendViolates''',
        r'type mismatch.*Unrestricted'),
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
    base = (build / 'MultiObserverNoGo.lean').read_text(encoding='utf-8')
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
        passed.pop('lf_strictly_weaker_than_bell_wall')
        rejects(lambda: check.validate_tamper_results(passed), 'tamper name mismatch')
        rejects(lambda: check.validate_tamper_results({**passed, 'renamed': 'passed'}), 'tamper name mismatch')
        rejects(lambda: check.validate_tamper_results({**passed, 'lf_strictly_weaker_than_bell_wall': 'skipped'}),
                'failed tamper controls')

    def check_only_mismatch():
        counts = {kind: sum(mod['authored_' + kind + '_count'] for mod in modules.values())
                  for kind in ('theorem', 'def', 'type')}
        sample = {
            'row': 'CFP4', 'package': check.PACKAGE, 'bridge_module': check.PACKAGE,
            'scope': check.SCOPE,
            'status': 'passed', 'toolchain': 'leanprover/lean4:v4.30.0-rc2',
            'allowed_axioms': sorted(check.STANDARD), 'headline_contracts_verified': True,
            'frozen_paths_checked_untouched': True, 'tampers_checked': True,
            'checker_files': {name: check.digest(check.HERE / name) for name in check.CHECKER_FILES},
            'source_paths': {mod: (check.HERE / check.relative(mod)).relative_to(check.LEAN_ROOT).as_posix()
                             for mod in modules},
            'source_sha256': {mod: entry['sha256'] for mod, entry in modules.items()},
            'counts': counts,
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
    with tempfile.TemporaryDirectory(prefix='cfp4-controls-') as directory:
        build = Path(directory)
        context = check.lean_context(build)
        results = run_tests(build, context, check.compile_and_audit(build, context))
    print(json.dumps(results))
    check.validate_tamper_results(results)
