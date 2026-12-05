#!/usr/bin/env python3
"""Run mandatory tamper controls on fresh CFP5 artifacts. An unrelated Lean failure is not a passing control."""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import sys
import tempfile

sys.dont_write_bytecode = True
import check_quantum_uniqueness as check

PRELUDE = '''import QuantumUniqueness
open QuantumUniqueness OperationalSpace OperationalSpace.Models.ClassicalL2
open OperationalSpace.Models.QuantumL3 FrontierB.PostQuantumUniversality
open QuantumOperatorLayer QuantumMultiBody CausalFlowPhysics InevitableLaws
open Becoming.Kernel.Modal ProjectionAudit
open scoped Matrix Kronecker BigOperators
'''

WALLS = {
    'pr_box_ic_wall': (
        'SatisfiesDepolarizedVanDamIC prBoxTable',
        'exact prBox_violates_depolarized_ic_at_depth_one',
        'exact depolarized_ic_implies_chsh_le_tsirelson prBoxTable',
        r'type mismatch',
    ),
    'pr_box_lo2_wall': (
        '∀ L : List (LOEvent 4), PairwiseLO L → (L.map prBoxEventProb2).sum ≤ 1',
        '''intro hLO2
  obtain ⟨L, hL, hgt⟩ := prBox_two_copies_violates_lo2
  linarith [hLO2 L hL]''',
        'exact prBox_satisfies_lo1',
        r'type mismatch',
    ),
    'pr_box_entropy_wall': (
        'Nonempty ConsistentCausalEntropyOnPRBox',
        'exact no_consistent_causal_entropy_on_prBox',
        'exact classical_single_bit_entropy_witness',
        r'type mismatch',
    ),
    'boxworld_reversible_entangling_wall': (
        '∃ (T : RevAuto gbitBipBaseNormSpace) (a b c d : Bool), '
        'T.fwd.applyState (gbitBipartiteComposite.prodState (gbitVertex a b) (gbitVertex c d)) = prBoxState',
        '''rintro ⟨T, a, b, c, d, hEq⟩
  exact gbitBip_no_reversible_entangling_gate T a b c d hEq''',
        'exact quantum_has_reversible_entangling_gate',
        r'type mismatch',
    ),
    'bloch_ball_dim4_epr_wall': (
        'IsSelfDualAnsatzEPRCandidate 4 (ballEPRMat 4 (1 : Matrix (Fin 4) (Fin 4) ℝ))',
        '''intro hCand
  have hD := selfDual_ansatz_epr_candidate_forces_D_eq_three hCand
  omega''',
        'exact ballEPRMat_D3_is_selfDual_ansatz_candidate',
        r'type mismatch',
    ),
    'uniqueness_law_dim4_wall': (
        '∃ sys : QuantumUniquenessSystem, QuantumUniquenessLaw sys ∧ sys.ballDim = 4',
        '''rintro ⟨sys, hLaw, hDim⟩
  exact quantumUniquenessLaw_forbids_dim_four sys hLaw hDim''',
        'exact ⟨quantumUniquenessSystemWitness, quantumUniquenessLaw_inhabited, rfl⟩',
        r'type mismatch|equality proof',
    ),
    'almost_quantum_static_separation_wall': (
        '∀ p tag, staticLawWithModelTag p tag → tag = true',
        'exact almost_quantum_lo_boundary_firewall',
        '''intro p tag h
  exact h''',
        r'type mismatch',
    ),
    'evaluative_independence_wall': (
        '∀ d (sig : Unit → Nat → Unit → Prop), QuantumUniquenessLaw d → Becoming.Unrestricted sig',
        'exact (quantum_uniqueness_firewall_not_entails () ()).1',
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
    check.require(proc.returncode == 1 and not proc.stderr,
                  f'unexpected Lean exit: {proc.returncode}: {proc.stderr}')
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


def run_tests(build: Path, context, modules: dict) -> dict:
    base = (build / 'QuantumUniqueness.lean').read_text(encoding='utf-8')
    mutation = build / 'Mutation.lean'

    def scan(prefix='', suffix=''):
        mutation.write_text(prefix + base + suffix, encoding='utf-8')
        return check.scan_source(mutation)

    def lexical():
        scan(suffix='\n/- outer /- nested -/ axiom -/\ndef quiet := "sorry -- /- \\""\n')
        for token in ('sorry', 'axiom'):
            rejects(lambda tok=token: scan(suffix=f'\n-- /-\n{tok} /- -/\n-- -/\n'), f'forbidden source: {token}')

    def imports():
        for injected in ('import UniversalKernel', 'public\nimport /- x -/ all\nUniversalKernel.X',
                         'meta import «UniversalKernel»'):
            rejects(lambda inj=injected: scan(prefix=inj + '\n'), 'forbidden import: UniversalKernel')

    def hygiene():
        for term in ('admit', 'unsafe', '@[inline, implemented_by bad]', '@[ extern "f" ]', 'native_decide',
                     'skipKernelTC', 'opaque', 'partial', 'lemma', 'private', 'class', 'instance',
                     'noncomputable instance', '@[simp] private', 'set_option warningAsError false'):
            rejects(lambda t=term: scan(suffix='\n' + t + '\n'), 'forbidden source')
        rejects(lambda: scan(suffix='\ntheorem surplus (n : Nat) (_h : n = n) : True := trivial\n'),
                'underscore hypothesis')

    def warning():
        mutation.write_text(base + '\ndef warnProbe (unusedArgument : Nat) : Nat := 0\n', encoding='utf-8')
        lean_rejects(context, build, mutation, base.count('\n') + 1, r'unused variable.*unusedArgument')

    def audit_probe(source: str, expected: str) -> None:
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
        check.verify_contracts(build, context, contract, [name], expected_bundles=frozenset())
        compile_subject('True := trivial')
        rejects(lambda: check.verify_contracts(build, context, contract, [name], expected_bundles=frozenset()),
                'Type mismatch')

    def bundle_field_drop():
        subject = build / 'BundleFixture.lean'
        contract = build / 'BundleContract.lean'
        contract.write_text(
            'import BundleFixture\n'
            'example : ∀ (x : Nat), SampleBundle x → (x = x) ∧ (0 ≤ x) := fun _ h => ⟨h.a, h.b⟩\n',
            encoding='utf-8',
        )
        subject.write_text(
            'structure SampleBundle (x : Nat) : Prop where\n  a : x = x\n  b : 0 ≤ x\n',
            encoding='utf-8',
        )
        check.clean(check.lean(context, build, '-o', subject.with_suffix('.olean'), subject))
        check.verify_contracts(build, context, contract, [], expected_bundles=frozenset({'SampleBundle'}))
        subject.write_text('structure SampleBundle (x : Nat) : Prop where\n  a : x = x\n', encoding='utf-8')
        check.clean(check.lean(context, build, '-o', subject.with_suffix('.olean'), subject))
        rejects(
            lambda: check.verify_contracts(build, context, contract, [], expected_bundles=frozenset({'SampleBundle'})),
            'Invalid field',
        )

    def frozen_paper_guard():
        ev = check.frozen_evidence()
        check.require((check.REPO_ROOT / 'papers/CATALOG.json').exists(), 'REPO_ROOT missing papers/CATALOG.json')
        check.require((check.REPO_ROOT / 'papers/README.md').exists(), 'REPO_ROOT missing papers/README.md')
        check.require((check.LEAN_ROOT / 'frontier-b/FrontierB/PostQuantumUniversality.lean').exists(),
                      'missing FrontierB/PostQuantumUniversality.lean')
        check.check_frozen(ev)
        rejects(lambda: check.check_frozen({**ev, 'diff_merge_base': ['papers/CATALOG.json']}),
                'branch edits or dirty frozen paths: [\'papers/CATALOG.json\']')
        rejects(lambda: check.check_frozen({**ev, 'status': [' M papers/README.md']}),
                'branch edits or dirty frozen paths')
        rejects(lambda: check.verify_tracked_paths(check.REPO_ROOT, ('papers/DOES_NOT_EXIST.json',)),
                'matches zero tracked files')

    def receipt_names():
        passed = dict.fromkeys(check.MANDATORY_TAMPERS, 'passed')
        check.validate_tamper_results(passed)
        passed.pop('pr_box_ic_wall')
        rejects(lambda: check.validate_tamper_results(passed), 'tamper name mismatch')
        rejects(lambda: check.validate_tamper_results({**passed, 'renamed': 'passed'}), 'tamper name mismatch')
        rejects(lambda: check.validate_tamper_results({**passed, 'pr_box_ic_wall': 'skipped'}),
                'failed tamper controls')

    def check_only_mismatch():
        gates_ok = {
            'scanned_theorems': 220,
            'gate2_underscore_premises': 0,
            'gate3a_empty_firewall2': 0,
            'gate3b_tuple_conjunctions': 0,
            'gate3b_prop_bundle_violations': 0,
            'gate3b_law_trivial_field_violations': 0,
            'gate4_scope_valid': True,
        }
        frozen_ok = check.frozen_evidence()
        sample = {
            'row': 'CFP5', 'package': check.PACKAGE, 'bridge_module': check.PACKAGE,
            'status': 'passed', 'python_optimize': True,
            'toolchain': (check.LEAN_ROOT / 'lean-toolchain').read_text(encoding='utf-8').strip(),
            'allowed_axioms': sorted(check.STANDARD),
            'zero_axiom_theorems': list(check.ZERO_AXIOM_THEOREMS),
            'headline_contracts_verified': True,
            'headline_contract_count': sum(len(v) for v in check.EXPECTED.values()),
            'projection_contract_count': len(check.EXPECTED_PROJECTION_BUNDLES),
            'frozen_paths_checked_untouched': True, 'tampers_checked': True,
            'checker_files': {name: check.digest(check.HERE / name) for name in check.CHECKER_FILES},
            'source_paths': {mod: (check.HERE / check.relative(mod)).relative_to(check.LEAN_ROOT).as_posix()
                             for mod in modules},
            'source_sha256': {mod: entry['sha256'] for mod, entry in modules.items()},
            'counts': {kind: sum(mod['authored_' + kind + '_count'] for mod in modules.values())
                       for kind in ('theorem', 'def', 'type')},
            'modules': modules,
            'anti_drift_gates': gates_ok,
            'frozen': frozen_ok,
            'scope': check.SCOPE,
            'tests': dict.fromkeys(check.MANDATORY_TAMPERS, 'passed'),
        }
        probe = build / 'check-only-receipt.json'
        probe.write_text(json.dumps(sample), encoding='utf-8')
        check.verify_existing_receipt(probe, sample, skip_tampers=False)
        for field, mutated in (
            ('python_optimize', False),
            ('counts', {**sample['counts'], 'theorem': 0}),
            ('anti_drift_gates', {**gates_ok, 'gate3b_prop_bundle_violations': 1}),
            ('headline_contract_count', 0),
            ('projection_contract_count', 0),
            ('zero_axiom_theorems', []),
        ):
            probe.write_text(json.dumps({**sample, field: mutated}), encoding='utf-8')
            rejects(lambda: check.verify_existing_receipt(probe, sample, skip_tampers=False),
                    f'--check-only receipt drift on {field}')
        for ffield, fmutated in (
            ('status', [' M lakefile.toml']),
            ('diff_main_tip', ['lakefile.toml']),
            ('frozen_lean_paths', []),
            ('frozen_repo_paths', []),
        ):
            probe.write_text(json.dumps({**sample, 'frozen': {**frozen_ok, ffield: fmutated}}),
                             encoding='utf-8')
            rejects(lambda: check.verify_existing_receipt(probe, sample, skip_tampers=False),
                    f'--check-only receipt drift on frozen.{ffield}')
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

    def gate3a_empty_firewall2():
        bad_src = 'namespace FW\ntheorem bad_firewall (n : Nat) (b : Bool) : ¬ (n + 1 = 0 ∧ b = true) := by omega\nend FW\n'
        rejects(lambda: check.check_anti_drift_gates([('FW.lean', bad_src)], check.SCOPE),
                'Gate 3a violation')

    def gate3b_tuple_conjunction():
        bad_src = (
            'namespace Conj\n'
            'theorem bad_master (a b c d : Prop) (ha : a) (hb : b) (hc : c) (hd : d) :\n'
            '    a ∧ b ∧ c ∧ d :=\n'
            '  ⟨ha, hb, hc, hd⟩\n'
            'end Conj\n'
        )
        rejects(lambda: check.check_anti_drift_gates([('Conj.lean', bad_src)], check.SCOPE),
                'Gate 3b violation')

    def gate3b_prop_bundle_without_param():
        bad_src = (
            'namespace Bundle\n'
            'structure FakeWitness : Prop where\n'
            '  a : Nat = Nat\n'
            '  b : True\n'
            '  c : True\n'
            '  d : True\n'
            'end Bundle\n'
        )
        rejects(lambda: check.check_anti_drift_gates([('Bundle.lean', bad_src)], check.SCOPE),
                'Gate 3b violation')

    def gate3b_law_trivial_field():
        bad_src = (
            'namespace FakeLawNS\n'
            'structure FakeLaw (sys : QuantumUniquenessSystem) : Prop where\n'
            '  universalPadding : sys.ballDim = sys.ballDim := rfl\n'
            'end FakeLawNS\n'
        )
        rejects(lambda: check.check_anti_drift_gates([('FakeLaw.lean', bad_src)], check.SCOPE),
                'Gate 3b violation')

    def theorem_span(src: str, thm_name: str) -> tuple[int, int]:
        lines = src.splitlines()
        thm_line = next(
            i for i, ln in enumerate(lines, start=1)
            if re.match(rf'^theorem\s+{re.escape(thm_name)}\b', ln)
        )
        decl_re = re.compile(
            r'^(?:noncomputable\s+)?(?:theorem|def|abbrev|structure|inductive|end|section|namespace)\b'
        )
        next_decl_line = next(
            (i for i in range(thm_line + 1, len(lines) + 1) if decl_re.match(lines[i - 1])),
            len(lines) + 1,
        )
        return thm_line, next_decl_line

    def assert_mutation_fails_at(mut_path: Path, spans: list[tuple[int, int]], label: str) -> None:
        proc = check.lean(context, build, '--json', mut_path)
        check.require(proc.returncode == 1, f'mutated {label} unexpectedly compiled!')
        diags = [json.loads(line) for line in proc.stdout.splitlines()]
        errs = [m for m in diags if m['severity'] == 'error']
        min_line = min(lo for lo, _ in spans)
        check.require(
            bool(errs)
            and all(Path(m['fileName']).name == mut_path.name and m['pos']['line'] >= min_line for m in errs)
            and all(any(lo <= m['pos']['line'] < hi for m in errs) for lo, hi in spans),
            f'unexpected Lean error location on mutated {label}: {errs}',
        )

    def def_mutation_prbox_uniform():
        orig = (build / 'QuantumUniqueness' / 'InformationCausality.lean').read_text(encoding='utf-8')
        target = (
            'noncomputable def prBoxTable : NSBox where\n'
            '  p a b x y := if Bool.xor a b = (x && y) then 1 / 2 else 0\n'
            '  nonneg a b x y := by\n'
            '    split_ifs <;> norm_num\n'
            '  norm_one x y := by\n'
            '    cases x <;> cases y <;> (simp; try norm_num)\n'
            '  no_sig_A a x y₁ y₂ := by\n'
            '    cases a <;> cases x <;> cases y₁ <;> cases y₂ <;> simp\n'
            '  no_sig_B b x₁ x₂ y := by\n'
            '    cases b <;> cases x₁ <;> cases x₂ <;> cases y <;> simp'
        )
        replacement = (
            'noncomputable def prBoxTable : NSBox where\n'
            '  p _ _ _ _ := 1 / 4\n'
            '  nonneg _ _ _ _ := by norm_num\n'
            '  norm_one _ _ := by simp; norm_num\n'
            '  no_sig_A _ _ _ _ := by simp\n'
            '  no_sig_B _ _ _ _ := by simp'
        )
        check.require(target in orig, 'prBoxTable target pattern not found for def mutation')
        mutated = orig.replace(target, replacement, 1)
        spans = [theorem_span(mutated, 'prBoxTable_chsh_eq_four')]
        mut_path = build / 'MutatedIC.lean'
        mut_path.write_text(mutated, encoding='utf-8')
        assert_mutation_fails_at(mut_path, spans, 'prBoxTable')

    def def_mutation_ballepr_zero():
        orig = (build / 'QuantumUniqueness' / 'BlochBallUniqueness.lean').read_text(encoding='utf-8')
        target = (
            'def ballEPRMat (D : ℕ) (O : Matrix (Fin D) (Fin D) ℝ) : BallBip D :=\n'
            '  fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun a => Fin.cases 0 (fun b => O a b) j) i'
        )
        replacement = (
            'def ballEPRMat (D : ℕ) (_ : Matrix (Fin D) (Fin D) ℝ) : BallBip D :=\n'
            '  fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun _ => Fin.cases 0 (fun _ => 0) j) i'
        )
        check.require(target in orig, 'ballEPRMat target pattern not found for def mutation')
        mutated = orig.replace(target, replacement, 1)
        spans = [
            theorem_span(mutated, 'ballEPRMat_prod_bounds'),
            theorem_span(mutated, 'ballEPRMat_self_pairing'),
        ]
        mut_path = build / 'MutatedBloch.lean'
        mut_path.write_text(mutated, encoding='utf-8')
        assert_mutation_fails_at(mut_path, spans, 'ballEPRMat')

    def positive():
        check.require(set(modules) == set(check.EXPECTED), 'missing audited module')
        for mod, entry in modules.items():
            check.require(entry['sha256'] == check.digest(check.HERE / check.relative(mod)), f'stale snapshot: {mod}')
        for thm in check.ZERO_AXIOM_THEOREMS:
            found_axs = None
            for entry in modules.values():
                if thm in entry['authored']:
                    found_axs = entry['authored'][thm]['axioms']
                    break
            check.require(found_axs == [], f'expected 0-axiom theorem {thm}, got {found_axs}')
        check.check_frozen(check.frozen_evidence())

    cases = {
        'lexical_injection': lexical,
        'forbidden_imports': imports,
        'source_hygiene': hygiene,
        **{name: (lambda f=fixture: semantic_wall(context, build, f)) for name, fixture in WALLS.items()},
        'unused_variable_warning': warning,
        'unreferenced_axiom_leak': axiom_leak,
        'unused_kernel_premise': lambda: audit_probe('theorem ignored (_h : False) : True := trivial\n',
                                                     'unused theorem premise: ignored'),
        'environment_attribute': lambda: audit_probe('@[extern "untrusted"] def badFlag : Nat := 0\n',
                                                     'forbidden constant flags: badFlag'),
        'environment_extern': lambda: audit_probe('def lateFlag : Nat := 0\nattribute [extern "f"] lateFlag\n',
                                                  'forbidden constant flags: lateFlag'),
        'environment_implemented_by': lambda: audit_probe(
            'def fast : Nat := 1\n@[implemented_by fast] def slow : Nat := 0\n',
            'forbidden constant flags: slow',
        ),
        'environment_unsafe': lambda: audit_probe('unsafe def risky : Nat := 0\n', 'forbidden constant flags: risky'),
        'char_literal_positive_control': char_literals,
        'headline_type_drift': headline_drift,
        'bundle_field_drop': bundle_field_drop,
        'frozen_paper_catalog_guard': frozen_paper_guard,
        'missing_or_renamed_tamper_receipt': receipt_names,
        'check_only_receipt_mismatch': check_only_mismatch,
        'gate3a_empty_firewall2_rejected': gate3a_empty_firewall2,
        'gate3b_tuple_conjunction_rejected': gate3b_tuple_conjunction,
        'gate3b_prop_bundle_without_param_rejected': gate3b_prop_bundle_without_param,
        'gate3b_law_trivial_field_rejected': gate3b_law_trivial_field,
        'def_mutation_prbox_uniform': def_mutation_prbox_uniform,
        'def_mutation_ballepr_zero': def_mutation_ballepr_zero,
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
    with tempfile.TemporaryDirectory(prefix='cfp5-controls-') as directory:
        build = Path(directory)
        context = check.lean_context(build, jobs=1)
        modules, _ = check.compile_and_audit(build, context)
        results = run_tests(build, context, modules)
    print(json.dumps(results))
    check.validate_tamper_results(results)
