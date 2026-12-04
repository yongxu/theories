#!/usr/bin/env python3
"""Run controls on fresh CB4 artifacts. An unrelated Lean failure is not a passing control."""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import sys
import tempfile

sys.dont_write_bytecode = True
import check_compositional_depth as check

PRELUDE = """import CompositionalDepth
open CompositionalDepth
"""
WALLS = {
    'empty_b_degenerate_kw': (
        """SolvesKWList (allWords 1) [] (.leaf ⟨0, by decide⟩) →
          ∃ φ : DeMorganFormula 1, Separates φ (allWords 1) [] ∧ φ.depth = 0""",
        'exact fun lift => empty_B_counterexample.2 (lift empty_B_counterexample.1)',
        """intro solves
  refine ⟨.var ⟨0, by decide⟩, ?_, rfl⟩
  assumption""", r'assumption.*Separates'),
    'unbalanced_khrapchenko_skew': (
        """let f := parity 2
          let g := andTwo
          let X := onesList (composeFn f g)
          let Y := zerosList (composeFn f g)
          let A := onesList f
          let B := zerosList f
          let G := onesList g
          let H := zerosList g
          (crossEdges A B * crossEdges G H)^2 * (X.length*Y.length) ≤
            (crossEdges X Y)^2 * (A.length*B.length*(G.length*H.length))""",
        'exact (unbalanced_xor_and_khrap_gap.2.2.2).not_ge',
        'exact le_of_eq (by rfl)', r'rfl.*(?:crossEdges|equality)'),
    'cross_block_correlation_wall': (
        """ProbabilityCore.klDiv Finset.univ conditionedBlocks
          (fun z => leftBlockMarginal z.1 * rightBlockMarginal z.2) = 0""",
        """intro zero
  have wall := krw_cross_block_correlation_wall.2.2.2.2.2
  exact wall.2.ne' (wall.1.symm.trans zero)""",
        """unfold BadClaim
  rw [krw_cross_block_correlation_wall.2.2.2.2.2.1]""", r'unsolved goals.*log 2 = 0'),
    'monotone_bijection_owp_wall': (
        """∃ (n : Nat) (F : (Fin n → Bool) → (Fin n → Bool)),
          Function.Bijective F ∧ (∀ i, IsMonotoneBool (fun x => F x i)) ∧
            ¬ ∃ σ : Equiv.Perm (Fin n), ∀ x i, F x (σ i) = x i""",
        """rintro ⟨n, F, bij, mono, hard⟩
  obtain ⟨σ, perm, _, _⟩ := monotone_bijection_is_coord_perm bij mono
  exact hard ⟨σ.symm, fun x i => by simp [perm]⟩""",
        """refine ⟨1, id, Function.bijective_id, fun i _ _ h => h i, ?_⟩
  assumption""", r'assumption.*¬∃ σ.*id x \(σ i\) = x i'),
    'natural_proofs_prf_wall': (
        """∀ world : BoolFn 2 → Prop, NaturalLowerBound (fun _ => True) 1 world""",
        'exact fun allWorlds => (natural_proofs_witness_pair 2).2.2 (allWorlds _)',
        """intro world
  exact (natural_proofs_witness_pair 2).1""", r'type mismatch.*NaturalLowerBound.*world'),
    'evaluative_independence': (
        """∀ d (sig : Unit → Nat → Unit → Prop), CompositionalDepthLaw d → Becoming.Unrestricted sig""",
        'exact (compositional_depth_firewall_not_entails () ()).1',
        """intro d sig law
  exact law""", r'type mismatch.*Unrestricted'),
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


def semantic_walls(context, build):
    # Share the Mathlib import. Establish every counterproof in a successful
    # compilation, then locate each rejected bypass in its own namespace.
    path = build / 'WallTest.lean'
    control = PRELUDE
    for name, (claim, counterproof, _, _) in WALLS.items():
        control += (f'\nnamespace {name}\ndef BadClaim : Prop := {claim}\n'
                    f'example : ¬ BadClaim := by\n  {counterproof}\nend {name}\n')
    path.write_text(control, encoding='utf-8')
    check.clean(check.lean(context, build, path))

    ranges = {}
    code = control
    for name, (_, _, attempt, pattern) in WALLS.items():
        code += f'\nnamespace {name}\n'
        first = code.count('\n') + 1
        code += f'example : BadClaim := by\n  {attempt}\n'
        ranges[name] = first, code.count('\n'), pattern
        code += f'end {name}\n'
    path.write_text(code, encoding='utf-8')
    proc = check.lean(context, build, '--json', path)
    check.require(proc.returncode == 1 and not proc.stderr, f'unexpected Lean exit: {proc.returncode}: {proc.stderr}')
    errors = {name: [] for name in ranges}
    for line in proc.stdout.splitlines():
        msg = json.loads(line)
        check.require(msg['severity'] == 'error' and Path(msg['fileName']).name == path.name,
                      f'unrelated wall diagnostic: {msg}')
        pos = msg['pos']['line']
        owner = next((name for name, (first, last, _) in ranges.items() if first <= pos <= last), None)
        check.require(owner is not None, f'error outside a bypass: {msg}')
        errors[owner].append(msg['data'])
    results = {}
    for name, messages in errors.items():
        pattern = ranges[name][2]
        passed = messages and all(re.search(pattern, msg, re.I | re.S) for msg in messages)
        results[name] = 'passed' if passed else f'expected {pattern!r}, got {messages}'
    return results


def run_tests(build, context, modules):
    base = (build / 'CompositionalDepth.lean').read_text(encoding='utf-8')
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
                     'skipKernelTC', '#exit', 'opaque', 'partial', 'lemma', 'private', 'class', 'instance',
                     'noncomputable instance', '@[simp] private'):
            rejects(lambda: scan(suffix='\n' + term + '\n'), 'forbidden source')
        rejects(lambda: scan(suffix='\ntheorem surplus (n : Nat) (_h : n = n) : True := trivial\n'),
                'underscore hypothesis')

    def warning():
        mutation.write_text(base + '\ndef warnProbe (unusedArgument : Nat) : Nat := 0\n', encoding='utf-8')
        lean_rejects(context, build, mutation, base.count('\n') + 1, r'unused variable.*unusedArgument')

    def audit_probe(source, expected):
        module = 'AuditProbe'
        path = build / check.relative(module)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(source, encoding='utf-8')
        check.clean(check.lean(context, build, '-o', path.with_suffix('.olean'), path))
        entry = {'header_imports': [], 'authored': {}, 'other_constants': {}, 'expected_theorems': []}
        rejects(lambda: check.audit_environment(build, context, {module: entry}, {module: {}}), expected)

    def axiom_leak():
        path = build / 'Foreign.lean'
        path.write_text('axiom foreignFact : False\n', encoding='utf-8')
        check.clean(check.lean(context, build, '-o', path.with_suffix('.olean'), path))
        audit_probe('import Foreign\ntheorem fake.proof_1 : False := foreignFact\n', 'disallowed axioms: fake.proof_1')

    def l1_leak():
        # The real L1 module identity drives the policy. Use a separate directory
        # so the miniature .olean can never replace the freshly compiled subject.
        probe = build / 'l1-control'
        path = probe / check.relative(check.L1)
        path.parent.mkdir(parents=True)
        path.write_text('theorem helper.proof_1 (p q : Prop) (h : p ↔ q) : p = q := propext h\n',
                        encoding='utf-8')
        binary, env = context
        local = (binary, {**env, 'LEAN_PATH': str(probe) + os.pathsep + env['LEAN_PATH']})
        check.clean(check.lean(local, probe, '-o', path.with_suffix('.olean'), path))
        entry = {'header_imports': [], 'authored': {}, 'other_constants': {}, 'expected_theorems': []}
        rejects(lambda: check.audit_environment(probe, local, {check.L1: entry}, {check.L1: {}}),
                "L1 requires zero axioms: helper.proof_1: ['propext']")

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
        passed.pop('empty_b_degenerate_kw')
        rejects(lambda: check.validate_tamper_results(passed), 'tamper name mismatch')
        rejects(lambda: check.validate_tamper_results({**passed, 'renamed': 'passed'}), 'tamper name mismatch')
        rejects(lambda: check.validate_tamper_results({**passed, 'empty_b_degenerate_kw': 'skipped'}),
                'failed tamper controls')

    def receipt_mismatch():
        path = build / 'compositional-depth-verification.json'
        fresh = {'utc': 'now', 'status': 'passed', 'modules': modules, 'counts': {'type': 1},
                 'frozen': {'main': 'a', 'head': 'b', 'diff_main_tip': [], 'paths': list(check.FROZEN),
                            'diff_merge_base': [], 'status': []}}

        def verify(saved):
            path.write_text(json.dumps(saved), encoding='utf-8')
            check.validate_saved_receipt(path, fresh)

        verify({**fresh, 'utc': 'earlier', 'frozen': {**fresh['frozen'], 'main': 'c', 'head': 'd',
                                                       'diff_main_tip': ['changed']}})
        for key, value in [('status', 'failed'), ('modules', {}), ('counts', {'type': True})]:
            rejects(lambda: verify({**fresh, key: value}), f'receipt mismatch: {key}')
        for key in ('diff_merge_base', 'status', 'paths'):
            rejects(lambda: verify({**fresh, 'frozen': {**fresh['frozen'], key: ['altered']}}),
                    'receipt mismatch: frozen')
        rejects(lambda: verify({**fresh, 'unexpected': 1}), 'receipt mismatch: field names')
        rejects(lambda: verify({k: v for k, v in fresh.items() if k != 'counts'}),
                'receipt mismatch: field names')

    def positive():
        check.require(set(modules) == set(check.EXPECTED), 'missing audited module')
        for mod, entry in modules.items():
            check.require(entry['sha256'] == check.digest(check.HERE / check.relative(mod)), f'stale snapshot: {mod}')
        check.check_frozen(check.frozen_evidence())

    cases = {'lexical_injection': lexical, 'forbidden_imports': imports, 'source_hygiene': hygiene,
             'unused_variable_warning': warning, 'unreferenced_axiom_leak': axiom_leak,
             'l1_axiom_leak': l1_leak,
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
             'check_only_receipt_mismatch': receipt_mismatch, 'positive_control': positive}
    results = semantic_walls(context, build)
    for name, status in results.items():
        print(f'{name}: {status}', file=sys.stderr, flush=True)
    for name, case in cases.items():
        try:
            case()
            results[name] = 'passed'
        except (RuntimeError, ValueError, OSError) as error:
            results[name] = str(error)
        print(f'{name}: {results[name]}', file=sys.stderr, flush=True)
    return results


if __name__ == '__main__':
    if not sys.flags.optimize or not sys.flags.dont_write_bytecode:
        os.execv(sys.executable, [sys.executable, '-B', '-O', *sys.argv])
    with tempfile.TemporaryDirectory(prefix='cb4-controls-') as directory:
        build = Path(directory)
        context = check.lean_context(build)
        results = run_tests(build, context, check.compile_and_audit(build, context))
    print(json.dumps(results))
    check.validate_tamper_results(results)
