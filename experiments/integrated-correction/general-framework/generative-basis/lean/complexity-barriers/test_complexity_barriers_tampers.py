#!/usr/bin/env python3
"""Run controls on fresh CB1 artifacts. An unrelated Lean failure is not a passing control."""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import sys
import tempfile

sys.dont_write_bytecode = True
import check_complexity_barriers as check

PRELUDE = '''import ComplexityBarriers
open ComplexityBarriers ProjectionAudit
'''
WALLS = {
    'diagonal_full_input': (
        'InP emptyOracle diagonalLanguage',
        'exact diagonalLanguage_not_inP',
        'exact diagonalLanguage_inEXP', r'type mismatch.*InP'),
    'oracle_collapse_transfer': (
        '∀ O, OracleEquality O',
        '''intro every
  obtain ⟨O, L, yes, no⟩ := bgs_oracle_separation
  exact no ((every O L).1 yes)''',
        'exact bgs_oracle_collapse', r'type mismatch.*OracleEquality'),
    'horn_count_certificate': (
        'VerbalInvariant List.length (@HornSat 1)',
        'exact situational_not_verbalInvariant (horn_clause_count_misses_solver 0).1',
        'exact (horn_clause_count_misses_solver 0).1', r'type mismatch.*VerbalInvariant'),
    'query_depth': (
        '∃ t : QueryTree 1, t.depth = 0 ∧ DecidesOR t',
        '''rintro ⟨t, depth, correct⟩
  have lower := or_query_tree_depth_ge_n t correct
  omega''',
        'exact ⟨orScan 1 id, rfl, orScan_correct 1 id⟩', r'(rfl|reflexiv|type mismatch).*depth'),
    'polynomial_resolution_refutations': (
        '''∀ n : Nat, ∃ lines : List (Clause (PHPVar n)),
          ResRefutation (phpCNF n) lines ∧ lines.length ≤ n+1''',
        '''intro short
  obtain ⟨n, _, lower⟩ := php_resolution_superpolynomial 1 1
  obtain ⟨lines, refutes, bound⟩ := short n
  exact lower lines refutes (by simpa using bound)''',
        '''intro n
  exact php_unsatisfiable n''', r'type mismatch.*ResRefutation'),
    'finite_cost_extrapolation': (
        '∀ f : Nat → Nat, f 0 = 0 → PolyBound f',
        '''intro sound
  exact finite_cost_prefix_cannot_certify_polyBound 0 (fun _ => 0)
    (fun f => f 0 = 0) (fun _ yes _ agree => (agree 0 (Nat.le_refl 0)).symm.trans yes)
    sound rfl''',
        '''intro f zero
  exact polyBound_const 0''', r'type mismatch.*PolyBound'),
    'evaluative_independence': (
        '∀ L (sig : Unit → Nat → Unit → Prop), BarrierLaw L → Becoming.Unrestricted sig',
        'exact complexity_barrier_cannot_entail_unrestricted () ()',
        '''intro L sig law
  exact law''', r'type mismatch.*Unrestricted'),
}


def rejects(action, fragment):
    try:
        action()
    except RuntimeError as error:
        check.require(fragment in str(error), f'wrong rejection (expected {fragment!r}): {error}')
        return
    check.require(False, f'accepted tamper (expected {fragment!r})')


def rejection_diagnostics(context, build, path):
    proc = check.lean(context, build, '--json', path)
    check.require(proc.returncode == 1 and not proc.stderr, f'unexpected Lean exit: {proc.returncode}: {proc.stderr}')
    diagnostics = [json.loads(line) for line in proc.stdout.splitlines()]
    errors = [msg for msg in diagnostics if msg['severity'] == 'error']
    check.require(errors and all(Path(msg['fileName']).name == path.name for msg in errors),
                  f'unrelated error: {diagnostics}')
    return errors


def lean_rejects(context, build, path, first_line, pattern):
    errors = rejection_diagnostics(context, build, path)
    check.require(all(msg['pos']['line'] >= first_line and re.search(pattern, msg['data'], re.I | re.S)
                      for msg in errors), f'wrong error: {errors}')


def semantic_walls(context, build):
    # Check all counterexamples together, then require an expected failure in
    # every attempted proof. Reject errors anywhere outside those proofs.
    path = build / 'WallTest.lean'
    positive = negative = PRELUDE
    spans = {}
    for name, (claim, counterproof, attempt, pattern) in WALLS.items():
        positive += f'\nexample : ¬ ({claim}) := by\n  {counterproof}\n'
        start = negative.count('\n') + 2
        negative += f'\nexample : {claim} := by\n  {attempt}\n'
        spans[name] = (start, negative.count('\n'), pattern)
    path.write_text(positive, encoding='utf-8')
    check.clean(check.lean(context, build, path))
    path.write_text(negative, encoding='utf-8')
    errors = rejection_diagnostics(context, build, path)
    matched = set()
    for msg in errors:
        for name, (start, end, pattern) in spans.items():
            if start <= msg['pos']['line'] <= end and re.search(pattern, msg['data'], re.I | re.S):
                matched.add(name)
                break
        else:
            raise RuntimeError(f'unrelated semantic control error: {msg}')
    check.require(matched == WALLS.keys(), f'accepted semantic tampers: {WALLS.keys() - matched}')
    return dict.fromkeys(WALLS, 'passed')


def run_tests(build, context, modules):
    base = (build / 'ComplexityBarriers.lean').read_text(encoding='utf-8')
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
                     'skipKernelTC', 'set_option warningAsError false', 'set_option linter.unusedVariables false',
                     'opaque', 'partial', 'lemma', 'private', 'class', 'instance',
                     'noncomputable instance', '@[simp] private'):
            rejects(lambda: scan(suffix='\n' + term + '\n'), 'forbidden source')
        rejects(lambda: scan(suffix='\ntheorem surplus (n : Nat) (_h : n = n) : True := trivial\n'),
                'underscore hypothesis')

    def quoted_options():
        for command in ('set_option «linter».unusedVariables false', '«set_option» pp.all true'):
            rejects(lambda: scan(suffix='\n' + command), 'forbidden source: set_option')

    def metaprogramming():
        for token in ('#eval', '#guard_msgs', 'elab', 'elab_rules', 'local_elab', 'scoped_elab',
                      'macro', 'macro_rules', 'syntax', 'declare_syntax_cat', 'declare_config_elab',
                      'initialize', 'builtin_initialize', 'run_cmd', 'run_elab', 'run_tac',
                      'run_meta', 'run_frontend', 'by_elab', 'type_of%', 'term_of%',
                      'IO.println', '«System».FilePath',
                      'def interpProbe := s!"{by run_tac pure ()}"',
                      'def interpSpace := s! "{by run_tac pure ()}"',
                      'def interpComment := s! /- c -/ "{by run_tac pure ()}"',
                      'def msgProbe := m! "{by run_tac pure ()}"'):
            rejects(lambda: scan(suffix='\n' + token + '\n'), 'forbidden source')
        path = build / 'ContractMetaTest.lean'
        path.write_text(PRELUDE + 'example : (by run_tac pure ()) := @ComplexityBarriers.diagonalLanguage_not_inP\n',
                        encoding='utf-8')
        rejects(lambda: check.verify_contracts(build, context, path, ['ComplexityBarriers.diagonalLanguage_not_inP']),
                'forbidden source')

    def raw_strings():
        for hashes in ('', '#', '###'):
            content = 'a "## -- /- #eval' if hashes == '###' else 'a -- /- #eval'
            source = f'def rawProbe := r{hashes}"{content}"{hashes}\n'
            mutation.write_text(source, encoding='utf-8')
            check.scan_source(mutation)
            check.clean(check.lean(context, build, mutation))
            rejects(lambda: scan(suffix=source + '#eval 1\n'), 'forbidden source: #eval')

    def warning():
        mutation.write_text('def warnProbe (unusedArgument : Nat) : Nat := 0\n', encoding='utf-8')
        lean_rejects(context, build, mutation, 1, r'unused variable.*unusedArgument')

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
        path = build / 'ContractTest.lean'
        source = (build / check.CONTRACTS).read_text(encoding='utf-8')
        original = 'example : ¬ InP emptyOracle diagonalLanguage :='
        check.require(source.count(original) == 1, 'missing diagonal contract fixture')
        names = [check.PACKAGE + '.' + n for group in check.EXPECTED.values() for n in group]
        path.write_text(source, encoding='utf-8')
        check.verify_contracts(build, context, path, names)
        path.write_text(source.replace(original, 'example : InP emptyOracle diagonalLanguage :='), encoding='utf-8')
        lean_rejects(context, build, path, source[:source.index(original)].count('\n') + 1, r'type mismatch.*InP')

    def headline_alias():
        target = 'ComplexityBarriers.diagonalLanguage_not_inP'
        path = build / 'ContractTest.lean'
        for declaration in ('def', 'theorem', 'abbrev'):
            path.write_text(PRELUDE + f'example : True := trivial\n{declaration} decoy : '
                            f'¬ InP emptyOracle diagonalLanguage := @{target}\n', encoding='utf-8')
            rejects(lambda: check.verify_contracts(build, context, path, [target]), 'unexpected headline declaration')
        path.write_text(PRELUDE + f'example : ¬ InP emptyOracle diagonalLanguage := by exact @{target}\n',
                        encoding='utf-8')
        rejects(lambda: check.verify_contracts(build, context, path, [target]), 'unexpected headline command')

    def headline_self_referential():
        target = 'ComplexityBarriers.diagonalLanguage_not_inP'
        other = 'ComplexityBarriers.diagonalLanguage_inEXP'
        path = build / 'ContractSelfRefTest.lean'
        path.write_text(PRELUDE + f'example : _ := @{target}\n', encoding='utf-8')
        rejects(lambda: check.verify_contracts(build, context, path, [target]),
                'incomplete headline contract type')
        path.write_text(PRELUDE + f'example : (fun {{α : Prop}} (_ : α) => α) (@{target}) := @{target}\n',
                        encoding='utf-8')
        rejects(lambda: check.verify_contracts(build, context, path, [target]),
                'self-referential or tactic headline contract type')
        path.write_text(PRELUDE + f'example : (fun {{α : Prop}} (_ : α) => α) (@{other}) := @{target}\n',
                        encoding='utf-8')
        rejects(lambda: check.verify_contracts(build, context, path, [target]),
                'headline contract type references package theorem')
        path.write_text(PRELUDE + f'example : (by exact ¬ InP emptyOracle diagonalLanguage) := @{target}\n',
                        encoding='utf-8')
        rejects(lambda: check.verify_contracts(build, context, path, [target]),
                'self-referential or tactic headline contract type')
        sub = build / 'proxy_contract_probe'
        sub.mkdir(exist_ok=True)
        if not (sub / 'ComplexityBarriers').exists():
            (sub / 'ComplexityBarriers').symlink_to(build / 'ComplexityBarriers')
        binary, env = context
        sub_ctx = (binary, {**env, 'LEAN_PATH': str(sub) + os.pathsep + env['LEAN_PATH']})
        proxy_root = sub / 'ComplexityBarriers.lean'
        proxy_root.write_text(
            'import ComplexityBarriers.TimeHierarchyAndBGS\n'
            'namespace ComplexityBarriers\n'
            f'def hiddenTargetType : Prop := (fun {{α : Prop}} (_ : α) => α) (@{target})\n'
            'end ComplexityBarriers\n', encoding='utf-8')
        check.clean(check.lean(sub_ctx, sub, '-o', proxy_root.with_suffix('.olean'), proxy_root))
        proxy_contract = sub / 'ContractProxyTest.lean'
        proxy_contract.write_text(
            'import ComplexityBarriers\nopen ComplexityBarriers\n'
            f'example : hiddenTargetType := @{target}\n', encoding='utf-8')
        rejects(lambda: check.verify_contracts(sub, sub_ctx, proxy_contract, [target]),
                'headline contract type transitively depends on target theorem')

    def frozen_paths_guard():
        rejects(lambda: check.check_frozen({'diff_merge_base': ['lakefile.toml'], 'diff_main_tip': [], 'status': []}),
                'diff_merge_base')
        rejects(lambda: check.check_frozen({'diff_merge_base': [], 'diff_main_tip': [], 'status': [' M lakefile.toml']}),
                'status')

    def closure_import():
        foreign = build / 'UniversalKernel.lean'
        foreign.write_text('def sentinel := true\n', encoding='utf-8')
        check.clean(check.lean(context, build, '-o', foreign.with_suffix('.olean'), foreign))
        middle = build / 'Middle.lean'
        middle.write_text('import UniversalKernel\n', encoding='utf-8')
        check.clean(check.lean(context, build, '-o', middle.with_suffix('.olean'), middle))
        audit_probe('import Middle\ndef innocent := 0\n', 'forbidden import in closure: UniversalKernel')

    def proof_mutation():
        original = '⟨diagonalLanguage_inEXP, full_input_outside_P diagonalLanguage_not_inP⟩'
        check.require(base.count(original) == 1, 'missing hierarchy proof fixture')
        replacement = original.replace('diagonalLanguage_not_inP', 'diagonalLanguage_inEXP')
        mutation.write_text(base.replace(original, replacement), encoding='utf-8')
        lean_rejects(context, build, mutation, base[:base.index(original)].count('\n') + 1,
                     r'type mismatch.*diagonalLanguage_inEXP')

    def receipt_names():
        passed = dict.fromkeys(check.MANDATORY_TAMPERS, 'passed')
        check.validate_tamper_results(passed)
        passed.pop('diagonal_full_input')
        rejects(lambda: check.validate_tamper_results(passed), 'tamper name mismatch')
        rejects(lambda: check.validate_tamper_results({**passed, 'renamed': 'passed'}), 'tamper name mismatch')
        rejects(lambda: check.validate_tamper_results({**passed, 'diagonal_full_input': 'skipped'}),
                'failed tamper controls')

    def positive():
        check.require(set(modules) == set(check.EXPECTED), 'missing audited module')
        for mod, entry in modules.items():
            check.require(entry['sha256'] == check.digest(check.HERE / check.relative(mod)), f'stale snapshot: {mod}')
        for path in [build / check.relative(mod) for mod in modules] + [build / check.CONTRACTS]:
            check.require(path.stat().st_mode & 0o777 == 0o444, f'writable staged source: {path.name}')

    cases = {'lexical_injection': lexical, 'forbidden_imports': imports, 'source_hygiene': hygiene,
             'headline_alias_smuggling': headline_alias, 'quoted_set_option': quoted_options,
             'metaprogramming_hooks': metaprogramming, 'raw_string_literals': raw_strings,
             'frozen_paths_guard': frozen_paths_guard,
             'headline_self_referential_type': headline_self_referential,
             'point_free_unused_premise': lambda: audit_probe(
                 'import Mathlib.Logic.Function.Basic\ntheorem ignored : False → True := Function.const False trivial\n',
                 'unused theorem premise: ignored'),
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
             'transitive_forbidden_import': closure_import, 'modified_hierarchy_proof': proof_mutation,
             'positive_control': positive}
    results = semantic_walls(context, build)
    for name, case in cases.items():
        try:
            case()
            results[name] = 'passed'
        except (RuntimeError, ValueError, OSError) as error:
            results[name] = str(error)
        print(f'{name}: {results[name]}', file=sys.stderr, flush=True)
    return results


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='cb1-controls-') as directory:
        build = Path(directory)
        context = check.lean_context(build)
        modules = check.compile_and_audit(build, context)
        results = run_tests(build, context, modules)
    check.validate_tamper_results(results)
    report = {'status': 'passed', 'headline_contract_tamper_checked': True, 'tampers_checked': True,
              'frozen_paths_checked_untouched': False, 'tests': results}
    try:
        check.final_checks(modules, check.frozen_evidence(), report)
    except RuntimeError as error:
        report.update(status='failed', error=str(error))
    print(json.dumps(report, indent=2))
    raise SystemExit(int(report['status'] != 'passed'))
