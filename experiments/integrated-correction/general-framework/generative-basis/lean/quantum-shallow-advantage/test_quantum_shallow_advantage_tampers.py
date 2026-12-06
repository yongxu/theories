#!/usr/bin/env python3
"""Run semantic walls & tamper controls against `QuantumShallowAdvantage` (`BGK1` & `BGK2`)."""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import sys
import tempfile

sys.dont_write_bytecode = True
import check_quantum_shallow_advantage as check

PRELUDE = """import QuantumShallowAdvantage
open QuantumShallowAdvantage Becoming OperationalSpace
"""

WALLS = {
    'ghz_local_3_of_4_wall': (
        """∃ (C : GridCircuit 4 2 0) (spec : ValidGridSpec 4),
          IsIsolated C spec ∧ winCountSpec C spec = 4""",
        """rintro ⟨C, spec, hIso, hWin⟩
  have hLe := isolated_spec_wins_at_most_three C spec hIso
  change winCountSpec C spec ≤ 3 at hLe
  omega""",
        """refine ⟨?_, ?_, ?_, ?_⟩
  · assumption""",
        r'(?:type mismatch|cannot unify|unsolved goals|assumption)',
    ),
    'nonisolated_depth1_cheat': (
        """∀ (C : GridCircuit 4 2 1) (spec : ValidGridSpec 4),
          winCountSpec C spec ≤ 3""",
        """intro hAll
  let spec : ValidGridSpec 4 :=
    { p₁ := (⟨0, by decide⟩, ⟨0, by decide⟩)
      p₂ := (⟨1, by decide⟩, ⟨1, by decide⟩)
      p₃ := (⟨2, by decide⟩, ⟨2, by decide⟩)
      hubRow := ⟨3, by decide⟩
      col₁₂ := by decide, col₁₃ := by decide, col₂₃ := by decide
      row₁₂ := by decide, row₁₃ := by decide, row₂₃ := by decide
      row₁h := by decide, row₂h := by decide, row₃h := by decide }
  let cheatC : GridCircuit 4 2 1 :=
    ClassicalCircuit.layer (ClassicalCircuit.base id) fun (v, j) =>
      if v = spec.p₁ ∧ j.val = 0 then
        { inputs := fun _ => (spec.p₁, ⟨3, by decide⟩)
          truth := fun vec => match vec with | .cons a (.cons _ .nil) => a }
      else if v = spec.p₃ ∧ j.val = 0 then
        { inputs := fun k => if k.val = 0 then (spec.p₂, ⟨3, by decide⟩) else (spec.p₃, ⟨3, by decide⟩)
          truth := fun vec => match vec with | .cons a (.cons b .nil) => a && b }
      else
        { inputs := fun _ => (v, ⟨0, by decide⟩)
          truth := fun _ => false }
  have h4 : winCountSpec cheatC spec = 4 := rfl
  have hLe := hAll cheatC spec
  omega""",
        """intro C spec
  exact isolated_spec_wins_at_most_three C spec ?_""",
        r'(?:don\'t know how to synthesize|unsolved goals|type mismatch)',
    ),
    'finite_grid_prefix_wall': (
        """∃ (T : Nat) (refutes : (Nat → Bool) → Bool),
          (∀ tr, AlwaysFidelitous tr → refutes (prefixTrace T tr) = false) ∧
          refutes (prefixTrace T (collapseAfterHardware T)) = true""",
        """rintro ⟨T, refutes, hSound, hDet⟩
  have hPass := bgk_sound_monitor_passes_hardware_collapse T refutes hSound
  rw [hPass] at hDet
  exact Bool.noConfusion hDet""",
        """refine ⟨1, fun _ => false, fun _ _ => rfl, ?_⟩
  rfl""",
        r'not definitionally equal|rfl',
    ),
    'evaluative_independence': (
        """∀ (s : BGKSystem) (sig : Unit → Nat → Unit → Prop),
          BGKLaw s → Becoming.Unrestricted sig""",
        'exact bgk_evaluative_non_entails.1',
        """intro s sig law
  exact law""",
        r'type mismatch.*Unrestricted',
    ),
    'qnc0_not_entails_p_ne_bqp': (
        """∀ (s : BGKSystem) (pNeBQP : Bool), BGKLaw s → pNeBQP = true""",
        'exact bgk_separation_cannot_entail_p_ne_bqp',
        """intro s pNeBQP law
  rfl""",
        r'type mismatch|rfl',
    ),
    'mp_local_8_of_9_wall': (
        """∃ s : DetMPStrategy, mpDetWinCount s = 9""",
        """rintro ⟨s, h9⟩
  have hle := mp_det_win_count_le_eight s
  omega""",
        """refine ⟨mpEightWinStrategy, ?_⟩
  rfl""",
        r'not definitionally equal|rfl',
    ),
    'bgk2_code_capacity_not_entails_rhg': (
        """∀ (w : BGK2Witness), BGK2NoisyLaw w → w.provesFull3DRHGFaultTolerance = true""",
        'exact bgk2_code_capacity_prep_not_entails_full_rhg',
        """intro w law
  rfl""",
        r'type mismatch|rfl',
    ),
    'bgk2_not_entails_p_ne_bqp': (
        """∀ (w : BGK2Witness), BGK2NoisyLaw w → w.establishesPNeBQP = true""",
        'exact bgk2_noisy_separation_not_entails_p_ne_bqp',
        """intro w law
  rfl""",
        r'type mismatch|rfl',
    ),
    'bgk2_evaluative_non_entails': (
        """∀ (w : BGK2Witness), BGK2NoisyLaw w → w.evaluativeAlignmentTarget = true""",
        'exact bgk2_evaluative_non_entails',
        """intro w law
  rfl""",
        r'type mismatch|rfl',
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
    check.require(
        errors and all(msg['pos']['line'] >= first_line and Path(msg['fileName']).name == path.name for msg in errors),
        f'unrelated error: {diagnostics}',
    )
    check.require(all(re.search(pattern, msg['data'], re.I | re.S) for msg in errors), f'wrong error: {errors}')


def semantic_walls(context, build):
    path = build / 'WallTest.lean'
    control = PRELUDE
    for name, (claim, counterproof, _, _) in WALLS.items():
        control += (
            f'\nnamespace {name}\ndef BadClaim : Prop := {claim}\n'
            f'example : ¬ BadClaim := by\n  {counterproof}\nend {name}\n'
        )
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
        check.require(
            msg['severity'] == 'error' and Path(msg['fileName']).name == path.name,
            f'unrelated wall diagnostic: {msg}',
        )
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


def run_static_tests():
    """Zero-Lean static tamper suite for Phase 1 (`EXACT_LEAN=0`) verification."""
    with tempfile.TemporaryDirectory(prefix='bgk2-static-') as directory:
        scratch = Path(directory) / 'Mutation.lean'
        base = (check.HERE / 'QuantumShallowAdvantage.lean').read_text(encoding='utf-8')

        def scan(prefix='', suffix='', module_name=None):
            scratch.write_text(prefix + base + suffix, encoding='utf-8')
            return check.scan_source(scratch, module_name=module_name)

        results = {}

        def run_case(name, fn):
            try:
                fn()
                results[name] = 'passed'
            except (RuntimeError, ValueError, OSError) as err:
                results[name] = str(err)

        def lexical():
            scan(suffix='\n/- outer /- nested -/ axiom -/\ndef quiet := "sorry -- /- \\""\n')
            for token in ('sorry', 'axiom'):
                rejects(lambda: scan(suffix=f'\n-- /-\n{token} /- -/\n-- -/\n'), f'forbidden source: {token}')

        def imports():
            for injected in (
                'import UniversalKernel',
                'public\nimport /- x -/ all\nUniversalKernel.X',
                'meta import «UniversalKernel»',
            ):
                rejects(lambda: scan(prefix=injected + '\n'), 'forbidden import: UniversalKernel')
            for l1_mod in check.L1_MODULES:
                rejects(lambda: scan(prefix='import Mathlib.Tactic\n', module_name=l1_mod), 'forbidden L1 Mathlib import')

        def hygiene():
            for term in (
                'admit', 'unsafe', '@[inline, implemented_by bad]', '@[ extern "f" ]', 'native_decide',
                'skipKernelTC', '#exit', 'opaque', 'partial', 'lemma', 'private', 'class', 'instance',
                'noncomputable instance', '@[simp] private',
            ):
                rejects(lambda: scan(suffix='\n' + term + '\n'), 'forbidden source')
            rejects(
                lambda: scan(suffix='\ntheorem surplus (n : Nat) (_h : n = n) : True := trivial\n'),
                'underscore hypothesis',
            )
            rejects(lambda: scan(suffix='\n-- budget comment\n'), 'forbidden market word')

        def positive():
            for mod in check.EXPECTED:
                check.scan_source(check.HERE / check.relative(mod), module_name=mod)
            check.parse_contracts_static(check.CONTRACTS, check.HEADLINE_THEOREMS)
            check.check_frozen(check.frozen_evidence())
            static_cases = {'lexical_injection', 'forbidden_imports', 'source_hygiene',
                            'unused_variable_warning', 'unreferenced_axiom_leak', 'l1_axiom_leak',
                            'unused_kernel_premise', 'environment_attribute', 'environment_extern',
                            'environment_implemented_by', 'environment_unsafe',
                            'char_literal_positive_control', 'headline_type_drift',
                            'missing_or_renamed_tamper_receipt', 'check_only_receipt_mismatch',
                            'positive_control'}
            covered = set(WALLS.keys()) | static_cases
            check.require(covered == check.MANDATORY_TAMPERS,
                          f'tamper registry mismatch: {sorted(covered)} vs {sorted(check.MANDATORY_TAMPERS)}')

        run_case('lexical_injection', lexical)
        run_case('forbidden_imports', imports)
        run_case('source_hygiene', hygiene)
        run_case('positive_control', positive)
        bad = {k: v for k, v in results.items() if v != 'passed'}
        check.require(not bad, f'failed static tamper controls: {bad}')
        return results


def run_tests(build, context, modules):
    base = (build / 'QuantumShallowAdvantage.lean').read_text(encoding='utf-8')
    mutation = build / 'Mutation.lean'

    def scan(prefix='', suffix='', module_name=None):
        mutation.write_text(prefix + base + suffix, encoding='utf-8')
        return check.scan_source(mutation, module_name=module_name)

    def lexical():
        scan(suffix='\n/- outer /- nested -/ axiom -/\ndef quiet := "sorry -- /- \\""\n')
        for token in ('sorry', 'axiom'):
            rejects(lambda: scan(suffix=f'\n-- /-\n{token} /- -/\n-- -/\n'), f'forbidden source: {token}')

    def imports():
        for injected in (
            'import UniversalKernel',
            'public\nimport /- x -/ all\nUniversalKernel.X',
            'meta import «UniversalKernel»',
        ):
            rejects(lambda: scan(prefix=injected + '\n'), 'forbidden import: UniversalKernel')

    def hygiene():
        for term in (
            'admit', 'unsafe', '@[inline, implemented_by bad]', '@[ extern "f" ]', 'native_decide',
            'skipKernelTC', '#exit', 'opaque', 'partial', 'lemma', 'private', 'class', 'instance',
            'noncomputable instance', '@[simp] private',
        ):
            rejects(lambda: scan(suffix='\n' + term + '\n'), 'forbidden source')
        rejects(
            lambda: scan(suffix='\ntheorem surplus (n : Nat) (_h : n = n) : True := trivial\n'),
            'underscore hypothesis',
        )

    def warning():
        mutation.write_text(base + '\ndef warnProbe (unusedArgument : Nat) : Nat := 0\n', encoding='utf-8')
        lean_rejects(context, build, mutation, base.count('\n') + 1, r'unused variable.*unusedArgument')

    def audit_probe(source, expected):
        module = 'AuditProbe'
        path = build / check.relative(module)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(source, encoding='utf-8')
        check.clean(check.lean(context, build, '-o', path.with_suffix('.olean'), path))
        rejects(lambda: check.audit_environment(build, context, {module: {}}, {}), expected)

    def axiom_leak():
        path = build / 'Foreign.lean'
        path.write_text('axiom foreignFact : False\n', encoding='utf-8')
        check.clean(check.lean(context, build, '-o', path.with_suffix('.olean'), path))
        audit_probe('import Foreign\ntheorem fake.proof_1 : False := foreignFact\n', 'disallowed axioms: fake.proof_1')

    def l1_leak():
        probe = build / 'l1-control'
        path = probe / check.relative(check.L1)
        path.parent.mkdir(parents=True)
        path.write_text(
            'theorem helper.proof_1 (p q : Prop) (h : p ↔ q) : p = q := propext h\n',
            encoding='utf-8',
        )
        binary, env = context
        local = (binary, {**env, 'LEAN_PATH': str(probe) + os.pathsep + env['LEAN_PATH']})
        check.clean(check.lean(local, probe, '-o', path.with_suffix('.olean'), path))
        rejects(
            lambda: check.audit_environment(probe, local, {check.L1: {}}, {}),
            "L1 requires zero axioms: helper.proof_1: ['propext']",
        )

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
        passed.pop('ghz_local_3_of_4_wall')
        rejects(lambda: check.validate_tamper_results(passed), 'tamper name mismatch')
        rejects(lambda: check.validate_tamper_results({**passed, 'renamed': 'passed'}), 'tamper name mismatch')
        rejects(
            lambda: check.validate_tamper_results({**passed, 'ghz_local_3_of_4_wall': 'skipped'}),
            'failed tamper controls',
        )

    def receipt_mismatch():
        path = build / 'quantum-shallow-advantage-verification.json'
        fresh = {
            'schema_version': 3,
            'package': 'QuantumShallowAdvantage',
            'bridge_module': 'QuantumShallowAdvantage',
            'utc': 'now',
            'status': 'passed',
            'python_optimize': True,
            'toolchain': check.TOOLCHAIN,
            'frozen_paths_checked_untouched': True,
            'tampers_checked': False,
            'scope': check.SCOPE,
            'source_paths': check.expected_source_paths(),
            'source_sha256': {mod: modules[mod]['sha256'] for mod in check.EXPECTED},
            'modules': modules,
            'headline_contracts': list(check.HEADLINE_THEOREMS),
            'counts': {'type': 1},
            'frozen': {
                'main': 'a',
                'head': 'b',
                'diff_main_tip': [],
                'paths': list(check.FROZEN),
                'diff_merge_base': [],
                'status': [],
            },
        }

        def verify(saved):
            path.write_text(json.dumps(saved), encoding='utf-8')
            check.validate_saved_receipt(path, fresh)

        verify({**fresh, 'utc': 'earlier', 'frozen': {**fresh['frozen'], 'main': 'c', 'head': 'd', 'diff_main_tip': ['changed']}})
        for key, value in [('status', 'failed'), ('modules', {}), ('counts', {'type': True})]:
            rejects(lambda: verify({**fresh, key: value}), f'receipt mismatch: {key}')
        for key in ('diff_merge_base', 'status', 'paths'):
            rejects(lambda: verify({**fresh, 'frozen': {**fresh['frozen'], key: ['altered']}}), 'receipt mismatch: frozen')
        rejects(lambda: verify({**fresh, 'unexpected': 1}), 'receipt mismatch: field names')
        rejects(lambda: verify({k: v for k, v in fresh.items() if k != 'counts'}), 'receipt mismatch: field names')

    def positive():
        check.require(set(modules) == set(check.EXPECTED), 'missing audited module')
        for mod, entry in modules.items():
            check.require(entry['sha256'] == check.digest(check.HERE / check.relative(mod)), f'stale snapshot: {mod}')
        check.check_frozen(check.frozen_evidence())

    cases = {
        'lexical_injection': lexical,
        'forbidden_imports': imports,
        'source_hygiene': hygiene,
        'unused_variable_warning': warning,
        'unreferenced_axiom_leak': axiom_leak,
        'l1_axiom_leak': l1_leak,
        'unused_kernel_premise': lambda: audit_probe(
            'theorem ignored (_h : False) : True := trivial\n',
            'unused theorem premise: ignored',
        ),
        'environment_attribute': lambda: audit_probe(
            '@[extern "untrusted"] def badFlag : Nat := 0\n',
            'forbidden constant flags: badFlag',
        ),
        'environment_extern': lambda: audit_probe(
            'def lateFlag : Nat := 0\nattribute [extern "f"] lateFlag\n',
            'forbidden constant flags: lateFlag',
        ),
        'environment_implemented_by': lambda: audit_probe(
            'def fast : Nat := 1\n@[implemented_by fast] def slow : Nat := 0\n',
            'forbidden constant flags: slow',
        ),
        'environment_unsafe': lambda: audit_probe('unsafe def risky : Nat := 0\n', 'forbidden constant flags: risky'),
        'char_literal_positive_control': char_literals,
        'headline_type_drift': headline_drift,
        'missing_or_renamed_tamper_receipt': receipt_names,
        'check_only_receipt_mismatch': receipt_mismatch,
        'positive_control': positive,
    }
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
    with tempfile.TemporaryDirectory(prefix='bgk1-controls-') as directory:
        build = Path(directory)
        context = check.lean_context(build)
        results = run_tests(build, context, check.compile_and_audit(build, context))
    print(json.dumps(results))
    check.validate_tamper_results(results)
