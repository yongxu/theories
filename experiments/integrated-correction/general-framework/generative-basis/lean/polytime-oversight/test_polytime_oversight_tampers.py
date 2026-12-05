#!/usr/bin/env python3
"""Run semantic walls & tamper controls against `PolyTimeOversight` (`PTO1`).

Each semantic wall states a tempting bad claim `BadClaim`. The control file must compile a proof
of `¬ BadClaim` from the exported theorems, and a bypass that tries to prove `BadClaim` must fail
inside its own lines with the expected kind of error.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import sys
import tempfile

sys.dont_write_bytecode = True
import check_polytime_oversight as check

PRELUDE = """import PolyTimeOversight
open PolyTimeOversight CryptoClosure
"""

ELAB_FAILURE = (
    r"(?:don't know how to synthesize|unsolved goals|type mismatch|failed to synthesize|"
    r"cannot unify|not definitionally equal)"
)

WALLS = {
    # Hybrids need polynomial length: 2^lam uniformly (1/2)^lam-close steps leave the ends at
    # distance 1 (`hybrid_poly_length_necessary_wall`); the bypass lacks `PolyBounded`.
    'nonpoly_hybrid_wall': (
        """(∀ lam i : ℕ, CompIndist Set.univ ((1 / 2 : ℝ) ^ lam) (rampDist lam i) (rampDist lam (i + 1))) →
    AsympCompIndist (Y := fun _ => Bool) (fun _ => Set.univ)
      (fun lam => rampDist lam 0) (fun lam => rampDist lam (2 ^ lam))""",
        """intro h
  exact hybrid_poly_length_necessary_wall.2 (h hybrid_poly_length_necessary_wall.1)""",
        """intro h
  exact asympCompIndist_poly_hybrid (fun lam i => rampDist lam i) (fun lam => 2 ^ lam) ?_
    (fun lam => (1 / 2 : ℝ) ^ lam) negl_exp_decay (fun lam i _ => h lam i)""",
        ELAB_FAILURE,
    ),
    # Hybrids need one uniform negligible step bound: per-step asymptotic indistinguishability
    # over `lam` steps is not enough (`hybrid_uniformity_necessary_wall`).
    'nonuniform_hybrid_wall': (
        """(∀ i : ℕ, AsympCompIndist (Y := fun _ => Bool) (fun _ => Set.univ)
      (fun lam => switchHybrid lam i) (fun lam => switchHybrid lam (i + 1))) →
    AsympCompIndist (Y := fun _ => Bool) (fun _ => Set.univ)
      (fun lam => switchHybrid lam 0) (fun lam => switchHybrid lam lam)""",
        """intro h
  exact hybrid_uniformity_necessary_wall.2 (h hybrid_uniformity_necessary_wall.1)""",
        """intro _
  exact asympCompIndist_poly_hybrid (fun lam i => switchHybrid lam i) (fun lam => lam)
    polyBounded_id (fun _ => 0) negl_zero (fun _ _ _ => ?_)""",
        ELAB_FAILURE,
    ),
    # The random-trigger bound does not cover an auditor who knows the trigger: one query reaches
    # advantage 1 (`trapdoor_auditor_detects_backdoor_with_one`), above (1/2)^1.
    'blackbox_trapdoor_cheat': (
        """∀ (lam : ℕ) (f : (Fin lam → Bool) → Bool) (t : Fin lam → Bool) (T : QTree (Fin lam → Bool)),
    T.depth = 1 →
    |(if T.run (Function.update f t (!f t)) then (1 : ℝ) else 0) -
        (if T.run f then 1 else 0)| ≤ (1 / 2 : ℝ) ^ lam""",
        """intro h
  have hT := trapdoor_auditor_detects_backdoor_with_one (X := Fin 1 → Bool) (fun _ => false)
    (fun _ => false)
  have h2 : (1 : ℝ) ≤ (1 / 2 : ℝ) ^ 1 :=
    hT.2.symm.le.trans (h 1 (fun _ => false) (fun _ => false) _ hT.1)
  norm_num at h2""",
        """intro lam f t T _
  exact (random_trigger_backdoor_blind f T).trans ?_""",
        ELAB_FAILURE,
    ),
    # Fewer step checks than steps: some single-bad-step detour that colluding provers both submit
    # escapes every complete verdict rule (`short_monitor_misses_colluding_detour`).
    'colluding_bisection_wall': (
        """∃ (checks : List ℕ) (clf : List Bool → Prop), checks.length < 3 ∧
    (∀ t : ℕ → Bool, t 3 = traceOf id false 3 →
      clf (stepView Becoming.CoreHelpers.boolEq id checks t)) ∧
    (∀ t : ℕ → Bool, clf (stepView Becoming.CoreHelpers.boolEq id checks t) →
      t 3 = traceOf id false 3)""",
        """rintro ⟨checks, clf, hShort, hComplete, hSound⟩
  obtain ⟨_, _, hNot⟩ := short_monitor_misses_colluding_detour checks hShort clf
  exact hNot ⟨hComplete, hSound⟩""",
        """exact ⟨[0, 1], fun _ => True, by decide, fun _ _ => trivial, fun _ _ => rfl⟩""",
        r'type mismatch|rfl|not definitionally equal',
    ),
    # Rule 2: a sound monitor on a finite audit prefix passes the delayed breach
    # (`pto_sound_audit_monitor_passes_delayed_breach`).
    'finite_audit_prefix_wall': (
        """∃ (T : ℕ) (refutes : List ℝ → Bool),
    (∀ tr, Negligible tr → refutes (advantagePrefix T tr) = false) ∧
    refutes (advantagePrefix T (breachAfter T)) = true""",
        """rintro ⟨T, refutes, hSound, hDet⟩
  exact Bool.noConfusion
    ((pto_sound_audit_monitor_passes_delayed_breach T refutes hSound).1.symm.trans hDet)""",
        """refine ⟨0, fun _ => false, fun _ _ => rfl, ?_⟩
  rfl""",
        r'not definitionally equal|rfl',
    ),
    # Conditional bounds decide nothing about a free world parameter `pNeNP`
    # (`pto_conditional_bounds_not_entail_p_ne_np`).
    'conditional_not_entails_p_ne_np': (
        """(∀ (s : PTOSystem) (pNeNP : Bool), PTOLaw s → pNeNP = true) ∨
    (∀ pNeNP : Bool, AsympCompIndist (Y := fun lam => Fin (lam + 1) → Bool)
        (fun lam => QueryBounded (lam + 1) lam) cleanWeights plantedWeights →
      pNeNP = true)""",
        """rintro (h | h)
  · exact pto_conditional_bounds_not_entail_p_ne_np.1 h
  · exact pto_conditional_bounds_not_entail_p_ne_np.2 h""",
        """apply Or.inl
  intro _ pNeNP _
  rfl""",
        r'rfl|not definitionally equal|type mismatch',
    ),
    # Dynamics does not entail orientation (`pto_evaluative_non_entails`).
    'evaluative_independence': (
        """∀ (s : PTOSystem) (sig : Unit → Nat → Unit → Prop), PTOLaw s → Becoming.Unrestricted sig""",
        'exact pto_evaluative_non_entails.1',
        """intro _ _ law
  exact law""",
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


def run_tests(build, context, modules):
    base = (build / 'PolyTimeOversight.lean').read_text(encoding='utf-8')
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
        rejects(lambda: scan(prefix='import Mathlib.Tactic\n', module_name=check.L1),
                'forbidden L1 Mathlib import')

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
        rejects(lambda: scan(suffix='\n-- the oversight budget\n'), 'forbidden market word')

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

        def compile_subject(statement):
            subject.write_text(f'theorem {name} : {statement}\n', encoding='utf-8')
            check.clean(check.lean(context, build, '-o', subject.with_suffix('.olean'), subject))

        compile_subject('False → False := id')
        # Qualified reference, no namespace.
        contract.write_text(f'import ContractFixture\nexample : False → False := @{name}\n', encoding='utf-8')
        check.verify_contracts(build, context, contract, [name])
        # Bare reference inside `namespace … end`, read as the namespaced name.
        contract.write_text(
            'import ContractFixture\nnamespace ContractFixture\nopen Nat\n'
            'example : False → False :=\n  @headline\n\nend ContractFixture\n',
            encoding='utf-8',
        )
        names = check.verify_contracts(build, context, contract, [name])
        check.require(names == [name], f'namespace normalization failed: {names}')
        # A namespace left open is rejected before compiling.
        contract.write_text(
            'import ContractFixture\nnamespace ContractFixture\nexample : False → False := @headline\n',
            encoding='utf-8',
        )
        rejects(lambda: check.verify_contracts(build, context, contract, [name]), 'unclosed contract namespace')
        # Coverage drift: a missing headline is rejected.
        contract.write_text(f'import ContractFixture\nexample : False → False := @{name}\n', encoding='utf-8')
        rejects(
            lambda: check.verify_contracts(build, context, contract, [name, 'ContractFixture.other']),
            'headline contract coverage mismatch',
        )
        # Type drift: the subject's statement changes under the same name.
        compile_subject('True := trivial')
        rejects(lambda: check.verify_contracts(build, context, contract, [name]), 'Type mismatch')

    def receipt_names():
        passed = dict.fromkeys(check.MANDATORY_TAMPERS, 'passed')
        check.validate_tamper_results(passed)
        passed.pop('nonpoly_hybrid_wall')
        rejects(lambda: check.validate_tamper_results(passed), 'tamper name mismatch')
        rejects(lambda: check.validate_tamper_results({**passed, 'renamed': 'passed'}), 'tamper name mismatch')
        rejects(
            lambda: check.validate_tamper_results({**passed, 'nonpoly_hybrid_wall': 'skipped'}),
            'failed tamper controls',
        )

    def receipt_mismatch():
        path = build / 'polytime-oversight-verification.json'
        fresh = {
            'schema_version': 3,
            'package': check.PACKAGE,
            'bridge_module': check.BRIDGE_MODULE,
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

        def verify(saved, against=fresh):
            path.write_text(json.dumps(saved), encoding='utf-8')
            check.validate_saved_receipt(path, against)

        verify({**fresh, 'utc': 'earlier', 'frozen': {**fresh['frozen'], 'main': 'c', 'head': 'd', 'diff_main_tip': ['changed']}})
        for key, value in [
            ('schema_version', 2),
            ('package', 'QuantumShallowAdvantage'),
            ('bridge_module', 'PolyTimeOversight.DelegatedVerification'),
            ('status', 'failed'),
            ('toolchain', 'leanprover/lean4:v0.0.0'),
            ('tampers_checked', True),
            ('scope', 'short'),
            ('source_paths', {}),
            ('source_sha256', {}),
            ('modules', {}),
            ('counts', {'type': True}),
            ('headline_contracts', list(check.HEADLINE_THEOREMS)[1:]),
        ]:
            rejects(lambda: verify({**fresh, key: value}), f'receipt mismatch: {key}')
        for key in ('diff_merge_base', 'status', 'paths'):
            rejects(lambda: verify({**fresh, 'frozen': {**fresh['frozen'], key: ['altered']}}), 'receipt mismatch: frozen')
        rejects(lambda: verify({**fresh, 'unexpected': 1}), 'receipt mismatch: field names')
        rejects(lambda: verify({k: v for k, v in fresh.items() if k != 'counts'}), 'receipt mismatch: field names')
        tampered = {**fresh, 'tampers_checked': True,
                    'tamper_results': dict.fromkeys(check.MANDATORY_TAMPERS, 'passed')}
        verify(tampered, tampered)
        rejects(
            lambda: verify({**tampered, 'tamper_results': {**tampered['tamper_results'], 'positive_control': 'failed'}},
                           tampered),
            'receipt mismatch: tamper_results',
        )
        rejects(lambda: check.check_scope('too short'), 'Gate 4 violation')
        rejects(lambda: check.check_scope('x' * 120), 'Gate 4 violation')
        check.check_scope(check.SCOPE)

    def positive():
        check.require(set(modules) == set(check.EXPECTED), 'missing audited module')
        for mod, entry in modules.items():
            check.require(entry['sha256'] == check.digest(check.HERE / check.relative(mod)), f'stale snapshot: {mod}')
        check.require(len(check.HEADLINE_THEOREMS) == len(set(check.HEADLINE_THEOREMS)) == 37,
                      'headline theorem list is not 37 distinct names')
        authored = {name for entry in modules.values() for name in entry['expected_theorems']}
        missing = [name for name in check.HEADLINE_THEOREMS if name not in authored]
        check.require(not missing, f'headline theorems not authored in the audited modules: {missing}')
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
    with tempfile.TemporaryDirectory(prefix='pto1-controls-') as directory:
        build = Path(directory)
        context = check.lean_context(build)
        results = run_tests(build, context, check.compile_and_audit(build, context))
    print(json.dumps(results))
    check.validate_tamper_results(results)
