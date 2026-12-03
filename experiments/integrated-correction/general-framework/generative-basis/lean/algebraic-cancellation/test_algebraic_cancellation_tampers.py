#!/usr/bin/env python3
"""Run controls on fresh CB3 artifacts. An unrelated Lean failure is not a passing control."""
from __future__ import annotations

from copy import deepcopy
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
import check_algebraic_cancellation as check

PRELUDE = '''import AlgebraicCancellation
open AlgebraicCancellation Matrix
'''
# Each fixture specifies a false proposition, its constructive refutation, a tempting
# application at the wrong boundary, and the diagnostic that particular application owes.
WALLS = {
    'char_two_permanent_equals_det': (
        '∃ M : Matrix (Fin 2) (Fin 2) (ZMod 2), M.permanent ≠ M.det',
        'rintro ⟨M, differs⟩; exact differs (permanent_eq_det_of_charTwo M)',
        '''refine ⟨allOnes 2, ?_⟩
  rw [permanent_eq_det_of_charTwo]
  assumption''', r'assumption.*failed.*≠'),
    'polya_n2_sign_flip_escape': (
        '¬ ∃ S : Matrix (Fin 2) (Fin 2) ℤ, ∀ X, X.permanent = (hadamard S X).det',
        'intro noScale; exact noScale ⟨!![1, -1; 1, 1], polya_sign_flip_works_n2⟩',
        'exact polya_impossibility_ge_three (by decide) (by decide)', r'3 ≤ 2'),
    'grenet_det7_escape': (
        '''¬ ∃ L : Matrix (Fin 3) (Fin 3) ℤ → Matrix (Fin 7) (Fin 7) ℤ,
          IsAffineMatrixMap L ∧ ∀ X, (L X).det = X.permanent''',
        'intro noLift; exact noLift ⟨grenetMatrix3, grenetMatrix3_isAffine, grenet_det7_computes_perm3⟩',
        'exact polya_impossibility_n3 (R := ℤ) (by decide)', r'type mismatch.*polya_impossibility_n3.*⊙.*BadClaim'),
    'hom_boson_vs_fermion_split': (
        '''let ports := Function.Embedding.refl (Fin 2)
        ‖WithLp.toLp 2 (bosonicState ports)‖ = 1 → ‖WithLp.toLp 2 (fermionicState ports)‖ = 1 →
        inner ℂ (WithLp.toLp 2 (bosonicState ports))
          (WithLp.toLp 2 (tensorPowerApply hadamardBS (bosonicState ports))) =
        inner ℂ (WithLp.toLp 2 (fermionicState ports))
          (WithLp.toLp 2 (tensorPowerApply hadamardBS (fermionicState ports)))''',
        '''intro claim
  let ports := Function.Embedding.refl (Fin 2)
  have same := claim (bosonicState_norm_one ports) (fermionicState_norm_one ports)
  rw [bosonic_transition_eq_permanent, fermionic_transition_eq_det] at same
  change hadamardBS.permanent = hadamardBS.det at same
  rw [hong_ou_mandel_interference.1, hong_ou_mandel_interference.2.1] at same
  norm_num at same''',
        '''intro _ _
  rw [bosonic_transition_eq_permanent, fermionic_transition_eq_det]
  exact permanent_eq_det_of_charTwo hadamardBS''', r'(synthesize|instance).*CharP ℂ 2'),
    'burgisser_converse_wall': (
        '∀ w : ComplexityWorld, w.grh → BurgisserImplication w → w.vpNeVnp → w.npNotInPpoly',
        '''intro converse
  obtain ⟨w, grh, sep, direction, _, contained⟩ := burgisser_and_vp_ne_vnp_not_sufficient_for_boolean
  exact contained (converse w grh direction sep)''',
        '''intro w grh direction sep
  exact direction ⟨grh, sep⟩''', r'type mismatch.*(vpNeVnp|npNotInPpoly)'),
    'semantic_gap_wall': (
        '''∀ a : FormalProofArtifact Unit Unit,
          (machineView.verbal a).2 → interpretedTruth (fun _ _ => True) () a''',
        '''intro cert
  obtain ⟨_, b, _, checked, _, fails⟩ :=
    kernel_verdict_situational_for_interpreted_truth (fun _ _ => True) () () True.intro
  exact fails (cert b (checked ▸ True.intro))''',
        '''intro a checked
  exact checked''', r'type mismatch.*interpretedTruth'),
    'evaluative_independence': (
        '∀ d (sig : Unit → ℕ → Unit → Prop), AlgebraicSystemLaw d → Becoming.Unrestricted sig',
        'exact (algebraic_cancellation_firewall_not_entails () ()).1',
        '''intro d sig law
  exact law''', r'type mismatch.*Unrestricted'),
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
    # Batch the imports, keeping a separate namespace and diagnostic range for each claim.
    path = build / 'WallTest.lean'
    controls = [PRELUDE]
    for name, (claim, counterproof, _, _) in WALLS.items():
        controls.append(f'namespace {name}\ndef BadClaim : Prop := {claim}\n'
                        f'example : ¬ BadClaim := by\n  {counterproof}\nend {name}\n')
    source = '\n'.join(controls)
    path.write_text(source, encoding='utf-8')
    check.clean(check.lean(context, build, path))
    ranges = {}
    for name, (_, _, attempt, _) in WALLS.items():
        source += f'\nnamespace {name}\n'
        first = source.count('\n') + 1
        source += f'example : BadClaim := by\n  {attempt}\n'
        ranges[name] = range(first, source.count('\n') + 1)
        source += f'end {name}\n'
    path.write_text(source, encoding='utf-8')
    proc = check.lean(context, build, '--json', path)
    check.require(proc.returncode == 1 and not proc.stderr, f'unexpected Lean exit: {proc.returncode}: {proc.stderr}')
    errors = {name: [] for name in WALLS}
    for line in proc.stdout.splitlines():
        msg = json.loads(line)
        if msg['severity'] == 'error':
            owner = next((name for name, lines in ranges.items() if msg['pos']['line'] in lines), None)
            check.require(owner is not None and Path(msg['fileName']).name == path.name, f'unrelated error: {msg}')
            errors[owner].append(msg['data'])
    results = {}
    for name, messages in errors.items():
        pattern = WALLS[name][3]
        results[name] = ('passed' if messages and all(re.search(pattern, msg, re.I | re.S) for msg in messages)
                         else f'expected {pattern!r}, received {messages!r}')
        print(f'{name}: {results[name]}', file=sys.stderr, flush=True)
    return results


def run_tests(build, context, receipt):
    modules = receipt['modules']
    base = (build / 'AlgebraicCancellation.lean').read_text(encoding='utf-8')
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

        # An innocently named direct import can conceal the forbidden root.
        restricted = build / 'UniversalKernel' / 'CB3Probe.lean'
        restricted.parent.mkdir(exist_ok=True)
        restricted.write_text('def closureProbe : Nat := 0\n', encoding='utf-8')
        hop = build / 'ImportHop.lean'
        hop.write_text('import UniversalKernel.CB3Probe\n', encoding='utf-8')
        for source in (restricted, hop):
            check.clean(check.lean(context, build, '-o', source.with_suffix('.olean'), source))
        audit_probe('import ImportHop\n', 'forbidden import in closure: UniversalKernel.CB3Probe')

    def hygiene():
        for term in ('admit', 'unsafe', '@[inline, implemented_by bad]', '@[ extern "f" ]', 'native_decide',
                     'attribute [extern "f"] lateFlag', 'attribute [implemented_by fast] slow',
                     'skipKernelTC', 'opaque', 'partial', 'lemma', 'private', 'class', 'instance',
                     'noncomputable instance', '@[simp] private'):
            rejects(lambda: scan(suffix='\n' + term + '\n'), 'forbidden source')
        scan(suffix='\ntheorem byCases : Bool → True\n  | _ => trivial\ndef next (_h : True) := 0\n')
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
        passed.pop('semantic_gap_wall')
        rejects(lambda: check.validate_tamper_results(passed), 'tamper name mismatch')
        rejects(lambda: check.validate_tamper_results({**passed, 'renamed': 'passed'}), 'tamper name mismatch')
        rejects(lambda: check.validate_tamper_results({**passed, 'semantic_gap_wall': 'skipped'}),
                'failed tamper controls')

    def positive():
        check.require(set(modules) == set(check.EXPECTED), 'missing audited module')
        for mod, entry in modules.items():
            check.require(entry['sha256'] == check.digest(check.HERE / check.relative(mod)), f'stale snapshot: {mod}')
        witness_test = build / 'WitnessControl.lean'
        witness_test.write_text(PRELUDE + """
example : AlgebraicSystemLaw ⟨3, hadamardBS⟩ := (algebraicCancellationWitness () ()).holds
example : ¬ AlgebraicSystemLaw ⟨2, hadamardBS⟩ := fun h => (by decide : ¬ 3 ≤ 2) h.dimension
example : ¬ AlgebraicSystemLaw ⟨3, 1⟩ := by
  intro h
  have wrong : (1 : Matrix (Fin 2) (Fin 2) ℂ).det = -1 := h.interference.2.2
  norm_num at wrong
example (t : ℕ) : (algebraicCancellationWitness () ()).adverseEval () t () ↔ t ≠ 0 := Iff.rfl
""", encoding='utf-8')
        check.clean(check.lean(context, build, witness_test))
        check.check_frozen(check.frozen_evidence())

    def dag_sharing_and_ordered_words():
        path = build / 'DagWordTest.lean'
        path.write_text(PRELUDE + """
-- The zero and the input feed a dead product. The live sum is used twice by the output.
def shared : MonotoneArithDAG 2 :=
  let input : Program ℕ (Fin 2 × Fin 2) 2 := (Program.nil.snoc (.const 0)).snoc (.var (0, 1))
  let dead := input.snoc (.mul 0 1)
  ⟨(dead.snoc (.add 1 1)).snoc (.mul 0 0)⟩
example : shared.size = 5 := rfl
example : shared.eval (fun _ => 3) = 36 := rfl
example : shared.code.values id (fun _ => 3) 2 = 0 := rfl

def swapped : OrderedWord 2 := fun i => (i, Equiv.swap 0 1 i)
example : ncPerm (K := ℚ) 2 swapped = 1 ∧ ncDet (K := ℚ) 2 swapped = -1 := by
  have good : (∀ i, (swapped i).1 = i) ∧ Function.Bijective (fun i => (swapped i).2) :=
    ⟨fun _ => rfl, (Equiv.swap (0 : Fin 2) 1).bijective⟩
  have perm : Equiv.ofBijective (fun i => (swapped i).2) good.2 = Equiv.swap 0 1 :=
    Equiv.ext fun _ => rfl
  simp only [ncPerm, ncDet, orderedCoeff, dif_pos good, perm]
  norm_num [Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide)]

-- Reading the same two letters backwards no longer follows row order.
example : let reversed := swapped ∘ Equiv.swap 0 1
    ncPerm (K := ℚ) 2 reversed = 0 ∧ ncDet (K := ℚ) 2 reversed = 0 := by
  have bad : ¬ ∀ i, ((swapped ∘ Equiv.swap 0 1) i).1 = i := fun h => (by decide : (1 : Fin 2) ≠ 0)
    (by simpa [swapped] using h 0)
  have invalid : ¬ ((∀ i, ((swapped ∘ Equiv.swap 0 1) i).1 = i) ∧
      Function.Bijective (fun i => ((swapped ∘ Equiv.swap 0 1) i).2)) := fun h => bad h.1
  simp only [ncPerm, ncDet, orderedCoeff, dif_neg invalid, and_self]
""", encoding='utf-8')
        check.clean(check.lean(context, build, path))

    def receipt_integrity():
        # Use the current build and the completed controls. Only this control's own result is provisional.
        valid = {**receipt, 'status': 'passed', 'tampers_checked': True,
                 'tests': {**results, 'receipt_integrity': 'passed'}}
        check.check_existing(valid)
        root = check.PACKAGE
        headline = modules[root]['expected_theorems'][0]
        corruptions = [
            (('modules', root, 'authored', headline, 'axioms'), ['sorryAx'], 'disallowed axioms'),
            (('modules', root, 'header_imports'), ['UniversalKernel'], 'forbidden import'),
            (('modules', root, 'other_constants'), {}, 'incorrect other_constants_count'),
            (('modules', root, 'union_axioms'), ['sorryAx'], 'incorrect union_axioms'),
            (('error',), 'boom', 'receipt contains error'),
            (('frozen', 'status'), [' M protected'], 'dirty frozen paths'),
        ]
        for keys, value, diagnostic in corruptions:
            copy = deepcopy(valid)
            parent = copy
            for key in keys[:-1]:
                parent = parent[key]
            parent[keys[-1]] = value
            rejects(lambda: check.check_existing(copy), diagnostic)

    cases = {'lexical_injection': lexical, 'forbidden_imports': imports, 'source_hygiene': hygiene,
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
             'positive_control': positive, 'dag_sharing_and_ordered_words': dag_sharing_and_ordered_words,
             'receipt_integrity': receipt_integrity}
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
    if not sys.flags.optimize:
        import os
        os.execv(sys.executable, [sys.executable, '-B', '-O', *sys.argv])
    receipt = check.build_receipt()
    print(json.dumps(receipt['tests']))
    check.require(receipt['status'] == 'passed', receipt.get('error', 'verification failed'))
