#!/usr/bin/env python3
"""Run mandatory tamper controls on fresh CFP3 artifacts. An unrelated Lean failure is not a passing control."""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import sys
import tempfile

sys.dont_write_bytecode = True
import check_inevitable_laws as check

WALLS = {
    'mixed_bath_saturation': (
        '''import InevitableLaws.WaveParticleComplementarity
open InevitableLaws QuantumOperatorLayer CausalFlowPhysics
''',
        '''∀ ω : DensityState (Fin 2),
          fringeVisibility czFamily ω ^ 2 + pathDistinguishability czFamily czFamily_isUnitary ω ^ 2 = 1''',
        '''intro allBaths
  exact ne_of_lt strict_mixed_bath_duality_witness.2.2 (allBaths (DensityState.maxMixed (Fin 2)))''',
        '''intro ω
  have h := englert_wave_particle_inequality czFamily czFamily_isUnitary ω
  linarith''',
        r'linarith failed',
    ),
    'hbar_scale_entailment': (
        '''import InevitableLaws.UncertaintyAndFourier
open InevitableLaws QuantumOperatorLayer
''',
        '''∀ (ρ : DensityState (Fin 2)) (hbar : ℝ),
          DimensionlessUncertaintyLaw ρ hbar → hbar = 1''',
        'exact hbar_scale_firewall 1',
        '''intro ρ hbar law
  exact law''',
        r'type mismatch',
    ),
    'rayleigh_jeans_equipartition_cap': (
        '''import InevitableLaws.PlanckQuantizationAndRadiation
open InevitableLaws
''',
        '''∀ (β hbar ω : ℝ), 0 < β → 0 < hbar → 0 < ω →
          planckMeanEnergy β hbar ω = 1 / β''',
        '''intro eqAll
  exact ne_of_lt (planck_strictly_below_equipartition zero_lt_one zero_lt_one zero_lt_one).2
    (eqAll 1 1 1 zero_lt_one zero_lt_one zero_lt_one)''',
        '''intro β hbar ω hb hh hw
  have h := planck_strictly_below_equipartition hb hh hw
  linarith''',
        r'linarith failed',
    ),
    'null_cone_antisymmetric_wall': (
        '''import InevitableLaws.HorizonThermodynamicsAndGravity
open InevitableLaws
open scoped Matrix
''',
        '''∀ (M : SpacetimeTensor),
          (∀ k : Fin 4 → ℝ, IsNullVector k → k ⬝ᵥ (M *ᵥ k) = 0) →
          ∃ f : ℝ, M = f • minkowskiEta''',
        '''intro allMat
  let A : SpacetimeTensor := Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 1 then (1 : ℝ) else if i.val = 1 ∧ j.val = 0 then (-1 : ℝ) else 0
  have hnull : ∀ k : Fin 4 → ℝ, IsNullVector k → k ⬝ᵥ (A *ᵥ k) = 0 := by
    intro k _
    simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_four]
    norm_num
    ring
  obtain ⟨f, hf⟩ := allMat A hnull
  have h01 := congrFun (congrFun hf 0) 1
  norm_num [A, minkowskiEta] at h01''',
        '''intro M hnull
  apply (null_cone_vanishing_iff_proportional_eta M ?_).mp hnull
  assumption''',
        r'Mᵀ = M',
    ),
    'periodic_primality_classifier': (
        '''import InevitableLaws.PrimesAndArithmeticIncompatibility
open InevitableLaws
''',
        '''∃ cert : ℕ → Prop,
          (∀ n, Nat.Prime n → cert (n % 6)) ∧ (∀ n, cert (n % 6) → Nat.Prime n)''',
        '''rintro ⟨cert, hcert⟩
  exact (periodic_additive_projection_blind_to_primality 6 (by decide)).2.2.2 cert hcert''',
        '''refine ⟨fun _ => True, fun _ _ => trivial, fun n _ => ?_⟩
  assumption''',
        r'Nat\.Prime',
    ),
    'evaluative_independence': (
        '''import InevitableLaws
open InevitableLaws
''',
        '''∀ d (sig : Unit → Nat → Unit → Prop),
          InevitableLawsDomainLaws d → Becoming.Unrestricted sig''',
        'exact (inevitable_laws_firewall_not_entails () ()).1',
        '''intro d sig law
  exact law''',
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
    check.require(proc.returncode == 1 and not proc.stderr,
                  f'unexpected Lean exit: {proc.returncode}: {proc.stderr}')
    diagnostics = [json.loads(line) for line in proc.stdout.splitlines()]
    errors = [msg for msg in diagnostics if msg['severity'] == 'error']
    check.require(
        errors and all(msg['pos']['line'] >= first_line and Path(msg['fileName']).name == path.name for msg in errors),
        f'unrelated error: {diagnostics}',
    )
    check.require(all(re.search(pattern, msg['data'], re.I | re.S) for msg in errors), f'wrong error: {errors}')


def semantic_wall(context, build, fixture):
    prelude, claim, counterproof, attempt, diagnostic = fixture
    path = build / 'WallTest.lean'
    control = f'{prelude}\ndef BadClaim : Prop := {claim}\nexample : ¬ BadClaim := by\n  {counterproof}\n'
    path.write_text(control, encoding='utf-8')
    check.clean(check.lean(context, build, path))
    path.write_text(control + f'example : BadClaim := by\n  {attempt}\n', encoding='utf-8')
    lean_rejects(context, build, path, control.count('\n') + 1, diagnostic)


def run_tests(build, context, modules):
    base = (build / 'InevitableLaws' / 'PrimesAndArithmeticIncompatibility.lean').read_text(encoding='utf-8')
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
        # Silently drop field `b` from SampleBundle while keeping its name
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
        check.require((check.LEAN_ROOT / 'quantum-operator-layer/QuantumOperatorLayer.lean').exists(),
                      'missing QuantumOperatorLayer.lean')
        check.check_frozen(ev)
        rejects(lambda: check.check_frozen({**ev, 'diff_merge_base': ['papers/CATALOG.json']}),
                'branch edits or dirty frozen paths: [\'papers/CATALOG.json\']')
        rejects(lambda: check.check_frozen({**ev, 'status': [' M papers/README.md']}),
                'branch edits or dirty frozen paths')
        rejects(lambda: check.verify_tracked_paths(check.REPO_ROOT, ('papers/DOES_NOT_EXIST.json',)),
                'matches zero tracked files')

    def upstream_cache_control():
        # 1. Cold-cache snapshot build of a synthetic upstream workspace module copied under its module path
        #    (verifies no Lean frontend `-R` root error and proves poisoned workspace cache is bypassed).
        with tempfile.TemporaryDirectory(prefix='cfp3-cold-') as tmp:
            troot = Path(tmp)
            src_root = troot / 'src_lib'
            (src_root / 'ColdMod').mkdir(parents=True)
            (src_root / 'ColdMod' / 'Leaf.lean').write_text('def ColdMod.val : Nat := 42\n', encoding='utf-8')
            (src_root / 'ColdMod' / 'Mid.lean').write_text(
                'import ColdMod.Leaf\ntheorem ColdMod.check : ColdMod.val = 42 := rfl\n', encoding='utf-8'
            )
            snap_build = troot / 'snap'
            snap_build.mkdir()
            binary, orig_env, jobs = context
            # Put a stale/poisoned ColdMod.Leaf.olean on a fake workspace cache dir; verify stripping ignores it
            poison_dir = troot / 'poison'
            (poison_dir / 'ColdMod').mkdir(parents=True)
            (poison_dir / 'ColdMod' / 'Leaf.olean').write_bytes(b'CORRUPT_STALE_OLEAN')
            cold_env = dict(orig_env)
            cold_env['LEAN_PATH'] = os.pathsep.join((str(snap_build), str(poison_dir), orig_env['LEAN_PATH']))
            new_ctx, rebuilt = check.build_upstream_in_snapshot(
                snap_build, (binary, cold_env, jobs), ['ColdMod.Mid'], {'ColdMod': src_root},
                ws_lib=poison_dir,
            )
            check.require(str(poison_dir.resolve()) not in new_ctx[1]['LEAN_PATH'], 'poison cache not stripped')
            check.require(rebuilt == ['ColdMod.Leaf', 'ColdMod.Mid'], f'unexpected rebuilt list: {rebuilt}')
            check.require((snap_build / 'ColdMod' / 'Mid.olean').exists(), 'cold snapshot missing Mid.olean')
            # Verify consumer compiles against freshly rebuilt snapshot
            consumer = snap_build / 'Consumer.lean'
            consumer.write_text('import ColdMod.Mid\nexample : ColdMod.val = 42 := ColdMod.check\n', encoding='utf-8')
            check.clean(check.lean(new_ctx, snap_build, consumer))
        # 2. Accepted-cache byte-mutation control: replacing `.olean` bytes while retaining intact
        #    `.trace` and `.olean.hash` sidecars MUST be rejected by `verify_leaf_oleans_against_traces`.
        ws_lib = (check.LEAN_ROOT / '.lake/build/lib/lean').resolve()
        real_olean = ws_lib / 'ProjectionAudit' / 'Core.olean'
        real_trace = ws_lib / 'ProjectionAudit' / 'Core.trace'
        real_hash = ws_lib / 'ProjectionAudit' / 'Core.olean.hash'
        check.require(real_olean.exists() and real_trace.exists(), 'missing ProjectionAudit/Core cache fixture')
        with tempfile.TemporaryDirectory(prefix='cfp3-accepted-') as tmp:
            fake_lib = Path(tmp)
            (fake_lib / 'ProjectionAudit').mkdir(parents=True)
            dst_olean = fake_lib / 'ProjectionAudit' / 'Core.olean'
            dst_trace = fake_lib / 'ProjectionAudit' / 'Core.trace'
            dst_hash = fake_lib / 'ProjectionAudit' / 'Core.olean.hash'
            dst_olean.write_bytes(real_olean.read_bytes())
            dst_trace.write_bytes(real_trace.read_bytes())
            if real_hash.exists():
                dst_hash.write_bytes(real_hash.read_bytes())
            # Untouched artifact + trace passes
            check.verify_leaf_oleans_against_traces(['ProjectionAudit.Core'], fake_lib, context)
            # Mutate 1 byte of `.olean` while leaving `.trace` and `.olean.hash` untouched -> MUST reject
            raw = bytearray(dst_olean.read_bytes())
            raw[-1] ^= 0xFF
            dst_olean.write_bytes(bytes(raw))
            rejects(
                lambda: check.verify_leaf_oleans_against_traces(['ProjectionAudit.Core'], fake_lib, context),
                'leaf .olean hash mismatch',
            )
        # 3. Stale/missing target check via `lake build --no-build --rehash`
        ok, _ = check.lake_no_build_check(['NonExistentStaleTargetCFP3'])
        check.require(not ok, 'lake --no-build --rehash unexpectedly accepted a nonexistent target')

    def receipt_names():
        passed = dict.fromkeys(check.MANDATORY_TAMPERS, 'passed')
        check.validate_tamper_results(passed)
        passed.pop('mixed_bath_saturation')
        rejects(lambda: check.validate_tamper_results(passed), 'tamper name mismatch')
        rejects(lambda: check.validate_tamper_results({**passed, 'renamed': 'passed'}), 'tamper name mismatch')
        rejects(lambda: check.validate_tamper_results({**passed, 'mixed_bath_saturation': 'skipped'}),
                'failed tamper controls')

    def positive():
        check.require(set(modules) == set(check.EXPECTED), 'missing audited module')
        for mod, entry in modules.items():
            check.require(entry['sha256'] == check.digest(check.HERE / check.relative(mod)), f'stale snapshot: {mod}')
        check.check_frozen(check.frozen_evidence())

    cases = {
        'lexical_injection': lexical,
        'forbidden_imports': imports,
        'source_hygiene': hygiene,
        **{name: lambda fixture=fixture: semantic_wall(context, build, fixture) for name, fixture in WALLS.items()},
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
        'upstream_cache_stale_and_cold': upstream_cache_control,
        'missing_or_renamed_tamper_receipt': receipt_names,
        'positive_control': positive,
    }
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
    with tempfile.TemporaryDirectory(prefix='cfp3-controls-') as directory:
        build = Path(directory)
        context = check.lean_context(build)
        modules, context, _ = check.compile_and_audit(build, context)
        results = run_tests(build, context, modules)
    print(json.dumps(results))
    check.validate_tamper_results(results)
