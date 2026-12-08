#!/usr/bin/env python3
"""Run semantic walls & tamper controls against `OverlapGapGluing` (`OGP1`)."""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import sys
import tempfile

sys.dont_write_bytecode = True
import check_overlap_gap_gluing as check

PRELUDE = """import OverlapGapGluing
open OverlapGapGluing
"""

# Each wall: (bad claim, counterproof of its negation, bypass attempt, error pattern of the bypass).
WALLS = {
    # A `δ = 1` stable solver cannot stay correct along the whole two-island XOR path of width 4.
    'stable_local_ogp_wall': (
        """∃ A : XorSatSystem 4 → OverlapGapGluing.Word 4,
          IsStepStable (twoIslandPath 4) A 1 ∧
          ∀ t : Fin (2 * 4 + 1),
            XorSatSystem.Sat (twoIslandSystem 4 t.val) (A (twoIslandSystem 4 t.val))""",
        """rintro ⟨A, hStable, hAll⟩
  obtain ⟨t, ht⟩ := twoIslandXorSat_traps_every_stable_algorithm A (by decide) hStable
    (hAll ⟨0, by decide⟩) (hAll ⟨2 * 4, by decide⟩)
  exact ht (hAll t)""",
        """exact ⟨fun _ => allFalseWord 4, fun _ _ => Nat.zero_le _,
    fun t => gaussianJumpSolver_valid_everywhere 4 t.val⟩""",
        r'type mismatch',
    ),
    # The Gaussian jump solver, read along the step index, is not 1-step-stable: it jumps n = 4 bits.
    'xorsat_unstable_jump_bypass': (
        """IsStepStable (⟨fun t => t.val⟩ : InterpolationPath Nat (2 * 4)) (gaussianJumpSolver 4) 1""",
        """intro hStable
  have h4 := hStable 4 (by decide)
  change OverlapGapGluing.hammingDist (gaussianJumpSolver 4 4)
    (gaussianJumpSolver 4 (4 + 1)) ≤ 1 at h4
  have hJump := gaussianJumpSolver_jumps_n 4
  omega""",
        """intro t _
  omega""",
        r'omega could not prove the goal',
    ),
    # Opposite corners of a 6 × 6 grid (Manhattan distance 10) cannot merge cones at depth 4 (2 * 4 < 10).
    'physical_2d_lightcone_linear_wall': (
        """∃ h : GridSite 6,
          InBall (L := 6) 4 ((⟨0, by decide⟩, ⟨0, by decide⟩) : Fin 6 × Fin 6) h ∧
          InBall (L := 6) 4 ((⟨5, by decide⟩, ⟨5, by decide⟩) : Fin 6 × Fin 6) h""",
        """intro hMerge
  have hBound := physical_2d_lightcone_linear_time_lower_bound (L := 6) 4 10
    ((⟨0, by decide⟩, ⟨0, by decide⟩) : Fin 6 × Fin 6)
    ((⟨5, by decide⟩, ⟨5, by decide⟩) : Fin 6 × Fin 6) (by decide) hMerge
  omega""",
        """exact ⟨((⟨2, by decide⟩, ⟨2, by decide⟩) : Fin 6 × Fin 6),
    show manhattanDist _ _ ≤ 4 by decide, show manhattanDist _ _ ≤ 4 by decide⟩""",
        r'decide',
    ),
    # No classifier reading only the T-prefix is exact for "unshattered forever".
    'finite_prefix_shattering_wall': (
        """∃ (T : Nat) (classify : (Nat → Bool) → Bool),
          ∀ tr : Nat → Bool, classify (prefixTrace T tr) = true ↔ AlwaysUnshattered tr""",
        """rintro ⟨T, classify, hExact⟩
  have hGood := (hExact unshatteredTrace).2 unshattered_holds
  rw [prefixTrace_agree T] at hGood
  exact lateShatter_fails T ((hExact (lateShatterTrace T)).1 hGood)""",
        """exact ⟨0, fun _ => true, fun _ => ⟨fun _ => unshattered_holds, fun _ => rfl⟩⟩""",
        r'type mismatch',
    ),
    # The dynamics-only OGPLaw does not entail the continuation condition.
    'evaluative_non_entails': (
        """∀ (s : OGPSystemParam) (sig : Unit → Nat → Unit → Prop),
          OGPLaw s → Becoming.Unrestricted sig""",
        'exact ogp_evaluative_non_entails.1',
        """intro s sig law
  exact law""",
        r'type mismatch.*Unrestricted',
    ),
    # OGP ⊭ P ≠ NP: a Boolean verdict OGPLaw does not read is not entailed by it.
    'ogp_not_entails_p_ne_np': (
        """∀ (s : OGPSystemParam) (pNeNP : Bool), OGPLaw s → pNeNP = true""",
        'exact ogp_obstruction_cannot_entail_p_ne_np',
        """intro s pNeNP law
  rfl""",
        r'type mismatch|rfl|definitionally',
    ),
    # The 3-context odd parity cycle has NO exact (zero-defect) global section.
    'approx_odd_cycle_zero_defect_wall': (
        """ApproxGluingCore.oddCycle3Net.HasGlobalSection""",
        'exact ApproxGluingCore.approxGluing_exact_vs_slack_one_separation.1',
        """exact ⟨fun _ => false, fun k _ => by fin_cases k <;> rfl⟩""",
        r'rfl|could not unify|unsolved goals|type mismatch',
    ),
    # Marginal (α = 1, ε = 1/2) Oplax RG defect envelope is NOT bounded above by 10.
    'marginal_oplax_rg_bounded_wall': (
        """∀ n : ℕ, ApproximateGluingOplaxRG.oplaxErrorEnvelope 1 (1 / 2) 0 n ≤ 10""",
        """intro hBound
  obtain ⟨n, hn⟩ := ApproximateGluingOplaxRG.oplaxRG_marginal_linear_accumulation_breaks_cap
    (ε := 1 / 2) (by norm_num) 0 10
  linarith [hBound n]""",
        """intro n
  norm_num""",
        r'unsolved goals|linarith|norm_num|failed',
    ),
    # A local 3-edge marginal summary cannot certify flat plaquette holonomy.
    'krw5_marginal_certifies_flat_plaquette_wall': (
        """∃ cert : ApproxGluingCore.PlaquetteEdges → Prop,
          Becoming.Kernel.Modal.Closed
            (ScaleRenormalization.RenormalizationCore.FiberRel ApproxGluingCore.plaquetteMarginal3) cert ∧
          (∀ p, ApproxGluingCore.plaquetteHolonomy p = false → cert p) ∧
          (∀ p, cert p → ApproxGluingCore.plaquetteHolonomy p = false)""",
        """rintro ⟨cert, hClosed, hComp, hSound⟩
  exact (ApproxGluingCore.plaquetteWalk_marginal_blind_to_holonomy cert hClosed).2 ⟨hComp, hSound⟩""",
        """exact ⟨fun _ => True, fun _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ => rfl⟩""",
        r'type mismatch|rfl',
    ),
    # No T-prefix-closed classifier is both sound and complete for AlwaysWithinDefectCap.
    'approx_finite_prefix_eternal_wall': (
        """∃ (T : ℕ) (cert : (ℕ → Bool) → Prop),
          Becoming.Kernel.Modal.Closed
            (fun a b => ApproximateGluingOplaxRG.approxDefectPrefix T a =
              ApproximateGluingOplaxRG.approxDefectPrefix T b) cert ∧
          (∀ u, ApproximateGluingOplaxRG.AlwaysWithinDefectCap u → cert u) ∧
          (∀ u, cert u → ApproximateGluingOplaxRG.AlwaysWithinDefectCap u)""",
        """rintro ⟨T, cert, hClosed, hComp, hSound⟩
  exact (ApproximateGluingOplaxRG.approxGluing_finite_prefix_wall T cert hClosed
    (fun _ => false) (fun _ _ => rfl)).1 ⟨hComp, hSound⟩""",
        """exact ⟨0, fun _ => True, fun _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ _ => rfl⟩""",
        r'type mismatch|rfl',
    ),
    # OplaxRGGluingLaw never entails Becoming.Unrestricted.
    'approx_evaluative_non_entails': (
        """∀ (p : ApproximateGluingOplaxRG.OplaxRGGluingParams) (sig : Unit → Nat → Unit → Prop),
          ApproximateGluingOplaxRG.OplaxRGGluingLaw p → Becoming.Unrestricted sig""",
        'exact ApproximateGluingOplaxRG.approxGluing_evaluative_not_entails.1',
        """intro p sig law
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
    base = (build / 'OverlapGapGluing.lean').read_text(encoding='utf-8')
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
        for mod in sorted(check.L1_MODULES):
            rejects(lambda: scan(prefix='import Mathlib.Tactic\n', module_name=mod),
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
        # Each L1 core is shadowed in turn by a probe that leaks `propext`; both must be refused.
        for idx, mod in enumerate(sorted(check.L1_MODULES)):
            probe = build / f'l1-control-{idx}'
            path = probe / check.relative(mod)
            path.parent.mkdir(parents=True)
            path.write_text(
                'theorem helper.proof_1 (p q : Prop) (h : p ↔ q) : p = q := propext h\n',
                encoding='utf-8',
            )
            binary, env = context
            local = (binary, {**env, 'LEAN_PATH': str(probe) + os.pathsep + env['LEAN_PATH']})
            check.clean(check.lean(local, probe, '-o', path.with_suffix('.olean'), path))
            rejects(
                lambda: check.audit_environment(probe, local, {mod: {}}, {}),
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
        passed.pop('stable_local_ogp_wall')
        rejects(lambda: check.validate_tamper_results(passed), 'tamper name mismatch')
        rejects(lambda: check.validate_tamper_results({**passed, 'renamed': 'passed'}), 'tamper name mismatch')
        rejects(
            lambda: check.validate_tamper_results({**passed, 'stable_local_ogp_wall': 'skipped'}),
            'failed tamper controls',
        )

    def receipt_mismatch():
        path = build / 'overlap-gap-gluing-verification.json'
        fresh = {
            'schema_version': 3,
            'package': 'OverlapGapGluing',
            'bridge_module': 'OverlapGapGluing',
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
        for mod in sorted(check.L1_MODULES):
            check.require(check.l1_axiom_footprint(modules, mod) == [], f'L1 axiom footprint: {mod}')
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


def run_static_tests():
    with tempfile.TemporaryDirectory(prefix='ogp1-static-controls-') as directory:
        build = Path(directory)
        base = (check.HERE / 'OverlapGapGluing.lean').read_text(encoding='utf-8')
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
            for mod in sorted(check.L1_MODULES):
                rejects(lambda: scan(prefix='import Mathlib.Tactic\n', module_name=mod),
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

        def receipt_names():
            passed = dict.fromkeys(check.MANDATORY_TAMPERS, 'passed')
            check.validate_tamper_results(passed)
            passed.pop('stable_local_ogp_wall')
            rejects(lambda: check.validate_tamper_results(passed), 'tamper name mismatch')
            rejects(lambda: check.validate_tamper_results({**passed, 'renamed': 'passed'}), 'tamper name mismatch')
            rejects(
                lambda: check.validate_tamper_results({**passed, 'stable_local_ogp_wall': 'skipped'}),
                'failed tamper controls',
            )

        def market_words():
            rejects(lambda: scan(suffix='\n-- defect budget\n'), 'forbidden market word')

        cases = {
            'lexical_injection': lexical,
            'forbidden_imports': imports,
            'source_hygiene': hygiene,
            'missing_or_renamed_tamper_receipt': receipt_names,
            'market_word_guard': market_words,
        }
        results = {}
        for name, case in cases.items():
            try:
                case()
                results[name] = 'passed'
            except (RuntimeError, ValueError, OSError) as error:
                results[name] = str(error)
        return results


if __name__ == '__main__':
    if not sys.flags.optimize or not sys.flags.dont_write_bytecode:
        os.execv(sys.executable, [sys.executable, '-B', '-O', *sys.argv])
    if '--static-only' in sys.argv[1:]:
        results = run_static_tests()
        print(json.dumps(results, indent=2))
        bad = {k: v for k, v in results.items() if v != 'passed'}
        check.require(not bad, f'failed static tamper controls: {bad}')
        sys.exit(0)
    with tempfile.TemporaryDirectory(prefix='ogp1-controls-') as directory:
        build = Path(directory)
        context = check.lean_context(build)
        results = run_tests(build, context, check.compile_and_audit(build, context))
    print(json.dumps(results))
    check.validate_tamper_results(results)
