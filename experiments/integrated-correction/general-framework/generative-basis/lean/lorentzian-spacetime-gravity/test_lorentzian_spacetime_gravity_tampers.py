#!/usr/bin/env python3
"""Run static lexical/anti-drift controls (Phase 1 `--static-only`) and full Lean audit +
semantic-wall tamper controls (Phase 2) on LorentzianSpacetimeGravity (`PGS1b`, unifying
`CFP11B`, `CFP12`, and `CFP13B`).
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
import check_lorentzian_spacetime_gravity as check

PRELUDE = '''import LorentzianSpacetimeGravity
open LorentzianSpacetimeGravity
open Becoming.Kernel.Modal Becoming.FinitePrefixFirewall OperationalSpace
open ScaleRenormalization.ContinuousTimeScaling ScaleRenormalization.RenormalizationCore
open InevitableLaws GravityAttractionBridge CFP9AnalyticFrontiers
open Filter Real
open scoped BigOperators Topology
'''

# Phase-2 semantic-wall probes preserving all walls from CFP11B, CFP12, and CFP13B.
WALLS: dict[str, tuple[str, str, str, str]] = {
    'kr_below_critical_beta_suppression_wall': (
        '''Tendsto (krToManifoldRatio 0 1 1 1 1) atTop (𝓝 0)''',
        '''intro h0
  have hc : (0 : ℝ) < 1 := one_pos
  have hlt : (0 : ℝ) < criticalBetaKR 1 := criticalBetaKR_pos hc
  obtain ⟨_, _, _, _, _, htop⟩ := kr_dominates_below_critical_beta hc hlt 1 1 1
  have hle : ∀ᶠ n : ℕ in atTop, krToManifoldRatio 0 1 1 1 1 n < 1 :=
    h0.eventually (gt_mem_nhds one_pos)
  have hge : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ krToManifoldRatio 0 1 1 1 1 n :=
    Filter.tendsto_atTop.mp htop 1
  obtain ⟨n, hn1, hn2⟩ := (hle.and hge).exists
  linarith''',
        '''obtain ⟨_, _, _, _, _, h0⟩ := kr_exponential_suppression_above_critical_beta one_pos
    lorentzianSpacetimeGravityConfigWitness.hbeta 1 1 1
  exact h0''',
        r'type mismatch',
    ),
    'conical_deficit_smooth_chart_wall': (
        '''Tendsto (fun τ : ℝ => ((1 / 2 : ℝ) * 1 * τ ^ 2) / (1 * τ ^ 2)) (𝓝[>] 0) (𝓝 (1 : ℝ))''',
        '''exact (conical_singularity_breaks_smooth_manifold_chart
    (by norm_num) (by norm_num) one_pos).2.2''',
        '''exact (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 (1 : ℝ)))''',
        r'type mismatch',
    ),
    'cheeger_colding_unconditional_wall': (
        '''∀ d b, SyntheticTCDHolds d b → b = true''',
        '''exact unconditional_lorentzian_cheeger_colding_open_boundary.2''',
        '''intro d b h
  exact h''',
        r'type mismatch',
    ),
    'higher_dim_orbit_stability_wall': (
        '''∀ (d : ℕ) (L k r₀ : ℝ), 3 ≤ d → 0 < k → 0 < r₀ →
          effPotDeriv1 d L k r₀ = 0 → 0 < effPotDeriv2 d L k r₀''',
        '''intro h
  have horb : effPotDeriv1 4 (Real.sqrt 2) 1 1 = 0 := by
    unfold effPotDeriv1
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    norm_num [hsq]
  have h0 := (stable_bound_orbit_iff_spatial_dim_three (d := 4) (by decide) one_pos one_pos horb).2.1 rfl
  have hpos := h 4 (Real.sqrt 2) 1 1 (by decide) one_pos one_pos horb
  linarith''',
        '''intro d L k r₀ hd hk hr₀ horb
  exact (stable_bound_orbit_iff_spatial_dim_three hd hk hr₀ horb).1.mpr rfl''',
        r'type mismatch',
    ),
    'perturbative_gn_zero_uv_damping_wall': (
        '''∀ (c hbar : ℝ), 0 < c → 0 < hbar →
          Tendsto (fun k : ℝ => nullConeGaussianOverlap c 0 hbar k) atTop (𝓝 0)''',
        '''intro h
  have h1 := (perturbative_GN_zero_limit_no_damping 1 1 0).2
  have h0 := h 1 1 one_pos one_pos
  have heq : (1 : ℝ) = 0 := tendsto_nhds_unique h1 h0
  norm_num at heq''',
        '''intro _ _ _ _
  exact finite_GN_null_focusing_damps_uv''',
        r'type mismatch',
    ),
    'mogni_clock_cap_subspace_wall': (
        '''∀ (c₀ C : ℝ), 0 < c₀ → ∀ (N : ℕ), AdmitsStatesBelowCap C (c₀, N)''',
        '''intro h
  obtain ⟨N₀, hDiv⟩ := mogni_wall1_clock_cap_spectral_divergence (c₀ := 1) one_pos 10
  exact (hDiv N₀ (le_refl N₀)).2 (h 1 10 one_pos N₀)''',
        '''intro c₀ C hc₀ _
  exact mogni_wall1_clock_cap_spectral_divergence hc₀ C''',
        r'type mismatch',
    ),
    'mogni_shear_commutator_focusing_wall': (
        '''∀ bg κ_comm, ClassicalBackgroundLaw bg κ_comm →
          0 ≤ effectiveNullFocusing bg.1 bg.2 κ_comm''',
        '''exact (mogni_wall2_classical_data_not_entails_zero_commutator 0 0 le_rfl le_rfl).2.2''',
        '''intro bg _ hBg
  exact mogni_wall2_shear_commutator_breaks_focusing hBg.1 hBg.2''',
        r'type mismatch',
    ),
    'mogni_identity_gluing_finite_dim_wall': (
        '''∀ (dims : ℕ → ℕ), (∀ N : ℕ, ∃ n : ℕ, N ≤ dims n) →
          ∃ B : ℝ, ∀ n : ℕ, identityGluingNormSq (dims n) ≤ B''',
        '''intro h
  obtain ⟨B, hB⟩ := h id (fun N => ⟨N, le_refl N⟩)
  obtain ⟨n, hn⟩ := mogni_wall3_unbounded_ladder_diverges id (fun N => ⟨N, le_refl N⟩) B
  exact not_le_of_gt hn (hB n)''',
        '''intro dims _
  exact ⟨0, fun n => (mogni_wall3_identity_gluing_circularity (dims n) 0).mpr⟩''',
        r'type mismatch',
    ),
    'p2_hyperbolic_indefinite_wall': (
        '''0 < deriv (deriv (fun s => lorentzPHamiltonian 2 (1 + s * 1) (0 + s * 0))) 0''',
        '''intro h
  exact not_lt_of_gt classical_p2_wave_hamiltonian_indefinite.timelike_neg h''',
        '''exact lorentzian_p_hamiltonian_strictly_convex (p := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)''',
        r'type mismatch|norm_num|failed|unsolved goals',
    ),
    'desitter_negative_ricci_zero_gap_wall': (
        '''bPlus deSitter2DSpace deSitter2DLine (0, 1 / 2) =
          bMinus deSitter2DSpace deSitter2DLine (0, 1 / 2)''',
        '''intro h
  change bPlus deSitter2DSpace deSitter2DLine (0, 1 / 2) =
    bMinus deSitter2DSpace deSitter2DLine (0, 1 / 2) at h
  have hGap := (desitter2d_negative_timelike_ricci_strict_gap (x₀ := 1 / 2)
    (by norm_num) (by norm_num)).strict_gap
  linarith''',
        '''exact (minkowskiProd_zero_busemann_gap
    (realRadarDistToDistinguishability deSitter2DSpace Prod.fst _) 0 (0, 1 / 2)).1''',
        r'type mismatch|don\'t know how to synthesize',
    ),
    'non_smooth_cheeger_colding_unentailed_wall': (
        '''∀ cfg b, TangentConeDescriptiveLaw cfg b → b = true''',
        '''exact non_smooth_sobolev_cheeger_colding_open_boundary.2''',
        '''intro cfg b h
  exact h''',
        r'type mismatch',
    ),
    'finite_scale_window_certification_wall': (
        '''∀ (ell_min ell_max : ℝ) (cert : (ℝ → ℝ) → Prop),
          0 < ell_min → ell_min ≤ ell_max →
          Closed (scaleWindowAgree ell_min ell_max) cert →
          (∀ f, EternalContinuumScale f → cert f) →
          (∀ f, cert f → EternalContinuumScale f)''',
        '''intro h
  exact ((lorentzian_spacetime_finite_window_wall (Tr := Unit) (Q := Unit) (fun _ _ => ()) 0
    (fun _ => True) (fun _ => false) (fun _ _ => rfl) (fun _ => True) (fun _ _ _ _ => trivial)
    one_pos one_ne_zero).scaleWindowImpossible (ell_min := 1) (ell_max := 2)
    one_pos (by norm_num) (fun _ => True) (fun _ _ _ _ => trivial)).2.2
    ⟨fun _ _ => trivial,
     h 1 2 (fun _ => True) one_pos (by norm_num)
       (fun _ _ _ _ => trivial) (fun _ _ => trivial)⟩''',
        '''intro _ _ cert hmin hle hC _ _ _
  exact ((lorentzian_spacetime_finite_window_wall (Tr := Unit) (Q := Unit) (fun _ _ => ()) 0
    (fun _ => True) (fun _ => false) (fun _ _ => rfl) (fun _ => True) (fun _ _ _ _ => trivial)
    one_pos one_ne_zero).scaleWindowImpossible hmin hle cert hC).1''',
        r'type mismatch',
    ),
    'finite_window_global_splitting_wall': (
        '''∀ (T : ℝ) (cert : (ℝ → ℝ) → Prop),
          0 ≤ T → Closed (ricciWindowAgree T) cert →
          (∀ f, globalNonnegRicci f → cert f) →
          (∀ f, cert f → globalNonnegRicci f)''',
        '''intro h
  exact ((lorentzian_spacetime_finite_window_wall (Tr := Unit) (Q := Unit) (fun _ _ => ()) 0
    (fun _ => True) (fun _ => false) (fun _ _ => rfl) (fun _ => True) (fun _ _ _ _ => trivial)
    one_pos one_ne_zero).ricciWindowImpossible (T := 1) zero_le_one
    (fun _ => True) (fun _ _ _ _ => trivial)).2.2
    ⟨fun _ _ => trivial,
     h 1 (fun _ => True) zero_le_one (fun _ _ _ _ => trivial) (fun _ _ => trivial)⟩''',
        '''intro T cert hT hC _ f _
  exact ((lorentzian_spacetime_finite_window_wall (Tr := Unit) (Q := Unit) (fun _ _ => ()) 0
    (fun _ => True) (fun _ => false) (fun _ _ => rfl) (fun _ => True) (fun _ _ _ _ => trivial)
    one_pos one_ne_zero).ricciWindowImpossible hT cert hC).1''',
        r'type mismatch',
    ),
    'finite_scale_window_radar_wall': (
        '''∀ (W : ℕ) (cert : (ℕ → ℝ) → Prop),
          Closed (fun f g => radarScaleTruncate W f = radarScaleTruncate W g) cert →
          (∀ f, HasVanishingSplittingExcess f → cert f) →
          (∀ f, cert f → HasVanishingSplittingExcess f)''',
        '''intro h
  exact (finite_scale_window_radar_cannot_certify 1 (fun _ => True) (fun _ _ _ _ => trivial)).1
    ⟨fun _ _ => trivial, h 1 (fun _ => True) (fun _ _ _ _ => trivial) (fun _ _ => trivial)⟩''',
        '''intro W cert hC _ _
  exact (finite_scale_window_radar_cannot_certify W cert hC).1''',
        r'type mismatch',
    ),
    'nonzero_branching_excess_chart_wall': (
        '''∀ (chart : (ℝ × ℝ) → (Fin 2 → ℝ)) (x y : ℝ × ℝ),
          0 < realRadarDist minkowski2DSpace (fun p => p.1) x y →
          (1 + (1 : ℝ) / 2) * realRadarDist minkowski2DSpace (fun p => p.1) x y ≤
            mink2DSupDist (chart x) (chart y) →
          mink2DSupDist (chart x) (chart y) ≤
            (1 + (1 : ℝ) / 4) * realRadarDist minkowski2DSpace (fun p => p.1) x y''',
        '''intro h
  have hPos : 0 < realRadarDist minkowski2DSpace (fun p => p.1) (0, 0) (1, 0) := by
    rw [realRadarDist_minkowski2D_eq]
    norm_num
  let badChart : (ℝ × ℝ) → (Fin 2 → ℝ) := fun p => ![2 * p.1, 2 * p.2]
  have hLow : (1 + (1 : ℝ) / 2) * realRadarDist minkowski2DSpace (fun p => p.1) (0, 0) (1, 0) ≤
      mink2DSupDist (badChart (0, 0)) (badChart (1, 0)) := by
    rw [realRadarDist_minkowski2D_eq]
    dsimp [badChart, mink2DSupDist]
    norm_num
  exact nonzero_branching_excess_obstruction minkowski2DTimeSpace mink2DSupDist badChart
    (0, 0) (1, 0) hPos (le_refl _) hLow (h badChart (0, 0) (1, 0) hPos hLow)''',
        '''intro chart x y hPos hLow
  exact nonzero_branching_excess_obstruction minkowski2DTimeSpace mink2DSupDist chart
    x y hPos (le_refl _) hLow''',
        r'type mismatch',
    ),
    'evaluative_independence_wall': (
        '''∀ cfg (sig : Unit → Nat → Unit → Prop),
          LorentzianSpacetimeGravityLaw cfg → Becoming.Unrestricted sig''',
        '''exact (lorentzian_spacetime_evaluative_non_entails () ()).1''',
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
            rejects(lambda: scan(suffix=f'\n-- /-\n{token} /- -/\n-- -/\n'), f'forbidden source: {token}')

    def imports() -> None:
        for injected, bad_root in (
            ('import UniversalKernel', 'UniversalKernel'),
            ('public\nimport /- x -/ all\nUniversalKernel.X', 'UniversalKernel'),
            ('meta import «UniversalKernel»', 'UniversalKernel'),
            ('import DiscreteCausalSpacetime', 'DiscreteCausalSpacetime'),
            ('import LorentzianContinuumEmergence', 'LorentzianContinuumEmergence'),
            ('import NonlinearNullConeGravity', 'NonlinearNullConeGravity'),
            ('import LorentzianSplittingTheorem', 'LorentzianSplittingTheorem'),
        ):
            rejects(lambda inj=injected: scan(prefix=inj + '\n'), f'forbidden import: {bad_root}')
        rejects(lambda: scan(prefix='import Becoming.World\n'), 'non-downward import not in allowlist')

    def hygiene() -> None:
        for term in (
            'admit', 'unsafe', '@[inline, implemented_by bad]', '@[ extern "f" ]', 'native_decide',
            'skipKernelTC', 'opaque', 'partial', 'lemma', 'private', 'class', 'instance',
            'noncomputable instance', '@[simp] private', '#eval 1', 'run_cmd pure ()',
            'elab "x" : term => sorry', 'macro "m" : term => `(0)', 'initialize x : IO.Ref Nat ← IO.mkRef 0',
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
            'row': 'PGS1b', 'package': check.PACKAGE, 'bridge_module': check.PACKAGE,
            'scope': check.SCOPE,
            'status': 'passed', 'toolchain': 'leanprover/lean4:v4.30.0-rc2',
            'allowed_axioms': sorted(check.STANDARD), 'headline_contracts_verified': True,
            'headline_contract_count': sum(len(v) for v in check.EXPECTED.values()),
            'frozen_paths_checked_untouched': True, 'tampers_checked': True,
            'upstream_cache': {'mode': 'probe'}, 'frozen': {'diff_merge_base': [], 'status': []},
            'checker_files': checker_present,
            'source_paths': {mod: (check.HERE / check.relative(mod)).relative_to(check.LEAN_ROOT).as_posix()
                             for mod in fake_modules},
            'source_sha256': {mod: entry['sha256'] for mod, entry in fake_modules.items()},
            'counts': {'theorem': 105, 'def': 50, 'type': 15},
            'modules': fake_modules,
            'tests': dict.fromkeys(check.MANDATORY_TAMPERS, 'passed'),
        }
        probe = build / 'check-only-receipt.json'
        probe.write_text(json.dumps(sample), encoding='utf-8')
        check.verify_existing_receipt(probe, sample, skip_tampers=False)
        for drift_key, drift_val in (('counts', {**sample['counts'], 'theorem': 0}),
                                     ('headline_contract_count', -1),
                                     ('upstream_cache', {'mode': 'drifted'})):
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
        print(f'{name}: {results[name]}', file=sys.stderr, flush=True)
    return results


def run_tests(build: Path, context, modules: dict) -> dict[str, str]:
    base = (build / 'LorentzianSpacetimeGravity.lean').read_text(encoding='utf-8')
    results = run_static_controls(build, base)
    mutation = build / 'Mutation.lean'

    def warning() -> None:
        mutation.write_text(base + '\ndef warnProbe (unusedArgument : Nat) : Nat := 0\n', encoding='utf-8')
        lean_rejects(context, build, mutation, base.count('\n') + 1, r'unused variable.*unusedArgument')

    def audit_probe(source: str, expected: str) -> None:
        module = 'AuditProbe'
        path = build / (module + '.lean')
        path.write_text(source, encoding='utf-8')
        check.clean(check.lean(context, build, '-o', path.with_suffix('.olean'), path))
        entry = {'header_imports': [], 'authored': {}, 'other_constants': {}, 'expected_theorems': []}
        rejects(lambda: check.audit_environment(build, context, {module: entry}, {module: {}}), expected)

    def axiom_leak() -> None:
        path = build / 'LorentzianSpacetimeGravity' / 'ForeignProbe.lean'
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text('axiom foreignFact : False\n', encoding='utf-8')
        check.clean(check.lean(context, build, '-o', path.with_suffix('.olean'), path))
        audit_probe('import LorentzianSpacetimeGravity.ForeignProbe\ntheorem fake.proof_1 : False := foreignFact\n',
                    'disallowed axioms: fake.proof_1')

    def headline_drift() -> None:
        subject = build / 'LorentzianSpacetimeGravity' / 'ContractFixture.lean'
        subject.parent.mkdir(parents=True, exist_ok=True)
        contract = build / 'ContractTest.lean'
        name = 'LorentzianSpacetimeGravity.ContractFixture.headline'
        contract.write_text(f'import LorentzianSpacetimeGravity.ContractFixture\nexample : False → False := @{name}\n',
                            encoding='utf-8')

        def compile_subject(statement: str) -> None:
            subject.write_text(f'theorem {name} : {statement}\n', encoding='utf-8')
            check.clean(check.lean(context, build, '-o', subject.with_suffix('.olean'), subject))

        compile_subject('False → False := id')
        check.verify_contracts(build, context, contract, [name])
        compile_subject('True := trivial')
        rejects(lambda: check.verify_contracts(build, context, contract, [name]), 'Type mismatch')

    def positive() -> None:
        check.require(set(modules) == set(check.EXPECTED), 'missing audited module')
        for mod, entry in modules.items():
            check.require(entry['sha256'] == check.digest(check.HERE / check.relative(mod)), f'stale snapshot: {mod}')
        check.check_frozen(check.frozen_evidence())

    phase2_cases = {
        **{name: lambda fixture=fixture: semantic_wall(context, build, fixture) for name, fixture in WALLS.items()},
        'unused_variable_warning': warning,
        'unreferenced_axiom_leak': axiom_leak,
        'unused_kernel_premise': lambda: audit_probe('theorem ignored (_h : False) : True := trivial\n',
                                                     'unused theorem premise: ignored'),
        'environment_attribute': lambda: audit_probe('@[extern "untrusted"] def badFlag : Nat := 0\n',
                                                     'forbidden constant flags: badFlag'),
        'environment_extern': lambda: audit_probe('def lateFlag : Nat := 0\nattribute [extern "f"] lateFlag\n',
                                                  'forbidden constant flags: lateFlag'),
        'environment_implemented_by': lambda: audit_probe('def fast : Nat := 1\n@[implemented_by fast] def slow : Nat := 0\n',
                                                          'forbidden constant flags: slow'),
        'environment_unsafe': lambda: audit_probe('unsafe def risky : Nat := 0\n', 'forbidden constant flags: risky'),
        'headline_type_drift': headline_drift,
        'positive_control': positive,
    }
    for name, case in phase2_cases.items():
        try:
            case()
            results[name] = 'passed'
        except (RuntimeError, ValueError, OSError) as error:
            results[name] = str(error)
        print(f'{name}: {results[name]}', file=sys.stderr, flush=True)
    check.require(set(results) == check.MANDATORY_TAMPERS, 'registered tamper coverage mismatch')
    return results


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--static-only', '--scan-only', action='store_true', dest='static_only',
                        help='Phase-1 zero-Lean static tamper controls only.')
    args = parser.parse_args()
    if args.static_only:
        with tempfile.TemporaryDirectory(prefix='pgs1b-static-controls-') as directory:
            root_file = check.HERE / check.relative(check.PACKAGE)
            base = root_file.read_text(encoding='utf-8') if root_file.is_file() else ''
            results = run_static_controls(Path(directory), base)
        print(json.dumps(results, indent=2))
        check.validate_tamper_results(results, check.STATIC_TAMPERS)
        return 0

    with tempfile.TemporaryDirectory(prefix='pgs1b-controls-') as directory:
        build = Path(directory)
        ctx = check.lean_context(build)
        modules, ctx, _ = check.compile_and_audit(build, ctx)
        results = run_tests(build, ctx, modules)
    print(json.dumps(results, indent=2))
    check.validate_tamper_results(results, check.MANDATORY_TAMPERS)
    return 0


if __name__ == '__main__':
    if not sys.flags.optimize or not sys.flags.dont_write_bytecode:
        os.execv(sys.executable, [sys.executable, '-B', '-O', *sys.argv])
    raise SystemExit(main())
