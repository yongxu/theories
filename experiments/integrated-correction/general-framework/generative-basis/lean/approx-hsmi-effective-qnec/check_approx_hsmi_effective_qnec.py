#!/usr/bin/env python3
"""CFP15 (ApproxHSMIAndEffectiveQNEC): Phase-1 static/anti-drift/tamper checker (`--static-only`)
and Phase-2 fresh snapshot compiler, environment auditor, and semantic-wall runner.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tomllib

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
REPO_ROOT = LEAN_ROOT.parents[4]
PACKAGE = 'ApproxHSMIAndEffectiveQNEC'
RECEIPT_FILE = HERE / 'approx-hsmi-effective-qnec-verification.json'
PATH_LEAK = '/' + 'Users' + '/'

SCOPE = (
    'Weakly Curved Approximate HSMI, Unitary Bogoliubov Derivation (C04 peel), & Two-Sided '
    'Finite-Capacity Effective QNEC (CFP15, folded with CFP16, strictly 3 Mathlib axioms '
    '[Classical.choice, Quot.sound, propext], zero UniversalKernel and zero '
    'CausalMetricEquivalence imports): '
    '(1) WeaklyCurvedApproxHSMI: ApproxHSMI on VonNeumannAlgebra H with operator-norm affine '
    'defect <= eps_IR * (1 + |lam| * exp(-2*pi*t)) and irDefect = c_sigma*sigmaSq*dx^2 + '
    'c_R*|R|*dx^2, zero-defect equivalence to TypeIIIQNEC.HalfSidedModularInclusion, concrete '
    'sheared L2Real unitary witness shearedL2ApproxHSMI breaking exact HSMI for 0 < delta < pi, '
    'Mathlib HasDerivAt perturbative KMS-strip QNEC (S_rel\'\' >= -eps_IR, 2*pi*T_kk + eps_IR + '
    'delta_K >= S_out\'\'), weakly curved CLPW Type II focusing S_gen_II\'\' <= eps_IR - '
    'sigmaSq*A/(4*G) surviving whenever eps_IR <= sigmaSq*A/(4*G), and strong-curvature QFC '
    'countermodel; '
    '(2) PerturbativeBogoliubovDerivation: derives both the ApproxHSMI operator-norm defect bound '
    'via HasDerivAt / Duhamel remainder bounds on L2Real (bogPhaseOp, diagRealOp, '
    'duhamel_unitary_flow_defect_bound, duhamel_approx_hsmi_defect_bound, bogoliubovL2ApproxHSMI) '
    'AND the perturbative relative-entropy second-derivative lower bound -eps_IR and '
    'semi-convexity directly from HasDerivAt twice on unitary Bogoliubov conjugation rather than '
    'assuming an abstract scalar hEnv; '
    '(3) PerturbativeCurvedQFC (folded CFP16 Pillar 1): explicit curvedErrorBudget, '
    'PerturbativeNullCut grounded by Bogoliubov flow (bogoliubov_flow_instantiates_perturbative_null_cut), '
    'sub_expansion_shear_assists_focusing, small_curvature_neighborhood_preserves_qfc, operator-norm '
    'stability, exact flat CLPW recovery, and strong-expansion countermodel; '
    '(4) FiniteCapacityCoarseGrainedQNEC & FiniteCapacityCoarseGraining (folded CFP16 Pillar 2): '
    'planckLength^2 = 1/(4*eta_S*c^3) -> 0 as eta_S -> inf, 4th-order Taylor and O(a) Lipschitz '
    'discreteSecondDiff remainder bounds above beta_c via KRPhaseSuppression and PowersTypeIIIFactors '
    'without a -> 0, plus sub-Planck localization, subcritical beta < beta_c, and UV aliasing '
    'countermodels; '
    '(5) TwoSidedWindowAndMotherFold: U-shaped totalWindowDefect with unique optimal mesoscopic '
    'scale dx_* = (c_UV/c_IR)^(1/4)*sqrt(l_P*L_curv) achieving eps_min = 2*sqrt(c_UV*c_IR)*'
    '(l_P/L_curv) via HasDerivAt & AM-GM, dual UV/IR breakdown, and Rule-4 MotherSystem fold; '
    '(6) Root ApproxHSMIAndEffectiveQNEC: joint law, joint_wall1_bypass_wall2_approach_qfc, '
    '4D continuum QFT & strong non-perturbative QG ParamIndep walls, Boundary 1 '
    '(FinitePrefixFirewall on defect logs), and Boundary 2 (MetaethicalFirewallWitness & ParamIndep). '
    'Explicit limitations and open frontiers (Not proved): existence of a = 0 4D continuum '
    'interacting QFT (Wall 1), strong non-perturbative curved quantum gravity beyond '
    'curvedErrorBudget (Wall 2), eternal defect certification from finite observation logs, and '
    'normative orientation.'
)

EXPECTED: dict[str, list[str]] = {
    PACKAGE + '.WeaklyCurvedApproxHSMI': '''irDefect_nonneg
        irDefect_tendsto_zero
        approxHSMI_zero_defect_eq_exact
        shearPhaseFun_norm
        shearPhaseOp_zero
        shearPhaseOp_add
        star_shearPhaseOp
        shearPhaseOp_unitary
        shearPhaseOp_sub_one_opNorm_le
        shearedL2ApproxHSMI_breaks_exact_hsmi
        approx_hsmi_implies_approx_qnec
        weakly_curved_clpw_approx_qfc
        shear_focusing_margin_vs_hsmi_defect
        strong_curvature_breaks_approx_qfc_window'''.split(),
    PACKAGE + '.PerturbativeBogoliubovDerivation': '''diagRealOp_opNorm_le
        star_diagRealOp
        bogPhaseOp_unitary
        bogPhaseOp_hasDerivAt
        duhamel_unitary_flow_defect_bound
        duhamel_approx_hsmi_defect_bound
        bogoliubov_derives_l2_approx_hsmi
        bogoliubov_conjugation_second_deriv_bound
        bogoliubov_derives_approx_qnec_lower_bound
        l2_bogoliubov_derives_hsmi_and_qnec_bound'''.split(),
    PACKAGE + '.PerturbativeCurvedQFC': '''curvedErrorBudget_nonneg
        cutAreaDD_eq_einstein_split
        cutSGenDD_add_cutSRelDD
        perturbative_curved_cut_realizes_approx_hsmi
        bogoliubov_flow_instantiates_perturbative_null_cut
        sub_expansion_shear_assists_focusing
        small_curvature_neighborhood_preserves_qfc
        perturbative_approx_hsmi_operator_bound
        flat_stationary_limit_recovers_exact_clpw_qfc
        strong_expansion_tidal_defect_breaks_perturbative_qfc'''.split(),
    PACKAGE + '.FiniteCapacityCoarseGrainedQNEC': '''planck_length_from_finite_entropy_capacity
        discreteSecondDiff_ge_of_deriv4_bound
        finite_capacity_coarse_qnec_uv_bound
        sub_planck_uv_window_breaks_effective_qnec
        subcritical_kr_phase_destroys_coarse_window'''.split(),
    PACKAGE + '.FiniteCapacityCoarseGraining': '''finite_capacity_fixes_planck_area_and_newton_G
        symm_second_diff_le_of_second_deriv_le
        discrete_second_diff_between_bounds
        discrete_second_diff_qnec_error_bound
        coarse_grained_dimensionless_error_shrinks
        finite_capacity_window_powers_cocycle_and_approx_qnec
        sub_planck_aliasing_breaks_discrete_qnec'''.split(),
    PACKAGE + '.TwoSidedWindowAndMotherFold': '''two_sided_effective_window_optimal_scale
        two_sided_window_nonempty_iff
        breakdown_at_both_uv_and_ir_walls
        effectiveWindowMotherSystem_holds'''.split(),
    PACKAGE: '''approxHSMIEffectiveQNECLaw_holds
        approxHSMIEffectiveQNECLaw_inhabited
        joint_wall1_bypass_wall2_approach_qfc
        effective_window_cannot_entail_4d_continuum_qft
        perturbative_curved_qfc_cannot_entail_strong_nonperturbative_qg
        finite_window_defect_logs_never_certify_eternal_effective_law
        approx_hsmi_evaluative_non_entails
        approx_hsmi_cannot_entail_target'''.split(),
}

ZERO_AXIOM_EXPECTED: frozenset[str] = frozenset()
CLASSICAL_ALLOWED: frozenset[str] = frozenset({'Classical.choice', 'Quot.sound', 'propext'})
STANDARD = set(CLASSICAL_ALLOWED)
CONTRACTS = 'HeadlineContracts.lean'
CHECKER_FILES = (
    'check_approx_hsmi_effective_qnec.py',
    'test_approx_hsmi_effective_qnec_tampers.py',
    CONTRACTS,
)

STATIC_TAMPERS = frozenset('''lexical_injection forbidden_imports source_hygiene
    anti_drift_gate_positive_controls char_literal_positive_control
    missing_or_renamed_tamper_receipt check_only_receipt_mismatch
    absolute_path_leak'''.split())

PHASE2_EXTRA_TAMPERS = frozenset('''unused_variable_warning unreferenced_axiom_leak
    unused_kernel_premise environment_attribute environment_extern
    environment_implemented_by environment_unsafe headline_type_drift
    positive_control'''.split())

SEMANTIC_WALL_TAMPERS = frozenset('''strong_curvature_qfc_wall
    strong_expansion_qfc_wall
    sub_planck_uv_window_wall
    uv_aliasing_discrete_qnec_wall
    subcritical_kr_phase_wall
    finite_window_certification_wall
    evaluative_independence_wall'''.split())

MANDATORY_TAMPERS = STATIC_TAMPERS | PHASE2_EXTRA_TAMPERS | SEMANTIC_WALL_TAMPERS

FROZEN_LEAN = (
    'GenerativeCore.lean',
    'lean-toolchain',
    'becoming/Becoming/Kernel',
    'operational-space/OperationalSpace',
    'infinite-dim-operational/InfiniteDimOperational',
    'infinite-dim-operational/InfiniteDimOperational.lean',
    'quantum-ontic-foundations/QuantumOnticFoundations',
    'quantum-ontic-foundations/QuantumOnticFoundations.lean',
    'quantum-uniqueness/QuantumUniqueness',
    'quantum-uniqueness/QuantumUniqueness.lean',
    'quantum-deep-foundations/QuantumDeepFoundations',
    'quantum-deep-foundations/QuantumDeepFoundations.lean',
    'quantum-frontier-foundations/QuantumFrontierFoundations',
    'quantum-frontier-foundations/QuantumFrontierFoundations.lean',
    'cfp9-analytic-quantum-frontiers/CFP9AnalyticFrontiers',
    'cfp9-analytic-quantum-frontiers/CFP9AnalyticFrontiers.lean',
    'gravity-attraction-bridge/GravityAttractionBridge',
    'gravity-attraction-bridge/GravityAttractionBridge.lean',
    'lorentzian-spacetime-gravity/LorentzianSpacetimeGravity',
    'lorentzian-spacetime-gravity/LorentzianSpacetimeGravity.lean',
    'typeiii-qnec/TypeIIIQNEC',
    'typeiii-qnec/TypeIIIQNEC.lean',
)
FROZEN_REPO = (
    'papers/CATALOG.json',
    'papers/README.md',
    '_process/FOUNDATION-FREEZE-v1.json',
)

FORBIDDEN = (
    r'\b(?:sorry|admit|axiom|unsafe|native_decide|opaque|partial)\b',
    r'skipKernelTC',
    r'@\s*\[[^\]]*\b(?:implemented_by|extern)\b',
    r'\b(?:lemma|private|class|instance)\b',
    r'\bset_option\s+(?:warningAsError|linter\.)',
    r'\b(?:have|let)\s+_\s*:=',
    r'#\s*(?:eval|reduce|exit)\b',
    r'\b(?:run_cmd|elab|macro|initialize)\b',
    r'\b(?:def|abbrev|structure|inductive)\s+(?:FiberSplit|ParamIndep|FinitePrefix\w*)\b',
)
CHAR_LITERAL = re.compile(r"(?<![\w'])'(?:[^'\\\n]|\\(?:x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}|[^\n]))'")
EXTERNAL_STD_ROOTS = frozenset({'Init', 'Std', 'Lean', 'Mathlib'})
FORBIDDEN_IMPORT_ROOTS = frozenset({
    'UniversalKernel',
    'CausalMetricEquivalence',
    'CFP9DiscreteGaugeGravity',
})
ALLOWED_DOWNWARD_IMPORTS = frozenset({
    'Becoming.Kernel.Modal',
    'Becoming.FinitePrefixFirewall',
    'OperationalSpace.Base',
    'InevitableLaws.HorizonThermodynamicsAndGravity',
    'QuantumFrontierFoundations.AlgebraicQFTAndModularFlow',
    'QuantumFrontierFoundations.ObserverCrossedProductAndCausalSets',
    'CFP9AnalyticFrontiers.PowersTypeIIIFactors',
    'CFP9AnalyticFrontiers.UnifiedMotherLaw',
    'GravityAttractionBridge.RaychaudhuriToEinstein',
    'GravityAttractionBridge.QuantumFocusingAndQNEC',
    'LorentzianSpacetimeGravity.FourDimAndSyntheticTCD',
    'TypeIIIQNEC.HalfSidedModularInclusion',
    'TypeIIIQNEC.ConnesCocycleAndKMSStrip',
    'TypeIIIQNEC.ArakiQNECAndCLPWBridge',
    'Wall2QuantumGravityNoGo.ShearHSMINoGo',
})


def require(condition, message):
    if not condition:
        raise RuntimeError(str(message))


def relative(module: str) -> Path:
    return Path(*module.split('.')).with_suffix('.lean')


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def validate_tamper_results(tampers: dict, expected_names: frozenset[str] = MANDATORY_TAMPERS) -> None:
    require(isinstance(tampers, dict), 'tamper results must be a dictionary')
    missing, unknown = expected_names - tampers.keys(), tampers.keys() - expected_names
    require(not missing and not unknown,
            f'tamper name mismatch: missing={sorted(missing)}, unknown={sorted(unknown)}')
    failed = {name: status for name, status in tampers.items() if status != 'passed'}
    require(not failed, f'failed tamper controls: {failed}')


def strip_comments_lexical(source: str) -> str:
    masked = list(source)
    index = depth = 0
    string = line = False
    while index < len(source):
        char = source[index]
        pair = source[index:index + 2]
        width = 1
        if line:
            line = char != '\n'
        elif depth:
            if pair in ('/-', '-/'):
                depth += 1 if pair == '/-' else -1
                width = 2
        elif string:
            if char == '\\':
                width = min(2, len(source) - index)
            elif char == '"':
                string = False
        elif pair == '--':
            line = True
            width = 2
        elif pair == '/-':
            depth = 1
            width = 2
        elif char == '"':
            string = True
        elif char == "'" and (literal := CHAR_LITERAL.match(source, index)):
            width = literal.end() - index
        else:
            index += 1
            continue
        for pos in range(index, index + width):
            if masked[pos] != '\n':
                masked[pos] = ' '
        index += width
    require(not depth and not string, 'unterminated block comment or string')
    return ''.join(masked)


def check_import(name: str) -> None:
    root = name.split('.')[0]
    require(root not in FORBIDDEN_IMPORT_ROOTS, f'forbidden import: {name}')


def check_direct_import(name: str) -> None:
    check_import(name)
    root = name.split('.')[0]
    if root in EXTERNAL_STD_ROOTS or root == PACKAGE:
        return
    require(name in ALLOWED_DOWNWARD_IMPORTS, f'non-allowlisted direct import: {name}')


def scan_source(path: Path) -> str:
    raw = path.read_text(encoding='utf-8')
    require(PATH_LEAK not in raw, f'{path.name}: absolute machine path leak')
    code = strip_comments_lexical(raw)
    for pattern in FORBIDDEN:
        match = re.search(pattern, code, re.M)
        require(not match, f'{path.name}: forbidden source: {match and match.group().strip()}')
    for name in re.findall(r'\bimport\s+(?:all\s+)?([\w.«»]+)', code):
        check_direct_import(name.replace('«', '').replace('»', ''))
    for header in re.findall(r'\btheorem\s+(.*?)(?::=|\bwhere\b)', code, re.S):
        require(not re.search(r'[(\{⦃]\s*(?:\w+\s+)*_h\w*\b', header),
                f'{path.name}: underscore hypothesis in public theorem: {header.split()[0]}')
    return code


def checked(args, **options):
    proc = subprocess.run(args, capture_output=True, text=True, **options)
    require(proc.returncode == 0, f'{args[0]} exited {proc.returncode}:\n{proc.stdout}{proc.stderr}')
    return proc.stdout


def verify_tracked_paths(cwd: Path, paths: tuple[str, ...]) -> None:
    for rel in paths:
        out = checked(['git', 'ls-files', '-z', '--', rel], cwd=cwd)
        require(bool(out.split('\0')[:-1]), f'frozen path matches zero tracked files under {cwd}: {rel}')


def frozen_evidence() -> dict:
    def git_lean(*args):
        return checked(['git', *args], cwd=LEAN_ROOT)

    def git_repo(*args):
        return checked(['git', *args], cwd=REPO_ROOT)

    verify_tracked_paths(LEAN_ROOT, FROZEN_LEAN)
    verify_tracked_paths(REPO_ROOT, FROZEN_REPO)
    return {
        'main': git_repo('rev-parse', 'main').strip(),
        'head': git_repo('rev-parse', 'HEAD').strip(),
        'frozen_lean_paths': list(FROZEN_LEAN),
        'frozen_repo_paths': list(FROZEN_REPO),
        'diff_merge_base': (
            git_lean('diff', '--no-renames', '--name-only', '-z', 'main...HEAD', '--', *FROZEN_LEAN).split('\0')[:-1] +
            git_repo('diff', '--no-renames', '--name-only', '-z', 'main...HEAD', '--', *FROZEN_REPO).split('\0')[:-1]
        ),
        'diff_main_tip': (
            git_lean('diff', '--no-renames', '--name-only', '-z', 'main', 'HEAD', '--', *FROZEN_LEAN).split('\0')[:-1] +
            git_repo('diff', '--no-renames', '--name-only', '-z', 'main', 'HEAD', '--', *FROZEN_REPO).split('\0')[:-1]
        ),
        'status': (
            git_lean('status', '--porcelain=v1', '--no-renames', '-z', '--untracked-files=all',
                     '--', *FROZEN_LEAN).split('\0')[:-1] +
            git_repo('status', '--porcelain=v1', '--no-renames', '-z', '--untracked-files=all',
                     '--', *FROZEN_REPO).split('\0')[:-1]
        ),
    }


def check_frozen(evidence: dict) -> None:
    require(not evidence['diff_merge_base'] and not evidence['status'],
            f"branch edits or dirty frozen paths: {evidence['diff_merge_base'] + evidence['status']}")


def workspace_source_map() -> dict[str, Path]:
    cfg = tomllib.loads((LEAN_ROOT / 'lakefile.toml').read_text(encoding='utf-8'))
    prefix_to_dir = {}
    for lib in cfg.get('lean_lib', []):
        src_dir = (LEAN_ROOT / lib['srcDir']).resolve()
        for root in lib.get('roots', [lib['name']]):
            prefix_to_dir[root] = src_dir
    return prefix_to_dir


def resolve_workspace_lean(mod_name: str, source_map: dict[str, Path]) -> Path | None:
    if mod_name.split('.')[0] == PACKAGE:
        candidate = (HERE / relative(mod_name)).resolve()
        return candidate if candidate.exists() else None
    parts = mod_name.split('.')
    for k in range(len(parts), 0, -1):
        prefix = '.'.join(parts[:k])
        if prefix in source_map:
            candidate = source_map[prefix] / Path(*parts).with_suffix('.lean')
            if candidate.exists():
                return candidate
    return None


def resolve_module_path(mod: str, pillar_dirs: list[Path]) -> Path | None:
    rel = relative(mod)
    local = (HERE / rel).resolve()
    if local.is_file():
        return local
    for pdir in pillar_dirs:
        candidate = (pdir / rel).resolve()
        if candidate.is_file():
            return candidate
    return None


def verify_static_imports(codes: list[str], source_map: dict[str, Path],
                          pillar_dirs: list[Path] | None = None,
                          allow_unmerged: bool = False) -> list[str]:
    resolved = []
    for code in codes:
        for raw_imp in re.findall(r'\bimport\s+(?:all\s+)?([\w.«»]+)', code):
            imp = raw_imp.replace('«', '').replace('»', '')
            check_direct_import(imp)
            if imp.split('.')[0] in EXTERNAL_STD_ROOTS:
                resolved.append(imp)
                continue
            if imp.split('.')[0] == PACKAGE:
                target = resolve_module_path(imp, pillar_dirs or [])
                if target is None and allow_unmerged:
                    resolved.append(f'{imp} (unmerged_share_pending)')
                    continue
                require(target is not None and target.is_file(), f'unresolved local import target: {imp}')
                resolved.append(imp)
                continue
            target = resolve_workspace_lean(imp, source_map)
            require(target is not None and target.is_file(), f'unresolved import target: {imp}')
            resolved.append(imp)
    return sorted(set(resolved))


def load_anti_drift_gates():
    gate_path = REPO_ROOT / 'tools/research/tests/test_anti_drift_gates.py'
    require(gate_path.is_file(), f'anti-drift gate module not found: {gate_path}')
    spec = importlib.util.spec_from_file_location('cfp14_anti_drift_gates', gate_path)
    require(spec is not None and spec.loader is not None, 'anti-drift gate module not loadable')
    gates = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = gates
    spec.loader.exec_module(gates)
    return gates


def run_anti_drift_gates(sources: dict[str, Path]) -> dict:
    gates = load_anti_drift_gates()
    files = [(relative(mod).as_posix(), path.read_text(encoding='utf-8'))
             for mod, path in sources.items()]
    theorems = gates.scan_theorems(files)
    declarations = gates.scan_declarations(files)
    root_text = sources[PACKAGE].read_text(encoding='utf-8') if PACKAGE in sources else ''
    scope_text = SCOPE.strip()
    findings = {
        'gate2_underscore_premises': sorted(map(list, gates.find_underscore_premises(theorems))),
        'gate3a_empty_firewall2': sorted(map(list, gates.find_empty_firewall2(theorems))),
        'gate3b_tuple_conjunctions': sorted(map(list, gates.find_tuple_conjunctions(theorems))),
        'gate3c_firewall_boilerplate': sorted(map(list, gates.find_new_firewall_boilerplate(declarations))),
        'gate4_admission_card': [] if (
            len(scope_text) >= 80
            and not gates.LAYER_TAG_ONLY_RE.match(scope_text)
            and gates.LIMITATION_RE.search(
                scope_text + '\n' + root_text[:4000] + '\n' + gates._checker_scope(Path(__file__).resolve())
            )
        ) else [PACKAGE],
    }
    require(len(theorems) > 0, 'anti-drift gates scanned no theorems')
    planted = [(
        'planted/Positive.lean',
        f'namespace {PACKAGE}\n'
        'theorem planted_surplus (n : Nat) (_h : n = n) : True := trivial\n'
        'theorem planted_not_entails (b : Bool) : True := trivial\n'
        'theorem planted_quad (a : Nat) : a = a ∧ a = a ∧ a = a ∧ a = a := ⟨rfl, rfl, rfl, rfl⟩\n'
        'def plantedFirewall : Nat := 0\n'
        f'end {PACKAGE}\n',
    )]
    planted_theorems = gates.scan_theorems(planted)
    controls = {
        'gate2': bool(gates.find_underscore_premises(planted_theorems)),
        'gate3a': bool(gates.find_empty_firewall2(planted_theorems)),
        'gate3b': bool(gates.find_tuple_conjunctions(planted_theorems)),
        'gate3c': bool(gates.find_new_firewall_boilerplate(gates.scan_declarations(planted))),
    }
    require(all(controls.values()), f'anti-drift gate positive control did not fire: {controls}')
    offenders = {gate: hits for gate, hits in findings.items() if hits}
    require(not offenders, f'anti-drift gate findings: {offenders}')
    return {
        'gate_module': 'tools/research/tests/test_anti_drift_gates.py',
        'theorems_scanned': len(theorems),
        'declarations_scanned': len(declarations),
        'findings': findings,
        'positive_controls': controls,
    }


def verify_static_contracts(path: Path, expected: list[str]) -> list[str]:
    code = scan_source(path)
    examples = re.split(r'^example\s*:\s*', code, flags=re.M)
    require(all(not line.strip() or line.startswith(('import ', 'open ')) for line in examples[0].splitlines()),
            'unexpected contract preamble')
    names = []
    for example in examples[1:]:
        match = re.search(r':=\s*@([\w.]+)\s*\Z', example)
        require(match is not None, f'expected a direct theorem reference in contract: {example[:80]!r}')
        names.append(match[1])
    require(sorted(names) == sorted(expected),
            f'headline contract coverage mismatch: extra={sorted(set(names) - set(expected))}, '
            f'missing={sorted(set(expected) - set(names))}')
    return names


def static_only(skip_tampers: bool = False, pillar_dirs: list[Path] | None = None,
                strict_pillars: bool = False) -> int:
    """Phase-1 zero-Lean static verification (`EXACT_LEAN=0`)."""
    pdirs = [p.resolve() for p in (pillar_dirs or [])]
    report: dict = {
        'row': 'CFP15',
        'mode': 'static_only',
        'exact_lean': 0,
        'package': PACKAGE,
        'bridge_module': PACKAGE,
        'python_optimize': bool(sys.flags.optimize),
        'scope': SCOPE,
        'status': 'failed',
        'toolchain': None,
        'checker_files': {},
        'source_paths': {},
        'source_sha256': {},
        'unmerged_pillars_pending': [],
        'resolved_imports': [],
        'headline_contract_count': 0,
        'counts': {},
        'zero_axiom_expected': sorted(ZERO_AXIOM_EXPECTED),
        'classical_allowed_axioms': sorted(CLASSICAL_ALLOWED),
        'anti_drift_gates': {},
        'static_tampers': {},
        'frozen_paths_checked_untouched': False,
    }
    try:
        require(len(SCOPE) >= 80, 'scope shorter than 80 characters')
        report['toolchain'] = (LEAN_ROOT / 'lean-toolchain').read_text(encoding='utf-8').strip()
        for name in CHECKER_FILES:
            p = HERE / name
            if name == CONTRACTS and not strict_pillars and not p.is_file():
                continue
            require(p.is_file(), f'missing checker file: {p}')
            require(PATH_LEAK not in p.read_text(encoding='utf-8'), f'{name}: absolute path leak')
            report['checker_files'][name] = digest(p)

        sources: dict[str, Path] = {}
        missing_pillars: list[str] = []
        for mod in EXPECTED:
            found_path = resolve_module_path(mod, pdirs)
            if found_path is None:
                require(not strict_pillars, f'missing Lean module: {HERE / relative(mod)}')
                missing_pillars.append(mod)
            else:
                sources[mod] = found_path

        report['unmerged_pillars_pending'] = missing_pillars
        report['source_paths'] = {mod: relative(mod).as_posix() for mod in sources}
        scanned_codes: list[str] = []
        counts = {'theorem': 0, 'def': 0, 'type': 0}
        for mod, path in sources.items():
            code = scan_source(path)
            scanned_codes.append(code)
            report['source_sha256'][mod] = digest(path)
            for kind in re.findall(
                r'^(?:noncomputable\s+)?(theorem|def|abbrev|structure|inductive)\s+[\w.\']+',
                code, re.M
            ):
                counts[{'abbrev': 'def', 'structure': 'type', 'inductive': 'type'}.get(kind, kind)] += 1
            declared = set(re.findall(r'^(?:noncomputable\s+)?theorem\s+([\w.\']+)', code, re.M))
            missing = set(EXPECTED[mod]) - declared
            require(not missing, f'{mod}: missing expected theorem text: {sorted(missing)}')

        expected_full = [PACKAGE + '.' + name for mod in EXPECTED for name in EXPECTED[mod]]
        if strict_pillars:
            contracts_path = HERE / CONTRACTS
            require(contracts_path.is_file(), f'missing {CONTRACTS}')
            contracts_code = scan_source(contracts_path)
            scanned_codes.append(contracts_code)
            require(len(expected_full) > 0, 'EXPECTED theorem list is empty')
            verify_static_contracts(contracts_path, expected_full)
            report['headline_contract_count'] = len(expected_full)
        report['counts'] = counts

        source_map = workspace_source_map()
        report['resolved_imports'] = verify_static_imports(
            scanned_codes, source_map, pillar_dirs=pdirs, allow_unmerged=bool(missing_pillars)
        )
        if sources:
            report['anti_drift_gates'] = run_anti_drift_gates(sources)

        report['frozen'] = frozen_evidence()
        check_frozen(report['frozen'])
        report['frozen_paths_checked_untouched'] = True

        if not skip_tampers:
            from test_approx_hsmi_effective_qnec_tampers import run_static_controls
            with tempfile.TemporaryDirectory(prefix='cfp14-static-') as temp:
                base = sources[PACKAGE].read_text(encoding='utf-8') if PACKAGE in sources else ''
                report['static_tampers'] = run_static_controls(Path(temp), base)
            validate_tamper_results(report['static_tampers'], STATIC_TAMPERS)

        report['status'] = 'static_passed'
    except (OSError, RuntimeError, ValueError, KeyError, ImportError) as error:
        report['status'] = 'failed'
        report['error'] = str(error)
    print(json.dumps(report, ensure_ascii=False, indent=2))
    return int(report['status'] != 'static_passed')


# --- Phase 2: Full Lean snapshot build, environment audit, and semantic-wall tampers ---

def lean_context(build: Path, jobs: int = 1):
    toolchain = (LEAN_ROOT / 'lean-toolchain').read_text().strip()
    env = dict(os.environ)
    env.pop('LEAN_PATH', None)
    base = checked(['lake', '+' + toolchain, 'env', 'printenv', 'LEAN_PATH'], cwd=LEAN_ROOT, env=env).strip()
    env['LEAN_PATH'] = os.pathsep.join((str(build), base))
    binary = str(Path(checked(['lean', '+' + toolchain, '--print-prefix'], cwd=LEAN_ROOT).strip()) / 'bin/lean')
    return binary, env, int(jobs)


def lean(context, build: Path, *args):
    binary, env, jobs = context
    return subprocess.run([binary, f'-j{jobs}', '-DwarningAsError=true', *args], cwd=build, env=env,
                          capture_output=True, text=True)


def clean(proc):
    output = proc.stdout + proc.stderr
    require(proc.returncode == 0 and not re.search(r'\b(?:warning|error):', output), output)
    return proc.stdout


AUDIT = r'''import Lean
IMPORTS
open Lean Elab Command Meta in
#eval show CommandElabM Unit from do
  let env ← getEnv
  for dep in env.header.moduleNames do
    if dep.getRoot == `UniversalKernel || dep.getRoot == `CausalMetricEquivalence || dep.getRoot == `CFP9DiscreteGaugeGravity then
      throwError "forbidden import in closure: {dep}"
  for mod in #[MODULES] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "missing header {mod}"
    for imp in data.imports do
      IO.println s!"I\t{mod}\t{imp.module}"
    for name in data.constNames do
      let some cinfo := env.find? name | throwError "missing constant {name}"
      if Lean.isExtern env name || (Lean.Compiler.getImplementedBy? env name).isSome || cinfo.isUnsafe then
        throwError "forbidden constant flags: {name}"
      let kind ← match cinfo with
        | .thmInfo info => do
          unless name.isInternal do
            liftTermElabM do
              lambdaTelescope info.value fun args body => do
                for arg in args do
                  let decl ← arg.fvarId!.getDecl
                  if (← isProp decl.type) && !body.containsFVar arg.fvarId! then
                    unless ← args.anyM (fun other => do return (← inferType other).containsFVar arg.fvarId!) do
                      throwError "unused theorem premise: {name} : {decl.userName}"
          pure "theorem"
        | .defnInfo _ => pure "def"
        | .inductInfo _ => pure "inductive"
        | .ctorInfo _ => pure "ctor"
        | .recInfo _ => pure "recursor"
        | _ => throwError "forbidden constant kind: {name}"
      let axs ← liftCoreM <| Lean.collectAxioms name
      IO.println s!"C\t{mod}\t{name}\t{kind}\t{String.intercalate "," (axs.toList.map Name.toString)}"
'''


def lake_no_build_check(targets: list[str], lean_root: Path = LEAN_ROOT) -> tuple[bool, str]:
    toolchain = (lean_root / 'lean-toolchain').read_text().strip()
    env = dict(os.environ)
    env.pop('LEAN_PATH', None)
    proc = subprocess.run(['lake', '+' + toolchain, 'build', '--no-build', *targets],
                          cwd=lean_root, env=env, capture_output=True, text=True)
    return proc.returncode == 0, (proc.stdout + proc.stderr)


def compute_lake_file_hashes(paths: list[Path], context) -> dict[Path, str]:
    binary, env, _ = context
    lines = ['import Lake.Build.Trace', 'open Lake in', '#eval show IO Unit from do']
    for idx, p in enumerate(paths):
        escaped = str(p).replace('\\', '\\\\').replace('"', '\\"')
        lines.append(f'  let h{idx} ← computeFileHash "{escaped}"')
        lines.append(f'  IO.println s!"{idx}\\t{{h{idx}.toString}}"')
    proc = subprocess.run([binary, '--stdin'], input='\n'.join(lines) + '\n',
                          env=env, capture_output=True, text=True)
    require(proc.returncode == 0, f'Lake.computeFileHash failed:\n{proc.stdout}{proc.stderr}')
    out = {}
    for line in proc.stdout.splitlines():
        if '\t' in line:
            k, v = line.split('\t', 1)
            if k.isdigit():
                out[paths[int(k)]] = v.strip()
    require(len(out) == len(paths), f'missing Lake file hashes: got {len(out)} of {len(paths)}')
    return out


def verify_leaf_oleans_against_traces(targets: list[str], ws_lib: Path, context) -> dict[str, str]:
    olean_paths = [ws_lib / Path(*mod.split('.')).with_suffix('.olean') for mod in targets]
    for mod, op in zip(targets, olean_paths):
        require(op.exists(), f'missing cached upstream .olean for {mod}: {op}')
    actual_hashes = compute_lake_file_hashes(olean_paths, context)
    verified = {}
    for mod, op in zip(targets, olean_paths):
        trace_path = op.with_suffix('.trace')
        require(trace_path.exists(), f'missing Lake trace for {mod}: {trace_path}')
        trace = json.loads(trace_path.read_text(encoding='utf-8'))
        outputs = trace.get('outputs', {}).get('o', [])
        expected_entries = [e[:-len('.olean')] for e in outputs if isinstance(e, str) and e.endswith('.olean')]
        require(len(expected_entries) >= 1, f'missing .olean output hash in Lake trace for {mod}')
        expected_hash = expected_entries[0]
        actual_hash = actual_hashes[op]
        require(actual_hash == expected_hash,
                f'leaf .olean hash mismatch for {mod}: disk={actual_hash} != trace={expected_hash}')
        sidecar = op.with_name(op.name + '.hash')
        if sidecar.exists():
            sidecar_hash = sidecar.read_text(encoding='utf-8').strip()
            require(actual_hash == sidecar_hash,
                    f'leaf .olean hash mismatch vs sidecar for {mod}: disk={actual_hash} != sidecar={sidecar_hash}')
        verified[mod] = actual_hash
    return verified


def build_upstream_in_snapshot(build: Path, context, root_modules: list[str], source_map: dict,
                               ws_lib: Path | None = None):
    binary, orig_env, jobs = context
    strip_lib = (ws_lib or (LEAN_ROOT / '.lake/build/lib/lean')).resolve()
    filtered = [p for p in orig_env['LEAN_PATH'].split(os.pathsep) if p and Path(p).resolve() != strip_lib]
    env = dict(orig_env)
    env['LEAN_PATH'] = os.pathsep.join(filtered)
    built = set()

    def ensure_mod(mod_name: str):
        if mod_name in built or mod_name.split('.')[0] == PACKAGE:
            return
        check_import(mod_name)
        rel_olean = Path(*mod_name.split('.')).with_suffix('.olean')
        src = resolve_workspace_lean(mod_name, source_map)
        if src is None:
            built.add(mod_name)
            return
        if (build / rel_olean).exists():
            built.add(mod_name)
            return
        code = strip_comments_lexical(src.read_text(encoding='utf-8'))
        for imp in re.findall(r'\bimport\s+(?:all\s+)?([\w.«»]+)', code):
            ensure_mod(imp.replace('«', '').replace('»', ''))
        rel_lean = Path(*mod_name.split('.')).with_suffix('.lean')
        snap = build / rel_lean
        snap.parent.mkdir(parents=True, exist_ok=True)
        snap.write_bytes(src.read_bytes())
        out = build / rel_olean
        out.parent.mkdir(parents=True, exist_ok=True)
        print(f'building upstream {mod_name} into temp snapshot...', file=sys.stderr, flush=True)
        proc = subprocess.run([binary, f'-j{jobs}', '-o', str(rel_olean), str(rel_lean)],
                              cwd=build, env=env, capture_output=True, text=True)
        require(proc.returncode == 0, f'upstream {mod_name} snapshot build failed:\n{proc.stdout}{proc.stderr}')
        built.add(mod_name)

    for mod in root_modules:
        ensure_mod(mod)
    return (binary, env, jobs), sorted(built)


def verify_or_rebuild_upstream(build: Path, context, root_sources: list[str]):
    source_map = workspace_source_map()
    direct_upstream = sorted({
        imp.replace('«', '').replace('»', '')
        for code in root_sources
        for imp in re.findall(r'\bimport\s+(?:all\s+)?([\w.«»]+)', code)
        if imp.replace('«', '').replace('»', '').split('.')[0] != PACKAGE
        and resolve_workspace_lean(imp.replace('«', '').replace('»', ''), source_map) is not None
    })
    for mod in direct_upstream:
        check_direct_import(mod)
    ws_lib = (LEAN_ROOT / '.lake/build/lib/lean').resolve()
    ok, _out = lake_no_build_check(direct_upstream)
    if ok:
        try:
            leaf_hashes = verify_leaf_oleans_against_traces(direct_upstream, ws_lib, context)
            digests = {}
            for mod in direct_upstream:
                src = resolve_workspace_lean(mod, source_map)
                op = ws_lib / Path(*mod.split('.')).with_suffix('.olean')
                digests[mod] = {
                    'lean_sha256': digest(src),
                    'olean_sha256': digest(op),
                    'lake_uint64_hash': leaf_hashes[mod],
                }
            return context, {
                'mode': 'lake_no_build_and_leaf_trace_verified',
                'rehash_enabled': False,
                'leaf_olean_bytes_matched_trace': True,
                'hash_kind': 'lake_uint64_trace_plus_sha256_recorded',
                'direct_upstream_targets': direct_upstream,
                'direct_upstream_digests': digests,
            }
        except RuntimeError:
            pass
    new_ctx, rebuilt = build_upstream_in_snapshot(build, context, direct_upstream, source_map)
    return new_ctx, {
        'mode': 'temp_snapshot_rebuilt',
        'rehash_enabled': True,
        'leaf_olean_bytes_matched_trace': False,
        'direct_upstream_targets': direct_upstream,
        'rebuilt_workspace_modules': rebuilt,
    }


def declaration_lines(code: str) -> dict[str, tuple[str, int]]:
    lines = {}
    for lineno, line in enumerate(code.splitlines(), start=1):
        m = re.match(r'^(?:noncomputable\s+)?(theorem|def|abbrev|structure|inductive)\s+([\w.\']+)', line)
        if m:
            kind, name = m.groups()
            lines[PACKAGE + '.' + name] = (kind, lineno)
    return lines


def verify_contracts(build: Path, context, path: Path, expected: list[str]) -> None:
    verify_static_contracts(path, expected)
    clean(lean(context, build, path))


def compile_and_audit(build: Path, context):
    modules = {}
    declarations = {}
    decl_lines = {}
    scanned_codes = []
    for module in EXPECTED:
        source = build / relative(module)
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_bytes((HERE / relative(module)).read_bytes())
        code = scan_source(source)
        scanned_codes.append(code)
        found = declaration_lines(code)
        declarations[module] = {name: kind for name, (kind, _) in found.items()}
        decl_lines[module] = {name: lineno for name, (_, lineno) in found.items()}
        modules[module] = {
            'file': relative(module).as_posix(),
            'sha256': digest(source),
            'header_imports': [],
            'expected_theorems': [PACKAGE + '.' + name for name in EXPECTED[module]],
            'authored': {},
            'other_constants': {},
        }
    context, upstream_info = verify_or_rebuild_upstream(build, context, scanned_codes)
    for module in EXPECTED:
        path = relative(module)
        print(f'compiling {module}...', file=sys.stderr, flush=True)
        clean(lean(context, build, '-o', path.with_suffix('.olean'), path))
    audit_environment(build, context, modules, declarations, decl_lines)
    return modules, context, upstream_info


def audit_environment(build: Path, context, modules: dict, declarations: dict, decl_lines=None) -> None:
    driver = build / 'CFP14Audit.lean'
    driver.write_text(
        AUDIT.replace('IMPORTS', '\n'.join('import ' + mod for mod in modules))
             .replace('MODULES', ', '.join('`' + mod for mod in modules)),
        encoding='utf-8',
    )
    output = clean(lean(context, build, driver))
    for line in output.splitlines():
        tag, mod, *fields = line.split('\t')
        entry = modules[mod]
        if tag == 'I':
            name, = fields
            check_import(name)
            entry['header_imports'].append(name)
        else:
            require(tag == 'C', f'unexpected audit line: {line}')
            name, kind, axiom_text = fields
            axioms = sorted(axiom_text.split(',')) if axiom_text else []
            require(set(axioms) <= STANDARD, f'disallowed axioms: {name}: {axioms}')
            group = entry['authored'] if name in declarations[mod] else entry['other_constants']
            require(name not in group, f'duplicate audit entry: {name}')
            record = {'kind': kind, 'axioms': axioms}
            if decl_lines and name in decl_lines.get(mod, {}):
                record['line'] = decl_lines[mod][name]
            group[name] = record
    audited = set()
    for mod, entry in modules.items():
        authored = entry['authored']
        for name, kind in declarations[mod].items():
            require(authored.get(name, {}).get('kind') == {'abbrev': 'def', 'structure': 'inductive'}.get(kind, kind),
                    f'missing or wrong declaration: {name}')
        for name in entry['expected_theorems']:
            require(authored.get(name, {}).get('kind') == 'theorem', f'missing headline theorem: {name}')
            if name in ZERO_AXIOM_EXPECTED:
                require(authored[name]['axioms'] == [],
                        f'zero-axiom theorem gained axioms: {name}: {authored[name]["axioms"]}')
        require(entry['header_imports'], f'missing imports: {mod}')
        local = {name for name in entry['header_imports'] if name.split('.')[0] == PACKAGE}
        require(local <= audited, f'{mod}: import not freshly built before its consumer: {local - audited}')
        audited.add(mod)
        entry['authored_theorem_count'], entry['authored_def_count'], entry['authored_type_count'] = (
            sum(item['kind'] == kind for item in authored.values()) for kind in ('theorem', 'def', 'inductive'))
        entry['union_axioms'] = sorted({ax for group in (authored, entry['other_constants'])
                                        for item in group.values() for ax in item['axioms']})


def verify_existing_receipt(existing_path: Path, receipt: dict, skip_tampers: bool = False) -> None:
    require(existing_path.is_file(), f'missing receipt for --check-only: {existing_path}')
    existing = json.loads(existing_path.read_text(encoding='utf-8'))
    require(isinstance(existing, dict), f'malformed receipt JSON for --check-only: {existing_path}')
    require(existing.get('status') == 'passed',
            f"--check-only receipt status not passed: {existing.get('status')!r}")
    for key in ('row', 'package', 'bridge_module', 'scope', 'toolchain', 'allowed_axioms',
                'headline_contracts_verified', 'headline_contract_count',
                'frozen_paths_checked_untouched', 'upstream_cache',
                'checker_files', 'source_paths', 'source_sha256', 'counts', 'modules'):
        require(existing.get(key) == receipt.get(key), f'--check-only receipt drift on {key}')
    existing_frozen = {k: v for k, v in (existing.get('frozen') or {}).items() if k not in ('main', 'head')}
    receipt_frozen = {k: v for k, v in (receipt.get('frozen') or {}).items() if k not in ('main', 'head')}
    require(existing_frozen == receipt_frozen, '--check-only receipt drift on frozen')
    if not skip_tampers:
        require(existing.get('tampers_checked') is True and existing.get('tests') == receipt.get('tests'),
                '--check-only receipt drift on tests')


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--static-only', '--scan-only', action='store_true', dest='static_only',
                        help='Phase-1 zero-Lean static, anti-drift Gate 2-4, and static tamper checks.')
    parser.add_argument('--pillar-dir', action='append', type=Path, default=[],
                        help='Optional package directory containing unmerged pillar .lean files.')
    parser.add_argument('--strict-pillars', action='store_true',
                        help='Require all pillar .lean modules and root module in --static-only.')
    parser.add_argument('--skip-tampers', action='store_true')
    parser.add_argument('--with-tampers', action='store_false', dest='skip_tampers',
                        help='Phase-2: explicitly enable all mandatory and semantic-wall tampers (default).')
    parser.add_argument('--check-only', action='store_true',
                        help='Phase-2: verify fresh build and compare against existing receipt without overwriting.')
    parser.add_argument('--jobs', type=int, default=1)
    args = parser.parse_args()

    if args.static_only:
        return static_only(
            skip_tampers=args.skip_tampers,
            pillar_dirs=args.pillar_dir,
            strict_pillars=args.strict_pillars,
        )

    receipt = {
        'row': 'CFP15',
        'package': PACKAGE,
        'bridge_module': PACKAGE,
        'scope': SCOPE,
        'utc': datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%SZ'),
        'status': 'failed',
        'python_optimize': bool(sys.flags.optimize),
        'toolchain': (LEAN_ROOT / 'lean-toolchain').read_text().strip(),
        'allowed_axioms': sorted(STANDARD),
        'zero_axiom_expected': sorted(ZERO_AXIOM_EXPECTED),
        'headline_contracts_verified': False,
        'frozen_paths_checked_untouched': False,
        'tampers_checked': False,
    }
    try:
        expected_full = [PACKAGE + '.' + name for mod in EXPECTED for name in EXPECTED[mod]]
        require(len(expected_full) > 0, 'EXPECTED theorem list is empty')
        sources = {mod: (HERE / relative(mod)).resolve() for mod in EXPECTED}
        receipt['anti_drift_gates'] = run_anti_drift_gates(sources)
        with tempfile.TemporaryDirectory(prefix='cfp14-') as temp:
            build = Path(temp)
            context = lean_context(build, jobs=args.jobs)
            receipt['checker_files'] = {name: digest(HERE / name) for name in CHECKER_FILES}
            receipt['modules'], context, receipt['upstream_cache'] = compile_and_audit(build, context)
            receipt['source_paths'] = {
                mod: (HERE / relative(mod)).relative_to(LEAN_ROOT).as_posix()
                for mod in receipt['modules']
            }
            receipt['source_sha256'] = {
                mod: entry['sha256']
                for mod, entry in receipt['modules'].items()
            }
            contracts = build / CONTRACTS
            contracts.write_bytes((HERE / CONTRACTS).read_bytes())
            verify_contracts(build, context, contracts, [name for mod in receipt['modules'].values()
                                                         for name in mod['expected_theorems']])
            require(digest(contracts) == receipt['checker_files'][CONTRACTS], 'contract snapshot mismatch')
            receipt['headline_contracts_verified'] = True
            receipt['headline_contract_count'] = sum(len(v) for v in EXPECTED.values())
            receipt['counts'] = {
                kind: sum(mod['authored_' + kind + '_count'] for mod in receipt['modules'].values())
                for kind in ('theorem', 'def', 'type')
            }
            if not args.skip_tampers:
                from test_approx_hsmi_effective_qnec_tampers import run_tests
                receipt['tests'] = run_tests(build, context, receipt['modules'])
                validate_tamper_results(receipt['tests'], MANDATORY_TAMPERS)
                receipt['tampers_checked'] = True
            for name, initial in receipt['checker_files'].items():
                require(digest(HERE / name) == initial, f'verification harness changed: {name}')
            for mod, entry in receipt['modules'].items():
                require(entry['sha256'] == digest(HERE / relative(mod)), f'source changed while checking: {mod}')
            receipt['frozen'] = frozen_evidence()
            check_frozen(receipt['frozen'])
            receipt['frozen_paths_checked_untouched'] = True
            if args.check_only:
                verify_existing_receipt(RECEIPT_FILE, receipt, args.skip_tampers)
            receipt['status'] = 'passed'
    except (OSError, RuntimeError, ValueError, KeyError, ImportError) as error:
        receipt['status'] = 'failed'
        receipt['error'] = str(error)
    if receipt['status'] == 'passed' and not args.skip_tampers and not args.check_only:
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=HERE, delete=False) as out:
            json.dump(receipt, out, ensure_ascii=False, indent=2, sort_keys=True)
            out.write('\n')
        os.replace(out.name, RECEIPT_FILE)
    print(json.dumps({key: value for key, value in receipt.items() if key != 'modules'}, indent=2))
    return int(receipt['status'] != 'passed')


if __name__ == '__main__':
    if not sys.flags.optimize or not sys.flags.dont_write_bytecode:
        os.execv(sys.executable, [sys.executable, '-B', '-O', *sys.argv])
    raise SystemExit(main())
