#!/usr/bin/env python3
"""CFP5: rebuild a fresh source snapshot of QuantumUniqueness, audit its Lean environment, then run tamper controls."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
PACKAGE = 'QuantumUniqueness'

SCOPE = (
    'Machine-checked post-quantum obstructions on NSBox / gbitBip paired with a conditional '
    'locally-tomographic self-dual Bloch-ball EPR criterion and QuantumL3 reference witnesses: '
    '(1) Local Orthogonality (LO_1 PR-box blindness vs two-copy PR⊗PR LO_2 refutation 5/4 > 1, '
    'isotropic threshold 4/√5 - 1, Tsirelson compatibility on the specific 5-event clique lo2Clique, '
    'and quantum projective LO); '
    '(2) Depolarized van Dam Information Causality biconditional (SatisfiesDepolarizedVanDamIC ↔ '
    '|CHSH| ≤ 2√2) bridged to FrontierB prBoxState, plus Allcock et al. (2009) asymmetric witness '
    'allcockBiasedBox passing depolarized IC while exceeding the Uffink quadratic bound (221/200 > 1); '
    '(3) Boxworld dynamical triviality (single-gbit D_4 symmetry, 16-ray dual-cone separability, '
    'no reversible product-to-PR or CHSH > 2 generation vs quantum bellPrepUnitary CHSH = 2√2); '
    '(4) Entropic obstruction (prBoxState pure nonzero measurement entropy log 2, Short-Wehner '
    'no_consistent_causal_entropy_on_prBox, ClassicalJointPRDist refutation vs quantum Reeb-Wolf balance); '
    '(5) Conditional Bloch-ball uniqueness (Lorentz-cone self-duality, Householder pure-state '
    'transitivity, D=1,2,3 isometries, and IsSelfDualAnsatzEPRCandidate / local-tomography EPR '
    'ansatz forcing D = 3 and excluding D = 4 under QuantumUniquenessLaw). '
    'What is not proved / outside this formalization: no NSBox → BallVec D or NSBox → ℂ^2 '
    'derivation is claimed inside Lean (Bloch-ball geometry and IsSelfDualAnsatzEPRCandidate are '
    'explicit ansatz inputs); SatisfiesDepolarizedVanDamIC is strictly weaker than full IC/quantum '
    'realizability (allcockBiasedBox); almost_quantum_lo_boundary_firewall, '
    'almost_quantum_static_law_cannot_separate, and quantum_uniqueness_open_frontier_wall are '
    '0-axiom logical ParamIndep boundary schemas rather than Lean constructions of \\tilde{Q} \\ Q '
    'tables or d > 2 Jordan/contextuality classifications; EmpiricalPrefixMonitor checks exact '
    'NSBox CHSH tables against 2√2 (not finite-sample error bars, LO_2, or tomography) and never '
    'certifies eternal realization; and QuantumUniquenessLaw never entails Becoming.Unrestricted.'
)

EXPECTED = {
    PACKAGE + '.LocalOrthogonality': '''
        prBox_satisfies_lo1 lo2Clique_pairwise_lo lo2Clique_prBox_sum
        prBox_two_copies_violates_lo2 lo2Clique_iso_sum isotropic_lo2_threshold
        tsirelson_satisfies_lo2_clique quantum_projective_satisfies_lo
        uniformBox_satisfies_staticLOAndTsirelson almost_quantum_lo_boundary_firewall
        almost_quantum_static_law_cannot_separate
    '''.split(),
    PACKAGE + '.InformationCausality': '''
        prBoxTable_chsh_eq_four isotropicBox_chsh_eq prBoxState_matches_prBoxTable
        depolarize_nsBox_isotropic vanDam_tree_bias_eq log2_sub_binEnt_ge_half_sq
        depolarized_vanDam_ic_iff_tsirelson depolarized_ic_implies_chsh_le_tsirelson
        prBox_violates_depolarized_ic_at_depth_one allcockBiasedBox_chsh_eq
        allcock_biased_box_passes_depolarized_ic_exceeds_uffink
    '''.split(),
    PACKAGE + '.EntropicObstruction': '''
        gbit_vertex_measEnt_zero gbit_center_measEnt_log2 prBox_isExtremeState
        prBox_pure_state_nonzero_measEnt no_consistent_causal_entropy_on_prBox
        classical_single_bit_entropy_witness quantum_tsirelson_information_causality_bound
        shannonEnt_le_log_card shannonEnt_subadd prBox_joint_dist_contradiction
        quantum_composite_reeb_wolf_balance quantum_satisfies_causal_entropy_balance
    '''.split(),
    PACKAGE + '.BlochBallUniqueness': '''
        ball_baseNorm_eq ball_isSeparated ballGPT_self_dual
        ballOrthogonalChannel_inv ballGPT_orthogonal_pure_transitive
        ballGPT_continuous_reversible_ge_two ballGPT_one_iso_classicalBit
        ballGPT_two_iso_realRebit ballGPT_three_iso_complexQubit
        ballBip_pairing_unique ballEPRMat_self_pairing
        selfDual_ballBip_epr_forces_D_eq_three
        selfDual_ansatz_epr_candidate_forces_D_eq_three
        selfDual_bilinear_epr_forces_D_eq_three
        ballEPRMat_D3_is_selfDual_ansatz_candidate
        ballBip_D3_bell_basis_orthonormal ballBip_D3_chiral_exclusion
    '''.split(),
    PACKAGE + '.BoxworldDynamicalTriviality': '''
        gbit_isExtremeState_iff gbit_revAuto_is_d4 gbit_no_continuous_revAuto_path
        gbitBip_every_effect_separable gbitBip_sixteen_rays_extreme
        revAuto_maps_extreme_effect_ray zeroRayCount_prodVertex zeroRayCount_prBoxState
        gbitBip_no_reversible_entangling_gate gbitBip_revAuto_maps_prodVertex_to_prodVertex
        gbitBip_revAuto_preserves_separable gbitBip_no_product_to_nonlocal_chsh
        quantum_has_reversible_entangling_gate boxworld_vs_quantum_dynamical_contrast
    '''.split(),
    PACKAGE: '''
        quantumUniquenessLaw_inhabited quantumUniquenessLaw_forces_tsirelson_and_dim
        quantumUniquenessLaw_iso_lo2_clique quantumUniquenessLaw_preserves_gbit_separability
        quantumUniquenessLaw_forbids_dim_four quantumUniquenessLaw_forbids_prBox_state
        prBox_inadmissible_under_uniqueness_law prBox_joint_ic_and_entropy_refutation
        empirical_prefix_monitor_sound_never_certifies
        quantum_uniqueness_firewall1_prefix_wall quantum_uniqueness_open_frontier_wall
        quantum_uniqueness_firewall_not_entails quantum_uniqueness_param_indep_firewall
    '''.split(),
}

EXPECTED_PROJECTION_BUNDLES = frozenset({
    'QuantumUniquenessLaw',
})

ZERO_AXIOM_THEOREMS = (
    'QuantumUniqueness.almost_quantum_static_law_cannot_separate',
    'QuantumUniqueness.quantum_uniqueness_open_frontier_wall',
)

STANDARD = {'Classical.choice', 'Quot.sound', 'propext'}
CONTRACTS = 'HeadlineContracts.lean'
CHECKER_FILES = ('check_quantum_uniqueness.py', 'test_quantum_uniqueness_tampers.py', CONTRACTS)

MANDATORY_TAMPERS = frozenset('''
    lexical_injection forbidden_imports source_hygiene
    unused_variable_warning unreferenced_axiom_leak unused_kernel_premise
    environment_attribute environment_extern environment_implemented_by
    environment_unsafe char_literal_positive_control headline_type_drift
    bundle_field_drop frozen_paper_catalog_guard
    missing_or_renamed_tamper_receipt check_only_receipt_mismatch
    gate3a_empty_firewall2_rejected gate3b_tuple_conjunction_rejected
    gate3b_prop_bundle_without_param_rejected gate3b_law_trivial_field_rejected
    pr_box_ic_wall pr_box_lo2_wall pr_box_entropy_wall
    boxworld_reversible_entangling_wall bloch_ball_dim4_epr_wall
    uniqueness_law_dim4_wall almost_quantum_static_separation_wall
    evaluative_independence_wall
    def_mutation_prbox_uniform def_mutation_ballepr_zero
    positive_control
'''.split())

FROZEN_LEAN = (
    'becoming/Becoming/Kernel',
    'operational-space/OperationalSpace',
    'umegaki-dpi',
    'quantum-operator-layer',
    'quantum-multi-body',
    'layer-joins',
    'causal-flow-physics',
    'causal-space-projection',
    'inevitable-laws',
    'frontier-b',
    'projection-audit',
    'lakefile.toml',
    'periphery-manifest.json',
)
FROZEN_REPO = (
    'papers/CATALOG.json',
    'papers/README.md',
)
FROZEN_SHA_ANCHORS_LEAN = (
    'lakefile.toml',
    'periphery-manifest.json',
    'becoming/Becoming/Kernel/Modal.lean',
    'operational-space/OperationalSpace/Base.lean',
    'projection-audit/ProjectionAudit/Core.lean',
    'frontier-b/FrontierB/PostQuantumUniversality.lean',
)

FORBIDDEN = (
    r'\b(?:sorry|admit|axiom|unsafe|native_decide|opaque|partial)\b',
    r'skipKernelTC',
    r'@\s*\[[^\]]*\b(?:implemented_by|extern)\b',
    r'\b(?:lemma|private|class|instance)\b',
    r'\bset_option\s+(?:warningAsError|linter\.)',
)
DECLARATION_PATTERN = r"(?m)^(?:noncomputable\s+)?(theorem|def|abbrev|structure|inductive)\s+([\w.']+)"
CHAR_LITERAL = re.compile(r"(?<![\w'])'(?:[^'\\\n]|\\(?:x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}|[^\n]))'")
LIMITATION_RE = re.compile(
    r"not proved|what is not proved|outside this|outside the (?:proof|scope|model|frame|theorem|formalism)\b|"
    r"correspondence|empirical|not checked|failure|wall|countermodel|sharpness|no ethical|"
    r"no physical|limitation|beyond this|does not show|does not establish|does not apply|"
    r"leave undecided|undecided",
    re.I,
)


def require(condition, message):
    if not condition:
        raise RuntimeError(str(message))


def checked(args, **options):
    proc = subprocess.run(args, capture_output=True, text=True, **options)
    require(proc.returncode == 0, f'{args[0]} exited {proc.returncode}:\n{proc.stdout}{proc.stderr}')
    return proc.stdout


REPO_ROOT = Path(checked(['git', 'rev-parse', '--show-toplevel'], cwd=HERE).strip()).resolve()


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def relative(module: str) -> Path:
    return Path(*module.split('.')).with_suffix('.lean')


def validate_tamper_results(tampers: dict) -> None:
    require(isinstance(tampers, dict), 'tamper results must be a dictionary')
    missing, unknown = MANDATORY_TAMPERS - tampers.keys(), tampers.keys() - MANDATORY_TAMPERS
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
    require(name.split('.')[0] != 'UniversalKernel', f'forbidden import: {name}')


def scan_source(path: Path) -> str:
    code = strip_comments_lexical(path.read_text(encoding='utf-8'))
    for pattern in FORBIDDEN:
        match = re.search(pattern, code, re.M)
        require(not match, f'{path.name}: forbidden source: {match and match.group().strip()}')
    for name in re.findall(r'\bimport\s+(?:all\s+)?([\w.«»]+)', code):
        check_import(name.replace('«', '').replace('»', ''))
    for header in re.findall(r'\btheorem\s+(.*?)(?::=|\bwhere\b)', code, re.S):
        require(not re.search(r'[(\{⦃]\s*(?:\w+\s+)*_h\w*\b', header),
                f'{path.name}: underscore hypothesis in public theorem: {header.split()[0]}')
    return code


def verify_tracked_paths(cwd: Path, paths: tuple[str, ...]) -> None:
    for rel in paths:
        out = checked(['git', 'ls-files', '-z', '--', rel], cwd=cwd)
        require(bool(out.split('\0')[:-1]), f'frozen path matches zero tracked files under {cwd}: {rel}')


def frozen_evidence(frozen_lean=FROZEN_LEAN, frozen_repo=FROZEN_REPO):
    def git_lean(*args):
        return checked(['git', *args], cwd=LEAN_ROOT)

    def git_repo(*args):
        return checked(['git', *args], cwd=REPO_ROOT)

    verify_tracked_paths(LEAN_ROOT, frozen_lean)
    verify_tracked_paths(REPO_ROOT, frozen_repo)
    sha_anchors = {}
    for rel in FROZEN_SHA_ANCHORS_LEAN:
        p = LEAN_ROOT / rel
        require(p.is_file(), f'missing frozen Lean anchor: {p}')
        sha_anchors[rel] = digest(p)
    for rel in frozen_repo:
        p = REPO_ROOT / rel
        require(p.is_file(), f'missing frozen repo anchor: {p}')
        sha_anchors[rel] = digest(p)
    return {
        'repo_root': str(REPO_ROOT),
        'main': git_repo('rev-parse', 'main').strip(),
        'head': git_repo('rev-parse', 'HEAD').strip(),
        'frozen_lean_paths': list(frozen_lean),
        'frozen_repo_paths': list(frozen_repo),
        'anchor_sha256': sha_anchors,
        'diff_merge_base': (
            git_lean('diff', '--no-renames', '--name-only', '-z', 'main...HEAD', '--', *frozen_lean).split('\0')[:-1] +
            git_repo('diff', '--no-renames', '--name-only', '-z', 'main...HEAD', '--', *frozen_repo).split('\0')[:-1]
        ),
        'diff_main_tip': (
            git_lean('diff', '--no-renames', '--name-only', '-z', 'main', 'HEAD', '--', *frozen_lean).split('\0')[:-1] +
            git_repo('diff', '--no-renames', '--name-only', '-z', 'main', 'HEAD', '--', *frozen_repo).split('\0')[:-1]
        ),
        'status': (
            git_lean('status', '--porcelain=v1', '--no-renames', '-z', '--untracked-files=all',
                     '--', *frozen_lean).split('\0')[:-1] +
            git_repo('status', '--porcelain=v1', '--no-renames', '-z', '--untracked-files=all',
                     '--', *frozen_repo).split('\0')[:-1]
        ),
    }


def check_frozen(evidence: dict) -> None:
    require(not evidence['diff_merge_base'] and not evidence['status'],
            f"branch edits or dirty frozen paths: {evidence['diff_merge_base'] + evidence['status']}")


def _locate_packages_lean_root() -> Path:
    local_pkg = LEAN_ROOT / '.lake/packages/mathlib/.lake/build/lib/lean'
    if local_pkg.is_dir():
        return LEAN_ROOT
    wt_out = checked(['git', 'worktree', 'list', '--porcelain'], cwd=REPO_ROOT)
    rel_lean = LEAN_ROOT.relative_to(REPO_ROOT)
    for line in wt_out.splitlines():
        if line.startswith('worktree '):
            wt_root = Path(line.split(' ', 1)[1].strip())
            candidate = wt_root / rel_lean
            if (candidate / '.lake/packages/mathlib/.lake/build/lib/lean').is_dir():
                return candidate
    raise RuntimeError('cannot locate .lake/packages/mathlib/.lake/build/lib/lean across worktrees')


def lean_context(build: Path, jobs: int = 1):
    toolchain = (LEAN_ROOT / 'lean-toolchain').read_text(encoding='utf-8').strip()
    binary = str(Path(checked(['lean', '+' + toolchain, '--print-prefix'], cwd=LEAN_ROOT).strip()) / 'bin/lean')
    prefix_lib = str(Path(binary).parent.parent / 'lib/lean')
    ws_lib = (LEAN_ROOT / '.lake/build/lib/lean').resolve()
    require(ws_lib.is_dir(), f'missing compiled workspace .lake/build/lib/lean: {ws_lib}')
    upstream_shadow = build / '_upstream_shadow'
    upstream_shadow.mkdir(parents=True, exist_ok=True)
    for entry in ws_lib.iterdir():
        if entry.name in (PACKAGE, PACKAGE + '.olean', PACKAGE + '.ilean', PACKAGE + '.trace'):
            continue
        link = upstream_shadow / entry.name
        if not link.exists():
            os.symlink(entry, link)
    pkg_lean_root = _locate_packages_lean_root()
    pkg_libs = sorted(
        str(p.resolve())
        for p in (pkg_lean_root / '.lake/packages').glob('*/.lake/build/lib/lean')
        if p.is_dir()
    )
    require(pkg_libs, f'no Mathlib/dependency .lake/build/lib/lean directories under {pkg_lean_root}')
    env = dict(os.environ)
    env['LEAN_NUM_THREADS'] = str(int(jobs))
    env['LEAN_PATH'] = os.pathsep.join([str(build), str(upstream_shadow), *pkg_libs, prefix_lib])
    return binary, env, int(jobs)


def lean(context, build: Path, *args):
    binary, env, jobs = context
    return subprocess.run([binary, f'-j{jobs}', '-DwarningAsError=true', *args],
                          cwd=build, env=env, capture_output=True, text=True)


def clean(proc) -> str:
    output = proc.stdout + proc.stderr
    require(proc.returncode == 0 and not re.search(r'\b(?:warning|error):', output), output)
    return proc.stdout


AUDIT = r'''import Lean
IMPORTS
open Lean Elab Command Meta in
#eval show CommandElabM Unit from do
  let env ← getEnv
  for dep in env.header.moduleNames do
    if dep.getRoot == `UniversalKernel then throwError "forbidden import in closure: {dep}"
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
          unless name.isInternal || name.toString.endsWith ".sizeOf_spec" do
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


def declaration_lines(code: str) -> dict[str, tuple[str, int]]:
    lines = {}
    for lineno, line in enumerate(code.splitlines(), start=1):
        m = re.match(DECLARATION_PATTERN, line)
        if m:
            kind, name = m.groups()
            lines[PACKAGE + '.' + name] = (kind, lineno)
    return lines


def verify_contracts(build: Path, context, path: Path, expected: list[str],
                     expected_bundles=EXPECTED_PROJECTION_BUNDLES) -> tuple[int, int]:
    code = scan_source(path)
    examples = re.split(r'^example\s*:\s*', code, flags=re.M)
    require(all(not line.strip() or line.startswith(('import ', 'open ')) for line in examples[0].splitlines()),
            'unexpected contract preamble')
    theorem_names = []
    projection_bundles = set()
    for example in examples[1:]:
        match = re.search(r':=\s*@([\w.]+)\s*\Z', example)
        if match is not None:
            theorem_names.append(match[1])
            continue
        proj = re.search(r':=\s*fun\s+(?:_\s+)*h\s*=>\s*⟨[^⟩]+⟩\s*\Z', example)
        require(proj is not None, f'contract must be a direct @theorem ref or bundle projection: {example[:80]!r}')
        matched_bundles = [b for b in expected_bundles if re.search(rf'\b{re.escape(b)}\b', example)]
        require(len(matched_bundles) >= 1, f'projection contract does not name an expected bundle: {example[:80]!r}')
        head_match = re.search(r'^\s*(?:∀[^,]+,\s*)?([\w.]+)\b', example)
        require(head_match is not None and head_match.group(1) in expected_bundles,
                f'projection contract must start with an expected bundle premise: {example[:80]!r}')
        projection_bundles.add(head_match.group(1))
    require(sorted(theorem_names) == sorted(expected),
            f'headline contract coverage mismatch: extra={sorted(set(theorem_names) - set(expected))}, '
            f'missing={sorted(set(expected) - set(theorem_names))}')
    require(projection_bundles == set(expected_bundles),
            f'projection bundle coverage mismatch: missing={sorted(set(expected_bundles) - projection_bundles)}, '
            f'extra={sorted(projection_bundles - set(expected_bundles))}')
    clean(lean(context, build, path))
    return len(theorem_names), len(projection_bundles)


def find_unparametrized_prop_bundles(sources: list[tuple[str, str]]) -> list[tuple[str, str, int]]:
    """Reject `structure ... : Prop where` wrapping >= 4 fields without a shared parameter."""
    hits: list[tuple[str, str, int]] = []
    header_re = re.compile(r'^(?:noncomputable\s+)?structure\s+([\w.\']+)(.*?):\s*Prop\s+where\b')
    top_re = re.compile(
        r'^(?:noncomputable\s+|private\s+|protected\s+)?(?:theorem|lemma|def|abbrev|structure|inductive|end|namespace|section|example)\b'
    )
    for rel_path, source in sources:
        clean_src = strip_comments_lexical(source)
        lines = clean_src.splitlines()
        for idx, line in enumerate(lines):
            m = header_re.match(line)
            if not m:
                continue
            name, params_str = m.group(1), m.group(2).strip()
            # Extract field lines (indented `<field> : ...` before next top-level decl)
            fields: list[str] = []
            for j in range(idx + 1, len(lines)):
                ln = lines[j]
                if ln.strip() and not ln[0].isspace() and top_re.match(ln):
                    break
                fm = re.match(r'^\s+([\w.\']+)\s*:', ln)
                if fm:
                    fields.append(ln)
            if len(fields) >= 4:
                # Extract explicit parameter names from `(param : Type)` / `{param : Type}`
                param_names = []
                for pm in re.finditer(r'[\(\{⦃]\s*([^:()\[\]{}⦃⦄]+?)\s*:', params_str):
                    param_names.extend(pm.group(1).split())
                if not param_names:
                    hits.append((rel_path, name, len(fields)))
                else:
                    # Also reject if fewer than all fields reference any shared configuration parameter
                    if not all(any(re.search(rf'\b{re.escape(p)}\b', f) for p in param_names) for f in fields):
                        hits.append((rel_path, name, len(fields)))
    return hits


def find_trivial_law_fields(sources: list[tuple[str, str]]) -> list[tuple[str, str, str]]:
    """Reject reflexive tautologies (`x = x`, `True`) or default proofs (`:= rfl`, `:= trivial`) in `*Law : Prop`."""
    hits: list[tuple[str, str, str]] = []
    header_re = re.compile(r'^(?:noncomputable\s+)?structure\s+([\w.\']*Law)\b(.*?):\s*Prop\s+where\b')
    top_re = re.compile(
        r'^(?:noncomputable\s+|private\s+|protected\s+)?'
        r'(?:theorem|lemma|def|abbrev|structure|inductive|end|namespace|section|example|deriving)\b'
    )
    field_start_re = re.compile(r'^\s+([\w.\']+)\s*:(?!=)(.*)$')

    def strip_parens(expr: str) -> str:
        s = expr.strip()
        while s.startswith('(') and s.endswith(')'):
            depth = 0
            matched_outer = True
            for k, ch in enumerate(s):
                if ch == '(':
                    depth += 1
                elif ch == ')':
                    depth -= 1
                    if depth == 0 and k != len(s) - 1:
                        matched_outer = False
                        break
            if not matched_outer or depth != 0:
                break
            s = s[1:-1].strip()
        return s

    def is_trivial_field(body: str) -> bool:
        if re.search(r':=\s*(?:by\s+)?(?:rfl|trivial)\b', body):
            return True
        ty = strip_parens(body.split(':=', 1)[0].strip())
        if ty == 'True':
            return True
        depth = 0
        eq_positions: list[int] = []
        for i, ch in enumerate(ty):
            if ch in '([{':
                depth += 1
            elif ch in ')]}':
                depth = max(0, depth - 1)
            elif depth == 0 and ch == '=':
                prev_c = ty[i - 1] if i > 0 else ''
                next_c = ty[i + 1] if i + 1 < len(ty) else ''
                if prev_c not in ':=!<>≤≥' and next_c not in '=>':
                    eq_positions.append(i)
        if len(eq_positions) == 1:
            pos = eq_positions[0]
            lhs = ' '.join(strip_parens(ty[:pos]).split())
            rhs = ' '.join(strip_parens(ty[pos + 1:]).split())
            if lhs and lhs == rhs:
                return True
        return False

    for rel_path, source in sources:
        clean_src = strip_comments_lexical(source)
        lines = clean_src.splitlines()
        idx = 0
        while idx < len(lines):
            m = header_re.match(lines[idx])
            if not m:
                idx += 1
                continue
            struct_name = m.group(1)
            j = idx + 1
            current_field: tuple[str, list[str]] | None = None
            while j < len(lines):
                ln = lines[j]
                if ln.strip() and not ln[0].isspace() and top_re.match(ln):
                    break
                fm = field_start_re.match(ln)
                if fm:
                    if current_field is not None and is_trivial_field(' '.join(current_field[1])):
                        hits.append((rel_path, struct_name, current_field[0]))
                    current_field = (fm.group(1), [fm.group(2)])
                elif current_field is not None and ln.strip():
                    current_field[1].append(ln.strip())
                j += 1
            if current_field is not None and is_trivial_field(' '.join(current_field[1])):
                hits.append((rel_path, struct_name, current_field[0]))
            idx = j
    return hits


def check_anti_drift_gates(sources: list[tuple[str, str]], scope_text: str) -> dict:
    tools_tests = REPO_ROOT / 'tools/research/tests'
    if str(tools_tests) not in sys.path:
        sys.path.insert(0, str(tools_tests))
    import test_anti_drift_gates as gates
    theorems = gates.scan_theorems(sources)
    gate2 = sorted(gates.find_underscore_premises(theorems))
    gate3a = gates.find_empty_firewall2(theorems)
    gate3b = sorted(gates.find_tuple_conjunctions(theorems))
    prop_bundles = find_unparametrized_prop_bundles(sources)
    law_trivial_fields = find_trivial_law_fields(sources)
    require(not gate2, f'Gate 2 violation — unused underscore premises: {gate2}')
    require(not gate3a, f'Gate 3a violation — empty Firewall 2 over primitives: {gate3a}')
    require(not gate3b, f'Gate 3b violation — pure tuple-conjunction master theorems: {gate3b}')
    require(not prop_bundles,
            f'Gate 3b violation — Prop bundle >= 4 fields without shared configuration parameter: {prop_bundles}')
    require(not law_trivial_fields,
            f'Gate 3b violation — trivial or default-proof Law fields: {law_trivial_fields}')
    has_scope = len(scope_text.strip()) >= 80 and not gates.LAYER_TAG_ONLY_RE.match(scope_text.strip())
    has_limit = bool(LIMITATION_RE.search(scope_text))
    require(has_scope and has_limit, 'Gate 4 violation — scope < 80 chars or missing limitation wording')
    return {
        'scanned_theorems': len(theorems),
        'gate2_underscore_premises': len(gate2),
        'gate3a_empty_firewall2': len(gate3a),
        'gate3b_tuple_conjunctions': len(gate3b),
        'gate3b_prop_bundle_violations': len(prop_bundles),
        'gate3b_law_trivial_field_violations': len(law_trivial_fields),
        'gate4_scope_valid': True,
    }


def audit_environment(build: Path, context, modules: dict, declarations: dict, decl_lines=None) -> None:
    driver = build / 'CFP5Audit.lean'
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
            expected_kind = {'abbrev': 'def', 'structure': 'inductive'}.get(kind, kind)
            require(authored.get(name, {}).get('kind') == expected_kind,
                    f'missing or wrong declaration: {name} (got {authored.get(name, {}).get("kind")}, expected {expected_kind})')
        for name in entry['expected_theorems']:
            require(authored.get(name, {}).get('kind') == 'theorem', f'missing headline theorem: {name}')
        require(entry['header_imports'], f'missing imports: {mod}')
        local = {name for name in entry['header_imports'] if name.split('.')[0] == PACKAGE}
        require(local <= audited, f'{mod}: import not freshly built before its consumer: {local - audited}')
        audited.add(mod)
        entry['authored_theorem_count'], entry['authored_def_count'], entry['authored_type_count'] = (
            sum(item['kind'] == kind for item in authored.values()) for kind in ('theorem', 'def', 'inductive'))
        entry['union_axioms'] = sorted({ax for group in (authored, entry['other_constants'])
                                        for item in group.values() for ax in item['axioms']})


def compile_and_audit(build: Path, context):
    modules = {}
    declarations = {}
    decl_lines = {}
    gate_sources = []
    for module in EXPECTED:
        rel = relative(module)
        source = build / rel
        source.parent.mkdir(parents=True, exist_ok=True)
        raw_bytes = (HERE / rel).read_bytes()
        source.write_bytes(raw_bytes)
        gate_sources.append((rel.as_posix(), raw_bytes.decode('utf-8')))
        code = scan_source(source)
        found = declaration_lines(code)
        declarations[module] = {name: kind for name, (kind, _) in found.items()}
        decl_lines[module] = {name: lineno for name, (_, lineno) in found.items()}
        modules[module] = {
            'file': rel.as_posix(),
            'sha256': digest(source),
            'header_imports': [],
            'expected_theorems': [PACKAGE + '.' + name for name in EXPECTED[module]],
            'authored': {},
            'other_constants': {},
        }
    for module in EXPECTED:
        path = relative(module)
        out_olean = build / path.with_suffix('.olean')
        out_olean.parent.mkdir(parents=True, exist_ok=True)
        print(f'compiling {module}...', file=sys.stderr, flush=True)
        clean(lean(context, build, '-o', out_olean, path))
    audit_environment(build, context, modules, declarations, decl_lines)
    for thm in ZERO_AXIOM_THEOREMS:
        found_axs = None
        for entry in modules.values():
            if thm in entry['authored']:
                found_axs = entry['authored'][thm]['axioms']
                break
        require(found_axs == [], f'expected 0-axiom theorem {thm}, got {found_axs}')
    return modules, gate_sources


def verify_existing_receipt(existing_path: Path, receipt: dict, skip_tampers: bool = False) -> None:
    require(existing_path.is_file(), f'missing receipt for --check-only: {existing_path}')
    existing = json.loads(existing_path.read_text(encoding='utf-8'))
    require(isinstance(existing, dict), f'malformed receipt JSON for --check-only: {existing_path}')
    require(existing.get('status') == 'passed',
            f"--check-only receipt status not passed: {existing.get('status')!r}")
    for key in (
        'row', 'package', 'bridge_module', 'python_optimize', 'toolchain',
        'allowed_axioms', 'zero_axiom_theorems', 'headline_contracts_verified',
        'headline_contract_count', 'projection_contract_count',
        'frozen_paths_checked_untouched', 'checker_files', 'source_paths',
        'source_sha256', 'counts', 'modules', 'anti_drift_gates', 'scope',
    ):
        require(existing.get(key) == receipt.get(key), f'--check-only receipt drift on {key}')
    existing_frozen = existing.get('frozen') or {}
    receipt_frozen = receipt.get('frozen') or {}
    for fkey in (
        'anchor_sha256', 'diff_main_tip', 'diff_merge_base',
        'status', 'frozen_lean_paths', 'frozen_repo_paths',
    ):
        require(existing_frozen.get(fkey) == receipt_frozen.get(fkey),
                f'--check-only receipt drift on frozen.{fkey}')
    if not skip_tampers:
        require(existing.get('tampers_checked') is True and existing.get('tests') == receipt.get('tests'),
                '--check-only receipt drift on tests')


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--skip-tampers', action='store_true')
    parser.add_argument('--check-only', action='store_true',
                        help='Verify fresh build and compare against existing receipt without overwriting it.')
    parser.add_argument('--jobs', type=int, default=1)
    args = parser.parse_args()
    receipt = {
        'row': 'CFP5',
        'package': PACKAGE,
        'bridge_module': PACKAGE,
        'utc': datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%SZ'),
        'status': 'failed',
        'python_optimize': bool(sys.flags.optimize),
        'toolchain': (LEAN_ROOT / 'lean-toolchain').read_text(encoding='utf-8').strip(),
        'allowed_axioms': sorted(STANDARD),
        'zero_axiom_theorems': list(ZERO_AXIOM_THEOREMS),
        'headline_contracts_verified': False,
        'frozen_paths_checked_untouched': False,
        'tampers_checked': False,
        'scope': SCOPE,
    }
    try:
        with tempfile.TemporaryDirectory(prefix='cfp5-') as temp:
            build = Path(temp)
            context = lean_context(build, jobs=args.jobs)
            receipt['checker_files'] = {name: digest(HERE / name) for name in CHECKER_FILES}
            modules, gate_sources = compile_and_audit(build, context)
            receipt['modules'] = modules
            receipt['anti_drift_gates'] = check_anti_drift_gates(gate_sources, SCOPE)
            receipt['source_paths'] = {
                mod: (HERE / relative(mod)).relative_to(LEAN_ROOT).as_posix()
                for mod in modules
            }
            receipt['source_sha256'] = {
                mod: entry['sha256']
                for mod, entry in modules.items()
            }
            contracts = build / CONTRACTS
            contracts.write_bytes((HERE / CONTRACTS).read_bytes())
            expected_all = [name for mod in modules.values() for name in mod['expected_theorems']]
            thm_n, proj_n = verify_contracts(build, context, contracts, expected_all)
            require(digest(contracts) == receipt['checker_files'][CONTRACTS], 'contract snapshot mismatch')
            receipt['headline_contracts_verified'] = True
            receipt['headline_contract_count'] = thm_n
            receipt['projection_contract_count'] = proj_n
            receipt['counts'] = {
                kind: sum(mod['authored_' + kind + '_count'] for mod in modules.values())
                for kind in ('theorem', 'def', 'type')
            }
            if not args.skip_tampers:
                from test_quantum_uniqueness_tampers import run_tests
                receipt['tests'] = run_tests(build, context, modules)
                validate_tamper_results(receipt['tests'])
                receipt['tampers_checked'] = True
            for name, initial in receipt['checker_files'].items():
                require(digest(HERE / name) == initial, f'verification harness changed: {name}')
            for mod, entry in modules.items():
                require(entry['sha256'] == digest(HERE / relative(mod)), f'source changed while checking: {mod}')
            receipt['frozen'] = frozen_evidence()
            check_frozen(receipt['frozen'])
            receipt['frozen_paths_checked_untouched'] = True
            if args.check_only:
                verify_existing_receipt(HERE / 'quantum-uniqueness-verification.json',
                                        receipt, args.skip_tampers)
            receipt['status'] = 'passed'
    except (OSError, RuntimeError, ValueError, KeyError) as error:
        receipt['status'] = 'failed'
        receipt['error'] = str(error)
    if not args.skip_tampers and not args.check_only:
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=HERE, delete=False) as out:
            json.dump(receipt, out, ensure_ascii=False, indent=2, sort_keys=True)
            out.write('\n')
        os.replace(out.name, HERE / 'quantum-uniqueness-verification.json')
    print(json.dumps({key: value for key, value in receipt.items() if key != 'modules'}, indent=2))
    return int(receipt['status'] != 'passed')


if __name__ == '__main__':
    if not sys.flags.optimize:
        os.execv(sys.executable, [sys.executable, '-B', '-O', *sys.argv])
    raise SystemExit(main())
