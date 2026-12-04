#!/usr/bin/env python3
"""CFP3: rebuild a fresh source snapshot of InevitableLaws, audit its Lean environment, then run tamper controls."""
from __future__ import annotations

import argparse
import hashlib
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
PACKAGE = 'InevitableLaws'
EXPECTED = {
    PACKAGE + '.WaveParticleComplementarity': '''
        fringeVisibility_eq_twice_offdiag detector_guessing_probability_le
        pure_ket_traceDist_eq_sqrt pure_detector_wave_particle_equality
        pathDistinguishability_le_sqrt englert_wave_particle_inequality
        full_which_way_kills_interference full_interference_forbids_which_way
        strict_mixed_bath_duality_witness mixed_bath_joint_information
        biased_bath_duality_witness pure_bath_saturation_witness
        full_which_way_eq_pinch screen_fringe_bound screen_fringe_attained
    '''.split(),
    PACKAGE + '.UncertaintyAndFourier': '''
        schrodinger_robertson_uncertainty schrodinger_robertson_uncertainty_norm
        heisenberg_robertson_uncertainty pauli_xy_uncertainty_saturated
        commuting_observables_zero_bound dft_parseval
        donoho_stark_fourier_uncertainty donoho_stark_fourier_uncertainty_nat
        dft_delta_saturates binEnt_ge_quad_log2 qubit_bloch_ball
        maassen_uffink_qubit_entropic_uncertainty maassen_uffink_ket0_saturated
        maassen_uffink_operational hbar_scale_firewall
    '''.split(),
    PACKAGE + '.PlanckQuantizationAndRadiation': '''
        phaseFlow_isUnitary phaseFlow_add phaseFlow_hasDerivAt_zero
        energy_proportional_to_frequency planckPartition_eq boseEinsteinOcc_eq
        planckMeanEnergy_eq truncated_oscillator_gibbs_unique_optimum
        truncated_planck_tendsto_exact planck_classical_equipartition_limit
        planck_strictly_below_equipartition planck_high_freq_exponential_suppression
        rayleighJeans_uv_catastrophe planck_uv_finite_and_stefan_boltzmann_scaling
        planck_hbar_firewall
    '''.split(),
    PACKAGE + '.HorizonThermodynamicsAndGravity': '''
        boundary_bell_pair_entropy boundary_bell_register_entropy
        horizon_area_law_scales_below_volume horizon_crossing_positive_entropy_production
        null_cone_vanishing_iff_proportional_eta jacobson_clausius_iff_einstein_form
        jacobson_bianchi_fixes_newton_constant planck_length_localization_wall
        quantum_gravity_open_boundary_firewall
    '''.split(),
    PACKAGE + '.PrimesAndArithmeticIncompatibility': '''
        primes_inevitable_fundamental_theorem euclid_diagonal_escapes_finite_catalog
        prime_catalog_lawvere_incomplete nat_add_mul_hom_rigid
        distinct_primes_crt_fiber_independence periodic_additive_projection_blind_to_primality
        smoothVal_injective finite_euler_product_exact euler_product_infinite_limit
    '''.split(),
    PACKAGE: '''
        observation_exact_classifier_iff_not_situational cz_purified_bell_action
        cz_purified_records_situational_split z_readout_situational_for_x_outcome
        mean_energy_readout_situational_for_entropy null_readout_situational_for_metric_shift
        empirical_scales_firewall empirical_dimension_and_preparation_firewall
        inevitable_laws_firewall_not_entails inevitable_laws_cannot_entail_evaluative_target
    '''.split(),
}
EXPECTED_PROJECTION_BUNDLES = frozenset({
    'DimensionlessUncertaintyLaw',
    'SemiclassicalHorizonLaws',
    'DimensionlessCoreLaws',
    'InevitableLawsDomainLaws',
})
STANDARD = {'Classical.choice', 'Quot.sound', 'propext'}
CONTRACTS = 'HeadlineContracts.lean'
CHECKER_FILES = ('check_inevitable_laws.py', 'test_inevitable_laws_tampers.py', CONTRACTS)
MANDATORY_TAMPERS = frozenset('''
    lexical_injection forbidden_imports source_hygiene
    mixed_bath_saturation hbar_scale_entailment rayleigh_jeans_equipartition_cap
    null_cone_antisymmetric_wall periodic_primality_classifier evaluative_independence
    unused_variable_warning unreferenced_axiom_leak unused_kernel_premise
    environment_attribute environment_extern environment_implemented_by
    environment_unsafe char_literal_positive_control headline_type_drift
    bundle_field_drop frozen_paper_catalog_guard upstream_cache_stale_and_cold
    missing_or_renamed_tamper_receipt positive_control
'''.split())
FROZEN_LEAN = (
    'becoming/Becoming/Kernel',
    'operational-space/OperationalSpace',
    'umegaki-dpi',
    'quantum-operator-layer',
    'quantum-multi-body',
    'layer-joins',
    'causal-flow-physics',
    'projection-audit',
    'lakefile.toml',
    'periphery-manifest.json',
)
FROZEN_REPO = (
    'papers/CATALOG.json',
    'papers/README.md',
)
FORBIDDEN = (
    r'\b(?:sorry|admit|axiom|unsafe|native_decide|opaque|partial)\b',
    r'skipKernelTC',
    r'@\s*\[[^\]]*\b(?:implemented_by|extern)\b',
    r'\b(?:lemma|private|class|instance)\b',
    r'\bset_option\s+(?:warningAsError|linter\.)',
)
CHAR_LITERAL = re.compile(r"(?<![\w'])'(?:[^'\\\n]|\\(?:x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}|[^\n]))'")


def require(condition, message):
    if not condition:
        raise RuntimeError(str(message))


def checked(args, **options):
    proc = subprocess.run(args, capture_output=True, text=True, **options)
    require(proc.returncode == 0, f'{args[0]} exited {proc.returncode}:\n{proc.stdout}{proc.stderr}')
    return proc.stdout


REPO_ROOT = Path(checked(['git', 'rev-parse', '--show-toplevel'], cwd=HERE).strip()).resolve()


def validate_tamper_results(tampers: dict) -> None:
    require(isinstance(tampers, dict), 'tamper results must be a dictionary')
    missing, unknown = MANDATORY_TAMPERS - tampers.keys(), tampers.keys() - MANDATORY_TAMPERS
    require(not missing and not unknown,
            f'tamper name mismatch: missing={sorted(missing)}, unknown={sorted(unknown)}')
    failed = {name: status for name, status in tampers.items() if status != 'passed'}
    require(not failed, f'failed tamper controls: {failed}')


def strip_comments_lexical(source):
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


def check_import(name):
    require(name.split('.')[0] != 'UniversalKernel', f'forbidden import: {name}')


def scan_source(path):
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
    return {
        'repo_root': str(REPO_ROOT),
        'main': git_repo('rev-parse', 'main').strip(),
        'head': git_repo('rev-parse', 'HEAD').strip(),
        'frozen_lean_paths': list(frozen_lean),
        'frozen_repo_paths': list(frozen_repo),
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


def check_frozen(evidence):
    require(not evidence['diff_merge_base'] and not evidence['status'],
            f"branch edits or dirty frozen paths: {evidence['diff_merge_base'] + evidence['status']}")


def lean_context(build, jobs=2):
    toolchain = (LEAN_ROOT / 'lean-toolchain').read_text().strip()
    env = dict(os.environ)
    env.pop('LEAN_PATH', None)
    base = checked(['lake', '+' + toolchain, 'env', 'printenv', 'LEAN_PATH'], cwd=LEAN_ROOT, env=env).strip()
    env['LEAN_PATH'] = os.pathsep.join((str(build), base))
    binary = str(Path(checked(['lean', '+' + toolchain, '--print-prefix'], cwd=LEAN_ROOT).strip()) / 'bin/lean')
    return binary, env, int(jobs)


def lean(context, build, *args):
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


def workspace_source_map():
    cfg = tomllib.loads((LEAN_ROOT / 'lakefile.toml').read_text(encoding='utf-8'))
    prefix_to_dir = {}
    for lib in cfg.get('lean_lib', []):
        src_dir = (LEAN_ROOT / lib['srcDir']).resolve()
        for root in lib.get('roots', [lib['name']]):
            prefix_to_dir[root] = src_dir
    return prefix_to_dir


def resolve_workspace_lean(mod_name, source_map):
    parts = mod_name.split('.')
    for k in range(len(parts), 0, -1):
        prefix = '.'.join(parts[:k])
        if prefix in source_map:
            candidate = source_map[prefix] / Path(*parts).with_suffix('.lean')
            if candidate.exists():
                return candidate
    return None


def lake_no_build_check(targets: list[str], lean_root: Path = LEAN_ROOT) -> tuple[bool, str]:
    toolchain = (lean_root / 'lean-toolchain').read_text().strip()
    env = dict(os.environ)
    env.pop('LEAN_PATH', None)
    proc = subprocess.run(['lake', '+' + toolchain, 'build', '--no-build', '--rehash', *targets],
                          cwd=lean_root, env=env, capture_output=True, text=True)
    return proc.returncode == 0, (proc.stdout + proc.stderr)


def compute_lake_file_hashes(paths: list[Path], context) -> dict[Path, str]:
    """Compute Lake's `UInt64` file hash directly from on-disk bytes (never reading `.hash` sidecars)."""
    binary, env, jobs = context
    lines = ['import Lake.Build.Trace', 'open Lake in', '#eval show IO Unit from do']
    for idx, p in enumerate(paths):
        escaped = str(p).replace('\\', '\\\\').replace('"', '\\"')
        lines.append(f'  let h{idx} ← computeFileHash "{escaped}"')
        lines.append(f'  IO.println s!"{idx}\\t{{h{idx}.toString}}"')
    proc = subprocess.run([binary, f'-j{jobs}', '--stdin'], input='\n'.join(lines) + '\n',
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
    """Verify every direct upstream `.olean`'s live disk bytes match its Lake `.trace` output hash."""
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
    """Compile required workspace upstream modules into `build` from copied module-path snapshots.

    Strips `LEAN_ROOT/.lake/build/lib/lean` (or `ws_lib`) from `LEAN_PATH` so stale workspace
    `.olean` files cannot silently satisfy imports. External package `.olean`s remain.
    """
    binary, orig_env, jobs = context
    strip_lib = (ws_lib or (LEAN_ROOT / '.lake/build/lib/lean')).resolve()
    filtered = [p for p in orig_env['LEAN_PATH'].split(os.pathsep) if p and Path(p).resolve() != strip_lib]
    env = dict(orig_env)
    env['LEAN_PATH'] = os.pathsep.join(filtered)
    built = set()

    def ensure_mod(mod_name):
        if mod_name in built or mod_name.split('.')[0] == PACKAGE:
            return
        check_import(mod_name)
        rel_olean = Path(*mod_name.split('.')).with_suffix('.olean')
        src = resolve_workspace_lean(mod_name, source_map)
        if src is None:
            # External package or Lean stdlib module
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
    """Validate workspace upstream `.olean` freshness via `lake build --no-build --rehash`
    plus direct leaf `.olean` disk-byte verification against Lake `.trace` outputs.

    Note: Lake's build traces use non-cryptographic `UInt64` hashes and validate against the
    shared workspace `.lake` build cache. On any miss, stale source, or byte mismatch, this
    strips the workspace cache completely and rebuilds required workspace modules into `build`.
    """
    source_map = workspace_source_map()
    direct_upstream = sorted({
        imp.replace('«', '').replace('»', '')
        for code in root_sources
        for imp in re.findall(r'\bimport\s+(?:all\s+)?([\w.«»]+)', code)
        if imp.replace('«', '').replace('»', '').split('.')[0] != PACKAGE
        and resolve_workspace_lean(imp.replace('«', '').replace('»', ''), source_map) is not None
    })
    for mod in direct_upstream:
        check_import(mod)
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
                'mode': 'lake_no_build_rehash_and_leaf_trace_verified',
                'rehash_enabled': True,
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


def relative(module):
    return Path(*module.split('.')).with_suffix('.lean')


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def declaration_lines(code):
    lines = {}
    for lineno, line in enumerate(code.splitlines(), start=1):
        m = re.match(r'^(?:noncomputable\s+)?(theorem|def|abbrev|structure)\s+([\w.\']+)', line)
        if m:
            kind, name = m.groups()
            lines[PACKAGE + '.' + name] = (kind, lineno)
    return lines


def verify_contracts(build, context, path, expected, expected_bundles=EXPECTED_PROJECTION_BUNDLES):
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
        proj = re.search(r':=\s*fun\s+(?:_\s+)+h\s*=>\s*⟨[^⟩]+⟩\s*\Z', example)
        require(proj is not None, f'contract must be a direct @theorem ref or bundle projection: {example[:80]!r}')
        matched_bundles = [b for b in expected_bundles if re.search(rf'\b{re.escape(b)}\b', example)]
        require(len(matched_bundles) >= 1, f'projection contract does not name an expected bundle: {example[:80]!r}')
        # Primary bundle is the hypothesis bundle before `→`
        head_match = re.search(r'^\s*∀[^,]+,\s*([\w.]+)\b', example)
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


def compile_and_audit(build, context):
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


def audit_environment(build, context, modules, declarations, decl_lines=None):
    driver = build / 'CFP3Audit.lean'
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
        require(entry['header_imports'], f'missing imports: {mod}')
        local = {name for name in entry['header_imports'] if name.split('.')[0] == PACKAGE}
        require(local <= audited, f'{mod}: import not freshly built before its consumer: {local - audited}')
        audited.add(mod)
        entry['authored_theorem_count'], entry['authored_def_count'], entry['authored_type_count'] = (
            sum(item['kind'] == kind for item in authored.values()) for kind in ('theorem', 'def', 'inductive'))
        entry['union_axioms'] = sorted({ax for group in (authored, entry['other_constants'])
                                        for item in group.values() for ax in item['axioms']})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--skip-tampers', action='store_true')
    modes.add_argument('--check-only', action='store_true', help='repeat verification without replacing the receipt')
    parser.add_argument('--jobs', type=int, default=2)
    args = parser.parse_args()
    receipt = {
        'row': 'CFP3',
        'package': PACKAGE,
        'status': 'failed',
        'python_optimize': bool(sys.flags.optimize),
        'toolchain': (LEAN_ROOT / 'lean-toolchain').read_text().strip(),
        'allowed_axioms': sorted(STANDARD),
        'headline_contracts_verified': False,
        'frozen_paths_checked_untouched': False,
        'tampers_checked': False,
    }
    try:
        with tempfile.TemporaryDirectory(prefix='cfp3-') as temp:
            build = Path(temp)
            context = lean_context(build, jobs=args.jobs)
            receipt['checker_files'] = {name: digest(HERE / name) for name in CHECKER_FILES}
            receipt['modules'], context, receipt['upstream_cache'] = compile_and_audit(build, context)
            contracts = build / CONTRACTS
            contracts.write_bytes((HERE / CONTRACTS).read_bytes())
            expected_all = [name for mod in receipt['modules'].values() for name in mod['expected_theorems']]
            thm_n, proj_n = verify_contracts(build, context, contracts, expected_all)
            require(digest(contracts) == receipt['checker_files'][CONTRACTS], 'contract snapshot mismatch')
            receipt['headline_contracts_verified'] = True
            receipt['headline_contract_count'] = thm_n
            receipt['projection_contract_count'] = proj_n
            receipt['counts'] = {
                kind: sum(mod['authored_' + kind + '_count'] for mod in receipt['modules'].values())
                for kind in ('theorem', 'def', 'type')
            }
            if not args.skip_tampers:
                from test_inevitable_laws_tampers import run_tests
                receipt['tests'] = run_tests(build, context, receipt['modules'])
                validate_tamper_results(receipt['tests'])
                receipt['tampers_checked'] = True
            for name, initial in receipt['checker_files'].items():
                require(digest(HERE / name) == initial, f'verification harness changed: {name}')
            for mod, entry in receipt['modules'].items():
                require(entry['sha256'] == digest(HERE / relative(mod)), f'source changed while checking: {mod}')
            receipt['frozen'] = frozen_evidence()
            check_frozen(receipt['frozen'])
            receipt['frozen_paths_checked_untouched'] = True
            receipt['status'] = 'passed'
    except (OSError, RuntimeError, ValueError, KeyError) as error:
        receipt['error'] = str(error)
    if args.check_only:
        if receipt['status'] != 'passed':
            print(receipt['error'])
            return 1
        saved = json.loads((HERE / 'inevitable-laws-verification.json').read_text())
        check_frozen(saved['frozen'])
        # A receipt can be replayed from another checkout or after main advances.
        for key in ('repo_root', 'main', 'head', 'diff_main_tip'):
            receipt['frozen'][key] = saved['frozen'][key]
        require(saved == receipt, 'stored receipt differs from live verification')
        print('InevitableLaws receipt checked against live compilation and tamper controls.')
        return 0
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=HERE, delete=False) as out:
        json.dump(receipt, out, ensure_ascii=False, indent=2, sort_keys=True)
        out.write('\n')
    os.replace(out.name, HERE / 'inevitable-laws-verification.json')
    print(json.dumps({key: value for key, value in receipt.items() if key != 'modules'}, indent=2))
    return int(receipt['status'] != 'passed')


if __name__ == '__main__':
    if not sys.flags.optimize:
        os.execv(sys.executable, [sys.executable, '-B', '-O', *sys.argv])
    raise SystemExit(main())
