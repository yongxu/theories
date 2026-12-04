#!/usr/bin/env python3
"""CFP6: rebuild a source snapshot, audit its actual environment, then run controls."""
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
import tomllib

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
REPO_ROOT = LEAN_ROOT.parents[4]
PACKAGE = 'QuantumOnticFoundations'
SCOPE = (
    'Finite-dimensional complex quantum ontic foundations (CFP6): arbitrary-angle PBR '
    'psi-ontic theorem, Peres-Mermin magic-square contextuality (0-axiom LinearGluing '
    'bridge + DensityState score 6 vs classical <= 4), Busch finite-dim POVM Gleason Born '
    'rule uniqueness, and pointer-dephasing objective collapse bounds. Explicit limitations '
    'and boundary walls: single-copy psi-epistemic countermodel, 5-of-6 satisfiable KS '
    'wall, non-Born {0,1} qubit projective valuation wall, pointer-only/t=0 blindness '
    'wall, finite-precision collapse undetectability window (Firewall 1), and evaluative '
    'independence (Firewall 2); infinite-dimensional QFT and continuum collapse are not proved.'
)
EXPECTED = {
    PACKAGE + '.PBRTheorem': '''pbr_two_copy_basis_orthonormal pbr_two_copy_proj_complete
        pbr_two_copy_antidistinguishable pbr_two_copy_no_epistemic_overlap
        pbr_two_copy_no_epistemic_overlap_fintype pbr_exists_n_and_phase
        pbr_general_angle_antidistinguishable pbr_general_angle_no_epistemic_overlap
        single_copy_epistemic_overlap_possible'''.split(),
    PACKAGE + '.ContextualityMagicSquare': '''msObs_isHermitian msObs_sq_eq_one msObs_row_commute
        msObs_col_commute msContextProd_eq_signed_one peres_mermin_state_independent_six
        peres_mermin_no_noncontextual_assignment peres_mermin_noncontextual_le_four
        peres_mermin_convex_mixture_le_four magicSquare_linearGluing_not_glues
        magicSquare_indexed_world_not_glues peres_mermin_five_contexts_satisfiable
        peres_mermin_operational_situational_split
        peres_mermin_refutes_five_context_classifier'''.split(),
    PACKAGE + '.BornRuleUniqueness': '''psd_le_trace_smul_one busch_born_rule_exists_unique
        busch_operational_effect_born_rule nonBornProjectiveVal_add_complement
        qubit_projective_nonborn_valuation_exists'''.split(),
    PACKAGE + '.ObjectiveCollapseBounds': '''collapseChannel_zero_eq_id collapseChannel_semigroup
        collapse_visibility_eq_exp_neg collapse_traceDist_from_unitary
        collapse_rate_upper_bound_from_visibility collapse_stinespring_cz_realization
        collapse_entropy_production_pos collapseHeating_pos collapse_scale_paramIndep_firewall
        pure_label_vs_falsifiable_collapse_dichotomy
        collapse_blind_on_pointer_only_or_zero_time'''.split(),
    PACKAGE: '''quantumOnticLaw_holds quantumOnticLaw_inhabited
        quantum_ontic_collapse_undetectability_window
        quantum_ontic_firewall1_empirical_correspondence
        quantum_ontic_firewall2_not_entails quantum_ontic_cannot_entail_target'''.split(),
}
STANDARD = {'Classical.choice', 'Quot.sound', 'propext'}
CONTRACTS = 'HeadlineContracts.lean'
CHECKER_FILES = ('check_quantum_ontic_foundations.py', 'test_quantum_ontic_foundations_tampers.py', CONTRACTS)
MANDATORY_TAMPERS = frozenset('''lexical_injection forbidden_imports source_hygiene unused_variable_warning unreferenced_axiom_leak
    unused_kernel_premise environment_attribute environment_extern environment_implemented_by
    environment_unsafe char_literal_positive_control headline_type_drift
    missing_or_renamed_tamper_receipt check_only_receipt_mismatch positive_control
    pbr_single_copy_epistemic_wall ks_five_contexts_satisfiable_wall
    qubit_projective_nonborn_wall collapse_pointer_only_blindness_wall
    collapse_undetectability_window_wall evaluative_independence_wall'''.split())
FROZEN_LEAN = (
    'becoming/Becoming.lean', 'becoming/Becoming/Kernel',
    'becoming/Becoming/Context.lean', 'becoming/Becoming/Gluing.lean',
    'becoming/Becoming/LinearGluing.lean', 'becoming/Becoming/Quantum.lean',
    'becoming/Becoming/PremiseRecognition.lean',
    'operational-space/OperationalSpace.lean', 'operational-space/OperationalSpace',
    'umegaki-dpi/UmegakiDPI.lean', 'umegaki-dpi/UmegakiDPI',
    'quantum-operator-layer/QuantumOperatorLayer.lean', 'quantum-operator-layer/QuantumOperatorLayer',
    'quantum-multi-body/QuantumMultiBody.lean', 'quantum-multi-body/QuantumMultiBody',
    'layer-joins/LayerJoins.lean', 'layer-joins/LayerJoins',
    'causal-flow-physics/CausalFlowPhysics.lean', 'causal-flow-physics/CausalFlowPhysics',
    'causal-space-projection/CausalSpaceProjection.lean', 'causal-space-projection/CausalSpaceProjection',
    'inevitable-laws/InevitableLaws.lean', 'inevitable-laws/InevitableLaws',
    'frontier-b/FrontierB.lean', 'frontier-b/FrontierB',
    'projection-audit/ProjectionAudit.lean', 'projection-audit/ProjectionAudit',
    'lakefile.toml', 'periphery-manifest.json', 'lean-architecture.json',
)
FROZEN_REPO = (
    '_process/FOUNDATION-FREEZE-v1.json', 'papers/CATALOG.json', 'papers/README.md',
)
ZERO_AXIOM_EXPECTED = frozenset({
    PACKAGE + '.magicSquare_linearGluing_not_glues',
    PACKAGE + '.magicSquare_indexed_world_not_glues',
})
FORBIDDEN = (
    r'\b(?:sorry|admit|axiom|unsafe|native_decide|opaque|partial)\b', r'skipKernelTC',
    r'@\s*\[[^\]]*\b(?:implemented_by|extern)\b', r'\b(?:lemma|private|class|instance)\b',
    r'\bset_option\s+(?:warningAsError|linter\.)',
    r'\b(?:have|let)\s+_\s*:=\s*\w+\b',
    r'(?m)^\s*(?:#eval|run_cmd|elab|macro|initialize)\b',
)
DECLARATION_PATTERN = r"(?m)^(?:noncomputable\s+)?(theorem|def|abbrev|structure|inductive)\s+([\w.']+)"
CHAR_LITERAL = re.compile(r"(?<![\w'])'(?:[^'\\\n]|\\(?:x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}|[^\n]))'")


def require(condition, message):
    if not condition:
        raise RuntimeError(str(message))


def validate_tamper_results(tampers: dict) -> None:
    require(isinstance(tampers, dict), 'tamper results must be a dictionary')
    missing, unknown = MANDATORY_TAMPERS - tampers.keys(), tampers.keys() - MANDATORY_TAMPERS
    require(not missing and not unknown, f'tamper name mismatch: missing={sorted(missing)}, unknown={sorted(unknown)}')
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


def checked(args, **options):
    proc = subprocess.run(args, capture_output=True, text=True, **options)
    require(proc.returncode == 0, f'{args[0]} exited {proc.returncode}:\n{proc.stdout}{proc.stderr}')
    return proc.stdout


def verify_tracked_paths(cwd: Path, paths: tuple[str, ...]) -> None:
    for rel in paths:
        out = checked(['git', 'ls-files', '-z', '--', rel], cwd=cwd)
        require(bool(out.split('\0')[:-1]), f'frozen path matches zero tracked files under {cwd}: {rel}')


def frozen_evidence():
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


def check_frozen(evidence):
    require(not evidence['diff_merge_base'] and not evidence['status'],
            f"branch edits or dirty frozen paths: {evidence['diff_merge_base'] + evidence['status']}")


def lean_context(build, jobs=1):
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

    def ensure_mod(mod_name):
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


def relative(module):
    return Path(*module.split('.')).with_suffix('.lean')


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def declaration_lines(code):
    lines = {}
    for lineno, line in enumerate(code.splitlines(), start=1):
        m = re.match(r'^(?:noncomputable\s+)?(theorem|def|abbrev|structure|inductive)\s+([\w.\']+)', line)
        if m:
            kind, name = m.groups()
            lines[PACKAGE + '.' + name] = (kind, lineno)
    return lines


def verify_contracts(build, context, path, expected):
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
    clean(lean(context, build, path))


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
    driver = build / 'CFP6Audit.lean'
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
                        f'zero-axiom bridge gained axioms: {name}: {authored[name]["axioms"]}')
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
                'frozen_paths_checked_untouched', 'upstream_cache', 'frozen',
                'checker_files', 'source_paths', 'source_sha256', 'counts', 'modules'):
        require(existing.get(key) == receipt.get(key), f'--check-only receipt drift on {key}')
    if not skip_tampers:
        require(existing.get('tampers_checked') is True and existing.get('tests') == receipt.get('tests'),
                '--check-only receipt drift on tests')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--skip-tampers', action='store_true')
    parser.add_argument('--check-only', action='store_true',
                        help='Verify fresh build and compare against existing receipt without overwriting it.')
    parser.add_argument('--jobs', type=int, default=1)
    args = parser.parse_args()
    receipt = {
        'row': 'CFP6',
        'package': PACKAGE,
        'bridge_module': PACKAGE,
        'scope': SCOPE,
        'utc': datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%SZ'),
        'status': 'failed',
        'python_optimize': bool(sys.flags.optimize),
        'toolchain': (LEAN_ROOT / 'lean-toolchain').read_text().strip(),
        'allowed_axioms': sorted(STANDARD),
        'headline_contracts_verified': False,
        'frozen_paths_checked_untouched': False,
        'tampers_checked': False,
    }
    try:
        with tempfile.TemporaryDirectory(prefix='cfp6-') as temp:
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
                from test_quantum_ontic_foundations_tampers import run_tests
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
            if args.check_only:
                verify_existing_receipt(HERE / 'quantum-ontic-foundations-verification.json',
                                        receipt, args.skip_tampers)
            receipt['status'] = 'passed'
    except (OSError, RuntimeError, ValueError, KeyError) as error:
        receipt['status'] = 'failed'
        receipt['error'] = str(error)
    if receipt['status'] == 'passed' and not args.skip_tampers and not args.check_only:
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=HERE, delete=False) as out:
            json.dump(receipt, out, ensure_ascii=False, indent=2, sort_keys=True)
            out.write('\n')
        os.replace(out.name, HERE / 'quantum-ontic-foundations-verification.json')
    print(json.dumps({key: value for key, value in receipt.items() if key != 'modules'}, indent=2))
    return int(receipt['status'] != 'passed')


if __name__ == '__main__':
    if not sys.flags.optimize:
        os.execv(sys.executable, [sys.executable, '-B', '-O', *sys.argv])
    raise SystemExit(main())
