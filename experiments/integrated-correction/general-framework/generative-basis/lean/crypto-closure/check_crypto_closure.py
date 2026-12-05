#!/usr/bin/env python3
"""FPC3: rebuild CryptoClosure snapshot, audit Lean environment & axioms, run tamper controls."""
from __future__ import annotations

from datetime import datetime, timezone
import argparse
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
PACKAGE = 'CryptoClosure'
L1_MODULES = frozenset({
    PACKAGE + '.CommitmentAndAntiRewrite',
    PACKAGE + '.ZeroKnowledgeAndThreshold',
})
EXPECTED = {
    PACKAGE + '.CommitmentAndAntiRewrite': '''perfectHiding_refutes_closed_cert
        perfect_hiding_and_binding_incompatible bindingOnlyCommit_separates
        xorHidingCommit_separates binding_blocks_retroactive_rewrite
        committed_prefix_preserves_monitor_refutation
        sharedFacadePlant_committed_audit_saves_vs_equivocation
        committed_initial_obs_blocks_retroactive_coarsening
        hiding_challenge_enforces_blindness binding_response_prevents_adaptive_gaming
        non_hiding_challenge_enables_frontrunning'''.split(),
    PACKAGE + '.ZeroKnowledgeAndThreshold': '''special_soundness_catches_false_statement
        special_soundness_binary_challenge_catch bijective_sim_witness_hiding
        paritySigmaZK_complete paritySigmaZK_special_sound paritySigmaZK_bijective_sim
        paritySigmaZK_witness_summary reveal_witness_breaks_zk_wall
        predictable_challenge_forges_false_statement_wall coalition_below_threshold_blind
        no_single_guardian_of_threshold_ge_two threshold_collusion_wall
        xorTwoThreshold_reconstruct_and_private shamir23Mod5_reconstruct_and_private'''.split(),
    PACKAGE + '.ComputationalIndistinguishability': '''compIndist_anti_class compIndist_triangle
        compIndist_postprocess distAdv_le_tvDist distAdv_le_baseDist
        distAdv_optimalDistinguisher_eq_tvDist unbounded_compIndist_iff_tvDist_le
        tvDist_parityDist_eq_one parity_steganography_wall parityBoundedCommit_perfectBinding
        bounded_hiding_and_perfect_binding_coexist'''.split(),
    PACKAGE + '.ThresholdAndAPSBridge': '''pushforward_unifDist_eq_of_bij zk_bijective_sim_tv_zero
        paritySigmaZK_tv_zero_witness shamir_lagrange_reconstruct shamir_lt_t_privacy_tv_zero
        threshold_witness_preserves_aps_self_generation
        threshold_collusion_destroys_aps_cooperation
        budget_blind_projection_wald_chernoff_wall'''.split(),
    PACKAGE: '''finite_crypto_audit_prefix_cannot_certify_eternal_security
        sound_crypto_prefix_monitor_passes_delayed_breach crypto_verifiability_paramIndep
        crypto_verifiability_not_entails_normative_worth
        crypto_verifiability_not_entails_normative_worth_dep
        crypto_verifiability_firewall_concrete_witness
        crypto_closure_master_theorem'''.split(),
}
STANDARD = {'Classical.choice', 'Quot.sound', 'propext'}
L1_FORBIDDEN_ROOTS = {'Mathlib', 'OperationalSpace', 'UniversalKernel', 'QuantumOperatorLayer', 'ProbabilityCore', 'ObservationalChannels'}
CONTRACTS = 'HeadlineContracts.lean'
CHECKER_FILES = ('check_crypto_closure.py', 'test_crypto_closure_tampers.py', CONTRACTS)
MANDATORY_TAMPERS = frozenset('''lexical_injection forbidden_imports source_hygiene
    unused_variable_warning l1_axiom_leak l1_mathlib_import_leak unused_kernel_premise
    environment_extern environment_unsafe positive_control headline_type_drift
    check_only_receipt_mismatch commitment_impossibility_wall
    zk_predictable_challenge_wall threshold_collusion_wall steganography_wall
    evaluative_independence_firewall'''.split())
FROZEN = (
    'becoming/Becoming', 'operational-space/OperationalSpace',
    'constructive-synthesis/ConstructiveSynthesis',
    'observational-fidelity/ObservationalFidelity.lean',
    'umegaki-dpi/UmegakiDPI', 'quantum-operator-layer/QuantumOperatorLayer',
    'quantum-multi-body/QuantumMultiBody', 'layer-joins/LayerJoins',
    'free-energy/FreeEnergyReals.lean', 'alignment-reals/AlignmentReals.lean',
    'becoming/GenerativeCore.lean', 'GenerativeCore.lean',
    'becoming/Becoming.lean', 'operational-space/OperationalSpace.lean',
    'lean-toolchain', 'lakefile.toml', 'periphery-manifest.json', 'lean-architecture.json',
    ':(top)_process/FOUNDATION-FREEZE-v1.json', ':(top)papers/CATALOG.json',
    ':(top)papers/README.md',
)
FORBIDDEN = (
    r'\b(?:sorry|admit|axiom|unsafe|native_decide|opaque|partial)\b',
    r'skipKernelTC',
    r'@\s*\[[^\]]*\b(?:implemented_by|extern)\b',
    r'\b(?:lemma|private|class|instance)\b',
    r'\bset_option\s+(?:warningAsError|linter\.)',
    r'#\s*(?:exit|eval|reduce)\b',
)
CHAR_LITERAL = re.compile(r"(?<![\w'])'(?:[^'\\\n]|\\(?:x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}|[^\n]))'")


def require(condition, message):
    if not condition:
        raise RuntimeError(str(message))


def validate_tamper_results(tampers: dict) -> None:
    require(isinstance(tampers, dict), 'tamper results must be a dictionary')
    missing, unknown = MANDATORY_TAMPERS - tampers.keys(), tampers.keys() - MANDATORY_TAMPERS
    require(not missing and not unknown,
            f'tamper name mismatch: missing={sorted(missing)}, unknown={sorted(unknown)}')
    failed = {name: status for name, status in tampers.items() if status != 'passed'}
    require(not failed, f'failed tamper controls: {failed}')


def validate_saved_receipt(path, fresh):
    saved = json.loads(path.read_text(encoding='utf-8'))

    def persistent(receipt):
        require(isinstance(receipt, dict) and isinstance(receipt.get('frozen'), dict),
                'receipt mismatch: invalid structure')
        record = {**receipt, 'frozen': dict(receipt['frozen'])}
        for section, keys in ((record, ('utc',)), (record['frozen'], ('main', 'head', 'diff_main_tip'))):
            for key in keys:
                require(key in section, f'receipt mismatch: missing {key}')
                del section[key]
        return record

    actual, expected = persistent(saved), persistent(fresh)
    require(actual.keys() == expected.keys(), 'receipt mismatch: field names')
    for key, value in expected.items():
        require(json.dumps(actual[key], sort_keys=True, allow_nan=False)
                == json.dumps(value, sort_keys=True, allow_nan=False), f'receipt mismatch: {key}')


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


def check_import(name, *, is_l1: bool = False):
    root = name.split('.')[0]
    require(root != 'UniversalKernel', f'forbidden import: {name}')
    if is_l1:
        require(root not in L1_FORBIDDEN_ROOTS, f'forbidden L1 import: {name}')


def scan_source(path, *, is_l1: bool = False):
    code = strip_comments_lexical(path.read_text(encoding='utf-8'))
    for pattern in FORBIDDEN:
        match = re.search(pattern, code, re.M)
        require(not match, f'{path.name}: forbidden source: {match and match.group().strip()}')
    for name in re.findall(r'\bimport\s+(?:all\s+)?([\w.«»]+)', code):
        check_import(name.replace('«', '').replace('»', ''), is_l1=is_l1)
    for header in re.findall(r'\btheorem\s+(.*?)(?::=|\bwhere\b)', code, re.S):
        require(not re.search(r'[(\{⦃]\s*(?:\w+\s+)*_h\w*\b', header),
                f'{path.name}: underscore hypothesis in public theorem: {header.split()[0]}')
    return code


def checked(args, **options):
    proc = subprocess.run(args, capture_output=True, text=True, **options)
    require(proc.returncode == 0, f'{args[0]} exited {proc.returncode}:\n{proc.stdout}{proc.stderr}')
    return proc.stdout


def frozen_evidence():
    def git(*args):
        return checked(['git', *args], cwd=LEAN_ROOT)
    return {
        'paths': list(FROZEN),
        'main': git('rev-parse', 'main').strip(),
        'head': git('rev-parse', 'HEAD').strip(),
        'diff_merge_base': git('diff', '--no-renames', '--name-only', '-z', 'main...HEAD', '--', *FROZEN).split('\0')[:-1],
        'diff_main_tip': git('diff', '--no-renames', '--name-only', '-z', 'main', 'HEAD', '--', *FROZEN).split('\0')[:-1],
        'status': git('status', '--porcelain=v1', '--no-renames', '-z', '--untracked-files=all', '--', *FROZEN).split('\0')[:-1],
    }


def check_frozen(evidence):
    require(not evidence['diff_merge_base'] and not evidence['status'],
            f"branch edits or dirty frozen paths: {evidence['diff_merge_base'] + evidence['status']}")


def lean_context(build):
    toolchain = (LEAN_ROOT / 'lean-toolchain').read_text().strip()
    env = dict(os.environ)
    env.pop('LEAN_PATH', None)
    env['LEAN_NUM_THREADS'] = env.get('LEAN_NUM_THREADS', '1')
    manifest = json.loads((LEAN_ROOT / 'lake-manifest.json').read_text())
    packages = LEAN_ROOT / manifest['packagesDir']
    libraries = [LEAN_ROOT, *(packages / dep['name'] for dep in manifest['packages'])]
    fallback = build / '_upstream'
    fallback.mkdir(parents=True, exist_ok=True)
    env['LEAN_PATH'] = os.pathsep.join(
        map(str, [build, *(p / '.lake/build/lib/lean' for p in libraries), fallback]))
    return str(Path(checked(['lean', '+' + toolchain, '--print-prefix'], cwd=LEAN_ROOT).strip()) / 'bin/lean'), env


def lean(context, build, *args):
    binary, env = context
    return subprocess.run([binary, '-j1', '-DwarningAsError=true', *args], cwd=build, env=env,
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
    for cinfo in data.constants do
      let name := cinfo.name
      unless env.getModuleIdxFor? name == some idx do
        throwError "inconsistent module owner: {name}"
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

L1_CLOSURE_AUDIT = r'''import Lean
import MODULE
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  for dep in env.header.moduleNames do
    let root := dep.getRoot
    if root == `Mathlib || root == `OperationalSpace || root == `UniversalKernel || root == `QuantumOperatorLayer || root == `ProbabilityCore || root == `ObservationalChannels then
      throwError "forbidden transitive L1 import: {dep}"
'''


def relative(module):
    return Path(*module.split('.')).with_suffix('.lean')


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_contracts(build, context, path, expected):
    code = scan_source(path)
    examples = re.split(r'^example\s*:\s*', code, flags=re.M)
    require(all(not line.strip() or line.startswith(('import ', 'open ')) for line in examples[0].splitlines()),
            'unexpected contract preamble')
    names = []
    for example in examples[1:]:
        match = re.search(r':=\s*@([\w.]+)\s*\Z', example)
        require(match is not None, 'expected a direct theorem reference in contract')
        names.append(match[1])
    require(sorted(names) == sorted(expected),
            f'headline contract coverage mismatch: diff={set(names) ^ set(expected)}')
    clean(lean(context, build, path))


def ensure_upstream_oleans(build, context):
    """If upstream oleans are absent from .lake/build, compile them into a non-shadowing fallback."""
    build_lib = LEAN_ROOT / '.lake/build/lib/lean'
    fallback = build / '_upstream'
    for mod, rel in (('AlignmentReals', 'alignment-reals/AlignmentReals.lean'),
                     ('FreeEnergyReals', 'free-energy/FreeEnergyReals.lean'),
                     ('OperationalSpace.Base', 'operational-space/OperationalSpace/Base.lean')):
        target = build_lib / relative(mod).with_suffix('.olean')
        if not target.is_file():
            dst = fallback / relative(mod)
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_bytes((LEAN_ROOT / rel).read_bytes())
            clean(lean(context, fallback, '-o', dst.with_suffix('.olean'), dst))


def compile_and_audit(build, context):
    ensure_upstream_oleans(build, context)
    modules = {}
    declarations = {}
    for module in EXPECTED:
        is_l1 = module in L1_MODULES
        source = build / relative(module)
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_bytes((HERE / relative(module)).read_bytes())
        code = scan_source(source, is_l1=is_l1)
        declarations[module] = {PACKAGE + '.' + name: kind for kind, name in re.findall(
            r'^(?:noncomputable\s+)?(theorem|def|abbrev|structure|inductive)\s+([\w.\']+)', code, re.M)}
        modules[module] = {
            'file': relative(module).as_posix(),
            'layer': 'L1' if is_l1 else 'L2',
            'sha256': digest(source),
            'header_imports': [],
            'expected_theorems': [PACKAGE + '.' + name for name in EXPECTED[module]],
            'authored': {},
            'other_constants': {},
        }
    for module in EXPECTED:
        path = relative(module)
        print(f'Building {module}', file=sys.stderr, flush=True)
        flags = ['-DgenInjectivity=false', '-DgenSizeOfSpec=false'] if module in L1_MODULES else []
        modules[module]['compiler_options'] = flags
        clean(lean(context, build, *flags, '-o', path.with_suffix('.olean'), path))
        if module in L1_MODULES:
            l1_driver = build / (module.replace('.', '_') + '_L1Check.lean')
            l1_driver.write_text(L1_CLOSURE_AUDIT.replace('MODULE', module), encoding='utf-8')
            clean(lean(context, build, l1_driver))
    audit_environment(build, context, modules, declarations)
    return modules


def audit_environment(build, context, modules, declarations):
    driver = build / 'FPC3Audit.lean'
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
            check_import(name, is_l1=(mod in L1_MODULES))
            entry['header_imports'].append(name)
        else:
            require(tag == 'C', f'unexpected audit line: {line}')
            name, kind, axiom_text = fields
            axioms = sorted(axiom_text.split(',')) if axiom_text else []
            if mod in L1_MODULES:
                require(axioms == [], f'L1 requires zero axioms: {name}: {axioms}')
            else:
                require(set(axioms) <= STANDARD, f'disallowed axioms: {name}: {axioms}')
            group = entry['authored'] if name in declarations[mod] else entry['other_constants']
            require(name not in group, f'duplicate audit entry: {name}')
            group[name] = {'kind': kind, 'axioms': axioms}
    audited = set()
    for mod, entry in modules.items():
        authored = entry['authored']
        for name, kind in declarations[mod].items():
            require(authored.get(name, {}).get('kind') == {'abbrev': 'def', 'structure': 'inductive'}.get(kind, kind),
                    f'missing or wrong declaration: {name}')
        for name in entry['expected_theorems']:
            require(authored.get(name, {}).get('kind') == 'theorem', f'missing headline theorem: {name}')
        require(entry['header_imports'], f'missing imports: {mod}')
        if mod == PACKAGE:
            required = (set(EXPECTED) - {PACKAGE}) | {
                'Becoming.Kernel.Modal', 'Becoming.EvaluativeIndependence', 'Becoming.FinitePrefixFirewall'}
            require(required <= set(entry['header_imports']), 'missing root synthesis import')
        local = {name for name in entry['header_imports'] if name.split('.')[0] == PACKAGE}
        require(local <= audited, f'{mod}: import not freshly built before its consumer: {local - audited}')
        audited.add(mod)
        entry['authored_theorem_count'], entry['authored_def_count'], entry['authored_type_count'] = (
            sum(item['kind'] == kind for item in authored.values()) for kind in ('theorem', 'def', 'inductive'))
        entry['union_axioms'] = sorted({ax for group in (authored, entry['other_constants'])
                                       for item in group.values() for ax in item['axioms']})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check-only', action='store_true', help='rebuild and authenticate the saved receipt')
    parser.add_argument('--skip-tampers', action='store_true', help='skip tamper controls (inner loop only)')
    args = parser.parse_args()
    sources = {mod: (HERE / relative(mod)).relative_to(LEAN_ROOT).as_posix() for mod in EXPECTED}
    receipt = {
        'row': 'FPC3',
        'package': PACKAGE,
        'bridge_module': PACKAGE,
        'status': 'failed',
        'python_optimize': sys.flags.optimize,
        'utc': datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%S.%fZ'),
        'source_paths': sources,
        'source_sha256': {},
        'modules': {},
        'counts': {},
        'tests': {},
        'frozen': {},
        'toolchain': None,
        'allowed_axioms': sorted(STANDARD),
        'headline_contracts_verified': False,
        'frozen_paths_checked_untouched': False,
        'tampers_checked': False,
    }
    try:
        receipt['toolchain'] = (LEAN_ROOT / 'lean-toolchain').read_text().strip()
        receipt['checker_files'] = {name: digest(HERE / name) for name in CHECKER_FILES}
        receipt['source_sha256'] = {mod: digest(LEAN_ROOT / path) for mod, path in sources.items()}
        with tempfile.TemporaryDirectory(prefix='fpc3-') as temp:
            build = Path(temp)
            context = lean_context(build)
            receipt['modules'] = compile_and_audit(build, context)
            contracts = build / CONTRACTS
            contracts.write_bytes((HERE / CONTRACTS).read_bytes())
            verify_contracts(build, context, contracts,
                             [name for mod in receipt['modules'].values() for name in mod['expected_theorems']])
            require(digest(contracts) == receipt['checker_files'][CONTRACTS], 'contract snapshot mismatch')
            receipt['headline_contracts_verified'] = True
            receipt['counts'] = {kind: sum(mod['authored_' + kind + '_count'] for mod in receipt['modules'].values())
                                 for kind in ('theorem', 'def', 'type')}
            if not args.skip_tampers:
                from test_crypto_closure_tampers import run_tests
                receipt['tests'] = run_tests(build, context, receipt['modules'])
                validate_tamper_results(receipt['tests'])
                receipt['tampers_checked'] = True
            for name, initial in receipt['checker_files'].items():
                require(digest(HERE / name) == initial, f'verification harness changed: {name}')
            for mod, entry in receipt['modules'].items():
                require(entry['sha256'] == receipt['source_sha256'][mod] == digest(HERE / relative(mod)),
                        f'source changed while checking: {mod}')
            receipt['frozen'] = frozen_evidence()
            check_frozen(receipt['frozen'])
            receipt['frozen_paths_checked_untouched'] = True
            receipt['status'] = 'passed'
            if args.check_only:
                require(not args.skip_tampers, '--check-only cannot be combined with --skip-tampers')
                validate_saved_receipt(HERE / 'crypto-closure-verification.json', receipt)
    except (OSError, RuntimeError, ValueError, KeyError, ImportError) as error:
        receipt['status'] = 'failed'
        receipt['error'] = str(error)
    if not args.check_only and not args.skip_tampers:
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=HERE, delete=False) as out:
            json.dump(receipt, out, ensure_ascii=False, indent=2, sort_keys=True)
            out.write('\n')
        os.replace(out.name, HERE / 'crypto-closure-verification.json')
    print(json.dumps({key: value for key, value in receipt.items() if key != 'modules'}, indent=2))
    return int(receipt['status'] != 'passed')


if __name__ == '__main__':
    if not sys.flags.optimize or not sys.flags.dont_write_bytecode:
        os.execv(sys.executable, [sys.executable, '-B', '-O', *sys.argv])
    raise SystemExit(main())
