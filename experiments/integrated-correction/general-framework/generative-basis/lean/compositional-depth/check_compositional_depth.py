#!/usr/bin/env python3
"""CB4: rebuild a source snapshot, audit its actual environment, then run controls."""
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
PACKAGE = 'CompositionalDepth'
L1 = PACKAGE + '.KarchmerWigderson'
EXPECTED = {
    L1: '''macro_split_witnesses_micro_coord kw_of_formula formula_of_kw formula_of_kw_total
        empty_B_counterexample kw_swap_dissolves_not khrapchenko_leaves_bound khrapchenko_formula_leaves_bound
        khrapchenko_depth_bound parity_formula_leaves_quadratic kw_compose_upper khrapchenko_balanced_compose_exact
        balanced_khrapchenko_product balanced_composed_formula_bound unbalanced_xor_and_khrap_gap
        parity_iter_compose univ_leaves_lower_bound univ_depth_lower_bound universal_relation_compose_depth'''.split(),
    PACKAGE + '.KRWPotentialAndTilting': '''partitionFn_split_conservation dv_conditional_drift_bound
        dv_one_bit_branch_drift partitionFn_sum_leafRects_eq kw_protocol_dv_leaves_lower_bound
        kw_protocol_dv_depth_lower_bound kw_protocol_dv_log_depth_lower_bound kw_dv_monotone_theta_witness
        krw_iterated_depth_linear krw_conditional_escapes_nc1 krw_superlog_escapes_every_nc1_constant
        krw_parity_two_threshold krw_cross_block_correlation_wall'''.split(),
    PACKAGE + '.NegationSeamsAndPhaseTransition': '''monotone_zero_decreases neg_circuit_seam_partition
        markov_negation_lower_bound fischer_poly_inverter_exists monotone_bijection_is_coord_perm
        uniform_chain_expected_decreases no_prf_below_log_negations keyed_chain_advantage
        chain_step_baseNorm_eq_variation'''.split(),
    PACKAGE + '.NaturalProofsAndMetaFirewall': '''razborov_rudich_breaks_prf natural_proofs_paramIndep_firewall
        natural_proofs_witness_pair vacuum_window_vs_prf_ceiling_dichotomy shannon_chain_rule_symmetry
        shannon_bijection_zero_asymmetry kt_forward_low_conditional kt_symmetry_of_information_implies_boundedInverse
        no_fast_inverter_forces_kt_asymmetry identity_inverted_at_same_fuel extRes_sound php_extRes_poly_refutation phpCNF_unsat_via_extRes'''.split(),
    PACKAGE: '''finite_depth_prefix_cannot_certify_asymptotic_krw sound_prefix_monitor_passes_asymptotic_collapse
        finite_prf_audit_prefix_cannot_certify_asymptotic_security chain_test_natural_proofs_gap
        compositional_depth_firewall_not_entails compositional_depth_cannot_entail_target'''.split(),
}
STANDARD = {'Classical.choice', 'Quot.sound', 'propext'}
CONTRACTS = 'HeadlineContracts.lean'
CHECKER_FILES = ('check_compositional_depth.py', 'test_compositional_depth_tampers.py', CONTRACTS)
MANDATORY_TAMPERS = frozenset('''lexical_injection forbidden_imports source_hygiene unused_variable_warning
    unreferenced_axiom_leak l1_axiom_leak unused_kernel_premise environment_attribute environment_extern
    environment_implemented_by environment_unsafe positive_control char_literal_positive_control headline_type_drift
    missing_or_renamed_tamper_receipt check_only_receipt_mismatch empty_b_degenerate_kw unbalanced_khrapchenko_skew cross_block_correlation_wall
    monotone_bijection_owp_wall natural_proofs_prf_wall evaluative_independence'''.split())
PROJECTION = Path('projection-audit/ProjectionAudit/Core.lean')
FROZEN = ('becoming/GenerativeCore.lean', 'GenerativeCore.lean', 'lean-toolchain')
FORBIDDEN = (r'\b(?:sorry|admit|axiom|unsafe|native_decide|opaque|partial)\b', r'skipKernelTC',
             r'@\s*\[[^\]]*\b(?:implemented_by|extern)\b', r'\b(?:lemma|private|class|instance)\b',
             r'\bset_option\s+(?:warningAsError|linter\.)', r'#\s*(?:exit|eval|reduce)\b')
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
        # Canonical JSON distinguishes booleans from numbers (Python equality does not).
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


def frozen_evidence():
    try:
        import pygit2
    except ModuleNotFoundError as error:
        if error.name != 'pygit2':
            raise
    else:
        repo = pygit2.Repository(pygit2.discover_repository(str(LEAN_ROOT)))
        prefix = LEAN_ROOT.relative_to(repo.workdir)
        roots = {Path(path.removeprefix(':(top)')) if path.startswith(':(top)') else prefix / path
                 for path in FROZEN}

        def frozen(path):
            path = Path(path)
            return path in roots or any(parent in roots for parent in path.parents)

        main = repo.revparse_single('refs/heads/main')
        head = repo.head.peel(pygit2.Commit)
        base = repo.merge_base(main.id, head.id)
        require(base is not None, 'no merge base with main')

        def changed(start):
            return sorted({delta.new_file.path for delta in repo.diff(start, head).deltas
                           if frozen(delta.new_file.path)})

        return {'paths': list(FROZEN), 'main': str(main.id), 'head': str(head.id),
                'diff_merge_base': changed(base), 'diff_main_tip': changed(main),
                'status': sorted(path for path in repo.status(untracked_files='all') if frozen(path))}

    def git(*args):
        return checked(['git', *args], cwd=LEAN_ROOT)
    return {'paths': list(FROZEN), 'main': git('rev-parse', 'main').strip(), 'head': git('rev-parse', 'HEAD').strip(),
            'diff_merge_base': git('diff', '--no-renames', '--name-only', '-z', 'main...HEAD', '--', *FROZEN).split('\0')[:-1],
            'diff_main_tip': git('diff', '--no-renames', '--name-only', '-z', 'main', 'HEAD', '--', *FROZEN).split('\0')[:-1],
            'status': git('status', '--porcelain=v1', '--no-renames', '-z', '--untracked-files=all',
                          '--', *FROZEN).split('\0')[:-1]}


def check_frozen(evidence):
    require(not evidence['diff_merge_base'] and not evidence['status'],
            f"branch edits or dirty frozen paths: {evidence['diff_merge_base'] + evidence['status']}")


def lean_context(build):
    toolchain = (LEAN_ROOT / 'lean-toolchain').read_text().strip()
    env = dict(os.environ)
    env.pop('LEAN_PATH', None)
    manifest = json.loads((LEAN_ROOT / 'lake-manifest.json').read_text())
    packages = LEAN_ROOT / manifest['packagesDir']
    libraries = [LEAN_ROOT, *(packages / dep['name'] for dep in manifest['packages'])]
    env['LEAN_PATH'] = os.pathsep.join(map(str, [build, *(p / '.lake/build/lib/lean' for p in libraries)]))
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
    require(sorted(names) == sorted(expected), 'headline contract coverage mismatch')
    clean(lean(context, build, path))


def compile_and_audit(build, context):
    modules = {}
    declarations = {}
    for module in EXPECTED:
        source = build / relative(module)
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_bytes((HERE / relative(module)).read_bytes())
        code = scan_source(source)
        declarations[module] = {PACKAGE + '.' + name: kind for kind, name in re.findall(
            r'^(?:noncomputable\s+)?(theorem|def|abbrev|structure|inductive)\s+([\w.\']+)', code, re.M)}
        modules[module] = {'file': relative(module).as_posix(), 'sha256': digest(source), 'header_imports': [],
                           'expected_theorems': [PACKAGE + '.' + name for name in EXPECTED[module]],
                           'authored': {}, 'other_constants': {}}
    # This sibling is outside the shared Lake target. Build its tracked source
    # into the fresh search path as well, independent of any package-local cache.
    dependency = build / relative('ProjectionAudit.Core')
    dependency.parent.mkdir(parents=True, exist_ok=True)
    dependency.write_bytes((LEAN_ROOT / PROJECTION).read_bytes())
    clean(lean(context, build, '-o', dependency.with_suffix('.olean'), dependency))
    for module in EXPECTED:
        path = relative(module)
        print(f'Building {module}', file=sys.stderr, flush=True)
        # These optional compiler products are unused by the development.
        # L1 constructor injEq would introduce propext. sizeOf_spec ignores proof fields.
        flags = ['-DgenInjectivity=false', '-DgenSizeOfSpec=false'] if module == L1 else []
        modules[module]['compiler_options'] = flags
        clean(lean(context, build, *flags, '-o', path.with_suffix('.olean'), path))
    audit_environment(build, context, modules, declarations)
    return modules


def audit_environment(build, context, modules, declarations):
    driver = build / 'CB4Audit.lean'
    driver.write_text(AUDIT.replace('IMPORTS', '\n'.join('import ' + mod for mod in modules))
                      .replace('MODULES', ', '.join('`' + mod for mod in modules)), encoding='utf-8')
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
            if mod == L1:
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
                'Becoming.FinitePrefixFirewall', 'OperationalSpace.Base'}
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
    args = parser.parse_args()
    sources = {mod: (HERE / relative(mod)).relative_to(LEAN_ROOT).as_posix() for mod in EXPECTED}
    receipt = {'row': 'CB4', 'package': PACKAGE, 'bridge_module': PACKAGE, 'status': 'failed',
               'python_optimize': sys.flags.optimize,
               'scope': 'CompositionalDepth (CB4, L1-L3-constructive): Karchmer-Wigderson duality & non-monotone Khrapchenko bounds, theta-tilted Donsker-Varadhan combinatorial rectangles & conditional KRW slope theorems, Markov-Fischer finite-NOT seam bounds & low-negation PRF obstruction, Razborov-Rudich Natural Proofs firewall, equal-fuel bounded-description asymmetry, and Cook <= 20 n^4 Extended-Resolution PHP_n refutation. What is not proved here (Rule 2): P != NP, P not in NC^1, general KRW conjecture, or empirical correspondence.',
               'utc': datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%S.%fZ'), 'source_paths': sources,
               'source_sha256': {},
               'modules': {}, 'counts': {}, 'tests': {}, 'frozen': {},
               'toolchain': None, 'allowed_axioms': sorted(STANDARD),
               'headline_contracts_verified': False, 'frozen_paths_checked_untouched': False, 'tampers_checked': False}
    try:
        receipt['toolchain'] = (LEAN_ROOT / 'lean-toolchain').read_text().strip()
        receipt['checker_files'] = {name: digest(HERE / name) for name in CHECKER_FILES}
        receipt['source_sha256'] = {mod: digest(LEAN_ROOT / path) for mod, path in sources.items()}
        receipt['dependencies'] = {'ProjectionAudit.Core': {'path': str(PROJECTION),
                                                           'sha256': digest(LEAN_ROOT / PROJECTION)}}
        with tempfile.TemporaryDirectory(prefix='cb4-') as temp:
            build = Path(temp)
            context = lean_context(build)
            receipt['modules'] = compile_and_audit(build, context)
            contracts = build / CONTRACTS
            contracts.write_bytes((HERE / CONTRACTS).read_bytes())
            verify_contracts(build, context, contracts, [name for mod in receipt['modules'].values()
                                                         for name in mod['expected_theorems']])
            require(digest(contracts) == receipt['checker_files'][CONTRACTS], 'contract snapshot mismatch')
            receipt['headline_contracts_verified'] = True
            receipt['counts'] = {kind: sum(mod['authored_' + kind + '_count'] for mod in receipt['modules'].values())
                                 for kind in ('theorem', 'def', 'type')}
            from test_compositional_depth_tampers import run_tests
            receipt['tests'] = run_tests(build, context, receipt['modules'])
            validate_tamper_results(receipt['tests'])
            receipt['tampers_checked'] = True
            for name, initial in receipt['checker_files'].items():
                require(digest(HERE / name) == initial, f'verification harness changed: {name}')
            for mod, entry in receipt['modules'].items():
                require(entry['sha256'] == receipt['source_sha256'][mod] == digest(HERE / relative(mod)),
                        f'source changed while checking: {mod}')
            require(digest(build / relative('ProjectionAudit.Core')) == receipt['dependencies']['ProjectionAudit.Core']['sha256']
                    == digest(LEAN_ROOT / PROJECTION), 'projection dependency snapshot mismatch')
            receipt['frozen'] = frozen_evidence()
            check_frozen(receipt['frozen'])
            receipt['frozen_paths_checked_untouched'] = True
            receipt['status'] = 'passed'
            if args.check_only:
                validate_saved_receipt(HERE / 'compositional-depth-verification.json', receipt)
    except (OSError, RuntimeError, ValueError, KeyError, ImportError) as error:
        receipt['status'] = 'failed'
        receipt['error'] = str(error)
    if not args.check_only:
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=HERE, delete=False) as out:
            json.dump(receipt, out, ensure_ascii=False, indent=2, sort_keys=True)
            out.write('\n')
        os.replace(out.name, HERE / 'compositional-depth-verification.json')
    print(json.dumps({key: value for key, value in receipt.items() if key != 'modules'}, indent=2))
    return int(receipt['status'] != 'passed')


if __name__ == '__main__':
    if not sys.flags.optimize or not sys.flags.dont_write_bytecode:
        os.execv(sys.executable, [sys.executable, '-B', '-O', *sys.argv])
    raise SystemExit(main())
