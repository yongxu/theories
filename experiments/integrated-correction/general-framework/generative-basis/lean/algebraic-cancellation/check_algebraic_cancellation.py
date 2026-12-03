#!/usr/bin/env python3
"""CB3: rebuild a source snapshot, audit its actual environment, then run controls."""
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
PACKAGE = 'AlgebraicCancellation'
EXPECTED = {
    PACKAGE + '.ArithmeticCircuits': '''det_row_add_invariant det_zero_of_two_rows_eq perm_allOnes_eq_factorial perm_allOnes_pos
        det_allOnes_eq_zero perm_not_row_add_invariant field_elimination_row_cancellation_bridge
        permanent_eq_det_of_charTwo det2_slp_eval perm2_slp_eval det3_slp_eval'''.split(),
    PACKAGE + '.SignImpossibilityAndLowerBounds': '''polya_sign_flip_works_n2 polya_impossibility_n3 polya_impossibility_ge_three polya_charTwo_escape
        grenet_det7_computes_perm3 grenetMatrix3_isAffine permPoly_eq_matrix_permanent balanced_register jerrum_snir ncABP_hankel_factorizes
        ncABP_hankel_rank_le_width full_word_hankel_rank_le_width nisan_ncPerm_layer_width
        nisan_ncDet_layer_width nisan_ncPerm_total_size nisan_ncDet_total_size'''.split(),
    PACKAGE + '.BosonSamplingPermanent': '''bosonic_transition_eq_permanent fermionic_transition_eq_det
        bosonicState_norm_one fermionicState_norm_one bosonicState_exchange_symm fermionicState_exchange_antisymm hadamardBS_isUnitary
        hong_ou_mandel_interference linear_optical_unitary_dpi_join'''.split(),
    PACKAGE + '.AlgebraicBooleanFirewall': '''algebraic_sep_cannot_entail_boolean_sep burgisser_and_vp_ne_vnp_not_sufficient_for_boolean
        kernel_verdict_situational_for_interpreted_truth machine_view_cannot_certify_interpreted_truth
        machine_view_closed_classifier algebraicCancellationLaw_holds
        algebraic_cancellation_firewall_not_entails algebraic_cancellation_cannot_entail_target'''.split(),
    PACKAGE: '''finite_prefix_cannot_classify_superpolynomial_size
        finite_benchmark_prefix_cannot_certify_vp_ne_vnp'''.split(),
}
STANDARD = {'Classical.choice', 'Quot.sound', 'propext'}
CONTRACTS = 'HeadlineContracts.lean'
CHECKER_FILES = ('check_algebraic_cancellation.py', 'test_algebraic_cancellation_tampers.py', CONTRACTS)
MANDATORY_TAMPERS = frozenset('''lexical_injection forbidden_imports source_hygiene char_two_permanent_equals_det
    polya_n2_sign_flip_escape grenet_det7_escape hom_boson_vs_fermion_split burgisser_converse_wall semantic_gap_wall evaluative_independence unused_variable_warning
    unreferenced_axiom_leak unused_kernel_premise environment_attribute positive_control
    headline_type_drift missing_or_renamed_tamper_receipt environment_extern
    environment_implemented_by environment_unsafe char_literal_positive_control receipt_integrity dag_sharing_and_ordered_words'''.split())
FROZEN_KERNEL = ('becoming/Becoming', 'operational-space/OperationalSpace', 'umegaki-dpi/UmegakiDPI',
          'quantum-operator-layer', 'quantum-multi-body/QuantumMultiBody',
          'layer-joins/LayerJoins', 'causal-flow-physics', 'projection-audit')
REGISTRATION = ('lakefile.toml', 'periphery-manifest.json')
RECEIPT = HERE / 'algebraic-cancellation-verification.json'
FORBIDDEN = (r'\b(?:sorry|admit|axiom|unsafe|native_decide|opaque|partial)\b', r'skipKernelTC',
             r'(?:@|\battribute)\s*\[[^\]]*\b(?:implemented_by|extern)\b', r'\b(?:lemma|private|class|instance)\b',
             r'\bset_option\s+(?:warningAsError|linter\.)')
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
    for header in re.findall(r'\btheorem\s+(.*?)(?::=|\bwhere\b|\n\s*\|)', code, re.S):
        require(not re.search(r'[(\{⦃]\s*(?:\w+\s+)*_h\w*\b', header),
                f'{path.name}: underscore hypothesis in public theorem: {header.split()[0]}')
    return code


def checked(args, **options):
    proc = subprocess.run(args, capture_output=True, text=True, **options)
    require(proc.returncode == 0, f'{args[0]} exited {proc.returncode}:\n{proc.stdout}{proc.stderr}')
    return proc.stdout


def frozen_paths(branch, head, main):
    if branch not in ('main', 'HEAD') and head != main:
        return FROZEN_KERNEL + REGISTRATION
    return FROZEN_KERNEL


def frozen_evidence():
    def git(*args):
        return checked(['git', *args], cwd=LEAN_ROOT, env={**os.environ, 'GIT_OPTIONAL_LOCKS': '0'})
    branch = git('rev-parse', '--abbrev-ref', 'HEAD').strip()
    head, main = (git('rev-parse', ref).strip() for ref in ('HEAD', 'main'))
    paths = frozen_paths(branch, head, main)
    return {
        'branch': branch, 'paths': list(paths), 'main': main, 'head': head,
        'diff_merge_base': git('diff', '--no-renames', '--name-only', '-z', f'{main}...{head}',
                               '--', *paths).split('\0')[:-1],
        'status': git('status', '--porcelain=v1', '--no-renames', '-z', '--untracked-files=all',
                      '--', *paths).split('\0')[:-1],
    }


def check_frozen(evidence):
    require(isinstance(evidence, dict), 'invalid frozen evidence')
    for key in ('main', 'head'):
        value = evidence.get(key)
        require(isinstance(value, str) and re.fullmatch('[a-f0-9]{40}', value), f'invalid frozen {key}')
    branch = evidence.get('branch')
    require(isinstance(branch, str) and branch, 'invalid frozen branch')
    require(evidence.get('paths') == list(frozen_paths(branch, evidence['head'], evidence['main'])),
            'incorrect frozen paths')
    require(evidence.get('diff_merge_base') == [] and evidence.get('status') == [],
            f"branch edits or dirty frozen paths: {evidence.get('diff_merge_base')}, {evidence.get('status')}")


def lean_context(build):
    toolchain = (LEAN_ROOT / 'lean-toolchain').read_text().strip()
    env = dict(os.environ)
    env.pop('LEAN_PATH', None)
    base = checked(['lake', '+' + toolchain, 'env', 'printenv', 'LEAN_PATH'], cwd=LEAN_ROOT, env=env).strip()
    env['LEAN_PATH'] = os.pathsep.join((str(build), base))
    return str(Path(checked(['lean', '+' + toolchain, '--print-prefix'], cwd=LEAN_ROOT).strip()) / 'bin/lean'), env


def lean(context, build, *args):
    binary, env = context
    return subprocess.run([binary, '-j2', '-DwarningAsError=true', *args], cwd=build, env=env,
                          capture_output=True, text=True)


def clean(proc):
    output = proc.stdout + proc.stderr
    require(proc.returncode == 0 and not re.search(r'\b(?:warning|error)(?:\([^)]*\))?:', output), output)
    return proc.stdout


AUDIT = r'''import Lean
IMPORTS
open Lean Elab Command Meta in
#eval show CommandElabM Unit from do
  let env ← getEnv
  for dep in env.header.moduleNames do
    if dep.getRoot == `UniversalKernel then throwError "forbidden import in closure: {dep}"
  let mut owners : Std.HashMap ModuleIdx Name := {}
  for mod in #[MODULES] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    owners := owners.insert idx mod
    let some data := env.header.moduleData[idx.toNat]? | throwError "missing header {mod}"
    for imp in data.imports do
      IO.println s!"I\t{mod}\t{imp.module}"
  -- Stream the imported constants once, including compiler-generated names outside
  -- the author's namespace. Module ownership comes from the actual environment.
  for (name, cinfo) in env.constants.map₁ do
    let some idx := env.getModuleIdxFor? name | continue
    let some mod := owners[idx]? | continue
    if Lean.isExtern env name || (Lean.Compiler.getImplementedBy? env name).isSome || cinfo.isUnsafe then
      throwError "forbidden constant flags: {name}"
    let kind ← match cinfo with
      | .thmInfo info => do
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


def source_declarations(code):
    # The package uses named namespaces, named/anonymous sections, and dotted declarations.
    scopes = []
    declarations = {}
    commands = re.compile(
        r"^(?:noncomputable )?(namespace|section|end|theorem|def|abbrev|structure|inductive)"
        r"\b(?:[ \t]+([\w.']+))?", re.M)
    for kind, name in commands.findall(code):
        if kind in ('namespace', 'section'):
            scopes.append(name if kind == 'namespace' else '')
        elif kind == 'end':
            require(scopes, 'unexpected end of source scope')
            scopes.pop()
        else:
            qualified = '.'.join([part for part in scopes if part] + [name])
            require(qualified not in declarations, f'duplicate source declaration: {qualified}')
            declarations[qualified] = kind
    require(not scopes, 'unbalanced source namespaces or sections')
    require(len(declarations) == len(re.findall(r'\b(?:theorem|def|abbrev|structure|inductive)\s+', code)),
            'unrecognized source declaration layout')
    return declarations


def compile_and_audit(build, context):
    modules = {}
    declarations = {}
    for module in EXPECTED:
        source = build / relative(module)
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_bytes((HERE / relative(module)).read_bytes())
        code = scan_source(source)
        declarations[module] = source_declarations(code)
        modules[module] = {'file': relative(module).as_posix(), 'sha256': digest(source), 'header_imports': [],
                           'expected_theorems': [PACKAGE + '.' + name for name in EXPECTED[module]],
                           'authored': {}, 'other_constants': {}}
    for module in EXPECTED:
        print(f'Compiling {module}', file=sys.stderr, flush=True)
        path = relative(module)
        clean(lean(context, build, '-o', path.with_suffix('.olean'), path))
    audit_environment(build, context, modules, declarations)
    return modules


def audit_environment(build, context, modules, declarations):
    driver = build / 'CB3Audit.lean'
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
        local = {name for name in entry['header_imports'] if name.split('.')[0] == PACKAGE}
        require(local <= audited, f'{mod}: import not freshly built before its consumer: {local - audited}')
        audited.add(mod)
        entry['authored_theorem_count'], entry['authored_def_count'], entry['authored_type_count'] = (
            sum(item['kind'] == kind for item in authored.values()) for kind in ('theorem', 'def', 'inductive'))
        entry['union_axioms'] = sorted({ax for group in (authored, entry['other_constants'])
                                       for item in group.values() for ax in item['axioms']})
        entry['other_constants_count'] = len(entry['other_constants'])
        entry['other_constants_sha256'] = json_digest(entry['other_constants'])


def json_digest(value):
    encoded = json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(',', ':')).encode('utf-8')
    return hashlib.sha256(encoded).hexdigest()


def audit_digest(modules):
    fields = ('header_imports', 'authored', 'other_constants', 'union_axioms')
    return json_digest({mod: {key: entry[key] for key in fields} for mod, entry in modules.items()})


def source_paths():
    sources = {module: relative(module) for module in EXPECTED}
    require(set(sources.values()) | {Path(CONTRACTS)} == {p.relative_to(HERE) for p in HERE.rglob('*.lean')},
            'package source inventory mismatch')
    return {module: (HERE / path).relative_to(LEAN_ROOT).as_posix() for module, path in sources.items()}


def check_existing(receipt_override=None):
    receipt = json.loads(RECEIPT.read_text(encoding='utf-8')) if receipt_override is None else receipt_override
    require(isinstance(receipt, dict), 'receipt must be an object')
    require('error' not in receipt, 'receipt contains error')
    require(type(receipt.get('python_optimize')) is int and receipt['python_optimize'] == 1,
            'incorrect python_optimize')
    paths = source_paths()
    expected = {
        'row': 'CB3', 'package': PACKAGE, 'bridge_module': PACKAGE, 'status': 'passed',
        'toolchain': (LEAN_ROOT / 'lean-toolchain').read_text().strip(),
        'source_paths': paths, 'source_sha256': {m: digest(LEAN_ROOT / path) for m, path in paths.items()},
        'checker_files': {name: digest(HERE / name) for name in CHECKER_FILES},
        'allowed_axioms': sorted(STANDARD),
    }
    for key, value in expected.items():
        require(receipt.get(key) == value, f'stale or invalid receipt: {key}')
    for flag in ('tampers_checked', 'headline_contracts_verified', 'frozen_paths_checked_untouched'):
        require(receipt.get(flag) is True, f'missing verification: {flag}')
    validate_tamper_results(receipt.get('tests'))
    check_frozen(receipt.get('frozen'))
    check_frozen(frozen_evidence())
    modules = receipt.get('modules')
    require(isinstance(modules, dict) and set(modules) == set(EXPECTED), 'module coverage mismatch')
    audited = set()
    for mod, names in EXPECTED.items():
        entry = modules[mod]
        path = relative(mod)
        require(isinstance(entry, dict) and entry.get('file') == path.as_posix()
                and entry.get('sha256') == digest(HERE / path), f'stale module: {mod}')
        imports = entry.get('header_imports')
        require(isinstance(imports, list) and imports, f'missing imports: {mod}')
        for name in imports:
            require(isinstance(name, str) and name, f'invalid header import: {mod}')
            check_import(name)
            if name.split('.')[0] == PACKAGE:
                require(name in audited, f'local import out of order: {name}')
        audited.add(mod)
        code = scan_source(HERE / path)
        require([name for name in imports if name != 'Init'] == re.findall(r'^import ([\w.]+)$', code, re.M),
                f'header import inventory mismatch: {mod}')
        headlines = [PACKAGE + '.' + name for name in names]
        require(entry.get('expected_theorems') == headlines, f'headline inventory mismatch: {mod}')
        authored, other = entry.get('authored'), entry.get('other_constants')
        require(isinstance(authored, dict) and isinstance(other, dict) and authored.keys().isdisjoint(other),
                f'invalid constant inventory: {mod}')
        union = set()
        for name, item in (*authored.items(), *other.items()):
            require(isinstance(item, dict) and item.get('kind') in ('theorem', 'def', 'inductive', 'ctor', 'recursor'),
                    f'invalid constant kind: {name}')
            axioms = item.get('axioms')
            require(isinstance(axioms, list) and all(isinstance(ax, str) and ax in STANDARD for ax in axioms)
                    and axioms == sorted(set(axioms)), f'disallowed axioms: {name}')
            union.update(axioms)
        require(entry.get('union_axioms') == sorted(union), f'incorrect union_axioms: {mod}')
        kinds = {name: {'structure': 'inductive', 'abbrev': 'def'}.get(kind, kind)
                 for name, kind in source_declarations(code).items()}
        require({name: item['kind'] for name, item in authored.items()} == kinds
                and all(kinds.get(name) == 'theorem' for name in headlines),
                f'authored declaration inventory mismatch: {mod}')
        for label, kind in (('theorem', 'theorem'), ('type', 'inductive'), ('def', 'def')):
            count = entry.get(f'authored_{label}_count')
            require(type(count) is int and count == sum(k == kind for k in kinds.values()),
                    f'incorrect {label} count: {mod}')
        count = entry.get('other_constants_count')
        require(type(count) is int and count == len(other) and count > 0, f'incorrect other_constants_count: {mod}')
        require(entry.get('other_constants_sha256') == json_digest(other), f'incorrect other_constants_sha256: {mod}')
    require(receipt.get('audit_digest') == audit_digest(modules), 'incorrect audit_digest')
    require(receipt.get('counts') == total_counts(modules), 'incorrect aggregate counts')
    if receipt_override is None:
        print(json.dumps({'status': 'passed', 'tampers': len(receipt['tests']), 'check_only': True}))
    return 0


def total_counts(modules):
    return {kind: sum(entry[f'authored_{kind}_count'] for entry in modules.values())
            for kind in ('theorem', 'def', 'type')}


def build_receipt(skip_tampers=False):
    receipt = {'row': 'CB3', 'package': PACKAGE, 'bridge_module': PACKAGE, 'tests': {},
               'status': 'failed', 'python_optimize': sys.flags.optimize,
               'toolchain': (LEAN_ROOT / 'lean-toolchain').read_text().strip(), 'allowed_axioms': sorted(STANDARD),
               'headline_contracts_verified': False, 'frozen_paths_checked_untouched': False, 'tampers_checked': False}
    try:
        require(sys.flags.optimize == 1, 'verification requires python -O')
        receipt['source_paths'] = source_paths()
        with tempfile.TemporaryDirectory(prefix='cb3-') as temp:
            build = Path(temp)
            context = lean_context(build)
            receipt['checker_files'] = {name: digest(HERE / name) for name in CHECKER_FILES}
            receipt['modules'] = compile_and_audit(build, context)
            receipt['source_sha256'] = {m: entry['sha256'] for m, entry in receipt['modules'].items()}
            contracts = build / CONTRACTS
            contracts.write_bytes((HERE / CONTRACTS).read_bytes())
            verify_contracts(build, context, contracts, [name for mod in receipt['modules'].values()
                                                         for name in mod['expected_theorems']])
            require(digest(contracts) == receipt['checker_files'][CONTRACTS], 'contract snapshot mismatch')
            receipt['headline_contracts_verified'] = True
            receipt['counts'] = total_counts(receipt['modules'])
            receipt['audit_digest'] = audit_digest(receipt['modules'])
            receipt['frozen'] = frozen_evidence()
            check_frozen(receipt['frozen'])
            receipt['frozen_paths_checked_untouched'] = True
            if not skip_tampers:
                from test_algebraic_cancellation_tampers import run_tests
                receipt['tests'] = run_tests(build, context, receipt)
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
    receipt['utc'] = datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%SZ')
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--skip-tampers', action='store_true')
    modes.add_argument('--check-only', action='store_true')
    args = parser.parse_args()
    if args.check_only:
        try:
            return check_existing()
        except (KeyError, ValueError, OSError, RuntimeError, TypeError) as error:
            print(json.dumps({'status': 'failed', 'error': str(error)}))
            return 1
    receipt = build_receipt(args.skip_tampers)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=HERE, delete=False) as out:
        json.dump(receipt, out, ensure_ascii=False, indent=2, sort_keys=True)
        out.write('\n')
    os.replace(out.name, RECEIPT)
    print(json.dumps({key: value for key, value in receipt.items() if key != 'modules'}, indent=2))
    return int(receipt['status'] != 'passed')


if __name__ == '__main__':
    if not sys.flags.optimize:
        os.execv(sys.executable, [sys.executable, '-B', '-O', *sys.argv])
    raise SystemExit(main())
