#!/usr/bin/env python3
"""CB2: rebuild a source snapshot, audit L1 purity and full environment, then run controls."""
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
PACKAGE = 'ComputationalArrow'
L1_MODULES = frozenset({
    PACKAGE + '.CausalAsymmetry',
    PACKAGE + '.CompositionalScaffolding',
})
MODULE_NAMESPACE = {
    PACKAGE + '.DescriptionBridge': PACKAGE + '.CausalAsymmetry',
    PACKAGE + '.CausalAsymmetry': PACKAGE + '.CausalAsymmetry',
    PACKAGE + '.CompositionalScaffolding': PACKAGE + '.CompositionalScaffolding',
    PACKAGE + '.CausalLoopAndNonlinearCollapse': PACKAGE,
    PACKAGE + '.TwoArrowsOfTime': PACKAGE,
    PACKAGE: PACKAGE,
}
EXPECTED = {
    PACKAGE + '.CausalAsymmetry': '''PolyClock.eval_polyBound averageCaseOneWay_iff exp_not_polyBound search_from_decision_prefix
        decisionCollapse_implies_searchCollapse collapse_kills_worst_case_owf
        collapse_kills_average_case_owf erasure_not_uniquely_recoverable
        collapse_inverts_kt_seed
        open_unfolding_survives_static_collapse'''.split(),
    PACKAGE + '.DescriptionBridge': ['kt_counting_incompressible'],
    PACKAGE + '.CompositionalScaffolding': '''funnel_reaches_ground_within_rank
        modular_scaffold_lt_flat_search uniform_scaffold_exponential_gap
        needle_query_lower_bound local_trap_does_not_imply_global_hardness
        passthrough_modular_verification_sound lossless_opaque_trojan_query_wall
        no_sublinear_sound_complete_blackbox_trojan_detector'''.split(),
    PACKAGE + '.CausalLoopAndNonlinearCollapse': '''linear_cptp_cannot_amplify_sat_signal
        linear_cptp_sat_single_witness_exponential_wall deutsch_ctc_decides_sat_exactly
        deutsch_ctc_unique_witness_violates_cptp_wall postSelect_sat_constant_gap
        postSelect_violates_cptp_dpi nonlinearAmp_amplifies_sat_in_linear_steps
        nonlinearAmp_violates_cptp_dpi'''.split(),
    PACKAGE + '.TwoArrowsOfTime': '''closed_permUnitary_zero_localEntropyProduction
        sym2Gen_generates_all generating_basis_zero_entropy_finite_but_high_complexity
        zero_entropy_unitary_exceeds_circuit_bound most_zero_entropy_permutations_high_complexity
        qubits_poly_circuit_beaten_by_zero_entropy_unitaries two_arrows_independent
        pauli_otp_globally_pure_locally_maxMixed pauli_otp_stinespring_entropy_production'''.split(),
    PACKAGE: '''prefixSat_iff_verifier_sat np_hardness_refutes_poly_deutsch_ctc
        np_hardness_refutes_poly_postselection np_hardness_refutes_poly_nonlinear_amp
        open_unfolding_independent_of_np_hardness
        finite_benchmark_prefix_cannot_certify_superpoly_hardness
        sound_hardness_monitor_passes_hidden_poly_shortcut
        joint_two_arrows_empirical_prefix_firewall
        computational_arrow_firewall_not_entails
        computational_arrow_cannot_entail_target'''.split(),
}
EXPECTED_KERNEL_CONSTANTS = {
    PACKAGE + '.CausalAsymmetry': 213,
    PACKAGE + '.DescriptionBridge': 30,
    PACKAGE + '.CompositionalScaffolding': 422,
    PACKAGE + '.CausalLoopAndNonlinearCollapse': 103,
    PACKAGE + '.TwoArrowsOfTime': 143,
    PACKAGE: 109,
}
STANDARD = {'Classical.choice', 'Quot.sound', 'propext'}
CONTRACTS = 'HeadlineContracts.lean'
RECEIPT_NAME = 'computational-arrow-verification.json'
CHECKER_FILES = ('check_computational_arrow.py', 'test_computational_arrow_tampers.py', CONTRACTS)
MANDATORY_TAMPERS = frozenset('''lexical_injection forbidden_imports l1_mathlib_import_leak
    source_hygiene unused_variable_warning unreferenced_axiom_leak l1_zero_axiom_leak
    unused_kernel_premise environment_extern environment_implemented_by environment_unsafe
    char_literal_positive_control headline_type_drift missing_or_renamed_tamper_receipt
    receipt_counts_status skip_tampers_status repo_root_gate positive_control wall_erasure_unique_recovery wall_local_trap_funnel
    wall_cptp_amplifies_sat wall_finite_prefix_certifies_hardness
    wall_evaluative_independence check_only_rejects_skip_tampers_combo
    check_only_rejects_l1_header_mathlib check_only_rejects_zero_l1_closure
    check_only_rejects_bad_allowed_axioms check_only_rejects_deleted_generated_constant'''.split())
REPO_ROOT = LEAN_ROOT.parents[4]
L1_ALLOWED_ROOTS = {'Init', 'Std', 'Becoming', 'GenerativeCore', 'ProjectionAudit', 'ComputationalArrow'}
AUTHORIZED_DIRS = (HERE.relative_to(REPO_ROOT).as_posix() + '/', 'experiments/computational-arrow-lab/')
AUTHORIZED_FILES = {
    'theories/becoming/COMPUTATIONAL-ARROW.md', 'theories/becoming/COMPUTATIONAL-ARROW.zh.md',
    '_process/board/rows/CB2.md',
    'sources/15-codex-theory-conversations/2026-12-03-computational-arrow-np-hardness-postulate.md',
}
FORBIDDEN = (
    r'\b(?:sorry|admit|axiom|unsafe|native_decide|opaque|partial)\b',
    r'skipKernelTC',
    r'@\s*\[[^\]]*\b(?:implemented_by|extern)\b',
    r'\b(?:lemma|private|class|instance)\b',
    r'\bset_option\s+(?:warningAsError|linter\.)',
)
MARKET_WORDS = frozenset({
    'cost', 'costs', 'costly', 'costing', 'charge', 'charges', 'charged', 'charging', 'budget',
    'budgets', 'budgeted', 'pay', 'pays', 'paying', 'payment', 'payments', 'paid', 'price',
    'prices', 'priced', 'pricing', 'spend', 'spends', 'spending', 'spent', 'accounting', 'credit',
    'credits', 'credited', 'crediting', 'fee', 'fees', 'profit', 'profits', 'profitable', 'fund',
    'funds', 'funded', 'funding',
})
CHAR_LITERAL = re.compile(r"(?<![\w'])'(?:[^'\\\n]|\\(?:x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}|[^\n]))'")
DECL_RE = re.compile(r'\b(theorem|def|abbrev|structure|inductive)\s+([\w.\']+)')


def require(condition, message):
    if not condition:
        raise RuntimeError(str(message))


def name_words(full: str) -> list[str]:
    """Lower-case lexical words of a Lean declaration name."""
    return [w.lower() for part in re.split(r"[._']", full)
            for w in re.findall(r'[A-Z]?[a-z]+|[A-Z]+(?![a-z])|[0-9]+', part)]


def check_market_words(name: str) -> None:
    bad = sorted(set(name_words(name)) & MARKET_WORDS)
    require(not bad, f'forbidden MARKET_WORDS in declaration name {name}: {bad}')


def validate_tamper_results(tampers: dict) -> None:
    require(isinstance(tampers, dict), 'tamper results must be a dictionary')
    missing, unknown = MANDATORY_TAMPERS - tampers.keys(), tampers.keys() - MANDATORY_TAMPERS
    require(not missing and not unknown, f'tamper name mismatch: missing={sorted(missing)}, unknown={sorted(unknown)}')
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


def check_import(name: str, is_l1: bool = False) -> None:
    root = name.split('.')[0]
    require(root != 'UniversalKernel', f'forbidden import: {name}')
    if is_l1:
        require(root in L1_ALLOWED_ROOTS, f'forbidden L1 {root} import: {name}')


def scan_source(path: Path, is_l1: bool = False) -> str:
    code = strip_comments_lexical(path.read_text(encoding='utf-8'))
    for pattern in FORBIDDEN:
        match = re.search(pattern, code, re.M)
        require(not match, f'{path.name}: forbidden source: {match and match.group().strip()}')
    for name in re.findall(r'\bimport\s+(?:all\s+)?([\w.«»]+)', code):
        check_import(name.replace('«', '').replace('»', ''), is_l1=is_l1)
    for header in re.findall(r'\btheorem\s+(.*?)(?::=|\bwhere\b)', code, re.S):
        require(not re.search(r'[(\{⦃]\s*(?:\w+\s+)*_h\w*\b', header),
                f'{path.name}: underscore hypothesis in public theorem: {header.split()[0]}')
    for _, decl_name in DECL_RE.findall(code):
        check_market_words(decl_name)
    return code


def checked(args, **options) -> str:
    proc = subprocess.run(args, capture_output=True, text=True, **options)
    require(proc.returncode == 0, f'{args[0]} exited {proc.returncode}:\n{proc.stdout}{proc.stderr}')
    return proc.stdout


FROZEN_CHECK_PATHS = (
    'experiments/integrated-correction/general-framework/generative-basis/lean/becoming/GenerativeCore.lean',
    'experiments/integrated-correction/general-framework/generative-basis/lean/lean-toolchain',
    'papers/CATALOG.json',
)

def frozen_evidence() -> dict:
    def git(*args):
        return checked(['git', *args], cwd=REPO_ROOT)
    return {
        'main': git('rev-parse', 'main').strip(), 'head': git('rev-parse', 'HEAD').strip(),
        'diff_merge_base': git('diff', '--no-renames', '--name-only', '-z', 'main...HEAD', '--', *FROZEN_CHECK_PATHS).split('\0')[:-1],
        'status': [entry[3:] for entry in git('status', '--porcelain=v1', '--no-renames', '-z',
                   '--untracked-files=all', '--', *FROZEN_CHECK_PATHS).split('\0')[:-1]],
    }


def check_frozen(evidence: dict) -> None:
    for path in evidence['diff_merge_base'] + evidence['status']:
        require(path in AUTHORIZED_FILES or path.startswith(AUTHORIZED_DIRS), f'unauthorized path: {path}')


def lean_context(build: Path):
    toolchain = (LEAN_ROOT / 'lean-toolchain').read_text(encoding='utf-8').strip()
    env = dict(os.environ)
    env.pop('LEAN_PATH', None)
    base = checked(['lake', '+' + toolchain, 'env', 'printenv', 'LEAN_PATH'], cwd=LEAN_ROOT, env=env).strip()
    env['LEAN_PATH'] = os.pathsep.join((str(build), base))
    binary = str(Path(checked(['lean', '+' + toolchain, '--print-prefix'], cwd=LEAN_ROOT).strip()) / 'bin/lean')
    return binary, env


def lean(context, build: Path, *args):
    binary, env = context
    return subprocess.run([binary, '-j1', '-DwarningAsError=true', *args], cwd=build, env=env,
                          capture_output=True, text=True)


def clean(proc) -> str:
    output = proc.stdout + proc.stderr
    require(proc.returncode == 0 and not re.search(r'\b(?:warning|error):', output), output)
    return proc.stdout


L1_CLOSURE_AUDIT = r'''import Lean
IMPORTS
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  for dep in env.header.moduleNames do
    if dep.getRoot == `Mathlib || dep.getRoot == `UniversalKernel then
      throwError "forbidden import in L1 closure: {dep}"
  let mut queue : List Name := [L1_LIST]
  let mut visited : NameSet := {}
  while !queue.isEmpty do
    match queue with
    | [] => pure ()
    | mod :: rest =>
      queue := rest
      unless visited.contains mod do
        visited := visited.insert mod
        let root := mod.getRoot
        if root == `Mathlib || root == `UniversalKernel || root == `Lean then
          throwError "forbidden import in L1 closure: {mod}"
        IO.println s!"L1_DEP\t{mod}"
        if let some idx := env.getModuleIdx? mod then
          if let some data := env.header.moduleData[idx.toNat]? then
            for imp in data.imports do
              unless visited.contains imp.module do
                queue := imp.module :: queue
'''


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
    for (name, cinfo) in env.constants.map₁.toList do
      if env.getModuleIdxFor? name == some idx then
        if Lean.isExtern env name || (Lean.Compiler.getImplementedBy? env name).isSome || cinfo.isUnsafe then
          throwError "forbidden constant flags: {name}"
        let kind ← match cinfo with
          | .thmInfo info => do
            let dr ← liftCoreM <| findDeclarationRanges? name
            let isGeneratedSizeOfSpec := !dr.isSome && (match name with | .str _ "sizeOf_spec" => true | _ => false)
            unless name.isInternal || isGeneratedSizeOfSpec do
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


def relative(module: str) -> Path:
    return Path(*module.split('.')).with_suffix('.lean')


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def full_theorem_name(module: str, short_name: str) -> str:
    return MODULE_NAMESPACE[module] + '.' + short_name


def verify_contracts(build: Path, context, path: Path, expected: list[str]) -> None:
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
            f'headline contract coverage mismatch: missing={sorted(set(expected) - set(names))}, '
            f'extra={sorted(set(names) - set(expected))}')
    clean(lean(context, build, path))


def audit_l1_import_closure(build: Path, context, l1_modules) -> list[str]:
    l1_list = sorted(l1_modules)
    require(bool(l1_list), 'empty L1 module list')
    driver = build / 'CB2L1ClosureAudit.lean'
    driver.write_text(
        L1_CLOSURE_AUDIT.replace('IMPORTS', '\n'.join('import ' + mod for mod in l1_list))
                        .replace('L1_LIST', ', '.join('`' + mod for mod in l1_list)),
        encoding='utf-8',
    )
    output = clean(lean(context, build, driver))
    deps = []
    for line in output.splitlines():
        tag, dep = line.split('\t')
        require(tag == 'L1_DEP', f'unexpected L1 closure audit line: {line}')
        check_import(dep, is_l1=True)
        deps.append(dep)
    require(all(mod in deps for mod in l1_list), f'L1 modules missing from closure output: {l1_list}')
    return sorted(deps)


def compile_and_audit(build: Path, context):
    modules = {}
    declarations = {}
    for module in EXPECTED:
        source = build / relative(module)
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_bytes((HERE / relative(module)).read_bytes())
        is_l1 = module in L1_MODULES
        code = scan_source(source, is_l1=is_l1)
        ns = MODULE_NAMESPACE[module]
        declarations[module] = {ns + '.' + name: kind for kind, name in DECL_RE.findall(code)}
        modules[module] = {
            'file': relative(module).as_posix(),
            'layer': 'L1-zero-axiom' if is_l1 else 'L2/L3-standard',
            'sha256': digest(source),
            'header_imports': [],
            'expected_theorems': [full_theorem_name(module, name) for name in EXPECTED[module]],
            'authored': {},
            'other_constants': {},
        }
    for module in EXPECTED:
        path = relative(module)
        clean(lean(context, build, '-o', path.with_suffix('.olean'), path))
    l1_closure = audit_l1_import_closure(build, context, L1_MODULES)
    audit_environment(build, context, modules, declarations, l1_modules=L1_MODULES)
    for mod, entry in modules.items():
        check_kernel_count(mod, entry['total_constant_count'])
    return modules, l1_closure


def audit_environment(build: Path, context, modules: dict, declarations: dict, l1_modules=L1_MODULES) -> None:
    driver = build / 'CB2Audit.lean'
    driver.write_text(
        AUDIT.replace('IMPORTS', '\n'.join('import ' + mod for mod in modules))
             .replace('MODULES', ', '.join('`' + mod for mod in modules)),
        encoding='utf-8',
    )
    output = clean(lean(context, build, driver))
    l1_set = set(l1_modules)
    for line in output.splitlines():
        tag, mod, *fields = line.split('\t')
        entry = modules[mod]
        if tag == 'I':
            name, = fields
            check_import(name, is_l1=(mod in l1_set))
            entry['header_imports'].append(name)
        else:
            require(tag == 'C', f'unexpected audit line: {line}')
            name, kind, axiom_text = fields
            axioms = sorted(axiom_text.split(',')) if axiom_text else []
            if mod in l1_set:
                require(axioms == [], f'L1 non-zero axioms: {name}: {axioms}')
            else:
                require(set(axioms) <= STANDARD, f'disallowed axioms: {name}: {axioms}')
            group = entry['authored'] if name in declarations[mod] else entry['other_constants']
            if name in declarations[mod]:
                check_market_words(name)
            require(name not in group, f'duplicate audit entry: {name}')
            group[name] = {'kind': kind, 'axioms': axioms}
    audited = set()
    for mod, entry in modules.items():
        authored = entry['authored']
        for name, kind in declarations[mod].items():
            expected_kind = {'abbrev': 'def', 'structure': 'inductive', 'inductive': 'inductive'}.get(kind, kind)
            require(authored.get(name, {}).get('kind') == expected_kind,
                    f'missing or wrong declaration: {name} (expected {expected_kind}, got {authored.get(name)})')
        for name in entry['expected_theorems']:
            require(authored.get(name, {}).get('kind') == 'theorem', f'missing headline theorem: {name}')
        require(entry['header_imports'], f'missing imports: {mod}')
        local = {name for name in entry['header_imports'] if name.split('.')[0] == PACKAGE}
        require(local <= audited, f'{mod}: import not freshly built before its consumer: {local - audited}')
        audited.add(mod)
        entry['authored_theorem_count'], entry['authored_def_count'], entry['authored_type_count'] = (
            sum(item['kind'] == kind for item in authored.values()) for kind in ('theorem', 'def', 'inductive'))
        entry['total_constant_count'] = len(authored) + len(entry['other_constants'])
        entry['union_axioms'] = sorted({ax for group in (authored, entry['other_constants'])
                                        for item in group.values() for ax in item['axioms']})
        if mod in l1_set:
            require(entry['union_axioms'] == [], f'L1 module union axioms non-empty: {mod}: {entry["union_axioms"]}')


def check_kernel_count(mod: str, size: int) -> None:
    expected = EXPECTED_KERNEL_CONSTANTS[mod]
    require(size == expected, f'kernel inventory drift: {mod}: expected {expected}, got {size}')


def verify_receipt_only(receipt: dict) -> None:
    toolchain = (LEAN_ROOT / 'lean-toolchain').read_text(encoding='utf-8').strip()
    require(receipt.get('row') == 'CB2', f"unexpected row: {receipt.get('row')}")
    require(receipt.get('package') == PACKAGE, f"unexpected package: {receipt.get('package')}")
    require(receipt.get('allowed_axioms') == sorted(STANDARD), 'allowed_axioms mismatch')
    require(receipt.get('status') == 'passed', f"receipt status not passed: {receipt.get('status')}")
    require(receipt.get('toolchain') == toolchain,
            f"receipt toolchain {receipt.get('toolchain')!r} != {toolchain!r}")
    require(receipt.get('l1_zero_axiom_verified') is True, 'l1_zero_axiom_verified is not true')
    require(receipt.get('headline_contracts_verified') is True, 'headline_contracts_verified is not true')
    require(receipt.get('frozen_paths_checked_untouched') is True, 'frozen_paths_checked_untouched is not true')
    require(receipt.get('tampers_checked') is True, 'tampers_checked is not true')
    require(receipt.get('l1_zero_axiom_modules') == sorted(L1_MODULES), 'L1 module set mismatch')
    closure = receipt.get('l1_import_closure_modules')
    require(isinstance(closure, list) and all(isinstance(mod, str) and mod for mod in closure)
            and closure == sorted(set(closure)) and L1_MODULES <= set(closure), 'invalid L1 closure modules')
    require(receipt.get('l1_import_closure_count') == len(closure) >= len(L1_MODULES) + 3,
            'L1 closure count mismatch')
    roots = {mod.split('.')[0] for mod in closure}
    require(receipt.get('l1_import_closure_roots') == sorted(roots)
            and {'Becoming', PACKAGE} <= roots <= L1_ALLOWED_ROOTS, 'invalid L1 closure roots')
    source_paths = receipt.get('source_paths') or {}
    source_sha256 = receipt.get('source_sha256') or {}
    modules = receipt.get('modules') or {}
    require(set(modules) == set(EXPECTED), 'module keys mismatch in receipt')
    counts = dict.fromkeys(('theorem', 'def', 'type', 'authored_total', 'kernel_constants'), 0)
    require(set(source_paths) == set(source_sha256) == set(EXPECTED), 'source coverage mismatch')
    require(receipt.get('headline_contract_count') == sum(map(len, EXPECTED.values())), 'contract count mismatch')
    for mod in EXPECTED:
        rel_from_lean = (HERE / relative(mod)).relative_to(LEAN_ROOT).as_posix()
        require(source_paths.get(mod) == rel_from_lean, f'source_paths mismatch for {mod}')
        live_sha = digest(HERE / relative(mod))
        require(source_sha256.get(mod) == live_sha, f'stale source_sha256 for {mod}')
        require(modules[mod].get('sha256') == live_sha, f'stale modules[{mod}].sha256')
        entry = modules[mod]
        imports = entry.get('header_imports')
        require(isinstance(imports, list) and imports and all(isinstance(imp, str) and imp for imp in imports),
                f'invalid header imports: {mod}')
        for imp in imports:
            check_import(imp, mod in L1_MODULES)
            require('UniversalKernel' not in imp.split('.'), f'forbidden header import: {imp}')
            if mod in L1_MODULES:
                require(imp in closure, f'L1 header missing from closure: {imp}')
        authored, generated = entry['authored'], entry['other_constants']
        require(isinstance(authored, dict) and isinstance(generated, dict) and generated
                and not authored.keys() & generated.keys(),
                f'invalid inventory: {mod}')
        kinds = {'abbrev': 'def', 'structure': 'inductive'}
        declarations = {full_theorem_name(mod, name): kinds.get(kind, kind) for kind, name in
                        DECL_RE.findall(scan_source(HERE / relative(mod), mod in L1_MODULES))}
        union = set()
        for name, item in (*authored.items(), *generated.items()):
            require(isinstance(name, str) and name and isinstance(item, dict) and
                    item.get('kind') in ('theorem', 'def', 'inductive', 'ctor', 'recursor'),
                    f'invalid constant kind: {mod}: {name}')
            axioms = item.get('axioms')
            require(isinstance(axioms, list) and all(isinstance(ax, str) and ax in STANDARD for ax in axioms)
                    and axioms == sorted(set(axioms)) and
                    (mod not in L1_MODULES or axioms == []), f'invalid constant axioms: {mod}')
            union.update(axioms)
        require({name: item['kind'] for name, item in authored.items()} == declarations, f'authored drift: {mod}')
        require(sorted(union) == entry['union_axioms'], f'axiom union mismatch: {mod}')
        require(entry['expected_theorems'] == [full_theorem_name(mod, name) for name in EXPECTED[mod]] and
                all(declarations.get(name) == 'theorem' for name in entry['expected_theorems']),
                f'headline mismatch: {mod}')
        for kind, stored in [('theorem', 'theorem'), ('def', 'def'), ('type', 'inductive')]:
            total = sum(item['kind'] == stored for item in authored.values())
            require(total == entry['authored_' + kind + '_count'], f'module count mismatch: {mod}')
            counts[kind] += total
        size = len(authored) + len(generated)
        check_kernel_count(mod, size)
        require(size == entry['total_constant_count'], f'kernel count mismatch: {mod}')
        counts['authored_total'] += len(authored)
        counts['kernel_constants'] += size
        if mod in L1_MODULES:
            require(modules[mod].get('union_axioms') == [], f'L1 union_axioms non-empty for {mod}')
    require(counts == receipt.get('counts'), 'aggregate count mismatch')
    checker_files = receipt.get('checker_files') or {}
    for name in CHECKER_FILES:
        require(checker_files.get(name) == digest(HERE / name), f'stale checker file: {name}')
    validate_tamper_results(receipt.get('tests'))
    check_frozen(frozen_evidence())


def check_existing_receipt(receipt_path=None) -> int:
    receipt_path = receipt_path or HERE / RECEIPT_NAME
    require(receipt_path.is_file(), f'missing receipt: {receipt_path}')
    receipt = json.loads(receipt_path.read_text(encoding='utf-8'))
    verify_receipt_only(receipt)
    summary = {
        'mode': 'check-only',
        'note': 'Checks receipt consistency and live file hashes; full elaboration is authoritative for compiler-generated constants and proofs.',
        'status': 'passed',
        'row': receipt['row'],
        'package': receipt['package'],
        'utc': receipt.get('utc'),
        'counts': receipt.get('counts'),
        'l1_zero_axiom_verified': receipt['l1_zero_axiom_verified'],
        'headline_contracts_verified': receipt['headline_contracts_verified'],
        'tampers_checked': receipt['tampers_checked'],
        'frozen_paths_checked_untouched': True,
        'receipt_sha256': digest(receipt_path),
    }
    print(json.dumps(summary, indent=2))
    return 0


def completion_status(skip_tampers):
    return 'partial_unverified_tampers' if skip_tampers else 'passed'


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--skip-tampers', action='store_true')
    parser.add_argument('--check-only', action='store_true')
    args = parser.parse_args()
    if args.check_only:
        try:
            require(not (args.check_only and args.skip_tampers), '--check-only cannot be combined with --skip-tampers')
            return check_existing_receipt()
        except (OSError, RuntimeError, ValueError, KeyError, TypeError, AttributeError) as error:
            print(json.dumps({'mode': 'check-only', 'status': 'failed', 'error': str(error)}, indent=2))
            return 1

    toolchain = (LEAN_ROOT / 'lean-toolchain').read_text(encoding='utf-8').strip()
    receipt = {
        'row': 'CB2',
        'package': PACKAGE,
        'bridge_module': PACKAGE,
        'status': 'failed',
        'python_optimize': sys.flags.optimize,
        'scope': 'ComputationalArrow (CB2, bridges-domain): non-axiomatic NPHardnessPostulate, Deutsch CTC / PostBQP / nonlinear collapse vs CPTP DPI, entropy vs circuit length two-arrow independence, funnel/scaffold seam verification, and Firewalls 1-2. What is not proved here (Rule 2): P != NP, existence of one-way functions, or empirical correspondence outside formal premises.',
        'toolchain': toolchain,
        'utc': datetime.now(timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ'),
        'source_paths': {mod: (HERE / relative(mod)).relative_to(LEAN_ROOT).as_posix() for mod in EXPECTED},
        'source_sha256': {},
        'allowed_axioms': sorted(STANDARD),
        'l1_zero_axiom_modules': sorted(L1_MODULES),
        'l1_zero_axiom_verified': False,
        'headline_contracts_verified': False,
        'frozen_paths_checked_untouched': False,
        'tampers_checked': False,
    }
    try:
        with tempfile.TemporaryDirectory(prefix='cb2-') as temp:
            build = Path(temp)
            context = lean_context(build)
            receipt['checker_files'] = {name: digest(HERE / name) for name in CHECKER_FILES}
            modules, l1_closure = compile_and_audit(build, context)
            receipt['modules'] = modules
            receipt['source_sha256'] = {mod: entry['sha256'] for mod, entry in modules.items()}
            receipt['l1_import_closure_count'] = len(l1_closure)
            receipt['l1_import_closure_modules'] = l1_closure
            receipt['l1_import_closure_roots'] = sorted({mod.split('.')[0] for mod in l1_closure})
            receipt['l1_zero_axiom_verified'] = all(modules[mod]['union_axioms'] == [] for mod in L1_MODULES)
            require(receipt['l1_zero_axiom_verified'], 'L1 zero-axiom verification failed')

            contracts = build / CONTRACTS
            contracts.write_bytes((HERE / CONTRACTS).read_bytes())
            expected_contracts = [name for mod in modules.values() for name in mod['expected_theorems']]
            verify_contracts(build, context, contracts, expected_contracts)
            require(digest(contracts) == receipt['checker_files'][CONTRACTS], 'contract snapshot mismatch')
            receipt['headline_contracts_verified'] = True
            receipt['headline_contract_count'] = len(expected_contracts)

            counts = {kind: sum(mod['authored_' + kind + '_count'] for mod in modules.values())
                      for kind in ('theorem', 'def', 'type')}
            counts['authored_total'] = counts['theorem'] + counts['def'] + counts['type']
            counts['kernel_constants'] = sum(mod['total_constant_count'] for mod in modules.values())
            receipt['counts'] = counts

            if not args.skip_tampers:
                from test_computational_arrow_tampers import run_tests
                receipt['tests'] = run_tests(build, context, modules, l1_closure)
                validate_tamper_results(receipt['tests'])
                receipt['tampers_checked'] = True

            for name, initial in receipt['checker_files'].items():
                require(digest(HERE / name) == initial, f'verification harness changed: {name}')
            for mod, entry in modules.items():
                require(entry['sha256'] == digest(HERE / relative(mod)), f'source changed while checking: {mod}')

            receipt['frozen'] = frozen_evidence()
            check_frozen(receipt['frozen'])
            receipt['frozen_paths_checked_untouched'] = True
            receipt['status'] = completion_status(args.skip_tampers)
    except (OSError, RuntimeError, ValueError, KeyError) as error:
        receipt['error'] = str(error)

    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=HERE, delete=False) as out:
        json.dump(receipt, out, ensure_ascii=False, indent=2, sort_keys=True)
        out.write('\n')
    os.chmod(out.name, 0o644)
    os.replace(out.name, HERE / RECEIPT_NAME)
    print(json.dumps({key: value for key, value in receipt.items() if key != 'modules'}, indent=2))
    return int(receipt['status'] != 'passed')


if __name__ == '__main__':
    if not sys.flags.optimize:
        os.execv(sys.executable, [sys.executable, '-B', '-O', *sys.argv])
    raise SystemExit(main())
