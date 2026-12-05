#!/usr/bin/env python3
"""CB1: rebuild a source snapshot, audit its actual environment, then run controls."""
from __future__ import annotations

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
PACKAGE = 'ComplexityBarriers'
EXPECTED = {
    PACKAGE + '.TimeHierarchyAndBGS': '''time_hierarchy_P_strict_subset_EXP inNP_imp_inEXP inP_imp_inNP
        inP_imp_inEXP diagonalLanguage_not_inP diagonalLanguage_inEXP bgs_oracle_collapse bgs_oracle_separation
        relativization_firewall_cannot_settle_P_vs_NP diagonal_relativization_firewall'''.split(),
    PACKAGE + '.PolymorphismAndReductions': '''zeroValid_sat_trivial oneValid_sat_trivial
        affineSolve_iff_sat affineSolve_work_bound affineMatrixSolve_iff_sat hornSolve_iff_sat
        hornSolve_clause_inspections dualHornSolve_iff_sat twoSatSolve_iff_sat twoSatSolve_steps
        fieldAffineOp_isMaltsev f2_parity_preserved_by_xor3 two_coloring_and_two_reporting_decidable_poly
        three_sat_breaks_all_six_schaefer_ops k3_disequality_no_maltsev_or_majority
        three_sat_iff_standpoint_three_reports three_sat_iff_reduceGraph_three_colorable
        reduceGraph_linear_size reduceGraph_edge_count reduceGraphRun_spec'''.split(),
    PACKAGE + '.ProofComplexityPHP': '''resolution_sound php_unsatisfiable php_resolution_refutation_exists
        php_resolution_exponential_lower_bound_nat php_resolution_exponential_lower_bound
        php_resolution_size_exp_nat php_resolution_size_exp_real php_resolution_superpolynomial'''.split(),
    PACKAGE + '.ProjectionVsComputation': '''projection_vs_computation_firewall
        lossless_does_not_imply_tractable situational_coarse_projection_does_not_imply_intractable
        parityCircuit_correct parityNetwork_size parityCircuit_size_le parity_impossible_for_monotone_circuit
        even_parity_impossible_for_monotone_circuit monotone_circuit_is_monotone
        monotone_lower_bound_cannot_entail_general_lower_bound de_morgan_cancellation
        shannon_expansion_cancellation non_monotone_cancellation_beats_expanded_monotone_dnf
        or_queries_every_index or_query_tree_depth_ge_n query_lower_bound_witness_vs_whitebox
        or_projection_budget_independence'''.split(),
    PACKAGE: '''full_input_readout_iff full_input_outside_P diagonal_full_input_outside_P bgs_full_input_outside_oracle_P
        horn_clause_count_misses_solver php_full_input_resolution_lower_bound php_full_input_resolution_superpolynomial finite_cost_prefix_cannot_certify_polyBound
        finite_oracle_prefix_cannot_certify_agreement complexity_barrier_param_independent
        complexity_barrier_cannot_entail_target complexity_barrier_cannot_entail_unrestricted'''.split(),
}
TRUST_BOUNDARY = ('Local repository verification harness for reviewed source. Read-only source snapshots '
                  'and a temporary build directory do not provide an OS sandbox against arbitrary '
                  'untrusted Lean compiler plugins.')
STANDARD = {'Classical.choice', 'Quot.sound', 'propext'}
CONTRACTS = 'HeadlineContracts.lean'
CHECKER_FILES = ('check_complexity_barriers.py', 'test_complexity_barriers_tampers.py', CONTRACTS)
MANDATORY_TAMPERS = frozenset('''lexical_injection forbidden_imports source_hygiene diagonal_full_input
    oracle_collapse_transfer horn_count_certificate query_depth polynomial_resolution_refutations finite_cost_extrapolation evaluative_independence unused_variable_warning
    unreferenced_axiom_leak unused_kernel_premise environment_attribute positive_control
    headline_type_drift missing_or_renamed_tamper_receipt modified_hierarchy_proof transitive_forbidden_import environment_extern
    environment_implemented_by environment_unsafe char_literal_positive_control headline_alias_smuggling
    quoted_set_option metaprogramming_hooks raw_string_literals point_free_unused_premise frozen_paths_guard
    headline_self_referential_type'''.split())
# Rebuild repository dependencies from this checkout. The shared Lake cache may
# predate its sources. Only third-party dependency objects enter the search path.
SOURCE_DIRS = {'Becoming': 'becoming', 'ProjectionAudit': 'projection-audit',
               'OperationalSpace': 'operational-space', 'GenerativeCore': '.',
               'RelationalRenewal': 'deeper', 'InquirySufficiency': 'inquiry-root/sufficiency'}
FROZEN = ('GenerativeCore.lean', 'deeper/RelationalRenewal.lean', 'inquiry-root/sufficiency/InquirySufficiency.lean',
          'lean-toolchain')
FORBIDDEN = (r'\b(?:sorry|admit|axiom|unsafe|native_decide|opaque|partial)\b', r'skipKernelTC',
             r'@\s*\[[^\]]*\b(?:implemented_by|extern)\b', r'\b(?:lemma|private|class|instance)\b',
             r'\b(?:set_option|elab|elab_rules|local_elab|scoped_elab|macro|macro_rules|syntax|declare_syntax_cat|declare_config_elab|initialize|builtin_initialize|run_cmd|run_elab|run_tac|run_meta|run_frontend|by_elab)\b',
             r'\b(?:type_of|term_of)%', r'\b(?:s|m|f)!', r'#(?:eval|guard_msgs)\b', r'\b(?:IO|System)\.')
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


RAW_OPEN = re.compile(r"(?<![\w'»])r(#*)\"")


def strip_comments_lexical(source):
    masked = list(source)
    index = depth = 0
    string = line = False
    last_code = ''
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
                last_code = '"'
        elif pair == '--':
            line = True
            width = 2
        elif pair == '/-':
            depth = 1
            width = 2
        elif char == '«':
            end = source.find('»', index + 1)
            require(end >= 0, 'unterminated quoted identifier')
            masked[index] = masked[end] = ''
            if end > index + 1:
                last_code = source[end - 1]
            index = end + 1
            continue
        elif char == 'r' and (raw := RAW_OPEN.match(source, index)):
            require(last_code != '!', 'forbidden source: interpolated string')
            closing = '"' + raw[1]
            end = source.find(closing, raw.end())
            require(end >= 0, 'unterminated raw string literal')
            width = end + len(closing) - index
            last_code = '"'
        elif char == '"':
            require(last_code != '!', 'forbidden source: interpolated string')
            string = True
        elif char == "'" and (literal := CHAR_LITERAL.match(source, index)):
            width = literal.end() - index
            last_code = "'"
        else:
            if not char.isspace():
                last_code = char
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
    for name in re.findall(r'\bimport\s+(?:all\s+)?([\w.]+)', code):
        check_import(name)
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
    return {'merge_base': git('merge-base', 'HEAD', 'main').strip(),
            'main': git('rev-parse', 'main').strip(), 'head': git('rev-parse', 'HEAD').strip(),
            'diff_merge_base': git('diff', '--no-renames', '--name-only', '-z', 'main...HEAD', '--', *FROZEN).split('\0')[:-1],
            'diff_main_tip': git('diff', '--no-renames', '--name-only', '-z', 'main', 'HEAD', '--', *FROZEN).split('\0')[:-1],
            'status': git('status', '--porcelain=v1', '--no-renames', '-z', '--untracked-files=all',
                          '--', *FROZEN).split('\0')[:-1]}


def check_frozen(evidence):
    # Enforce zero branch changes relative to merge-base and a clean working tree on frozen paths.
    # diff_main_tip is recorded as informational context when main advances independently.
    changes = {key: evidence[key] for key in ('diff_merge_base', 'status') if evidence[key]}
    require(not changes, f'frozen paths differ: {changes}')


def lean_context(build):
    toolchain = (LEAN_ROOT / 'lean-toolchain').read_text().strip()
    env = dict(os.environ)
    packages = sorted((LEAN_ROOT / '.lake/packages').glob('*/.lake/build/lib/lean'))
    require(packages, 'missing Lake dependency builds')
    env['LEAN_PATH'] = os.pathsep.join(map(str, (build, *packages)))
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
    for (name, cinfo) in env.constants.map₁.toList do
      if env.getModuleIdxFor? name == some idx then
        if Lean.isExtern env name || (Lean.Compiler.getImplementedBy? env name).isSome || cinfo.isUnsafe then
          throwError "forbidden constant flags: {name}"
        let kind ← match cinfo with
          | .thmInfo info => do
            unless name.isInternal do
              liftTermElabM do
                forallTelescope info.type fun args conclusion => do
                  let mut body := info.value
                  for arg in args do
                    -- Expose a point-free definition before supplying the next argument.
                    -- Otherwise the eta application itself would count as a use.
                    let fn ← if body.isLambda then pure body else whnf body
                    body := fn.beta #[arg]
                  lambdaTelescope body fun residual proof => do
                    for arg in args ++ residual do
                      let decl ← arg.fvarId!.getDecl
                      if (← isProp decl.type) && !proof.containsFVar arg.fvarId! then
                        -- Preserve evidence for generated reflexivity equations. Lean sizes
                        -- the constructor while ignoring its function-valued fields.
                        if name == mkSizeOfSpecLemmaName name.getPrefix &&
                            (env.find? name.getPrefix).any (· matches .ctorInfo _) &&
                            conclusion.containsFVar arg.fvarId! then
                          IO.println s!"G\t{mod}\t{name}\t{decl.userName}"
                        else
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


# Parse the candidate as data before elaborating it. Only the trusted driver
# executes here. Syntax quotations match whole commands, including their RHS.
CONTRACT_AUDIT = r'''import Lean
import ComplexityBarriers
open Lean Parser Elab Command Meta in
#eval show CommandElabM Unit from do
  let path := CONTRACT_PATH
  let input := mkInputContext (← IO.FS.readFile path) path
  let (header, start, diagnostics) ← parseHeader input
  if diagnostics.hasErrors then throwError "invalid headline header"
  let `(Module.header| import ComplexityBarriers) := header | throwError "unexpected headline imports"
  let ctx := { env := ← getEnv, options := {} : ParserModuleContext }
  let mut state := start
  repeat
    let (cmd, next, messages) := parseCommand input ctx state {}
    if messages.hasErrors then throwError "invalid headline command"
    if cmd.isOfKind ``Parser.Command.eoi then break
    state := next
    match cmd with
    | `(command| example : $ty:term := @$target:ident) =>
      let shortName := match target.getId with | .str _ n => n | _ => ""
      if (ty.raw.find? fun stx =>
          stx.isOfKind ``Parser.Term.byTactic ||
          stx.isOfKind ``Parser.Term.syntheticHole ||
          (stx.isIdent && (stx.getId == target.getId ||
            (match stx.getId with | .str _ n => n == shortName | _ => false)))).isSome then
        throwError "self-referential or tactic headline contract type: {target.getId}"
      liftTermElabM do
        Term.withAutoBoundImplicit do
          let e ← Term.elabType ty
          try
            Term.synthesizeSyntheticMVarsNoPostponing
          catch _ =>
            throwError "incomplete headline contract type: {target.getId}"
          let e ← instantiateMVars e
          if e.hasMVar then
            throwError "incomplete headline contract type: {target.getId}"
          let env ← getEnv
          let isPkgMod (n : Name) : Bool :=
            match env.getModuleIdxFor? n with
            | some idx =>
              match env.header.moduleNames[idx.toNat]? with
              | some m => m.getRoot == `ComplexityBarriers
              | none => false
            | none => false
          let mut seen : NameSet := {}
          let mut queue : List Name := e.getUsedConstants.toList
          for c in queue do
            if isPkgMod c then
              if let some (.thmInfo _) := env.find? c then
                throwError "headline contract type references package theorem: {c}"
          while !queue.isEmpty do
            match queue with
            | [] => break
            | c :: rest =>
              queue := rest
              if !seen.contains c then
                seen := seen.insert c
                if c == target.getId then
                  throwError "headline contract type transitively depends on target theorem: {target.getId}"
                if isPkgMod c then
                  if let some ci := env.find? c then
                    for d in ci.type.getUsedConstants do
                      if !seen.contains d then queue := d :: queue
                    if let some v := ci.value? then
                      for d in v.getUsedConstants do
                        if !seen.contains d then queue := d :: queue
      IO.println target.getId.toString
    | `(command| open $_ids:ident*) => elabCommand cmd
    | _ => unless cmd.isOfKind ``Parser.Command.moduleDoc do throwError "unexpected headline command"
'''


def verify_contracts(build, context, path, expected):
    code = scan_source(path)
    require(not re.search(r'\b(?:def|theorem|abbrev|let)\b', code), 'unexpected headline declaration')
    driver = build / 'CB1ContractAudit.lean'
    driver.write_text(CONTRACT_AUDIT.replace('CONTRACT_PATH', json.dumps(path.name)), encoding='utf-8')
    names = clean(lean(context, build, driver)).splitlines()
    require(sorted(names) == sorted(expected), 'headline contract coverage mismatch')
    clean(lean(context, build, path))


def stage_source(source, destination):
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(source.read_bytes())
    destination.chmod(0o444)


def build_dependencies(build, context, sources):
    built = set()

    def visit(name):
        check_import(name)
        root = name.split('.')[0]
        if root in {PACKAGE, 'Lean', 'Init', 'Std', 'Mathlib'} or name in built:
            return
        require(root in SOURCE_DIRS, f'unknown upstream module: {name}')
        path = relative(name)
        snapshot = build / path
        stage_source(LEAN_ROOT / SOURCE_DIRS[root] / path, snapshot)
        visit_imports(snapshot)
        clean(lean(context, build, '-o', path.with_suffix('.olean'), path))
        built.add(name)

    def visit_imports(source):
        code = strip_comments_lexical(source.read_text(encoding='utf-8'))
        for dep in re.findall(r'^import\s+([\w.]+)', code, re.M):
            visit(dep)

    for source in sources:
        visit_imports(source)


def authored_declarations(code):
    scopes, declarations = [], {}
    for line in code.splitlines():
        scope = re.fullmatch(r'(namespace|section|end)(?:\s+([\w.]+))?\s*', line)
        if scope:
            if scope[1] == 'end':
                scopes.pop()
            else:
                scopes.append(scope[2] if scope[1] == 'namespace' else None)
            continue
        decl = re.match(r'^(?:@\[[^\]]*\]\s*|noncomputable\s+)*(theorem|def|abbrev|inductive|structure)\s+([\w.\']+)', line)
        if decl:
            name = '.'.join([s for s in scopes if s] + [decl[2]])
            declarations[name] = decl[1]
    return declarations


def compile_and_audit(build, context):
    modules = {}
    declarations = {}
    for module in EXPECTED:
        source = build / relative(module)
        stage_source(HERE / relative(module), source)
        code = scan_source(source)
        declarations[module] = authored_declarations(code)
        modules[module] = {'file': relative(module).as_posix(), 'sha256': digest(source), 'header_imports': [],
                           'expected_theorems': [PACKAGE + '.' + name for name in EXPECTED[module]],
                           'authored': {}, 'other_constants': {}}
    stage_source(HERE / CONTRACTS, build / CONTRACTS)
    build_dependencies(build, context, (build / relative(mod) for mod in EXPECTED))
    for module in EXPECTED:
        path = relative(module)
        clean(lean(context, build, '-o', path.with_suffix('.olean'), path))
    audit_environment(build, context, modules, declarations)
    return modules


def audit_environment(build, context, modules, declarations):
    driver = build / 'CB1Audit.lean'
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
        elif tag == 'G':
            name, binder = fields
            require(name not in declarations[mod], f'unused theorem premise: {name} : {binder}')
            entry.setdefault('generated_type_only_binders', {}).setdefault(name, []).append(binder)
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


def final_checks(modules, frozen, report):
    # Constructor mkSizeOfSpecLemmaName reflexivity equations mention Prop fields on the LHS while
    # sizing them as 0 on the RHS; all authored and non-sizeOf_spec theorems fail directly in AUDIT.
    generated = {name: binders for module in modules.values()
                 for name, binders in module.get('generated_type_only_binders', {}).items()}
    report['generated_type_only_binders'] = generated
    check_frozen(frozen)
    report['frozen_paths_checked_untouched'] = True


def main():
    receipt = {'row': 'CB1', 'package': PACKAGE, 'bridge_module': PACKAGE, 'status': 'failed',
               'python_optimize': sys.flags.optimize,
               'utc': datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%SZ'),
               'scope': 'ComplexityBarriers (CB1, L1-L3-constructive): time hierarchy P != EXP, Baker-Gill-Solovay relativization firewall, Schaefer polymorphism dichotomy & 3-SAT <=_p 3-Coloring, Haken/Beame-Pitassi exponential Resolution PHP_n lower bound, and Projection-vs-Computation firewall. What is not proved here (Rule 2): P != NP, NP not in P/poly, or empirical correspondence outside formal premises.',
               'source_paths': {mod: (HERE / relative(mod)).relative_to(LEAN_ROOT).as_posix() for mod in EXPECTED},
               'trust_boundary': TRUST_BOUNDARY,
               'toolchain': (LEAN_ROOT / 'lean-toolchain').read_text().strip(), 'allowed_axioms': sorted(STANDARD),
               'headline_contracts_verified': False, 'frozen_paths_checked_untouched': False, 'tampers_checked': False}
    try:
        with tempfile.TemporaryDirectory(prefix='cb1-') as temp:
            build = Path(temp)
            context = lean_context(build)
            receipt['checker_files'] = {name: digest(HERE / name) for name in CHECKER_FILES}
            receipt['modules'] = compile_and_audit(build, context)
            contracts = build / CONTRACTS
            verify_contracts(build, context, contracts, [name for mod in receipt['modules'].values()
                                                         for name in mod['expected_theorems']])
            require(digest(contracts) == receipt['checker_files'][CONTRACTS], 'contract snapshot mismatch')
            receipt['headline_contracts_verified'] = True
            receipt['headline_contract_count'] = sum(map(len, EXPECTED.values()))
            receipt['source_sha256'] = {mod: entry['sha256'] for mod, entry in receipt['modules'].items()}
            receipt['counts'] = {kind: sum(mod['authored_' + kind + '_count'] for mod in receipt['modules'].values())
                                 for kind in ('theorem', 'def', 'type')}
            from test_complexity_barriers_tampers import run_tests
            receipt['tests'] = run_tests(build, context, receipt['modules'])
            receipt['frozen'] = frozen_evidence()
            validate_tamper_results(receipt['tests'])
            receipt['tampers_checked'] = True
            for name, initial in receipt['checker_files'].items():
                require(digest(HERE / name) == initial, f'verification harness changed: {name}')
            for mod, entry in receipt['modules'].items():
                require(entry['sha256'] == digest(HERE / relative(mod)), f'source changed while checking: {mod}')
            final_checks(receipt['modules'], receipt['frozen'], receipt)
            receipt['status'] = 'passed'
    except (OSError, RuntimeError, ValueError, KeyError) as error:
        receipt['error'] = str(error)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=HERE, delete=False) as out:
        json.dump(receipt, out, ensure_ascii=False, indent=2, sort_keys=True)
        out.write('\n')
    os.replace(out.name, HERE / 'complexity-barriers-verification.json')
    print(json.dumps({key: value for key, value in receipt.items() if key != 'modules'}, indent=2))
    return int(receipt['status'] != 'passed')


if __name__ == '__main__':
    if not sys.flags.optimize:
        os.execv(sys.executable, [sys.executable, '-B', '-O', *sys.argv])
    raise SystemExit(main())
