#!/usr/bin/env python3
"""CFP2: rebuild a source snapshot, audit its actual environment, then run controls."""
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
PACKAGE = 'CausalSpaceProjection'
EXPECTED = {
    PACKAGE + '.ComplexNecessity': '''realRotGen_no_real_eigenvalue complex_generator_observable_bijection
        single_system_real_reproduces_complex single_system_real_probability_bounds finrank_realSymMat
        finrank_complexHermMat complex_unique_local_tomography_dim complex_local_tomography_holds
        complex_local_tomography_holds_effects real_local_tomography_fails_sigmaY_witness
        realBlindStates_povm_and_baseDist_one single_source_chsh_real_attains_tsirelson'''.split(),
    PACKAGE + '.RenouNetwork': '''postBobState_sum postBobState_posSemidef renou_network_le_six_sqrt_two
        renou_real_network_lt_six_sqrt_two renou_real_network_strictly_below_six_sqrt_two
        renou_complex_network_attains_six_sqrt_two renou_complex_strictly_beats_every_real_network'''.split(),
    PACKAGE + '.SpaceHierarchy': '''causality_implies_no_signaling_effects classical_local_channel_no_signaling
        quantum_marginal_compatible_left quantum_local_channel_no_signaling quantum_purification_exists
        quantum_purification_unique_unitary classical_extreme_iff_dirac classical_mixed_no_purification
        purification_dichotomy_fair_coin wavefunction_basis_preserves_inner
        wavefunction_basis_lossless_traceDist hadamard_position_momentum_equiv isolated_no_privileged_basis
        coupling_breaks_basis_symmetry'''.split(),
    PACKAGE + '.ProjectionTaxonomy': '''stage1_unitary_projection_zero_loss stage2_partial_trace_collapses_distinguishability
        stage2_partial_trace_lossy_and_entropy_accounting stage3_pinching_idempotent_and_classical
        stage3_orthogonal_phase_collision stage3_biased_records_not_idempotent
        stage3_orthogonal_records_classical_interface stage4_strictly_separated_from_stage3_decoherence
        stage4_measurement_interpretation_firewall stage5_macro_mean_projection_hides_bimodal_peaks
        stage5_unified_two_projection_bridge stage5_bell_release_verbal_ceiling'''.split(),
    PACKAGE + '.SituationalDiscrimination': '''operationalSplit_refutes_coarse_and_widening_separates rung1_passive_prefix_vs_causal_intervention
        rung2_classical_vs_quantum_four_criteria rung3_real_vs_complex_quantum
        rung4_quantum_vs_postquantum_gpt rung5_pure_wavefunction_vs_open_mixed
        rung6_isolated_basis_symmetry_vs_einselection'''.split(),
    PACKAGE: '''causalSpaceProjectionLaw_inhabited causal_space_projection_firewall1_prefix_wall
        causal_space_projection_firewall2_not_entails causal_space_projection_cannot_entail_target'''.split(),
}
STANDARD = {'Classical.choice', 'Quot.sound', 'propext'}
CONTRACTS = 'HeadlineContracts.lean'
CHECKER_FILES = ('check_causal_space_projection.py', 'test_causal_space_projection_tampers.py', CONTRACTS)
MANDATORY_TAMPERS = frozenset('''lexical_injection forbidden_imports source_hygiene unused_variable_warning unreferenced_axiom_leak
    unused_kernel_premise environment_attribute environment_extern environment_implemented_by
    environment_unsafe char_literal_positive_control headline_type_drift
    missing_or_renamed_tamper_receipt check_only_receipt_mismatch positive_control
    real_local_tomography_wall renou_real_ceiling_wall classical_purification_wall
    partial_decoherence_idempotence_wall measurement_interpretation_firewall_wall
    evaluative_independence_wall'''.split())
FROZEN = ('becoming/Becoming.lean', 'becoming/Becoming/Kernel',
          'operational-space/OperationalSpace.lean', 'operational-space/OperationalSpace',
          'umegaki-dpi/UmegakiDPI.lean', 'umegaki-dpi/UmegakiDPI',
          'quantum-operator-layer/QuantumOperatorLayer.lean', 'quantum-operator-layer/QuantumOperatorLayer',
          'quantum-multi-body/QuantumMultiBody.lean', 'quantum-multi-body/QuantumMultiBody',
          'layer-joins/LayerJoins.lean', 'layer-joins/LayerJoins',
          'causal-flow-physics/CausalFlowPhysics.lean', 'causal-flow-physics/CausalFlowPhysics',
          'frontier-b/FrontierB.lean', 'frontier-b/FrontierB',
          'projection-audit/ProjectionAudit.lean', 'projection-audit/ProjectionAudit',
          'lakefile.toml', 'periphery-manifest.json')
FORBIDDEN = (r'\b(?:sorry|admit|axiom|unsafe|native_decide|opaque|partial)\b', r'skipKernelTC',
             r'@\s*\[[^\]]*\b(?:implemented_by|extern)\b', r'\b(?:lemma|private|class|instance)\b',
             r'\bset_option\s+(?:warningAsError|linter\.)')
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


def frozen_evidence():
    def git(*args):
        return checked(['git', *args], cwd=LEAN_ROOT)
    return {'main': git('rev-parse', 'main').strip(), 'head': git('rev-parse', 'HEAD').strip(),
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
    base = checked(['lake', '+' + toolchain, 'env', 'printenv', 'LEAN_PATH'], cwd=LEAN_ROOT, env=env).strip()
    env['LEAN_PATH'] = os.pathsep.join((str(build), base))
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
            DECLARATION_PATTERN, code)}
        modules[module] = {'file': relative(module).as_posix(), 'sha256': digest(source), 'header_imports': [],
                           'expected_theorems': [PACKAGE + '.' + name for name in EXPECTED[module]],
                           'authored': {}, 'other_constants': {}}
    for module in EXPECTED:
        path = relative(module)
        clean(lean(context, build, '-o', path.with_suffix('.olean'), path))
    audit_environment(build, context, modules, declarations)
    return modules


def audit_environment(build, context, modules, declarations):
    driver = build / 'CFP2Audit.lean'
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


def verify_existing_receipt(existing_path: Path, receipt: dict, skip_tampers: bool = False) -> None:
    require(existing_path.is_file(), f'missing receipt for --check-only: {existing_path}')
    existing = json.loads(existing_path.read_text(encoding='utf-8'))
    require(isinstance(existing, dict), f'malformed receipt JSON for --check-only: {existing_path}')
    require(existing.get('status') == 'passed',
            f"--check-only receipt status not passed: {existing.get('status')!r}")
    for key in ('row', 'package', 'bridge_module', 'toolchain', 'allowed_axioms',
                'headline_contracts_verified', 'frozen_paths_checked_untouched',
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
    args = parser.parse_args()
    receipt = {'row': 'CFP2', 'package': PACKAGE, 'bridge_module': PACKAGE,
               'utc': datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%SZ'),
               'status': 'failed', 'python_optimize': sys.flags.optimize,
               'toolchain': (LEAN_ROOT / 'lean-toolchain').read_text().strip(), 'allowed_axioms': sorted(STANDARD),
               'headline_contracts_verified': False, 'frozen_paths_checked_untouched': False, 'tampers_checked': False}
    try:
        with tempfile.TemporaryDirectory(prefix='cfp2-') as temp:
            build = Path(temp)
            context = lean_context(build)
            receipt['checker_files'] = {name: digest(HERE / name) for name in CHECKER_FILES}
            receipt['modules'] = compile_and_audit(build, context)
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
            receipt['counts'] = {kind: sum(mod['authored_' + kind + '_count'] for mod in receipt['modules'].values())
                                 for kind in ('theorem', 'def', 'type')}
            if not args.skip_tampers:
                from test_causal_space_projection_tampers import run_tests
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
                verify_existing_receipt(HERE / 'causal-space-projection-verification.json',
                                        receipt, args.skip_tampers)
            receipt['status'] = 'passed'
    except (OSError, RuntimeError, ValueError, KeyError) as error:
        receipt['status'] = 'failed'
        receipt['error'] = str(error)
    if receipt['status'] == 'passed' and not args.skip_tampers and not args.check_only:
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=HERE, delete=False) as out:
            json.dump(receipt, out, ensure_ascii=False, indent=2, sort_keys=True)
            out.write('\n')
        os.replace(out.name, HERE / 'causal-space-projection-verification.json')
    print(json.dumps({key: value for key, value in receipt.items() if key != 'modules'}, indent=2))
    return int(receipt['status'] != 'passed')


if __name__ == '__main__':
    if not sys.flags.optimize:
        os.execv(sys.executable, [sys.executable, '-B', '-O', *sys.argv])
    raise SystemExit(main())
