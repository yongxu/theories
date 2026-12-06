#!/usr/bin/env python3
"""Verify the BGK3 formalization (`FaultTolerantShallowQuantum`) end-to-end."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
REPO = next((p for p in (HERE, *HERE.parents) if (p / '.git').exists()), HERE)
TOOLCHAIN = (LEAN_ROOT / 'lean-toolchain').read_text(encoding='utf-8').strip()
RECEIPT = HERE / 'fault-tolerant-shallow-quantum-verification.json'
CONTRACTS = HERE / 'HeadlineContracts.lean'
SCOPE = (
    'Formal Lean 4 verification of full 3D Raussendorf-Harrington-Goyal (RHG) circuit-level '
    'fault-tolerant shallow quantum advantage (Row BGK3, Tier 1.1 / BGKT 2020) across one '
    'strictly Init-only zero-axiom L1 core (FaultTolerantShallowQuantum.RHGLatticeL1, with '
    'in-file genInjectivity=false and genSizeOfSpec=false) and three standard-Mathlib L2/root '
    'modules (SpacetimeSyndromeDistance, CircuitLevelThresholdSeparation, '
    'FaultTolerantShallowQuantum): 3D RHG cubic unit cell, pairwise disjoint cyclic 4-layer '
    'nearest-neighbor CZ schedule, exact mod-2 primal/dual 3-cell stabilizer cancellation, '
    'constant depth 6 and bounded causal light cone radius <= 4 <= 6 independent of d, '
    'exhaustive 64-case cyclic CZ hook-error reduction to single G_circ edges on geometric 3D '
    'plaquettes (plaq_hook_syndrome_and_cut_equiv), genuine primal (x-cut) and dual (y-cut) '
    '3D spacetime syndrome complexes with distance >= d and syndrome-only unique decoding below '
    't = (d - 1) / 2, exact 4-qubit Pauli-framed Born win probability = 1 across all 9 Mermin-Peres '
    'queries and all 16 bulk Pauli frames, conditional percolation tail bound '
    'P[decodeFails] <= 20 * d^2 * (12960 * p_circ)^(t + 1) (taking the 3D spanning-walk covering '
    'and multiplicity bounds as explicit hypotheses hcover/hmin/hcount) proving noisy 8-sector '
    'win probability >= 951/1000 > 8/9 at p_circ = 1/259200 and d = 7 with exponential suppression '
    'for all p_circ <= 1/25920, and strict separation on the exact Pauli-framed spatial relation '
    'against randomized NC^0 circuits of depth o(log L) via QuantumShallowAdvantage.ClassicalLightCone. '
    'Limitations and failure walls: finite-horizon hardware benchmarks never certify eternal '
    'sub-threshold operation (Firewall 1), descriptive fault-tolerant separation never entails '
    'normative orientation (Firewall 2), shallow separation does not entail P != BQP, independent '
    'local circuit noise does not entail resilience against non-Markovian long-range crosstalk, '
    'and the 3D Eulerian spanning-walk extraction lemma linking MWPM failure to percolation '
    'witnesses is kept as explicit hypotheses (hcover, hmin, hcount) rather than formalized '
    'as a graph-component algorithm.'
)

L1 = 'FaultTolerantShallowQuantum.RHGLatticeL1'
L1_MODULES = (
    'FaultTolerantShallowQuantum.RHGLatticeL1',
)
L1_FLAGS = ('-DgenInjectivity=false', '-DgenSizeOfSpec=false')
EXPECTED = (
    'FaultTolerantShallowQuantum.RHGLatticeL1',
    'FaultTolerantShallowQuantum.SpacetimeSyndromeDistance',
    'FaultTolerantShallowQuantum.CircuitLevelThresholdSeparation',
    'FaultTolerantShallowQuantum',
)
STANDARD_AXIOMS = frozenset({'Classical.choice', 'Quot.sound', 'propext'})
ALLOWED_KINDS = frozenset({'theorem', 'def', 'inductive', 'ctor', 'recursor'})
FORBIDDEN_IMPORTS = ('UniversalKernel',)
FROZEN = (
    'experiments/integrated-correction/general-framework/generative-basis/lean/becoming/GenerativeCore.lean',
    'experiments/integrated-correction/general-framework/generative-basis/lean/GenerativeCore.lean',
    'experiments/integrated-correction/general-framework/generative-basis/lean/lean-toolchain',
    'papers/CATALOG.json',
    'results/FOUNDATION-FREEZE-v1.json',
)
MARKET_WORDS_RE = re.compile(
    r'\b(?:cost|charge|budget|pay|price|spend|accounting|credit|fee|profit|fund)(?:s|ed|ing|er|ers)?\b',
    re.I,
)
FORBIDDEN_SOURCE_PATTERNS = (
    ('sorry', re.compile(r'\bsorry\b')),
    ('admit', re.compile(r'\badmit\b')),
    ('axiom', re.compile(r'\baxiom\b')),
    ('unsafe', re.compile(r'\bunsafe\b')),
    ('native_decide', re.compile(r'\bnative_decide\b')),
    ('opaque', re.compile(r'\bopaque\b')),
    ('partial', re.compile(r'\bpartial\b')),
    ('skipKernelTC', re.compile(r'\bskipKernelTC\b')),
    ('implemented_by', re.compile(r'@\s*\[[^\]]*\bimplemented_by\b')),
    ('extern', re.compile(r'@\s*\[[^\]]*\bextern\b')),
    ('lemma', re.compile(r'\blemma\b')),
    ('private', re.compile(r'\bprivate\b')),
    ('class', re.compile(r'\bclass\b')),
    ('instance', re.compile(r'\binstance\b')),
    ('#eval', re.compile(r'#eval\b')),
    ('#reduce', re.compile(r'#reduce\b')),
    ('#exit', re.compile(r'#exit\b')),
    ('set_option warningAsError', re.compile(r'\bset_option\s+warningAsError\b')),
    ('set_option linter', re.compile(r'\bset_option\s+linter\.')),
)
HEADLINE_THEOREMS = (
    'FaultTolerantShallowQuantum.rhgCZGate_bipartite_and_local',
    'FaultTolerantShallowQuantum.rhg_cz_layer_pairwise_disjoint',
    'FaultTolerantShallowQuantum.rhg_primal_cell_edge_incidence_two',
    'FaultTolerantShallowQuantum.rhg_dual_cell_face_incidence_two',
    'FaultTolerantShallowQuantum.rhg_prep_depth_eq_six',
    'FaultTolerantShallowQuantum.rhg_causal_lightcone_radius_le_six',
    'FaultTolerantShallowQuantum.rhg_mp_det_win_count_le_eight',
    'FaultTolerantShallowQuantum.rhg_mp_det_tight_eight',
    'FaultTolerantShallowQuantum.rhg_mp_pauli_framed_local_bound',
    'FaultTolerantShallowQuantum.rhg_cyclic_cz_all_paulis_single_gcirc_edge',
    'FaultTolerantShallowQuantum.wallSum_syndromeCount_mod_two',
    'FaultTolerantShallowQuantum.gcirc_homological_distance_ge_d',
    'FaultTolerantShallowQuantum.gcirc_homological_distance_tight',
    'FaultTolerantShallowQuantum.plaq_hook_syndrome_and_cut_equiv',
    'FaultTolerantShallowQuantum.rhg_circuit_level_distance_ge_d',
    'FaultTolerantShallowQuantum.rhg_unique_decoding_zero_logical_flip_le_t',
    'FaultTolerantShallowQuantum.rhg_dual_circuit_level_distance_ge_d',
    'FaultTolerantShallowQuantum.rhg_dual_unique_decoding_zero_logical_flip_le_t',
    'FaultTolerantShallowQuantum.sumCircuitBits_coversMask',
    'FaultTolerantShallowQuantum.rhg_3d_walk_witness_count_le',
    'FaultTolerantShallowQuantum.rhg_percolation_tail_bound',
    'FaultTolerantShallowQuantum.decodeFails_prob_le_rhgBlockFailBound',
    'FaultTolerantShallowQuantum.pauliFramed_mp3_born_win_prob_one',
    'FaultTolerantShallowQuantum.noisyRHGMPWinProb_ge',
    'FaultTolerantShallowQuantum.mp3_randomized_lhv_le_eight_ninths',
    'FaultTolerantShallowQuantum.rhg_explicit_threshold_beats_eight_ninths',
    'FaultTolerantShallowQuantum.rhg_asymptotic_threshold_suppression',
    'FaultTolerantShallowQuantum.mpPauli_isolated_triple_wins_at_most_eight',
    'FaultTolerantShallowQuantum.mpPauli_classical_nc0_win_count_le',
    'FaultTolerantShallowQuantum.mpPauli_randomized_nc0_upper_bound',
    'FaultTolerantShallowQuantum.rhg_beats_randomized_nc0_and_forces_log_depth',
    'FaultTolerantShallowQuantum.rhg_clears_bgk1_randomized_nc0_threshold',
    'FaultTolerantShallowQuantum.bgk3_headline_fault_tolerant_separation',
    'FaultTolerantShallowQuantum.bgk3_finite_noise_prefix_wall',
    'FaultTolerantShallowQuantum.bgk3_sound_monitor_passes_threshold_collapse',
    'FaultTolerantShallowQuantum.bgk3_evaluative_non_entails',
    'FaultTolerantShallowQuantum.bgk3_cannot_entail_target',
    'FaultTolerantShallowQuantum.bgk3_fault_tolerant_separation_not_entails_p_ne_bqp',
    'FaultTolerantShallowQuantum.bgk3_independent_local_noise_not_entails_nonmarkovian_crosstalk',
)
MANDATORY_TAMPERS = frozenset('''
    rhg_causal_lightcone_wall rhg_mp_local_8_of_9_wall rhg_distance_below_d_wall
    rhg_finite_noise_prefix_wall rhg_evaluative_independence rhg_not_entails_p_ne_bqp
    rhg_not_entails_nonmarkovian
    lexical_injection forbidden_imports source_hygiene unused_variable_warning
    unreferenced_axiom_leak l1_axiom_leak unused_kernel_premise
    environment_attribute environment_extern environment_implemented_by
    environment_unsafe char_literal_positive_control headline_type_drift
    missing_or_renamed_tamper_receipt check_only_receipt_mismatch positive_control
'''.split())


def require(cond, message):
    if not cond:
        raise RuntimeError(message)


def strip_lean_comments_and_literals(text):
    """Strip Lean line/nested comments, double-quoted strings, and char literals."""
    out = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ''
        if depth > 0:
            if ch == '/' and nxt == '-':
                depth += 1
                i += 2
            elif ch == '-' and nxt == '/':
                depth -= 1
                i += 2
            else:
                if ch == '\n':
                    out.append('\n')
                i += 1
            continue
        if ch == '/' and nxt == '-':
            depth = 1
            i += 2
            continue
        if ch == '-' and nxt == '-':
            while i < n and text[i] != '\n':
                i += 1
            continue
        if ch == '"':
            i += 1
            while i < n:
                c = text[i]
                if c == '\\' and i + 1 < n:
                    i += 2
                elif c == '"':
                    i += 1
                    break
                else:
                    if c == '\n':
                        out.append('\n')
                    i += 1
            out.append(' ')
            continue
        if ch == "'":
            if i + 2 < n and text[i + 1] == '\\' and text[i + 2] != '\n':
                j = i + 3
                while j < n and text[j] not in ("'", '\n') and j - i <= 8:
                    j += 1
                if j < n and text[j] == "'":
                    i = j + 1
                    out.append(' ')
                    continue
            elif i + 2 < n and text[i + 2] == "'" and text[i + 1] not in ('\n', '\\', "'"):
                i += 3
                out.append(' ')
                continue
        out.append(ch)
        i += 1
    require(depth == 0, 'unterminated block comment')
    return ''.join(out)


def scan_source(path, module_name=None):
    raw = Path(path).read_text(encoding='utf-8')
    market = MARKET_WORDS_RE.search(raw)
    require(market is None, f'forbidden market word in {path}: {market.group(0) if market else ""}')
    stripped = strip_lean_comments_and_literals(raw)
    for label, pat in FORBIDDEN_SOURCE_PATTERNS:
        m = pat.search(stripped)
        require(m is None, f'forbidden source: {label} ({path})')
    u_hyp = re.search(r'\(\s*_h[A-Za-z0-9_]*\b|\b_h[A-Za-z0-9_]*\s*:', stripped)
    require(u_hyp is None, f'underscore hypothesis in {path}: {u_hyp.group(0) if u_hyp else ""}')

    lines = []
    for line in stripped.splitlines():
        s = line.strip()
        if not s:
            continue
        lines.append(s)
    header = []
    for idx, s in enumerate(lines):
        if s == 'import' or s.startswith('import '):
            mod_tok = s[len('import'):].strip()
            if not mod_tok and idx + 1 < len(lines):
                mod_tok = lines[idx + 1].strip()
            if mod_tok == 'all' and idx + 1 < len(lines):
                mod_tok = lines[idx + 1].strip()
            mod_tok = re.sub(r'^[«»"\']+|[«»"\']+$', '', mod_tok.split()[0] if mod_tok else '')
            if mod_tok:
                header.append(mod_tok)
        else:
            for tok in re.findall(r'\bimport\b(?:\s+all)?\s+[«]?([A-Za-z0-9_.]+)[»]?', stripped):
                if tok not in header:
                    header.append(tok)
            break
    for tok in re.findall(r'\bimport\b(?:\s+all)?\s+[«]?([A-Za-z0-9_.]+)[»]?', stripped):
        if tok not in header:
            header.append(tok)

    for imp in header:
        root = imp.split('.')[0]
        require(root not in FORBIDDEN_IMPORTS, f'forbidden import: {root}')
        if module_name in L1_MODULES:
            require(root != 'Mathlib', f'forbidden L1 Mathlib import: {imp}')
            require(False, f'L1 strictly Init-only forbids external import: {imp}')
    return stripped


def lean_context(build):
    env = {**os.environ, 'LEAN_NUM_THREADS': '1', 'BECOMING_LEAN_SLOTS': '1'}
    lean_path = subprocess.check_output(
        ['lake', f'+{TOOLCHAIN}', '-d', str(LEAN_ROOT), 'env', 'printenv', 'LEAN_PATH'],
        cwd=LEAN_ROOT, env=env, text=True).strip()
    binary = subprocess.check_output(
        ['lake', f'+{TOOLCHAIN}', '-d', str(LEAN_ROOT), 'env', 'which', 'lean'],
        cwd=LEAN_ROOT, env=env, text=True).strip()
    env['LEAN_PATH'] = str(build) + os.pathsep + lean_path
    return binary, env


def lean(context, build, *args):
    binary, env = context
    return subprocess.run(
        [binary, '-j1', '-DwarningAsError=true', *args],
        cwd=build, env=env, capture_output=True, text=True,
    )


def clean(proc):
    output = proc.stdout + proc.stderr
    require(proc.returncode == 0 and not re.search(r'\b(?:warning|error):', output), output)
    return proc.stdout


def relative(module):
    return Path(*module.split('.')).with_suffix('.lean')


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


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
          let isSizeOfSpec := match name with | .str _ s => s == "sizeOf_spec" | _ => false
          unless name.isInternal || isSizeOfSpec do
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


def audit_environment(build, context, modules, _extra):
    mod_names = list(modules.keys())
    imports = '\n'.join(f'import {m}' for m in mod_names)
    mods_lit = ', '.join(f'`{m}' for m in mod_names)
    script = AUDIT.replace('IMPORTS', imports).replace('MODULES', mods_lit)
    probe = build / 'AuditRunner.lean'
    probe.write_text(script, encoding='utf-8')
    out = clean(lean(context, build, probe))

    audited = {
        m: {
            'sha256': modules[m].get('sha256', ''),
            'header_imports': [],
            'authored': {},
            'other_constants': {},
            'expected_theorems': [],
        }
        for m in mod_names
    }
    for line in out.splitlines():
        parts = line.split('\t')
        if parts[0] == 'I' and len(parts) == 3:
            _, mod, imp = parts
            require(imp.split('.')[0] not in FORBIDDEN_IMPORTS, f'forbidden import in {mod}: {imp}')
            if mod in L1_MODULES:
                require(imp.split('.')[0] != 'Mathlib', f'L1 forbids Mathlib import: {imp}')
                require(imp == 'Init', f'L1 requires Init-only import: {imp}')
            audited[mod]['header_imports'].append(imp)
        elif parts[0] == 'C' and len(parts) == 5:
            _, mod, cname, kind, ax_str = parts
            require(kind in ALLOWED_KINDS, f'forbidden constant kind: {cname} ({kind})')
            axs = [a for a in ax_str.split(',') if a]
            if mod in L1_MODULES:
                require(not axs, f'L1 requires zero axioms: {cname}: {axs}')
            else:
                bad = [a for a in axs if a not in STANDARD_AXIOMS]
                require(not bad, f'disallowed axioms: {cname}: {bad}')
            is_internal = ('._' in cname or cname.endswith('.proof_1') or '.match_' in cname or
                           '.proof_' in cname or cname.endswith('.sizeOf_spec'))
            entry = {'kind': kind, 'axioms': axs}
            if is_internal:
                audited[mod]['other_constants'][cname] = entry
            else:
                audited[mod]['authored'][cname] = entry
                if kind == 'theorem':
                    audited[mod]['expected_theorems'].append(cname)
    return audited


def parse_contracts_static(path, expected):
    code = scan_source(path)
    examples = re.split(r'^example\s*:\s*', code, flags=re.M)
    require(
        all(
            not line.strip() or line.startswith(('import ', 'open '))
            for line in examples[0].splitlines()
        ),
        'unexpected contract preamble',
    )
    names = []
    for ex in examples[1:]:
        match = re.search(r':=\s*@([\w.]+)\s*\Z', ex)
        require(match is not None, 'expected a direct theorem reference in contract')
        names.append(match[1])
    require(sorted(names) == sorted(expected), f'headline contract coverage mismatch: {sorted(names)} vs {sorted(expected)}')
    return names


def verify_contracts(build, context, path, expected):
    names = parse_contracts_static(path, expected)
    clean(lean(context, build, path))
    return names


def git(*args):
    return subprocess.check_output(['git', *args], cwd=REPO, text=True)


def frozen_evidence():
    return {
        'paths': list(FROZEN),
        'main': git('rev-parse', 'main').strip(),
        'head': git('rev-parse', 'HEAD').strip(),
        'diff_merge_base': [
            p for p in git('diff', '--no-renames', '--name-only', '-z', 'main...HEAD', '--', *FROZEN).split('\0') if p
        ],
        'diff_main_tip': [
            p for p in git('diff', '--no-renames', '--name-only', '-z', 'main', 'HEAD', '--', *FROZEN).split('\0') if p
        ],
        'status': [
            line for line in git('status', '--porcelain', '--', *FROZEN).splitlines() if line
        ],
    }


def check_frozen(frozen):
    require(list(frozen['paths']) == list(FROZEN), 'frozen path list mismatch')
    require(not frozen['diff_merge_base'], f'frozen files modified since main...HEAD: {frozen["diff_merge_base"]}')
    require(not frozen['status'], f'frozen files dirty in status: {frozen["status"]}')


def compile_and_audit(build, context):
    meta = {}
    for module in EXPECTED:
        src_orig = HERE / relative(module)
        scan_source(src_orig, module_name=module)
        dst = build / relative(module)
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(src_orig.read_bytes())
        olean = dst.with_suffix('.olean')
        flags = L1_FLAGS if module in L1_MODULES else ()
        clean(lean(context, build, *flags, '-o', olean, dst))
        meta[module] = {'sha256': digest(src_orig)}
    return audit_environment(build, context, meta, {})


def validate_tamper_results(results):
    missing = MANDATORY_TAMPERS - set(results.keys())
    unknown = set(results.keys()) - MANDATORY_TAMPERS
    require(not missing and not unknown, f'tamper name mismatch: missing={sorted(missing)}, unknown={sorted(unknown)}')
    bad = {k: v for k, v in results.items() if v != 'passed'}
    require(not bad, f'failed tamper controls: {bad}')


def expected_source_paths():
    return {mod: (HERE / relative(mod)).relative_to(LEAN_ROOT).as_posix() for mod in EXPECTED}


def build_receipt(audited, frozen, contracts, tampers_checked=False, tamper_results=None):
    thm_count = sum(len(v['expected_theorems']) for v in audited.values())
    def_count = sum(1 for v in audited.values() for d in v['authored'].values() if d['kind'] == 'def')
    l1_ax = sorted({ax for m in L1_MODULES for d in audited[m]['authored'].values() for ax in d['axioms']}
                   | {ax for m in L1_MODULES for d in audited[m]['other_constants'].values() for ax in d['axioms']})
    receipt = {
        'schema_version': 3,
        'package': 'FaultTolerantShallowQuantum',
        'bridge_module': 'FaultTolerantShallowQuantum',
        'status': 'passed',
        'python_optimize': bool(sys.flags.optimize),
        'toolchain': TOOLCHAIN,
        'utc': time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()),
        'frozen_paths_checked_untouched': True,
        'tampers_checked': bool(tampers_checked),
        'scope': SCOPE,
        'source_paths': expected_source_paths(),
        'source_sha256': {mod: audited[mod]['sha256'] for mod in EXPECTED},
        'modules': audited,
        'headline_contracts': contracts,
        'counts': {
            'modules': len(audited),
            'authored_theorems': thm_count,
            'authored_defs': def_count,
            'headline_contracts': len(contracts),
            'l1_axioms': l1_ax,
        },
        'frozen': frozen,
    }
    if tamper_results is not None:
        receipt['tamper_results'] = tamper_results
    return receipt


def validate_saved_receipt(path, fresh):
    saved = json.loads(Path(path).read_text(encoding='utf-8'))
    require(set(saved.keys()) == set(fresh.keys()), f'receipt mismatch: field names: {sorted(saved.keys())}')
    keys = [
        'schema_version', 'package', 'bridge_module', 'status', 'python_optimize',
        'toolchain', 'frozen_paths_checked_untouched', 'tampers_checked', 'scope',
        'source_paths', 'source_sha256', 'modules', 'counts', 'headline_contracts',
    ]
    if 'tamper_results' in fresh:
        keys.append('tamper_results')
    for key in keys:
        require(json.dumps(saved[key], sort_keys=True) == json.dumps(fresh[key], sort_keys=True),
                f'receipt mismatch: {key}')
    sf, ff = saved['frozen'], fresh['frozen']
    for key in ('paths', 'diff_merge_base', 'status'):
        require(json.dumps(sf.get(key), sort_keys=True) == json.dumps(ff.get(key), sort_keys=True),
                f'receipt mismatch: frozen.{key}')


def run_check_only():
    frozen = frozen_evidence()
    check_frozen(frozen)
    saved = json.loads(RECEIPT.read_text(encoding='utf-8'))
    require(saved.get('schema_version') == 3, f'receipt schema_version mismatch: {saved.get("schema_version")}')
    require(saved.get('package') == 'FaultTolerantShallowQuantum', f'receipt package mismatch: {saved.get("package")}')
    require(saved.get('bridge_module') == 'FaultTolerantShallowQuantum',
            f'receipt bridge_module mismatch: {saved.get("bridge_module")}')
    require(saved.get('toolchain') == TOOLCHAIN, f'receipt toolchain mismatch: {saved.get("toolchain")}')
    require(len((saved.get('scope') or '').strip()) >= 80, 'receipt scope missing or too short')
    require(saved.get('status') == 'passed', f'receipt status is not passed: {saved.get("status")}')
    paths = expected_source_paths()
    require(saved.get('source_paths') == paths, 'receipt source_paths mismatch')
    mods = saved.get('modules', {})
    require(set(mods.keys()) == set(EXPECTED), 'receipt module set mismatch')
    live_hashes = {}
    for mod in EXPECTED:
        scan_source(HERE / relative(mod), module_name=mod)
        live_hashes[mod] = digest(HERE / relative(mod))
        require(mods[mod]['sha256'] == live_hashes[mod], f'stale receipt sha256 for {mod}')
    require(saved.get('source_sha256') == live_hashes, 'receipt source_sha256 mismatch')
    require(saved['counts']['l1_axioms'] == [], 'L1 axiom footprint in receipt is non-empty')
    require(sorted(saved['headline_contracts']) == sorted(HEADLINE_THEOREMS), 'receipt headline contracts mismatch')
    check_frozen(saved['frozen'])
    print(json.dumps({'mode': 'check-only', 'status': 'passed', 'counts': saved['counts']}, indent=2))


def run_scan_only(with_tampers=False):
    frozen = frozen_evidence()
    check_frozen(frozen)
    sha = {}
    for module in EXPECTED:
        src = HERE / relative(module)
        scan_source(src, module_name=module)
        sha[module] = digest(src)
    contracts = parse_contracts_static(CONTRACTS, HEADLINE_THEOREMS)
    tamper_results = None
    if with_tampers:
        if str(HERE) not in sys.path:
            sys.path.insert(0, str(HERE))
        import test_fault_tolerant_shallow_quantum_tampers as tamper_suite
        tamper_results = tamper_suite.run_static_tests()
    print(json.dumps({
        'mode': 'scan-only',
        'status': 'passed',
        'modules': len(EXPECTED),
        'l1_modules': list(L1_MODULES),
        'headline_contracts': len(contracts),
        'tampers_checked': bool(with_tampers),
        'static_tamper_results': tamper_results,
        'source_sha256': sha,
    }, indent=2))


def main():
    scan_only = '--scan-only' in sys.argv[1:]
    check_only = '--check-only' in sys.argv[1:]
    with_tampers = '--with-tampers' in sys.argv[1:]
    if scan_only:
        run_scan_only(with_tampers=with_tampers)
        return
    if check_only:
        run_check_only()
        return
    frozen = frozen_evidence()
    check_frozen(frozen)
    with tempfile.TemporaryDirectory(prefix='bgk3-check-') as directory:
        build = Path(directory)
        context = lean_context(build)
        audited = compile_and_audit(build, context)
        contracts = verify_contracts(build, context, CONTRACTS, HEADLINE_THEOREMS)
        tamper_results = None
        if with_tampers:
            if str(HERE) not in sys.path:
                sys.path.insert(0, str(HERE))
            import test_fault_tolerant_shallow_quantum_tampers as tamper_suite
            tamper_results = tamper_suite.run_tests(build, context, audited)
            validate_tamper_results(tamper_results)
        fresh = build_receipt(
            audited, frozen, contracts, tampers_checked=with_tampers, tamper_results=tamper_results
        )
    RECEIPT.write_text(json.dumps(fresh, indent=2) + '\n', encoding='utf-8')
    validate_saved_receipt(RECEIPT, fresh)
    print(json.dumps({'mode': 'full', 'status': 'passed', 'tampers_checked': with_tampers, 'counts': fresh['counts']}, indent=2))


if __name__ == '__main__':
    if not sys.flags.optimize or not sys.flags.dont_write_bytecode:
        os.execv(sys.executable, [sys.executable, '-B', '-O', *sys.argv])
    main()
