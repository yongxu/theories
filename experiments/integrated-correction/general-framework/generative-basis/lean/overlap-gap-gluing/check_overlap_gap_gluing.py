#!/usr/bin/env python3
"""Verify the OGP1 formalization (`OverlapGapGluing`) end-to-end."""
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
RECEIPT = HERE / 'overlap-gap-gluing-verification.json'
CONTRACTS = HERE / 'HeadlineContracts.lean'
PACKAGE = 'OverlapGapGluing'
SCOPE = (
    'Formal Lean 4 verification of the overlap-gap / local-global gluing unification (Row OGP1) '
    'plus approximate gluing, Oplax RG error propagation, and dynamic plaquette holonomy across '
    'three zero-axiom Init+Becoming L1 cores (OverlapGapGluing.LocalGlobalGluing, '
    'OverlapGapGluing.OverlapGapCore, OverlapGapGluing.ApproxGluingCore) and four standard-Mathlib '
    'L2/root modules (XorSatJumpWall, QuantumLocalStabilityAndDepth, ApproximateGluingOplaxRG, '
    'OverlapGapGluing). Proved: a parity context net glues or a listed selection contradicts, and '
    'a contradiction forbids every global section, with the m-1 mixture ceiling against indexed '
    'readings; approximate gluing defect counts characterize exact sections (netDefect = 0), '
    'disjoint contradiction blocks force linear defect lower bounds, the 3-context odd cycle '
    'separates slack=0 from slack=1, monotone defect breaches induce unique CutAt turnaround '
    'horizons, corner gauge flips preserve 4-cycle plaquette holonomy while single-edge toggles '
    'flip it, and 3-edge/single-observer marginals exhibit FiberSplit blindness; at L2, the '
    'multi-step Oplax RG envelope separates irrelevant contraction (0 <= alpha < 1 uniform ceiling, '
    'ContractiveTube viability, and block-spin RG mass-gap stability) from marginal (alpha = 1) '
    'and supercritical (alpha > 1) blowup, bounds multi-observer QRF frame-transport error and '
    'loop holonomy underneath PF1, and proves KRW5 Door 1 3-term log conservation, linear walk '
    'defect envelopes, zero-marginal stealth FiberSplit, and hollow (2,2) (S1) violation; on the '
    'L x L Manhattan grid two depth-T cones meet only if within 2T, step-stable and bounded-cone '
    'quantum solvers hit every wider overlap gap, and two-island XOR-SAT traps delta < n stable '
    'solvers while gaussianJumpSolver succeeds everywhere. Limitations and failure walls: the '
    'overlap gap is not hardness (OGP does not entail P != NP); fixed-UV block-spin stability '
    'never certifies 4D continuum Yang-Mills mass gap (a -> 0); finite-prefix logs never certify '
    'eternally unshattered islands or eternally bounded Oplax RG defects (Rule 2 finite-prefix '
    'wall); descriptive laws entail neither Becoming.Unrestricted nor external targets; and '
    'empirical premise satisfaction is a Rule 2 recognition, not proved here.'
)

L1_MODULES = frozenset({
    'OverlapGapGluing.LocalGlobalGluing',
    'OverlapGapGluing.OverlapGapCore',
    'OverlapGapGluing.ApproxGluingCore',
})
L1_FLAGS = ('-DgenInjectivity=false', '-DgenSizeOfSpec=false')
# Topological build order: all three L1 cores first, then the Mathlib layers, then the root.
EXPECTED = (
    'OverlapGapGluing.LocalGlobalGluing',
    'OverlapGapGluing.OverlapGapCore',
    'OverlapGapGluing.ApproxGluingCore',
    'OverlapGapGluing.XorSatJumpWall',
    'OverlapGapGluing.QuantumLocalStabilityAndDepth',
    'OverlapGapGluing.ApproximateGluingOplaxRG',
    'OverlapGapGluing',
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
    # LocalGlobalGluing (L1)
    'OverlapGapGluing.parity_contradiction_forbids_global_section',
    'OverlapGapGluing.parity_glues_or_contradicts',
    'OverlapGapGluing.parity_met_ceiling_and_indexed_gap',
    'OverlapGapGluing.disjoint_balls_of_far',
    'OverlapGapGluing.ball_subset_length_le_box',
    'OverlapGapGluing.physical_2d_lightcone_linear_time_lower_bound',
    'OverlapGapGluing.manhattanDist_merge_requires_linear_time',
    # OverlapGapCore (L1)
    'OverlapGapGluing.hammingDist_add_overlapCount',
    'OverlapGapGluing.hammingDist_triangle',
    'OverlapGapGluing.overlapCount_step_upper',
    'OverlapGapGluing.discrete_iv_hits_band',
    'OverlapGapGluing.stable_evolution_hits_overlap_gap',
    'OverlapGapGluing.bounded_lightcone_implies_step_stable',
    'OverlapGapGluing.bounded_lightcone_fails_ogp',
    'OverlapGapGluing.dualIsland_has_overlap_gap',
    'OverlapGapGluing.dualIsland_traps_stable_solver',
    # XorSatJumpWall
    'OverlapGapGluing.boolXor3_is_maltsev',
    'OverlapGapGluing.xorSat_maltsev_closed',
    'OverlapGapGluing.twoIslandXorSat_has_overlap_gap',
    'OverlapGapGluing.twoIslandXorSat_traps_every_stable_algorithm',
    'OverlapGapGluing.gaussianJumpSolver_valid_everywhere',
    'OverlapGapGluing.gaussianJumpSolver_jumps_n',
    'OverlapGapGluing.ogp_and_poly_solver_coexist',
    # QuantumLocalStabilityAndDepth
    'OverlapGapGluing.local_quantum_readout_l1_stable',
    'OverlapGapGluing.local_quantum_rounded_step_stable',
    'OverlapGapGluing.local_quantum_rounded_hits_overlap_gap',
    'OverlapGapGluing.quantum_marginal_blindness_and_nonlocality_anchor',
    'OverlapGapGluing.compositional_depth_and_lightcone_regime_summary',
    'OverlapGapGluing.parity_width_capped_by_depth_horizon',
    # OverlapGapGluing (root)
    'OverlapGapGluing.ogp_three_layer_unification',
    'OverlapGapGluing.local_quantum_readout_trapped_on_xorSat_path',
    'OverlapGapGluing.ogp_finite_prefix_wall',
    'OverlapGapGluing.ogp_sound_monitor_passes_late_shattering',
    'OverlapGapGluing.ogp_evaluative_non_entails',
    'OverlapGapGluing.ogp_cannot_entail_target',
    'OverlapGapGluing.ogp_obstruction_cannot_entail_p_ne_np',
    'OverlapGapGluing.ogp_three_layer_and_oplax_rg_unification',
    # ApproxGluingCore (L1)
    'OverlapGapGluing.ApproxGluingCore.approxGluing_zero_defect_iff_allowed',
    'OverlapGapGluing.ApproxGluingCore.approxGluing_disjoint_contradiction_blocks_lower',
    'OverlapGapGluing.ApproxGluingCore.approxGluing_exact_vs_slack_one_separation',
    'OverlapGapGluing.ApproxGluingCore.approxGluing_cutAt_horizon',
    'OverlapGapGluing.ApproxGluingCore.approxRG_zero_defect_eq_exactLifting',
    'OverlapGapGluing.ApproxGluingCore.plaquetteHolonomy_gauge_corner_invariant',
    'OverlapGapGluing.ApproxGluingCore.plaquetteHolonomy_toggle_edge_flips',
    'OverlapGapGluing.ApproxGluingCore.plaquetteWalk_marginal_blind_to_holonomy',
    'OverlapGapGluing.ApproxGluingCore.qrfCore_single_observer_marginal_fiber_split',
    # ApproximateGluingOplaxRG (L2)
    'OverlapGapGluing.ApproximateGluingOplaxRG.oplaxRG_multistep_envelope',
    'OverlapGapGluing.ApproximateGluingOplaxRG.oplaxRG_irrelevant_uniform_ceiling',
    'OverlapGapGluing.ApproximateGluingOplaxRG.oplaxRG_irrelevant_tendsto_fixed_point',
    'OverlapGapGluing.ApproximateGluingOplaxRG.oplaxRG_marginal_linear_accumulation_breaks_cap',
    'OverlapGapGluing.ApproximateGluingOplaxRG.oplaxRG_relevant_supercritical_blowup',
    'OverlapGapGluing.ApproximateGluingOplaxRG.blockSpinGap_uniform_positive_stability',
    'OverlapGapGluing.ApproximateGluingOplaxRG.blockSpinGap_fixed_uv_cannot_certify_continuum',
    'OverlapGapGluing.ApproximateGluingOplaxRG.qrfGluing_chain_error_bound',
    'OverlapGapGluing.ApproximateGluingOplaxRG.krw5Door1_three_term_conservation',
    'OverlapGapGluing.ApproximateGluingOplaxRG.krw5Door1_holonomy_walk_linear_envelope',
    'OverlapGapGluing.ApproximateGluingOplaxRG.krw5Door1_zero_marginal_stealth_and_hollow_s1_break',
    'OverlapGapGluing.ApproximateGluingOplaxRG.approxGluing_finite_prefix_wall',
    'OverlapGapGluing.ApproximateGluingOplaxRG.approxGluing_evaluative_not_entails',
    'OverlapGapGluing.ApproximateGluingOplaxRG.approxGluing_cannot_entail_target',
)
MANDATORY_TAMPERS = frozenset('''
    stable_local_ogp_wall xorsat_unstable_jump_bypass physical_2d_lightcone_linear_wall
    finite_prefix_shattering_wall evaluative_non_entails ogp_not_entails_p_ne_np
    approx_odd_cycle_zero_defect_wall marginal_oplax_rg_bounded_wall
    krw5_marginal_certifies_flat_plaquette_wall approx_finite_prefix_eternal_wall
    approx_evaluative_non_entails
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
                # Escaped character literal like '\'' or '\\' or '\n' or '\xHH'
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

    # Check header imports across lines cleanly (ignoring modifiers like public/meta/all).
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
            # Handle `public \n import \n all \n UniversalKernel.X` in tamper controls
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


def extract_contract_names(path, expected):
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
    names = extract_contract_names(path, expected)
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


def l1_axiom_footprint(audited, module):
    entry = audited[module]
    return sorted({ax for d in entry['authored'].values() for ax in d['axioms']}
                  | {ax for d in entry['other_constants'].values() for ax in d['axioms']})


def build_receipt(audited, frozen, contracts, tampers_checked=False, tamper_results=None):
    thm_count = sum(len(v['expected_theorems']) for v in audited.values())
    def_count = sum(1 for v in audited.values() for d in v['authored'].values() if d['kind'] == 'def')
    l1_ax = set()
    for module in sorted(L1_MODULES):
        footprint = l1_axiom_footprint(audited, module)
        require(footprint == [], f'L1 axiom footprint non-empty for {module}: {footprint}')
        l1_ax.update(footprint)
    l1_ax = sorted(l1_ax)
    require(l1_ax == [], f'L1 axiom footprint non-empty: {l1_ax}')
    receipt = {
        'schema_version': 3,
        'package': PACKAGE,
        'bridge_module': PACKAGE,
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
    require(saved.get('package') == PACKAGE, f'receipt package mismatch: {saved.get("package")}')
    require(saved.get('bridge_module') == PACKAGE,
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
    for mod in sorted(L1_MODULES):
        footprint = l1_axiom_footprint(mods, mod)
        require(footprint == [], f'L1 axiom footprint in receipt is non-empty for {mod}: {footprint}')
        mathlib = [imp for imp in mods[mod].get('header_imports', []) if imp.split('.')[0] == 'Mathlib']
        require(not mathlib, f'L1 Mathlib import in receipt for {mod}: {mathlib}')
    require(saved['counts']['l1_axioms'] == [], 'L1 axiom footprint in receipt is non-empty')
    require(sorted(saved['headline_contracts']) == sorted(HEADLINE_THEOREMS), 'receipt headline contracts mismatch')
    check_frozen(saved['frozen'])
    print(json.dumps({'mode': 'check-only', 'status': 'passed', 'counts': saved['counts']}, indent=2))


def run_static_only():
    frozen = frozen_evidence()
    check_frozen(frozen)
    require(len(SCOPE.strip()) >= 80, 'SCOPE too short')
    for mod in EXPECTED:
        src = HERE / relative(mod)
        require(src.is_file(), f'missing module source: {src}')
        scan_source(src, module_name=mod)
    contracts = extract_contract_names(CONTRACTS, HEADLINE_THEOREMS)
    if str(HERE) not in sys.path:
        sys.path.insert(0, str(HERE))
    import test_overlap_gap_gluing_tampers as tamper_suite
    static_results = tamper_suite.run_static_tests()
    bad = {k: v for k, v in static_results.items() if v != 'passed'}
    require(not bad, f'failed static tamper controls: {bad}')
    print(json.dumps({
        'mode': 'static-only',
        'status': 'passed',
        'modules': len(EXPECTED),
        'l1_modules': sorted(L1_MODULES),
        'headline_contracts': len(contracts),
        'static_tampers': static_results,
    }, indent=2))


def main():
    check_only = '--check-only' in sys.argv[1:]
    static_only = '--static-only' in sys.argv[1:]
    with_tampers = '--with-tampers' in sys.argv[1:]
    if static_only:
        run_static_only()
        return
    if check_only:
        run_check_only()
        return
    frozen = frozen_evidence()
    check_frozen(frozen)
    with tempfile.TemporaryDirectory(prefix='ogp1-check-') as directory:
        build = Path(directory)
        context = lean_context(build)
        audited = compile_and_audit(build, context)
        contracts = verify_contracts(build, context, CONTRACTS, HEADLINE_THEOREMS)
        tamper_results = None
        if with_tampers:
            if str(HERE) not in sys.path:
                sys.path.insert(0, str(HERE))
            import test_overlap_gap_gluing_tampers as tamper_suite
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
