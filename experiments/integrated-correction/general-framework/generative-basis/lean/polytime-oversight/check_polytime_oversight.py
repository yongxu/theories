#!/usr/bin/env python3
"""Verify the PTO1 formalization (`PolyTimeOversight`) end-to-end."""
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
PACKAGE = 'PolyTimeOversight'
BRIDGE_MODULE = 'PolyTimeOversight'
RECEIPT = HERE / 'polytime-oversight-verification.json'
CONTRACTS = HERE / 'HeadlineContracts.lean'
SCOPE = (
    'Formal Lean 4 verification of polynomial-time oversight bounds (Row PTO1, Route B, phase 1) '
    'across one zero-axiom-gated Init+Becoming+CryptoClosure L1 core '
    '(PolyTimeOversight.DelegatedVerification: QTree query trees whose verdict is fixed by a path of '
    'at most depth points, graded Sigma-protocol forgery accepted <= openings, refereed bisection that '
    'splits 2^d steps in d probes and never refutes the honest prover, finite debate minimax) and three '
    'standard-Mathlib L2/root modules (PolyTimeOversight.AsymptoticIndistinguishability, '
    'PolyTimeOversight.OversightBlindnessAndDelegation, PolyTimeOversight): Negligible and PolyBounded '
    'closure, AsympCompIndist with polynomial hybrids and the selection form, unconditional black-box '
    'random-trigger blindness |run f - E_t run f^t| <= depth/|X| for every QTree auditor and negligible '
    'advantage for polynomially bounded depth, conditional white-box monitor blindness, and keyed '
    'multi-round soundness (1/2)^lam + negl lam. Limitations and failure walls: the black-box bound '
    'holds only for bounded QTree query trees and fails against a depth-1 trapdoor auditor that knows '
    'the trigger (advantage 1); white-box blindness and multi-round soundness are conditional on '
    'AsympCompIndist / AsympCompBinding premises, met here only by the parity witnesses; hybrids need '
    'polynomial length and a uniform negligible step; colluding provers and colluding debaters defeat '
    'bisection and debate, and fewer step checks than steps is not both sound and complete; finite '
    'audit prefixes never certify eternal Negligible advantage (Rule 2 boundary wall); Dynamics never '
    'entails Orientation (PTOLaw and PTODelegationLaw entail no evaluative target); and CompIndist / '
    'AsympCompIndist never entail P != NP. Whether a real auditor, interpretability probe, or '
    'adversary falls inside these resource models is a recognition outside the proof.'
)
LIMITATION_RE = re.compile(
    r'not proved|what is not proved|outside this|outside the (?:proof|scope|model|frame|theorem|formalism)\b|'
    r'correspondence|empirical|not checked|failure|wall|countermodel|sharpness|no ethical|no physical|'
    r'limitation|beyond this|does not show|does not establish|does not apply|leave undecided|undecided',
    re.I,
)

L1 = 'PolyTimeOversight.DelegatedVerification'
L1_FLAGS = ('-DgenInjectivity=false', '-DgenSizeOfSpec=false')
EXPECTED = (
    'PolyTimeOversight.DelegatedVerification',
    'PolyTimeOversight.AsymptoticIndistinguishability',
    'PolyTimeOversight.OversightBlindnessAndDelegation',
    'PolyTimeOversight',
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
# One entry per `example` in HeadlineContracts.lean (37), fully qualified.
HEADLINE_THEOREMS = (
    # Module 1: DelegatedVerification (L1)
    'PolyTimeOversight.QTree.path_length_le_depth',
    'PolyTimeOversight.QTree.run_eq_of_agree_on_path',
    'PolyTimeOversight.parity_uncommitted_prover_needs_two_openings',
    'PolyTimeOversight.pad_commit_collision_accepts_two',
    'PolyTimeOversight.bisectProbes_length',
    'PolyTimeOversight.honest_prover_never_refuted',
    'PolyTimeOversight.short_monitor_misses_colluding_detour',
    'PolyTimeOversight.DebateGame.minimax_forces_debate_value',
    'PolyTimeOversight.DebateGame.colluding_debate_reaches_any_leaf_wall',
    # Module 2: AsymptoticIndistinguishability (L2)
    'PolyTimeOversight.negl_mul_polyBounded',
    'PolyTimeOversight.negl_exp_decay',
    'PolyTimeOversight.inv_poly_not_negl',
    'PolyTimeOversight.asympCompIndist_univ_iff',
    'PolyTimeOversight.asympCompIndist_poly_hybrid',
    'PolyTimeOversight.hybrid_poly_length_necessary_wall',
    'PolyTimeOversight.parity_stretch_asympIndist',
    'PolyTimeOversight.parity_stretch_unbounded_gap',
    # Module 3: OversightBlindnessAndDelegation (L2)
    'PolyTimeOversight.random_trigger_backdoor_blind',
    'PolyTimeOversight.poly_blackbox_backdoor_blindness',
    'PolyTimeOversight.trapdoor_auditor_detects_backdoor_with_one',
    'PolyTimeOversight.monitor_tpr_fpr_tradeoff',
    'PolyTimeOversight.whitebox_asymp_oversight_blindness',
    'PolyTimeOversight.whitebox_monitor_tradeoff',
    'PolyTimeOversight.parity_plant_monitor_blind',
    'PolyTimeOversight.parityKeyedCommit_binding_inhabited',
    'PolyTimeOversight.padKeyedCommit_fails_unbounded',
    'PolyTimeOversight.bound_rounds_accept_le',
    'PolyTimeOversight.keyed_binding_multi_round_soundness',
    'PolyTimeOversight.broken_binding_or_predictable_wall',
    # Module 4: root PolyTimeOversight (headlines and walls)
    'PolyTimeOversight.pto_oversight_blindness_headline',
    'PolyTimeOversight.pto_delegation_amplification_headline',
    'PolyTimeOversight.pto_debate_amplification_headline',
    'PolyTimeOversight.pto_finite_audit_prefix_wall',
    'PolyTimeOversight.pto_sound_audit_monitor_passes_delayed_breach',
    'PolyTimeOversight.pto_evaluative_non_entails',
    'PolyTimeOversight.pto_delegation_non_entails',
    'PolyTimeOversight.pto_conditional_bounds_not_entail_p_ne_np',
)
MANDATORY_TAMPERS = frozenset('''
    nonpoly_hybrid_wall nonuniform_hybrid_wall blackbox_trapdoor_cheat colluding_bisection_wall
    finite_audit_prefix_wall conditional_not_entails_p_ne_np evaluative_independence
    lexical_injection forbidden_imports source_hygiene unused_variable_warning
    unreferenced_axiom_leak l1_axiom_leak unused_kernel_premise
    environment_attribute environment_extern environment_implemented_by
    environment_unsafe char_literal_positive_control headline_type_drift
    missing_or_renamed_tamper_receipt check_only_receipt_mismatch positive_control
'''.split())


def require(cond, message):
    if not cond:
        raise RuntimeError(message)


def check_scope(scope):
    text = (scope or '').strip()
    require(len(text) >= 80, 'Gate 4 violation: scope missing or shorter than 80 characters')
    require(LIMITATION_RE.search(text) is not None,
            'Gate 4 violation: scope lacks an explicit limitation/wall phrase matching LIMITATION_RE')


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
        if module_name == L1:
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
            if mod == L1:
                require(imp.split('.')[0] != 'Mathlib', f'L1 forbids Mathlib import: {imp}')
            audited[mod]['header_imports'].append(imp)
        elif parts[0] == 'C' and len(parts) == 5:
            _, mod, cname, kind, ax_str = parts
            require(kind in ALLOWED_KINDS, f'forbidden constant kind: {cname} ({kind})')
            axs = [a for a in ax_str.split(',') if a]
            if mod == L1:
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


def verify_contracts(build, context, path, expected):
    """Check that every `example` pins one theorem by direct reference, and compile the file.

    The preamble may hold `import`, `open` and `namespace` lines; each opened namespace must be
    closed by a matching `end` after the last example, and a bare `@foo` inside it is read as the
    namespaced `Ns.foo` before coverage is compared.
    """
    code = scan_source(path)
    examples = re.split(r'^example\s*:\s*', code, flags=re.M)
    namespaces = []
    for line in examples[0].splitlines():
        s = line.strip()
        if not s or s.startswith(('import ', 'open ')):
            continue
        m = re.fullmatch(r'namespace\s+([\w.]+)', s)
        require(m is not None, f'unexpected contract preamble: {s}')
        namespaces.append(m[1])
    if len(examples) > 1:
        tail = examples[-1]
        # The outermost namespace is closed last, so it is stripped from the end first.
        for ns in namespaces:
            m = re.search(rf'(?:^|\n)\s*end\s+{re.escape(ns)}\s*\Z', tail)
            require(m is not None, f'unclosed contract namespace: {ns}')
            tail = tail[:m.start()] + '\n'
        examples[-1] = tail
    else:
        require(not namespaces, 'contract namespace without examples')
    prefix = '.'.join(namespaces)
    names = []
    for ex in examples[1:]:
        require(not re.search(r'^\s*(?:end|namespace)\b', ex, flags=re.M),
                'namespace change inside the contract examples')
        match = re.search(r':=\s*@([\w.]+)\s*\Z', ex)
        require(match is not None, 'expected a direct theorem reference in contract')
        name = match[1]
        if prefix and not name.startswith(prefix + '.'):
            name = f'{prefix}.{name}'
        names.append(name)
    require(len(names) == len(set(names)), f'duplicate headline contracts: {sorted(names)}')
    require(sorted(names) == sorted(expected), f'headline contract coverage mismatch: {sorted(names)} vs {sorted(expected)}')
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
        flags = L1_FLAGS if module == L1 else ()
        clean(lean(context, build, *flags, '-o', olean, dst))
        meta[module] = {'sha256': digest(src_orig)}
    return audit_environment(build, context, meta, {})


def validate_tamper_results(results):
    require(isinstance(results, dict), f'tamper results are not a mapping: {type(results).__name__}')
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
    l1_ax = sorted({ax for d in audited[L1]['authored'].values() for ax in d['axioms']}
                   | {ax for d in audited[L1]['other_constants'].values() for ax in d['axioms']})
    receipt = {
        'schema_version': 3,
        'package': PACKAGE,
        'bridge_module': BRIDGE_MODULE,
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
    check_scope(SCOPE)
    frozen = frozen_evidence()
    check_frozen(frozen)
    saved = json.loads(RECEIPT.read_text(encoding='utf-8'))
    require(saved.get('schema_version') == 3, f'receipt schema_version mismatch: {saved.get("schema_version")}')
    require(saved.get('package') == PACKAGE, f'receipt package mismatch: {saved.get("package")}')
    require(saved.get('bridge_module') == BRIDGE_MODULE,
            f'receipt bridge_module mismatch: {saved.get("bridge_module")}')
    require(saved.get('toolchain') == TOOLCHAIN, f'receipt toolchain mismatch: {saved.get("toolchain")}')
    check_scope(saved.get('scope'))
    require(saved.get('scope') == SCOPE, 'receipt scope mismatch')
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
    tampers_checked = saved.get('tampers_checked')
    require(isinstance(tampers_checked, bool), 'receipt tampers_checked missing or not a bool')
    if tampers_checked:
        require('tamper_results' in saved, 'receipt tampers_checked without tamper_results')
        validate_tamper_results(saved['tamper_results'])
    else:
        require('tamper_results' not in saved, 'receipt tamper_results without tampers_checked')
    require(saved['counts']['l1_axioms'] == [], 'L1 axiom footprint in receipt is non-empty')
    require(sorted(saved['headline_contracts']) == sorted(HEADLINE_THEOREMS), 'receipt headline contracts mismatch')
    check_frozen(saved['frozen'])
    print(json.dumps({
        'mode': 'check-only', 'status': 'passed', 'tampers_checked': tampers_checked,
        'counts': saved['counts'],
    }, indent=2))


def main():
    check_only = '--check-only' in sys.argv[1:]
    with_tampers = '--with-tampers' in sys.argv[1:]
    if check_only:
        run_check_only()
        return
    check_scope(SCOPE)
    frozen = frozen_evidence()
    check_frozen(frozen)
    with tempfile.TemporaryDirectory(prefix='pto1-check-') as directory:
        build = Path(directory)
        context = lean_context(build)
        audited = compile_and_audit(build, context)
        contracts = verify_contracts(build, context, CONTRACTS, HEADLINE_THEOREMS)
        tamper_results = None
        if with_tampers:
            if str(HERE) not in sys.path:
                sys.path.insert(0, str(HERE))
            import test_polytime_oversight_tampers as tamper_suite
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
