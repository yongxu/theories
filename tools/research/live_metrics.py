#!/usr/bin/env python3
"""Single-source live metrics for repository fronts and architecture diagrams.

Reads live verified receipts, manifests, atlas entries, and runtime sources directly
(pure Python stdlib, zero bytecode imports, deterministic output) so front-door
templates ({{lean:...}}, {{periphery:...}}, {{runtime:...}}, {{atlas:...}}) and
architecture_map.py never drift on hand-typed counts.
"""
from __future__ import annotations

import ast
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]

BECOMING_RECEIPT = 'experiments/integrated-correction/general-framework/generative-basis/lean/becoming/becoming-verification.json'
PERIPHERY_MANIFEST = 'experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json'
ATLAS_DYNAMICS = 'theories/becoming/results/atlas/entries/dynamics.json'
ATLAS_CORRESPONDENCES = 'theories/becoming/results/atlas/entries/correspondences.json'
ATLAS_BINDINGS = 'theories/becoming/results/atlas/entries/bindings.json'
ATLAS_SITUATIONS = 'theories/becoming/results/atlas/entries/situations.json'
RUNTIME_DIR = 'experiments/guarded-alignment-runtime'
RUNTIME_PROPOSAL = f'{RUNTIME_DIR}/guarded_alignment/proposal_audit.py'
RUNTIME_EXAMPLES = f'{RUNTIME_DIR}/guarded_alignment/examples.py'
RUNTIME_TESTS_DIR = f'{RUNTIME_DIR}/tests'


def _fmt(n: int) -> str:
    return f'{n:,}'


def lean_metrics(root: Path = ROOT) -> dict[str, str]:
    p = root / BECOMING_RECEIPT
    if not p.is_file():
        raise ValueError(f'missing core verification receipt: {BECOMING_RECEIPT}')
    v = json.loads(p.read_text(encoding='utf-8'))
    mods = v.get('modules') or []
    closure = len(v.get('core_closure') or mods)
    core = len(v.get('core_modules') or [])
    foundation = len(v.get('foundation_modules') or [])
    instance = len(v.get('instance_modules') or [])
    application = len(v.get('application_modules') or [])
    decls = sum(len(m.get('declarations') or []) for m in mods)
    thms = sum(int(m.get('theorems') or 0) for m in mods)
    axioms = sum(1 for m in mods for d in (m.get('axiom_dependencies') or {}).values() if d)
    retained = str(v.get('retained_run') or '')
    run_id = retained.split('/')[-1] if retained else ''
    toolchain = str(v.get('toolchain') or '')
    short_tc = toolchain.split(':')[-1] if ':' in toolchain else toolchain
    kernel_mods = v.get('kernel_modules') or []
    return {
        'closure_modules': str(closure),
        'core_modules': str(core),
        'kernel_modules': str(len(kernel_mods)),
        'foundation_modules': str(foundation),
        'instance_modules': str(instance),
        'application_modules': str(application),
        'declarations': _fmt(decls),
        'declarations_raw': str(decls),
        'theorems': _fmt(thms),
        'theorems_raw': str(thms),
        'axioms': str(axioms),
        'receipt': run_id,
        'retained_run': retained,
        'toolchain': short_tc,
        'toolchain_full': toolchain,
    }


def periphery_metrics(root: Path = ROOT) -> dict[str, str]:
    p = root / PERIPHERY_MANIFEST
    if not p.is_file():
        raise ValueError(f'missing periphery manifest: {PERIPHERY_MANIFEST}')
    m = json.loads(p.read_text(encoding='utf-8'))
    mods = m.get('modules') or []
    mathlib = sum(1 for x in mods if x.get('mathlib') is True)
    non_mathlib = len(mods) - mathlib
    l0_universal = sum(1 for x in mods if x.get('layer') == 'L0-universal')
    l1_l3_constructive = sum(1 for x in mods if x.get('layer') == 'L1-L3-constructive')
    l2_continuous = sum(1 for x in mods if x.get('layer') == 'L2-continuous')
    l3_operator = sum(1 for x in mods if x.get('layer') == 'L3-operator')
    bridges_domain = sum(1 for x in mods if x.get('layer') == 'bridges-domain')
    bridges_legacy = sum(1 for x in mods if x.get('layer') == 'bridges-legacy')
    tc = str(m.get('toolchain') or '')
    short_tc = tc.split(':')[-1] if ':' in tc else tc
    return {
        'total': str(len(mods)),
        'mathlib': str(mathlib),
        'non_mathlib': str(non_mathlib),
        'l0_universal': str(l0_universal),
        'l1_l3_constructive': str(l1_l3_constructive),
        'l2_continuous': str(l2_continuous),
        'l3_operator': str(l3_operator),
        'bridges_domain': str(bridges_domain),
        'bridges_legacy': str(bridges_legacy),
        'toolchain': short_tc,
    }


def runtime_metrics(root: Path = ROOT) -> dict[str, str]:
    pa_path = root / RUNTIME_PROPOSAL
    ex_path = root / RUNTIME_EXAMPLES
    td_path = root / RUNTIME_TESTS_DIR
    if not (pa_path.is_file() and ex_path.is_file() and td_path.is_dir()):
        raise ValueError(f'missing runtime sources under {RUNTIME_DIR}')
    # Count proposal checks statically from `section_handlers = (...)` inside evaluate_alignment_proposal.
    pa_src = pa_path.read_text(encoding='utf-8')
    pa_tree = ast.parse(pa_src)
    checks = 0
    for node in ast.walk(pa_tree):
        if isinstance(node, ast.FunctionDef) and node.name == 'evaluate_alignment_proposal':
            for sub in ast.walk(node):
                if (isinstance(sub, ast.Assign)
                        and any(isinstance(t, ast.Name) and t.id == 'section_handlers' for t in sub.targets)
                        and isinstance(sub.value, (ast.Tuple, ast.List))):
                    checks = len(sub.value.elts)
                    break
            break
    # Count examples and alignment_proposal specs statically from builtin_example_specs().
    ex_src = ex_path.read_text(encoding='utf-8')
    ex_tree = ast.parse(ex_src)
    examples_count = 0
    proposals_count = 0
    for node in ast.walk(ex_tree):
        if isinstance(node, ast.FunctionDef) and node.name == 'builtin_example_specs':
            for sub in ast.walk(node):
                if isinstance(sub, ast.Return) and isinstance(sub.value, ast.Dict):
                    examples_count = len(sub.value.keys)
                    for val in sub.value.values:
                        if isinstance(val, ast.Dict):
                            for k, v in zip(val.keys, val.values):
                                if (isinstance(k, ast.Constant) and k.value == 'kind'
                                        and isinstance(v, ast.Constant) and v.value == 'alignment_proposal'):
                                    proposals_count += 1
                    break
            break
    # Count unittest methods across tests/test_*.py statically via AST.
    tests_count = 0
    for tf in sorted(td_path.glob('test_*.py')):
        tt = ast.parse(tf.read_text(encoding='utf-8'))
        tests_count += sum(
            isinstance(n, ast.FunctionDef) and n.name.startswith('test_')
            for n in ast.walk(tt)
        )
    return {
        'checks': str(checks),
        'examples': str(examples_count),
        'proposals': str(proposals_count),
        'tests': str(tests_count),
    }


def _json_entry_count(root: Path, rel: str) -> int:
    p = root / rel
    if not p.is_file():
        raise ValueError(f'missing atlas entries file: {rel}')
    data = json.loads(p.read_text(encoding='utf-8'))
    if isinstance(data, dict) and isinstance(data.get('entries'), list):
        return len(data['entries'])
    if isinstance(data, list):
        return len(data)
    raise ValueError(f'unexpected JSON structure in {rel}')


def atlas_metrics(root: Path = ROOT) -> dict[str, str]:
    p = root / ATLAS_DYNAMICS
    if not p.is_file():
        raise ValueError(f'missing atlas dynamics: {ATLAS_DYNAMICS}')
    data = json.loads(p.read_text(encoding='utf-8'))
    dyns = data.get('dynamics') if isinstance(data, dict) else data
    dyns = dyns or []
    families = {d.get('family') for d in dyns if isinstance(d, dict) and d.get('family')}
    crosswalk = _json_entry_count(root, ATLAS_CORRESPONDENCES)
    bindings = _json_entry_count(root, ATLAS_BINDINGS)
    situations = _json_entry_count(root, ATLAS_SITUATIONS)
    return {
        'dynamics': str(len(dyns)),
        'families': str(len(families)),
        'crosswalk': _fmt(crosswalk),
        'crosswalk_raw': str(crosswalk),
        'bindings': str(bindings),
        'situations': str(situations),
    }


def record_metrics(root: Path = ROOT) -> dict[str, str]:
    rec_dir = root / 'theories/becoming/results/records'
    if not rec_dir.is_dir():
        raise ValueError('missing records directory')
    total = 0
    checked = 0
    for p in sorted(rec_dir.glob('*.json')):
        r = json.loads(p.read_text(encoding='utf-8'))
        total += 1
        if r.get('status') == 'recorded-checked':
            checked += 1
    return {
        'registered': str(total),
        'checked': str(checked),
    }


def input_paths(root: Path = ROOT) -> list[Path]:
    paths = [
        root / BECOMING_RECEIPT,
        root / PERIPHERY_MANIFEST,
        root / ATLAS_DYNAMICS,
        root / ATLAS_CORRESPONDENCES,
        root / ATLAS_BINDINGS,
        root / ATLAS_SITUATIONS,
        root / RUNTIME_PROPOSAL,
        root / RUNTIME_EXAMPLES,
    ]
    td = root / RUNTIME_TESTS_DIR
    if td.is_dir():
        paths.extend(sorted(td.glob('test_*.py')))
    return [p for p in paths if p.is_file()]


PROVIDERS = {
    'lean': lean_metrics,
    'periphery': periphery_metrics,
    'runtime': runtime_metrics,
    'atlas': atlas_metrics,
}


def metric(kind: str, key: str, root: Path = ROOT) -> str:
    if kind not in PROVIDERS:
        raise ValueError(f'unknown live metric group: {kind}')
    table = PROVIDERS[kind](root)
    if key not in table:
        raise ValueError(f'unknown {kind} metric key: {key} (known: {", ".join(sorted(table))})')
    return table[key]


def snapshot(root: Path = ROOT) -> dict[str, dict[str, str]]:
    return {
        'lean': lean_metrics(root),
        'periphery': periphery_metrics(root),
        'runtime': runtime_metrics(root),
        'atlas': atlas_metrics(root),
        'records': record_metrics(root),
    }


if __name__ == '__main__':
    print(json.dumps(snapshot(ROOT), indent=2, sort_keys=True))
