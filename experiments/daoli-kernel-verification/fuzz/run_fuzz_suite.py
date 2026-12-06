#!/usr/bin/env python3
"""Local PRC5/PRC11 differential suite. All checks are live under python -O.

Supports --no-lean (EXACT_LEAN=0 safe) and --no-rust, and probes built
production WASM binaries via node --no-maglev fuzz/wasm_prod_probe.mjs.
No network, dependencies, or writes to the kernel worktree.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
TOOLCHAIN = 'leanprover/lean4:v4.30.0-rc2'
SEED = 0x505243500008
ORACLE_KNOWN_QUIRK = {
    'classification': 'oracle_known_quirk',
    'finding': 'findings/imax-max-reflexivity.lean',
    'minimal_left': 'imax 1 (max u v)',
    'minimality': '1-minimal under subtree deletion and zero replacement; 144 candidates tested',
    'evidence': (
        'Lean v4.30.0-rc2 upstream Sort (imax 1 (max u v)) = rfl elaborator quirk, '
        'distinct from Rust kernel soundness; axiom guard also rejects sorryAx recovery.'
    ),
    'reproducers': [
        'findings/imax-max-idempotence.lean',
        'findings/imax-max-reflexivity.lean',
    ],
}
PROD_WASM_CAMPAIGNS = (
    '4A.prod_wasm_erasure',
    '4B.prod_wasm_exact_arithmetic',
    '4C.prod_wasm_kernel_arena',
)
IMAX_MAX_QUIRK_RE = re.compile(r'\bimax\s+(?:\(0\s*\+\s*1\)|1)\s+\(max\b')
sys.dont_write_bytecode = True


def sanitize_command_arg(arg, is_executable=False):
    raw = str(arg)
    path = Path(raw)
    if not path.is_absolute():
        return raw
    try:
        resolved = path.resolve()
    except OSError:
        resolved = path
    try:
        return resolved.relative_to(REPO).as_posix()
    except ValueError:
        pass
    if is_executable:
        return path.name
    return os.path.relpath(resolved, REPO).replace(os.sep, '/')


def sanitize_command(cmd):
    return [
        sanitize_command_arg(arg, is_executable=(idx == 0))
        for idx, arg in enumerate(cmd)
    ]


def matches_imax_max_reflexivity_quirk(identity, lean_output, levels_source, reflexivity_repro_confirmed):
    if not reflexivity_repro_confirmed:
        return False
    left = str(identity.get('left', ''))
    right = str(identity.get('right', ''))
    if not IMAX_MAX_QUIRK_RE.search(left):
        return False
    if right not in (left, f'(max {left} {left})'):
        return False
    ident_id = str(identity.get('id', ''))
    if not ident_id or f'AXIOMS_OK {ident_id}\n' in lean_output:
        return False
    if levels_source:
        def_prefix = f'def {ident_id}.'
        def_line = next(
            (lineno for lineno, line in enumerate(levels_source.splitlines(), 1)
             if line.startswith(def_prefix) or line.startswith(f'def {ident_id} ')),
            None,
        )
        if def_line is not None:
            return bool(re.search(
                rf':{def_line}:\d+:\s*error:\s*\(kernel\) application type mismatch',
                lean_output,
            ))
    return '(kernel) application type mismatch' in lean_output


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def resolve_kernel_path(explicit):
    if explicit is not None:
        return explicit.resolve()
    candidates = [
        REPO / 'daoli-wasm/crates/daoli-kernel',
        REPO.parent / 'prc4-kernel-fixes/daoli-wasm/crates/daoli-kernel',
    ]
    try:
        proc = subprocess.run(
            ['git', 'rev-parse', '--git-common-dir'],
            cwd=REPO,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            check=False,
        )
        common = proc.stdout.strip()
        if proc.returncode == 0 and common:
            common_path = Path(common)
            if not common_path.is_absolute():
                common_path = (REPO / common_path).resolve()
            candidates.append(common_path.parent / 'daoli-wasm/crates/daoli-kernel')
    except OSError:
        pass
    for candidate in candidates:
        if (candidate / 'Cargo.toml').is_file():
            return candidate.resolve()
    return candidates[0].resolve()


def run(cmd, cwd, env, log, timeout=600):
    start = time.monotonic()
    try:
        p = subprocess.run(
            [str(x) for x in cmd],
            cwd=cwd,
            env=env,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            timeout=timeout,
        )
        result = {
            'command': sanitize_command(cmd),
            'returncode': p.returncode,
            'seconds': round(time.monotonic() - start, 3),
            'log': str(log.relative_to(HERE)),
        }
        log.write_text(p.stdout)
        return result, p.stdout
    except subprocess.TimeoutExpired as e:
        text = e.stdout or b''
        if isinstance(text, bytes):
            text = text.decode(errors='replace')
        log.write_text(text)
        return {
            'command': sanitize_command(cmd),
            'returncode': 'timeout',
            'seconds': timeout,
            'log': str(log.relative_to(HERE)),
        }, text


def run_prod_wasm_probe(work, env, seed, wasm_dir):
    node = shutil.which('node', path=env['PATH'])
    require(node is not None, 'node executable missing for wasm_prod_probe.mjs')
    cmd = [node, '--no-maglev', HERE / 'wasm_prod_probe.mjs', '--seed', hex(seed)]
    if wasm_dir is not None:
        cmd.extend(['--wasm-dir', str(wasm_dir)])
    result, text = run(cmd, REPO, env, work / 'wasm-prod-probe.log')
    require(result['returncode'] == 0, f'wasm_prod_probe.mjs failed: {text[-4000:]}')
    probe = json.loads(text)
    require(probe.get('ok') is True, f'wasm_prod_probe.mjs reported failure: {text[-4000:]}')
    for key in PROD_WASM_CAMPAIGNS:
        campaign = probe.get('campaigns', {}).get(key, {})
        require(campaign.get('trials', 0) > 0 and campaign.get('failed') == 0, f'bad prod_wasm campaign {key}')
    return result, probe


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--kernel-path', type=Path)
    parser.add_argument('--wasm-dir', type=Path)
    parser.add_argument('--report-path', type=Path, default=HERE / 'fuzz-report.json')
    parser.add_argument('--seed', type=lambda s: int(s, 0), default=SEED)
    parser.add_argument('--no-lean', action='store_true', help='Skip Lean replay (EXACT_LEAN=0 safe)')
    parser.add_argument('--no-rust', action='store_true', help='Skip Cargo build and Rust property runner')
    args = parser.parse_args()

    kernel = resolve_kernel_path(args.kernel_path)
    stamp = datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%S%fZ')
    work = HERE / '.runs' / stamp
    work.mkdir(parents=True)
    env = dict(
        os.environ,
        PATH=f'{Path.home()}/.cargo/bin:{Path.home()}/.elan/bin:' + os.environ.get('PATH', ''),
        CARGO_BUILD_JOBS='2',
        CARGO_NET_OFFLINE='true',
        CARGO_HOME=str(HERE / '.runs/cargo-home'),
        CARGO_TARGET_DIR=str(HERE / '.runs/target'),
        PYTHONDONTWRITEBYTECODE='1',
    )
    report = {
        'schema_version': 2,
        'row': 'PRC11',
        'seed': args.seed,
        'started_utc': stamp,
        'kernel_path': os.path.relpath(kernel, REPO),
        'no_lean': bool(args.no_lean),
        'no_rust': bool(args.no_rust),
        'status': 'RUNNING',
        'findings': [],
        'campaigns': {},
        'processes': [],
        'lean': {},
        'prod_wasm': {},
        'coverage_gaps': [],
        'artifacts': str(work.relative_to(HERE)),
    }
    dest = args.report_path.resolve()

    def save():
        encoded = json.dumps(report, indent=2, sort_keys=True) + '\n'
        dest.write_text(encoded)
        (work / 'report.json').write_text(encoded)

    save()
    try:
        report['suite_sha256'] = {
            str(p.relative_to(HERE)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(HERE.rglob('*'))
            if p.is_file() and '.runs' not in p.parts and p.suffix in ('.rs', '.py', '.toml', '.lean', '.mjs')
        }

        if not args.no_rust:
            require((kernel / 'Cargo.toml').is_file(), f'kernel not found: {kernel}')
            report['kernel_sha256'] = {
                str(p.relative_to(kernel)): hashlib.sha256(p.read_bytes()).hexdigest()
                for p in sorted(kernel.rglob('*.rs'))
            }
            project = work / 'runner'
            shutil.copytree(HERE / 'rust_prop_runner', project)
            manifest = (project / 'Cargo.toml').read_text()
            manifest = manifest.replace('../../../../daoli-wasm/crates/daoli-kernel', str(kernel))
            (project / 'Cargo.toml').write_text(manifest)
            result, text = run(
                ['cargo', 'build', '--release', '--offline', '--manifest-path', project / 'Cargo.toml'],
                work,
                env,
                work / 'build.log',
            )
            report['processes'].append(result)
            require(result['returncode'] == 0, 'Rust runner build failed: ' + text[-4000:])
            binary = Path(env['CARGO_TARGET_DIR']) / 'release/daoli-prop-runner'
            for mode in ['algebra', 'checker', 'resource', 'erasure']:
                print(f'Running Rust {mode} campaign...', flush=True)
                result, text = run([binary, mode, work, str(args.seed)], work, env, work / f'{mode}.log')
                report['processes'].append(result)
                if result['returncode'] != 0:
                    report['findings'].append({
                        'campaign': mode,
                        'kind': 'process_failure',
                        'detail': result,
                        'tail': text[-4000:],
                    })
                for line in text.splitlines():
                    if not line.startswith('{'):
                        continue
                    item = json.loads(line)
                    if item['kind'] == 'failure':
                        report['findings'].append(item)
                    elif item['kind'] == 'summary':
                        report['campaigns'][item['campaign']] = item
                    elif item['kind'] == 'coverage':
                        report.setdefault('coverage', {}).update(item)
                save()

        if args.no_lean:
            report['lean'] = {
                'skipped': True,
                'mode': 'EXACT_LEAN=0 (--no-lean)',
                'oracle_known_quirk': ORACLE_KNOWN_QUIRK,
            }
            report['differential_finding'] = ORACLE_KNOWN_QUIRK
        elif not args.no_rust:
            print('Running Lean 4.30.0-rc2 differential replay...', flush=True)
            lean = shutil.which('lean', path=env['PATH'])
            require(lean is not None, 'lean/elan executable missing')
            command = [lean, '+' + TOOLCHAIN]
            result, text = run(command + ['--version'], work, env, work / 'lean-version.log')
            report['processes'].append(result)
            report['lean']['version'] = text.strip()
            require(result['returncode'] == 0 and 'version 4.30.0-rc2,' in text, 'wrong/missing Lean version')
            result, text = run(command + ['-DwarningAsError=true', work / 'Levels.lean'], work, env, work / 'levels-lean.log')
            report['processes'].append(result)
            markers = sum(line.startswith('AXIOMS_OK id_') for line in text.splitlines())
            report['lean']['level_identities'] = {
                'expected': 256,
                'passed': markers,
                'failed': 256 - markers,
                'returncode': result['returncode'],
            }
            regression_results = []
            for source in sorted((HERE / 'findings').glob('*.lean')):
                outcome, output = run(command + ['-DwarningAsError=true', source], work, env, work / (source.stem + '.log'))
                report['processes'].append(outcome)
                src_text = source.read_text()
                matches_quirk = (
                    outcome['returncode'] != 0
                    and '(kernel) application type mismatch' in output
                    and bool(IMAX_MAX_QUIRK_RE.search(src_text))
                )
                regression_results.append({
                    'source': str(source.relative_to(HERE)),
                    'returncode': outcome['returncode'],
                    'axioms_zero': outcome['returncode'] == 0 and 'AXIOMS_OK' in output,
                    'matches_quirk': matches_quirk,
                    'log': outcome['log'],
                })
            report['lean']['minimized_regressions'] = regression_results
            reflexivity_repro_confirmed = any(
                x['source'] == ORACLE_KNOWN_QUIRK['finding'] and x['matches_quirk']
                for x in regression_results
            )
            if result['returncode'] != 0 or markers != 256:
                levels_source = (work / 'Levels.lean').read_text()
                manifest = [json.loads(line) for line in (work / 'level-identities.jsonl').read_text().splitlines()]
                for identity in manifest:
                    if f"AXIOMS_OK {identity['id']}\n" not in text:
                        is_known_quirk = matches_imax_max_reflexivity_quirk(
                            identity,
                            text,
                            levels_source,
                            reflexivity_repro_confirmed,
                        )
                        entry = {
                            'campaign': '1.lean',
                            'kind': 'differential_mismatch',
                            'classification': 'oracle_known_quirk' if is_known_quirk else 'FAIL',
                            **identity,
                            'log': str((work / 'levels-lean.log').relative_to(HERE)),
                        }
                        if is_known_quirk:
                            entry['minimized'] = ORACLE_KNOWN_QUIRK
                        report['findings'].append(entry)
                if markers == 256:
                    report['findings'].append({
                        'campaign': '1.lean',
                        'kind': 'compiler_diagnostic',
                        'classification': 'FAIL',
                        'detail': text[-6000:],
                    })
            if any(x['returncode'] != 0 for x in regression_results):
                if reflexivity_repro_confirmed:
                    report['differential_finding'] = ORACLE_KNOWN_QUIRK
                if not any(x.get('campaign') == '1.lean' for x in report['findings']):
                    if reflexivity_repro_confirmed and all(
                        x['returncode'] == 0 or x['matches_quirk'] for x in regression_results
                    ):
                        report['findings'].append({
                            'campaign': '1.lean.minimized',
                            'kind': 'differential_mismatch',
                            **ORACLE_KNOWN_QUIRK,
                        })
                    else:
                        report['findings'].append({
                            'campaign': '1.lean.minimized',
                            'kind': 'differential_mismatch',
                            'classification': 'FAIL',
                            'regressions': [x for x in regression_results if x['returncode'] != 0],
                        })
            sources = sorted(work.glob('Env*.lean'))
            lean_results = []
            batches = []
            for offset in range(0, len(sources), 25):
                group = sources[offset:offset + 25]
                batch = work / f'Batch{offset // 25:03}.lean'
                chunks = ['import Lean\n']
                for src in group:
                    body = src.read_text().replace('import Lean\n', '', 1).replace('DaoliKernelExport', f'Export{src.stem}')
                    chunks.append(body)
                batch.write_text('\n'.join(chunks))
                batches.append((offset, group, batch))

            def replay_batch(entry):
                offset, group, batch = entry
                result, text = run(command + ['-DwarningAsError=true', batch], work, env, batch.with_suffix('.log'))
                return offset, group, batch, result, text

            with ThreadPoolExecutor(max_workers=2) as executor:
                for offset, group, batch, result, text in executor.map(replay_batch, batches):
                    report['processes'].append(result)
                    if result['returncode'] == 0 and sum(line.startswith('AXIOMS_OK Env') for line in text.splitlines()) == len(group):
                        lean_results.extend({'environment': s.stem, 'compile': True, 'axioms': []} for s in group)
                    else:
                        for src in group:
                            one, output = run(command + ['-DwarningAsError=true', src], work, env, src.with_suffix('.log'))
                            report['processes'].append(one)
                            good = one['returncode'] == 0 and f'AXIOMS_OK {src.stem} ' in output
                            lean_results.append({'environment': src.stem, 'compile': good, 'axioms': [] if good else None})
                            if not good:
                                report['findings'].append({
                                    'campaign': '3.lean',
                                    'trial': int(src.stem[3:]),
                                    'seed': args.seed + int(src.stem[3:]),
                                    'source': str(src.relative_to(HERE)),
                                    'detail': output[-8000:],
                                })
                    if offset % 100 == 0:
                        print(f'Lean environments replayed: {min(offset + 25, len(sources))}/{len(sources)}', flush=True)
                    save()
            report['lean']['environments'] = {
                'expected': 500,
                'exported': len(sources),
                'passed': sum(x['compile'] for x in lean_results),
                'failed': sum(not x['compile'] for x in lean_results),
                'missing': 500 - len(sources),
                'results': lean_results,
            }
            report['lean']['authored_environment_declarations_audited'] = sum(
                int(s.read_text().split('declarations=')[-1].split('"')[0])
                for s in sources
                if any(x['environment'] == s.stem and x['compile'] for x in lean_results)
            )
            require(len(sources) == 500, 'not all 500 generated environments reached Lean')
            control = work / 'AxiomControl.lean'
            control.write_text(
                'import Lean\naxiom injected : True\ndef indirect : True := injected\n'
                'run_cmd do\n  let ax ← Lean.collectAxioms `indirect\n'
                '  unless ax.isEmpty do throwError "nonempty axioms: {ax}"\n'
            )
            result, text = run(command + ['-DwarningAsError=true', control], work, env, work / 'axiom-control.log')
            report['lean']['axiom_guard_negative_control'] = result['returncode'] != 0 and 'nonempty axioms' in text
            require(report['lean']['axiom_guard_negative_control'], 'axiom guard failed its negative control')
        else:
            report['lean'] = {'skipped': True, 'reason': '--no-rust skips Env*.lean generation'}

        print('Running production WASM binary probes (node --no-maglev)...', flush=True)
        wasm_result, wasm_probe = run_prod_wasm_probe(work, env, args.seed, args.wasm_dir)
        report['processes'].append(wasm_result)
        report['prod_wasm'] = {k: v for k, v in wasm_probe.items() if k != 'campaigns'}
        report['campaigns'].update(wasm_probe['campaigns'])

        print('Running runtime model differential campaigns...', flush=True)
        from runtime_models import run_campaigns
        runtime = run_campaigns(args.seed)
        report['campaigns'].update(runtime['campaigns'])
        report['findings'].extend(runtime['findings'])
        report['coverage_gaps'].extend(
            gap for gap in runtime['coverage_gaps']
            if 'no erasure/ANF, BigNat/Rat, or forwarding-arena implementation' not in gap
        )
        report['coverage_gaps'].append(
            '4A.prod_wasm_erasure, 4B.prod_wasm_exact_arithmetic, and 4C.prod_wasm_kernel_arena directly probe '
            'compiled release WASMs; 4C.arena forwarding-pointer layout and 4B PRC1/PRC2 decimal-string codecs '
            'remain Python reference models.'
        )

        if not args.no_rust:
            current = {
                str(p.relative_to(kernel)): hashlib.sha256(p.read_bytes()).hexdigest()
                for p in sorted(kernel.rglob('*.rs'))
            }
            require(current == report['kernel_sha256'], 'kernel source changed during run; receipt is not one coherent snapshot')
            expected = {
                '1.level_grid': 10000,
                '1.constraint_graph': 2000,
                '2.taint_poset': 10000,
                '2.non_interference': 10000,
                '3.environment': 500,
                '3.certificate': 500,
                '3.negative': 5000,
                '3.unsorted_dcert': 1,
                '4A.kernel_terms_erasure': 2000,
                '4A.erasure': 2000,
                '4B.exact_arithmetic': 5000,
                '4C.arena': 3000,
                '4C.kernel_budget': 1000,
                '4C.codec_export_budget': 1000,
            }
            for name, count in expected.items():
                require(report['campaigns'].get(name, {}).get('trials') == count, f'missing trial count for {name}')
        report['total_property_trials'] = sum(x['trials'] for x in report['campaigns'].values())
        report['total_property_failures'] = sum(x['failed'] for x in report['campaigns'].values())
    except Exception as e:
        report['findings'].append({'kind': 'harness_or_infrastructure_error', 'detail': f'{type(e).__name__}: {e}'})
    report['finished_utc'] = datetime.now(timezone.utc).isoformat()
    report['status'] = 'FAIL' if report['findings'] else ('PASS_WITH_COVERAGE_GAPS' if report['coverage_gaps'] else 'PASS')
    save()
    print(json.dumps({
        'status': report['status'],
        'receipt': str(dest),
        'findings': len(report['findings']),
        'prod_wasm': report['prod_wasm'],
        'lean': {k: v for k, v in report['lean'].items() if k != 'environments'},
    }, indent=2))
    return 1 if report['findings'] else 0


if __name__ == '__main__':
    raise SystemExit(main())
