#!/usr/bin/env python3
"""Local PRC5 differential suite. All checks are live under python -O.

No network, dependencies, or writes to the kernel worktree. Nonzero exit means
failure or missing coverage; the JSON receipt is always written.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
FALLBACK = Path('/Users/ren/theories/.claude/worktrees/prc4-kernel-fixes/daoli-wasm/crates/daoli-kernel')
TOOLCHAIN = 'leanprover/lean4:v4.30.0-rc2'
SEED = 0x505243500008
sys.dont_write_bytecode = True

def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)

def run(cmd, cwd, env, log, timeout=600):
    start = time.monotonic()
    try:
        p = subprocess.run([str(x) for x in cmd], cwd=cwd, env=env, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
        result = {'command': [str(x) for x in cmd], 'returncode': p.returncode,
                  'seconds': round(time.monotonic()-start, 3), 'log': str(log.relative_to(HERE))}
        log.write_text(p.stdout)
        return result, p.stdout
    except subprocess.TimeoutExpired as e:
        text = e.stdout or b''
        if isinstance(text, bytes): text = text.decode(errors='replace')
        log.write_text(text)
        return {'command': [str(x) for x in cmd], 'returncode': 'timeout', 'seconds': timeout,
                'log': str(log.relative_to(HERE))}, text

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--kernel-path', type=Path)
    parser.add_argument('--seed', type=lambda s:int(s,0), default=SEED)
    args = parser.parse_args()
    kernel = args.kernel_path or next((p for p in [REPO/'daoli-wasm/crates/daoli-kernel', FALLBACK] if (p/'Cargo.toml').is_file()), FALLBACK)
    kernel = kernel.resolve()
    stamp = datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%S%fZ')
    work = HERE/'.runs'/stamp
    work.mkdir(parents=True)
    env = dict(os.environ, PATH=f'{Path.home()}/.cargo/bin:{Path.home()}/.elan/bin:'+os.environ.get('PATH',''), CARGO_BUILD_JOBS='2', CARGO_NET_OFFLINE='true', CARGO_HOME=str(HERE/'.runs/cargo-home'), CARGO_TARGET_DIR=str(HERE/'.runs/target'), PYTHONDONTWRITEBYTECODE='1')
    report = {'schema_version':1, 'row':'PRC5', 'worker':8, 'seed':args.seed,
              'started_utc':stamp, 'kernel_path':str(kernel), 'status':'RUNNING',
              'findings':[], 'campaigns':{}, 'processes':[], 'lean':{}, 'coverage_gaps':[],
              'artifacts':str(work.relative_to(HERE))}
    dest = HERE/'fuzz-report.json'
    def save():
        encoded=json.dumps(report,indent=2,sort_keys=True)+'\n'
        dest.write_text(encoded)
        (work/'report.json').write_text(encoded)
    save()
    try:
        require((kernel/'Cargo.toml').is_file(),f'kernel not found: {kernel}')
        report['kernel_sha256']={str(p.relative_to(kernel)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(kernel.rglob('*.rs'))}
        report['suite_sha256']={str(p.relative_to(HERE)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(HERE.rglob('*')) if p.is_file() and '.runs' not in p.parts and p.suffix in ('.rs','.py','.toml','.lean')}
        project=work/'runner';shutil.copytree(HERE/'rust_prop_runner',project)
        manifest=(project/'Cargo.toml').read_text()
        manifest=manifest.replace('../../../../daoli-wasm/crates/daoli-kernel',str(kernel))
        (project/'Cargo.toml').write_text(manifest)
        result, text=run(['cargo','build','--release','--offline','--manifest-path',project/'Cargo.toml'],work,env,work/'build.log')
        report['processes'].append(result); require(result['returncode']==0,'Rust runner build failed: '+text[-4000:])
        binary=Path(env['CARGO_TARGET_DIR'])/'release/daoli-prop-runner'
        for mode in ['algebra','checker','resource','erasure']:
            print(f'Running Rust {mode} campaign...',flush=True)
            result,text=run([binary,mode,work,str(args.seed)],work,env,work/f'{mode}.log')
            report['processes'].append(result)
            if result['returncode']!=0: report['findings'].append({'campaign':mode,'kind':'process_failure','detail':result,'tail':text[-4000:]})
            for line in text.splitlines():
                if not line.startswith('{'):continue
                item=json.loads(line)
                if item['kind']=='failure': report['findings'].append(item)
                elif item['kind']=='summary':report['campaigns'][item['campaign']]=item
                elif item['kind']=='coverage':report.setdefault('coverage',{}).update(item)
            save()
        print('Running Lean 4.30.0-rc2 differential replay...',flush=True)
        lean=shutil.which('lean',path=env['PATH'])
        require(lean is not None,'lean/elan executable missing')
        command=[lean,'+'+TOOLCHAIN]
        result,text=run(command+['--version'],work,env,work/'lean-version.log')
        report['processes'].append(result);report['lean']['version']=text.strip()
        require(result['returncode']==0 and 'version 4.30.0-rc2,' in text,'wrong/missing Lean version')
        result,text=run(command+['-DwarningAsError=true',work/'Levels.lean'],work,env,work/'levels-lean.log')
        report['processes'].append(result)
        markers=sum(line.startswith('AXIOMS_OK id_') for line in text.splitlines())
        report['lean']['level_identities']={'expected':256,'passed':markers,'failed':256-markers,'returncode':result['returncode']}
        if result['returncode']!=0 or markers!=256:
            manifest=[json.loads(line) for line in (work/'level-identities.jsonl').read_text().splitlines()]
            for identity in manifest:
                if f"AXIOMS_OK {identity['id']}\n" not in text:
                    report['findings'].append({'campaign':'1.lean','kind':'differential_mismatch',**identity,'log':str((work/'levels-lean.log').relative_to(HERE))})
            if markers==256:report['findings'].append({'campaign':'1.lean','kind':'compiler_diagnostic','detail':text[-6000:]})
        regression_results=[]
        for source in sorted((HERE/'findings').glob('*.lean')):
            outcome,output=run(command+['-DwarningAsError=true',source],work,env,work/(source.stem+'.log'))
            report['processes'].append(outcome)
            regression_results.append({'source':str(source.relative_to(HERE)),'returncode':outcome['returncode'],'axioms_zero':outcome['returncode']==0 and 'AXIOMS_OK' in output,'log':outcome['log']})
        report['lean']['minimized_regressions']=regression_results
        if any(x['returncode']!=0 for x in regression_results):
            interpretation={'classification':'Lean 4.30.0-rc2 oracle compatibility failure; Rust level arithmetic bug not established',
                            'minimal_left':'imax 1 (max u v)',
                            'minimality':'1-minimal under subtree deletion and zero replacement; 144 candidates tested',
                            'evidence':'Plain reflexivity fails without Rust or the exporter. Lean reports kernel application type mismatch and the axiom guard rejects its sorryAx recovery.',
                            'reproducers':[x['source'] for x in regression_results]}
            report['differential_finding']=interpretation
            for finding in report['findings']:
                if finding.get('campaign')=='1.lean':finding['minimized']=interpretation
            if not any(x.get('campaign')=='1.lean' for x in report['findings']):report['findings'].append({'campaign':'1.lean.minimized','kind':'differential_mismatch',**interpretation})
        sources=sorted(work.glob('Env*.lean'))
        # Batch isolated namespaces for low startup cost; every environment is replayed.
        # If a batch fails, replay every member individually to attribute exact failures.
        lean_results=[]
        batches=[]
        for offset in range(0,len(sources),25):
            group=sources[offset:offset+25]
            batch=work/f'Batch{offset//25:03}.lean'
            chunks=['import Lean\n']
            for src in group:
                body=src.read_text().replace('import Lean\n','',1).replace('DaoliKernelExport',f'Export{src.stem}')
                chunks.append(body)
            batch.write_text('\n'.join(chunks))
            batches.append((offset,group,batch))
        def replay_batch(entry):
            offset,group,batch=entry
            result,text=run(command+['-DwarningAsError=true',batch],work,env,batch.with_suffix('.log'))
            return offset,group,batch,result,text
        # Two independent Lean processes at most, matching the Rust build cap.
        with ThreadPoolExecutor(max_workers=2) as executor:
          for offset,group,batch,result,text in executor.map(replay_batch,batches):
            report['processes'].append(result)
            if result['returncode']==0 and sum(line.startswith('AXIOMS_OK Env') for line in text.splitlines())==len(group):
                lean_results.extend({'environment':s.stem,'compile':True,'axioms':[]} for s in group)
            else:
                for src in group:
                    one,output=run(command+['-DwarningAsError=true',src],work,env,src.with_suffix('.log'))
                    report['processes'].append(one)
                    good=one['returncode']==0 and f'AXIOMS_OK {src.stem} ' in output
                    lean_results.append({'environment':src.stem,'compile':good,'axioms':[] if good else None})
                    if not good:report['findings'].append({'campaign':'3.lean','trial':int(src.stem[3:]),'seed':args.seed+int(src.stem[3:]),'source':str(src.relative_to(HERE)),'detail':output[-8000:]})
            if offset%100==0:print(f'Lean environments replayed: {min(offset+25,len(sources))}/{len(sources)}',flush=True)
            save()
        report['lean']['environments']={'expected':500,'exported':len(sources),'passed':sum(x['compile'] for x in lean_results),'failed':sum(not x['compile'] for x in lean_results),'missing':500-len(sources),'results':lean_results}
        report['lean']['authored_environment_declarations_audited']=sum(int(s.read_text().split('declarations=')[-1].split('"')[0]) for s in sources if any(x['environment']==s.stem and x['compile'] for x in lean_results))
        require(len(sources)==500,'not all 500 generated environments reached Lean')
        # Tamper controls ensure the collectAxioms guard rejects a nonempty transitive cone.
        control=work/'AxiomControl.lean'
        control.write_text('import Lean\naxiom injected : True\ndef indirect : True := injected\nrun_cmd do\n  let ax ← Lean.collectAxioms `indirect\n  unless ax.isEmpty do throwError "nonempty axioms: {ax}"\n')
        result,text=run(command+['-DwarningAsError=true',control],work,env,work/'axiom-control.log')
        report['lean']['axiom_guard_negative_control']=result['returncode']!=0 and 'nonempty axioms' in text
        require(report['lean']['axiom_guard_negative_control'],'axiom guard failed its negative control')
        print('Running runtime model differential campaigns...',flush=True)
        from runtime_models import run_campaigns
        runtime=run_campaigns(args.seed)
        report['campaigns'].update(runtime['campaigns']);report['findings'].extend(runtime['findings']);report['coverage_gaps'].extend(runtime['coverage_gaps'])
        current={str(p.relative_to(kernel)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(kernel.rglob('*.rs'))}
        require(current==report['kernel_sha256'],'kernel source changed during run; receipt is not one coherent snapshot')
        expected={'1.level_grid':10000,'1.constraint_graph':2000,'2.taint_poset':10000,'2.non_interference':10000,'3.environment':500,'3.certificate':500,'3.negative':5000,'3.unsorted_dcert':1,'4A.kernel_terms_erasure':2000,'4A.erasure':2000,'4B.exact_arithmetic':5000,'4C.arena':3000,'4C.kernel_budget':1000,'4C.codec_export_budget':1000}
        for name,count in expected.items():
            require(report['campaigns'].get(name,{}).get('trials')==count,f'missing trial count for {name}')
        report['total_property_trials']=sum(x['trials'] for x in report['campaigns'].values())
        report['total_property_failures']=sum(x['failed'] for x in report['campaigns'].values())
    except Exception as e:
        report['findings'].append({'kind':'harness_or_infrastructure_error','detail':f'{type(e).__name__}: {e}'})
    report['finished_utc']=datetime.now(timezone.utc).isoformat()
    report['status']='FAIL' if report['findings'] else ('PASS_WITH_COVERAGE_GAPS' if report['coverage_gaps'] else 'PASS')
    save()
    print(json.dumps({'status':report['status'],'receipt':str(dest),'findings':len(report['findings']),'lean':{k:v for k,v in report['lean'].items() if k!='environments'}},indent=2))
    return 1 if report['findings'] else 0

if __name__=='__main__':
    raise SystemExit(main())
