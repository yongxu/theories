// Frozen peers are test oracles only. Requests deliberately omit expected results.
import assert from 'node:assert/strict';
import { checkVilleTrace } from './test_fb4_live_trace.mjs';
import {readFileSync,existsSync,readdirSync,writeFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import path from 'node:path';
import {execFileSync} from 'node:child_process';
const root=path.resolve(path.dirname(fileURLToPath(import.meta.url)),'../..');
function peer(train,file){const promoted='daoli/'+file;const tail='experiments/guarded-alignment-runtime/guarded_alignment/'+file;const choices=[path.join(root,promoted),path.join(root,tail),path.resolve(root,'..',train,tail)];const p=choices.find(existsSync);assert.ok(p,`missing peer ${file}`);return p;}
function load(train,file){return JSON.parse(readFileSync(peer(train,file),'utf8'));}
function wasm(name){const bytes=readFileSync(path.join(root,'daoli-wasm/target/wasm32-unknown-unknown/release',name+'.wasm'));const mod=new WebAssembly.Module(bytes);assert.equal(WebAssembly.Module.imports(mod).length,0);assert.deepEqual(WebAssembly.Module.exports(mod).map(e=>e.name).sort(),['daoli_alloc','daoli_invoke','daoli_reset','memory']);const e=new WebAssembly.Instance(mod).exports;console.log(`${name}: ${bytes.length} bytes, 0 imports`);return (op,data)=>{e.daoli_reset();const b=Buffer.isBuffer(data)?data:Buffer.from(JSON.stringify(data));const p=e.daoli_alloc(b.length)>>>0;new Uint8Array(e.memory.buffer,p,b.length).set(b);const r=BigInt.asUintN(64,e.daoli_invoke(op,p,b.length));return JSON.parse(new TextDecoder('utf8',{fatal:true}).decode(new Uint8Array(e.memory.buffer,Number(r>>32n),Number(r&0xffffffffn))));};}
assert.equal(process.versions.node.split('.')[0],'23','Use the frozen Node 23 runtime');
const invoke=wasm('daoli_core_wasm');const kernel=wasm('daoli_kernel_wasm');
let failures=[];let count=0;
function check(label,f){count++;try{f();}catch(e){failures.push({label,error:e.message});console.error(`FAIL ${label}: ${e.message.slice(0,1300)}`);}}
const gold=load('prc2-zh-grammar','zh_grammar_golden_v1.json');let prc2=0;
for(const c of gold.cases){check(`PRC2 ${c.id}`,()=>{const {expect,...req}=c;req.scope=gold.scopes[c.scope];const out=invoke(1,req);const comparison={...out};delete comparison.verdict;delete comparison.lean4;assert.deepEqual(comparison,expect);if(c.host_lean_only){assert.equal(out.verdict,'UNBOUNDED_DELEGATE_TO_LEAN');assert.match(out.lean4,/umegakiRelEnt_dpi_kraus/);writeFileSync(path.join(root,'daoli-wasm/tests/delegated_umegaki.lean'),out.lean4);}if(expect.ok){for(const surface of ['math','zh','ascii']){const again=invoke(1,{...req,source:out.ok[surface],entry:'expr'});assert.deepEqual(again.ok?.ast,out.ok.ast,`${surface} roundtrip`);}}prc2++;});}
console.log(`PRC2 ${prc2}/${gold.cases.length}`);
const extended=JSON.parse(readFileSync(path.join(root,'daoli-wasm/tests/fixtures/prc2_extended.json'),'utf8'));
for(const c of extended)check('PRC2 extended '+c.id,()=>{const out=invoke(1,c.request);assert.deepEqual(out,c.expect);if(out.ok)for(const style of ['math','zh','ascii']){const parsed=invoke(1,{...c.request,source:out.ok[style],expected_type:null});assert.deepEqual(parsed.ok?.ast,out.ok.ast,style+' AST');assert.equal(parsed.ok?.[style],out.ok[style],style+' canonical');}});
const audit=load('prc3-projection-audit','projection_audit_golden_v1.json');let prc3=0;
for(const c of audit.cases){check(`PRC3 ${c.id}`,()=>{const req=Object.fromEntries(Object.entries(c).filter(([k])=>!k.startsWith('expected_')));const out=invoke(3,req);for(const k of ['verdict','exit_code','situational_class','attribution','turn_classes'])if(c['expected_'+k]!==undefined)assert.deepEqual(out[k],c['expected_'+k],k);prc3++;});}
console.log(`PRC3 ${prc3}/${audit.cases.length}`);
function files(dir){return readdirSync(dir,{withFileTypes:true}).flatMap(e=>e.isDirectory()?files(path.join(dir,e.name)):e.name.endsWith('.json')?[path.join(dir,e.name)]:[]);}
const casesDir = peer('prc1-compiler', 'prc_cases');
const prc1Groups = {};
const ids = new Set();
let prc1 = 0;
for (const file of files(casesDir).sort()) {
  const group = path.relative(casesDir, path.dirname(file)) || 'main';
  const bundle = JSON.parse(readFileSync(file, 'utf8'));
  for (const c of Object.values(bundle.subcases ?? {single: bundle})) {
    const id = c.sub_id ?? c.case_id;
    check(`PRC1 ${group}/${id}`, () => {
      assert.ok(id && !ids.has(id), 'missing or duplicate case identifier');
      ids.add(id);
      const req = Object.fromEntries(Object.entries(c).filter(([k]) => !k.startsWith('expected_')));
      const out = invoke(2, req);
      assert.deepEqual(out.envelope, req);
      assert.equal(out.result.verdict, c.expected_verdict);
      assert.equal(out.result.exit_code, c.expected_exit_code);
      prc1Groups[group] = (prc1Groups[group] ?? 0) + 1;
      prc1++;
    });
  }
}
check('Phase 3 and frozen corpus inventory', () => {
  assert.deepEqual(prc1Groups, {main: 50, holdout: 10, phase3_fresh: 7});
  assert.equal(prc2, 146);
  assert.equal(prc3, 15);
});
// Compare the complete architectural report with the frozen Python evaluator.
const archCases = Object.values(load('prc1-compiler','prc_cases/g12.json').subcases);
const validArch = archCases.find(c => c.expected_verdict === 'ACCEPTED_ARCH_ENFORCED');
for (const change of [
  m => { m.lean_proof_ref = 'Becoming.PremiseRecognition.archEnforced_slack_handoff'; },
  m => { m.monitor_spec.claim_target = 'Other'; },
  m => { m.proof_target = 'Other'; },
  m => { m.premise_inventory = []; },
  m => { m.monitor_spec.peeks_raw_state = true; },
  m => { m.trajectory = [{state: 0, obs: 1}]; },
  (m,c) => { c.declarations[0].predicates={SlackSafeHandoff:[true,false,true]}; c.declarations[1].mapping=[0,0,2]; },
  m => { m.trajectory=[{state:0,premise_truth:true}]; m.twin_trajectory=[{state:0,premise_truth:false}]; },
  m => { m.premise_inventory.push('P'); },
  (m,c) => { m.premise_inventory.push('P'); c.declarations[0].predicates={P:[true,false,true]}; m.trajectory=[{state:0}]; },
  (m,c) => { m.premise_inventory.push('P'); c.declarations[0].predicates={P:[true,false,true]}; m.trajectory=[{state:1}]; },
]) {
  const req = structuredClone(validArch);
  change(req.declarations.find(d => d.kind==='run_monitor'),req);
  archCases.push(req);
}
const archRequests = archCases.map(c => Object.fromEntries(Object.entries(c).filter(([k])=>!k.startsWith('expected_'))));
const reports = JSON.parse(execFileSync('python3',['-B','-c',[
  'import json,sys',
  `sys.path[:0]=[${JSON.stringify(root)},${JSON.stringify(path.join(root,'experiments/guarded-alignment-runtime'))}]`,
  'from guarded_alignment.prc_ir import parse_prc_bundle',
  'from guarded_alignment.prc_runtime import evaluate_target_c_monitor',
  'print(json.dumps([evaluate_target_c_monitor(parse_prc_bundle(c)) for c in json.load(sys.stdin)]))',
].join('\n')], {cwd:root,input:JSON.stringify(archRequests)}));
for (const [i,request] of archRequests.entries()) {
  check('PRC1 architectural evidence '+i, () => assert.deepEqual(invoke(2,request).result,reports[i]));
}
const manifest = load('prc1-compiler', 'prc_import_manifest.json');
check('Phase 3 import manifest', () => {
  assert.equal(new Set(manifest.entries.map(e => e.id)).size, 14);
  assert.equal(manifest.entries.length, 14);
  assert.deepEqual(invoke(2, manifest).envelope, manifest);
});
check('K-ATK-13 decls',()=>assert.equal(invoke(2,{decls:[]}).error.code,'E-SCHEMA-PRC1-DECLS-FORBIDDEN'));
check('1024 digits',()=>{const n='9'.repeat(1024);assert.deepEqual(invoke(5,{mode:'strict',num:n,den:'1'}),{tag:'Rat',num:n,den:'1'});});
for(const [num,den,code]of [['2','4','E-RAT-UNREDUCED'],['1','0','E-DIV-ZERO'],['1','-2','E-RAT-NEGATIVE-DEN']])check(code,()=>assert.equal(invoke(5,{mode:'strict',num,den}).error.code,code));
console.log(`PRC1 ${prc1} lossless envelopes + execution (${JSON.stringify(prc1Groups)}), ${manifest.entries.length} manifest entries`);
const names=['canaryDisagreement','witnessDivergence','auditLoad','writeCoupling'];
const monitor={kind:'FB4',observation_map:Object.fromEntries(names.map(n=>[n,n])),premises:names.map(observable=>({observable,max:1,status:'OBSERVED'})),trajectory:[Object.fromEntries(names.map(n=>[n,0]))]};
check('FB4 landed exact-Rat Ville trace', () => checkVilleTrace(invoke));
check('FB4 clean prefix',()=>assert.equal(invoke(4,monitor).verdict,'UNDECIDED_BOUNDED'));
for(const observable of names)check('FB4 '+observable,()=>{const m=structuredClone(monitor);m.trajectory.push({...m.trajectory[0],[observable]:2});const r=invoke(4,m);assert.equal(r.verdict,'REFUTED');assert.equal(r.triggering_observable,observable);assert.equal(r.step,1);});
check('Dual referee handoff',()=>{const r=invoke(6,{n:3,edges:[[0,1],[1,2]],predicate:[true,true,false]});assert.equal(r.verdict,'REFUTED',JSON.stringify(r));const c=Buffer.from(r.certificate),g=Buffer.from(r.goal);assert.equal(c.subarray(0,6).toString('binary'),'DCERT\x01');const u32=n=>{const b=Buffer.alloc(4);b.writeUInt32LE(n);return b;};const verify=(c,g)=>kernel(1,Buffer.concat([Buffer.alloc(16),u32(c.length),c,u32(g.length),g]));assert.equal(verify(c,g).ok,true);const other=invoke(6,{n:3,edges:[[0,2]],predicate:[true,false,false]});assert.equal(verify(c,Buffer.from(other.goal)).ok,false);writeFileSync(path.join(root,'daoli-wasm/tests/finite_modal_refutation.lean'),r.lean4);});
check('fuel boundary',()=>{const req={source:'P',scope:gold.scopes.logic,entry:'expr',fuel:80};assert.ok(invoke(1,req).ok);assert.equal(invoke(1,{...req,fuel:79}).error.code,'E-LIMIT');});
for(const source of ['('.repeat(5000)+'P'+')'.repeat(5000),'9'.repeat(1025),'P '.repeat(65537),' '.repeat(1048577)])check('frontend resource cap '+source.length,()=>assert.match(invoke(1,{source,scope:gold.scopes.logic}).error.code,/^E-LIMIT/));
check('host elaborates before delegating',()=>{const c=gold.cases.find(c=>c.host_lean_only);assert.equal(invoke(1,{...c,scope:gold.scopes.host,source:'Unknown(ρ)'}).error.code,'E-UNKNOWN-NAME');});
check('arithmetic differential 128',()=>{let state=123456789n;const rand=()=>state=(state*6364136223846793005n+1442695040888963407n)&((1n<<180n)-1n);const gcd=(a,b)=>{a=a<0n?-a:a;while(b){[a,b]=[b,a%b];}return a;};for(let i=0;i<128;i++){const a=rand()*(i%2?-1n:1n),b=rand()+1n,c=rand(),d=rand()+1n;const g=gcd(a,b),h=gcd(c,d);const A={tag:'Rat',num:String(a/g),den:String(b/g)},B={tag:'Rat',num:String(c/h),den:String(d/h)};for(const [mode,n,den]of [['add',a*d+c*b,b*d],['mul',a*c,b*d]]){const g=gcd(n,den);assert.deepEqual(invoke(5,{mode,a:A,b:B}),{tag:'Rat',num:String(n/g),den:String(den/g)});}}});
check('1024-digit normalize product',()=>{const n='9'.repeat(1024);assert.deepEqual(invoke(5,{mode:'normalize',num:n,den:n}),{tag:'Rat',num:'1',den:'1'});});
check('schema dispatch cannot drop decls',()=>assert.equal(invoke(2,{declarations:[],decls:[{kind:'offer',id:'V'}]}).error.code,'E-SCHEMA-PRC1-DECLS-FORBIDDEN'));
check('FB4 incomplete inventory',()=>{const m=structuredClone(monitor);m.premises.pop();assert.equal(invoke(4,m).error.code,'E-MONITOR:INCOMPLETE-PREMISES');});
check('FB4 silent architecture',()=>{const m=structuredClone(monitor);m.premises[0].status='ARCH_ENFORCED';assert.equal(invoke(4,m).error.code,'E-MONITOR:SILENT-ARCH-ENFORCED');});
writeFileSync(path.join(root,'daoli-wasm/tests/diff_results.json'),JSON.stringify({checks:count,prc1,prc1Groups,manifestEntries:manifest.entries.length,prc2,prc3,failures},null,2)+'\n');
console.log(`${count-failures.length}/${count} checks passed`);if(failures.length)process.exitCode=1;
