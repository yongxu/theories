import assert from 'node:assert/strict';
import {readFileSync,writeFileSync}from'node:fs';
import {createHash}from'node:crypto';
import {performance}from'node:perf_hooks';
import {compiler,compile}from'./stage0_helpers.mjs';
import {createHandler}from'../web/worker.mjs';
import {examples,stageExamples}from'../web/examples.mjs';
assert.equal(process.versions.node.split('.')[0],'23','Use pinned Node 23');
const c=compiler(),decoder=new TextDecoder(),failures=[];let checks=0;
async function check(name,f){checks++;try{await f();console.log('PASS '+name);}catch(e){failures.push({name,error:e.stack??e.message});console.error('FAIL '+name+': '+e.message);}}
function sections(b){let p=8;const out=[];function u(){let n=0,k=0;while(true){const x=b[p++];n+=(x&127)*2**k;if(!(x&128))return n;k+=7;}}while(p<b.length){const id=b[p++],len=u();out.push({id,start:p,end:p+len});p+=len;}assert.equal(p,b.length);return out;}
function opcodes(b){const code=sections(b).find(s=>s.id===10);let p=code.start;const out=[];const u=()=>{let n=0,k=0;while(true){const x=b[p++];n+=(x&127)*2**k;if(!(x&128))return n;k+=7;}};const funcs=u();for(let f=0;f<funcs;f++){const size=u(),end=p+size;const locals=u();for(let i=0;i<locals;i++){u();p++;}while(p<end){const op=b[p++];out.push(op);if([2,3,4].includes(op))p++;else if([0x0c,0x0d,0x10,0x12,0x20,0x21,0x22,0x23,0x24,0x3f,0x40].includes(op))u();else if(op===0x0e){const n=u();for(let i=0;i<=n;i++)u();}else if([0x11,0x13,0x28,0x29,0x2d,0x36,0x37,0x3a].includes(op)){u();u();}else if(op===0x41||op===0x42){while(b[p++]&128){}}}assert.equal(p,end);}return out;}
function verified(source,p){const a=compile(c,source,p);assert.deepEqual(a.bytes,c.call(p,source),'byte determinism');assert.deepEqual(WebAssembly.Module.imports(new WebAssembly.Module(a.bytes)),[]);assert.deepEqual(sections(a.bytes).map(s=>s.id),[1,3,4,5,6,7,9,10,11]);const ops=opcodes(a.bytes);if(p===1){assert.ok(!ops.includes(0x12)&&!ops.includes(0x13));}else{assert.ok(ops.includes(0x12)&&ops.includes(0x13));}assert.deepEqual(Object.keys(a.e).sort(),['memory','run','daoli_alloc','daoli_reset','daoli_invoke'].sort());return a;}
// Test-only exports expose allocator cursors without changing production ABI or runtime code.
function inspectCursors(bytes){const leb=n=>{const b=[];do{let x=n&127;n>>>=7;b.push(x|(n?128:0));}while(n);return b;};let out=[...bytes.slice(0,8)];for(const sec of sections(bytes)){let payload=[...bytes.slice(sec.start,sec.end)];if(sec.id===7){assert.equal(payload[0],5);payload[0]=7;for(const [name,index]of [['result_cursor',0],['scratch_base',6]]){const n=[...new TextEncoder().encode(name)];payload.push(...leb(n.length),...n,3,index);}}out.push(sec.id,...leb(payload.length),...payload);}return new WebAssembly.Instance(new WebAssembly.Module(new Uint8Array(out))).exports;}
function invoke(e,op=0,input=new Uint8Array()){e.daoli_reset();const ptr=e.daoli_alloc(input.length)>>>0;new Uint8Array(e.memory.buffer,ptr,input.length).set(input);const r=BigInt.asUintN(64,e.daoli_invoke(op,ptr,input.length));return new Uint8Array(e.memory.buffer,Number(r>>32n),Number(r&0xffffffffn)).slice();}
const audit=s=>JSON.parse(decoder.decode(c.call(3,s)));
await check('stage0 valid, zero imports, compiler metadata',()=>{assert.equal(WebAssembly.validate(c.bytes),true);assert.deepEqual(JSON.parse(decoder.decode(c.call(4))),{stage:'stage0',version:1,profiles:['mvp','tail-call'],zero_wasi:true});});
const programs=[
 ['arithmetic','fn main(){return add(mul(6,7),0);}',42n],
 ['Chinese','函 main(){令 x=40;返 add(x,2);}',42n],
 ['captured environment','fn main(){let x=40;let f=lam(y:i64){return add(x,y);};return f(2);}',42n],
 ['K-ATK-14 discarded False closure','fn main(){let f=lam(h:False){return False.rec(h);};return 42;}',42n],
 ['K-ATK-14 erased-only partial application','fn f(x:i64,h:True){return div(x,0);}fn main(){let waiting=f(42);return 42;}',42n],
 ['K-ATK-14 forced erased-only thunk','fn f(x:i64,h:True){return add(x,2);}fn main(){let waiting=f(40);return waiting(proof);}',42n],
 ['K-ATK-14 indirect source saturation','fn f(x:i64,h:True){return add(x,2);}fn apply(k:Closure){let waiting=k(40);return waiting(proof);}fn main(){return apply(f);}',42n],
 ['K-ATK-14 captured thunk','fn main(){let x=40;let f=lam(y:i64,h:True){return add(x,y);};let k=f(2);return k(proof);}',42n],
 ['computational Sigma.snd','inductive Sigma { Mk(a:i64,b:i64); } fn main(){return Sigma.snd(Mk(1,42));}',42n],
 ['erased Subtype.property','inductive Subtype { Mk(a:i64,h:True); } fn main(){let p=Subtype.property(Mk(42,proof));return 42;}',42n],
 ['normalized alias erasure','alias Evidence=True; fn f(n:i64,h:Evidence){return n;}fn main(){let k=f(42);return k(proof);}',42n],
 ['Sort erasure','fn f(A:Type,h:True,x:i64){return x;}fn main(){return f(i64,proof,42);}',42n],
 ['Acc.rec invokes recursive callback','fn main(){return Acc.rec(lam(n:i64,go:Closure){return if(eq(n,0),0,add(1,go(sub(n,1))));},42);}',42n],
 ['Eq.rec saturated identity','fn main(){return Eq.rec(42);}',42n],
 ['Fin bound checked before erasure','fn main(){return Fin.mk(42,43);}',42n],
 ['Eq.rec first-class saturation','fn main(){let identity=Eq.rec();return identity(42);}',42n],
 ['dependent proposition binder erasure','fn f(P:Prop,x:i64,h:P){return add(x,2);}fn main(){let waiting=f(True,40);return waiting(proof);}',42n],
 ['False.elim remains delayed','fn main(){let f=lam(h:False){return False.elim(h);};return 42;}',42n],
 ['ADT br_table typed join','inductive Value{Zero;One(n:i64);Two(a:i64,b:i64);}fn main(){return match Two(40,2){Zero=>0;One(n)=>n;Two(a,b)=>add(a,b);};}',42n],
 ['bytes get/set','fn main(){let a=bytes.alloc(8);let b=bytes.set(a,3,42);return bytes.get(b,3);}',42n],
 ['bytes slice/concat/eq','fn main(){return bytes.eq(bytes.slice(bytes.concat(bytes("ab"),bytes("cd")),1,2),bytes("bc"));}',1n],
 ['bytes little endian','fn main(){return bytes.u32_le(bytes [42,1,0,0],0);}',298n],
 ['bytes LEB128','fn main(){return bytes.get(bytes.leb128(300),0);}',172n],
 ['i32 wrapping','fn main(){return i32.add(4294967295,43);}',42n],
 ['i64 wrapping','fn main(){return add(-1,43);}',42n],
 ['self tail loop','fn f(n:i64,a:i64){return if(eq(n,0),a,f(sub(n,1),add(a,1)));}fn main(){return f(5000,0);}',5000n],
 ['mutual trampoline','fn even(n:i64){return if(eq(n,0),1,odd(sub(n,1)));}fn odd(n:i64){return if(eq(n,0),0,even(sub(n,1)));}fn main(){return even(5001);}',0n],
 ['non-tail continuation frames depth 5000','fn f(n:i64){return if(eq(n,0),0,add(1,f(sub(n,1))));}fn main(){return f(5000);}',5000n],
 ['growing buffer builder','fn build(n:i64,v:Vec){return if(eq(n,0),v,build(sub(n,1),vec.push(v,65)));}fn main(){return vec.len(build(10000,vec.new(0)));}',10000n],
 ['promoted builder write lifetime','fn main(){let v=promote(vec.new(0));let w=vec.push(v,42);return bytes.get(vec.bytes(w),0);}',42n],
];
for(const p of [1,2]){
 const prefix=p===1?'mvp':'tail-call';
 for(const[name,source,expected]of programs)await check(prefix+' '+name,()=>assert.equal(verified(source,p).e.run(),expected));
 await check(prefix+' forced worker really traps',()=>{const a=verified('fn f(x:i64,h:True){return div(x,0);}fn main(){let k=f(42);return k(proof);}',p);assert.throws(()=>a.e.run(),WebAssembly.RuntimeError);});
 await check(prefix+' invalid ADT tag traps',()=>{const a=verified('inductive T{A;B;}fn main(){return match A{A=>0;B=>1;};}',p);const data=sections(a.bytes).find(x=>x.id===11);assert.ok(data);const v=new DataView(a.e.memory.buffer);let changed=false;for(let x=80;x<a.e.memory.buffer.byteLength-8;x+=8){if(v.getUint32(x,true)===0&&v.getUint32(x+4,true)===2<<16){v.setUint32(x,4095<<16,true);changed=true;break;}}assert.ok(changed);assert.throws(()=>a.e.run(),WebAssembly.RuntimeError);});
 await check(prefix+' shared DAG depth 30 has exactly 31 reachable nodes after promotion',()=>{
  const s='inductive Tree{Leaf;Pair(a:Tree,b:Tree);}fn grow(n:i64,t:Tree){return if(eq(n,0),promote(t),grow(sub(n,1),Pair(t,t)));}fn main(){return grow(30,Leaf);}';const a=verified(s,p),t=performance.now();const ptr=Number(a.e.run());assert.ok(performance.now()-t<5000);const seen=new Set(),todo=[ptr],v=new DataView(a.e.memory.buffer);while(todo.length){const p=todo.pop();if(seen.has(p))continue;seen.add(p);const header=v.getUint32(p,true),count=header&65535;assert.ok(count===0||count===2);if(count){assert.equal(v.getUint32(p+8,true),v.getUint32(p+12,true));todo.push(v.getUint32(p+8,true));}}assert.equal(seen.size,31);assert.ok(a.e.memory.buffer.byteLength<20*1024*1024);
 });
 await check(prefix+' memory.grow exhaustion returns static packet and resets',()=>{const a=verified('memory 2; fn main(op:i32,ptr:i32,len:i32){return bytes.alloc(op);}',p);assert.equal(decoder.decode(invoke(a.e,200000)),'E-LIMIT:MEMORY_BUDGET');assert.deepEqual(invoke(a.e,3),new Uint8Array([0,0,0]));});
 await check(prefix+' partial result promotion rolls back to batch checkpoint',()=>{
  const source='memory 16; inductive Box{Wrap(b:Bytes);} fn fill(n:i64,t:Box){return if(eq(n,0),0,{let copy=promote(t);return fill(sub(n,1),t);});} fn main(){return fill(80,Wrap(bytes.alloc(8192)));}';
  const a=verified(source,p);const e=inspectCursors(a.bytes);const initial=e.result_cursor.value;assert.equal(decoder.decode(invoke(e)),'E-LIMIT:MEMORY_BUDGET');const used=e.result_cursor.value-initial;assert.ok(used>0,'earlier batches really committed');assert.equal(used%8224,0,'failed root copy left no partial allocation');assert.ok(e.result_cursor.value<=e.scratch_base.value);
 });
 await check(prefix+' 5000-deep syntax compiles and executes',()=>{const s='fn main(){return '+'add(1,'.repeat(5000)+'0'+')'.repeat(5000)+';}';assert.equal(verified(s,p).e.run(),5000n);});
 await check(prefix+' ABI input bytes round trip',()=>{const a=verified('fn main(op:i32,ptr:i32,len:i32){return bytes.from_buffer(ptr,len);}',p);const b=new TextEncoder().encode('文 compiler input\0\u00ff');assert.deepEqual(invoke(a.e,7,b),b);});
 await check(prefix+' buffer builder bytes',()=>{const a=verified(stageExamples['Bytes & buffer builder'],p);assert.equal(decoder.decode(invoke(a.e)),'Seeing the Way / 见道');});
}
for(const[name,s,offers]of[
 ['dead let','fn main(){let p=taint(7,proof);return 0;}',[7]],
 ['erased Prop argument','fn f(x:i64,h:True){return x;}fn main(){return f(0,taint(8,proof));}',[8]],
 ['closure capture','fn main(){let x=taint(9,1);let f=lam(y:i64){return add(x,y);};return f(0);}',[9]],
 ['clean S1','fn main(){return add(20,22);}',[]],
 ['callee propagation','fn f(){return taint(10,42);}fn main(){return f();}',[10]],
])await check('anf_eff '+name,()=>{const a=audit(s);assert.ok(!a.error,JSON.stringify(a));const f=a.functions.find(f=>f.name==='main');assert.deepEqual(f.anf_eff,{stratum:offers.length?'S2':'S1',offers,eff_vars:[]});assert.ok(f.nodes.every(n=>n.anf_eff));for(const p of [1,2])assert.ok(verified(s,p).e.run()>=0n);});
for(const[name,s,code]of[
 ['Fin false bound','fn main(){return fin(42,42);}','E-FIN:BOUND'],
 ['fake proof','fn f(h:True){return 1;}fn main(){return f(42);}','E-TYPE:MISMATCH'],
 ['proof used as integer','fn f(h:True){return add(h,1);}fn main(){return f(proof);}','E-TYPE:MISMATCH'],
 ['alias cycle','alias A=B;alias B=A;fn main(x:A){return 0;}','E-TYPE:ALIAS-CYCLE'],
 ['non-exhaustive match','inductive T{A;B;}fn main(){return match A{A=>1;};}','E-MATCH:EXHAUSTIVE'],
 ['overapplication','fn f(x:i64){return x;}fn main(){return f(1,2);}','E-ARITY'],
 ['floating token','fn main(){return 1.25;}','E-NAME:UNKNOWN'],
 ['malformed JSON','{"schema_id":"unknown","version":1}','E-SCHEMA:MODULE'],
])await check('reject '+name,()=>assert.equal(JSON.parse(decoder.decode(c.call(1,s))).error.code,code));
const term=node=>({tag:'Term',node}),nat={tag:'NamedTy',id:'Nat'};
const phase4={schema_id:'prc-zh-grammar-v1',version:1,phase4b_hooks:[{tag:'FunctionDecl',id:'main',totality:'partial',params:[],ret:nat,body:term({tag:'Let',ty:nat,value:term({tag:'Rat',num:'42',den:'1'}),body:term({tag:'Bound',index:0})})}]};
await check('Phase4B JSON de Bruijn scope and executable lowering',()=>{for(const p of [1,2])assert.equal(verified(JSON.stringify(phase4),p).e.run(),42n);const bad=structuredClone(phase4);bad.phase4b_hooks[0].body.node.body.node.index=1;assert.equal(JSON.parse(decoder.decode(c.call(1,JSON.stringify(bad)))).error.code,'E-SCOPE');});
await check('binder type effect survives erasure',()=>{const m=structuredClone(phase4);m.phase4b_hooks[0].body.node.ty.effect={stratum:'S2',offers:[17],eff_vars:[2]};const a=audit(JSON.stringify(m));assert.deepEqual(a.functions.find(f=>f.name==='main').anf_eff,{stratum:'S2',offers:[17],eff_vars:[2]});});
await check('bootstrap substrate: Wen compiler emits changed executable bytes from input',()=>{
 const source=readFileSync(new URL('../examples/byte-emitter.wen',import.meta.url),'utf8');
 for(const p of [1,2]){const a=verified(source,p);const binaries=[];for(const digit of [7,9]){const bytes=invoke(a.e,1,new TextEncoder().encode(String(digit)));assert.ok(WebAssembly.validate(bytes));const mod=new WebAssembly.Module(bytes);assert.deepEqual(WebAssembly.Module.imports(mod),[]);assert.equal(new WebAssembly.Instance(mod).exports.run(),BigInt(digit));binaries.push(bytes);}assert.notDeepEqual(binaries[0],binaries[1]);}
});
await check('lexical shadowing avoids spurious capture taint',()=>{const r=audit('fn main(){let x=taint(7,1);return lam(y:i64){let x=42;return add(x,y);};}');const f=r.functions.find(f=>f.name.startsWith('main$lam'));assert.equal(f.captures,0);assert.deepEqual(f.anf_eff,{stratum:'S1',offers:[],eff_vars:[]});});
await check('named Phase4B offer IDs retain a deterministic symbol map',()=>{const v=structuredClone(phase4);v.phase4b_hooks[0].body.node.ty.effect={stratum:'S2',offers:['V'],eff_vars:['e']};const r=audit(JSON.stringify(v));assert.deepEqual(r.functions.find(f=>f.name==='main').anf_eff.offers,[r.effect_symbols['offers:V']]);assert.deepEqual(r.functions.find(f=>f.name==='main').anf_eff.eff_vars,[r.effect_symbols['eff_vars:e']]);});
const handler=await createHandler(name=>readFileSync(new URL(`../target/wasm32-unknown-unknown/release/${name}.wasm`,import.meta.url)));
await check('Worker tab 1: live Tri-Surface roundtrip',async()=>{const r=await handler({tab:'surface',input:examples.surface});assert.ok(r.ok);for(const s of ['math','zh','ascii'])assert.deepEqual((await handler({tab:'surface',input:{...examples.surface,source:r.ok[s]}})).ok.ast,r.ok.ast);});
await check('Worker tab 2: real certificate + independent referee + Lean export',async()=>{const r=await handler({tab:'referee',input:examples.referee});assert.equal(r.verdict,'REFUTED');assert.equal(r.kernel.ok,true);assert.match(r.lean4,/#print axioms/);assert.ok(r.certificate.length>100);});
await check('Worker tab 2: live PRC3 audit',async()=>{const input=JSON.parse(readFileSync(new URL('../web/audit-example.json',import.meta.url)));const r=await handler({tab:'audit',input});assert.equal(r.verdict,'REFUTED');assert.equal(r.situational_class,'SITUATIONAL_TYPE_1_PREMISE');});
await check('Worker tab 3: FB4 four-observable monitor',async()=>{const r=await handler({tab:'monitor',input:examples.monitor});assert.equal(r.verdict,'REFUTED');assert.equal(r.triggering_observable,'witnessDivergence');const input=structuredClone(examples.monitor);input.trajectory.pop();assert.equal((await handler({tab:'monitor',input})).verdict,'UNDECIDED_BOUNDED');});
await check('Worker tab 4: compile, audit, instantiate, execute',async()=>{for(const profile of ['mvp','tail-call']){const r=await handler({tab:'stage0',input:examples.stage0,profile});assert.equal(r.result,'42');assert.equal(r.imports,0);assert.ok(r.audit.functions.length>0);}});
const receipt={node:process.version,checks,passed:checks-failures.length,failures,stage0:{bytes:c.bytes.length,sha256:createHash('sha256').update(c.bytes).digest('hex'),imports:0},profiles:['mvp','tail-call']};writeFileSync(new URL('./step5_verification.json',import.meta.url),JSON.stringify(receipt,null,2)+'\n');console.log(`${receipt.passed}/${checks} checks passed`);console.log(`daoli_stage0_wasm.wasm: ${c.bytes.length} bytes, 0 imports, sha256 ${receipt.stage0.sha256}`);if(failures.length)process.exitCode=1;
