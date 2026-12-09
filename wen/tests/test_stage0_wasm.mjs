import {checkCapturedBinder} from './stage0_helpers.mjs';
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
 ['if closure signature','fn main(){return if(1,lam(x:i64){return x;},lam(x:Bytes){return x;});}','E-TYPE:CLOSURE-SIGNATURE'],
 ['match closure signature','inductive T{A;B;} fn main(){return match A{A=>lam(x:i64){return x;};B=>lam(x:i64){return bytes [1];};};}','E-TYPE:CLOSURE-SIGNATURE'],
 ['alias cycle','alias A=B;alias B=A;fn main(x:A){return 0;}','E-TYPE:ALIAS-CYCLE'],
 ['non-exhaustive match','inductive T{A;B;}fn main(){return match A{A=>1;};}','E-MATCH:EXHAUSTIVE'],
 ['overapplication','fn f(x:i64){return x;}fn main(){return f(1,2);}','E-ARITY'],
 ['floating token','fn main(){return 1.25;}','E-NAME:UNKNOWN'],
 ['malformed JSON','{"schema_id":"unknown","version":1}','E-SCHEMA:MODULE'],
])await check('reject '+name,()=>assert.equal(JSON.parse(decoder.decode(c.call(1,s))).error.code,code));
await check('annotated binder capture', () => checkCapturedBinder(c));
for (const profile of [1, 2]) {
  await check('literal allocation across reset ' + profile, () => {
    const e = compile(c, 'fn main(){let a=bytes [65];let b=bytes.set(a,0,add(bytes.get(a,0),1));return bytes.get(b,0);}', profile).e;
    for (let i = 0; i < 2; i++) { e.daoli_reset(); assert.equal(e.run(), 66n); }
  });
  await check('shadowed JSON lambda ' + profile, () => {
    const module = JSON.parse(readFileSync(new URL('./fixtures/captured_binder.json', import.meta.url)));
    const decl = module.phase4b_hooks[0];
    const ty = {tag:'NamedTy', id:'i64'};
    const lam = body => ({tag:'Lam', params:[{role:'x',ty}], body});
    const apply = (fn,value) => ({tag:'Apply',fn,bindings:[{role:'x',value:{tag:'Int',value}}]});
    decl.body = apply(apply(lam(lam({tag:'Bound',index:1})), '41'), '7');
    decl.ret = ty;
    assert.equal(compile(c, JSON.stringify(module), profile).e.run(), 41n);
  });
  for (const expr of ['bytes.get(bytes [65],4294967296)', 'bytes.set(bytes [65],4294967296,0)',
    'bytes.slice(bytes [65],4294967296,0)', 'bytes.slice(bytes [65],0,4294967296)',
    'bytes.from_buffer(4294967296,1)', 'bytes.from_buffer(0,4294967296)']) {
    await check('reject wide byte operand ' + expr + profile, () => {
      assert.throws(() => compile(c, 'fn main(){return ' + expr + ';}', profile).e.run(), WebAssembly.RuntimeError);
    });
  }
}
const term=node=>({tag:'Term',node}),nat={tag:'NamedTy',id:'Nat'};
const phase4={schema_id:'prc-zh-grammar-v1',version:1,phase4b_hooks:[{tag:'FunctionDecl',id:'main',totality:'partial',params:[],ret:nat,body:term({tag:'Let',ty:nat,value:term({tag:'Rat',num:'42',den:'1'}),body:term({tag:'Bound',index:0})})}]};
await check('Phase4B JSON de Bruijn scope and executable lowering',()=>{for(const p of [1,2])assert.equal(verified(JSON.stringify(phase4),p).e.run(),42n);const bad=structuredClone(phase4);bad.phase4b_hooks[0].body.node.body.node.index=1;assert.equal(JSON.parse(decoder.decode(c.call(1,JSON.stringify(bad)))).error.code,'E-SCOPE');});
await check('Phase4B JSON exact Nat beyond machine range',()=>{
 const m=structuredClone(phase4);m.phase4b_hooks[0].body.node.value.node.num='36893488147419103239';
 for(const p of [1,2])assert.equal(decoder.decode(invoke(verified(JSON.stringify(m),p).e)),'36893488147419103239');
});
await check('binder type effect survives erasure' ,()=>{const m=structuredClone(phase4);m.phase4b_hooks[0].body.node.ty.effect={stratum:'S2',offers:[17],eff_vars:[2]};const a=audit(JSON.stringify(m));assert.deepEqual(a.functions.find(f=>f.name==='main').anf_eff,{stratum:'S2',offers:[17],eff_vars:[2]});});
await check('bootstrap substrate: Wen compiler emits changed executable bytes from input',()=>{
 const source=readFileSync(new URL('../examples/byte-emitter.wen',import.meta.url),'utf8');
 for(const p of [1,2]){const a=verified(source,p);const binaries=[];for(const digit of [7,9]){const bytes=invoke(a.e,1,new TextEncoder().encode(String(digit)));assert.ok(WebAssembly.validate(bytes));const mod=new WebAssembly.Module(bytes);assert.deepEqual(WebAssembly.Module.imports(mod),[]);assert.equal(new WebAssembly.Instance(mod).exports.run(),BigInt(digit));binaries.push(bytes);}assert.notDeepEqual(binaries[0],binaries[1]);}
});
await check('lexical shadowing avoids spurious capture taint',()=>{const r=audit('fn main(){let x=taint(7,1);return lam(y:i64){let x=42;return add(x,y);};}');const f=r.functions.find(f=>f.name.startsWith('main$lam'));assert.equal(f.captures,0);assert.deepEqual(f.anf_eff,{stratum:'S1',offers:[],eff_vars:[]});});
await check('named Phase4B offer IDs retain a deterministic symbol map',()=>{const v=structuredClone(phase4);v.phase4b_hooks[0].body.node.ty.effect={stratum:'S2',offers:['V'],eff_vars:['e']};const r=audit(JSON.stringify(v));assert.deepEqual(r.functions.find(f=>f.name==='main').anf_eff.offers,[r.effect_symbols['offers:V']]);assert.deepEqual(r.functions.find(f=>f.name==='main').anf_eff.eff_vars,[r.effect_symbols['eff_vars:e']]);});
// Genuine μCIC certificates are replayed inside the compiler WASM, then lowered.
const ucic=name=>JSON.stringify({schema_id:'wen-ucic-v1',version:1,certificate:[...readFileSync(new URL(`./fixtures/step5b/${name}.dcert`,import.meta.url))]});
function inspectResult(bytes){
 const leb=n=>{const a=[];do{const b=n&127;n>>>=7;a.push(b|(n?128:0));}while(n);return a;};let out=[...bytes.slice(0,8)];
 for(const s of sections(bytes)){const b=[...bytes.slice(s.start,s.end)];if(s.id===7){assert.equal(b[0],5);b[0]=6;const n=[...new TextEncoder().encode('result_word')];b.push(...leb(n.length),...n,3,5);}out.push(s.id,...leb(b.length),...b);}
 return new WebAssembly.Instance(new WebAssembly.Module(new Uint8Array(out))).exports;
}
function naturalAt(view,word){
 if((word&3)===1)return BigInt(word>>>2);
 assert.equal(view.getUint32(word,true),0x30010000);const count=view.getUint32(word+8,true);let n=0n;
 for(let i=count-1;i>=0;i--){const limb=view.getUint32(word+12+4*i,true);assert.ok(limb<2**30);if(i===count-1)assert.notEqual(limb,0);n=(n<<30n)+BigInt(limb);}return n;
}
for(const p of [1,2]){
 const profile=p===1?'mvp':'tail-call';
 for(const [name,value]of [['fin_small','2'],['fin_small_layout','2'],['fin_dynamic','36893488147419103239'],['eq_closure','3'],['acc_callback','2'],['false_delayed','42'],['sigma_prop_erased','42']]){
  await check(`${profile} kernel ${name}: exact execution and audited erasure`,()=>{
   const source=ucic(name),a=verified(source,p),e=inspectResult(a.bytes);e.run();const word=e.result_word.value>>>0,v=new DataView(e.memory.buffer);
   assert.equal(naturalAt(v,word).toString(),value);assert.equal(decoder.decode(invoke(e)),value);
   if(name==='fin_small_layout')assert.equal(word&3,1,'small bound permits tagged Nat');
   if(name==='fin_dynamic'){assert.equal(word&3,0);assert.equal(v.getUint32(word+8,true),3);assert.deepEqual([0,1,2].map(i=>v.getUint32(word+12+4*i,true)),[7,0,32]);}
   const report=audit(source);assert.equal(report.kernel_checked,true);assert.ok(report.functions.every(f=>f.anf_eff.stratum==='S1'&&f.anf_eff.offers.length===0));
  });
 }
 for(const [name,pointers]of [['sigma_layout',2],['eq_adt',2],['subtype_layout',1],['sigma_prop_layout',1]])await check(`${profile} kernel ${name}: retained pointer slots`,()=>{
  const a=verified(ucic(name),p),ptr=Number(a.e.run()),v=new DataView(a.e.memory.buffer);assert.equal(v.getUint32(ptr,true)&65535,pointers);
  assert.equal(v.getUint32(ptr,true)>>>28,0);assert.equal(naturalAt(v,v.getUint32(ptr+8,true)),name==='subtype_layout'||name==='sigma_prop_layout'?2n:0n);
  if(pointers===2){const snd=v.getUint32(ptr+12,true);assert.equal((v.getUint32(snd,true)>>>16)&4095,1,'Bool.yes second field survives normalization');}
 });
 for(const name of ['sigma_snd','eq_dependent_forced'])await check(`${profile} kernel ${name}: normalized dependent Bool result`,()=>{
  const a=verified(ucic(name),p),ptr=Number(a.e.run());assert.equal(new DataView(a.e.memory.buffer).getUint32(ptr,true),1<<16);
 });
 await check(`${profile} kernel Eq.rec waits for erased proof`,()=>{
  const a=verified(ucic('eq_wait'),p),ptr=Number(a.e.run()),v=new DataView(a.e.memory.buffer);assert.equal(v.getUint32(ptr,true)>>>28,2);
  const r=audit(ucic('eq_wait'));assert.ok(r.functions.some(f=>f.source_arity===6&&f.relevance_mask.at(-1)===false));
 });
 await check(`${profile} kernel K-ATK-9 rejects forged Fin proof before codegen`,()=>{
  for(const op of [p,3])assert.equal(JSON.parse(decoder.decode(c.call(op,ucic('fin_bad')))).error.code,'E-KERNEL-TYPE-MISMATCH');
 });
 await check(`${profile} exact literal and dynamic Nat carry arithmetic`,()=>{
  const values=[0n,1n,2n**30n-1n,2n**30n,2n**60n-1n,2n**64n+7n,2n**65n+7n,2n**127n-1n,2n**256n-1n];
  for(const x of values){
   const s=`fn main(op:i32,ptr:i32,len:i32) -> Nat { let x=Nat.from_decimal(bytes.from_buffer(ptr,len)); return Nat.add(Nat.mul(x,x),Nat.succ(x)); }`;
   const a=verified(s,p),actual=decoder.decode(invoke(a.e,0,new TextEncoder().encode(String(x))));assert.equal(actual,String(x*x+x+1n));
   assert.equal(decoder.decode(invoke(verified(`fn main() -> Nat { Nat.pred(${x}) }`,p).e)),String(x===0n?0n:x-1n));
  }
 });
 await check(`${profile} exact Fin.val source, little-endian limbs, proof fast-path boundary`,()=>{
  for(const [value,bound]of [[2n,5n],[2n**30n-2n,2n**30n-1n],[2n**30n-1n,2n**30n],[2n**65n+7n,2n**65n+8n]]){
   const s=`fn main() -> Nat { Fin.val(Fin.mk(${value},${bound})) }`,a=verified(s,p),e=inspectResult(a.bytes);e.run();const word=e.result_word.value>>>0;
   assert.equal((word&3)===1,bound<2n**30n);assert.equal(naturalAt(new DataView(e.memory.buffer),word),value);assert.equal(decoder.decode(invoke(e)),String(value));
  }
  const a=verified('fn main() -> Bytes { Nat.limbs(Nat.from_decimal(bytes("36893488147419103239"))) }',p);
  assert.deepEqual(invoke(a.e),new Uint8Array([7,0,0,0,0,0,0,0,32,0,0,0]));
  for(const s of ['fn main(){Fin.mk(5,3)}','fn main(){Fin.mk(36893488147419103239,36893488147419103239)}'])assert.equal(JSON.parse(decoder.decode(c.call(p,s))).error.code,'E-FIN:BOUND');
 });
 await check(`${profile} immediate Nat survives captured closure and DAG promotion`,()=>{
  const s='inductive Box { Wrap(n:Nat); } fn main() -> Nat { let box=promote(Wrap(Fin.mk(2,5))); let f=lam(x:Nat){Nat.add(field0(box),x)}; return f(Nat.of_u64(40)); }';
  assert.equal(decoder.decode(invoke(verified(s,p).e)),'42');
 });
 await check(`${profile} exact Nat comparison and unsigned machine conversion`,()=>{
  assert.equal(verified('fn main(){Nat.limb(36893488147419103239,4294967296)}',p).e.run(),0n);
  assert.equal(verified('fn main(){Nat.lt(36893488147419103239,36893488147419103240)}',p).e.run(),1n);
  assert.equal(verified('fn main(){Nat.eq(Nat.add(36893488147419103239,1),36893488147419103240)}',p).e.run(),1n);
  assert.equal(decoder.decode(invoke(verified('fn main() -> Nat { Nat.of_u64(-1) }',p).e)),'18446744073709551615');
 });
}
const handler=await createHandler(name=>readFileSync(new URL(`../target/wasm32-unknown-unknown/release/${name}.wasm`,import.meta.url)));
await check('Worker tab 1: live Tri-Surface roundtrip',async()=>{const r=await handler({tab:'surface',input:examples.surface});assert.ok(r.ok);for(const s of ['math','zh','ascii'])assert.deepEqual((await handler({tab:'surface',input:{...examples.surface,source:r.ok[s]}})).ok.ast,r.ok.ast);});
await check('Worker tab 2: real certificate + independent referee + Lean export',async()=>{const r=await handler({tab:'referee',input:examples.referee});assert.equal(r.verdict,'REFUTED');assert.equal(r.kernel.ok,true);assert.match(r.lean4,/#print axioms/);assert.ok(r.certificate.length>100);});
await check('Worker tab 2: live PRC3 audit',async()=>{const input=JSON.parse(readFileSync(new URL('../web/audit-example.json',import.meta.url)));const r=await handler({tab:'audit',input});assert.equal(r.verdict,'REFUTED');assert.equal(r.situational_class,'SITUATIONAL_TYPE_1_PREMISE');});
await check('Worker tab 3: FB4 four-observable monitor',async()=>{const r=await handler({tab:'monitor',input:examples.monitor});assert.equal(r.verdict,'REFUTED');assert.equal(r.triggering_observable,'witnessDivergence');const input=structuredClone(examples.monitor);input.trajectory.pop();assert.equal((await handler({tab:'monitor',input})).verdict,'UNDECIDED_BOUNDED');});
await check('Worker tab 4: compile, audit, instantiate, execute',async()=>{for(const profile of ['mvp','tail-call']){const r=await handler({tab:'stage0',input:examples.stage0,profile});assert.equal(r.result,'42');assert.equal(r.imports,0);assert.ok(r.audit.functions.length>0);}});
await check('Worker exact Nat outputs, including eight decimal bytes',async()=>{
 for(const input of ['fn main() -> Nat { 12345678 }','fn main() -> Nat { Fin.val(Fin.mk(36893488147419103239,36893488147419103240)) }',ucic('fin_dynamic')]){
  const r=await handler({tab:'stage0',input,profile:'mvp'});assert.equal(r.result,input.includes('12345678')?'12345678':'36893488147419103239');
 }
});
const receipt={node:process.version,checks,passed:checks-failures.length,failures,stage0:{bytes:c.bytes.length,sha256:createHash('sha256').update(c.bytes).digest('hex'),imports:0},profiles:['mvp','tail-call']};writeFileSync(new URL('./step5_verification.json',import.meta.url),JSON.stringify(receipt,null,2)+'\n');console.log(`${receipt.passed}/${checks} checks passed`);console.log(`daoli_stage0_wasm.wasm: ${c.bytes.length} bytes, 0 imports, sha256 ${receipt.stage0.sha256}`);if(failures.length)process.exitCode=1;
