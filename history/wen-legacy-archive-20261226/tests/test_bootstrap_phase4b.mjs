import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdirSync,readFileSync,writeFileSync} from 'node:fs';
import {bundle} from '../history/wen3-archive/wen-compiler/bundle.mjs';
import {createHandler} from '../web/worker.mjs';
import {examples,stageExamples} from '../web/examples.mjs';

assert.equal(process.version,'v23.11.0','Run this harness with the pinned Node 23.11.0');
const dir=new URL('../target/phase4b/',import.meta.url);
const release=new URL('../target/wasm32-unknown-unknown/release/',import.meta.url);
const utf8=new TextDecoder('utf-8',{fatal:true});
const sha=bytes=>createHash('sha256').update(bytes).digest('hex');
const stage0=readFileSync(new URL('daoli_stage0_wasm.wasm',release));
const sections=[1,3,4,5,6,7,9,10,11];
const exportsExpected=['daoli_alloc:function','daoli_invoke:function','daoli_reset:function','memory:memory','run:function'];
mkdirSync(dir,{recursive:true});

function sectionIds(bytes){
 const ids=[];
 let p=8;
 while(p<bytes.length){
  ids.push(bytes[p++]);
  let size=0;
  for(let shift=0;;shift+=7){
   assert.ok(p<bytes.length&&shift<=28,'invalid section length');
   const byte=bytes[p++];
   size+=(byte&127)*2**shift;
   if(byte<128)break;
  }
  p+=size;
 }
 assert.equal(p,bytes.length);
 return ids;
}

function verified(bytes,name){
 if(bytes[0]!==0)throw new Error(name+' returned '+bytes.toString('utf8',0,1024));
 assert.ok(WebAssembly.validate(bytes),name+' failed WebAssembly.validate');
 const mod=new WebAssembly.Module(bytes);
 assert.deepEqual(WebAssembly.Module.imports(mod),[],name+' imports');
 assert.deepEqual(WebAssembly.Module.exports(mod).map(e=>e.name+':'+e.kind).sort(),exportsExpected,name+' buffer ABI');
 assert.deepEqual(sectionIds(bytes),sections,name+' section order');
 return mod;
}

// Copy the reply while its owning instance and its current linear memory are live.
function invoke(mod,op,input=''){
 const e=new WebAssembly.Instance(mod).exports;
 const data=Buffer.from(input);
 e.daoli_reset();
 const p=e.daoli_alloc(data.length)>>>0;
 new Uint8Array(e.memory.buffer,p,data.length).set(data);
 const result=BigInt.asUintN(64,e.daoli_invoke(op,p,data.length));
 return Buffer.from(new Uint8Array(e.memory.buffer,Number(result>>32n),Number(result&0xffffffffn)));
}

assert.ok(WebAssembly.validate(stage0));
const rust=new WebAssembly.Module(stage0);
assert.deepEqual(WebAssembly.Module.imports(rust),[]);
function compile(mod,source,name){
 const bytes=invoke(mod,1,source);
 return {bytes,mod:verified(bytes,name)};
}

function bootstrap(source,suffix){
 let prev=rust;
 const stages=[];
 for(let n=1;n<=3;n++){
  const name='wen-stage'+n+suffix+'.wasm';
  const {bytes,mod}=compile(prev,source,name);
  stages.push({bytes,mod,hash:sha(bytes)});
  writeFileSync(new URL(name,dir),bytes);
  console.log(name+': '+bytes.length+' bytes, 0 imports, SHA-256 '+sha(bytes));
  prev=mod;
 }
 assert.equal(stages[1].hash,stages[2].hash,'stage 2 and stage 3 SHA-256');
 assert.equal(Buffer.compare(stages[1].bytes,stages[2].bytes),0,'stage 2 and stage 3 bytes');
 return stages[1];
}

const source=bundle();
const baseline=bootstrap(source,'');
console.log('PASS fresh-instance three-stage bit-exact bootstrap');
function replaceOnce(text,from,to){
 assert.equal(text.split(from).length,2,'mutation anchor must occur exactly once: '+from);
 return text.replace(from,to);
}
const opcodeSource=replaceOnce(source,'函 xorOpcode() -> i64 { 返 133; }','函 xorOpcode() -> i64 { 返 132; }');
const mutatedSource=replaceOnce(opcodeSource,'6A.1','6A.2');
const mutant=bootstrap(mutatedSource,'-mut');
assert.notEqual(baseline.hash,mutant.hash,'mutating the compiler must change its binary');

function json(mod,op,input=''){return JSON.parse(utf8.decode(invoke(mod,op,input)));}
const baseMeta=json(baseline.mod,3),mutMeta=json(mutant.mod,3);
assert.ok(baseMeta.stage,'metadata stage');
assert.equal(mutMeta.stage,baseMeta.stage);
assert.equal(baseMeta.version,'6A.1');
assert.equal(mutMeta.version,'6A.2');
const xorProgram='函 main() -> i64 { 返 xor(13,7); }';
const originalOutput=compile(baseline.mod,xorProgram,'original xor program');
const mutantOutput=compile(mutant.mod,xorProgram,'mutant xor program');
assert.notDeepEqual(originalOutput.bytes,mutantOutput.bytes);
function run(mod){return new WebAssembly.Instance(mod).exports.run();}
assert.equal(run(originalOutput.mod),10n);
assert.equal(run(mutantOutput.mod),15n);
console.log('PASS K-ATK-15 source mutation: i64.xor (133) → i64.or (132), xor(13,7) executed 10 → 15, version 6A.1 → 6A.2');
console.log('Mutation target SHA-256 '+sha(originalOutput.bytes)+' → '+sha(mutantOutput.bytes));

const scalar=n=>{const b=Buffer.alloc(8);b.writeBigUInt64LE(BigInt(n));return b;};
function parity(name,program,samples){
 const a=compile(rust,program,'Rust '+name),b=compile(baseline.mod,program,'文 '+name);
 for(const [op,input,expected] of samples){
  const left=invoke(a.mod,op,input),right=invoke(b.mod,op,input);
  assert.deepEqual(left,expected,name+' reference output');
  assert.deepEqual(right,left,name+' Stage 2 / Stage 0 parity');
 }
 console.log('PASS parity: '+name+' ('+samples.length+' inputs)');
}

const integer=(n)=>[[0,'',scalar(n)]];
parity('out-of-order ADT arms and destructuring',`
 型 Term { None; One(n:i64); Pair(a:i64,b:i64); }
 函 main() -> i64 {
   返 配 Pair(13,29) { Pair(a,b) => add(a,b); None => 0; One(n) => n; };
 }`,integer(42));
parity('closure capture and partial application',`
 fn main() -> i64 {
   let offset=30;
   let plus=lam(a:i64,b:i64){return add(offset,add(a,b));};
   let waiting=plus(7);
   return waiting(5);
 }`,integer(42));
parity('ordinary recursion',`
 fn factorial(n:i64) -> i64 {return if(eq(n,0),1,mul(n,factorial(sub(n,1))));}
 fn main() -> i64 {return factorial(10);}`,integer(3628800));
parity('MVP tail recursion',`
 fn sum(n:i64,acc:i64) -> i64 {return if(eq(n,0),acc,sum(sub(n,1),add(n,acc)));}
 fn main() -> i64 {return sum(12000,0);}`,integer(72006000));
parity('MVP mutual tail recursion',`
 fn even(n:i64) -> i64 {return if(eq(n,0),1,odd(sub(n,1)));}
 fn odd(n:i64) -> i64 {return if(eq(n,0),0,even(sub(n,1)));}
 fn main() -> i64 {return even(12001);}`,integer(0));
parity('MVP tail recursion through a closure',`
 fn left(n:i64,total:i64) -> i64 {
   let next=right;
   return if(eq(n,0),total,next(sub(n,1),add(n,total)));
 }
 fn right(n:i64,total:i64) -> i64 {
   let next=left;
   return if(eq(n,0),total,next(sub(n,1),add(n,total)));
 }
 fn main() -> i64 {return left(12000,0);}`,integer(72006000));
parity('forward inference through a branch',`
 fn main() -> i64 {return if(flag(),answer(),0);}
 fn answer() -> i64 {return add(40,2);}
 fn flag() {return 1;}`,integer(42));
parity('wrapping i32 and eight-byte unsigned ABI result',`
 fn main() -> i64 {return add(i32.mul(4294967295,2),1);}`,integer(4294967295));
parity('byte mutation, slicing and UTF-8 strings',`
 函 main(op:i32,ptr:i32,len:i32) -> Bytes {
   令 input=bytes.from_buffer(ptr,len);
   令 changed=bytes.set(input,0,op);
   返 bytes.concat(bytes.slice(changed,0,2),"见道");
 }`,[[65,'xy',Buffer.from('Ay见道')],[90,'qr',Buffer.from('Zr见道')]]);
parity('unaligned little-endian word store and load',`
 fn main() -> i64 {
   let bytes=bytes.put_u32_le(bytes.alloc(6),1,4294967552);
   return bytes.u32_le(bytes,1);
 }`,integer(256));
const byteEmitter=readFileSync(new URL('../examples/byte-emitter.wen',import.meta.url),'utf8');
{
 const a=compile(rust,byteEmitter,'Rust byte-emitter'),b=compile(baseline.mod,byteEmitter,'文 byte-emitter');
 for(const digit of ['3','8']){
  const ref=invoke(a.mod,1,digit),self=invoke(b.mod,1,digit);
  assert.deepEqual(self,ref);
  assert.ok(WebAssembly.validate(self));
  const mod=new WebAssembly.Module(self);
  assert.deepEqual(WebAssembly.Module.imports(mod),[]);
  assert.equal(run(mod),BigInt(digit));
 }
 console.log('PASS parity: byte-emitter (2 independently executed binaries)');
}

const effects=[
 ['clean','fn main() -> i64 { return 42; }',[]],
 ['dead proof let','fn main() -> i64 {let p=taint(7,proof);return 42;}',[7]],
 ['erased Prop argument','fn keep(x:i64,h:True) -> i64 {return x;} fn main() -> i64 {return keep(42,taint(8,proof));}',[8]],
 ['dependent erased-only thunk','fn keep(P:Prop,x:i64,h:P) -> i64 {return x;} fn main() -> i64 {let f=keep(True,42);return f(taint(15,proof));}',[15]],
 ['captured offer','fn main() -> i64 {let x=taint(9,40);let f=lam(y:i64){return add(x,y);};return f(2);}',[9]]
];
for(const [name,program,offers] of effects){
 parity(name,program,integer(42));
 const expected={stratum:offers.length?'S2':'S1',offers,eff_vars:[]};
 for(const [mod,op] of [[rust,3],[baseline.mod,2]]){
  const audit=json(mod,op,program);
  const entry=audit.functions.find(f=>f.name===audit.entry);
  assert.deepEqual(entry.anf_eff,expected,name+' entry effect');
  if(name==='captured offer'){
   const lambda=audit.functions.find(f=>f.name!==audit.entry&&f.anf_eff.offers.includes(9));
   assert.ok(lambda,'captured binding carries its effect into the lifted function');
  }
 }
}
console.log('PASS cross-compiler ANF effects for clean code, dead let, erased proof and closure capture');
for(const [label,invalid] of [
 ['unbound name','fn main() -> i64 {return missing;}'],
 ['erased type misuse','fn f(h:True) -> i64 {return add(h,1);} fn main() -> i64 {return f(proof);}'],
 ['mismatched dependent proof','fn keep(P:Prop,x:i64,h:P) -> i64 {return x;} fn main() -> i64 {return keep(False,42,proof);}'],
 ['broken delimiter','fn main() -> i64 {return add(1,2;}']
]){
 for(const mod of [rust,baseline.mod])assert.ok(json(mod,1,invalid).error?.code,label+' rejected');
}
console.log('PASS both compilers reject malformed, unbound and ill-typed text');
assert.equal(json(baseline.mod,1,'型 Bytes { Empty; } 函 main(){返 1;}').error.code,'E-NAME:DUPLICATE');
for(const [input,code] of [
 ['fn main(){return '+'('.repeat(3000)+'0'+')'.repeat(3000)+';}','E-LIMIT:DELIMITER-DEPTH'],
 ['fn main(){'+'let x=0;'.repeat(2000)+'return 1;}','E-LIMIT:PARSE-DEPTH'],
 [Uint8Array.of(0xc0,0xaf),'E-ENCODING']
]){
 assert.equal(json(baseline.mod,1,input).error?.code,code);
}
console.log('PASS self-hosted parser bounds and malformed UTF-8 diagnostics');

// M5.4: the prelude follows identifier tokens, Eq.rec keeps its argument's
// type, and promote copies Scratch values into Result once per shared node.
const auditNames=(mod,program)=>json(mod,2,program).functions.map(f=>f.name);
const quietPrelude=`
 // Acc.rec(Eq.rec) in a line comment declares nothing.
 函 main() -> i64 {
   令 text = "Acc.rec(Eq.rec)";
   返 bytes.len(text); /* Eq.rec Acc.rec */
 }`;
parity('Acc.rec and Eq.rec inside a string and comments',quietPrelude,integer(15));
assert.deepEqual(auditNames(baseline.mod,quietPrelude),['main'],'string and comment mentions add no declarations');
const accProgram='fn main(){return Acc.rec(lam(n:i64,go:Closure){return if(eq(n,0),0,add(1,go(sub(n,1))));},42);}';
parity('Acc.rec identifier nested in groups',accProgram,integer(42));
{
 const names=auditNames(baseline.mod,accProgram);
 assert.ok(names.includes('Acc.rec'),'an Acc.rec identifier declares the recursive prelude');
 assert.ok(!names.includes('Eq.rec'),'Eq.rec is never declared as text');
}
console.log('PASS lexical prelude: identifiers declare Acc.rec, strings and comments declare nothing');

parity('first-class Eq.rec and zero-argument saturation',`
 函 main() -> i64 {
   令 same = Eq.rec;
   令 later = Eq.rec();
   返 add(same(40),later(2));
 }`,integer(42));
// Stage 0 still appends the source prelude fn Eq.rec(value:i64) -> i64, which
// shadows its polymorphic Eq.rec rule. Until that changes it rejects these
// programs with E-TYPE:MISMATCH; once it accepts them, outputs must agree.
function stage2Polymorphic(name,program,samples){
 const self=compile(baseline.mod,program,'文 '+name);
 for(const [op,input,expected] of samples)assert.deepEqual(invoke(self.mod,op,input),expected,name+' Stage 2 output');
 const reference=invoke(rust,1,program);
 if(reference[0]===0){
  const mod=verified(reference,'Rust '+name);
  for(const [op,input] of samples)assert.deepEqual(invoke(self.mod,op,input),invoke(mod,op,input),name+' Stage 2 / Stage 0 parity');
  console.log('PASS parity: '+name+' ('+samples.length+' inputs)');
 }else{
  assert.equal(JSON.parse(utf8.decode(reference)).error?.code,'E-TYPE:MISMATCH',name+' Stage 0 reply');
  console.log('PASS Stage 2: '+name+' ('+samples.length+' inputs); Stage 0 rejects it under its Eq.rec(value:i64) prelude');
 }
}
stage2Polymorphic('polymorphic Eq.rec on Bytes, an ADT and a closure',`
 型 Term { None; One(n:i64); Pair(a:i64,b:i64); }
 函 main(op:i32,ptr:i32,len:i32) -> Bytes {
   令 word = Eq.rec(bytes.from_buffer(ptr,len));
   令 term = Eq.rec(Pair(13,29));
   令 step = Eq.rec(函(x:i64) { 返 add(x,1); });
   令 sum = 配 term { Pair(a,b) => add(a,b); None => 0; One(n) => n; };
   返 bytes.concat(word,bytes.set(bytes.alloc(1),0,sub(step(sum),1)));
 }`,[[1,'ok',Buffer.from('ok*')],[2,'见道',Buffer.from('见道*')]]);
for(const [label,program] of [
 ['Eq.rec','fn main() -> i64 {return Eq.rec(taint(9,42));}'],
 ['promote','fn main() -> i64 {return promote(taint(9,42));}']
]){
 parity(label+' of a tainted word',program,integer(42));
 const audit=json(baseline.mod,2,program);
 assert.deepEqual(audit.functions.find(f=>f.name===audit.entry).anf_eff,{stratum:'S2',offers:[9],eff_vars:[]},label+' keeps its argument offers');
}
for(const [label,invalid,code] of [
 ['Eq.rec with two arguments','fn main(){return Eq.rec(1,2);}','E-ARITY'],
 ['promote with two arguments','fn main(){return promote(1,2);}','E-ARITY'],
 ['declared Eq.rec','fn Eq.rec(x:i64) -> i64 {return x;} fn main(){return 1;}','E-NAME:DUPLICATE']
]){
 for(const mod of [rust,baseline.mod])assert.equal(json(mod,1,invalid).error?.code,code,label);
}
console.log('PASS Eq.rec: argument type and offers kept, first-class i64 closure, arity and name checks');

parity('promote keeps a depth-30 shared DAG',`
 型 Tree { Leaf; Node(l:Tree,r:Tree); }
 函 grow(n:i64,t:Tree) -> Tree { 返 若(eq(n,0),t,grow(sub(n,1),Node(t,t))); }
 函 depth(t:Tree) -> i64 { 返 配 t { Leaf => 0; Node(l,r) => add(1,depth(r)); }; }
 函 main() -> i64 { 返 add(depth(promote(grow(30,Leaf))),12); }`,integer(42));
{
 // The 文 Result arena lies below its 16 MiB Scratch base; Leaf is static data.
 const program=`
 型 Tree { Leaf; Node(l:Tree,r:Tree); }
 函 grow(n:i64,t:Tree) -> Tree { 返 若(eq(n,0),t,grow(sub(n,1),Node(t,t))); }
 函 main() -> Tree { 返 promote(grow(30,Leaf)); }`;
 const e=new WebAssembly.Instance(compile(baseline.mod,program,'文 promoted DAG').mod).exports;
 const start=performance.now();
 const root=Number(e.run());
 assert.ok(performance.now()-start<5000,'promotion is linear in distinct nodes');
 const view=new DataView(e.memory.buffer);
 const seen=new Set(),todo=[root];
 while(todo.length){
  const p=todo.pop();
  if(seen.has(p))continue;
  seen.add(p);
  const tag=view.getUint32(p,true);
  if(tag===1){
   assert.ok(p<16*1024*1024,'promoted node lies in Result');
   const left=Number(view.getBigUint64(p+8,true)),right=Number(view.getBigUint64(p+16,true));
   assert.equal(left,right,'both edges reach one shared child');
   todo.push(left);
  }else assert.equal(tag,0);
 }
 assert.equal(seen.size,31);
 assert.ok(e.memory.buffer.byteLength<24*1024*1024);
}
parity('promote copies Scratch bytes into Result',`
 函 main() -> i64 {
   令 b = bytes.set(bytes.alloc(2),0,7);
   令 c = promote(b);
   令 m = bytes.set(b,0,9);
   返 add(mul(bytes.get(c,0),100),bytes.get(m,0));
 }`,integer(709));
parity('promote copies an ADT and the Bytes it holds',`
 型 Box { Hold(b:Bytes,n:i64); }
 函 main() -> i64 {
   令 b = bytes.set(bytes.alloc(1),0,5);
   令 h = promote(Hold(b,37));
   令 m = bytes.set(b,0,99);
   返 配 h { Hold(x,n) => add(add(bytes.get(x,0),n),sub(bytes.get(m,0),99)); };
 }`,integer(42));
parity('promoted Vec builder stays writable','fn main(){let v=promote(vec.new(0));let w=vec.push(v,42);return bytes.get(vec.bytes(w),0);}',integer(42));
console.log('PASS promote: shared DAG of 31 nodes in Result, Bytes, ADT and Vec copies independent of Scratch writes');

// Supply three independently printed representations from the live logical core.
// This small executable recognizes the three conjunction spellings, then checks
// the conjunction on every two-atom valuation of a one-state finite model.
const handler=await createHandler(name=>readFileSync(new URL(name+'.wasm',release)));
const {ok:surfaces}=await handler({tab:'surface',input:{...examples.surface,source:'P ∧ Q'}});
const spellings=[surfaces.math,surfaces.zh,surfaces.ascii];
assert.equal(new Set(spellings).size,3);
const conjunction=`
函 validOperator(token:Bytes) -> i64 {
  返 or(bytes.eq(token,字节 [47,92]),or(bytes.eq(token,"且"),bytes.eq(token,"∧")));
}
函 main(op:i32,ptr:i32,len:i32) -> i64 {
  令 text=bytes.from_buffer(ptr,len);
  令 token=bytes.slice(text,3,sub(len,6));
  返 若(validOperator(token),and(and(op,1),shr(op,1)),2);
}`;
const valuations=[];
for(const text of spellings){
 for(let valuation=0;valuation<4;valuation++)valuations.push([valuation,text,scalar(valuation===3?1:0)]);
}
valuations.push([3,'(P ? Q)',scalar(2)]);
parity('Tri-Surface conjunction over all finite valuations',conjunction,valuations);

// Exercise deployment as well as selection. The UI and these calls share the
// same worker entry point and read the same validated dist binaries.
await import('../web/copy_wasm.mjs');
const dist=new URL('../web/dist/',import.meta.url);
const manifest=JSON.parse(readFileSync(new URL('manifest.json',dist)));
assert.equal(manifest['wen-stage2'].sha256,baseline.hash);
const deployed=await createHandler(name=>readFileSync(new URL(name+'.wasm',dist)));
for(const compiler of ['stage0','stage2']){
 const meta=await deployed({tab:'metadata',compiler});
 assert.deepEqual(meta,compiler==='stage0'?json(rust,4):baseMeta);
 const r=await deployed({tab:'stage0',compiler,input:stageExamples['Finite closure check']});
 assert.equal(r.compiler,compiler);
 assert.equal(r.result,'2');
 assert.equal(r.imports,0);
 assert.ok(r.valid);
 assert.ok(r.audit.functions.some(f=>f.name===r.audit.entry));
}
console.log('PASS copied Stage 0 and Stage 2 worker selector, finite closure result 2');
console.log('PASS Phase 4B bootstrap, mutation and functional parity');
