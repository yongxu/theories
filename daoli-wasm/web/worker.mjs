// Shared browser/Node handler. Every computation uses the live independent WASM modules.
const utf8=new TextEncoder(),decoder=new TextDecoder('utf-8',{fatal:true});
export async function instantiateBufferModule(bytes) {
 const mod=await WebAssembly.compile(bytes);
 if(WebAssembly.Module.imports(mod).length)throw new Error('WASM imports forbidden');
 const e=(await WebAssembly.instantiate(mod)).exports;
 return (op,input)=>{
  e.daoli_reset();
  const b=input instanceof Uint8Array?input:utf8.encode(typeof input==='string'?input:JSON.stringify(input));
  const ptr=e.daoli_alloc(b.length)>>>0;
  new Uint8Array(e.memory.buffer,ptr,b.length).set(b);
  const out=BigInt.asUintN(64,e.daoli_invoke(op,ptr,b.length));
  return new Uint8Array(e.memory.buffer,Number(out>>32n),Number(out&0xffffffffn)).slice();
 };
}
export async function createHandler(readBytes=async name=>{const r=await fetch(new URL(`./dist/${name}.wasm`,import.meta.url));if(!r.ok)throw new Error(`Missing ${name}.wasm. Run web/copy_wasm.mjs first.`);return new Uint8Array(await r.arrayBuffer());}){
 const load=async name=>instantiateBufferModule(await readBytes(name));
 const [core,kernel,stage0]=await Promise.all(['daoli_core_wasm','daoli_kernel_wasm','daoli_stage0_wasm'].map(load));
 let stage2;
 async function selectCompiler(compiler){
  if(compiler==='stage0')return stage0;
  if(compiler==='stage2')return stage2??=load('wen-stage2');
  throw new Error('Unknown compiler: '+compiler);
 }
 const json=(f,op,v)=>JSON.parse(decoder.decode(f(op,v)));
 function verify(certificate,goal){const b=new Uint8Array(24+certificate.length+goal.length),dv=new DataView(b.buffer);dv.setUint32(16,certificate.length,true);b.set(certificate,20);dv.setUint32(20+certificate.length,goal.length,true);b.set(goal,24+certificate.length);return json(kernel,1,b);}
 return async function handle({tab,input,profile='mvp',compiler='stage0',execute=true,runtimeInput=[],op=0}){
  switch(tab){
   case 'surface':return json(core,1,input);
   case 'referee':{
    const certificate=json(core,6,input.model??input);if(certificate.error)return certificate;
    const result={...certificate,kernel:verify(certificate.certificate,certificate.goal)};
    if(input.audit)result.audit=json(core,3,input.audit);
    if(input.targetB)result.targetB=json(core,2,input.targetB);
    return result;
   }
   case 'audit':return json(core,3,input);
   case 'monitor':return json(core,4,input);
   case 'stage0':{
    const stage=await selectCompiler(compiler);
    if(!['mvp','tail-call'].includes(profile))throw new Error('Unknown compiler profile');
    const source=typeof input==='string'?input:JSON.stringify(input);
    const audit=json(stage,compiler==='stage2'?2:3,source);if(audit.error)return audit;
    const bytes=stage(profile==='tail-call'?(compiler==='stage2'?4:2):1,source);if(bytes[0]!==0)return JSON.parse(decoder.decode(bytes));
    if(!WebAssembly.validate(bytes))throw new Error('Generated WASM validation failed');
    const mod=await WebAssembly.compile(bytes);const imports=WebAssembly.Module.imports(mod);if(imports.length)throw new Error('Generated module has imports');
    const result={compiler,profile,byteLength:bytes.length,imports:0,valid:true,audit,wasm:bytes};
    if(execute){const e=(await WebAssembly.instantiate(mod)).exports;const data=typeof runtimeInput==='string'?utf8.encode(runtimeInput):new Uint8Array(runtimeInput);const ptr=e.daoli_alloc(data.length)>>>0;new Uint8Array(e.memory.buffer,ptr,data.length).set(data);const out=BigInt.asUintN(64,e.daoli_invoke(op,ptr,data.length));const b=new Uint8Array(e.memory.buffer,Number(out>>32n),Number(out&0xffffffffn)).slice();
     result.resultBytes=[...b];const type=audit.functions.find(f=>f.name===audit.entry)?.result_type;if(b.length===8&&type!=='Bytes'&&type!=='Nat'){result.result=new DataView(b.buffer).getBigInt64(0,true).toString();}else{try{result.result=decoder.decode(b);}catch{result.result=`${b.length} binary bytes`;}}}
    return result;
   }
   case 'metadata':return json(await selectCompiler(compiler),compiler==='stage2'?3:4,'');
   default:throw new Error('Unknown playground tab');
  }
 };
}
if(typeof self!=='undefined'&&typeof self.postMessage==='function'&&typeof document==='undefined'){
 const ready=createHandler();self.onmessage=async({data})=>{try{const handle=await ready;self.postMessage({id:data.id,ok:true,result:await handle(data)});}catch(error){self.postMessage({id:data.id,ok:false,error:String(error.message??error)});}};
}
