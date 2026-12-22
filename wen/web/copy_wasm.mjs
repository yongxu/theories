import {mkdir,readFile,writeFile,rm} from 'node:fs/promises';
import {createHash} from 'node:crypto';
import {instantiateBufferModule,scanZeroFloatWasm} from '../runtime/daoli_host.mjs';

const dist=new URL('./dist/',import.meta.url);
const release=new URL('../target/wasm32-unknown-unknown/release/',import.meta.url);
const phase4b=new URL('../target/phase4b/',import.meta.url);
const manifest={};
await mkdir(dist,{recursive:true});

function validateZeroImportZeroFloat(bytes,filename){
 if(!WebAssembly.validate(bytes)||WebAssembly.Module.imports(new WebAssembly.Module(bytes)).length){
  throw new Error(filename+' must be valid WASM with zero imports');
 }
 scanZeroFloatWasm(bytes,filename);
}

async function copy(name,dir,optional=false,preserveExistingOnMissing=false){
 const filename=name+'.wasm';
 let bytes;
 try{bytes=await readFile(new URL(filename,dir));}
 catch(error){
  if(optional&&error.code==='ENOENT'){
   const dstUrl=new URL(filename,dist);
   if(preserveExistingOnMissing){
    try{
     const existing=await readFile(dstUrl);
     validateZeroImportZeroFloat(existing,filename);
     manifest[name]={bytes:existing.length,sha256:createHash('sha256').update(existing).digest('hex')};
     console.warn('WARN: '+filename+' not built in release target; preserving existing wen/web/dist/'+filename+' ('+existing.length+' bytes)');
     return;
    }catch(dstErr){
     if(dstErr.code!=='ENOENT')throw dstErr;
    }
    console.warn('WARN: '+filename+' not built in release target and absent from wen/web/dist/ (build with: cargo build --manifest-path wen/Cargo.toml --release --target wasm32-unknown-unknown -p '+name.replace(/_/g,'-')+')');
    return;
   }
   await rm(dstUrl,{force:true});
   return;
  }
  throw error;
 }
 validateZeroImportZeroFloat(bytes,filename);
 await writeFile(new URL(filename,dist),bytes);
 manifest[name]={bytes:bytes.length,sha256:createHash('sha256').update(bytes).digest('hex')};
 console.log(filename+': '+bytes.length+' bytes');
}

async function copyWenKernel(){
 const filename='wen-kernel.wasm';
 const candidates=[
  new URL('wen-kernel.wasm',phase4b),
  new URL('../history/wen3-archive/wen-kernel/wen-kernel.wasm',import.meta.url),
 ];
 let bytes=null;
 for(const url of candidates){
  try{
   bytes=new Uint8Array(await readFile(url));
   break;
  }catch(error){
   if(error.code!=='ENOENT')throw error;
  }
 }
 if(!bytes){
  const {bundle}=await import('../history/wen3-archive/wen-kernel/bundle.mjs');
  const source=bundle();
  let compilerBytes=null;
  for(const cUrl of [new URL('wen-stage2.wasm',dist),new URL('daoli_stage0_wasm.wasm',dist)]){
   try{
    compilerBytes=new Uint8Array(await readFile(cUrl));
    break;
   }catch(error){
    if(error.code!=='ENOENT')throw error;
   }
  }
  if(!compilerBytes){
   throw new Error('Missing wen-kernel.wasm and no stage2/stage0 compiler available to build it');
  }
  const compile=await instantiateBufferModule(compilerBytes,{label:'wen-kernel-compiler',strictExports:false});
  const compiled=compile(1,source);
  if(!compiled.length||compiled[0]!==0){
   throw new Error('Failed to compile wen-kernel.wasm: '+new TextDecoder().decode(compiled).slice(0,256));
  }
  bytes=compiled;
 }
 validateZeroImportZeroFloat(bytes,filename);
 await writeFile(new URL(filename,dist),bytes);
 manifest['wen-kernel']={bytes:bytes.length,sha256:createHash('sha256').update(bytes).digest('hex')};
 console.log(filename+': '+bytes.length+' bytes');
}

async function copyJsonFirst(srcUrls,dstName,optional=false){
 let text=null;
 for(const srcUrl of srcUrls){
  try{text=await readFile(srcUrl,'utf8');break;}
  catch(error){if(error.code!=='ENOENT')throw error;}
 }
 if(text===null){
  if(optional){
   await rm(new URL(dstName,dist),{force:true});
   return;
  }
  throw new Error('Missing required spec JSON '+dstName+' (tried: '+srcUrls.map((u)=>u.pathname).join(', ')+')');
 }
 JSON.parse(text);
 await writeFile(new URL(dstName,dist),text);
 console.log(dstName+': '+Buffer.byteLength(text,'utf8')+' bytes');
}

async function copyWenSitop(){
 const filename='wen-sitop.wasm';
 const candidates=[
  new URL('wen-sitop.wasm',phase4b),
  new URL('../history/wen3-archive/wen-sitop/wen-sitop.wasm',import.meta.url),
 ];
 let bytes=null;
 for(const url of candidates){
  try{
   bytes=new Uint8Array(await readFile(url));
   break;
  }catch(error){
   if(error.code!=='ENOENT')throw error;
  }
 }
 if(!bytes){
  let sitopBundle=null;
  try{
   const mod=await import('../history/wen3-archive/wen-sitop/bundle.mjs');
   if(typeof mod.bundle==='function')sitopBundle=mod.bundle();
  }catch(error){
   if(error.code!=='ERR_MODULE_NOT_FOUND'&&error.code!=='ENOENT')throw error;
  }
  if(sitopBundle){
   let compilerBytes=null;
   for(const cUrl of [new URL('wen-stage2.wasm',dist),new URL('daoli_stage0_wasm.wasm',dist)]){
    try{compilerBytes=new Uint8Array(await readFile(cUrl));break;}
    catch(error){if(error.code!=='ENOENT')throw error;}
   }
   if(compilerBytes){
    const compile=await instantiateBufferModule(compilerBytes,{label:'wen-sitop-compiler',strictExports:false});
    const compiled=compile(1,sitopBundle);
    if(!compiled.length||compiled[0]!==0){
     throw new Error('Failed to compile wen-sitop.wasm: '+new TextDecoder().decode(compiled).slice(0,256));
    }
    bytes=compiled;
   }
  }
 }
 if(!bytes){
  await rm(new URL(filename,dist),{force:true});
  return;
 }
 validateZeroImportZeroFloat(bytes,filename);
 await writeFile(new URL(filename,dist),bytes);
 manifest['wen-sitop']={bytes:bytes.length,sha256:createHash('sha256').update(bytes).digest('hex')};
 console.log(filename+': '+bytes.length+' bytes');
}

async function emitSelfProofAssets(){
 const {bundle}=await import('../history/wen3-archive/wen-compiler/bundle.mjs');
 const compilerSource=bundle();
 let wenSitopSource=null;
 try{
  const sitopMod=await import('../history/wen3-archive/wen-sitop/bundle.mjs');
  if(typeof sitopMod.bundle==='function')wenSitopSource=sitopMod.bundle();
 }catch(error){
  if(error.code!=='ERR_MODULE_NOT_FOUND'&&error.code!=='ENOENT')throw error;
 }
 const payload=JSON.stringify({
  schema:'wen-self-proof-assets-v1',
  compiler_source:compilerSource,
  compiler_source_bytes:Buffer.byteLength(compilerSource,'utf8'),
  ...(wenSitopSource?{wen_sitop_source:wenSitopSource,wen_sitop_source_bytes:Buffer.byteLength(wenSitopSource,'utf8')}:{}),
 });
 await writeFile(new URL('self_proof_assets.json',dist),payload+'\n');
 console.log('self_proof_assets.json: '+Buffer.byteLength(payload,'utf8')+' bytes');
}

const FROZEN_KERNEL_BYTES=178251;
const FROZEN_KERNEL_SHA256='18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9';
async function preserveOrCopyKernel(){
 const dstUrl=new URL('daoli_kernel_wasm.wasm',dist);
 try{
  const existing=await readFile(dstUrl);
  const sha=createHash('sha256').update(existing).digest('hex');
  if(existing.length===FROZEN_KERNEL_BYTES&&sha===FROZEN_KERNEL_SHA256){
   validateZeroImportZeroFloat(existing,'daoli_kernel_wasm.wasm');
   manifest['daoli_kernel_wasm']={bytes:existing.length,sha256:sha};
   console.log('daoli_kernel_wasm.wasm: '+existing.length+' bytes (preserved frozen)');
   return;
  }
 }catch(error){if(error.code!=='ENOENT')throw error;}
 await copy('daoli_kernel_wasm',release,false);
}
for(const name of ['daoli_core_wasm','daoli_stage0_wasm','daoli_elab_wasm','daoli_smt_wasm','daoli_cgg_wasm','daoli_seed_wasm','daoli_verdict_wasm'])await copy(name,release,false);
await copy('daoli_wen_native_wasm',release,true,true);
await preserveOrCopyKernel();
await copy('wen-stage2',phase4b,true);
await copyWenKernel();
await copyWenSitop();
await emitSelfProofAssets();
await copyJsonFirst([
 new URL('../spec/dist/hover_docs.json',import.meta.url),
 new URL('../../spec/dist/hover_docs.json',import.meta.url),
],'hover_docs.json',false);
await copyJsonFirst([
 new URL('../spec/kernel_packages.json',import.meta.url),
 new URL('../../spec/kernel_packages.json',import.meta.url),
],'kernel_packages.json',false);
await copyJsonFirst([
 new URL('../../empirical/wall3-fixed-point/lean-dcert-census.json',import.meta.url),
 new URL('../../experiments/wall3-fixed-point/lean-dcert-census.json',import.meta.url),
],'lean-dcert-census.json',true);
for(const specFile of ['wenli_sitop_v1.json','wen_op_v0.json','parent_laws_v1.json','wenli_sitop_golden_v1.json']){
 await copyJsonFirst([
  new URL('../spec/'+specFile,import.meta.url),
  new URL('../../spec/'+specFile,import.meta.url),
 ],specFile,true);
}
await writeFile(new URL('manifest.json',dist),JSON.stringify(manifest,null,2)+'\n');
