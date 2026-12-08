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

async function copy(name,dir,optional=false){
 const filename=name+'.wasm';
 let bytes;
 try{bytes=await readFile(new URL(filename,dir));}
 catch(error){
  if(optional&&error.code==='ENOENT'){
   await rm(new URL(filename,dist),{force:true});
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
  new URL('../wen-kernel/wen-kernel.wasm',import.meta.url),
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
  const {bundle}=await import('../wen-kernel/bundle.mjs');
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

async function copyJson(srcUrl,dstName,optional=false){
 let text;
 try{text=await readFile(srcUrl,'utf8');}
 catch(error){
  if(optional&&error.code==='ENOENT'){
   await rm(new URL(dstName,dist),{force:true});
   return;
  }
  throw error;
 }
 JSON.parse(text);
 await writeFile(new URL(dstName,dist),text);
 console.log(dstName+': '+Buffer.byteLength(text,'utf8')+' bytes');
}

for(const name of ['daoli_core_wasm','daoli_kernel_wasm','daoli_stage0_wasm','daoli_elab_wasm','daoli_smt_wasm','daoli_cgg_wasm'])await copy(name,release,false);
await copy('wen-stage2',phase4b,true);
await copyWenKernel();
await copyJson(new URL('../../spec/dist/hover_docs.json',import.meta.url),'hover_docs.json',false);
await copyJson(new URL('../../spec/kernel_packages.json',import.meta.url),'kernel_packages.json',false);
await copyJson(new URL('../../experiments/wall3-fixed-point/lean-dcert-census.json',import.meta.url),'lean-dcert-census.json',true);
await writeFile(new URL('manifest.json',dist),JSON.stringify(manifest,null,2)+'\n');
