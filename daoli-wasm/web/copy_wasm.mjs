import {mkdir,readFile,writeFile,rm} from 'node:fs/promises';
import {createHash} from 'node:crypto';

const dist=new URL('./dist/',import.meta.url);
const release=new URL('../target/wasm32-unknown-unknown/release/',import.meta.url);
const manifest={};
await mkdir(dist,{recursive:true});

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
 if(!WebAssembly.validate(bytes)||WebAssembly.Module.imports(new WebAssembly.Module(bytes)).length){
  throw new Error(filename+' must be valid WASM with zero imports');
 }
 await writeFile(new URL(filename,dist),bytes);
 manifest[name]={bytes:bytes.length,sha256:createHash('sha256').update(bytes).digest('hex')};
 console.log(filename+': '+bytes.length+' bytes');
}
for(const name of ['daoli_core_wasm','daoli_kernel_wasm','daoli_stage0_wasm','daoli_elab_wasm','daoli_smt_wasm','daoli_cgg_wasm'])await copy(name,release,name==='daoli_cgg_wasm');
await copy('wen-stage2',new URL('../target/phase4b/',import.meta.url),true);
await writeFile(new URL('manifest.json',dist),JSON.stringify(manifest,null,2)+'\n');
