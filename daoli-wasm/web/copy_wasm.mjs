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
await copy('wen-stage2',new URL('../target/phase4b/',import.meta.url),true);
await copyJson(new URL('../../spec/dist/hover_docs.json',import.meta.url),'hover_docs.json',false);
await copyJson(new URL('../../spec/kernel_packages.json',import.meta.url),'kernel_packages.json',false);
await copyJson(new URL('../../experiments/wall3-fixed-point/lean-dcert-census.json',import.meta.url),'lean-dcert-census.json',true);
await writeFile(new URL('manifest.json',dist),JSON.stringify(manifest,null,2)+'\n');
