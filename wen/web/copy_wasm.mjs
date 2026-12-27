import {mkdir,readFile,readdir,writeFile,rm} from 'node:fs/promises';
import {createHash} from 'node:crypto';
import {scanZeroFloatWasm} from '../runtime/daoli_host.mjs';

const dist=new URL('./dist/',import.meta.url);
const release=new URL('../target/wasm32-unknown-unknown/release/',import.meta.url);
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

for(const name of ['daoli_seed_wasm','daoli_verdict_wasm'])await copy(name,release,false);
await copy('daoli_wen_native_wasm',release,true,true);
await copy('daoli_kernel_v2_wasm',release,true,true);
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
// Remove any stale .wasm artifacts in dist/ that are not in the active manifest
// (prevents local accumulation of orphan binaries from archived crates), while
// preserving Lean-emitted `daoli_verified_*.wasm` modules.
const activeWasm=new Set(Object.keys(manifest).map((name)=>name+'.wasm'));
for(const entry of await readdir(dist,{withFileTypes:true})){
 if((entry.isFile()||entry.isSymbolicLink())&&entry.name.endsWith('.wasm')&&!activeWasm.has(entry.name)&&!entry.name.startsWith('daoli_verified_')){
  await rm(new URL(entry.name,dist),{force:true});
  console.log('removed stale wasm: '+entry.name);
 }
}
