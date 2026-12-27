import {mkdir,readFile,readdir,writeFile,rm} from 'node:fs/promises';
import {createHash} from 'node:crypto';
import {basename} from 'node:path';
import {pathToFileURL} from 'node:url';
import {scanZeroFloatWasm} from '../runtime/daoli_host.mjs';

const args=process.argv.slice(2);
let strict=false;
let dist=new URL('./dist/',import.meta.url);
let release=new URL('../target/wasm32-unknown-unknown/release/',import.meta.url);
let specDir=new URL('../spec/',import.meta.url);
function dirUrl(p){return pathToFileURL(p.endsWith('/')?p:p+'/');}
for(let i=0;i<args.length;i++){
 if(args[i]==='--strict')strict=true;
 else if(args[i]==='--dist-dir'&&i+1<args.length)dist=dirUrl(args[++i]);
 else if(args[i]==='--release-dir'&&i+1<args.length)release=dirUrl(args[++i]);
 else if(args[i]==='--spec-dir'&&i+1<args.length)specDir=dirUrl(args[++i]);
 else throw new Error('Unexpected argument: '+args[i]);
}
const manifest={};
await mkdir(dist,{recursive:true});

function sha256Hex(bytes){
 return createHash('sha256').update(bytes).digest('hex');
}

function validateZeroImportZeroFloat(bytes,filename){
 if(!WebAssembly.validate(bytes)||WebAssembly.Module.imports(new WebAssembly.Module(bytes)).length){
  throw new Error(filename+' must be valid WASM with zero imports');
 }
 scanZeroFloatWasm(bytes,filename);
}

async function loadVerifiedManifests(){
 const byFilename=new Map();
 let entries=[];
 try{entries=await readdir(specDir,{withFileTypes:true});}
 catch(err){if(err.code==='ENOENT')return byFilename;throw err;}
 for(const entry of entries){
  if(!entry.isFile()||!entry.name.startsWith('verified_')||!entry.name.endsWith('_wasm_manifest.json'))continue;
  const text=await readFile(new URL(entry.name,specDir),'utf8');
  const parsed=JSON.parse(text);
  const rel=typeof parsed.dist_relpath==='string'?parsed.dist_relpath:'';
  const fname=rel?basename(rel):(typeof parsed.module_name==='string'?parsed.module_name+'.wasm':'');
  if(fname)byFilename.set(fname,{manifestFile:entry.name,data:parsed});
 }
 return byFilename;
}

async function copy(name,dir,optional=false,preserveExistingOnMissing=false){
 const filename=name+'.wasm';
 let bytes;
 try{bytes=await readFile(new URL(filename,dir));}
 catch(error){
  if(optional&&error.code==='ENOENT'){
   const dstUrl=new URL(filename,dist);
   if(preserveExistingOnMissing){
    if(strict){
     throw new Error('STRICT: '+filename+' missing from release target ('+dir.pathname+')');
    }
    try{
     const existing=await readFile(dstUrl);
     validateZeroImportZeroFloat(existing,filename);
     manifest[name]={bytes:existing.length,sha256:sha256Hex(existing)};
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
 manifest[name]={bytes:bytes.length,sha256:sha256Hex(bytes)};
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
const verifiedManifests=await loadVerifiedManifests();
for(const entry of await readdir(dist,{withFileTypes:true})){
 if(!(entry.isFile()||entry.isSymbolicLink())||!entry.name.startsWith('daoli_verified_')||!entry.name.endsWith('.wasm'))continue;
 const existing=await readFile(new URL(entry.name,dist));
 validateZeroImportZeroFloat(existing,entry.name);
 const digest=sha256Hex(existing);
 const pinned=verifiedManifests.get(entry.name);
 const modName=entry.name.slice(0,-5);
 if(pinned){
  const expectedBytes=pinned.data.bytes;
  const expectedSha=pinned.data.sha256;
  if(existing.length!==expectedBytes||digest!==expectedSha){
   throw new Error(entry.name+' in dist/ does not match '+pinned.manifestFile+' (bytes '+existing.length+' vs '+expectedBytes+', sha256 '+digest+' vs '+expectedSha+')');
  }
  const rec={bytes:existing.length,sha256:digest};
  if(typeof pinned.data.lean_module==='string')rec.lean_module=pinned.data.lean_module;
  if(typeof pinned.data.lean_source_sha256==='string')rec.lean_source_sha256=pinned.data.lean_source_sha256;
  manifest[pinned.data.module_name||modName]=rec;
  console.log('preserved verified wasm: '+entry.name+' ('+existing.length+' bytes, verified against '+pinned.manifestFile+')');
 }else if(strict){
  throw new Error('STRICT: '+entry.name+' in dist/ has no matching verified_*_wasm_manifest.json in spec dir');
 }else{
  manifest[modName]={bytes:existing.length,sha256:digest};
  console.warn('WARN: preserved unmanifested '+entry.name+' ('+existing.length+' bytes; validated zero-import/zero-float)');
 }
}
await writeFile(new URL('manifest.json',dist),JSON.stringify(manifest,null,2)+'\n');
// Remove any stale .wasm artifacts in dist/ that are not in the active manifest
// (prevents local accumulation of orphan binaries from archived crates), while
// preserving validated Lean-emitted `daoli_verified_*.wasm` modules.
const activeWasm=new Set(Object.keys(manifest).map((name)=>name+'.wasm'));
for(const entry of await readdir(dist,{withFileTypes:true})){
 if((entry.isFile()||entry.isSymbolicLink())&&entry.name.endsWith('.wasm')&&!activeWasm.has(entry.name)&&!entry.name.startsWith('daoli_verified_')){
  await rm(new URL(entry.name,dist),{force:true});
  console.log('removed stale wasm: '+entry.name);
 }
}
