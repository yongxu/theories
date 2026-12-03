import {mkdir,copyFile,readFile,writeFile} from 'node:fs/promises';
import {createHash} from 'node:crypto';
const dist=new URL('./dist/',import.meta.url);await mkdir(dist,{recursive:true});const manifest={};
for(const name of ['daoli_core_wasm','daoli_kernel_wasm','daoli_stage0_wasm']){const source=new URL(`../target/wasm32-unknown-unknown/release/${name}.wasm`,import.meta.url);const bytes=await readFile(source);if(!WebAssembly.validate(bytes)||WebAssembly.Module.imports(new WebAssembly.Module(bytes)).length)throw new Error(`${name}: invalid or imported module`);await copyFile(source,new URL(`${name}.wasm`,dist));manifest[name]={bytes:bytes.length,sha256:createHash('sha256').update(bytes).digest('hex')};console.log(`${name}.wasm: ${bytes.length} bytes`);}
await writeFile(new URL('manifest.json',dist),JSON.stringify(manifest,null,2)+'\n');
