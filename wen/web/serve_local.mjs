import {createServer} from 'node:http';
import {readFile,realpath} from 'node:fs/promises';
import {fileURLToPath} from 'node:url';
import path from 'node:path';
const root=await realpath(fileURLToPath(new URL('./',import.meta.url)));const port=Number(process.env.PORT??8787);
const allowedExternal=new Map([
  ['/runtime/daoli_host.mjs',await realpath(path.join(root,'../runtime/daoli_host.mjs'))],
  ['/spec/kangxi_214_operators.json',await realpath(path.join(root,'../spec/kangxi_214_operators.json'))],
  ['/spec/slot_fiber_atlas.json',await realpath(path.join(root,'../spec/slot_fiber_atlas.json'))],
  ['/spec/compound_dynamics_v1.json',await realpath(path.join(root,'../spec/compound_dynamics_v1.json'))],
  ['/spec/statement_fidelity_ledger.json',await realpath(path.join(root,'../spec/statement_fidelity_ledger.json'))],
  ['/canon/06_shengsheng_boundary.gwen',await realpath(path.join(root,'../examples/general/canon/06_shengsheng_boundary.gwen'))],
]);
// Archived: `wen_art` moved to wen/history/wen-skin-art-archive/ (refs/salvage/wen-skin-art-pre-archive-20261225).
// Set WEN_ART_WASM to serve a prebuilt copy from that salvage ref.
allowedExternal.set('/wen_art.wasm',process.env.WEN_ART_WASM ??
  path.resolve(root,'../target/wasm32-unknown-unknown/release/examples/wen_art.wasm'));
const types={'.html':'text/html; charset=utf-8','.css':'text/css; charset=utf-8','.mjs':'text/javascript; charset=utf-8','.json':'application/json; charset=utf-8','.wasm':'application/wasm'};
const server=createServer(async(req,res)=>{try{const pathname=decodeURIComponent(new URL(req.url,'http://localhost').pathname);const file=allowedExternal.get(pathname)??await realpath(path.join(root,pathname==='/'?'index.html':pathname));if(!allowedExternal.has(pathname)&&!file.startsWith(root+path.sep))throw new Error('outside root');const bytes=await readFile(file);res.writeHead(200,{'content-type':types[path.extname(file)]??'application/octet-stream','cache-control':'no-store','x-content-type-options':'nosniff','content-security-policy':"default-src 'self'; script-src 'self' 'wasm-unsafe-eval'; style-src 'self'; worker-src 'self'; connect-src 'self'; object-src 'none'; base-uri 'none'"});res.end(bytes);}catch{res.writeHead(404,{'content-type':'text/plain'});res.end('Not found');}});
server.on('error',error=>{console.error(`Local preview unavailable: ${error.code}: ${error.message}`);process.exitCode=1;});
server.listen(port,'127.0.0.1',()=>console.log(`Unified Workbench: http://127.0.0.1:${port}/workbench.html (legacy: http://127.0.0.1:${port}/index.html)`));
for(const sig of ['SIGINT','SIGTERM'])process.on(sig,()=>server.close());
