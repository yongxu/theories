// One request per process. Binary payloads (including UTF-8 JSON) cross stdin as base64.
import { readFileSync } from 'node:fs';
import { instantiateBufferModule } from '../web/worker.mjs';

const release = '../target/wasm32-unknown-unknown/release/';
const modules = new Map([
  ['core', release + 'daoli_core_wasm.wasm'],
  ['kernel', release + 'daoli_kernel_wasm.wasm'],
  ['stage0', release + 'daoli_stage0_wasm.wasm'],
  ['stage2', '../target/phase4b/wen-stage2.wasm'],
]);

try {
  if (process.versions.node.split('.')[0] !== '23') throw new Error('The WASM backend requires Node 23.');
  const { module, op, data } = JSON.parse(readFileSync(0, 'utf8'));
  if (!modules.has(module)) throw new Error('Unknown WASM module');
  const invoke = await instantiateBufferModule(readFileSync(new URL(modules.get(module), import.meta.url)));
  const result = invoke(op, Buffer.from(data, 'base64'));
  if (!result.length) throw new Error('Empty WASM response');
  if ((module === 'stage0' || module === 'stage2') && result[0] === 0) {
    const compiled = new WebAssembly.Module(result);
    if (WebAssembly.Module.imports(compiled).length) throw new Error('Compiled program has imports');
    process.stdout.write(JSON.stringify({ wasm: Buffer.from(result).toString('base64') }));
  } else {
    process.stdout.write(result);
  }
} catch (error) {
  console.error(error.message);
  process.exitCode = 1;
}
