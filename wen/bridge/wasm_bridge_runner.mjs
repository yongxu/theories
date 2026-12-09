// Single-shot compatibility CLI runner delegating to the shared zero-npm runtime (`daoli_host.mjs`).
import { readFileSync } from 'node:fs';
import { createDaoliHost, createNodeModuleLoader, decodeBase64 } from '../runtime/daoli_host.mjs';

try {
  if (Number(process.versions.node.split('.')[0]) < 23) {
    throw new Error('The WASM backend requires Node 23.');
  }
  const { module, op, data } = JSON.parse(readFileSync(0, 'utf8'));
  const host = createDaoliHost({ loadModule: await createNodeModuleLoader() });
  const res = await host.handleRequest({ action: 'invoke', module, op, data });
  if (!res.ok) {
    throw new Error(res.error?.message || 'WASM invocation failed');
  }
  const raw = decodeBase64(res.result_b64);
  if (res.kind === 'compiled_wasm') {
    process.stdout.write(JSON.stringify({ wasm: res.result_b64 }));
  } else if (res.kind === 'dcert') {
    process.stdout.write(JSON.stringify({ ok: true, dcert_b64: res.result_b64 }));
  } else {
    process.stdout.write(raw);
  }
} catch (error) {
  console.error(error.message);
  process.exitCode = 1;
}
