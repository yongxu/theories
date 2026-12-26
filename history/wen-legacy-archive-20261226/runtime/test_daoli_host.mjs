import assert from 'node:assert/strict';
import { execFileSync, spawn } from 'node:child_process';
import { readFileSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import {
  createDaoliHost,
  createNodeModuleLoader,
  decodeBase64,
  encodeBase64,
  instantiateBufferModule,
  validateContractModule,
} from './daoli_host.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const hostPath = path.join(__dirname, 'daoli_host.mjs');

// Helper: build minimal valid WASM binary from section entries `[id, payloadBytes[]]`.
function buildWasm(sections) {
  const uleb = (n) => {
    const out = [];
    let v = n >>> 0;
    do {
      let b = v & 0x7f;
      v >>>= 7;
      if (v !== 0) b |= 0x80;
      out.push(b);
    } while (v !== 0);
    return out;
  };
  const str = (s) => {
    const b = Array.from(new TextEncoder().encode(s));
    return [...uleb(b.length), ...b];
  };
  const bytes = [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
  for (const [id, payload] of sections) {
    bytes.push(id, ...uleb(payload.length), ...payload);
  }
  return { bytes: new Uint8Array(bytes), uleb, str };
}

function makeContractBody(extra = {}) {
  const uleb = (n) => {
    const out = [];
    let v = n >>> 0;
    do {
      let b = v & 0x7f;
      v >>>= 7;
      if (v !== 0) b |= 0x80;
      out.push(b);
    } while (v !== 0);
    return out;
  };
  const str = (s) => {
    const b = Array.from(new TextEncoder().encode(s));
    return [...uleb(b.length), ...b];
  };
  const types = [
    [0x60, 0x01, 0x7f, 0x01, 0x7f], // 0: (i32) -> i32 (alloc)
    [0x60, 0x00, 0x00], // 1: () -> () (reset)
    [0x60, 0x03, 0x7f, 0x7f, 0x7f, 0x01, 0x7e], // 2: (i32, i32, i32) -> i64 (invoke)
  ];
  if (extra.extraType) types.push(extra.extraType);

  const typeSec = [types.length, ...types.flat()];
  const fnSec = extra.extraType ? [4, 0, 1, 2, 3] : [3, 0, 1, 2];
  const memSec = [1, 0x00, 1];
  const exportEntries = extra.omitReset
    ? [
        [...str('memory'), 0x02, 0],
        [...str('daoli_alloc'), 0x00, 0],
        [...str('daoli_invoke'), 0x00, 2],
      ]
    : [
        [...str('memory'), 0x02, 0],
        [...str('daoli_alloc'), 0x00, 0],
        [...str('daoli_reset'), 0x00, 1],
        [...str('daoli_invoke'), 0x00, 2],
      ];
  const expSec = [exportEntries.length, ...exportEntries.flat()];

  const fn0 = [0x00, 0x41, 0x00, 0x0b]; // local 0 groups, i32.const 0, end
  const fn1 = [0x00, 0x0b]; // empty
  const fn2 = extra.invokeBody ?? [0x00, 0x42, 0x00, 0x0b]; // i64.const 0, end
  const bodies = [fn0, fn1, fn2];
  if (extra.extraBody) bodies.push(extra.extraBody);
  const codeSec = [bodies.length, ...bodies.flatMap((b) => [...uleb(b.length), ...b])];

  const sections = [
    [1, typeSec],
  ];
  if (extra.importSec) sections.push([2, extra.importSec]);
  sections.push([3, fnSec], [5, memSec]);
  if (extra.globalSec) sections.push([6, extra.globalSec]);
  sections.push([7, expSec], [10, codeSec]);
  return buildWasm(sections).bytes;
}

// 1. Browser Worker ESM purity check: zero top-level static `node:` imports.
const hostSrc = readFileSync(hostPath, 'utf8');
assert.equal(
  /^\s*import\s+[^;]*['"]node:/m.test(hostSrc),
  false,
  'daoli_host.mjs must not have static node:* imports so Browser Web Workers can import it unchanged',
);

// 2. Contract enforcement: reject WASI imports, f32/f64 types/globals/opcodes, missing ABI exports.
{
  const wasiImportWasm = makeContractBody({
    importSec: [
      1,
      ...Array.from(new TextEncoder().encode('wasi_snapshot_preview1')).length ? [22, ...new TextEncoder().encode('wasi_snapshot_preview1')] : [],
      8, ...new TextEncoder().encode('fd_write'),
      0x00, 0,
    ],
  });
  await assert.rejects(
    validateContractModule(wasiImportWasm, { label: 'wasi-test' }),
    /forbidden imports/i,
  );

  const f32TypeWasm = makeContractBody({
    extraType: [0x60, 0x01, 0x7d, 0x01, 0x7d], // (f32) -> f32
    extraBody: [0x00, 0x20, 0x00, 0x0b],
  });
  await assert.rejects(
    validateContractModule(f32TypeWasm, { label: 'f32-type' }),
    /f32 forbidden/i,
  );

  const f64GlobalWasm = makeContractBody({
    globalSec: [1, 0x7c, 0x00, 0x44, 0, 0, 0, 0, 0, 0, 0, 0, 0x0b],
  });
  await assert.rejects(
    validateContractModule(f64GlobalWasm, { label: 'f64-global' }),
    /f64 forbidden/i,
  );

  const f64OpcodeWasm = makeContractBody({
    invokeBody: [0x00, 0x44, 0, 0, 0, 0, 0, 0, 0, 0, 0x1a, 0x42, 0x00, 0x0b],
  });
  await assert.rejects(
    validateContractModule(f64OpcodeWasm, { label: 'f64-op' }),
    /float opcode 0x44 forbidden/i,
  );

  const truncSatWasm = makeContractBody({
    extraType: [0x60, 0x00, 0x01, 0x7f],
    extraBody: [0x00, 0x43, 0, 0, 0, 0, 0xfc, 0x00, 0x0b],
  });
  await assert.rejects(
    validateContractModule(truncSatWasm, { label: 'trunc-sat' }),
    /float (opcode|trunc)/i,
  );

  const missingResetWasm = makeContractBody({ omitReset: true });
  await assert.rejects(
    validateContractModule(missingResetWasm, { label: 'missing-reset' }),
    /daoli_reset/i,
  );
}
console.log('PASS 0-import / 0-float / 4-export ABI rejection checks');

// 3. Browser-style Uint8Array loader + single-instantiation caching across 157 calls.
{
  const distCgg = new Uint8Array(
    readFileSync(path.join(__dirname, '..', 'target', 'wasm32-unknown-unknown', 'release', 'daoli_cgg_wasm.wasm')),
  );
  let fetchCount = 0;
  const host = createDaoliHost({
    loadModule: async ({ module }) => {
      assert.equal(module, 'cgg');
      fetchCount += 1;
      return { bytes: distCgg, cacheKey: 'browser-cgg', strictExports: true };
    },
  });
  const payload = encodeBase64(new TextEncoder().encode(JSON.stringify({ surface: 'zh', source: '生生' })));
  const t0 = performance.now();
  for (let i = 0; i < 157; i += 1) {
    const res = await host.handleRequest({ id: i, action: 'invoke', module: 'cgg', op: 1, data: payload });
    assert.equal(res.ok, true);
    assert.equal(res.imports, 0);
    assert.equal(res.zero_floats, true);
    const out = JSON.parse(new TextDecoder().decode(decodeBase64(res.result_b64)));
    assert.equal(out.roundtrip_ok, true);
  }
  const elapsedMs = Math.round(performance.now() - t0);
  const st = host.stats();
  assert.equal(st.total_instantiations, 1, 'CGG WASM must be instantiated exactly ONCE');
  assert.equal(st.total_calls, 157);
  assert.ok(fetchCount >= 1);
  console.log(`PASS Browser-style cached host: 157 calls in ${elapsedMs}ms (1 instantiation)`);
}

// 4. All 7 real Daoli WASM binaries pass validation & instantiateBufferModule.
{
  const loader = await createNodeModuleLoader();
  const host = createDaoliHost({ loadModule: loader });
  for (const mod of ['core', 'kernel', 'stage0', 'stage2', 'elab', 'smt', 'cgg']) {
    const entry = await host.getInvoker({ module: mod });
    assert.ok(entry.byteLength > 1000, `${mod} byteLength`);
  }
  const fn = await instantiateBufferModule((await loader({ module: 'cgg' })).bytes, { strictExports: true });
  const res = JSON.parse(new TextDecoder().decode(fn(8, '{}')));
  assert.equal(res.ok, true);
  console.log('PASS all 7 Daoli WASMs pass 0-import/0-float/4-export ABI contract');
}

// 5. CLI --batch mode: 157 calls in one Node spawn in milliseconds.
{
  const payload = encodeBase64(new TextEncoder().encode(JSON.stringify({ surface: 'zh', source: '生生' })));
  const batchReqs = Array.from({ length: 157 }, (_, i) => ({
    id: i + 1,
    action: 'invoke',
    module: 'cgg',
    op: 1,
    data: payload,
  }));
  const t0 = performance.now();
  const rawOut = execFileSync(process.execPath, [hostPath, '--batch'], {
    input: JSON.stringify(batchReqs),
    encoding: 'utf8',
    maxBuffer: 32 * 1024 * 1024,
  });
  const elapsedMs = Math.round(performance.now() - t0);
  const results = JSON.parse(rawOut);
  assert.equal(results.length, 157);
  for (let i = 0; i < 157; i += 1) {
    assert.equal(results[i].id, i + 1);
    assert.equal(results[i].ok, true);
    assert.equal(results[i].imports, 0);
    assert.equal(results[i].zero_floats, true);
  }
  console.log(`PASS --batch mode: 157 CGG calls in ${elapsedMs}ms`);
}

// 6. Persistent NDJSON stdio server mode: 157 calls over one process, 1 instantiation.
{
  const child = spawn(process.execPath, [hostPath], { stdio: ['pipe', 'pipe', 'pipe'] });
  const payload = encodeBase64(new TextEncoder().encode(JSON.stringify({ surface: 'zh', source: '生生' })));
  let buf = '';
  const lines = [];
  let waitResolve = null;
  child.stdout.setEncoding('utf8');
  child.stdout.on('data', (chunk) => {
    buf += chunk;
    let idx;
    while ((idx = buf.indexOf('\n')) !== -1) {
      lines.push(buf.slice(0, idx));
      buf = buf.slice(idx + 1);
    }
    if (waitResolve) waitResolve();
  });
  const nextLine = async () => {
    while (!lines.length) {
      await new Promise((r) => { waitResolve = r; });
      waitResolve = null;
    }
    return JSON.parse(lines.shift());
  };

  const t0 = performance.now();
  for (let i = 0; i < 157; i += 1) {
    child.stdin.write(`${JSON.stringify({ id: i + 1, action: 'invoke', module: 'cgg', op: 1, data: payload })}\n`);
    const resp = await nextLine();
    assert.equal(resp.id, i + 1);
    assert.equal(resp.ok, true);
  }
  const elapsedMs = Math.round(performance.now() - t0);
  child.stdin.write(`${JSON.stringify({ id: 999, action: 'stats' })}\n`);
  const stats = await nextLine();
  assert.equal(stats.total_calls, 157);
  assert.equal(stats.total_instantiations, 1);
  child.stdin.end();
  const code = await new Promise((resolve) => child.on('close', resolve));
  assert.equal(code, 0);
  console.log(`PASS persistent NDJSON stdio server: 157 CGG calls in ${elapsedMs}ms (1 instantiation)`);
}
