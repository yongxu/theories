// Shared zero-npm ES module WASM host runtime for Node 23 (fs/stdio) and Browser Web Worker (fetch/Uint8Array).
// Enforces the daoli-wasm 0-import / 0-float / 4-export buffer ABI contract on every load,
// instantiates each WASM module once with caching, and supports persistent stdio NDJSON server mode,
// single-shot batch JSON-array mode (--batch), and single-request mode (--single).

const utf8Encoder = new TextEncoder();
const utf8Decoder = new TextDecoder('utf-8', { fatal: true });

export const DAOLI_ABI_EXPORTS = Object.freeze([
  'daoli_alloc',
  'daoli_invoke',
  'daoli_reset',
  'memory',
]);

export const DAOLI_MODULE_FILES = Object.freeze({
  core: ['../target/wasm32-unknown-unknown/release/daoli_core_wasm.wasm', '../web/dist/daoli_core_wasm.wasm'],
  daoli_core_wasm: ['../target/wasm32-unknown-unknown/release/daoli_core_wasm.wasm', '../web/dist/daoli_core_wasm.wasm'],
  kernel: ['../target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm', '../web/dist/daoli_kernel_wasm.wasm'],
  daoli_kernel_wasm: ['../target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm', '../web/dist/daoli_kernel_wasm.wasm'],
  stage0: ['../target/wasm32-unknown-unknown/release/daoli_stage0_wasm.wasm', '../web/dist/daoli_stage0_wasm.wasm'],
  daoli_stage0_wasm: ['../target/wasm32-unknown-unknown/release/daoli_stage0_wasm.wasm', '../web/dist/daoli_stage0_wasm.wasm'],
  stage2: ['../target/phase4b/wen-stage2.wasm', '../web/dist/wen-stage2.wasm'],
  'wen-stage2': ['../target/phase4b/wen-stage2.wasm', '../web/dist/wen-stage2.wasm'],
  elab: ['../target/wasm32-unknown-unknown/release/daoli_elab_wasm.wasm', '../web/dist/daoli_elab_wasm.wasm'],
  daoli_elab_wasm: ['../target/wasm32-unknown-unknown/release/daoli_elab_wasm.wasm', '../web/dist/daoli_elab_wasm.wasm'],
  smt: ['../target/wasm32-unknown-unknown/release/daoli_smt_wasm.wasm', '../web/dist/daoli_smt_wasm.wasm'],
  daoli_smt_wasm: ['../target/wasm32-unknown-unknown/release/daoli_smt_wasm.wasm', '../web/dist/daoli_smt_wasm.wasm'],
  cgg: [
    '../target/wasm32-unknown-unknown/release/daoli_cgg_wasm.wasm',
    '../cgg/target/wasm32-unknown-unknown/release/daoli_cgg_wasm.wasm',
    '../web/dist/daoli_cgg_wasm.wasm',
  ],
  daoli_cgg_wasm: [
    '../target/wasm32-unknown-unknown/release/daoli_cgg_wasm.wasm',
    '../cgg/target/wasm32-unknown-unknown/release/daoli_cgg_wasm.wasm',
    '../web/dist/daoli_cgg_wasm.wasm',
  ],
});

const CANONICAL_MODULE_ALIAS = Object.freeze({
  daoli_core_wasm: 'core',
  daoli_kernel_wasm: 'kernel',
  daoli_stage0_wasm: 'stage0',
  'wen-stage2': 'stage2',
  daoli_elab_wasm: 'elab',
  daoli_smt_wasm: 'smt',
  daoli_cgg_wasm: 'cgg',
});

const FLOAT_OPCODES = new Set([
  0x2a, 0x2b, 0x38, 0x39, 0x43, 0x44,
  0x5b, 0x5c, 0x5d, 0x5e, 0x5f, 0x60, 0x61, 0x62, 0x63, 0x64, 0x65, 0x66,
]);
for (let op = 0x8b; op <= 0xa6; op += 1) FLOAT_OPCODES.add(op);
for (let op = 0xb2; op <= 0xbf; op += 1) FLOAT_OPCODES.add(op);

export function toUint8Array(data) {
  if (data instanceof Uint8Array) {
    return data.constructor === Uint8Array ? data : new Uint8Array(data.buffer, data.byteOffset, data.byteLength);
  }
  if (data instanceof ArrayBuffer) return new Uint8Array(data);
  if (ArrayBuffer.isView(data)) return new Uint8Array(data.buffer, data.byteOffset, data.byteLength);
  throw new TypeError('Expected Uint8Array or ArrayBuffer');
}

export function decodeBase64(b64) {
  if (!b64) return new Uint8Array(0);
  if (typeof Buffer !== 'undefined') {
    const buf = Buffer.from(b64, 'base64');
    return new Uint8Array(buf.buffer, buf.byteOffset, buf.byteLength);
  }
  const bin = atob(b64);
  const out = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i += 1) out[i] = bin.charCodeAt(i);
  return out;
}

export function encodeBase64(bytes) {
  const u8 = toUint8Array(bytes);
  if (typeof Buffer !== 'undefined') {
    return Buffer.from(u8.buffer, u8.byteOffset, u8.byteLength).toString('base64');
  }
  let bin = '';
  const chunk = 0x8000;
  for (let i = 0; i < u8.length; i += chunk) {
    bin += String.fromCharCode(...u8.subarray(i, i + chunk));
  }
  return btoa(bin);
}

/**
 * Scan WASM binary sections to enforce zero f32/f64 types, globals, locals, and opcodes.
 * Throws an Error naming the exact forbidden type or opcode on violation.
 */
export function scanZeroFloatWasm(bytes, label = 'wasm') {
  const u8 = toUint8Array(bytes);
  if (
    u8.length < 8 ||
    u8[0] !== 0x00 ||
    u8[1] !== 0x61 ||
    u8[2] !== 0x73 ||
    u8[3] !== 0x6d ||
    u8[4] !== 0x01 ||
    u8[5] !== 0x00 ||
    u8[6] !== 0x00 ||
    u8[7] !== 0x00
  ) {
    throw new Error(`${label}: invalid WASM magic/version header`);
  }

  let p = 8;
  const uleb = () => {
    let n = 0;
    let shift = 0;
    while (p < u8.length) {
      const b = u8[p++];
      n += (b & 0x7f) * (2 ** shift);
      if ((b & 0x80) === 0) return n;
      shift += 7;
    }
    throw new Error(`${label}: truncated ULEB128`);
  };
  const sleb = () => {
    while (p < u8.length) {
      if ((u8[p++] & 0x80) === 0) return;
    }
    throw new Error(`${label}: truncated SLEB128`);
  };
  const checkValType = (t, where) => {
    if (t === 0x7d) throw new Error(`${label}: f32 forbidden in ${where}`);
    if (t === 0x7c) throw new Error(`${label}: f64 forbidden in ${where}`);
  };
  const scanExpr = (endOffset, contextName) => {
    while (p < endOffset) {
      const op = u8[p++];
      if (FLOAT_OPCODES.has(op)) {
        throw new Error(`${label}: float opcode 0x${op.toString(16)} forbidden in ${contextName}`);
      }
      if (op === 0x02 || op === 0x03 || op === 0x04) {
        const bt = u8[p];
        checkValType(bt, `${contextName} blocktype`);
        if (bt === 0x40 || bt === 0x7f || bt === 0x7e || bt === 0x7b || bt === 0x70 || bt === 0x6f) {
          p += 1;
        } else {
          sleb();
        }
      } else if (
        op === 0x0c || op === 0x0d || op === 0x10 || op === 0x12 ||
        op === 0x20 || op === 0x21 || op === 0x22 || op === 0x23 ||
        op === 0x24 || op === 0x3f || op === 0x40
      ) {
        uleb();
      } else if (op === 0x0e) {
        const n = uleb();
        for (let i = 0; i <= n; i += 1) uleb();
      } else if (op === 0x11 || op === 0x13) {
        uleb();
        uleb();
      } else if (op === 0x1c) {
        const n = uleb();
        for (let i = 0; i < n; i += 1) checkValType(u8[p++], `${contextName} select_t`);
      } else if (op >= 0x28 && op <= 0x3e) {
        uleb();
        uleb();
      } else if (op === 0x41 || op === 0x42) {
        sleb();
      } else if (op === 0xfc) {
        const sub = uleb();
        if (sub <= 7) {
          throw new Error(`${label}: float trunc opcode 0xfc ${sub} forbidden in ${contextName}`);
        }
        if (sub === 8 || sub === 10 || sub === 12) {
          uleb();
          uleb();
        } else if (sub === 9 || sub === 11 || sub >= 13) {
          uleb();
        }
      } else if (op === 0xfd || op === 0xfe) {
        throw new Error(`${label}: unsupported vector/atomic opcode prefix 0x${op.toString(16)}`);
      }
    }
    if (p !== endOffset) {
      throw new Error(`${label}: section/body boundary mismatch in ${contextName}`);
    }
  };

  while (p < u8.length) {
    const id = u8[p++];
    const len = uleb();
    const end = p + len;
    if (end > u8.length) throw new Error(`${label}: truncated WASM section ${id}`);
    if (id === 1) {
      const count = uleb();
      for (let i = 0; i < count; i += 1) {
        const form = u8[p++];
        if (form !== 0x60) throw new Error(`${label}: unsupported type form 0x${form.toString(16)}`);
        const np = uleb();
        for (let j = 0; j < np; j += 1) checkValType(u8[p++], 'type param');
        const nr = uleb();
        for (let j = 0; j < nr; j += 1) checkValType(u8[p++], 'type result');
      }
      if (p !== end) throw new Error(`${label}: type section length mismatch`);
    } else if (id === 6) {
      const count = uleb();
      for (let i = 0; i < count; i += 1) {
        checkValType(u8[p++], 'global');
        p += 1; // mutability
        // Scan init expression until matching 0x0b end opcode.
        while (p < end) {
          const op = u8[p++];
          if (FLOAT_OPCODES.has(op)) {
            throw new Error(`${label}: float opcode 0x${op.toString(16)} forbidden in global init`);
          }
          if (op === 0x0b) break;
          if (op === 0x41 || op === 0x42) sleb();
          else if (op === 0x23 || op === 0xd2) uleb();
          else if (op === 0xd0) checkValType(u8[p++], 'ref.null');
        }
      }
      if (p !== end) throw new Error(`${label}: global section length mismatch`);
    } else if (id === 10) {
      const fnCount = uleb();
      for (let f = 0; f < fnCount; f += 1) {
        const bodySize = uleb();
        const bodyEnd = p + bodySize;
        if (bodyEnd > end) throw new Error(`${label}: truncated function body ${f}`);
        const localGroups = uleb();
        for (let g = 0; g < localGroups; g += 1) {
          uleb();
          checkValType(u8[p++], 'local');
        }
        scanExpr(bodyEnd, `fn#${f}`);
      }
      if (p !== end) throw new Error(`${label}: code section length mismatch`);
    } else {
      p = end;
    }
  }
}

/**
 * Validate WASM bytes and compile a WebAssembly.Module while enforcing:
 * - WebAssembly.validate
 * - 0 imports (no WASI / host imports)
 * - 0 floats (scanZeroFloatWasm)
 * - 4-export buffer ABI (memory, daoli_alloc, daoli_reset, daoli_invoke)
 */
export async function validateContractModule(bytes, { label = 'wasm', strictExports = false } = {}) {
  const u8 = toUint8Array(bytes);
  if (!WebAssembly.validate(u8)) {
    throw new Error(`${label}: failed WebAssembly.validate`);
  }
  scanZeroFloatWasm(u8, label);
  const mod = await WebAssembly.compile(u8);
  const imports = WebAssembly.Module.imports(mod);
  if (imports.length !== 0) {
    const names = imports.map((imp) => `${imp.module}.${imp.name}`).join(', ');
    throw new Error(`${label}: forbidden imports (${imports.length}): ${names}`);
  }
  const exportsList = WebAssembly.Module.exports(mod);
  const exportKinds = new Map(exportsList.map((exp) => [exp.name, exp.kind]));
  if (exportKinds.get('memory') !== 'memory') {
    throw new Error(`${label}: missing required 'memory' export`);
  }
  for (const fnName of ['daoli_alloc', 'daoli_reset', 'daoli_invoke']) {
    if (exportKinds.get(fnName) !== 'function') {
      throw new Error(`${label}: missing required '${fnName}' function export`);
    }
  }
  if (strictExports) {
    const sorted = exportsList.map((e) => e.name).sort();
    if (
      sorted.length !== DAOLI_ABI_EXPORTS.length ||
      sorted.some((name, idx) => name !== DAOLI_ABI_EXPORTS[idx])
    ) {
      throw new Error(`${label}: unexpected export ABI [${sorted.join(', ')}]`);
    }
  }
  return mod;
}

/**
 * Instantiate a zero-import, zero-float 4-export buffer-ABI WASM module once.
 * Returns a synchronous `(op, input) => Uint8Array` invoker.
 */
export async function instantiateBufferModule(bytes, options = {}) {
  const mod = await validateContractModule(bytes, options);
  const instance = await WebAssembly.instantiate(mod, {});
  const e = instance.exports;
  return (op = 0, input = new Uint8Array(0)) => {
    e.daoli_reset();
    const payload =
      input instanceof Uint8Array
        ? input
        : utf8Encoder.encode(typeof input === 'string' ? input : JSON.stringify(input));
    const ptr = e.daoli_alloc(payload.length) >>> 0;
    new Uint8Array(e.memory.buffer, ptr, payload.length).set(payload);
    const packed = BigInt.asUintN(64, BigInt(e.daoli_invoke(op | 0, ptr, payload.length)));
    if (packed === 0n) {
      return new Uint8Array(0);
    }
    const outPtr = Number(packed >> 32n);
    const outLen = Number(packed & 0xffffffffn);
    return new Uint8Array(e.memory.buffer, outPtr, outLen).slice();
  };
}

function isDcertBytes(bytes) {
  return (
    bytes.length >= 6 &&
    bytes[0] === 0x44 &&
    bytes[1] === 0x43 &&
    bytes[2] === 0x45 &&
    bytes[3] === 0x52 &&
    bytes[4] === 0x54 &&
    bytes[5] === 0x01
  );
}

/**
 * Validate and optionally execute compiled WASM bytes (e.g. from stage0/stage2).
 */
export async function executeWasmBytes(
  bytes,
  { execute = true, op = 0, runtimeInput = new Uint8Array(0), strictExports = false } = {},
) {
  const u8 = toUint8Array(bytes);
  const mod = await validateContractModule(u8, { label: 'compiled-wasm', strictExports });
  if (!execute) {
    return {
      ok: true,
      executed: false,
      imports: 0,
      zero_floats: true,
      byte_length: u8.length,
    };
  }
  const inst = await WebAssembly.instantiate(mod, {});
  const e = inst.exports;
  e.daoli_reset();
  const data = typeof runtimeInput === 'string' ? utf8Encoder.encode(runtimeInput) : toUint8Array(runtimeInput);
  const ptr = e.daoli_alloc(data.length) >>> 0;
  new Uint8Array(e.memory.buffer, ptr, data.length).set(data);
  const packed = BigInt.asUintN(64, BigInt(e.daoli_invoke(op | 0, ptr, data.length)));
  const outPtr = Number(packed >> 32n);
  const outLen = Number(packed & 0xffffffffn);
  const outBytes = new Uint8Array(e.memory.buffer, outPtr, outLen).slice();

  let i64Val = null;
  if (outBytes.length === 8) {
    const dv = new DataView(outBytes.buffer, outBytes.byteOffset, 8);
    i64Val = dv.getBigInt64(0, true).toString();
  }
  let utf8Text = null;
  try {
    utf8Text = utf8Decoder.decode(outBytes);
  } catch {
    utf8Text = null;
  }
  return {
    ok: true,
    executed: true,
    imports: 0,
    zero_floats: true,
    byte_length: u8.length,
    result_bytes: Array.from(outBytes),
    result_i64: i64Val,
    result_utf8: utf8Text,
  };
}

/**
 * Default Browser/fetch byte loader for Web Workers (overridden by Node fs loader when in Node).
 */
export async function fetchModuleBytes(name) {
  const fileMap = {
    core: 'daoli_core_wasm',
    kernel: 'daoli_kernel_wasm',
    stage0: 'daoli_stage0_wasm',
    stage2: 'wen-stage2',
    elab: 'daoli_elab_wasm',
    smt: 'daoli_smt_wasm',
    cgg: 'daoli_cgg_wasm',
  };
  const canonical = CANONICAL_MODULE_ALIAS[name] ?? name;
  const distName = fileMap[canonical] ?? name;
  const resp = await fetch(new URL(`../web/dist/${distName}.wasm`, import.meta.url));
  if (!resp.ok) {
    throw new Error(`Missing ${distName}.wasm (HTTP ${resp.status})`);
  }
  return { bytes: new Uint8Array(await resp.arrayBuffer()), cacheKey: `fetch:${distName}`, strictExports: canonical !== 'stage2' };
}

/**
 * Create a cached WASM host runtime usable identically in Browser Workers and Node 23.
 */
export function createDaoliHost({ loadModule = fetchModuleBytes } = {}) {
  // Maps cacheKey -> { invoke, byteLength, instantiations }
  const cache = new Map();
  let totalCalls = 0;
  let totalInstantiations = 0;

  async function getInvoker({ module, wasm_path: wasmPath, strictExports = true }) {
    const loaded = await loadModule({ module, wasm_path: wasmPath });
    const cacheKey = loaded.cacheKey ?? (wasmPath ? `path:${wasmPath}` : `mod:${module}`);
    const existing = cache.get(cacheKey);
    if (existing) {
      return existing;
    }
    const bytes = toUint8Array(loaded.bytes);
    const invoke = await instantiateBufferModule(bytes, {
      label: wasmPath || module || 'wasm',
      strictExports: loaded.strictExports ?? strictExports,
    });
    const entry = {
      cacheKey,
      invoke,
      byteLength: bytes.length,
    };
    cache.set(cacheKey, entry);
    totalInstantiations += 1;
    return entry;
  }

  async function handleRequest(req) {
    if (!req || typeof req !== 'object' || Array.isArray(req)) {
      return { ok: false, error: { code: 'E-HOST-REQUEST', message: 'Request must be a JSON object' } };
    }
    const id = req.id ?? null;
    const action = req.action ?? (req.wasm_b64 !== undefined && !req.module && !req.wasm_path ? 'exec_bytes' : 'invoke');

    try {
      if (action === 'ping') {
        return {
          ...(id !== null ? { id } : {}),
          ok: true,
          pong: true,
          pid: typeof process !== 'undefined' ? process.pid : null,
          cached_modules: [...cache.keys()],
          total_calls: totalCalls,
          total_instantiations: totalInstantiations,
        };
      }

      if (action === 'stats') {
        return {
          ...(id !== null ? { id } : {}),
          ok: true,
          pid: typeof process !== 'undefined' ? process.pid : null,
          cached_modules: [...cache.keys()],
          total_calls: totalCalls,
          total_instantiations: totalInstantiations,
        };
      }

      if (action === 'exec_bytes') {
        const wasmBytes = req.wasm_b64 !== undefined ? decodeBase64(String(req.wasm_b64)) : toUint8Array(req.wasm_bytes);
        const runtimeInput =
          req.runtime_input_b64 !== undefined
            ? decodeBase64(String(req.runtime_input_b64))
            : (req.runtime_input ?? new Uint8Array(0));
        const res = await executeWasmBytes(wasmBytes, {
          execute: req.execute !== false,
          op: Number(req.op ?? 0),
          runtimeInput,
          strictExports: Boolean(req.strict_exports),
        });
        totalCalls += 1;
        return { ...(id !== null ? { id } : {}), ...res };
      }

      if (action === 'invoke') {
        const canonicalMod = req.module ? (CANONICAL_MODULE_ALIAS[req.module] ?? req.module) : null;
        if (!canonicalMod && !req.wasm_path) {
          throw new Error('Invoke requires module or wasm_path');
        }
        const entry = await getInvoker({ module: canonicalMod, wasm_path: req.wasm_path });
        const op = Number(req.op ?? 0);
        let inputBytes;
        if (req.data !== undefined) inputBytes = decodeBase64(String(req.data));
        else if (req.input_b64 !== undefined) inputBytes = decodeBase64(String(req.input_b64));
        else if (req.text !== undefined) inputBytes = utf8Encoder.encode(String(req.text));
        else inputBytes = new Uint8Array(0);

        const result = entry.invoke(op, inputBytes);
        totalCalls += 1;
        if (!result.length) {
          return {
            ...(id !== null ? { id } : {}),
            ok: false,
            imports: 0,
            zero_floats: true,
            byte_length: entry.byteLength,
            error: {
              code: 'E-WASM-EMPTY',
              message: 'Empty WASM response (daoli_invoke rejected the input frame)',
            },
          };
        }

        let kind = 'raw';
        if ((canonicalMod === 'stage0' || canonicalMod === 'stage2') && result[0] === 0x00) {
          await validateContractModule(result, { label: `${canonicalMod}-output`, strictExports: false });
          kind = 'compiled_wasm';
        } else if (canonicalMod === 'elab' && op === 2 && isDcertBytes(result)) {
          kind = 'dcert';
        }

        return {
          ...(id !== null ? { id } : {}),
          ok: true,
          kind,
          imports: 0,
          zero_floats: true,
          byte_length: entry.byteLength,
          result_b64: encodeBase64(result),
        };
      }

      throw new Error(`Unknown host action: ${action}`);
    } catch (error) {
      return {
        ...(id !== null ? { id } : {}),
        ok: false,
        error: {
          code: error.code || 'E-HOST-RUNTIME',
          message: String(error?.message ?? error),
        },
      };
    }
  }

  return {
    handleRequest,
    getInvoker,
    stats() {
      return {
        cached_modules: [...cache.keys()],
        total_calls: totalCalls,
        total_instantiations: totalInstantiations,
      };
    },
  };
}

// ---------------------------------------------------------------------------
// Node 23 fs/stdio runtime (lazy-imported so Browser Web Workers stay clean)
// ---------------------------------------------------------------------------

export async function createNodeModuleLoader() {
  const { existsSync, readFileSync, statSync } = await import('node:fs');
  const path = await import('node:path');
  const { fileURLToPath } = await import('node:url');

  function resolveModulePath(moduleName) {
    const candidates = DAOLI_MODULE_FILES[moduleName];
    if (!candidates) {
      throw new Error(`Unknown WASM module: ${moduleName}`);
    }
    for (const rel of candidates) {
      const url = new URL(rel, import.meta.url);
      if (existsSync(url)) {
        return fileURLToPath(url);
      }
    }
    throw new Error(`Missing WASM binary for '${moduleName}' (tried ${candidates.join(', ')})`);
  }

  return async ({ module, wasm_path: wasmPath }) => {
    const filePath = wasmPath ? path.resolve(wasmPath) : resolveModulePath(module);
    if (!existsSync(filePath)) {
      const err = new Error(`Missing WASM binary at ${filePath}`);
      err.code = 'ENOENT';
      throw err;
    }
    const st = statSync(filePath);
    const bytes = new Uint8Array(readFileSync(filePath));
    // Cache key includes mtimeMs + size so rebuilding a .wasm binary invalidates stale cache automatically.
    const cacheKey = `${filePath}:${st.size}:${Math.trunc(st.mtimeMs)}`;
    const isStage2 = module === 'stage2' || module === 'wen-stage2' || filePath.endsWith('wen-stage2.wasm');
    const isBuiltIn = !wasmPath || Object.values(DAOLI_MODULE_FILES).flat().some((rel) => filePath.endsWith(rel.replace(/^\.\.\//, '')));
    return {
      bytes,
      cacheKey,
      strictExports: isBuiltIn && !isStage2,
    };
  };
}

async function writeStdout(chunk) {
  if (process.stdout.write(chunk)) return;
  await new Promise((resolve) => process.stdout.once('drain', resolve));
}

async function runNodeCli(argv) {
  const major = Number(process.versions.node.split('.')[0]);
  if (!Number.isFinite(major) || major < 23) {
    throw new Error(`The WASM backend requires Node 23+ (found ${process.versions.node}).`);
  }

  const { readFileSync } = await import('node:fs');
  const loadModule = await createNodeModuleLoader();
  const host = createDaoliHost({ loadModule });

  const mode = argv.includes('--batch') ? 'batch' : argv.includes('--single') ? 'single' : 'server';

  if (mode === 'single') {
    const raw = readFileSync(0, 'utf8').trim();
    const req = JSON.parse(raw);
    const res = await host.handleRequest(req);
    await writeStdout(`${JSON.stringify(res)}\n`);
    if (!res.ok) process.exitCode = 1;
    return;
  }

  if (mode === 'batch') {
    const raw = readFileSync(0, 'utf8').trim();
    const parsed = JSON.parse(raw);
    const requests = Array.isArray(parsed) ? parsed : parsed.requests;
    if (!Array.isArray(requests)) {
      throw new Error('--batch expects a JSON array or {"requests": [...]}');
    }
    const results = [];
    for (const req of requests) {
      results.push(await host.handleRequest(req));
    }
    await writeStdout(`${JSON.stringify(results)}\n`);
    return;
  }

  // Persistent NDJSON stdio server mode.
  let buffered = Buffer.alloc(0);
  let queue = Promise.resolve();

  const processLine = (lineBuf) => {
    const line = lineBuf.toString('utf8').trim();
    if (!line) return;
    queue = queue.then(async () => {
      let res;
      try {
        const req = JSON.parse(line);
        res = await host.handleRequest(req);
      } catch (err) {
        res = { ok: false, error: { code: 'E-HOST-JSON', message: String(err?.message ?? err) } };
      }
      await writeStdout(`${JSON.stringify(res)}\n`);
    });
  };

  await new Promise((resolve, reject) => {
    process.stdin.on('data', (chunk) => {
      buffered = buffered.length ? Buffer.concat([buffered, chunk]) : chunk;
      let idx;
      while ((idx = buffered.indexOf(0x0a)) !== -1) {
        const lineBuf = buffered.subarray(0, idx);
        buffered = buffered.subarray(idx + 1);
        processLine(lineBuf);
      }
    });
    process.stdin.on('end', () => {
      if (buffered.length) {
        processLine(buffered);
        buffered = Buffer.alloc(0);
      }
      queue.then(resolve, reject);
    });
    process.stdin.on('error', reject);
  });
}

async function maybeRunMain() {
  if (typeof process === 'undefined' || !process.versions?.node || !process.argv?.[1]) {
    return;
  }
  const hasEvalFlag = process.execArgv?.some(
    (arg) =>
      arg === '-e' ||
      arg === '--eval' ||
      arg.startsWith('--eval=') ||
      arg === '-p' ||
      arg === '--print' ||
      arg.startsWith('--print='),
  );
  if (hasEvalFlag) {
    return;
  }
  const { pathToFileURL } = await import('node:url');
  const { realpathSync } = await import('node:fs');
  let invokedUrl;
  try {
    invokedUrl = pathToFileURL(realpathSync(process.argv[1])).href;
  } catch {
    invokedUrl = pathToFileURL(process.argv[1]).href;
  }
  if (import.meta.url === invokedUrl) {
    runNodeCli(process.argv.slice(2)).catch((err) => {
      console.error(err?.message ?? String(err));
      process.exitCode = 1;
    });
  }
}

maybeRunMain();
