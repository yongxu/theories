#!/usr/bin/env node
import fs from 'node:fs';
import path from 'node:path';
import readline from 'node:readline';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const defaultWasmPath = path.resolve(
  __dirname,
  '../../daoli-wasm/cgg/target/wasm32-unknown-unknown/release/daoli_cgg_wasm.wasm',
);
const wasmPath = process.env.DAOLI_CGG_WASM || defaultWasmPath;
const wasmBytes = fs.readFileSync(wasmPath);
const mod = new WebAssembly.Module(wasmBytes);
const imports = WebAssembly.Module.imports(mod);

if (imports.length !== 0) {
  console.error(JSON.stringify({ ok: false, error: `Non-zero WASM imports: ${imports.length}` }));
  process.exit(1);
}

const inst = new WebAssembly.Instance(mod, {});
const { memory, daoli_alloc, daoli_reset, daoli_invoke } = inst.exports;
const encoder = new TextEncoder();
const decoder = new TextDecoder();

function callOp(op, payloadObj) {
  daoli_reset();
  const inputBytes = encoder.encode(JSON.stringify(payloadObj));
  const ptr = daoli_alloc(inputBytes.length);
  new Uint8Array(memory.buffer, ptr, inputBytes.length).set(inputBytes);
  const packed = daoli_invoke(op, ptr, inputBytes.length);
  const outPtr = Number(packed >> 32n);
  const outLen = Number(packed & 0xffffffffn);
  const outBytes = new Uint8Array(memory.buffer, outPtr, outLen);
  return JSON.parse(decoder.decode(outBytes));
}

const rl = readline.createInterface({ input: process.stdin, crlfDelay: Infinity });
rl.on('line', (line) => {
  const trimmed = line.trim();
  if (!trimmed) return;
  try {
    const req = JSON.parse(trimmed);
    if (req.cmd === 'meta') {
      process.stdout.write(
        JSON.stringify({ ok: true, wasm_bytes: wasmBytes.length, imports_count: imports.length }) + '\n',
      );
      return;
    }
    const resp = callOp(req.op, req.payload || {});
    process.stdout.write(JSON.stringify(resp) + '\n');
  } catch (err) {
    process.stdout.write(JSON.stringify({ ok: false, bridge_error: String(err) }) + '\n');
  }
});
