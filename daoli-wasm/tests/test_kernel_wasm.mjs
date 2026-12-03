import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync, writeFileSync } from 'node:fs';

const args = process.argv.slice(2);
assert.ok(args.length === 0 || (args.length === 2 && args[0] === '--dump-lean'),
  'usage: node test_kernel_wasm.mjs [--dump-lean PATH]');
const bytes = readFileSync(new URL('../target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm', import.meta.url));
// Loose bloat guardrail (512 KiB); TCB auditability lives in readable 0-dep source & 0 WASI imports.
assert.ok(bytes.length < 512 * 1024, `module size ${bytes.length}`);
assert.equal(WebAssembly.validate(bytes), true);
const mod = new WebAssembly.Module(bytes);
assert.deepEqual(WebAssembly.Module.imports(mod), []);
const exports = WebAssembly.Module.exports(mod).map(({ name, kind }) => [name, kind]).sort();
assert.deepEqual(exports, [
  ['daoli_alloc', 'function'], ['daoli_invoke', 'function'], ['daoli_reset', 'function'], ['memory', 'memory'],
]);
console.log(`WASM ${bytes.length} bytes, valid, 0 imports, exports: ${exports.map(([name]) => name).join(', ')}`);

const { memory, daoli_alloc, daoli_invoke, daoli_reset } = new WebAssembly.Instance(mod).exports;
const decoder = new TextDecoder('utf-8', { fatal: true });
function invoke(op, input = Buffer.alloc(0)) {
  daoli_reset();
  const ptr = daoli_alloc(input.length) >>> 0;
  new Uint8Array(memory.buffer, ptr, input.length).set(input);
  const result = BigInt.asUintN(64, daoli_invoke(op, ptr, input.length));
  return decoder.decode(new Uint8Array(memory.buffer, Number(result >> 32n), Number(result & 0xffffffffn)));
}

daoli_reset();
assert.equal(daoli_invoke(1, memory.buffer.byteLength - 1, 2), 0n);
assert.equal(daoli_invoke(1, 0xffffffff, 4), 0n);
const first = daoli_alloc(32);
assert.notEqual(daoli_alloc(32), first);
daoli_reset();
assert.equal(daoli_alloc(32), first);
assert.deepEqual(JSON.parse(invoke(4)), {
  ok: true, kernel: 'daoli-ucic', version: 1, zero_wasi: true, tcb: 'independent-non-self-hosted',
});
assert.equal(invoke(3), 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855');
assert.equal(invoke(3, Buffer.from('abc')), 'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad');
console.log('PASS arena reset, kernel info, SHA-256 empty and abc');

function fixture(name) {
  return readFileSync(new URL(`./fixtures/${name}.dcert`, import.meta.url));
}

const cert = fixture('add_2_3_eq_5');
const goal = fixture('goal');
function u32(n) {
  const bytes = Buffer.alloc(4);
  bytes.writeUInt32LE(n);
  return bytes;
}

function verify(certificate, expected = goal) {
  return JSON.parse(invoke(1, Buffer.concat([
    Buffer.alloc(16), u32(certificate.length), certificate, u32(expected.length), expected,
  ])));
}

const valid = verify(cert);
assert.equal(valid.ok, true, JSON.stringify(valid));
assert.equal(valid.root_id, 25);
const hash = createHash('sha256').update(cert.subarray(0, -32)).digest('hex');
assert.equal(valid.sha256, hash);
assert.ok(valid.steps > 0 && valid.traversals > 0 && valid.level_branches > 0);
console.log('PASS add_2_3_eq_5, root 25');

const tampered = Buffer.from(cert);
tampered[12] ^= 1;
for (const [label, input, expected, code] of [
  ['wrong goal', cert, fixture('wrong_goal'), 'E-CERT-ROOT-MISMATCH'],
  ['changed vocabulary', cert, fixture('different_vocabulary'), 'E-CERT-ROOT-MISMATCH'],
  ['tampered byte', tampered, goal, 'E-CERT-BAD-CHECKSUM'],
  ['trailing byte', Buffer.concat([cert, Buffer.from([42])]), goal, 'E-CERT-TRAILING-BYTES'],
  ['partial', fixture('partial'), goal, 'E-KERNEL-PARTIAL-LOGICAL'],
  ['dead let', fixture('dead_let'), goal, 'E-FW2-TAINT-DROP'],
  ['[U] signature', fixture('u_leak'), goal, 'E-READ-IMPORT'],
  ['bodyless [S3]', fixture('offer'), goal, 'E-FW2-OFFER-LOGICAL'],
]) {
  const result = verify(input, expected);
  assert.equal(result.ok, false, label);
  assert.equal(result.code, code, label);
  console.log(`PASS ${label}: ${code}`);
}

const exported = JSON.parse(invoke(2, cert));
assert.equal(exported.ok, true, JSON.stringify(exported));
assert.equal(exported.root_id, 25);
assert.equal(exported.sha256, hash);
assert.match(exported.lean4, /^theorem add_2_3_eq_5\b/m);
assert.match(exported.lean4, /^#print axioms add_2_3_eq_5$/m);
if (args.length) writeFileSync(args[1], exported.lean4);
console.log('PASS OP_EXPORT_LEAN4 add_2_3_eq_5');
