import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { execFileSync } from 'node:child_process';
import { mkdtempSync, readdirSync, readFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { load } from './stage0_helpers.mjs';

assert.equal(process.version, 'v23.11.0', 'Run this differential test with pinned Node 23.11.0');

const root = fileURLToPath(new URL('../', import.meta.url));
const fixturesDir = join(root, 'tests', 'fixtures');
const step5bDir = join(fixturesDir, 'step5b');
const refereePy = join(root, 'referee-py', 'dcert_referee.py');

const kernel = load('daoli_kernel_wasm');
const core = load('daoli_core_wasm');
const decoder = new TextDecoder('utf-8', { fatal: true });

function u32(n) {
  const b = Buffer.alloc(4);
  b.writeUInt32LE(n);
  return b;
}

function wasmOp1(cert, goal) {
  const payload = Buffer.concat([Buffer.alloc(16), u32(cert.length), cert, u32(goal.length), goal]);
  return JSON.parse(decoder.decode(kernel.call(1, payload)));
}

function wasmOp2(cert) {
  return JSON.parse(decoder.decode(kernel.call(2, cert)));
}

function sha256(bytes) {
  return createHash('sha256').update(bytes).digest();
}

function makeDefCert(cid, name, stratumU8, offers, effVars) {
  const nameBuf = Buffer.from(name, 'utf8');
  const payload = Buffer.concat([
    Buffer.from('DCERT\x01', 'ascii'),
    u32(1), // version
    u32(cid), // root_id
    u32(1), // decl_count
    Buffer.from([1]), // tag Def
    u32(cid),
    u32(nameBuf.length),
    nameBuf,
    u32(0), // level_params
    u32(0), // eff_params
    Buffer.from([stratumU8]),
    u32(offers.length),
    ...offers.map(u32),
    u32(effVars.length),
    ...effVars.map(u32),
    Buffer.from([0, 0]), // total, opaque
    u32(0), // constraints
    Buffer.from([0, 1, 0]), // ty = Sort(Succ(Zero))
    Buffer.from([0, 0]), // val = Sort(Zero)
  ]);
  return Buffer.concat([payload, sha256(payload)]);
}

const goal = readFileSync(join(fixturesDir, 'goal.dcert'));
const cert = readFileSync(join(fixturesDir, 'add_2_3_eq_5.dcert'));
const tampered = Buffer.from(cert);
tampered[12] ^= 1;

const rehashedTrailing = Buffer.concat([cert.subarray(0, -32), Buffer.from([0])]);
const rehashedTrailingCert = Buffer.concat([rehashedTrailing, sha256(rehashedTrailing)]);

const unsortedCert = makeDefCert(20, 'unsorted', 2, [11, 7], []);
const duplicateCert = makeDefCert(20, 'dup', 2, [7, 7], []);
const cleanGoal = makeDefCert(20, 'unsorted', 1, [], []);

const op1Cases = [
  ['add_2_3_eq_5', cert, goal],
  ['wrong_goal', cert, readFileSync(join(fixturesDir, 'wrong_goal.dcert'))],
  ['different_vocabulary', cert, readFileSync(join(fixturesDir, 'different_vocabulary.dcert'))],
  ['tampered_byte', tampered, goal],
  ['trailing_byte', Buffer.concat([cert, Buffer.from([42])]), goal],
  ['rehashed_trailing_byte', rehashedTrailingCert, goal],
  ['partial', readFileSync(join(fixturesDir, 'partial.dcert')), goal],
  ['dead_let', readFileSync(join(fixturesDir, 'dead_let.dcert')), goal],
  ['u_leak', readFileSync(join(fixturesDir, 'u_leak.dcert')), goal],
  ['offer', readFileSync(join(fixturesDir, 'offer.dcert')), goal],
  ['unsorted_taint', unsortedCert, cleanGoal],
  ['duplicate_taint', duplicateCert, cleanGoal],
];

const fixtureFiles = readdirSync(fixturesDir).filter((f) => f.endsWith('.dcert')).sort();
const step5bFiles = readdirSync(step5bDir).filter((f) => f.endsWith('.dcert')).sort();
assert.equal(fixtureFiles.length, 8);
assert.equal(step5bFiles.length, 15);

for (const name of step5bFiles) {
  const bytes = readFileSync(join(step5bDir, name));
  op1Cases.push([`step5b/${name}`, bytes, bytes]);
}

// Live finite Modal certificates from daoli-core-wasm op 6
const modal1 = JSON.parse(decoder.decode(core.call(6, JSON.stringify({ n: 2, edges: [[0, 1]], predicate: [true, false] }))));
const modal2 = JSON.parse(decoder.decode(core.call(6, JSON.stringify({ n: 2, edges: [[1, 0]], predicate: [false, true] }))));
assert.equal(modal1.verdict, 'REFUTED');
assert.equal(modal2.verdict, 'REFUTED');
op1Cases.push(['core_modal_match', Buffer.from(modal1.certificate), Buffer.from(modal1.goal)]);
op1Cases.push(['core_modal_swap', Buffer.from(modal1.certificate), Buffer.from(modal2.goal)]);

const op2Cases = [
  ...fixtureFiles.map((f) => [`fixtures/${f}`, readFileSync(join(fixturesDir, f))]),
  ...step5bFiles.map((f) => [`step5b/${f}`, readFileSync(join(step5bDir, f))]),
  ['unsorted_taint', unsortedCert],
  ['duplicate_taint', duplicateCert],
  ['trailing_byte', Buffer.concat([cert, Buffer.from([42])])],
];

const work = mkdtempSync(join(tmpdir(), 'referee-py-diff-'));
try {
  execFileSync('python3', ['-B', join(root, 'scripts', 'phase4b_certificates.py'), work], { stdio: 'inherit' });
  for (const stem of ['TaintPreservation', 'TriSurfaceRoundtrip', 'FiniteWitnessSoundness']) {
    const pCert = readFileSync(join(work, `${stem}.dcert`));
    const pGoal = readFileSync(join(work, `${stem}.goal.dcert`));
    const pWrong = readFileSync(join(work, `${stem}.wrong.dcert`));
    op1Cases.push([`phase4b/${stem}.ok`, pCert, pGoal]);
    op1Cases.push([`phase4b/${stem}.wrong`, pCert, pWrong]);
    op2Cases.push([`phase4b/${stem}`, pCert]);
  }
} finally {
  rmSync(work, { recursive: true, force: true });
}

const pyBatch = [
  ...op1Cases.map(([, c, g]) => ({ op: 1, cert: c.toString('base64'), goal: g.toString('base64') })),
  ...op2Cases.map(([, c]) => ({ op: 2, cert: c.toString('base64') })),
];

const pyResults = JSON.parse(
  execFileSync('python3', ['-B', '-O', refereePy, '--batch-json'], {
    input: JSON.stringify(pyBatch),
    encoding: 'utf8',
    maxBuffer: 32 * 1024 * 1024,
  })
);
assert.equal(pyResults.length, op1Cases.length + op2Cases.length);

let idx = 0;
for (const [label, c, g] of op1Cases) {
  const w = wasmOp1(c, g);
  const py = pyResults[idx++];
  assert.equal(py.ok, w.ok, `${label} op1 ok mismatch: py=${JSON.stringify(py)} wasm=${JSON.stringify(w)}`);
  if (w.ok) {
    assert.equal(py.root_id, w.root_id, `${label} root_id`);
    assert.equal(py.sha256, w.sha256, `${label} sha256`);
  } else {
    assert.equal(py.code, w.code, `${label} op1 code mismatch: py=${py.code} wasm=${w.code}`);
  }
}

for (const [label, c] of op2Cases) {
  const w = wasmOp2(c);
  const py = pyResults[idx++];
  assert.equal(py.ok, w.ok, `${label} op2 ok mismatch: py=${JSON.stringify(py)} wasm=${JSON.stringify(w)}`);
  if (w.ok) {
    assert.equal(py.root_id, w.root_id, `${label} root_id`);
    assert.equal(py.sha256, w.sha256, `${label} sha256`);
  } else {
    assert.equal(py.code, w.code, `${label} op2 code mismatch: py=${py.code} wasm=${w.code}`);
  }
}

console.log(`PASS differential Python referee vs daoli-kernel-wasm: ${op1Cases.length} op1 + ${op2Cases.length} op2 = ${pyResults.length} verdicts 100% matched`);
