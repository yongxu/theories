import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync, writeFileSync, mkdtempSync, rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {load} from './stage0_helpers.mjs';

const root = fileURLToPath(new URL('../', import.meta.url));
const kernel = load('daoli_kernel_wasm');
function u32(n) {
  const bytes = Buffer.alloc(4);
  bytes.writeUInt32LE(n);
  return bytes;
}
function verify(cert, goal) {
  const payload = Buffer.concat([Buffer.alloc(16), u32(cert.length), cert, u32(goal.length), goal]);
  return JSON.parse(new TextDecoder().decode(kernel.call(1, payload)));
}
// The ABI returns the verified hash and root ID. Verify the caller's bound
// independently: in the kernel order, x ≤ (S1, ∅, ∅) entails x = cleanS1.
function checkGoalBound(goal) {
  assert.equal(goal.subarray(0, 6).toString('ascii'), 'DCERT\x01');
  assert.equal(goal.readUInt32LE(6), 1);
  assert.ok(goal.readUInt32LE(14) >= 1, 'expected signature and vocabulary');
  assert.equal(goal[18], 2, 'theorem goal');
  assert.equal(goal.readUInt32LE(19), goal.readUInt32LE(10));
  const levelOffset = 27 + goal.readUInt32LE(23);
  const effects = goal.subarray(levelOffset + 8, levelOffset + 17);
  assert.deepEqual([...effects], [1, 0, 0, 0, 0, 0, 0, 0, 0], 'clean S1 goal bound');
}
function exportLean(cert) {
  return JSON.parse(new TextDecoder().decode(kernel.call(2, cert)));
}

const args = process.argv.slice(2);
if (args[0] === '--probe') {
  const [,cert,goal,output] = args;
  const bytes = readFileSync(cert);
  const verified = verify(bytes, readFileSync(goal));
  console.log(verified);
  if (!verified.ok) process.exitCode = 1;
  if (output) {
    const result = exportLean(bytes);
    if (result.ok) writeFileSync(output, result.lean4);
    else {
      console.error(result);
      process.exitCode = 1;
    }
  }
} else {
  assert.ok(!args.length || (args.length === 2 && args[0] === '--dump-lean'));
  const {verifyLive} = await import('./phase4b_live.mjs');
  const rows = await verifyLive();
  const work = mkdtempSync(join(tmpdir(), 'phase4b-cert-'));
  const failures = [];
  try {
    const tablePath = join(work, 'rows.json');
    writeFileSync(tablePath, JSON.stringify(rows));
    for (const name of ['TaintPreservation', 'TriSurfaceRoundtrip', 'FiniteWitnessSoundness']) {
      try {
        execFileSync('python3', ['-B', join(root, 'scripts/phase4b_certificates.py'), work, '--only', name, '--rows', tablePath],
          {stdio: 'inherit'});
        const bundle = kind => readFileSync(join(work, name + kind + '.dcert'));
        const cert = bundle('');
        assert.equal(cert.subarray(0, 6).toString('ascii'), 'DCERT\x01');
        const sha = createHash('sha256').update(cert.subarray(0,-32)).digest('hex');
        const goal = bundle('.goal');
        checkGoalBound(goal);
        const result = verify(cert, goal);
        assert.equal(result.ok, true, JSON.stringify(result));
        assert.equal(result.sha256, sha);
        const mismatch = verify(cert, bundle('.wrong'));
        assert.equal(mismatch.ok, false);
        assert.equal(mismatch.code, 'E-CERT-ROOT-MISMATCH', JSON.stringify(mismatch));
        const exported = exportLean(cert);
        assert.equal(exported.ok, true, JSON.stringify(exported));
        assert.equal(exported.root_id, result.root_id);
        assert.equal(exported.sha256, sha);
        const exportPath = join(args[1] ?? work, name + '.lean');
        writeFileSync(exportPath, exported.lean4);
        if (name === 'FiniteWitnessSoundness') {
          execFileSync('python3', ['-B', join(root, 'scripts/finite_cert.py'), '--audit-export', exportPath, tablePath],
            {stdio: 'inherit'});
        }
        console.log(`PASS ${name} op=1 cleanS1, wrong goal ${mismatch.code}, op=2, sha256(payload) ${sha}`);
      } catch (err) {
        console.error(`FAIL ${name} universal certificate: ${err}`);
        failures.push(name);
      }
    }
    if (failures.length) process.exitCode = 1;
  } finally {
    rmSync(work, {recursive:true, force:true});
  }
}
