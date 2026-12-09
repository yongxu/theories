import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import {
  BUILTIN_PRESETS,
  FROZEN_KERNEL_BYTES,
  FROZEN_KERNEL_SHA256,
  HONEST_BOUNDARIES,
  loadDualMirrorRuntime,
  runTamperDemo,
  verifyFile,
  verifySource,
} from '../scripts/wen3_repl.mjs';

const here = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(here, '../..');
const replScript = path.join(repoRoot, 'daoli-wasm/scripts/wen3_repl.mjs');
const nodeBin = process.execPath;

function runCli(args, input = undefined) {
  const out = execFileSync(nodeBin, ['--no-maglev', replScript, ...args], {
    cwd: repoRoot,
    encoding: 'utf8',
    input,
  });
  return out;
}

// 1. Runtime & frozen SHA-256 + 0-import/0-float self-hosted wen-kernel check.
const runtime = await loadDualMirrorRuntime();
assert.equal(runtime.frozenInfo.bytes, FROZEN_KERNEL_BYTES);
assert.equal(runtime.frozenInfo.sha256, FROZEN_KERNEL_SHA256);
assert.equal(runtime.wenInfo.imports, 0);
assert.equal(runtime.wenInfo.floats, 0);
assert.ok(runtime.wenInfo.bytes > 0);
console.log(
  `PASS 1: runtime loaded (frozen=${runtime.frozenInfo.sha256.slice(0, 16)}..., wen-kernel=${runtime.wenInfo.bytes} B, 0 imports, 0 floats)`,
);

// 2. Valid Unified Wen 3.0 elaboration + dual-kernel agreement across all presets.
for (const [name, preset] of Object.entries(BUILTIN_PRESETS)) {
  const res = verifySource(runtime, preset.source, `preset:${name}`);
  assert.equal(res.ok, true, `Preset ${name} must verify cleanly`);
  assert.equal(res.goal_origin, 'daoli-goal');
  assert.equal(res.rust_verdict.ok, true);
  assert.equal(res.wen_verdict.ok, true);
  assert.equal(res.rust_verdict.stratum, 'S1');
  assert.equal(res.agree, true);
  assert.equal(res.agree_op1, true);
  assert.ok(res.op2 && res.op2.agree, `Preset ${name} op2 must agree`);
  assert.deepEqual(res.op2.hygiene_issues, []);
  assert.equal(res.boundaries.rule2, HONEST_BOUNDARIES.rule2);
}
console.log(`PASS 2: ${Object.keys(BUILTIN_PRESETS).length}/${Object.keys(BUILTIN_PRESETS).length} Unified Wen 3.0 presets verified via Dual-Mirror`);

// 3. Invalid Wen negative control fails at elaboration cleanly.
const badElab = verifySource(runtime, '序。 律 bad (A 为 命) 为 A 证 确 nonexistent_ident。', '<bad>');
assert.equal(badElab.ok, false);
assert.equal(badElab.stage, 'elab');
console.log('PASS 3: invalid Wen negative control rejected cleanly at elab stage');

// 4. Live negative tamper rejection (programmatic + CLI --tamper-demo).
const tamperApi = runTamperDemo(runtime);
assert.equal(tamperApi.ok, true);
assert.ok(tamperApi.probes.length >= 4);
assert.ok(
  tamperApi.probes.some((p) => p.rust_code === 'E-CERT-BAD-CHECKSUM' && p.wen_code === 'E-CERT-BAD-CHECKSUM'),
  'Checksum tamper must trigger E-CERT-BAD-CHECKSUM on both kernels',
);
assert.ok(
  tamperApi.probes.some((p) => p.rust_code === 'E-CERT-ROOT-MISMATCH' && p.wen_code === 'E-CERT-ROOT-MISMATCH'),
  'Swapped valid goal must trigger E-CERT-ROOT-MISMATCH on both kernels',
);

const tamperCli = JSON.parse(runCli(['--tamper-demo']));
assert.equal(tamperCli.ok, true);
assert.equal(tamperCli.probes.length, tamperApi.probes.length);
console.log(`PASS 4: ${tamperCli.probes.length}/${tamperCli.probes.length} tamper probes rejected identically by both kernels`);

// 5. --file verification on existing wen-becoming & wen-meta modules.
for (const rel of ['daoli-wasm/wen-becoming/验界.wen', 'daoli-wasm/wen-meta/层次代数.wen']) {
  const fileApi = verifyFile(runtime, path.join(repoRoot, rel));
  assert.equal(fileApi.ok, true, `${rel} must verify`);
  assert.equal(fileApi.agree, true);

  const fileCli = JSON.parse(runCli(['--file', rel, '--json']));
  assert.equal(fileCli.ok, true, `CLI --file ${rel} must verify`);
  assert.equal(fileCli.goal_origin, 'daoli-goal');
  assert.equal(fileCli.agree, true);
  assert.equal(fileCli.op2.agree, true);
}
console.log('PASS 5: --file verification passed on wen-becoming/验界.wen and wen-meta/层次代数.wen');

// 6. --audit-m5 offline cold-read verifier + boundary surfaces.
const auditCli = JSON.parse(runCli(['--audit-m5', '--json']));
assert.equal(auditCli.ok, true);
assert.equal(auditCli.frozen_kernel.bytes, FROZEN_KERNEL_BYTES);
assert.equal(auditCli.frozen_kernel.sha256, FROZEN_KERNEL_SHA256);
assert.equal(auditCli.wen_kernel.imports, 0);
assert.equal(auditCli.wen_kernel.floats, 0);
assert.ok(auditCli.module_count >= 12, `Expected >= 12 existing .wen modules, got ${auditCli.module_count}`);
assert.equal(auditCli.passed_count, auditCli.module_count);
assert.ok(auditCli.tamper_controls.every((t) => t.both_rejected && t.agree_on_rejection));
assert.equal(auditCli.boundaries.rule2, 'NEVER_CERTIFIED_BY_FINITE_LOGS');
assert.ok(auditCli.boundaries.world_gap.includes('验 ⊭'));
assert.ok(auditCli.boundaries.normative_gap.includes('独 ⊭'));
console.log(
  `PASS 6: --audit-m5 verified ${auditCli.passed_count}/${auditCli.module_count} modules + ${auditCli.tamper_controls.length} tamper controls`,
);

// 7. --eval CLI and piped interactive REPL smoke test.
const evalCli = JSON.parse(
  runCli(['--eval', '序。 律 id (A 为 命) (h 为 A) 为 A 证 确 h。', '--json']),
);
assert.equal(evalCli.ok, true);
assert.equal(evalCli.agree, true);

const replOut = runCli(
  ['--json'],
  ':preset identity\n:boundaries\n:quit\n',
);
assert.ok(replOut.includes('"goal_origin": "daoli-goal"'));
assert.ok(replOut.includes('NEVER_CERTIFIED_BY_FINITE_LOGS'));
console.log('PASS 7: --eval and interactive piped REPL verified');
console.log('ALL WEN3 REPL TESTS PASSED');
