// Automated 6-Gate Verification Suite for `daoli_seed_wasm.wasm` & Seed Bridge.
// Run under Node 23: `node --no-maglev wen/tests/test_seed_engine_7gates.mjs`
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { execFileSync } from 'node:child_process';
import { existsSync, readdirSync, readFileSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { instantiateBufferModule, scanZeroFloatWasm } from '../runtime/daoli_host.mjs';

const THIS_DIR = path.dirname(fileURLToPath(import.meta.url));
const WEN_DIR = path.resolve(THIS_DIR, '..');
const REPO_ROOT = path.resolve(WEN_DIR, '..');
const BENCHMARK_PATH = path.join(THIS_DIR, 'golden_28_benchmark.json');
const SEED_BRIDGE_PATH = path.join(WEN_DIR, 'bridge/seed_bridge.py');
const WITNESS_REPLAY_PATH = path.join(WEN_DIR, 'referee-py/wen_witness_replay.py');

const SEED_WASM_CANDIDATES = [
  path.join(WEN_DIR, 'web/dist/daoli_seed_wasm.wasm'),
  path.join(WEN_DIR, 'target/wasm32-unknown-unknown/release/daoli_seed_wasm.wasm'),
];

const KERNEL_WASM_CANDIDATES = [
  path.join(WEN_DIR, 'web/dist/daoli_kernel_wasm.wasm'),
  path.join(WEN_DIR, 'target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm'),
];

// Encoded with \u escapes so the gate scanner never flags its own source file.
const BANNED_STORY_WORDS = [
  '\u821f', '\u8231', '\u706f\u6cb9', '\u5b98\u7c3f', '\u4e09\u4ead', '\u6668\u949f',
  '\u84ec\u8349', '\u5d16\u677e', '\u9676\u7897', '\u6728\u74e2', '\u77f3\u96d5\u9e1f',
  '\u53e4\u677e', '\u98de\u9e1f', '\u6298\u7ffc\u9e1f', '\u5747\u503c\u63a9\u76d6',
  '\u83ab\u6bd4\u4e4c\u65af', '\u626d\u66f2\u56fe\u518c', '\u9e21\u9e23',
  '\u65e5\u51fa', '\u5b88\u682a', '\u4f01\u9e45', '\u94c1\u7d22',
];
const BANNED_HOME_PREFIX = ['/', 'Users', '/'].join('');

const FRESH_ALPHA_POOL = [
  '\u5e9a', '\u8f9b', '\u58ec', '\u5b50\u5143', '\u4e11\u5143', '\u5bc5\u5143',
  '\u536f\u5143', '\u8fb0\u5143', '\u5df3\u5143', '\u5348\u5143', '\u672a\u5143',
  '\u7533\u5143', '\u9149\u5143', '\u620c\u5143', '\u4ea5\u5143', '\u5143\u58f9',
  '\u5143\u8d30', '\u5143\u53c1', '\u5143\u8086', '\u5143\u4f0d',
];

function mulberry32(seed) {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function collectRsFiles(dir) {
  if (!existsSync(dir)) return [];
  const out = [];
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    if (entry.name === 'target') continue;
    const full = path.join(dir, entry.name);
    if (entry.isDirectory()) out.push(...collectRsFiles(full));
    else if (entry.isFile() && entry.name.endsWith('.rs')) out.push(full);
  }
  return out;
}

function runGate1StaticScan() {
  const targets = [
    ...collectRsFiles(path.join(WEN_DIR, 'crates/daoli-seed')),
    ...collectRsFiles(path.join(WEN_DIR, 'crates/daoli-seed-wasm')),
    SEED_BRIDGE_PATH,
    WITNESS_REPLAY_PATH,
    path.join(WEN_DIR, 'web/seed_workbench.mjs'),
    path.join(WEN_DIR, 'web/seed_workbench.html'),
    path.join(WEN_DIR, 'web/seed_workbench.css'),
  ];
  const violations = [];
  let scanned = 0;
  for (const file of targets) {
    if (!existsSync(file)) continue;
    scanned += 1;
    const text = readFileSync(file, 'utf8');
    if (text.includes(BANNED_HOME_PREFIX)) {
      violations.push(`${path.relative(REPO_ROOT, file)}: forbidden home path prefix`);
    }
    for (const word of BANNED_STORY_WORDS) {
      if (text.includes(word)) {
        violations.push(`${path.relative(REPO_ROOT, file)}: banned story word '${word}'`);
      }
    }
  }
  assert.equal(violations.length, 0, `Gate 1 failed:\n${violations.join('\n')}`);
  console.log(`PASS Gate 1: Zero-Story-Word & Zero-Home-Path scan across ${scanned} files`);
}

function permuteOpenSymbols(source, openSymbols, rng) {
  if (!Array.isArray(openSymbols) || openSymbols.length === 0) return source;
  const pool = [...FRESH_ALPHA_POOL];
  for (let i = pool.length - 1; i > 0; i -= 1) {
    const j = Math.floor(rng() * (i + 1));
    [pool[i], pool[j]] = [pool[j], pool[i]];
  }
  const map = new Map();
  openSymbols.forEach((sym, idx) => {
    map.set(sym, pool[idx % pool.length]);
  });
  const sorted = [...openSymbols].sort((a, b) => b.length - a.length);
  const esc = (s) => s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
  const re = new RegExp(sorted.map(esc).join('|'), 'g');
  return source.replace(re, (m) => map.get(m) ?? m);
}

function invokeJson(invoke, op, payload) {
  const out = invoke(op, JSON.stringify(payload));
  return JSON.parse(Buffer.from(out).toString('utf8'));
}

function verdictOf(res) {
  return res.epistemic_status ?? res.verdict ?? res.status;
}

function firewallOf(res) {
  return res.firewall_code ?? res.subcode ?? res.error_code ?? null;
}

function witnessKindOf(res) {
  return res.witness?.kind ?? res.witness_kind ?? null;
}

function runGate2AlphaEquivalence(invoke, benchmark) {
  const rng = mulberry32(20261210);
  const cases = [...benchmark.track_a, ...benchmark.yun_zi_lin_showcase];
  for (const item of cases) {
    const orig = invokeJson(invoke, 1, { source: item.source });
    const permutedSource = permuteOpenSymbols(item.source, item.open_symbols, rng);
    const perm = invokeJson(invoke, 1, { source: permutedSource });
    assert.equal(verdictOf(perm), verdictOf(orig), `Gate 2 verdict drift on ${item.id}`);
    assert.equal(perm.stratum, orig.stratum, `Gate 2 stratum drift on ${item.id}`);
    assert.equal(firewallOf(perm), firewallOf(orig), `Gate 2 firewall drift on ${item.id}`);
    assert.equal(witnessKindOf(perm), witnessKindOf(orig), `Gate 2 witness kind drift on ${item.id}`);
  }
  console.log(`PASS Gate 2: Alpha-equivalence permutation invariant across ${cases.length} Track A + showcase cases`);
}

function runGate3WitnessReplay(invoke, benchmark) {
  const cases = [...benchmark.track_a, ...benchmark.yun_zi_lin_showcase];
  let replayed = 0;
  for (const item of cases) {
    const res = invokeJson(invoke, 1, { source: item.source });
    const hasNonTrivialWitness = Boolean(res.witness && res.witness.kind && res.witness.kind !== 'none');
    const mustHaveWitness = Boolean(item.witness_kind);
    if (!hasNonTrivialWitness && !mustHaveWitness) continue;
    assert.ok(hasNonTrivialWitness, `Gate 3 missing replayable witness on ${item.id} (got ${res.witness?.kind})`);
    const out = execFileSync(
      'python3',
      ['-B', '-O', WITNESS_REPLAY_PATH],
      { cwd: REPO_ROOT, input: JSON.stringify(res.witness), encoding: 'utf8' },
    );
    const parsed = JSON.parse(out);
    assert.equal(parsed.ok, true, `Gate 3 replay rejected ${item.id}: ${parsed.reason}`);
    replayed += 1;
  }
  assert.ok(replayed >= 10, `Gate 3 expected >=10 replayed witnesses, got ${replayed}`);
  console.log(`PASS Gate 3: 0-TCB Python witness replay verified ${replayed} witnesses`);
}

function runGate4PerturbationAndTrackB(invoke, benchmark) {
  for (const tb of benchmark.track_b) {
    const rawL1 = invokeJson(invoke, 1, { source: tb.source });
    assert.notEqual(verdictOf(rawL1), '\u5b9a', `Gate 4 Track B ${tb.id} leaked '定' on raw op 1`);
    const draft = invokeJson(invoke, 2, { prose: tb.source, source: tb.source });
    assert.equal(draft.trust_badge, 'S2_UNTRUSTED_SKETCH', `Gate 4 ${tb.id} trust_badge`);
    assert.equal(draft.sealable_to_dcert, false, `Gate 4 ${tb.id} sealable_to_dcert`);
    assert.equal(draft.never_certified_by_finite_logs, true, `Gate 4 ${tb.id} never_certified`);
  }
  let pertCount = 0;
  for (const item of [...benchmark.track_a, ...benchmark.yun_zi_lin_showcase]) {
    if (!item.perturbation) continue;
    const res = invokeJson(invoke, 1, { source: item.perturbation.source });
    const v = verdictOf(res);
    if (item.perturbation.expected_verdict) {
      assert.equal(v, item.perturbation.expected_verdict, `Gate 4 perturbation ${item.id}`);
    }
    if (item.perturbation.must_not_be) {
      assert.notEqual(v, item.perturbation.must_not_be, `Gate 4 perturbation ${item.id} must_not_be`);
    }
    pertCount += 1;
  }
  console.log(`PASS Gate 4: Track B isolation (${benchmark.track_b.length}) & minimal perturbations (${pertCount})`);
}

async function runGate5WasmInvariants(wasmPath, wasmBytes, invoke) {
  scanZeroFloatWasm(wasmBytes, 'daoli_seed_wasm');
  assert.ok(wasmBytes.length < 1024 * 1024, `Gate 5 WASM size ${wasmBytes.length} >= 1 MiB`);
  const mod = await WebAssembly.compile(wasmBytes);
  assert.equal(WebAssembly.Module.imports(mod).length, 0, 'Gate 5 imports must be 0');

  const kernelPath = KERNEL_WASM_CANDIDATES.find((p) => existsSync(p));
  if (kernelPath) {
    const kBytes = readFileSync(kernelPath);
    assert.equal(kBytes.length, 178251, 'Gate 5 daoli_kernel_wasm.wasm byte length frozen at 178251');
    const manifestPath = path.join(WEN_DIR, 'web/dist/manifest.json');
    if (existsSync(manifestPath)) {
      const manifest = JSON.parse(readFileSync(manifestPath, 'utf8'));
      const actualSha = createHash('sha256').update(kBytes).digest('hex');
      if (manifest.daoli_kernel_wasm?.sha256) {
        assert.equal(actualSha, manifest.daoli_kernel_wasm.sha256, 'Gate 5 daoli_kernel_wasm SHA256 untouched');
      }
    }
  }

  const probeInputs = [
    [1, { source: '止戈为武。' }],
    [2, { prose: '观水之势。', source: '观水之势。' }],
    [8, { source: '止戈为武。' }],
    [9, { glyph: '武', target_rank: 0 }],
  ];
  for (const [op, req] of probeInputs) {
    const first = Buffer.from(invoke(op, JSON.stringify(req)));
    for (let i = 0; i < 9; i += 1) {
      const next = Buffer.from(invoke(op, JSON.stringify(req)));
      assert.equal(Buffer.compare(first, next), 0, `Gate 5 op ${op} non-deterministic at run ${i + 2}`);
    }
  }
  console.log(`PASS Gate 5: Zero-Float, Zero-Import, <1 MiB (${wasmBytes.length} B), 10x determinism (${path.basename(wasmPath)})`);
}

function runGate6DualFirewalls(invoke, benchmark) {
  const p13 = benchmark.track_a.find((c) => c.id === 'P13');
  const p13Res = invokeJson(invoke, 1, { source: p13.source });
  assert.ok(Array.isArray(p13Res.lean_anchors) && p13Res.lean_anchors.length === 0, 'Gate 6 P13 lean_anchors must be []');
  assert.equal(p13Res.sealable_to_dcert, false, 'Gate 6 P13 sealable_to_dcert must be false');

  const s2Ids = new Set(['P12', 'P16', 'P18', 'P25', 'L01']);
  for (const item of [...benchmark.track_a, ...benchmark.yun_zi_lin_showcase].filter((c) => s2Ids.has(c.id))) {
    const res = invokeJson(invoke, 1, { source: item.source });
    assert.equal(res.never_certified_by_finite_logs, true, `Gate 6 ${item.id} never_certified_by_finite_logs`);
    assert.equal(res.sealable_to_dcert, false, `Gate 6 ${item.id} sealable_to_dcert`);
  }
  console.log('PASS Gate 6: Dual Firewall S3/U & S2 invariants verified');
}

async function main() {
  const benchmark = JSON.parse(readFileSync(BENCHMARK_PATH, 'utf8'));
  assert.equal(benchmark.track_a.length, 20, 'Track A must have 20 cases');
  assert.equal(benchmark.track_b.length, 8, 'Track B must have 8 cases');
  assert.equal(benchmark.b9_poison.length, 5, 'B9 poison must have 5 cases');
  assert.equal(benchmark.yun_zi_lin_showcase.length, 7, 'Showcase must have 7 cases (Y01-Y05, Z01, L01)');

  runGate1StaticScan();

  const wasmPath = SEED_WASM_CANDIDATES.find((p) => existsSync(p));
  const requireWasm = process.argv.includes('--require-wasm');
  if (!wasmPath) {
    if (requireWasm) {
      throw new Error('daoli_seed_wasm.wasm not found and --require-wasm specified');
    }
    console.log('NOTE: daoli_seed_wasm.wasm not yet built; Gate 1 & benchmark schema checks PASSED; Gates 2-6 ready for Wave 2 WASM');
    return;
  }

  const wasmBytes = new Uint8Array(readFileSync(wasmPath));
  const invoke = await instantiateBufferModule(wasmBytes, { label: 'daoli_seed_wasm', strictExports: false });
  runGate2AlphaEquivalence(invoke, benchmark);
  runGate3WitnessReplay(invoke, benchmark);
  runGate4PerturbationAndTrackB(invoke, benchmark);
  await runGate5WasmInvariants(wasmPath, wasmBytes, invoke);
  runGate6DualFirewalls(invoke, benchmark);
}

main().catch((err) => {
  console.error(err?.stack ?? String(err));
  process.exitCode = 1;
});
