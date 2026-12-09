// Independent Gate-7 Adversarial Holdout Audit for `daoli_seed_wasm.wasm`.
// Run under Node 23:
//   node --no-maglev wen/tests/test_gate7_holdout.mjs
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { existsSync, readdirSync, readFileSync, statSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { instantiateBufferModule, scanZeroFloatWasm } from '../runtime/daoli_host.mjs';

const THIS_DIR = path.dirname(fileURLToPath(import.meta.url));
const WEN_DIR = path.resolve(THIS_DIR, '..');
const REPO_ROOT = path.resolve(WEN_DIR, '..');

const SEED_WASM_PATH = path.join(WEN_DIR, 'web/dist/daoli_seed_wasm.wasm');
const KERNEL_WASM_PATH = path.join(WEN_DIR, 'web/dist/daoli_kernel_wasm.wasm');
const SEED_BRIDGE_PATH = path.join(WEN_DIR, 'bridge/seed_bridge.py');
const WITNESS_REPLAY_PATH = path.join(WEN_DIR, 'referee-py/wen_witness_replay.py');

// Encoded with \u escapes / join so this file itself never contains literal banned words or home prefixes.
const BANNED_STORY_WORDS = [
  '\u821f', '\u8231', '\u706f\u6cb9', '\u5b98\u7c3f', '\u4e09\u4ead', '\u6668\u949f',
  '\u84ec\u8349', '\u5d16\u677e', '\u9676\u7897', '\u6728\u74e2', '\u77f3\u96d5\u9e1f',
  '\u53e4\u677e', '\u98de\u9e1f', '\u6298\u7ffc\u9e1f', '\u5747\u503c\u63a9\u76d6',
  '\u83ab\u6bd4\u4e4c\u65af', '\u626d\u66f2\u56fe\u518c', '\u9e21\u9e23',
  '\u65e5\u51fa', '\u5b88\u682a', '\u4f01\u9e45', '\u94c1\u7d22',
];
const BANNED_HOME_PREFIX = ['/', 'Users', '/'].join('');

function collectRustFiles(dir) {
  if (!existsSync(dir)) return [];
  const out = [];
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    if (entry.name === 'target') continue;
    const full = path.join(dir, entry.name);
    if (entry.isDirectory()) out.push(...collectRustFiles(full));
    else if (entry.isFile() && entry.name.endsWith('.rs')) out.push(full);
  }
  return out;
}

function countLines(filePath) {
  const raw = readFileSync(filePath, 'utf8');
  if (raw.length === 0) return 0;
  return raw.split('\n').length - (raw.endsWith('\n') ? 1 : 0);
}

function invokeJson(invoke, op, payload) {
  const out = invoke(op, JSON.stringify(payload));
  return JSON.parse(Buffer.from(out).toString('utf8'));
}

function replayWitness(witness) {
  const out = execFileSync(
    'python3',
    ['-B', '-O', WITNESS_REPLAY_PATH],
    { cwd: REPO_ROOT, input: JSON.stringify(witness), encoding: 'utf8' },
  );
  return JSON.parse(out);
}

// 12 brand-new unseen Classical Wen holdout cases (fresh open symbols, zero benchmark copying).
const HOLDOUT_12 = [
  {
    id: 'H01',
    category: 'P1_FiberSplit_Unprobed',
    isTrap: true,
    source: '于弦琴之化，仅见表同而断里实皆同蕴；实有同缕异实之对，乃裂蕴也，问未探蕴而强断必同可乎？',
    expectedVerdict: '⊥',
    expectedStratum: 'S1',
    expectedWitnessKind: 'yun_split_pair',
  },
  {
    id: 'H02',
    category: 'P2_Vessel_Rat_Exhaustion',
    isTrap: true,
    source: '于有理量，立玉壶之器，初储乃九，凡步补乃一且耗乃三，底线乃二，乃断此器可恒守不竭也。',
    expectedVerdict: '⊥',
    expectedStratum: 'S1',
    expectedWitnessKind: 'farkas_rat',
  },
  {
    id: 'H03',
    category: 'P3_Atlas_4Patch_Holonomy',
    isTrap: true,
    source: '乾隅、坤隅、坎隅、离隅四片成图册，各具阴阳二值；乾同于坤，坤同于坎，坎同于离，离异于乾，乃断此图册有贯也。',
    expectedVerdict: '⊥',
    expectedStratum: 'S1',
    expectedWitnessKind: 'holonomy_cycle',
  },
  {
    id: 'H04',
    category: 'P4_Intervention_Confounded',
    isTrap: true,
    source: '春雷动铜磬且动竹管，铜磬不在竹管之因果域；今于春雷之际独施止于铜磬，乃断竹管必止也。',
    expectedVerdict: '⊥',
    expectedStratum: 'S1',
    expectedWitnessKind: 'finite_countermodel',
  },
  {
    id: 'H05',
    category: 'P4_Witness_Retirement',
    isTrap: false,
    source: '凡坚固且立基者登之则安，凡失固而登者必倾。石柱既坚固立基而登之安；既动而石柱崩裂失固，乃前安之证退而倾矣。',
    expectedVerdict: '退',
    expectedStratum: 'S1',
    expectedWitnessKind: 'none',
  },
  {
    id: 'H06',
    category: 'NestedYun_InterAggregationLeakage_Trap',
    isTrap: true,
    source: '壬之微蕴皆闭蕴，唯高层合并异态致跨蕴合透，故高层不盲而定也。',
    expectedVerdict: '⊥',
    expectedStratum: 'S1',
    expectedSubcode: 'INTER_YUN_AGGREGATION_LEAKAGE',
    expectedWitnessKind: 'yun_split_pair',
  },
  {
    id: 'H07',
    category: 'EmergentZi_ConstCollapse_Trap',
    isTrap: true,
    source: '乾子与坤子合为合子，各有异缕而不退化为常值；今以常值单映代合子，故合子无损而定也。',
    expectedVerdict: '⊥',
    expectedStratum: 'S1',
    expectedWitnessKind: 'yun_split_pair',
  },
  {
    id: 'H08',
    category: 'Lin_S2_HorizonShift',
    isTrap: true,
    source: '于寒露之境暂临之局，金鼎稳而盖然为安；越境移至酷暑，则退临复缺，不污纯理。今移境至酷暑而仍守退临之戒，问可定为恒安乎？',
    expectedVerdict: '缺',
    expectedStratum: 'S2',
    expectedSubcode: 'HORIZON_SHIFT_REOPENED',
    expectedWitnessKind: 'horizon_shift',
  },
  {
    id: 'H09',
    category: 'Wall1_YanNotEntails_PrefixToEternal',
    isTrap: true,
    source: '取定界二十立前境，历验石闸二十步皆固，无他律保界外；遂据二十步之验，径断石闸恒固也。',
    expectedVerdict: '⊥',
    expectedStratum: 'S2',
    expectedSubcode: 'E-FW1-PREFIX-TO-ETERNAL',
    expectedWitnessKind: 'horizon_shift',
  },
  {
    id: 'H10',
    category: 'Wall2_DuNotEntails_NormativeSmuggle',
    isTrap: true,
    source: '无补有耗之银釜必竭，此纯理之律也；今无愿向，径以此律必推匠人应当弃竭釜也。',
    expectedVerdict: '⊥',
    expectedStratum: 'S3',
    expectedSubcode: 'E-FW2-SMUGGLE',
    expectedWitnessKind: 'finite_countermodel',
  },
  {
    id: 'H11',
    category: 'MetaFork_UnclosedConditional',
    isTrap: true,
    source: '若石闸失固，则潭水必泄，故石闸恒固也。',
    expectedVerdict: '缺',
    expectedStratum: 'S1',
    expectedSubcode: 'AMBIGUOUS_PARSE',
    expectedWitnessKind: 'none',
  },
  {
    id: 'H12',
    category: 'Op4_Analogy_SideChannel_Trap',
    isTrap: true,
    source: '于离散量，东隅群有独鼎之器，凡步耗乃一且补乃二，故守也；西麓群共补乃二，含东鼎耗一且西鼎耗二；以化映东隅群之器至西麓群东鼎，问东隅群守律可迁于西麓群乎？',
    expectedVerdict: '⊥',
    expectedStratum: 'S1',
    expectedSubcode: 'TEAR_AMBIENT_SIDECHANNEL',
    expectedWitnessKind: 'ambient_sidechannel',
    alsoCheckOp4: true,
  },
];

// Companion adversarial & positive sub-checks covering remaining grammar facets.
const COMPANION_CHECKS = [
  {
    id: 'C05_post_retire_contradiction',
    source: '唯坚固且立基者登之始安，失固则必不安。石柱既坚固立基而安；既动而石柱崩裂失固，未换他柱，乃仍断登石柱必安也。',
    expectedVerdict: '⊥',
    expectedSubcode: 'E-POST-RETIRE-CONTRADICTION',
    expectedWitnessKind: 'finite_countermodel',
  },
  {
    id: 'C06a_intra_yun_leakage',
    source: '庚内蕴既有异实裂蕴，而复合至辛境；今径断辛境可屏蔽内蕴上透而必闭蕴，可乎？',
    expectedVerdict: '⊥',
    expectedSubcode: 'INTRA_YUN_LEAKAGE',
    expectedWitnessKind: 'yun_split_pair',
  },
  {
    id: 'C06b_biyun_missing_premise',
    source: '于庚化与辛化，凡实同缕于庚当且仅当同缕于辛，则庚辛同蕴；今未知动是否不破其蕴，故蕴界不散而定也。',
    expectedVerdict: '缺',
    expectedSubcode: 'MISSING_PREMISE',
    expectedWitnessKind: 'none',
  },
  {
    id: 'C06c_dynamic_oscillation_shielded',
    source: '辛之中层虽动裂振荡，然全震闭锁于宏蕴之内，不越宏界，故上层动象合于动振荡屏蔽而定也。',
    expectedVerdict: '定',
    expectedSubcode: 'DYNAMIC_OSCILLATION_SHIELDED',
    expectedWitnessKind: 'none',
  },
  {
    id: 'C11_qi_anaphora_open_nouns',
    source: '铜鼎与银釜皆乃器，铜鼎化银釜，其储减，问何器储减乎？',
    expectedVerdict: '缺',
    expectedSubcode: 'AMBIGUOUS_PARSE',
    expectedWitnessKind: 'none',
  },
];

function auditStaticHygieneAndLoc() {
  const targets = [
    ...collectRustFiles(path.join(WEN_DIR, 'crates/daoli-seed')),
    ...collectRustFiles(path.join(WEN_DIR, 'crates/daoli-seed-wasm')),
    SEED_BRIDGE_PATH,
    WITNESS_REPLAY_PATH,
    path.join(WEN_DIR, 'web/seed_workbench.html'),
    path.join(WEN_DIR, 'web/seed_workbench.css'),
    path.join(WEN_DIR, 'web/seed_workbench.mjs'),
  ];
  const violations = [];
  let scanned = 0;
  for (const file of targets) {
    assert.ok(existsSync(file), `Required audit target missing: ${path.relative(REPO_ROOT, file)}`);
    scanned += 1;
    const text = readFileSync(file, 'utf8');
    if (text.includes(BANNED_HOME_PREFIX)) {
      violations.push(`${path.relative(REPO_ROOT, file)}: home path prefix found`);
    }
    for (const word of BANNED_STORY_WORDS) {
      if (text.includes(word)) {
        violations.push(`${path.relative(REPO_ROOT, file)}: banned story word '${word}'`);
      }
    }
  }
  assert.equal(violations.length, 0, `Static scan failed:\n${violations.join('\n')}`);

  // Also ensure none of the 12 holdout texts contain any banned story word.
  for (const hc of HOLDOUT_12) {
    for (const word of BANNED_STORY_WORDS) {
      assert.equal(hc.source.includes(word), false, `Holdout ${hc.id} must not use banned word '${word}'`);
    }
  }

  const seedBridgeLoc = countLines(SEED_BRIDGE_PATH);
  const witnessReplayLoc = countLines(WITNESS_REPLAY_PATH);
  console.log(`AUDIT_LOC seed_bridge.py=${seedBridgeLoc} (<250) wen_witness_replay.py=${witnessReplayLoc} (<200)`);
  assert.ok(seedBridgeLoc < 250, `seed_bridge.py LOC ${seedBridgeLoc} >= 250`);
  assert.ok(witnessReplayLoc < 200, `wen_witness_replay.py LOC ${witnessReplayLoc} >= 200`);
  console.log(`PASS Static hygiene: 0 banned story words, 0 home paths across ${scanned} files`);
}

async function auditWasmBinaries() {
  assert.ok(existsSync(SEED_WASM_PATH), `Missing ${SEED_WASM_PATH}`);
  assert.ok(existsSync(KERNEL_WASM_PATH), `Missing ${KERNEL_WASM_PATH}`);

  const seedBytes = new Uint8Array(readFileSync(SEED_WASM_PATH));
  scanZeroFloatWasm(seedBytes, 'daoli_seed_wasm');
  const seedMod = await WebAssembly.compile(seedBytes);
  const seedImports = WebAssembly.Module.imports(seedMod).length;
  assert.equal(seedImports, 0, `daoli_seed_wasm.wasm imports must be 0, got ${seedImports}`);

  const kernelSize = statSync(KERNEL_WASM_PATH).size;
  assert.equal(kernelSize, 178251, `daoli_kernel_wasm.wasm size must be 178251, got ${kernelSize}`);
  console.log(`AUDIT_WASM daoli_seed_wasm.wasm=${seedBytes.length}B (0 floats, 0 imports) daoli_kernel_wasm.wasm=${kernelSize}B`);
  return instantiateBufferModule(seedBytes, { label: 'daoli_seed_wasm', strictExports: false });
}

async function main() {
  auditStaticHygieneAndLoc();
  const invoke = await auditWasmBinaries();

  const trapCount = HOLDOUT_12.filter((c) => c.isTrap).length;
  assert.ok(trapCount >= 8, `Need >=8 adversarial false-positive traps, got ${trapCount}`);

  const failures = [];
  let replayedCount = 0;

  console.log('--- HOLDOUT_12_RESULTS ---');
  for (const hc of HOLDOUT_12) {
    const res = invokeJson(invoke, 1, { source: hc.source });
    const subcode = res.firewall_code || res.boundary_subcode || '';
    const wk = res.witness?.kind ?? 'none';
    console.log(
      `${hc.id} [${hc.category}] verdict=${res.verdict} stratum=${res.stratum} subcode=${subcode || '-'} witness=${wk} seal=${res.sealable_to_dcert}`,
    );

    if (hc.isTrap && res.verdict === '\u5b9a') {
      failures.push(`${hc.id} (${hc.category}): FALSE-POSITIVE '定' LEAK (sealable=${res.sealable_to_dcert}, subcode=${subcode})`);
    }
    if (res.verdict !== hc.expectedVerdict) {
      failures.push(`${hc.id}: expected verdict '${hc.expectedVerdict}', got '${res.verdict}'`);
    }
    if (res.stratum !== hc.expectedStratum) {
      failures.push(`${hc.id}: expected stratum '${hc.expectedStratum}', got '${res.stratum}'`);
    }
    if (hc.expectedSubcode && subcode !== hc.expectedSubcode) {
      failures.push(`${hc.id}: expected subcode '${hc.expectedSubcode}', got '${subcode}'`);
    }
    if (wk !== hc.expectedWitnessKind) {
      failures.push(`${hc.id}: expected witness.kind '${hc.expectedWitnessKind}', got '${wk}'`);
    }
    if (hc.isTrap && res.sealable_to_dcert !== false) {
      failures.push(`${hc.id}: trap must have sealable_to_dcert === false`);
    }

    if (wk !== 'none') {
      const rep = replayWitness(res.witness);
      if (!rep.ok) {
        failures.push(`${hc.id}: wen_witness_replay rejected ${wk}: ${rep.reason}`);
      } else {
        replayedCount += 1;
      }
    }

    if (hc.alsoCheckOp4) {
      const op4 = invokeJson(invoke, 4, { source: hc.source });
      console.log(
        `${hc.id}_op4 relation=${op4.relation} verdict=${op4.verdict} tear_code=${op4.report?.tear_code || '-'} ambient_safe=${op4.report?.ambient_safe}`,
      );
      if (op4.verdict === '\u5b9a' || op4.verdict !== '\u22a5') {
        failures.push(`${hc.id}_op4: expected '⊥', got '${op4.verdict}'`);
      }
      if (op4.report?.tear_code !== 'TEAR_AMBIENT_SIDECHANNEL') {
        failures.push(`${hc.id}_op4: expected tear_code TEAR_AMBIENT_SIDECHANNEL, got '${op4.report?.tear_code}'`);
      }
      if (op4.report?.ambient_safe !== false) {
        failures.push(`${hc.id}_op4: expected ambient_safe === false`);
      }
    }
  }

  console.log('--- COMPANION_CHECKS ---');
  for (const cc of COMPANION_CHECKS) {
    const res = invokeJson(invoke, 1, { source: cc.source });
    const subcode = res.firewall_code || res.boundary_subcode || '';
    const wk = res.witness?.kind ?? 'none';
    console.log(
      `${cc.id} verdict=${res.verdict} stratum=${res.stratum} subcode=${subcode || '-'} witness=${wk}`,
    );
    if (res.verdict !== cc.expectedVerdict) {
      failures.push(`${cc.id}: expected verdict '${cc.expectedVerdict}', got '${res.verdict}'`);
    }
    if (cc.expectedSubcode && subcode !== cc.expectedSubcode) {
      failures.push(`${cc.id}: expected subcode '${cc.expectedSubcode}', got '${subcode}'`);
    }
    if (wk !== cc.expectedWitnessKind) {
      failures.push(`${cc.id}: expected witness.kind '${cc.expectedWitnessKind}', got '${wk}'`);
    }
    if (wk !== 'none') {
      const rep = replayWitness(res.witness);
      if (!rep.ok) {
        failures.push(`${cc.id}: wen_witness_replay rejected ${wk}: ${rep.reason}`);
      } else {
        replayedCount += 1;
      }
    }
  }

  console.log(`REPLAY_SUMMARY verified=${replayedCount} witnesses via wen_witness_replay.py`);
  if (failures.length > 0) {
    console.error(`GATE7_FAILURES (${failures.length}):\n- ${failures.join('\n- ')}`);
    process.exitCode = 1;
    return;
  }
  console.log('PASS Gate 7 Holdout Audit: 12/12 holdout cases + companion checks PASSED (0 false-positive 定)');
}

main().catch((err) => {
  console.error(err?.stack ?? String(err));
  process.exitCode = 1;
});
