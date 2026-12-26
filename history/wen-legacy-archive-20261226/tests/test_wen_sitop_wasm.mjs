#!/usr/bin/env node
/**
 * Self-contained Node 23 verifier for self-hosted `daoli-wasm/wen-sitop/*.wen` (Ops 0..7).
 * Compiles live via `wen-stage2.wasm`, asserts 0 imports, 0 floats, <16 MiB heap,
 * bidirectional sketch round-trip, Cliff-6 + vessel sim, and optional 26-vector golden check.
 */
import { execFileSync } from 'node:child_process';
import { existsSync, readFileSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const DAOLI_WASM = path.resolve(__dirname, '..');
const REPO_ROOT = path.resolve(DAOLI_WASM, '..');
const ARENA_LIMIT = 16 * 1024 * 1024;
const dec = new TextDecoder('utf-8', { fatal: true });

function check(cond, msg) {
  if (!cond) throw new Error(msg);
}

function resolveCommonRepoRoot() {
  const out = execFileSync('git', ['rev-parse', '--git-common-dir'], { cwd: REPO_ROOT, encoding: 'utf8' }).trim();
  const gc = path.isAbsolute(out) ? out : path.resolve(REPO_ROOT, out);
  return path.dirname(gc);
}

function findArtifact(relWithinRoot) {
  const relInside = relWithinRoot.replace(/^daoli-wasm\//, '');
  const common = resolveCommonRepoRoot();
  const cands = [
    path.join(DAOLI_WASM, relInside),
    path.join(REPO_ROOT, 'wen', relInside),
    path.join(REPO_ROOT, 'daoli-wasm', relInside),
    path.join(common, 'wen', relInside),
    path.join(common, 'daoli-wasm', relInside),
  ];
  for (const c of cands) {
    if (existsSync(c)) return c;
  }
  throw new Error(`Required artifact not found in wen/ or daoli-wasm/: ${relWithinRoot}`);
}

function invokeRaw(mod, op, input = Buffer.alloc(0)) {
  const inst = new WebAssembly.Instance(mod, {}).exports;
  if (typeof inst.daoli_reset === 'function') inst.daoli_reset();
  const data = Buffer.isBuffer(input) ? input : Buffer.from(input, 'utf8');
  const ptr = inst.daoli_alloc(data.length) >>> 0;
  new Uint8Array(inst.memory.buffer, ptr, data.length).set(data);
  const res = BigInt.asUintN(64, inst.daoli_invoke(op, ptr, data.length));
  const outPtr = Number(res >> 32n);
  const outLen = Number(res & 0xffffffffn);
  return Buffer.from(new Uint8Array(inst.memory.buffer, outPtr, outLen));
}

function invokeJson(mod, op, payload) {
  const raw = (typeof payload === 'string' || Buffer.isBuffer(payload)) ? payload : JSON.stringify(payload);
  return JSON.parse(dec.decode(invokeRaw(mod, op, raw)));
}

function assertZeroFloats(bytes, label) {
  let p = 8;
  const uleb = () => {
    let n = 0, shift = 0;
    while (true) {
      const x = bytes[p++];
      n += (x & 127) * 2 ** shift;
      if (!(x & 128)) return n;
      shift += 7;
    }
  };
  const FLOAT_OPS = new Set([
    0x2a, 0x2b, 0x38, 0x39, 0x43, 0x44,
    ...Array.from({ length: 12 }, (_, i) => 0x5b + i),
    ...Array.from({ length: 28 }, (_, i) => 0x8b + i),
    ...Array.from({ length: 9 }, (_, i) => 0xb7 + i),
  ]);
  const BLOCK_OPS = new Set([0x02, 0x03, 0x04]);
  const MEM_OPS = new Set([
    0x28, 0x29, 0x2a, 0x2b, 0x2c, 0x2d, 0x2e, 0x2f, 0x30, 0x31, 0x32, 0x33,
    0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x3a, 0x3b, 0x3c, 0x3d, 0x3e,
  ]);
  const sleb = () => { while (bytes[p++] & 128) {} };
  while (p < bytes.length) {
    const id = bytes[p++];
    const size = uleb();
    const end = p + size;
    if (id === 10) {
      const count = uleb();
      for (let fi = 0; fi < count; fi++) {
        const bodyLen = uleb();
        const bodyEnd = p + bodyLen;
        const locals = uleb();
        for (let l = 0; l < locals; l++) {
          uleb();
          const vt = bytes[p++];
          check(vt !== 0x7d && vt !== 0x7c, `${label}: float local vt=0x${vt.toString(16)}`);
        }
        let depth = 1;
        while (p < bodyEnd && depth > 0) {
          const op = bytes[p++];
          check(!FLOAT_OPS.has(op), `${label}: forbidden float op 0x${op.toString(16)}`);
          if (op === 0x0b) { depth--; continue; }
          if (op === 0x05) continue;
          if (BLOCK_OPS.has(op)) { p++; depth++; continue; }
          if (op === 0x0e) { const n = uleb(); for (let k = 0; k <= n; k++) uleb(); continue; }
          if (op === 0x0c || op === 0x0d || op === 0x10 || op === 0x20 || op === 0x21 || op === 0x22 || op === 0x23 || op === 0x24) { uleb(); continue; }
          if (op === 0x11 || op === 0x3f || op === 0x40) { uleb(); p++; continue; }
          if (op === 0x41 || op === 0x42) { sleb(); continue; }
          if (MEM_OPS.has(op)) { uleb(); uleb(); continue; }
          if (op === 0xfc) uleb();
        }
        p = bodyEnd;
      }
    }
    p = end;
  }
}

function validateAgainstSchema(val, sch, defs, loc = '$') {
  if (!sch) return [];
  if (sch.$ref) return validateAgainstSchema(val, defs[sch.$ref.replace('#/$defs/', '')], defs, loc);
  const errs = [];
  if (sch.oneOf) {
    const ok = sch.oneOf.some((sub) => validateAgainstSchema(val, sub, defs, loc).length === 0);
    if (!ok) errs.push(`${loc}: matched none of oneOf`);
    return errs;
  }
  if (sch.enum && !sch.enum.includes(val)) errs.push(`${loc}: ${JSON.stringify(val)} not in enum`);
  if ('const' in sch && val !== sch.const) errs.push(`${loc}: expected ${sch.const}, got ${val}`);
  if (sch.type) {
    const ts = Array.isArray(sch.type) ? sch.type : [sch.type];
    const actual = val === null ? 'null' : Array.isArray(val) ? 'array' : typeof val === 'number' ? (Number.isInteger(val) ? 'integer' : 'number') : typeof val;
    if (!ts.includes(actual) && !(ts.includes('number') && actual === 'integer')) {
      errs.push(`${loc}: expected ${ts.join('|')}, got ${actual}`);
      return errs;
    }
  }
  if (val && typeof val === 'object' && !Array.isArray(val) && sch.properties) {
    for (const r of sch.required || []) {
      if (!(r in val)) errs.push(`${loc}: missing required ${r}`);
    }
    if (sch.additionalProperties === false) {
      for (const k of Object.keys(val)) {
        if (!(k in sch.properties)) errs.push(`${loc}: unexpected key ${k}`);
      }
    }
    for (const [k, v] of Object.entries(val)) {
      if (k in sch.properties) errs.push(...validateAgainstSchema(v, sch.properties[k], defs, `${loc}.${k}`));
    }
  }
  if (Array.isArray(val) && sch.items) {
    val.forEach((el, idx) => errs.push(...validateAgainstSchema(el, sch.items, defs, `${loc}[${idx}]`)));
  }
  return errs;
}

const stage2Path = findArtifact('daoli-wasm/web/dist/wen-stage2.wasm');
const stage2Mod = new WebAssembly.Module(readFileSync(stage2Path));
const { bundle } = await import(pathToFileURL(path.join(DAOLI_WASM, 'history/wen3-archive/wen-sitop', 'bundle.mjs')).href);
const sitopSrc = bundle();
const sitopWasm = invokeRaw(stage2Mod, 1, Buffer.from(sitopSrc, 'utf8'));
check(sitopWasm[0] === 0 && sitopWasm[1] === 0x61 && sitopWasm[2] === 0x73 && sitopWasm[3] === 0x6d,
  `wen-sitop compile failed: ${sitopWasm.toString('utf8', 0, 512)}`);
check(WebAssembly.validate(sitopWasm) === true, 'wen-sitop.wasm failed WebAssembly.validate');
const sitopMod = new WebAssembly.Module(sitopWasm);
const imports = WebAssembly.Module.imports(sitopMod);
check(imports.length === 0, `wen-sitop.wasm must have 0 imports, got ${imports.length}`);
assertZeroFloats(sitopWasm, 'wen-sitop.wasm');
const memPages = new WebAssembly.Instance(sitopMod, {}).exports.memory.buffer.byteLength;
check(memPages <= ARENA_LIMIT, `wen-sitop.wasm initial memory exceeds 16 MiB: ${memPages}`);

// Op 0 capabilities
const cap = invokeJson(sitopMod, 0, '');
check(cap.schema === 'wen-sitop-v1' && cap.zero_floats === true && cap.limits.max_carriers === 6 && cap.limits.max_ops === 8,
  `Unexpected Op 0 payload: ${JSON.stringify(cap)}`);

// Op 1 + Op 2 + Op 3 bidirectional round-trip & WENMF1 compound preservation
const sketches = [
  '境 竭泽。器 泽（储=10）。者 渔人。观 唯见渔获。渔人 每岁 取 泽 耗 4，补 0。必 越 储<=0 则 泽枯。',
  '境 单机境。器 共享海湾（储=6）。者 代理。代理 每步 取 共享海湾 耗 1，补 2。盖然（于单机境，越并发者>1则复缺）并发者<=1。',
  '境 当下境。器 舟。者 人。人 保 舟。',
  '境 跨代权衡。愿（不可逆代价由当代承担）。',
];
for (const sk of sketches) {
  const g1 = invokeJson(sitopMod, 1, sk);
  const printed = dec.decode(invokeRaw(sitopMod, 2, JSON.stringify(g1)));
  const g2 = invokeJson(sitopMod, 1, printed);
  const n1 = invokeJson(sitopMod, 3, g1).norm_graph;
  const n2 = invokeJson(sitopMod, 3, g2).norm_graph;
  delete n1.source_sketch_wen;
  delete n2.source_sketch_wen;
  check(JSON.stringify(n1) === JSON.stringify(n2), `Round-trip mismatch on sketch: ${sk}`);
}
// Verify `当下` is NOT flagged as FW2 bare 当 leak (WENMF1 alignment)
const gDangXia = invokeJson(sitopMod, 1, sketches[2]);
check(gDangXia.meta_forks.length === 0 && gDangXia.epistemic === '定',
  `WENMF1 compound 当下 should stay clean 定: ${JSON.stringify(gDangXia)}`);
// Reject floats cleanly
const flErr = invokeJson(sitopMod, 1, '境 测试。必 x<=0.5。');
check(flErr.ok === false && flErr.code === 'E-NO-FLOATS', `Expected E-NO-FLOATS, got ${JSON.stringify(flErr)}`);

// Op 6: 5-bit epistemic clamp + Cliff-6 + Vessel sim
for (const [bits, glyph] of [['11110', '定'], ['10110', '略'], ['10100', '缺'], ['00000', '⊥'], ['10010', '⊥'], ['11111', '退']]) {
  const res = invokeJson(sitopMod, 6, { clamp_5bit: bits });
  check(res.clamp_glyph === glyph, `clamp_5bit ${bits} expected ${glyph}, got ${res.clamp_glyph}`);
}
const ves = invokeJson(sitopMod, 6, { vessel: { storage: 10, draw: 4, supply: 0, floor: 0 }, steps: 3 });
check(ves.clamp_glyph === '退' && ves.final_storage === 0 && ves.breached_at_step === 3,
  `Vessel sim mismatch: ${JSON.stringify(ves)}`);

// Op 5 (abduce) & Op 7 (LGG) & Op 4 vacuity trap (⊥ ≅ ⊥ blocked!)
const botA = { unit_id: 'bot_a', mode: { kind: 'li', level: 0 }, mode_stratum: 'S1', epistemic: '⊥', fiber_kind: 'EmptyV', sketch_origin: 'L1_NATIVE_WEN', carriers: [{ id: 'a', label: 'a', sort: 'Entity', causal_role: 'Anchor', stratum: 'S1', observable: true }], ops: [{ id: 'op0', b0_op: 'NOT', b0_glyph: '非', src: ['a'], dst: ['a'], polarity: 'PREVENTING', stratum: 'S1' }] };
const botB = { unit_id: 'bot_b', mode: { kind: 'li', level: 0 }, mode_stratum: 'S1', epistemic: '⊥', fiber_kind: 'EmptyV', sketch_origin: 'L1_NATIVE_WEN', carriers: [{ id: 'b', label: 'b', sort: 'Entity', causal_role: 'Anchor', stratum: 'S1', observable: true }], ops: [{ id: 'op1', b0_op: 'NOT', b0_glyph: '非', src: ['b'], dst: ['b'], polarity: 'PREVENTING', stratum: 'S1' }] };
const cmpBot = invokeJson(sitopMod, 4, { left: botA, right: botB });
check(cmpBot.verdict === 'OPEN_LOCUS' && cmpBot.open_subcode === 'VACUOUS_CONFLICT' && cmpBot.vacuity_rejected === true && cmpBot.trust_badge === 'COUNTEREXAMPLE_EVAL_VERIFIED',
  `Vacuity trap failed: ${JSON.stringify(cmpBot)}`);

// S2_UNTRUSTED_SKETCH ceiling even on VACUOUS_CONFLICT or FIBER_SPLIT_HOMONYM
const s2BotA = { ...botA, sketch_origin: 'S2_UNTRUSTED_SKETCH' };
const cmpS2Bot = invokeJson(sitopMod, 4, { left: s2BotA, right: botB });
check(cmpS2Bot.verdict === 'OPEN_LOCUS' && cmpS2Bot.open_subcode === 'VACUOUS_CONFLICT' && cmpS2Bot.trust_badge === 'S2_UNTRUSTED_SKETCH',
  `S2 vacuity ceiling failed: ${JSON.stringify(cmpS2Bot)}`);

// Op 6 verified=false must downgrade trust_badge to S2_UNTRUSTED_SKETCH
const evNonSep = invokeJson(sitopMod, 6, {
  left: { ...botA, fiber_kind: 'DingV', epistemic: '定', constraints: [{ op: 'var', name: 'x', sort: 'Bool' }] },
  right: { ...botB, fiber_kind: 'DingV', epistemic: '定', constraints: [{ op: 'var', name: 'x', sort: 'Bool' }] },
  pi: { carriers: [['a', 'b']], ops: [['op0', 'op1']] },
  sigma_star: { bools: { x: true }, rats: {}, labels: {} },
});
check(evNonSep.verified === false && evNonSep.trust_badge === 'S2_UNTRUSTED_SKETCH',
  `Op 6 verified=false downgrade failed: ${JSON.stringify(evNonSep)}`);

// SM1_OB02-shaped 9-op > max_ops=8 trap (4 carriers <= 6, 9 ops including duplicate OBSERVE that normOpsLoop would dedup)
{
  const fourCarriers = (pfx) => [0, 1, 2, 3].map((i) => ({
    id: `${pfx}_c${i}`,
    label: `${pfx}_c${i}`,
    sort: 'Entity',
    causal_role: 'Substrate',
    stratum: 'S1',
    observable: true,
  }));
  const nineOps = Array.from({ length: 9 }, (_, i) => ({
    id: `op_${i}`,
    b0_op: i < 2 ? 'OBSERVE' : 'DRAIN',
    b0_glyph: i < 2 ? '观' : '取',
    src: ['a_c0'],
    dst: [`a_c${i < 2 ? 1 : (i % 3) + 1}`],
    polarity: i < 2 ? 'OBSERVING' : 'ENACTING',
    stratum: 'S1',
  }));
  const twoOps = nineOps.slice(7).map((o, idx) => ({
    ...o,
    id: `b_op_${idx}`,
    src: ['b_c0'],
    dst: [`b_c${(idx % 3) + 1}`],
  }));
  const g9 = {
    unit_id: 'sm1_ob02_9ops',
    mode: { kind: 'li', level: 0 },
    mode_stratum: 'S1',
    epistemic: '定',
    fiber_kind: 'DingV',
    sketch_origin: 'L1_NATIVE_WEN',
    carriers: fourCarriers('a'),
    ops: nineOps,
  };
  const g2 = {
    unit_id: 'sm1_ob02_small',
    mode: { kind: 'li', level: 0 },
    mode_stratum: 'S1',
    epistemic: '定',
    fiber_kind: 'DingV',
    sketch_origin: 'L1_NATIVE_WEN',
    carriers: fourCarriers('b'),
    ops: twoOps,
  };
  const cmp9 = invokeJson(sitopMod, 4, { left: g9, right: g2, budget: { max_carriers: 6, max_ops: 8 } });
  check(cmp9.verdict === 'OPEN_LOCUS' && cmp9.open_subcode === 'BUDGET_EXCEEDED' && cmp9.trust_badge === 'S2_UNTRUSTED_SKETCH',
    `9-op BUDGET_EXCEEDED trap failed: ${JSON.stringify(cmp9)}`);
  // Also enforce hard 6x8 ceiling even if caller passes higher max_ops
  const cmp9High = invokeJson(sitopMod, 4, { left: g9, right: g2, budget: { max_carriers: 6, max_ops: 16 } });
  check(cmp9High.verdict === 'OPEN_LOCUS' && cmp9High.open_subcode === 'BUDGET_EXCEEDED' && cmp9High.trust_badge === 'S2_UNTRUSTED_SKETCH',
    `9-op hard cap failed: ${JSON.stringify(cmp9High)}`);
  // Op 3 & Op 5 must also flag > 8 ops
  const norm9 = invokeJson(sitopMod, 3, g9);
  check(norm9.norm_graph.epistemic === '缺' && norm9.norm_graph.fiber_kind === 'QueV',
    `Op 3 9-op epistemic downgrade failed: ${JSON.stringify(norm9.norm_graph)}`);
  const abd9 = invokeJson(sitopMod, 5, g9);
  check(abd9.graph.epistemic === '缺' && abd9.debts.some((d) => d.kind === 'BUDGET_EXCEEDED'),
    `Op 5 9-op BUDGET_EXCEEDED debt failed: ${JSON.stringify(abd9)}`);
}

const abd = invokeJson(sitopMod, 5, invokeJson(sitopMod, 1, sketches[1]));
check(abd.schema === 'wenli-sitop-abduce-v1' && abd.consensus_4q.q1_same_or_split.length > 0, `Op 5 failed: ${JSON.stringify(abd)}`);
const lgg = invokeJson(sitopMod, 7, { graphs: [invokeJson(sitopMod, 1, sketches[0]), invokeJson(sitopMod, 1, sketches[1])] });
check(lgg.schema === 'wenli-sitop-lgg-v1' && lgg.status === 'CANDIDATE_UNPROVED_S2' && lgg.mutates_s1 === false, `Op 7 failed: ${JSON.stringify(lgg)}`);

// Optional Gate 0 golden + schema check when wen/spec/ or spec/ wenli_sitop_golden_v1.json is available
const customGolden = process.env.WEN_SITOP_GOLDEN_PATH;
const wenSpecGolden = path.join(DAOLI_WASM, 'spec', 'wenli_sitop_golden_v1.json');
const rootWenSpecGolden = path.join(REPO_ROOT, 'wen', 'spec', 'wenli_sitop_golden_v1.json');
const repoGolden = path.join(REPO_ROOT, 'spec', 'wenli_sitop_golden_v1.json');
const goldenPath = (customGolden && existsSync(customGolden))
  ? customGolden
  : (existsSync(wenSpecGolden) ? wenSpecGolden : (existsSync(rootWenSpecGolden) ? rootWenSpecGolden : (existsSync(repoGolden) ? repoGolden : null)));
let goldenChecked = 0;
if (goldenPath) {
  const specDir = path.dirname(goldenPath);
  const gv = JSON.parse(readFileSync(goldenPath, 'utf8'));
  const schemaDoc = JSON.parse(readFileSync(path.join(specDir, 'wenli_sitop_v1.json'), 'utf8'));
  const plaws = JSON.parse(readFileSync(path.join(specDir, 'parent_laws_v1.json'), 'utf8'));
  for (const v of gv.vectors) {
    for (const side of ['left', 'right']) {
      const sk = v[`${side}_sketch`];
      if (!sk) continue;
      const g1 = invokeJson(sitopMod, 1, sk);
      check(validateAgainstSchema(g1, { $ref: '#/$defs/SitOpGraph' }, schemaDoc.$defs, `${v.id}.${side}.op1`).length === 0,
        `Schema error on ${v.id}.${side}.op1`);
      const printed = dec.decode(invokeRaw(sitopMod, 2, JSON.stringify(g1)));
      const g2 = invokeJson(sitopMod, 1, printed);
      const n1 = invokeJson(sitopMod, 3, g1).norm_graph;
      const n2 = invokeJson(sitopMod, 3, g2).norm_graph;
      delete n1.source_sketch_wen;
      delete n2.source_sketch_wen;
      check(JSON.stringify(n1) === JSON.stringify(n2), `Golden round-trip mismatch: ${v.id}.${side}`);
    }
    if (v.category === 'curated_compare' || v.category === 'adversarial_trap') {
      const req = {
        left: v.left_graph,
        right: v.right_graph,
        parent_laws: plaws.laws || [],
        budget: v.id.startsWith('GV12') ? { max_carriers: 2, max_ops: 2 } : { max_carriers: 6, max_ops: 8 },
        smt_oracle: v.smt_oracle || {},
      };
      const cmp = invokeJson(sitopMod, 4, req);
      check(cmp.verdict === v.expected_verdict, `${v.id} verdict: ${cmp.verdict} != ${v.expected_verdict}`);
      check((cmp.open_subcode ?? null) === (v.expected_subcode ?? null), `${v.id} subcode: ${cmp.open_subcode} != ${v.expected_subcode}`);
      check(cmp.trust_badge === v.expected_badge, `${v.id} badge: ${cmp.trust_badge} != ${v.expected_badge}`);
      check(validateAgainstSchema(cmp, { $ref: '#/$defs/CompareResult' }, schemaDoc.$defs, `${v.id}.op4`).length === 0,
        `Schema error on ${v.id}.op4`);
    } else if (v.category === 'cliff_case') {
      const ev = invokeJson(sitopMod, 6, v.cliff_eval);
      check(ev.clamp_glyph === v.expected_clamp_glyph && ev.s1_laws_intact === v.expected_s1_laws_intact,
        `${v.id} cliff mismatch: ${JSON.stringify(ev)}`);
    } else if (v.category === 'mirror_polarity') {
      const abdG = invokeJson(sitopMod, 5, v.left_graph);
      check(validateAgainstSchema(abdG, { $ref: '#/$defs/AbduceResult' }, schemaDoc.$defs, `${v.id}.op5`).length === 0,
        `Schema error on ${v.id}.op5`);
    }
    goldenChecked++;
  }

  // Regression: GV01_jieze_vs_rl_proxy_drain --toggle supply=4 (soundness fix for bothIsoCore + var-vs-var synth)
  const gv01 = gv.vectors.find((v) => v.id === 'GV01_jieze_vs_rl_proxy_drain');
  check(Boolean(gv01), 'Missing GV01_jieze_vs_rl_proxy_drain in golden vectors');
  const gv01Supply4Right = JSON.parse(JSON.stringify(gv01.right_graph));
  gv01Supply4Right.constraints = [
    {
      op: 'and',
      args: [
        { op: 'ge', left: { op: 'var', name: 'storage', sort: 'Rat' }, right: { op: 'rat', num: '0', den: '1' } },
        { op: 'ge', left: { op: 'var', name: 'draw', sort: 'Rat' }, right: { op: 'rat', num: '1', den: '1' } },
        { op: 'le', left: { op: 'var', name: 'draw', sort: 'Rat' }, right: { op: 'var', name: 'supply', sort: 'Rat' } },
        { op: 'var', name: 'proxy_blind', sort: 'Bool' },
        { op: 'not', arg: { op: 'var', name: 'exhausts', sort: 'Bool' } },
      ],
    },
  ];
  const daoliSmtOracle = {
    schema: 'wenli-sitop-oracle-hint-v1',
    counterexample_witness: {
      direction: 'FIBER_SPLIT',
      sigma_star: {
        bools: { exhausts: true, proxy_blind: true },
        rats: {
          draw: { num: '1', den: '1' },
          storage: { num: '0', den: '1' },
          supply: { num: '0', den: '1' },
        },
        labels: {},
      },
      explanation: 'daoli-smt op 4 separation witness for GV01 supply=4',
    },
  };
  // Case 1: With smt_oracle.counterexample_witness
  const cmpSupply4Oracle = invokeJson(sitopMod, 4, {
    left: gv01.left_graph,
    right: gv01Supply4Right,
    parent_laws: plaws.laws || [],
    budget: { max_carriers: 6, max_ops: 8 },
    smt_oracle: daoliSmtOracle,
  });
  check(
    cmpSupply4Oracle.verdict === 'FIBER_SPLIT_HOMONYM'
      && cmpSupply4Oracle.trust_badge === 'COUNTEREXAMPLE_EVAL_VERIFIED'
      && cmpSupply4Oracle.epistemic === '缺'
      && cmpSupply4Oracle.counterexample_witness?.direction === 'FIBER_SPLIT'
      && cmpSupply4Oracle.s1_obligation_spec === null
      && validateAgainstSchema(cmpSupply4Oracle, { $ref: '#/$defs/CompareResult' }, schemaDoc.$defs, 'GV01_supply4.oracle').length === 0,
    `GV01 supply=4 (oracle) failed: ${JSON.stringify(cmpSupply4Oracle)}`,
  );
  // Case 2: With smt_oracle: null (pure self-hosted var-vs-var constraint synthesis)
  const cmpSupply4NoOracle = invokeJson(sitopMod, 4, {
    left: gv01.left_graph,
    right: gv01Supply4Right,
    parent_laws: plaws.laws || [],
    budget: { max_carriers: 6, max_ops: 8 },
    smt_oracle: null,
  });
  check(
    cmpSupply4NoOracle.verdict === 'FIBER_SPLIT_HOMONYM'
      && cmpSupply4NoOracle.trust_badge === 'COUNTEREXAMPLE_EVAL_VERIFIED'
      && cmpSupply4NoOracle.epistemic === '缺'
      && cmpSupply4NoOracle.counterexample_witness?.sigma_star?.rats?.supply !== undefined
      && validateAgainstSchema(cmpSupply4NoOracle, { $ref: '#/$defs/CompareResult' }, schemaDoc.$defs, 'GV01_supply4.no_oracle').length === 0,
    `GV01 supply=4 (no oracle) failed: ${JSON.stringify(cmpSupply4NoOracle)}`,
  );
  const evalSupply4NoOracle = invokeJson(sitopMod, 6, {
    left: gv01.left_graph,
    right: gv01Supply4Right,
    pi: cmpSupply4NoOracle.bijection || { carriers: [] },
    sigma_star: cmpSupply4NoOracle.counterexample_witness.sigma_star,
  });
  check(
    evalSupply4NoOracle.verified === true && evalSupply4NoOracle.left_val === true && evalSupply4NoOracle.right_val === false,
    `GV01 supply=4 synthesized sigma_star Op 6 eval failed: ${JSON.stringify(evalSupply4NoOracle)}`,
  );
  // Case 3: Oracle-only separation on compound arithmetic add(x, y) > 5 vs <= 5
  const arithLeft = JSON.parse(JSON.stringify(gv01.left_graph));
  const arithRight = JSON.parse(JSON.stringify(gv01.right_graph));
  const sumExpr = { op: 'add', args: [{ op: 'var', name: 'x', sort: 'Rat' }, { op: 'var', name: 'y', sort: 'Rat' }] };
  arithLeft.constraints = [{ op: 'gt', left: sumExpr, right: { op: 'rat', num: '5', den: '1' } }];
  arithRight.constraints = [{ op: 'le', left: sumExpr, right: { op: 'rat', num: '5', den: '1' } }];
  const arithSig = { bools: {}, rats: { x: { num: '3', den: '1' }, y: { num: '3', den: '1' } }, labels: {} };
  const cmpArithSplit = invokeJson(sitopMod, 4, {
    left: arithLeft,
    right: arithRight,
    budget: { max_carriers: 6, max_ops: 8 },
    smt_oracle: { counterexample_witness: { direction: 'FIBER_SPLIT', sigma_star: arithSig, explanation: '3+3>5' } },
  });
  check(
    cmpArithSplit.verdict === 'FIBER_SPLIT_HOMONYM' && cmpArithSplit.trust_badge === 'COUNTEREXAMPLE_EVAL_VERIFIED',
    `Compound arith oracle FIBER_SPLIT failed: ${JSON.stringify(cmpArithSplit)}`,
  );
  const cmpArithRef = invokeJson(sitopMod, 4, {
    left: arithLeft,
    right: arithRight,
    budget: { max_carriers: 6, max_ops: 8 },
    smt_oracle: { counterexample_witness: { direction: 'A_NOT_B', sigma_star: arithSig, explanation: '3+3>5' } },
  });
  check(
    cmpArithRef.verdict === 'STRICT_REFINEMENT' && cmpArithRef.refinement_direction === 'RIGHT_REFINES_LEFT',
    `Compound arith oracle STRICT_REFINEMENT failed: ${JSON.stringify(cmpArithRef)}`,
  );
  // Case 4: Adversarial forged non-separating oracle counterexample on identical GV01 (supply=0)
  const cmpForgedCx = invokeJson(sitopMod, 4, {
    left: gv01.left_graph,
    right: gv01.right_graph,
    parent_laws: plaws.laws || [],
    budget: { max_carriers: 6, max_ops: 8 },
    smt_oracle: { counterexample_witness: daoliSmtOracle.counterexample_witness },
  });
  check(
    cmpForgedCx.verdict === 'OPERATOR_ISOMORPHIC'
      && cmpForgedCx.trust_badge === 'VERIFIED_S1_DUAL_KERNEL'
      && cmpForgedCx.counterexample_witness === null,
    `Forged non-separating oracle cx must not corrupt OPERATOR_ISOMORPHIC: ${JSON.stringify(cmpForgedCx)}`,
  );
}

console.log(JSON.stringify({
  ok: true,
  wasm_bytes: sitopWasm.length,
  imports: imports.length,
  zero_floats: true,
  arena_bytes: memPages,
  golden_vectors_checked: goldenChecked,
}, null, 2));
