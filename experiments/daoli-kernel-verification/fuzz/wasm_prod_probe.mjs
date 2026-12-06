#!/usr/bin/env node
// Production WASM runtime differential & boundary probe for PRC5/PRC11.
// Strictly EXACT_LEAN=0: probes already-built release WASM binaries via daoli_host.mjs.
// Zero floats, zero node:assert, zero hardcoded machine paths.

import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, readFileSync, statSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { createDaoliHost, toUint8Array, validateContractModule } from '../../../daoli-wasm/runtime/daoli_host.mjs';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const REPO = path.resolve(HERE, '../../..');
const REQUIRED_WASMS = Object.freeze([
  'daoli_stage0_wasm.wasm',
  'daoli_core_wasm.wasm',
  'daoli_kernel_wasm.wasm',
]);
const DEFAULT_SEED = 0x505243500008n;
const utf8Encoder = new TextEncoder();
const utf8Decoder = new TextDecoder('utf-8', { fatal: true });

function check(condition, message) {
  if (!condition) {
    throw new Error(message);
  }
}

function deepEqualJson(a, b) {
  if (a === b) return true;
  if (typeof a !== typeof b || a === null || b === null) return false;
  if (Array.isArray(a) || Array.isArray(b)) {
    if (!Array.isArray(a) || !Array.isArray(b) || a.length !== b.length) return false;
    for (let i = 0; i < a.length; i += 1) {
      if (!deepEqualJson(a[i], b[i])) return false;
    }
    return true;
  }
  if (typeof a === 'object') {
    const ka = Object.keys(a).sort();
    const kb = Object.keys(b).sort();
    if (!deepEqualJson(ka, kb)) return false;
    for (const k of ka) {
      if (!deepEqualJson(a[k], b[k])) return false;
    }
    return true;
  }
  return false;
}

function parseArgs(argv) {
  let wasmDir = null;
  let seed = DEFAULT_SEED;
  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i];
    if (arg === '--wasm-dir') {
      i += 1;
      check(i < argv.length, '--wasm-dir requires a directory path');
      wasmDir = path.resolve(argv[i]);
    } else if (arg.startsWith('--wasm-dir=')) {
      wasmDir = path.resolve(arg.slice('--wasm-dir='.length));
    } else if (arg === '--seed') {
      i += 1;
      check(i < argv.length, '--seed requires an integer literal');
      seed = BigInt(argv[i]);
    } else if (arg.startsWith('--seed=')) {
      seed = BigInt(arg.slice('--seed='.length));
    } else if (arg === '--help' || arg === '-h') {
      process.stdout.write(
        'Usage: node --no-maglev wasm_prod_probe.mjs [--wasm-dir DIR] [--seed INT]\n',
      );
      process.exit(0);
    } else {
      throw new Error(`Unknown argument: ${arg}`);
    }
  }
  return { wasmDir, seed };
}

function hasAllWasms(dir) {
  return REQUIRED_WASMS.every((name) => existsSync(path.join(dir, name)));
}

function resolveGitCommonRoot() {
  try {
    const common = execFileSync('git', ['rev-parse', '--git-common-dir'], {
      cwd: REPO,
      encoding: 'utf8',
      stdio: ['ignore', 'pipe', 'ignore'],
    }).trim();
    if (!common) return null;
    const resolved = path.isAbsolute(common) ? common : path.resolve(REPO, common);
    return path.dirname(resolved);
  } catch {
    return null;
  }
}

function resolveWasmDir(explicitDir) {
  if (explicitDir) {
    check(hasAllWasms(explicitDir), `Missing production WASMs in --wasm-dir: ${explicitDir}`);
    return { dir: explicitDir, source: 'cli_wasm_dir' };
  }
  const roots = [{ root: REPO, prefix: 'repo' }];
  const commonRoot = resolveGitCommonRoot();
  if (commonRoot && commonRoot !== REPO) {
    roots.push({ root: commonRoot, prefix: 'git_common' });
  }
  for (const { root, prefix } of roots) {
    const distDir = path.join(root, 'daoli-wasm', 'web', 'dist');
    const relDir = path.join(root, 'daoli-wasm', 'target', 'wasm32-unknown-unknown', 'release');
    const hasDist = hasAllWasms(distDir);
    const hasRel = hasAllWasms(relDir);
    if (hasDist && hasRel) {
      const distMtime = statSync(path.join(distDir, 'daoli_kernel_wasm.wasm')).mtimeMs;
      const relMtime = statSync(path.join(relDir, 'daoli_kernel_wasm.wasm')).mtimeMs;
      if (distMtime >= relMtime) {
        return { dir: distDir, source: `${prefix}_web_dist` };
      }
      return { dir: relDir, source: `${prefix}_release_target` };
    }
    if (hasDist) return { dir: distDir, source: `${prefix}_web_dist` };
    if (hasRel) return { dir: relDir, source: `${prefix}_release_target` };
  }
  throw new Error(
    `Unable to locate ${REQUIRED_WASMS.join(', ')}; pass --wasm-dir or populate daoli-wasm/web/dist`,
  );
}

function createDirModuleLoader(wasmDir) {
  const fileMap = {
    core: 'daoli_core_wasm.wasm',
    kernel: 'daoli_kernel_wasm.wasm',
    stage0: 'daoli_stage0_wasm.wasm',
  };
  return async ({ module }) => {
    const filename = fileMap[module];
    check(Boolean(filename), `Unsupported module alias: ${module}`);
    const filePath = path.join(wasmDir, filename);
    const st = statSync(filePath);
    const bytes = new Uint8Array(readFileSync(filePath));
    return {
      bytes,
      cacheKey: `${filename}:${st.size}:${Math.trunc(st.mtimeMs)}`,
      strictExports: true,
    };
  };
}

function decodeB64(b64) {
  const buf = Buffer.from(b64, 'base64');
  return new Uint8Array(buf.buffer, buf.byteOffset, buf.byteLength);
}

function decodeText(b64) {
  return utf8Decoder.decode(decodeB64(b64));
}

function decodeJson(b64) {
  return JSON.parse(decodeText(b64));
}

async function invokeRaw(host, module, op, input) {
  const req = { action: 'invoke', module, op };
  if (typeof input === 'string') {
    req.text = input;
  } else if (input instanceof Uint8Array || Buffer.isBuffer(input)) {
    req.input_b64 = Buffer.from(input).toString('base64');
  } else if (input !== undefined && input !== null) {
    req.text = JSON.stringify(input);
  }
  const res = await host.handleRequest(req);
  check(res.ok === true, `${module} op ${op} host failure: ${JSON.stringify(res.error ?? res)}`);
  check(res.imports === 0 && res.zero_floats === true, `${module} op ${op} violated 0-import/0-float contract`);
  return res;
}

// ---------------------------------------------------------------------------
// Deterministic DCERT v1 wire encoder (no external fixture dependency)
// ---------------------------------------------------------------------------

function u32(n) {
  const b = Buffer.alloc(4);
  b.writeUInt32LE(n >>> 0, 0);
  return b;
}

function strWire(s) {
  const raw = Buffer.from(s, 'utf8');
  return Buffer.concat([u32(raw.length), raw]);
}

function taintWire(stratum, offers = [], effVars = []) {
  return Buffer.concat([
    Buffer.from([stratum]),
    u32(offers.length), ...offers.map(u32),
    u32(effVars.length), ...effVars.map(u32),
  ]);
}

const S1 = taintWire(1);
const L0 = Buffer.from([0]);
const L1 = Buffer.from([1, 0]);
const LSucc = (l) => Buffer.concat([Buffer.from([1]), l]);
const LMax = (a, b) => Buffer.concat([Buffer.from([2]), a, b]);
const LIMax = (a, b) => Buffer.concat([Buffer.from([3]), a, b]);
const LParam = (p) => Buffer.concat([Buffer.from([4]), u32(p)]);

const TSort = (l) => Buffer.concat([Buffer.from([0]), l]);
const TVar = (i) => Buffer.concat([Buffer.from([1]), u32(i)]);
const TConst = (id, lvls = [], effs = []) => Buffer.concat([
  Buffer.from([2]), u32(id), u32(lvls.length), ...lvls, u32(effs.length), ...effs,
]);
const TPi = (role, dom, cod, domEff = S1, latentEff = S1) =>
  Buffer.concat([Buffer.from([3, role]), domEff, latentEff, dom, cod]);
const TLam = (role, dom, body, domEff = S1, capEff = S1) =>
  Buffer.concat([Buffer.from([4, role]), domEff, capEff, dom, body]);
const TApp = (f, a) => Buffer.concat([Buffer.from([5]), f, a]);
const TLet = (dom, val, body) => Buffer.concat([Buffer.from([6]), dom, val, body]);

function encodeConstraints(constraints = []) {
  const parts = [u32(constraints.length)];
  for (const [paramIdx, levelBytes] of constraints) {
    parts.push(u32(paramIdx), levelBytes);
  }
  return Buffer.concat(parts);
}

function declDefWire({
  id,
  name,
  levelParams = 0,
  effParams = 0,
  eff = S1,
  totality = 0,
  transparent = false,
  constraints = [],
  ty,
  val,
}) {
  return Buffer.concat([
    Buffer.from([1]),
    u32(id),
    strWire(name),
    u32(levelParams),
    u32(effParams),
    eff,
    Buffer.from([totality, transparent ? 1 : 0]),
    encodeConstraints(constraints),
    ty,
    val,
  ]);
}

function declIndWire({
  id,
  name,
  levelParams = 0,
  effParams = 0,
  eff = S1,
  numParams = 0,
  recId,
  recName,
  constraints = [],
  ty,
  ctors,
}) {
  return Buffer.concat([
    Buffer.from([3]),
    u32(id),
    strWire(name),
    u32(levelParams),
    u32(effParams),
    eff,
    u32(numParams),
    u32(1),
    u32(recId),
    strWire(recName),
    encodeConstraints(constraints),
    ty,
    u32(ctors.length),
    ...ctors.flatMap(([cid, cname, cty]) => [u32(cid), strWire(cname), cty]),
  ]);
}

function sealBundle(rootId, decls) {
  const payload = Buffer.concat([
    Buffer.from('DCERT\x01', 'ascii'),
    u32(1),
    u32(rootId),
    u32(decls.length),
    ...decls,
  ]);
  return Buffer.concat([payload, createHash('sha256').update(payload).digest()]);
}

// ---------------------------------------------------------------------------
// 4A.prod_wasm_erasure (daoli_stage0_wasm.wasm)
// ---------------------------------------------------------------------------

async function probe_4a_prod_wasm_erasure(host) {
  let checks = 0;
  let passed = 0;
  let mvpCompilations = 0;
  let tailCallCompilations = 0;
  let anfAudits = 0;

  const metaRes = await invokeRaw(host, 'stage0', 4, '');
  const meta = decodeJson(metaRes.result_b64);
  checks += 1;
  check(
    meta.stage === 'stage0' &&
      meta.version === 1 &&
      meta.zero_wasi === true &&
      deepEqualJson(meta.profiles, ['mvp', 'tail-call']),
    `Unexpected stage0 metadata: ${JSON.stringify(meta)}`,
  );
  passed += 1;

  async function compileAndRun(source, profileOp, runtimeInput = new Uint8Array(0)) {
    const comp = await invokeRaw(host, 'stage0', profileOp, source);
    if (comp.kind !== 'compiled_wasm') {
      throw new Error(`Expected compiled_wasm for op ${profileOp}, got ${decodeText(comp.result_b64)}`);
    }
    if (profileOp === 1) mvpCompilations += 1;
    else tailCallCompilations += 1;
    const wasmBytes = decodeB64(comp.result_b64);
    await validateContractModule(wasmBytes, { label: `stage0-op${profileOp}`, strictExports: false });
    const execRes = await host.handleRequest({
      action: 'exec_bytes',
      wasm_b64: comp.result_b64,
      op: 0,
      runtime_input: runtimeInput,
      execute: true,
    });
    return { wasmBytes, execRes };
  }

  // Trailing-proof thunks, Acc.rec callbacks, Fin bounds, and S1/S2 preservation across both profiles.
  const execCases = [
    {
      name: 'trailing_proof_discarded_false_elim',
      source: 'fn main(){let f=lam(h:False){return False.elim(h);};return 42;}',
      expectedI64: '42',
    },
    {
      name: 'trailing_proof_discarded_false_rec',
      source: 'fn main(){let f=lam(h:False){return False.rec(h);};return 42;}',
      expectedI64: '42',
    },
    {
      name: 'trailing_proof_delayed_thunk_unforced',
      source: 'fn f(x:i64,h:True){return div(x,0);}fn main(){let waiting=f(42);return 42;}',
      expectedI64: '42',
    },
    {
      name: 'trailing_proof_saturated_thunk',
      source: 'fn f(x:i64,h:True){return add(x,2);}fn main(){let waiting=f(40);return waiting(proof);}',
      expectedI64: '42',
    },
    {
      name: 'trailing_proof_captured_thunk',
      source: 'fn main(){let x=40;let f=lam(y:i64,h:True){return add(x,y);};let k=f(2);return k(proof);}',
      expectedI64: '42',
    },
    {
      name: 'fin_valid_bound_nat',
      source: 'fn main(){return Fin.mk(42,43);}',
      expectedUtf8: '42',
    },
    {
      name: 'fin_valid_big_nat_bound',
      source: 'fn main() -> Nat { Fin.val(Fin.mk(36893488147419103239,36893488147419103240)) }',
      expectedUtf8: '36893488147419103239',
    },
    {
      name: 'acc_rec_callback_count_42',
      source: 'fn main(){return Acc.rec(lam(n:i64,go:Closure){return if(eq(n,0),0,add(1,go(sub(n,1))));},42);}',
      expectedI64: '42',
    },
    {
      name: 'acc_rec_sum_10',
      source: 'fn main(){return Acc.rec(lam(n:i64,go:Closure){return if(eq(n,0),0,add(n,go(sub(n,1))));},10);}',
      expectedI64: '55',
    },
    {
      name: 'fw2_clean_s1',
      source: 'fn main(){return add(20,22);}',
      expectedI64: '42',
    },
  ];

  for (const profileOp of [1, 2]) {
    for (const tc of execCases) {
      checks += 1;
      const { execRes } = await compileAndRun(tc.source, profileOp);
      check(execRes.ok === true, `${tc.name} (op=${profileOp}) failed: ${JSON.stringify(execRes)}`);
      if (tc.expectedI64 !== undefined) {
        check(execRes.result_i64 === tc.expectedI64, `${tc.name} (op=${profileOp}): got ${execRes.result_i64}`);
      }
      if (tc.expectedUtf8 !== undefined) {
        check(execRes.result_utf8 === tc.expectedUtf8, `${tc.name} (op=${profileOp}): got ${execRes.result_utf8}`);
      }
      passed += 1;
    }

    // Forced trailing-proof worker must really trap when saturated with proof.
    checks += 1;
    const { execRes: trapRes } = await compileAndRun(
      'fn f(x:i64,h:True){return div(x,0);}fn main(){let k=f(42);return k(proof);}',
      profileOp,
    );
    check(trapRes.ok === false, `forced trailing proof should trap (op=${profileOp})`);
    passed += 1;
  }

  // Fin out-of-bounds must be rejected before erasure across compile & audit ops.
  for (const [label, src] of [
    ['fin_equal_bound', 'fn main(){return fin(42,42);}'],
    ['fin_gt_bound', 'fn main(){return Fin.mk(5,3);}'],
    ['fin_big_equal_bound', 'fn main(){return Fin.mk(36893488147419103239,36893488147419103239);}'],
  ]) {
    for (const op of [1, 2, 3]) {
      checks += 1;
      const res = await invokeRaw(host, 'stage0', op, src);
      check(res.kind === 'raw', `${label} op=${op} unexpectedly compiled`);
      const body = decodeJson(res.result_b64);
      check(body.error?.code === 'E-FIN:BOUND', `${label} op=${op}: got ${JSON.stringify(body)}`);
      passed += 1;
    }
  }

  // FW2 taint preservation across erasure (`op 3` ANF audit + executable lowering).
  const taintCases = [
    {
      name: 'fw2_dead_let_taint',
      source: 'fn main(){let p=taint(7,proof);return 0;}',
      expectedEff: { stratum: 'S2', offers: [7], eff_vars: [] },
      expectedI64: '0',
    },
    {
      name: 'fw2_erased_prop_arg_taint',
      source: 'fn f(x:i64,h:True){return x;}fn main(){return f(0,taint(8,proof));}',
      expectedEff: { stratum: 'S2', offers: [8], eff_vars: [] },
      expectedI64: '0',
    },
    {
      name: 'fw2_closure_capture_taint',
      source: 'fn main(){let x=taint(9,1);let f=lam(y:i64){return add(x,y);};return f(0);}',
      expectedEff: { stratum: 'S2', offers: [9], eff_vars: [] },
      expectedI64: '1',
    },
    {
      name: 'fw2_callee_propagation_taint',
      source: 'fn f(){return taint(10,42);}fn main(){return f();}',
      expectedEff: { stratum: 'S2', offers: [10], eff_vars: [] },
      expectedI64: '42',
    },
    {
      name: 'fw2_clean_s1',
      source: 'fn main(){return add(20,22);}',
      expectedEff: { stratum: 'S1', offers: [], eff_vars: [] },
      expectedI64: '42',
    },
  ];

  for (const tc of taintCases) {
    checks += 1;
    const auditRes = await invokeRaw(host, 'stage0', 3, tc.source);
    anfAudits += 1;
    const audit = decodeJson(auditRes.result_b64);
    const mainFn = audit.functions.find((f) => f.name === 'main');
    check(Boolean(mainFn), `${tc.name}: missing main in ANF audit`);
    check(
      deepEqualJson(mainFn.anf_eff, tc.expectedEff),
      `${tc.name}: expected ${JSON.stringify(tc.expectedEff)}, got ${JSON.stringify(mainFn.anf_eff)}`,
    );
    check(mainFn.nodes.every((n) => Boolean(n.anf_eff)), `${tc.name}: node missing anf_eff`);
    for (const profileOp of [1, 2]) {
      const { execRes } = await compileAndRun(tc.source, profileOp);
      check(execRes.ok === true && execRes.result_i64 === tc.expectedI64, `${tc.name} op=${profileOp} failed`);
    }
    passed += 1;
  }

  // Binder type effect + Phase4B JSON de Bruijn scope preservation across erasure.
  checks += 1;
  const phase4Json = {
    schema_id: 'prc-zh-grammar-v1',
    version: 1,
    phase4b_hooks: [
      {
        tag: 'FunctionDecl',
        id: 'main',
        totality: 'partial',
        params: [],
        ret: { tag: 'NamedTy', id: 'Nat' },
        body: {
          tag: 'Term',
          node: {
            tag: 'Let',
            ty: {
              tag: 'NamedTy',
              id: 'Nat',
              effect: { stratum: 'S2', offers: [17], eff_vars: [2] },
            },
            value: { tag: 'Term', node: { tag: 'Rat', num: '42', den: '1' } },
            body: { tag: 'Term', node: { tag: 'Bound', index: 0 } },
          },
        },
      },
    ],
  };
  const jsonAudit = decodeJson((await invokeRaw(host, 'stage0', 3, phase4Json)).result_b64);
  anfAudits += 1;
  check(
    deepEqualJson(jsonAudit.functions.find((f) => f.name === 'main').anf_eff, {
      stratum: 'S2',
      offers: [17],
      eff_vars: [2],
    }),
    `Phase4B binder effect lost: ${JSON.stringify(jsonAudit)}`,
  );
  passed += 1;

  // Real wen-ucic-v1 dcert lowering through daoli_stage0_wasm: valid S1 Nat + rejected ill-typed dcert.
  const natInd = declIndWire({
    id: 1,
    name: 'DNat',
    recId: 4,
    recName: 'DNat.rec',
    ty: TSort(L1),
    ctors: [
      [2, 'zero', TConst(1)],
      [3, 'succ', TPi(3, TConst(1), TConst(1))],
    ],
  });
  const natTwo = TApp(TConst(3), TApp(TConst(3), TConst(2)));
  const validUcicCert = sealBundle(10, [
    natInd,
    declDefWire({ id: 10, name: 'two', ty: TConst(1), val: natTwo }),
  ]);
  const badUcicCert = sealBundle(10, [
    natInd,
    declDefWire({ id: 10, name: 'bad_nat', ty: TConst(1), val: TSort(L0) }),
  ]);

  checks += 1;
  const ucicOkPayload = JSON.stringify({
    schema_id: 'wen-ucic-v1',
    version: 1,
    certificate: Array.from(validUcicCert),
  });
  const ucicAudit = decodeJson((await invokeRaw(host, 'stage0', 3, ucicOkPayload)).result_b64);
  anfAudits += 1;
  check(ucicAudit.kernel_checked === true, `wen-ucic-v1 not kernel_checked: ${JSON.stringify(ucicAudit)}`);
  check(
    ucicAudit.functions.every((f) => f.anf_eff.stratum === 'S1' && f.anf_eff.offers.length === 0),
    `wen-ucic-v1 stratum drift: ${JSON.stringify(ucicAudit)}`,
  );
  for (const profileOp of [1, 2]) {
    const { execRes } = await compileAndRun(ucicOkPayload, profileOp);
    check(execRes.ok === true && execRes.result_utf8 === '2', `wen-ucic-v1 op=${profileOp} got ${JSON.stringify(execRes)}`);
  }
  passed += 1;

  checks += 1;
  const ucicBadPayload = JSON.stringify({
    schema_id: 'wen-ucic-v1',
    version: 1,
    certificate: Array.from(badUcicCert),
  });
  const ucicBadRes = decodeJson((await invokeRaw(host, 'stage0', 1, ucicBadPayload)).result_b64);
  check(
    ucicBadRes.error?.code === 'E-KERNEL-TYPE-MISMATCH',
    `wen-ucic-v1 ill-typed dcert expected E-KERNEL-TYPE-MISMATCH, got ${JSON.stringify(ucicBadRes)}`,
  );
  passed += 1;

  const entry = await host.getInvoker({ module: 'stage0' });
  return {
    campaign: '4A.prod_wasm_erasure',
    module: 'daoli_stage0_wasm.wasm',
    byte_length: entry.byteLength,
    imports: 0,
    zero_floats: true,
    trials: checks,
    passed,
    failed: checks - passed,
    mvp_compilations: mvpCompilations,
    tail_call_compilations: tailCallCompilations,
    anf_audits: anfAudits,
  };
}

// ---------------------------------------------------------------------------
// 4B.prod_wasm_exact_arithmetic (daoli_core_wasm.wasm op 5 & op 6)
// ---------------------------------------------------------------------------

function bigAbs(n) {
  return n < 0n ? -n : n;
}

function bigGcd(a, b) {
  let x = bigAbs(a);
  let y = bigAbs(b);
  while (y !== 0n) {
    const r = x % y;
    x = y;
    y = r;
  }
  return x;
}

function oracleRatNorm(num, den) {
  if (den === 0n) return null;
  if (num === 0n) return { tag: 'Rat', num: '0', den: '1' };
  const sign = (num < 0n) !== (den < 0n) ? -1n : 1n;
  const an = bigAbs(num);
  const ad = bigAbs(den);
  const g = bigGcd(an, ad);
  return {
    tag: 'Rat',
    num: ((sign * an) / g).toString(),
    den: (ad / g).toString(),
  };
}

function splitMix64(state) {
  let x = BigInt.asUintN(64, state + 0x9e3779b97f4a7c15n);
  const nextState = x;
  x = BigInt.asUintN(64, (x ^ (x >> 30n)) * 0xbf58476d1ce4e5b9n);
  x = BigInt.asUintN(64, (x ^ (x >> 27n)) * 0x94d049bb133111ebn);
  x = BigInt.asUintN(64, x ^ (x >> 31n));
  return [nextState, x];
}

function genBigSigned(rngState, maxLimbs) {
  let s = rngState;
  let w;
  [s, w] = splitMix64(s);
  const limbs = Number(w % BigInt(maxLimbs)) + 1;
  let acc = 0n;
  for (let i = 0; i < limbs; i += 1) {
    [s, w] = splitMix64(s);
    acc = (acc << 30n) + (w & ((1n << 30n) - 1n));
  }
  [s, w] = splitMix64(s);
  if ((w & 1n) === 1n && acc !== 0n) acc = -acc;
  return [s, acc];
}

function genPositiveBig(rngState, maxLimbs) {
  let s = rngState;
  let v;
  [s, v] = genBigSigned(s, maxLimbs);
  v = bigAbs(v);
  if (v === 0n) v = 1n;
  return [s, v];
}

async function probe_4b_prod_wasm_exact_arithmetic(host, seed) {
  let checks = 0;
  let passed = 0;
  let op5Calls = 0;
  let op6Calls = 0;

  async function callCore(op, payload) {
    if (op === 5) op5Calls += 1;
    if (op === 6) op6Calls += 1;
    const res = await invokeRaw(host, 'core', op, payload);
    return decodeJson(res.result_b64);
  }

  // Canonicalization and strict validation checks on op 5
  const strictRejects = [
    ['negative_zero_strict', { mode: 'strict', num: '-0', den: '1' }, 'E-RAT-UNREDUCED'],
    ['noncanonical_zero_strict', { mode: 'strict', num: '0', den: '2' }, 'E-RAT-UNREDUCED'],
    ['unreduced_2_4_strict', { mode: 'strict', num: '2', den: '4' }, 'E-RAT-UNREDUCED'],
    ['negative_den_strict', { mode: 'strict', num: '1', den: '-2' }, 'E-RAT-NEGATIVE-DEN'],
    ['div_by_zero_strict', { mode: 'strict', num: '1', den: '0' }, 'E-DIV-ZERO'],
    ['div_by_zero_norm', { mode: 'normalize', num: '1', den: '0' }, 'E-DIV-ZERO'],
    [
      'noncanonical_operand_negative_zero',
      { mode: 'add', a: { tag: 'Rat', num: '-0', den: '1' }, b: '1/2' },
      'E-RAT-UNREDUCED',
    ],
    [
      'noncanonical_operand_unreduced',
      { mode: 'mul', a: { tag: 'Rat', num: '4', den: '6' }, b: '3/2' },
      'E-RAT-UNREDUCED',
    ],
    ['div_by_zero_op', { mode: 'div', a: '7/13', b: '0/1' }, 'E-DIV-ZERO'],
    ['digits_over_1024_rejected', { mode: 'normalize', num: '9'.repeat(1025), den: '1' }, 'E-LIMIT:DIGITS'],
  ];

  for (const [label, req, code] of strictRejects) {
    checks += 1;
    const out = await callCore(5, req);
    check(out.error?.code === code, `${label}: expected ${code}, got ${JSON.stringify(out)}`);
    passed += 1;
  }

  // Normalization cases (coprime reduction, negative denominator normalization, -0 -> 0/1)
  const normCases = [
    ['2', '-4', '-1', '2'],
    ['-6', '-9', '2', '3'],
    ['-0', '5', '0', '1'],
    ['0', '-7', '0', '1'],
    ['-0', '-13', '0', '1'],
    ['10000000000000000000000000000000000000070', '2000000000000000000000000000000000000014', '5', '1'],
  ];
  for (const [num, den, expNum, expDen] of normCases) {
    checks += 1;
    const out = await callCore(5, { mode: 'normalize', num, den });
    check(
      deepEqualJson(out, { tag: 'Rat', num: expNum, den: expDen }),
      `normalize(${num}/${den}): got ${JSON.stringify(out)}`,
    );
    passed += 1;
  }

  // Big-denominator & multi-limb exact arithmetic cases + deterministic splitMix64 differential corpus
  const fixedPairs = [
    [
      1n,
      (1n << 128n) + 15n,
      -1n,
      (1n << 128n) + 51n,
    ],
    [
      BigInt('9'.repeat(180)),
      BigInt('7'.repeat(90)),
      -BigInt('3'.repeat(120)),
      BigInt('11'.repeat(60)),
    ],
    [0n, 1n, 0n, 1n],
    [
      BigInt('36893488147419103239') * 7n,
      BigInt('36893488147419103239') * 13n,
      13n,
      7n,
    ],
  ];

  let rng = seed ^ 0x424947524154n;
  const allPairs = [...fixedPairs];
  for (let i = 0; i < 60; i += 1) {
    let an;
    let ad;
    let bn;
    let bd;
    [rng, an] = genBigSigned(rng, 8);
    [rng, ad] = genPositiveBig(rng, 8);
    [rng, bn] = genBigSigned(rng, 8);
    [rng, bd] = genPositiveBig(rng, 8);
    allPairs.push([an, ad, bn, bd]);
  }

  for (const [an, ad, bn, bd] of allPairs) {
    const aNorm = oracleRatNorm(an, ad);
    const bNorm = oracleRatNorm(bn, bd);
    const ops = [
      ['add', oracleRatNorm(an * bd + bn * ad, ad * bd)],
      ['sub', oracleRatNorm(an * bd - bn * ad, ad * bd)],
      ['mul', oracleRatNorm(an * bn, ad * bd)],
      ['div', bn === 0n ? null : oracleRatNorm(an * bd, ad * bn)],
    ];
    for (const [mode, expected] of ops) {
      checks += 1;
      const out = await callCore(5, { mode, a: aNorm, b: bNorm });
      if (expected === null) {
        check(out.error?.code === 'E-DIV-ZERO', `${mode} div0 got ${JSON.stringify(out)}`);
      } else {
        check(
          deepEqualJson(out, expected),
          `${mode}(${aNorm.num}/${aNorm.den}, ${bNorm.num}/${bNorm.den}): expected ${JSON.stringify(expected)}, got ${JSON.stringify(out)}`,
        );
      }
      passed += 1;
    }
  }

  // op 6 modal refutation DCERT emission + negative controls
  checks += 1;
  const certOut = await callCore(6, {
    n: 3,
    edges: [[0, 1], [1, 2]],
    predicate: [true, true, false],
  });
  check(
    certOut.verdict === 'REFUTED' &&
      Array.isArray(certOut.certificate) &&
      certOut.certificate.length > 6 &&
      certOut.certificate[0] === 0x44 &&
      certOut.certificate[1] === 0x43 &&
      certOut.certificate[2] === 0x45 &&
      certOut.certificate[3] === 0x52 &&
      certOut.certificate[4] === 0x54 &&
      certOut.certificate[5] === 0x01 &&
      Array.isArray(certOut.goal) &&
      certOut.goal.length > 6 &&
      typeof certOut.lean4 === 'string' &&
      certOut.lean4.includes('#print axioms'),
    `op 6 invalid witness cert: ${JSON.stringify(certOut)}`,
  );
  passed += 1;

  for (const [label, req, code] of [
    ['op6_no_refutation', { n: 2, edges: [[0, 1]], predicate: [true, true] }, 'E-CERT:NO-REFUTATION'],
    ['op6_nondegenerate', { n: 1, edges: [[0, 0]], predicate: [true] }, 'E-CERT:NONDEGENERATE'],
  ]) {
    checks += 1;
    const out = await callCore(6, req);
    check(out.error?.code === code, `${label}: expected ${code}, got ${JSON.stringify(out)}`);
    passed += 1;
  }

  const entry = await host.getInvoker({ module: 'core' });
  return {
    campaign: '4B.prod_wasm_exact_arithmetic',
    module: 'daoli_core_wasm.wasm',
    byte_length: entry.byteLength,
    imports: 0,
    zero_floats: true,
    trials: checks,
    passed,
    failed: checks - passed,
    op5_calls: op5Calls,
    op6_calls: op6Calls,
    modal_certificate_bytes: Uint8Array.from(certOut.certificate),
    modal_goal_bytes: Uint8Array.from(certOut.goal),
  };
}

// ---------------------------------------------------------------------------
// 4C.prod_wasm_kernel_arena (daoli_kernel_wasm.wasm op 1, op 4, op 5, op 6)
// ---------------------------------------------------------------------------

async function probe_4c_prod_wasm_kernel_arena(host, wasmDir, modalCertBytes, modalGoalBytes) {
  let checks = 0;
  let passed = 0;
  const opCounts = { op1: 0, op4: 0, op5: 0, op6: 0 };

  async function callKernelJson(op, payload) {
    if (op === 1) opCounts.op1 += 1;
    else if (op === 4) opCounts.op4 += 1;
    else if (op === 5) opCounts.op5 += 1;
    else if (op === 6) opCounts.op6 += 1;
    const res = await invokeRaw(host, 'kernel', op, payload);
    return decodeJson(res.result_b64);
  }

  function frameOp1(cert, goal, budget = [0, 0, 0, 0]) {
    return Buffer.concat([...budget.map(u32), u32(cert.length), cert, u32(goal.length), goal]);
  }

  function frameOp5(cert, goal, budget = [0, 0, 0, 0, 0]) {
    return Buffer.concat([...budget.map(u32), u32(cert.length), cert, u32(goal.length), goal]);
  }

  function frameOp6(cert, budget = [0, 0, 0, 0, 0]) {
    return Buffer.concat([...budget.map(u32), u32(cert.length), cert]);
  }

  const entry = await host.getInvoker({ module: 'kernel' });
  checks += 1;
  check(entry.byteLength <= 180 * 1024, `daoli_kernel_wasm.wasm exceeds 180 KiB: ${entry.byteLength}`);
  passed += 1;

  // op 4: kernel metadata & resource ceilings
  checks += 1;
  const info = await callKernelJson(4, new Uint8Array(0));
  check(
    info.ok === true &&
      info.kernel === 'daoli-ucic' &&
      info.version === 1 &&
      info.zero_wasi === true &&
      info.tcb === 'independent-non-self-hosted' &&
      info.max_heap_bytes === 128 * 1024 * 1024 &&
      info.ceilings?.max_steps >= 200000000 &&
      info.ceilings?.max_depth === 2048 &&
      info.defaults?.max_alloc_bytes === 32 * 1024 * 1024,
    `op 4 unexpected info: ${JSON.stringify(info)}`,
  );
  passed += 1;

  // Cross-verify daoli_core_wasm op 6 modal witness DCERT in daoli_kernel_wasm op 1 and op 5
  const mCert = Buffer.from(modalCertBytes);
  const mGoal = Buffer.from(modalGoalBytes);
  checks += 1;
  const v1 = await callKernelJson(1, frameOp1(mCert, mGoal));
  check(
    v1.ok === true && v1.stratum === 'S1' && v1.steps > 0 && v1.alloc_bytes > 0 && v1.arena_used > 0,
    `op 1 modal verify failed: ${JSON.stringify(v1)}`,
  );
  passed += 1;

  checks += 1;
  const v5 = await callKernelJson(5, frameOp5(mCert, mGoal, [0, 0, 0, 0, 64 * 1024 * 1024]));
  check(
    v5.ok === true && v5.stratum === 'S1' && v5.arena_used > 0 && v5.sha256 === v1.sha256,
    `op 5 modal verify failed: ${JSON.stringify(v5)}`,
  );
  passed += 1;

  // Tamper / trailing / wrong-goal / empty-goal / truncated dcert rejection (op 1 & op 5)
  const flipped = Buffer.from(mCert);
  flipped[12] ^= 1;
  const trailing = Buffer.concat([mCert, Buffer.from([42])]);
  const wrongGoal = sealBundle(1, [declDefWire({ id: 1, name: 'other', ty: TSort(L1), val: TSort(L0) })]);
  const truncatedShort = mCert.subarray(0, 12);
  const truncatedTrailer = mCert.subarray(0, mCert.length - 5);

  for (const [label, op, frame, code] of [
    ['op1_tampered_byte', 1, frameOp1(flipped, mGoal), 'E-CERT-BAD-CHECKSUM'],
    ['op5_tampered_byte', 5, frameOp5(flipped, mGoal), 'E-CERT-BAD-CHECKSUM'],
    ['op1_trailing_byte', 1, frameOp1(trailing, mGoal), 'E-CERT-TRAILING-BYTES'],
    ['op5_trailing_byte', 5, frameOp5(trailing, mGoal), 'E-CERT-TRAILING-BYTES'],
    ['op1_wrong_goal', 1, frameOp1(mCert, wrongGoal), 'E-CERT-ROOT-MISMATCH'],
    ['op5_wrong_goal', 5, frameOp5(mCert, wrongGoal), 'E-CERT-ROOT-MISMATCH'],
    ['op5_empty_goal', 5, frameOp5(mCert, Buffer.alloc(0)), 'E-CERT-ROOT-MISMATCH'],
    ['op5_truncated_short', 5, frameOp5(truncatedShort, mGoal), 'E-CERT-TRUNCATED'],
    ['op5_truncated_trailer', 5, frameOp5(truncatedTrailer, mGoal), 'E-CERT-BAD-CHECKSUM'],
  ]) {
    checks += 1;
    const out = await callKernelJson(op, frame);
    check(out.ok === false && out.code === code, `${label}: expected ${code}, got ${JSON.stringify(out)}`);
    passed += 1;
  }

  // Arena budget enforcement & alloc_probe headroom check (without WASM trap)
  const s1Cert = sealBundle(1, [
    declDefWire({
      id: 1,
      name: 'id_prop',
      ty: TPi(3, TSort(L0), TSort(L0)),
      val: TLam(3, TSort(L0), TVar(0)),
    }),
  ]);
  checks += 1;
  const tinyAlloc = await callKernelJson(5, frameOp5(s1Cert, s1Cert, [0, 0, 0, 0, 16]));
  check(
    tinyAlloc.ok === false && tinyAlloc.code === 'E-LIMIT:MEMORY_BUDGET',
    `op 5 tiny alloc_bytes expected E-LIMIT:MEMORY_BUDGET, got ${JSON.stringify(tinyAlloc)}`,
  );
  passed += 1;

  // Depth-19 balanced App tree (~134 MiB RequestArena > 128 MiB MAX_HEAP_BYTES while work-meter < 32 MiB) -> alloc_probe catches it cleanly.
  let tree = Buffer.concat([Buffer.from([1]), u32(0)]);
  for (let d = 0; d < 19; d += 1) {
    tree = Buffer.concat([Buffer.from([5]), tree, tree]);
  }
  const hugeMemCert = sealBundle(1, [declDefWire({ id: 1, name: 'huge_tree', ty: TSort(L1), val: tree })]);
  checks += 1;
  const probeMem = await callKernelJson(
    5,
    frameOp5(hugeMemCert, hugeMemCert, [0, 0, 50000000, 1024, 32 * 1024 * 1024]),
  );
  check(
    probeMem.ok === false && probeMem.code === 'E-LIMIT:MEMORY_BUDGET',
    `op 5 alloc_probe headroom expected E-LIMIT:MEMORY_BUDGET, got ${JSON.stringify(probeMem)}`,
  );
  passed += 1;

  // Level-grid branching & cyclic constraint checks
  const dEqInd = declIndWire({
    id: 20,
    name: 'DEq',
    levelParams: 1,
    numParams: 2,
    recId: 22,
    recName: 'DEq.rec',
    ty: TPi(3, TSort(LParam(0)), TPi(4, TVar(0), TPi(4, TVar(1), TSort(L0)))),
    ctors: [
      [
        21,
        'refl',
        TPi(
          3,
          TSort(LParam(0)),
          TPi(4, TVar(0), TApp(TApp(TApp(TConst(20, [LParam(0)]), TVar(1)), TVar(0)), TVar(0))),
        ),
      ],
    ],
  });
  const u = LParam(0);
  const v = LParam(1);
  const lvlA = LMax(u, LIMax(L1, v));
  const lvlB = LMax(LIMax(L1, v), u);
  const lvlType = TSort(LSucc(lvlA));
  const lvlEqUniv = LSucc(LSucc(lvlA));
  const lvlDiffCert = sealBundle(30, [
    dEqInd,
    declDefWire({
      id: 30,
      name: 'lvl_diff',
      levelParams: 2,
      ty: TApp(TApp(TApp(TConst(20, [lvlEqUniv]), lvlType), TSort(lvlA)), TSort(lvlB)),
      val: TApp(TApp(TConst(21, [lvlEqUniv]), lvlType), TSort(lvlA)),
    }),
  ]);
  checks += 1;
  const lvlOk = await callKernelJson(1, frameOp1(lvlDiffCert, lvlDiffCert));
  check(
    lvlOk.ok === true && lvlOk.level_branches > 0,
    `op 1 level branch check failed: ${JSON.stringify(lvlOk)}`,
  );
  passed += 1;

  checks += 1;
  const lvlBudgetFail = await callKernelJson(5, frameOp5(lvlDiffCert, lvlDiffCert, [0, 1, 0, 0, 0]));
  check(
    lvlBudgetFail.ok === false && lvlBudgetFail.code === 'E-LIMIT:LEVEL_BRANCH',
    `op 5 tight level_branches expected E-LIMIT:LEVEL_BRANCH, got ${JSON.stringify(lvlBudgetFail)}`,
  );
  passed += 1;

  // Acyclic vs cyclic universe constraints in dcert
  const acyclicConstraintCert = sealBundle(1, [
    declDefWire({
      id: 1,
      name: 'acyclic_lvl',
      levelParams: 2,
      constraints: [[0, LParam(1)]],
      ty: TSort(L1),
      val: TSort(L0),
    }),
  ]);
  const cyclicConstraintCert = sealBundle(1, [
    declDefWire({
      id: 1,
      name: 'cyclic_lvl',
      levelParams: 2,
      constraints: [
        [0, LParam(1)],
        [1, LSucc(LParam(0))],
      ],
      ty: TSort(L1),
      val: TSort(L0),
    }),
  ]);
  checks += 1;
  const acyclicRes = await callKernelJson(5, frameOp5(acyclicConstraintCert, acyclicConstraintCert));
  check(acyclicRes.ok === true, `acyclic level constraint failed: ${JSON.stringify(acyclicRes)}`);
  passed += 1;

  checks += 1;
  const cyclicRes = await callKernelJson(5, frameOp5(cyclicConstraintCert, cyclicConstraintCert));
  check(
    cyclicRes.ok === false && cyclicRes.code === 'E-KERNEL-LEVEL-CYCLE',
    `cyclic level constraint expected E-KERNEL-LEVEL-CYCLE, got ${JSON.stringify(cyclicRes)}`,
  );
  passed += 1;

  // op 6 budgeted Lean export + FW2 S2/S3 gates + long-name memory budget
  checks += 1;
  const expOk = await callKernelJson(6, frameOp6(s1Cert));
  check(
    expOk.ok === true && expOk.stratum === 'S1' && typeof expOk.lean4 === 'string' && expOk.lean4.includes('#print axioms id_prop'),
    `op 6 S1 export failed: ${JSON.stringify(expOk)}`,
  );
  passed += 1;

  const s2Cert = sealBundle(1, [
    declDefWire({ id: 1, name: 's2d', eff: taintWire(2, [7]), ty: TSort(L1), val: TSort(L0) }),
  ]);
  const s3Cert = sealBundle(1, [
    declDefWire({ id: 1, name: 's3d', eff: taintWire(3, [9]), ty: TSort(L1), val: TSort(L0) }),
  ]);
  checks += 1;
  const expS2 = await callKernelJson(6, frameOp6(s2Cert));
  check(expS2.ok === false && expS2.code === 'E-FW2-TAINT-DROP', `op 6 S2 got ${JSON.stringify(expS2)}`);
  passed += 1;

  checks += 1;
  const expS3 = await callKernelJson(6, frameOp6(s3Cert));
  check(expS3.ok === false && expS3.code === 'E-FW2-OFFER-LEAN-ANCHOR', `op 6 S3 got ${JSON.stringify(expS3)}`);
  passed += 1;

  // Long-name balanced tree export (>128 MiB) -> clean E-LIMIT:MEMORY_BUDGET without WASM trap
  const longHelper = declDefWire({
    id: 1,
    name: 'k'.repeat(512 * 1024),
    ty: TSort(L1),
    val: TSort(L0),
  });
  const combineFn = declDefWire({
    id: 2,
    name: 'pair',
    ty: TPi(3, TSort(L1), TPi(3, TSort(L1), TSort(L1))),
    val: TLam(3, TSort(L1), TLam(3, TSort(L1), TSort(L0))),
  });
  let bigTree = TConst(1);
  for (let d = 0; d < 8; d += 1) {
    bigTree = TApp(TApp(TConst(2), bigTree), bigTree);
  }
  const longExportCert = sealBundle(3, [
    longHelper,
    combineFn,
    declDefWire({ id: 3, name: 'long_export_root', ty: TSort(L1), val: bigTree }),
  ]);
  checks += 1;
  const expLong = await callKernelJson(
    6,
    frameOp6(longExportCert, [200000000, 16777216, 2000000000, 2048, 1024 * 1024 * 1024]),
  );
  check(
    expLong.ok === false && expLong.code === 'E-LIMIT:MEMORY_BUDGET',
    `op 6 long export expected E-LIMIT:MEMORY_BUDGET, got ${JSON.stringify(expLong)}`,
  );
  passed += 1;

  // Fixed-width pointer/bounds rejection on raw ABI (`daoli_invoke` returns 0n)
  checks += 1;
  const rawMod = await validateContractModule(readFileSync(path.join(wasmDir, 'daoli_kernel_wasm.wasm')), {
    label: 'kernel-abi-bounds',
    strictExports: true,
  });
  const rawInst = new WebAssembly.Instance(rawMod, {});
  const rawExp = rawInst.exports;
  rawExp.daoli_reset();
  const wrap1 = BigInt.asUintN(64, rawExp.daoli_invoke(1, rawExp.memory.buffer.byteLength - 1, 2));
  const wrap2 = BigInt.asUintN(64, rawExp.daoli_invoke(1, 0xffffffff, 4));
  check(wrap1 === 0n && wrap2 === 0n, `kernel ABI pointer wrap returned ${wrap1}, ${wrap2}`);
  passed += 1;

  return {
    campaign: '4C.prod_wasm_kernel_arena',
    module: 'daoli_kernel_wasm.wasm',
    byte_length: entry.byteLength,
    imports: 0,
    zero_floats: true,
    trials: checks,
    passed,
    failed: checks - passed,
    ops_exercised: opCounts,
    modal_replay_level_branches: lvlOk.level_branches,
  };
}

async function main() {
  const major = Number(process.versions.node.split('.')[0]);
  check(Number.isInteger(major) && major >= 23, `Node 23+ required, found ${process.versions.node}`);

  const { wasmDir: explicitDir, seed } = parseArgs(process.argv.slice(2));
  const { dir: wasmDir, source: wasmSource } = resolveWasmDir(explicitDir);
  const host = createDaoliHost({ loadModule: createDirModuleLoader(wasmDir) });

  const c4a = await probe_4a_prod_wasm_erasure(host);
  const c4bRaw = await probe_4b_prod_wasm_exact_arithmetic(host, seed);
  const { modal_certificate_bytes, modal_goal_bytes, ...c4b } = c4bRaw;
  const c4c = await probe_4c_prod_wasm_kernel_arena(host, wasmDir, modal_certificate_bytes, modal_goal_bytes);

  const campaigns = {
    [c4a.campaign]: c4a,
    [c4b.campaign]: c4b,
    [c4c.campaign]: c4c,
  };
  const totalTrials = c4a.trials + c4b.trials + c4c.trials;
  const totalPassed = c4a.passed + c4b.passed + c4c.passed;
  const totalFailed = c4a.failed + c4b.failed + c4c.failed;

  const summary = {
    ok: totalFailed === 0,
    node: process.version,
    seed: `0x${seed.toString(16)}`,
    wasm_source: wasmSource,
    wasm_dir_relative: path.relative(REPO, wasmDir) || '.',
    zero_imports: true,
    zero_floats: true,
    total_trials: totalTrials,
    total_passed: totalPassed,
    total_failed: totalFailed,
    host_stats: host.stats(),
    campaigns,
  };

  process.stdout.write(`${JSON.stringify(summary, null, 2)}\n`);
  if (!summary.ok) {
    process.exitCode = 1;
  }
}

main().catch((err) => {
  process.stderr.write(`FAIL: ${err?.stack ?? err?.message ?? String(err)}\n`);
  process.exitCode = 1;
});
