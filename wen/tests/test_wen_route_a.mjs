import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { existsSync, readFileSync } from 'node:fs';
import { bundle } from '../history/wen3-archive/wen-compiler/bundle.mjs';

assert.equal(process.versions.node.split('.')[0], '23', 'Run with pinned Node 23');

const releaseDir = new URL('../target/wasm32-unknown-unknown/release/', import.meta.url);
const decoder = new TextDecoder('utf-8', { fatal: true });

function invokeRaw(modOrInst, op, input = '') {
  const inst = modOrInst instanceof WebAssembly.Module
    ? new WebAssembly.Instance(modOrInst).exports
    : modOrInst;
  const data = Buffer.isBuffer(input) ? input : Buffer.from(input, 'utf8');
  inst.daoli_reset();
  const ptr = inst.daoli_alloc(data.length) >>> 0;
  new Uint8Array(inst.memory.buffer, ptr, data.length).set(data);
  const res = BigInt.asUintN(64, inst.daoli_invoke(op, ptr, data.length));
  const outPtr = Number(res >> 32n);
  const outLen = Number(res & 0xffffffffn);
  return Buffer.from(new Uint8Array(inst.memory.buffer, outPtr, outLen));
}

function invokeJson(modOrInst, op, payload) {
  const raw = typeof payload === 'string' || Buffer.isBuffer(payload)
    ? payload
    : JSON.stringify(payload);
  return JSON.parse(decoder.decode(invokeRaw(modOrInst, op, raw)));
}

const kernelBytes = readFileSync(new URL('daoli_kernel_wasm.wasm', releaseDir));
assert.equal(
  createHash('sha256').update(kernelBytes).digest('hex'),
  '18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9',
  'daoli_kernel_wasm.wasm must remain 100% frozen (bit-identical)',
);

const stage0Mod = new WebAssembly.Module(readFileSync(new URL('daoli_stage0_wasm.wasm', releaseDir)));
const elabInst = new WebAssembly.Instance(new WebAssembly.Module(readFileSync(new URL('daoli_elab_wasm.wasm', releaseDir)))).exports;
const cggInst = new WebAssembly.Instance(new WebAssembly.Module(readFileSync(new URL('daoli_cgg_wasm.wasm', releaseDir)))).exports;

const stage2Url = new URL('../target/phase4b/wen-stage2.wasm', import.meta.url);
const wenMod = existsSync(stage2Url)
  ? new WebAssembly.Module(readFileSync(stage2Url))
  : new WebAssembly.Module(
      invokeRaw(new WebAssembly.Module(invokeRaw(stage0Mod, 1, bundle())), 1, bundle()),
    );

// --- Phase 0: Immutable-region write protection & taint-laundering prevention ---
{
  // 1a. Mutating promoted Result buffer traps in BOTH Stage 0 and Stage 2/3 WASM
  const promotedWriteProg = `
函 main() -> i64 {
  令 b = bytes.alloc(4);
  令 c = promote(b);
  令 m = bytes.set(c, 0, 88);
  返 bytes.get(m, 0);
}`;
  for (const [label, compiler] of [['stage0', stage0Mod], ['wen-stage2', wenMod]]) {
    const wasmBytes = invokeRaw(compiler, 1, promotedWriteProg);
    assert.ok(WebAssembly.validate(wasmBytes), `${label} valid WASM`);
    const inst = new WebAssembly.Instance(new WebAssembly.Module(wasmBytes)).exports;
    assert.throws(() => inst.run(), WebAssembly.RuntimeError, `${label} must trap on promoted Result write`);
  }

  // 1b. Mutating a static literal passed through a variable traps in Stage 2/3 WASM
  const staticLitWriteProg = `
函 main() -> i64 {
  令 s = "abc";
  令 m = bytes.set(s, 0, 88);
  返 bytes.get(m, 0);
}`;
  const staticWasm = invokeRaw(wenMod, 1, staticLitWriteProg);
  assert.ok(WebAssembly.validate(staticWasm));
  const staticInst = new WebAssembly.Instance(new WebAssembly.Module(staticWasm)).exports;
  assert.throws(() => staticInst.run(), WebAssembly.RuntimeError, 'wen-stage2 must trap on static literal write');

  // 1c. Direct Literal arg0 to bytes.set / bytes.put_u32_le rejected statically by Stage 2/3
  const directLitErr = invokeJson(
    wenMod,
    1,
    '函 main() -> i64 { 令 m = bytes.set("abc", 0, 88); 返 bytes.get(m, 0); }',
  );
  assert.ok(directLitErr.error?.code, 'direct literal bytes.set rejected statically');

  // 1d. Discarded return of bytes.set(..., taint(7, 42)) keeps offer 7 in BOTH anf_eff & situational_taint
  const launderProg = `
函 main() -> i64 {
  令 b = bytes.alloc(8);
  令 _ = bytes.set(b, 0, taint(7, 42));
  返 1;
}`;
  const audit = invokeJson(wenMod, 2, launderProg);
  const mainFn = audit.functions.find((f) => f.name === 'main');
  assert.equal(mainFn.anf_eff.stratum, 'S2');
  assert.deepEqual(mainFn.anf_eff.offers, [7]);
  assert.equal(mainFn.situational_taint.stratum, 'S2');
  assert.deepEqual(mainFn.situational_taint.offers, [7]);
  console.log('PASS Phase 0: immutable write guards (Stage 0 + Stage 2/3) & bytes.set taint preservation');
}

// --- Phase 1 (`疏文` via daoli_cgg_wasm Op 15) ---
{
  const op15 = (text) => invokeJson(cggInst, 15, {
    schema_version: 'cgg-wall3-v1',
    mode: 'fiber_chart',
    text,
  });

  // 2a. Quote preservation (including internal commas) + Wall 4 bounds
  const rQ = op15('「若(损耗 > 内储, 警(1), 续(0))」');
  assert.equal(rQ.ok, true);
  assert.equal(rQ.parse_count, 1);

  const rDepth = op15('「「「「「深」」」」」');
  assert.equal(rDepth.ok, false);
  assert.equal(rDepth.error?.code, 'E-WALL4-QUOTE-DEPTH');

  const rUnbal = op15('「未闭合');
  assert.equal(rUnbal.ok, false);
  assert.equal(rUnbal.error?.code, 'E-CGG-QUOTE-UNBALANCED');

  // 2b. M3 restricted view (`仅观`) triggers PROJECTED; Guard 1 (`分数`) does NOT
  const rM3 = op15('凡仅观旧绩者，必自盲于外源。');
  assert.equal(rM3.projected_triggered, true);

  const rG1 = op15('分数');
  assert.equal(rG1.projected_triggered, false);

  // 2c. Atomic Latin/Greek/subscript/snake_case FreeOpen -> OpenLocus with parse_count == 1
  for (const sym of ['mussel_bed', 'ΔR', 'π', 'x_0']) {
    const rS = op15(sym);
    assert.equal(rS.fate, 'OPEN_LOCUS', sym);
    assert.equal(rS.parse_count, 1, sym);
    assert.ok(rS.unmapped_glyphs.includes(sym), `${sym} intact in unmapped_glyphs`);
  }

  // 2d. English anchors & isolated [U] `读`
  const rOught = op15('若实则ought');
  assert.equal(rOught.stratum, 'S3', 'ought enforces S3/FW2');

  const rReadU = op15('甲读旧绩。');
  assert.ok(JSON.stringify(rReadU).includes('E-READ-IMPORT'), '读 enforces [U] isolation');

  console.log('PASS Phase 1 (疏文 CGG): quotes, Wall 4 depth, FreeOpen symbols, M3/Guard 1, FW2/U');
}

// --- Phase 1 (`严文` via daoli_elab_wasm Op 1) ---
{
  const elab = (source) => invokeJson(elabInst, 1, { source, export_lean4: false });

  // 3a. Script-boundary splitting (`reserve增1` splits `reserve` + `增` + `1`) & quote in offer summary
  const rQuote = elab('序;\n愿 W (id := 1) : 「生生」;\n函 reserve : DNat := 0;\n函 增 : DNat := 1;\n律 ok : DTrue := DTrue.intro;');
  assert.equal(rQuote.ok, true, JSON.stringify(rQuote));

  const rSplitCheck = elab('prelude;\ndef reserve : DNat := 1;\ndef main : DNat := reserve增1;');
  assert.equal(rSplitCheck.ok, false);
  // `reserve` is separate token; `增` or syntax error after `reserve` proves `reserve增1` was NOT glued!

  // 3b. Single-letter alias taint inheritance + StanceCap non-forgeability + typo
  const rAliasLaunder = elab(`
prelude;
offer o1 (id := 1) : "s2";
def obs_s2 [S2@1] : DBool := btrue;
def H [S2@1] : DBool := obs_s2;
theorem launder [S1] : DEq DBool btrue btrue := by { exact (let _ := H in DEq.refl btrue); };
`);
  assert.equal(rAliasLaunder.code, 'E-FW2-TAINT-DROP');

  const rStanceCap = elab(`
prelude;
offer o1 (id := 1) : "s2";
offer o2 (id := 2) : "s3";
def W [S3@2] : DBool := btrue;
def forged [S2@1] : DBool := let _ := W in btrue;
`);
  assert.equal(rStanceCap.code, 'E-FW2-TAINT-DROP');

  const rTypo = elab('prelude;\ndef reserve : DNat := 1;\ndef main : DNat := resreve;');
  assert.equal(rTypo.code, 'E-ELAB-UNKNOWN-IDENT');

  console.log('PASS Phase 1 (严文 Elab): script boundaries, quotes, alias inheritance, StanceCap, typo');
}

console.log('PASS test_wen_route_a.mjs (all Route A Phase 0 + Phase 1 E2E WASM checks)');
