import assert from 'node:assert/strict';
import crypto from 'node:crypto';
import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import path from 'node:path';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const daoliWasmDir = path.resolve(__dirname, '..');
const decoder = new TextDecoder();

function sha256(buf) {
  return crypto.createHash('sha256').update(buf).digest('hex');
}

const elabPath = new URL('../target/wasm32-unknown-unknown/release/daoli_elab_wasm.wasm', import.meta.url);
const distElabPath = new URL('../web/dist/daoli_elab_wasm.wasm', import.meta.url);
const kernelPath = new URL('../web/dist/daoli_kernel_wasm.wasm', import.meta.url);
const wenKernelPath = new URL('../web/dist/wen-kernel.wasm', import.meta.url);

const elabBytes = readFileSync(elabPath);
const distElabBytes = readFileSync(distElabPath);
assert.equal(sha256(elabBytes), sha256(distElabBytes), 'web/dist/daoli_elab_wasm.wasm must match release');

const kernelBytes = readFileSync(kernelPath);
assert.equal(kernelBytes.length, 178251, 'daoli_kernel_wasm.wasm frozen byte count');
assert.equal(
  sha256(kernelBytes),
  '18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9',
  'daoli_kernel_wasm.wasm frozen SHA-256',
);

const wenKernelBytes = readFileSync(wenKernelPath);
const elabMod = new WebAssembly.Module(elabBytes);
const kernelMod = new WebAssembly.Module(kernelBytes);
const wenKernelMod = new WebAssembly.Module(wenKernelBytes);
for (const [label, m] of [['elab', elabMod], ['daoli_kernel', kernelMod], ['wen_kernel', wenKernelMod]]) {
  assert.equal(WebAssembly.Module.imports(m).length, 0, `${label} must have 0 WASM imports`);
}

function invokeRaw(mod, op, payload) {
  const inst = new WebAssembly.Instance(mod).exports;
  const buf = Buffer.isBuffer(payload)
    ? payload
    : Buffer.from(typeof payload === 'string' ? payload : JSON.stringify(payload), 'utf8');
  inst.daoli_reset();
  const ptr = inst.daoli_alloc(buf.length) >>> 0;
  new Uint8Array(inst.memory.buffer, ptr, buf.length).set(buf);
  const res = BigInt.asUintN(64, inst.daoli_invoke(op, ptr, buf.length));
  return Buffer.from(new Uint8Array(inst.memory.buffer, Number(res >> 32n), Number(res & 0xffffffffn)));
}

function invokeJson(mod, op, payload) {
  return JSON.parse(decoder.decode(invokeRaw(mod, op, payload)));
}

function u32le(n) {
  const b = Buffer.alloc(4);
  b.writeUInt32LE(n >>> 0);
  return b;
}

function verifyKernelOp1(mod, certBuf, goalBuf) {
  const frame = Buffer.concat([Buffer.alloc(16), u32le(certBuf.length), certBuf, u32le(goalBuf.length), goalBuf]);
  return invokeJson(mod, 1, frame);
}

// 1. Upgrade 1 + 2 + 3 + 4 via WASM `op 1` (single module)
const idealSingleSrc = `
序。
构 Prod {X : Type u} {Y : Type v} : Type (max u v) 曰 fst : X、snd : Y。
境 {A : Type u} {B : Type v} (不通 : A 则 命) (而且 : A 则 B 则 命) 曰 {
  不透明 定 虚态 (a : A) : 命 曰 不 (不通 a)。
  定 选对 (a : A) (b : B) : A 而 B 曰 ⟨a, b⟩。
  律 自守 (a a' : A) (b : B) (h : 不 (不通 a) 而 (a = a' 而 而且 a b)) :
    不 (不通 a) 而 而且 a' b 证 {
    推;
    立;
    化;
    化;
  };
}
`;
const j1 = invokeJson(elabMod, 1, { source: idealSingleSrc });
assert.equal(j1.ok, true, `single module compile failed: ${j1.code} ${j1.detail}`);
assert.equal(j1.goal_origin, 'daoli-goal');
assert.ok(j1.omission_report, 'omission_report must be present');
assert.ok(j1.omission_report.safely_omitted_count > 0);
assert.ok(j1.omission_report.omitted_universe_params > 0);
assert.ok(j1.omission_report.scope_binders > 0);
assert.deepEqual(j1.omission_report.needs_guidance, []);
const dkSingle = verifyKernelOp1(kernelMod, Buffer.from(j1.dcert), Buffer.from(j1.goal_dcert));
const wkSingle = verifyKernelOp1(wenKernelMod, Buffer.from(j1.dcert), Buffer.from(j1.goal_dcert));
assert.equal(dkSingle.ok, true, 'frozen kernel op1 on single WEN8 module');
assert.equal(wkSingle.ok, true, 'wen-kernel op1 on single WEN8 module');

// 2. Unresolved hole (`缺` / `如` / `_`) emits `NEEDS_GUIDANCE` + `E-OPEN-LOCUS`, while hole-less bad tactic emits `REJECTED` + `E-ELAB-UNSOLVED-GOALS`
for (const holeTok of ['_', '缺', '如']) {
  const jHole = invokeJson(elabMod, 1, {
    source: `序。\n律 缺证 (P Q : 命) : P 则 Q 证 { 入 hp; 确 ${holeTok} };`,
  });
  assert.equal(jHole.ok, false);
  assert.equal(jHole.verdict, 'NEEDS_GUIDANCE');
  assert.equal(jHole.code, 'E-OPEN-LOCUS');
  assert.ok(jHole.omission_report.needs_guidance.length >= 1, `needs_guidance missing for ${holeTok}`);
  assert.equal(jHole.omission_report.needs_guidance[0].code, 'E-OPEN-LOCUS');
}

const jBad = invokeJson(elabMod, 1, {
  source: '序。\n律 未证 (P Q : 命) : P 则 Q 证 { 入 hp };',
});
assert.equal(jBad.ok, false);
assert.equal(jBad.verdict, 'REJECTED');
assert.equal(jBad.code, 'E-ELAB-UNSOLVED-GOALS');

// 3. Zero-lexical-ban controls:
//    - `当且仅当` + `当下`/`当今`/`担当`/`稳当` + `欲`/`敢`/`应`/`宜`/`勿`/`莫` compounds pass dual-kernel verification (`goal_origin === 'daoli-goal'`)
//    - bare unbound `当` yields `E-ELAB-UNKNOWN-IDENT` (never lexical `FW2-DANG-LEAK`)
//    - true FW2 taint smuggling (`[读]`/`[U]` or `[愿]`/`[S3]` into `[理]`/`S1`) still fails
//    - explicit `.{v}` rejects free `u`
const dangIffSrc = `
序。
定 当下 : 命 := DTrue。
定 当今 : 命 := DTrue。
定 担当 : 命 := DTrue。
定 稳当 : 命 := DTrue。
定 甲欲行 : 命 := DTrue。
定 敢行 : 命 := DTrue。
定 相应 : 命 := DTrue。
定 适宜 : 命 := DTrue。
定 勿失 : 命 := DTrue。
定 莫违 : 命 := DTrue。
律 双贯 (P : 命) : (P ∧ 当下 ∧ 当今 ∧ 担当 ∧ 稳当 ∧ 甲欲行 ∧ 敢行 ∧ 相应 ∧ 适宜 ∧ 勿失 ∧ 莫违) 当且仅当 (P ∧ 当下 ∧ 当今 ∧ 担当 ∧ 稳当 ∧ 甲欲行 ∧ 敢行 ∧ 相应 ∧ 适宜 ∧ 勿失 ∧ 莫违) 证 {
  立;
  入 ha; 确 ha;
  入 hb; 确 hb;
};
`;
const jIff = invokeJson(elabMod, 1, { source: dangIffSrc });
assert.equal(jIff.ok, true, `当且仅当 + compounds failed: ${jIff.code} ${jIff.detail}`);
assert.equal(jIff.goal_origin, 'daoli-goal');
assert.equal(jIff.root_eff.stratum, 'S1');
const dkIff = verifyKernelOp1(kernelMod, Buffer.from(jIff.dcert), Buffer.from(jIff.goal_dcert));
const wkIff = verifyKernelOp1(wenKernelMod, Buffer.from(jIff.dcert), Buffer.from(jIff.goal_dcert));
assert.equal(dkIff.ok, true, 'frozen kernel op1 on 当且仅当 + compounds');
assert.equal(wkIff.ok, true, 'wen-kernel op1 on 当且仅当 + compounds');

const jDang = invokeJson(elabMod, 1, { source: '序。\n律 禁当 (P : 命) : 当 证 { 自反 };' });
assert.equal(jDang.ok, false);
assert.equal(jDang.code, 'E-ELAB-UNKNOWN-IDENT');
assert.equal(/FW2-DANG-LEAK/.test(jDang.detail), false);

const jFw2S3 = invokeJson(elabMod, 1, {
  source: '序。\n愿 立场 曰 「生生」。\n名 高愿 [愿@1] 为 然否 曰 然。\n律 偷渡 [理] 曰 然否 曰 令 _ := 高愿、然。',
});
assert.equal(jFw2S3.ok, false);
assert.equal(jFw2S3.code, 'E-FW2-TAINT-DROP');

const jFw2U = invokeJson(elabMod, 1, {
  source: '序。\n读 未决 曰 「未决」。\n名 漏读 为 数 曰 未决。',
});
assert.equal(jFw2U.ok, false);
assert.equal(jFw2U.code, 'E-READ-IMPORT');

const jExpU = invokeJson(elabMod, 1, { source: '序。\n律 显宇.{v} (A : Type u) : A = A 证 { 自反 };' });
assert.equal(jExpU.ok, false);
assert.equal(jExpU.code, 'E-ELAB-UNKNOWN-IDENT');

// 4. All 5 showcase essays compile with `引 素序;`, zero `.{` subscripts, `goal_origin === "daoli-goal"`, `S1`, dual-kernel parity
const suxu = readFileSync(path.join(daoliWasmDir, 'history', 'wen3-archive', 'wen-core', '素序.wen'), 'utf8');
for (const [essayName, exportStem] of [
  ['验界简篇', 'FirewallIdealExport'],
  ['观盲简篇', 'ModalIdealExport'],
  ['存耗简篇', 'PersistenceIdealExport'],
  ['合阻简篇', 'GluingIdealExport'],
  ['展开简篇', 'DiagonalIdealExport'],
]) {
  const src = readFileSync(path.join(daoliWasmDir, 'history', 'wen3-archive', 'wen-ideal', '篇章', `${essayName}.wen`), 'utf8');
  assert.equal(src.includes('.{'), false, `${essayName}.wen must have 0 .{ subscripts`);
  const req = { entry: essayName, modules: { '素序': suxu, [essayName]: src }, export_lean4: false };
  const j = invokeJson(elabMod, 1, req);
  assert.equal(j.ok, true, `${essayName} graph compile failed: ${j.code} ${j.detail}`);
  assert.equal(j.goal_origin, 'daoli-goal', `${essayName} goal_origin`);
  assert.equal(j.root_eff.stratum, 'S1', `${essayName} stratum`);
  assert.ok(j.omission_report.safely_omitted_count > 0, `${essayName} safely_omitted_count`);
  const cert = Buffer.from(j.dcert);
  const goal = Buffer.from(j.goal_dcert);
  const dk = verifyKernelOp1(kernelMod, cert, goal);
  const wk = verifyKernelOp1(wenKernelMod, cert, goal);
  assert.equal(dk.ok, true, `${essayName} frozen kernel op1`);
  assert.equal(wk.ok, true, `${essayName} wen-kernel op1`);
  const op2Dk = invokeJson(kernelMod, 2, cert);
  const op2Wk = invokeJson(wenKernelMod, 2, cert);
  assert.equal(op2Dk.lean4, op2Wk.lean4, `${essayName} dual-kernel op2 mismatch`);
  const onDisk = readFileSync(
    path.join(daoliWasmDir, 'history', 'wen3-archive', 'wen-equivalence', 'WenIdealExport', `${exportStem}.lean`),
    'utf8',
  );
  assert.equal(onDisk, op2Dk.lean4, `${essayName} exported Lean4 matches disk`);
}

console.log('PASS test_wen8_ideal_omission: 4 upgrades + 3 open-locus holes + 5 zero-noise essays dual-kernel verified');
