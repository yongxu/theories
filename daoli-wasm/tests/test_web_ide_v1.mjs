// Headless E2E verification for the Offline Browser IDE (`daoli-wasm/web/`):
// PRC6 M4.3 IDE v1 checks (kept unchanged) + PRC8 M5.5 IDE v2 checks (M5.3 elab, 语 · Semantic CGG
// Op 12 / Op 13, M5.3 surface projection, strict CSP).
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { execFileSync, spawn } from 'node:child_process';
import net from 'node:net';
import { fileURLToPath } from 'node:url';
import path from 'node:path';
import { createHandler, projectUnifiedSurface, selectCggOp, moduleEnvelope, instantiateBufferModule } from '../web/worker.mjs';
import { renderVisual } from '../web/viz.mjs';
import { examples, stageExamples, stage0OnlyExamples, elabExamples, smtExamples, cggExamples } from '../web/examples.mjs';

assert.equal(process.versions.node.split('.')[0], '23', 'Use pinned Node 23');
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');

// 1. Copy all zero-import WASMs into web/dist/ and inspect manifest
execFileSync(process.execPath, [path.join(root, 'web/copy_wasm.mjs')], { stdio: 'inherit' });
const manifest = JSON.parse(readFileSync(path.join(root, 'web/dist/manifest.json'), 'utf8'));
for (const req of ['daoli_core_wasm', 'daoli_kernel_wasm', 'daoli_stage0_wasm', 'daoli_elab_wasm', 'daoli_smt_wasm', 'daoli_cgg_wasm', 'wen-stage2']) {
  assert.ok(manifest[req]?.bytes > 1000, `manifest missing ${req}`);
}
assert.equal(manifest.daoli_kernel_wasm.bytes, 178251, 'daoli_kernel_wasm.wasm frozen byte length');
assert.equal(
  manifest.daoli_kernel_wasm.sha256,
  '18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9',
  'daoli_kernel_wasm.wasm frozen SHA-256',
);
{
  const elabBytes = new Uint8Array(readFileSync(path.join(root, 'web/dist/daoli_elab_wasm.wasm')));
  assert.equal(WebAssembly.validate(elabBytes), true, 'daoli_elab_wasm.wasm valid');
  const elabMod = new WebAssembly.Module(elabBytes);
  assert.equal(WebAssembly.Module.imports(elabMod).length, 0, 'daoli_elab_wasm.wasm 0 imports');
  let p = 8;
  const uleb = () => {
    let n = 0, shift = 0;
    while (true) { const b = elabBytes[p++]; n += (b & 0x7f) * 2 ** shift; if ((b & 0x80) === 0) return n; shift += 7; }
  };
  const sleb = () => { while ((elabBytes[p++] & 0x80) !== 0) {} };
  const checkVal = (t) => { assert.notEqual(t, 0x7d, 'f32 forbidden'); assert.notEqual(t, 0x7c, 'f64 forbidden'); };
  const floatOps = new Set([0x2a, 0x2b, 0x38, 0x39, 0x43, 0x44, 0x5b, 0x5c, 0x5d, 0x5e, 0x5f, 0x60, 0x61, 0x62, 0x63, 0x64, 0x65, 0x66]);
  for (let op = 0x8b; op <= 0xa6; op++) floatOps.add(op);
  for (let op = 0xb2; op <= 0xbf; op++) floatOps.add(op);
  while (p < elabBytes.length) {
    const id = elabBytes[p++];
    const len = uleb();
    const end = p + len;
    if (id === 1) {
      const n = uleb();
      for (let i = 0; i < n; i++) {
        assert.equal(elabBytes[p++], 0x60);
        const np = uleb(); for (let j = 0; j < np; j++) checkVal(elabBytes[p++]);
        const nr = uleb(); for (let j = 0; j < nr; j++) checkVal(elabBytes[p++]);
      }
      assert.equal(p, end);
    } else if (id === 10) {
      const fnCount = uleb();
      for (let f = 0; f < fnCount; f++) {
        const bodySize = uleb();
        const bEnd = p + bodySize;
        const lg = uleb();
        for (let g = 0; g < lg; g++) { uleb(); checkVal(elabBytes[p++]); }
        while (p < bEnd) {
          const op = elabBytes[p++];
          assert.ok(!floatOps.has(op), `daoli_elab_wasm float opcode 0x${op.toString(16)} forbidden`);
          if (op === 0x02 || op === 0x03 || op === 0x04) {
            const bt = elabBytes[p]; checkVal(bt);
            if ([0x40, 0x7f, 0x7e, 0x7b, 0x70, 0x6f].includes(bt)) p++; else sleb();
          } else if ([0x0c, 0x0d, 0x10, 0x12, 0x20, 0x21, 0x22, 0x23, 0x24, 0x3f, 0x40].includes(op)) uleb();
          else if (op === 0x0e) { const n = uleb(); for (let i = 0; i <= n; i++) uleb(); }
          else if (op === 0x11 || op === 0x13) { uleb(); uleb(); }
          else if (op === 0x1c) { const n = uleb(); for (let i = 0; i < n; i++) checkVal(elabBytes[p++]); }
          else if (op >= 0x28 && op <= 0x3e) { uleb(); uleb(); }
          else if (op === 0x41 || op === 0x42) sleb();
          else if (op === 0xfc) { const sub = uleb(); assert.ok(sub > 7, 'float trunc forbidden'); if ([8, 10, 12].includes(sub)) { uleb(); uleb(); } else if (sub === 9 || sub === 11 || sub >= 13) uleb(); }
        }
        assert.equal(p, bEnd);
      }
      assert.equal(p, end);
    } else p = end;
  }
}
console.log('PASS web/dist manifest carries all required zero-import WASMs:', Object.keys(manifest).join(', '));

const readDist = async (name) => new Uint8Array(readFileSync(path.join(root, 'web/dist', `${name}.wasm`)));
const handler = await createHandler(readDist);

// 2. Tab 1: Unified 文 1.0 elab + independent daoli-kernel DCERT replay + Lean 4 export + tri-surface projection
const elabOut = await handler({ tab: 'elab', input: elabExamples['Modus Ponens (文 1.0)'] });
assert.equal(elabOut.ok, true, JSON.stringify(elabOut));
assert.equal(elabOut.verdict, 'PROVED_DUAL_REFEREE_OK');
assert.equal(elabOut.kernel?.ok, true);
assert.ok(elabOut.dcert_bytes > 100);
assert.match(elabOut.lean4, /#print axioms mp/);
console.log(`PASS IDE Tab 1 (elab + independent kernel): ${elabOut.dcert_bytes} B DCERT, 0-axiom Lean 4 ready`);

const indOut = await handler({ tab: 'elab', input: elabExamples['Nat Induction (归纳证明)'] });
assert.equal(indOut.ok, true, JSON.stringify(indOut));
assert.equal(indOut.kernel?.ok, true);
const fw2Out = await handler({ tab: 'elab', input: elabExamples['Firewall 2 Guard (S3 ⊬ S1 负例)'] });
assert.equal(fw2Out.ok, false, 'Firewall 2 taint drop must be rejected');
assert.equal(fw2Out.verdict, 'E-FW2-TAINT-DROP');
console.log('PASS IDE Tab 1 induction proof (PROVED_DUAL_REFEREE_OK) + Firewall 2 negative control (E-FW2-TAINT-DROP)');

// Tri-surface projection round-trip re-proves cleanly!
const asciiProj = projectUnifiedSurface(elabExamples['Modus Ponens (文 1.0)'], 'ascii');
assert.match(asciiProj, /prelude;/);
assert.match(asciiProj, /theorem mp/);
assert.match(asciiProj, /by \{/);
assert.match(asciiProj, /intro P Q hpq hp;/, '引 inside a tactic block stays intro');
assert.doesNotMatch(asciiProj, /\bimport\b/, '引 inside a tactic block must not become import');
const reproved = await handler({ tab: 'elab', input: asciiProj });
assert.equal(reproved.ok, true, 'ASCII-projected proof must pass dual referee');
assert.equal(reproved.kernel?.ok, true);
console.log('PASS IDE tri-surface 文 -> EN ASCII projection re-proves through dual referee');

// 3. Tab 2: Surface, Tab 3: Dual Referee + SVG model, Tab 4: Symbolic SMT, Tab 5: FB4 Monitor
const surfOut = await handler({ tab: 'surface', input: examples.surface });
assert.ok(surfOut.ok);
const refOut = await handler({ tab: 'referee', input: examples.referee });
assert.equal(refOut.kernel?.ok, true);
assert.equal(refOut.model?.n, 3);
const smtSat = await handler({ tab: 'smt', input: smtExamples['Exact Rational QF_LRA'] });
assert.equal(smtSat.status, 'SAT');
assert.equal(smtSat.overall_certification, 'NEVER_CERTIFIED_BY_FINITE_LOGS');
const smtUnsat = await handler({ tab: 'smt', input: smtExamples['Unsat Budget Conflict'] });
assert.equal(smtUnsat.status, 'UNSAT');
const monOut = await handler({ tab: 'monitor', input: examples.monitor });
assert.equal(monOut.verdict, 'REFUTED');
assert.equal(monOut.overall_certification, 'NEVER_CERTIFIED_BY_FINITE_LOGS');
console.log('PASS IDE Tabs 2–5 (surface, referee+model, smt SAT/UNSAT, monitor+Rule 2)');

// 4. Tab 6: Stage 2 self-hosted compiler now runs 100% of stageExamples (stage0OnlyExamples is empty!)
assert.equal(stage0OnlyExamples.size, 0, 'Stage 2 must support all stageExamples');
for (const [name, src] of Object.entries(stageExamples)) {
  const r0 = await handler({ tab: 'stage0', input: src, compiler: 'stage0', profile: 'mvp' });
  const r2 = await handler({ tab: 'stage0', input: src, compiler: 'stage2', profile: 'mvp' });
  assert.equal(r0.imports, 0, `stage0 ${name} imports`);
  assert.equal(r2.imports, 0, `stage2 ${name} imports`);
  assert.equal(r2.result, r0.result, `stage2 vs stage0 parity on ${name}`);
}
console.log(`PASS IDE Tab 6: Stage 2 self-hosted 文 matches Stage 0 on 100% (${Object.keys(stageExamples).length}/${Object.keys(stageExamples).length}) of examples`);

// ---------------------------------------------------------------------------------------------
// PRC8 M5.5 · IDE v2
// ---------------------------------------------------------------------------------------------

// v2-1. Tab 1 M5.3 & 中文骨架: 算 (SMT delegate), 构/类/例, and Chinese skeleton examples, each replayed in the independent daoli-kernel
for (const name of [
  'M5.3 算 SMT Proof',
  'M5.3 构/类/例 Struct+Class',
  '中文骨架 · 型类与机算 (Class+Struct+SMT)',
  '中文骨架 · 统一与等链 (Unify+Calc+Have+Rfl)',
  '中文骨架 · 愿景与S2 (Offer+Let+Exact)',
]) {
  const out = await handler({ tab: 'elab', input: elabExamples[name] });
  assert.equal(out.ok, true, `${name}: ${JSON.stringify({ ...out, certificate: undefined, goal: undefined })}`);
  assert.equal(out.verdict, 'PROVED_DUAL_REFEREE_OK', name);
  assert.equal(out.kernel?.ok, true, name);
  assert.ok(out.dcert_bytes > 6, name);
  console.log(`PASS IDE v2 Tab 1 [${name}]: ${out.dcert_bytes} B DCERT, independent kernel ACCEPTED`);
}

// v2-2. Tab 1 M5.3 multi-module 引 DAG `{ entry, modules }`, replayed in daoli_kernel_wasm
const dagEnvelope = elabExamples['M5.3 Multi-Module 引 DAG'];
assert.ok(moduleEnvelope(dagEnvelope), 'object envelope is recognised');
assert.ok(moduleEnvelope(JSON.stringify(dagEnvelope)), 'JSON text envelope is recognised');
assert.equal(moduleEnvelope(elabExamples['Modus Ponens (文 1.0)']), null, '文 source stays a single-source request');
const dagOut = await handler({ tab: 'elab', input: dagEnvelope });
assert.equal(dagOut.ok, true, JSON.stringify({ ...dagOut, certificate: undefined, goal: undefined, cache: undefined }));
assert.equal(dagOut.verdict, 'PROVED_DUAL_REFEREE_OK');
assert.equal(dagOut.kernel?.ok, true);
assert.equal(dagOut.entry, 'D');
assert.equal(dagOut.goal_origin, 'elaborated-statement');
assert.deepEqual([...dagOut.module_order].sort(), ['A', 'B', 'C', 'D']);
assert.equal(dagOut.module_order[0], 'A');
assert.equal(dagOut.module_order[dagOut.module_order.length - 1], 'D');
assert.equal(dagOut.modules.length, 4);
assert.ok(dagOut.cache?.A?.dcert?.length > 6, 'per-module DCERT cache entry for A');
const dagText = await handler({ tab: 'elab', input: JSON.stringify(dagEnvelope) });
assert.equal(dagText.ok, true, 'JSON-text envelope (as typed in the IDE) proves too');
assert.equal(dagText.kernel?.sha256, dagOut.kernel?.sha256);
const dagCached = await handler({ tab: 'elab', input: { ...dagEnvelope, cache: { A: dagOut.cache.A } } });
assert.equal(dagCached.ok, true, JSON.stringify({ ...dagCached, certificate: undefined, goal: undefined, cache: undefined }));
assert.equal(dagCached.modules.find((m) => m.name === 'A')?.cache_hit, true);
console.log(`PASS IDE v2 Tab 1 multi-module 引 DAG (${dagOut.module_order.join(' → ')}): PROVED_DUAL_REFEREE_OK + verified .dcert cache hit`);

// v2-3. M5.3 surface projection: 引/构/类/例/算/化/得/链 <-> import/struct/class/instance/smt/simp/have/calc
const m53Wen = `序;
引 A;
构 偶 (甲 : Type) 曰 { 首 : 甲; 次 : 甲 };
类 Pointed (B : Type) 曰 { pt : B };
例 natPointed : Pointed DNat := Pointed.mk 5;
律 t : ∀ (P : 命), P → P := 证 { 引 hp; 得 h : P := hp; 化; 链 [ a = b := hab; _ = c := hbc ]; 算 };`;
const m53Ascii = projectUnifiedSurface(m53Wen, 'ascii');
assert.match(m53Ascii, /^prelude;$/m);
assert.match(m53Ascii, /^import A;$/m, 'top-level 引 projects to import');
assert.match(m53Ascii, /^struct 偶 \(甲 : Type\) where \{/m);
assert.match(m53Ascii, /^class Pointed \(B : Type\) where \{/m);
assert.match(m53Ascii, /^instance natPointed : /m);
assert.match(m53Ascii, /by \{ intro hp; have h : P := hp; simp; calc \[ a = b := hab; _ = c := hbc \]; smt \};/, m53Ascii);
assert.equal(projectUnifiedSurface(m53Ascii, 'wen'), m53Wen, '文 -> EN -> 文 round trip');
const m53Zh = projectUnifiedSurface(m53Wen, 'zh');
assert.match(m53Zh, /^导入 A;$/m);
assert.match(m53Zh, /^结构 偶 /m);
assert.match(m53Zh, /^型类 Pointed /m);
assert.match(m53Zh, /^实例 natPointed /m);
assert.match(m53Zh, /引入 hp; 既得 h : P := hp; 化简; 等链 \[/);
assert.match(m53Zh, /机算 \};/);
assert.equal(projectUnifiedSurface(m53Zh, 'wen'), m53Wen, '文 -> 中文 -> 文 round trip');
assert.match(projectUnifiedSurface('import A;\nclass C where { x : DNat };\nstructure S where { y : DNat };', 'wen'), /^引 A;\n类 C 曰 \{ x : DNat \};\n构 S 曰/);
assert.match(projectUnifiedSurface('导入 A;\n类型类 C 曰 { x : DNat };', 'ascii'), /^import A;\nclass C where/);
console.log('PASS IDE v2 M5.3 projection: 引/构/类/例/算/化/得/链 <-> import/struct/class/instance/smt/simp/have/calc (文/中文/EN round trips)');

// v2-3b. Independent 3-surface (文 / 中文骨架 / EN ASCII) parse -> elaborate -> kernel re-verification roundtrip
{
  const elabInvoke = await instantiateBufferModule(await readDist('daoli_elab_wasm'));
  const kernelInvoke = await instantiateBufferModule(await readDist('daoli_kernel_wasm'));
  const utf8 = new TextEncoder();
  const dec = new TextDecoder('utf-8', { fatal: true });
  const u32le = (n) => {
    const b = new Uint8Array(4);
    new DataView(b.buffer).setUint32(0, n >>> 0, true);
    return b;
  };
  const verifyKernelDirect = (certBytes, goalBytes) => {
    const frame = new Uint8Array(24 + certBytes.length + goalBytes.length);
    const dv = new DataView(frame.buffer);
    dv.setUint32(16, certBytes.length, true);
    frame.set(certBytes, 20);
    dv.setUint32(20 + certBytes.length, goalBytes.length, true);
    frame.set(goalBytes, 24 + certBytes.length);
    return JSON.parse(dec.decode(kernelInvoke(1, frame)));
  };

  // Direct 3-surface (wen / zh / ascii) handler({ tab: 'elab' }) roundtrips
  const directRoundtrips = [
    { name: 'M5.3 算 SMT Proof', src: elabExamples['M5.3 算 SMT Proof'] },
    { name: 'M5.3 构/类/例 Struct+Class', src: elabExamples['M5.3 构/类/例 Struct+Class'] },
    {
      name: 'Inductive+Where+Have+If+Pre',
      src: `序;
型 Flag : Type 曰 | ok : Flag;
律 flag_t : 前[DTrue] ⊩ 若 Flag 则 ∀ (x : Flag), DEq Flag x x := 证 {
  引 h _ x;
  得 y : Flag := x;
  自反;
};`,
    },
    {
      name: 'Full 14-Keyword Have/Calc/Smt/Class Roundtrip',
      src: `序;
类 Pointed (A : Type) 曰 { pt : A };
例 natPointed : Pointed DNat := Pointed.mk 5;
律 full_tri (P Q : 命) (a b c : DNat) (hp : P) (hpq : P → Q) (hab : a 同于 b) (hbc : b 同于 c) : DAnd Q (DAnd (a 同于 c) (DEq DNat Pointed.pt 5)) := 证 {
  得 hq : Q := hpq hp;
  得 h_eq : a 同于 c := 证 { 链 [ a 同于 b := hab; _ 同于 c := hbc ] };
  得 h_pt : DEq DNat Pointed.pt 5 := 证 { 自反 };
  确 (DAnd.conj hq (DAnd.conj h_eq h_pt));
};`,
    },
    {
      name: 'Full 14-Keyword Offer/Let/Smt S2 Roundtrip',
      src: `序;
愿 shengsheng (id := 1) : "keep future open";
函 s2v [S2@1] : DBool := btrue;
律 s2_tri [S2@1] : DEq DBool btrue btrue := 证 {
  得 h_s2 : DEq DBool btrue btrue := (令 _ := s2v in DEq.refl btrue);
  确 h_s2;
};`,
    },
  ];
  for (const item of directRoundtrips) {
    for (const surface of ['wen', 'zh', 'ascii']) {
      const proj = (await handler({ tab: 'project', input: item.src, surface })).projected;
      const out = await handler({ tab: 'elab', input: proj });
      assert.equal(out.ok, true, `${item.name} [${surface}]: ${JSON.stringify({ ...out, certificate: undefined, goal: undefined })}`);
      assert.equal(out.verdict, 'PROVED_DUAL_REFEREE_OK', `${item.name} [${surface}]`);
      assert.equal(out.kernel?.ok, true, `${item.name} [${surface}] kernel`);
      assert.ok(out.dcert_bytes > 6, `${item.name} [${surface}] dcert_bytes`);
    }
  }

  // Goal-guided 3-surface roundtrips for Modus Ponens & Nat Induction (zh skeleton tactic elaborated via op=5 + kernel replay)
  for (const name of ['Modus Ponens (文 1.0)', 'Nat Induction (归纳证明)']) {
    const src = elabExamples[name];
    const wenOut = await handler({ tab: 'elab', input: (await handler({ tab: 'project', input: src, surface: 'wen' })).projected });
    const asciiOut = await handler({ tab: 'elab', input: (await handler({ tab: 'project', input: src, surface: 'ascii' })).projected });
    assert.equal(wenOut.ok, true, `${name} [wen]`);
    assert.equal(asciiOut.ok, true, `${name} [ascii]`);
    assert.equal(wenOut.kernel?.ok, true, `${name} [wen] kernel`);
    assert.equal(asciiOut.kernel?.ok, true, `${name} [ascii] kernel`);
    const zhProj = (await handler({ tab: 'project', input: src, surface: 'zh' })).projected;
    const tacMatch = zhProj.match(/以证\s*\{[\s\S]*?\}/);
    assert.ok(tacMatch, `${name} [zh] must contain 以证 { ... }`);
    const goalBytes = new Uint8Array(asciiOut.goal);
    const tacBytes = utf8.encode(tacMatch[0]);
    const frame5 = new Uint8Array(4 + goalBytes.length + tacBytes.length);
    frame5.set(u32le(goalBytes.length), 0);
    frame5.set(goalBytes, 4);
    frame5.set(tacBytes, 4 + goalBytes.length);
    const zhElab = JSON.parse(dec.decode(elabInvoke(5, frame5)));
    assert.equal(zhElab.ok, true, `${name} [zh op=5]: ${JSON.stringify(zhElab)}`);
    const zhKernel = verifyKernelDirect(new Uint8Array(zhElab.dcert), goalBytes);
    assert.equal(zhKernel.ok, true, `${name} [zh kernel]: ${JSON.stringify(zhKernel)}`);
  }

  const fw2Zh = projectUnifiedSurface(elabExamples['Firewall 2 Guard (S3 ⊬ S1 负例)'], 'zh');
  assert.match(fw2Zh, /设 p := s3_val/);
  const fw2ZhOut = await handler({ tab: 'elab', input: fw2Zh });
  assert.equal(fw2ZhOut.ok, false);
  assert.equal(fw2ZhOut.verdict, 'E-FW2-TAINT-DROP');

  const anchorZh = await handler({ tab: 'elab', input: '引入序; 愿景 bad_o (id := 3) [形式锚] : "smuggled"; 定理 d : DTrue := DTrue.intro;' });
  assert.equal(anchorZh.ok, false);
  assert.equal(anchorZh.verdict, 'E-FW2-OFFER-LEAN-ANCHOR');

  const readZh = await handler({ tab: 'elab', input: '引入序; 解读 obs (id := 9) : "trace"; 定义 u [S1] : DBool := obs;' });
  assert.equal(readZh.ok, false);
  assert.equal(readZh.verdict, 'E-READ-IMPORT');

  const unifyZh = await handler({ tab: 'elab', input: '引入序; 定理 u : 凡 (x : DNat), DEq DNat x x := 以证 { 引入 x; 既得 _y : DNat := x; 统一 x 与 x; 同反 };' });
  assert.equal(unifyZh.ok, true, JSON.stringify({ ...unifyZh, certificate: undefined, goal: undefined }));
  assert.equal(unifyZh.kernel?.ok, true);
  console.log('PASS IDE v2 3-surface roundtrip (文 / 中文骨架 / EN ASCII): all suites + FW2/unify Chinese skeleton verified');
}

// v2-4. Tab 语 · Semantic CGG — Op 12 (`cgg-wall3-v1` SemExpr wire)
const cggKeys = Object.keys(cggExamples);
assert.ok(cggKeys.length >= 5, 'at least five CGG examples');
const cgg = async (name) => handler({ tab: 'cgg', input: cggExamples[name] });

const op12Ok = await cgg('Op 12 · S1 若开，则流 (SHAPE_AND_TAINT_CHECKED)');
assert.equal(op12Ok.cgg_op, 12);
assert.equal(op12Ok.ok, true, JSON.stringify(op12Ok));
assert.equal(op12Ok.status, 'SHAPE_AND_TAINT_CHECKED');
assert.equal(op12Ok.verdict, 'SHAPE_AND_TAINT_CHECKED');
assert.equal(op12Ok.kernel_verified, true);
assert.equal(op12Ok.kernel_stratum, 'S1');
assert.equal(op12Ok.root_id, 34);
assert.ok(op12Ok.dcert_len > 6);
assert.equal(op12Ok.sha256?.length, 64);
assert.deepEqual(op12Ok.cgg_checker, { ok: true, error_codes: [] }, 'unary K1.App passes cgg_checker');
assert.equal(op12Ok.overall_certification, 'NEVER_CERTIFIED_BY_FINITE_LOGS');
// The same wire as `{ op, payload }` and as JSON text yields the same certificate.
const flatWire = cggExamples['Op 12 · S1 若开，则流 (SHAPE_AND_TAINT_CHECKED)'];
const op12Env = await handler({ tab: 'cgg', input: JSON.stringify({ op: 12, payload: flatWire }) });
assert.equal(op12Env.status, 'SHAPE_AND_TAINT_CHECKED');
assert.equal(op12Env.sha256, op12Ok.sha256);

const op12Fw2 = await cgg('Op 12 · FW2 S1→S3 smuggle (REJECTED_FW2)');
assert.equal(op12Fw2.cgg_op, 12);
assert.equal(op12Fw2.ok, false, JSON.stringify(op12Fw2));
assert.equal(op12Fw2.status, 'REJECTED_FW2');
assert.equal(op12Fw2.verdict, 'REJECTED_FW2');
assert.deepEqual(op12Fw2.error_codes, ['E-CGG-FW2-TAINT']);
assert.equal(op12Fw2.errors?.[0]?.python_code, 'E-FW2-SMUGGLE');
assert.equal(op12Fw2.kernel_verified, false);
assert.equal(op12Fw2.dcert_len, undefined, 'Firewall 2 stops before any kernel call');

const op12Rule2 = await cgg('Op 12 · Rule 2 鲲 依然未知 (UNDECIDED_UNMAPPED_YET)');
assert.equal(op12Rule2.cgg_op, 12);
assert.equal(op12Rule2.ok, true, JSON.stringify(op12Rule2));
assert.equal(op12Rule2.status, 'UNDECIDED_UNMAPPED_YET');
assert.equal(op12Rule2.kernel_verified, false);
assert.deepEqual(op12Rule2.unmapped_glyphs, ['鲲'], '依然未知 kept, never erased');
assert.equal(op12Rule2.dcert_len, undefined);
assert.equal(op12Rule2.overall_certification, 'NEVER_CERTIFIED_BY_FINITE_LOGS');
console.log('PASS IDE v2 Tab 语 Op 12: SHAPE_AND_TAINT_CHECKED (cgg_checker ok) · REJECTED_FW2 (E-CGG-FW2-TAINT) · UNDECIDED_UNMAPPED_YET (鲲)');

// v2-5. Tab 语 · Semantic CGG — Op 13 (`VerbSchema` spec)
assert.equal(selectCggOp(cggExamples['Op 13 · VerbSchema 抓 neutral S1 (SHAPE_AND_TAINT_CHECKED)']).op, 13, 'kind cgg-verb-schema-v1 selects Op 13');
assert.equal(selectCggOp(flatWire).op, 12, 'kind cgg-wall3-v1 selects Op 12');
assert.equal('kind' in selectCggOp(flatWire).payload, false, 'flat envelope keys are stripped');
const op13Ok = await cgg('Op 13 · VerbSchema 抓 neutral S1 (SHAPE_AND_TAINT_CHECKED)');
assert.equal(op13Ok.cgg_op, 13);
assert.equal(op13Ok.ok, true, JSON.stringify(op13Ok));
assert.equal(op13Ok.status, 'SHAPE_AND_TAINT_CHECKED');
assert.equal(op13Ok.kernel_verified, true);
assert.equal(op13Ok.verb, '抓');
assert.equal(op13Ok.stratum, 'S1');
assert.equal(op13Ok.kernel_stratum, 'S1');
assert.equal(op13Ok.operator_kind, 'VERB_ACTION');
assert.equal(op13Ok.effect_count, 2);
assert.equal(op13Ok.root_id, 34);
assert.equal(op13Ok.sha256?.length, 64);
assert.deepEqual(op13Ok.cgg_checker, { ok: true, error_codes: [] });

const op13Fw2 = await cgg('Op 13 · VerbSchema 指 S3 + lean_anchors (REJECTED_FW2)');
assert.equal(op13Fw2.cgg_op, 13);
assert.equal(op13Fw2.ok, false, JSON.stringify(op13Fw2));
assert.equal(op13Fw2.status, 'REJECTED_FW2');
assert.deepEqual(op13Fw2.error_codes, ['E-CGG-FW2-TAINT']);
assert.equal(op13Fw2.errors?.[0]?.python_code, 'E-FW2-SMUGGLE');
assert.equal(op13Fw2.errors?.[0]?.message, "E-FW2-SMUGGLE: Stratum S3 VerbSchema '指' cannot declare lean_anchors");
assert.equal(op13Fw2.kernel_verified, false);
assert.equal(op13Fw2.dcert_len, undefined);
console.log('PASS IDE v2 Tab 语 Op 13: VerbSchema 抓 S1 SHAPE_AND_TAINT_CHECKED · 指 S3 + lean_anchors REJECTED_FW2 (E-FW2-SMUGGLE)');

// v2-5b. Tab 语 · Semantic CGG — Op 14 (`execute_verb_transition_cert_op`: 4 unfolding theorems, Lean 4 export, capture, backaction, gates)
const op14OpenKey = 'Op 14 · 见道 Open Future AG EF + Lean 4 (FINITE_MODEL_PROPERTY_PROVED)';
const op14TrapKey = 'Op 14 · 自盲吸锁 Capture Basin (FINITE_MODEL_PROPERTY_PROVED)';
const op14BackKey = 'Op 14 · Performative Backaction Claim (REJECTED_BACKACTION_PRESENT)';
assert.equal(selectCggOp(cggExamples[op14OpenKey]).op, 14, 'Op 14 open future selects Op 14');
assert.equal(selectCggOp(cggExamples[op14TrapKey]).op, 14, 'Op 14 capture basin selects Op 14');
assert.equal(selectCggOp(cggExamples[op14BackKey]).op, 14, 'Op 14 backaction claim selects Op 14');

const op14Open = await cgg(op14OpenKey);
assert.equal(op14Open.cgg_op, 14);
assert.equal(op14Open.ok, true, JSON.stringify(op14Open));
assert.equal(op14Open.status, 'FINITE_MODEL_PROPERTY_PROVED');
assert.equal(op14Open.verdict, 'FINITE_MODEL_PROPERTY_PROVED');
assert.equal(op14Open.kernel_verified, true);
assert.equal(op14Open.overall_certification, 'NEVER_CERTIFIED_BY_FINITE_LOGS');
assert.equal(op14Open.open_future_branch, 'open_future');
assert.equal(op14Open.disturbance_branch, 'zero_disturbance');
assert.ok(op14Open.dcert_len > 6, 'Op 14 open future emits DCERT');
assert.equal(op14Open.sha256?.length, 64);
assert.ok(Array.isArray(op14Open.theorems) && op14Open.theorems.length === 4, 'Op 14 returns 4 unfolding theorems');
assert.deepEqual(
  op14Open.theorems.map((t) => t.name),
  ['thm_unfolding_step', 'thm_uncoupled_invariance', 'thm_conditional_non_disturbance', 'thm_open_future_or_capture'],
);
assert.equal(typeof op14Open.lean4, 'string', 'Op 14 export_lean: true emits Lean 4 text');
assert.match(op14Open.lean4, /theorem |def |inductive /, 'Op 14 Lean 4 export contains declarations');

const op14Trap = await cgg(op14TrapKey);
assert.equal(op14Trap.cgg_op, 14);
assert.equal(op14Trap.ok, true, JSON.stringify(op14Trap));
assert.equal(op14Trap.status, 'FINITE_MODEL_PROPERTY_PROVED');
assert.equal(op14Trap.kernel_verified, true);
assert.equal(op14Trap.open_future_branch, 'post_fixed_capture');
assert.equal(op14Trap.overall_certification, 'NEVER_CERTIFIED_BY_FINITE_LOGS');

const op14Back = await cgg(op14BackKey);
assert.equal(op14Back.cgg_op, 14);
assert.equal(op14Back.ok, false, JSON.stringify(op14Back));
assert.equal(op14Back.status, 'REJECTED_BACKACTION_PRESENT');
assert.equal(op14Back.kernel_verified, false);
assert.equal(op14Back.overall_certification, 'NEVER_CERTIFIED_BY_FINITE_LOGS');

const op14Fw2 = await handler({
  tab: 'cgg',
  input: {
    op: 14,
    payload: {
      schema_version: 'cgg-wall3-v1',
      stratum: 'S3',
      lean_anchors: ['Becoming.Kernel.Modal.gfp_fixed'],
      unmapped_slots: [],
      theorem_targets: ['thm_unfolding_step'],
      loci: [{ id: 'a', attrs: {}, allowed: ['act'], blocked: [] }],
      couplings: [],
      unfolding_step: { preconditions_hold: true, mutated_loci: ['a'], observed_locus: 'a', expected_step_admissible: true },
    },
  },
});
assert.equal(op14Fw2.ok, false);
assert.equal(op14Fw2.status, 'REJECTED_FW2');
assert.equal(op14Fw2.kernel_verified, false);

const op14Rule2 = await handler({
  tab: 'cgg',
  input: {
    schema_version: 'cgg-wall3-v1',
    stratum: 'S1',
    lean_anchors: [],
    unmapped_slots: ['鲲'],
    theorem_targets: ['thm_unfolding_step'],
    loci: [{ id: 'a', attrs: {}, allowed: ['act'], blocked: [] }],
    couplings: [],
    unfolding_step: { preconditions_hold: true, mutated_loci: ['a'], observed_locus: 'a', expected_step_admissible: true },
  },
});
assert.equal(op14Rule2.ok, true);
assert.equal(op14Rule2.status, 'UNDECIDED_UNMAPPED_YET');
assert.equal(op14Rule2.kernel_verified, false);
assert.equal(op14Rule2.overall_certification, 'NEVER_CERTIFIED_BY_FINITE_LOGS');

const op14Wall4 = await handler({
  tab: 'cgg',
  input: {
    schema_version: 'cgg-wall3-v1',
    stratum: 'S1',
    unbounded: true,
    lean_anchors: [],
    unmapped_slots: [],
    theorem_targets: ['thm_open_future_or_capture'],
    loci: [],
    couplings: [],
  },
});
assert.equal(op14Wall4.ok, false);
assert.equal(op14Wall4.status, 'WALL_UNDECIDABLE_DELEGATE');
assert.equal(op14Wall4.kernel_verified, false);
assert.equal(op14Wall4.delegate_to, 'host_lean_only');

// Verify viz.mjs renders Op 14 loci, couplings, trajectory, 4 theorems, and Lean 4 export with zero DOM errors
{
  const makeNode = (tag) => {
    const node = {
      tagName: tag,
      attrs: {},
      children: [],
      textContent: '',
      listeners: {},
      hidden: false,
      setAttribute(k, v) { this.attrs[k] = String(v); },
      append(...kids) { this.children.push(...kids); },
      replaceChildren(...kids) { this.children = [...kids]; },
      addEventListener(ev, fn) { this.listeners[ev] = fn; },
      get childElementCount() { return this.children.length; },
    };
    return node;
  };
  const collectText = (n) => [n.textContent, ...(n.children || []).map(collectText)].join('\n');
  const collectTags = (n, out = []) => { if (n.tagName) out.push(n.tagName); for (const c of n.children || []) collectTags(c, out); return out; };
  globalThis.document = {
    createElement: (tag) => makeNode(tag),
    createElementNS: (_ns, tag) => makeNode(tag),
  };
  try {
    const box = makeNode('div');
    renderVisual(box, 'cgg', op14Open);
    assert.equal(box.hidden, false);
    const openTxt = collectText(box);
    const openTags = collectTags(box);
    assert.match(openTxt, /thm_unfolding_step/);
    assert.match(openTxt, /thm_open_future_or_capture/);
    assert.match(openTxt, /0-backaction/);
    assert.match(openTxt, /0-Axiom Lean 4 Export/);
    assert.ok(openTags.includes('svg') && openTags.includes('pre') && openTags.includes('button'));

    renderVisual(box, 'cgg', op14Back);
    const backTxt = collectText(box);
    assert.match(backTxt, /REJECTED_BACKACTION_PRESENT/);
    assert.match(backTxt, /disturb\(1\)/);
  } finally {
    delete globalThis.document;
  }
}
console.log('PASS IDE v2 Tab 语 Op 14: Open Future AG EF + Lean 4 · 自盲吸锁 Capture Basin · Performative Backaction Rejection · FW2 / Rule 2 / Wall 4 · viz.mjs DOM/SVG');

// v2-6. Static offline / strict-CSP shape of the IDE page and modules
const indexHtml = readFileSync(path.join(root, 'web/index.html'), 'utf8');
const stylesCss = readFileSync(path.join(root, 'web/styles.css'), 'utf8');
const vizMjs = readFileSync(path.join(root, 'web/viz.mjs'), 'utf8');
const appMjs = readFileSync(path.join(root, 'web/app.mjs'), 'utf8');
const workerMjs = readFileSync(path.join(root, 'web/worker.mjs'), 'utf8');
for (const [fname, txt] of [['viz.mjs', vizMjs], ['app.mjs', appMjs], ['worker.mjs', workerMjs]]) {
  assert.doesNotMatch(txt, /https?:\/\/(?!www\.w3\.org\/2000\/svg)/i, `${fname} has zero external URLs`);
  assert.doesNotMatch(txt, /\.innerHTML\s*=/, `${fname} avoids innerHTML for strict CSP`);
}
assert.doesNotMatch(vizMjs, /['"]style['"]\s*:/, 'viz.mjs avoids inline style attributes under strict CSP');
assert.match(indexHtml, /<button role="tab" id="tab-cgg" data-tab="cgg" aria-selected="false" aria-controls="workbench">语 · Semantic CGG<\/button>/);
assert.match(indexHtml, /Seeing the Way \/ 见道 · PRC8 IDE v2/);
assert.match(indexHtml, /http-equiv="Content-Security-Policy" content="default-src 'self';/);
assert.doesNotMatch(indexHtml, /(?:src|href)=["']?(?:https?:)?\/\//i, 'no external scripts, styles or fonts');
assert.doesNotMatch(stylesCss, /@import|url\(\s*["']?(?:https?:)?\/\//i, 'no external CSS imports or fonts');
console.log('PASS IDE v2 page: 语 · Semantic CGG tab, PRC8 IDE v2 footer, meta CSP default-src \'self\', 0 external URLs');

// 5. Verify local loopback HTTP server serves all IDE assets with strict CSP
const port = await new Promise((resolve, reject) => {
  const probe = net.createServer();
  probe.on('error', reject);
  probe.listen(0, '127.0.0.1', () => {
    const p = probe.address().port;
    probe.close(() => resolve(p));
  });
});
const srv = spawn(process.execPath, [path.join(root, 'web/serve_local.mjs')], {
  env: { ...process.env, PORT: String(port) },
  stdio: ['ignore', 'pipe', 'pipe'],
});
try {
  await new Promise((resolve, reject) => {
    const t = setTimeout(() => reject(new Error('serve_local timeout')), 5000);
    srv.stdout.on('data', (d) => {
      if (d.toString().includes(String(port))) { clearTimeout(t); resolve(); }
    });
    srv.on('exit', (code) => { clearTimeout(t); reject(new Error(`serve_local exited ${code}`)); });
  });
  for (const asset of ['/', '/app.mjs', '/worker.mjs', '/viz.mjs', '/examples.mjs', '/styles.css', '/dist/manifest.json', '/dist/daoli_cgg_wasm.wasm']) {
    const resp = await fetch(`http://127.0.0.1:${port}${asset}`);
    assert.equal(resp.status, 200, `GET ${asset}`);
    const csp = resp.headers.get('content-security-policy') || '';
    assert.match(csp, /default-src 'self'/, `strict CSP on ${asset}`);
    assert.match(csp, /object-src 'none'/, `object-src 'none' on ${asset}`);
    assert.doesNotMatch(csp, /https?:|\*/, `no remote or wildcard sources on ${asset}`);
    await resp.arrayBuffer();
  }
  const outside = await fetch(`http://127.0.0.1:${port}/../tests/test_web_ide_v1.mjs`);
  assert.equal(outside.status, 404, 'serve_local.mjs never serves outside web/');
  await outside.arrayBuffer();
  console.log('PASS serve_local.mjs serves all IDE v2 assets (incl. daoli_cgg_wasm) with strict CSP default-src \'self\'');
} finally {
  srv.kill('SIGTERM');
}
console.log('PASS PRC6 M4.3 Offline Browser IDE v1 E2E');
console.log('PASS PRC8 M5.5+PRC9 Offline 见道 IDE v2 E2E (M5.3+中文骨架 elab, 语 · Semantic CGG Op 12/13/14 + Lean 4 export, strict CSP)');
